import Hydropus.IO.InstanceData

/-!
# The generation of an environment in Lean's kernel, one declaration at a time

`genB u b` generates the typed environment of `u` (`buildC`) and evaluates `b` on it. The caches of a kernel evaluation live until its theorem is added,
and the older environments stay in memory as unevaluated terms: 6 GB for the 63 declarations of `addTwo`, before `b` starts. Here `buildC` is
evaluated with one theorem for each item, from the environment before it as data in normal form.

* `RunAt new fs n P G`: `buildC` at the declarations `P` gives `G`.
* `declX`, `newX`, `blockX`: what `buildC` does with one item. `StepData x E en B'`: the result `x` of this is `E` with the entry `en` and the name table
  `B'`. The kernel evaluates `x` and compares it with the data.
* `run_decl`, `run_def`, `run_new`, `run_block`: from `RunAt` before the item to `RunAt` after it.
* `genB_of_run`: with `RunAt` for the whole program, `genB u b` is evaluated on the data.
* `#io_steps x := u, c` adds the data and the theorems for the source `u` of the constant `c`: `x` is the environment, `x.run` the theorem.

Not covered, with an error: `Quot`, and blocks of several functions or types.

Nothing here is trusted, and the statements about `genB` are those from before.

Counterpart: none.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF EraseProof EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.MachineEnv EraseProof.MachineEnv.Lazy
open Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open Middle.Inline.Hyd.Prep
open Metalean (Sigs Sig Env Entry EnvWF ConstKind)

namespace Hydropus.IO.Instance

/-! ## The result of a step as data -/

section
variable {P Q : List ConstantInfo} {ζ : Sigs} {σ : Sig}

def dataSig (x : Except String (GEnv Q)) : Sigs := match x with
  | .ok g => g.ζ
  | .error _ => .nil

def dataEnv (x : Except String (GEnv Q)) : Env (dataSig x) := match x with
  | .ok g => g.E
  | .error _ => .nil

def dataTab (x : Except String (GEnv Q)) : Binds (dataSig x) := match x with
  | .ok g => g.B
  | .error _ => fun _ => none

def castEnv {ζ₁ ζ₂ : Sigs} (h : ζ₁ = ζ₂) (E : Env ζ₁) : Env ζ₂ := h ▸ E
def castTab {ζ₁ ζ₂ : Sigs} (h : ζ₁ = ζ₂) (B : Binds ζ₁) : Binds ζ₂ := h ▸ B

def initE : Env (ζ.snoc σ) → Env ζ
  | .snoc E _ => E

def lastE : Env (ζ.snoc σ) → Entry ζ σ
  | .snoc _ en => en

/-- **`x` is the environment `E` with the entry `en` and the name table `B'`.** The entry is compared by `entEqB`: a function on `Fin n` that is printed
is not the computed one by definition. -/
structure StepData {Q : List ConstantInfo} (x : Except String (GEnv Q)) {ζ : Sigs} {σ : Sig} (E : Env ζ) (en : Entry ζ σ) (B' : Binds (ζ.snoc σ)) : Prop where
  done : x.toBool = true
  sig : dataSig x = ζ.snoc σ
  env : initE (castEnv sig (dataEnv x)) = E
  ent : entEqB (lastE (castEnv sig (dataEnv x))) en = true
  tab : castTab sig (dataTab x) = B'

variable {x : Except String (GEnv Q)} {E : Env ζ} {en : Entry ζ σ} {B' : Binds (ζ.snoc σ)}

theorem StepData.eq (h : StepData x E en B') : ∃ henv hwf, x = .ok ⟨ζ.snoc σ, E.snoc en, B', henv, hwf⟩ := by
  obtain ⟨hd, sig, env, ent, tab⟩ := h
  match x, hd with
  | .ok ⟨ζ', E', B₁, henv, hwf⟩, _ =>
    change ζ' = ζ.snoc σ at sig
    subst sig
    change initE E' = E at env
    change entEqB (lastE E') en = true at ent
    change B₁ = B' at tab
    subst tab
    cases E' with
    | snoc E₀ en₀ =>
      change E₀ = E at env
      subst env
      cases entEqB_sound ent
      exact ⟨henv, hwf, rfl⟩

-- the implicit arguments of the next two in the order of `StepData`: `addSteps` gives them by place
theorem StepData.henv {Q : List ConstantInfo} {x : Except String (GEnv Q)} {ζ : Sigs} {σ : Sig} {E : Env ζ} {en : Entry ζ σ} {B' : Binds (ζ.snoc σ)}
    (h : StepData x E en B') : ProgEnv Q (ζ.snoc σ) (E.snoc en) B' := have ⟨h, _⟩ := h.eq; h
theorem StepData.hwf {Q : List ConstantInfo} {x : Except String (GEnv Q)} {ζ : Sigs} {σ : Sig} {E : Env ζ} {en : Entry ζ σ} {B' : Binds (ζ.snoc σ)}
    (h : StepData x E en B') : EnvWF (E.snoc en) := have ⟨_, h, _⟩ := h.eq; h

theorem StepData.get (h : StepData x E en B') : x = .ok ⟨ζ.snoc σ, E.snoc en, B', h.henv, h.hwf⟩ := have ⟨_, _, h⟩ := h.eq; h

end

/-! ## One item -/

section
variable {P : List ConstantInfo} {new : Name → Option Lean.Expr} {fs : List Nat} {n : Nat} {G : GEnvK P}

/-- **`buildC` gives `G` at the declarations `P`.** -/
def RunAt (new : Name → Option Lean.Expr) (fs : List Nat) (n : Nat) (P : List ConstantInfo) (G : GEnvK P) : Prop :=
  ∃ H, buildC new fs n P = .ok ⟨G, H⟩

theorem RunAt.good (h : RunAt new fs n P G) : Middle.Inline.Hyd.Prep.Good (valOf new) G.1 := by
  obtain ⟨H, _⟩ := h
  exact H

theorem run_of {a : {g : GEnvK P // Middle.Inline.Hyd.Prep.Good (valOf new) g.1}} (h : a.1 = G) : ∃ H, (Except.ok a : Except String _) = .ok ⟨G, H⟩ := by
  subst h
  exact ⟨a.2, rfl⟩

/-- No declaration. -/
def nilG : GEnvK List.nil := ⟨⟨_, _, _, .nil, .nil⟩, .new opsPar .nil⟩

/-- The fuel is one for each item, and what is left over does not matter. -/
theorem run_nil (n : Nat) : RunAt new fs n List.nil nilG := by cases n <;> exact run_of rfl

/-- The environment after an item. -/
def nextG {Q : List ConstantInfo} (G : GEnvK P) {x : Except String (GEnv Q)} {σ : Sig} {en : Entry G.1.ζ σ} {B' : Binds (G.1.ζ.snoc σ)}
    (hs : StepData x G.1.E en B') (hext : Arith.Ext G.1.E G.1.B (G.1.E.snoc en) B') : GEnvK Q :=
  ⟨⟨_, G.1.E.snoc en, B', hs.henv, hs.hwf⟩, G.2.next opsPar hext hs.hwf⟩

/-- `nextG` with the environment under the names of its data. -/
abbrev putG {Q : List ConstantInfo} (G : GEnvK P) {ζ' : Sigs} (E' : Env ζ') (B' : Binds ζ') (henv : ProgEnv Q ζ' E' B') (hwf : EnvWF E')
    (hext : Arith.Ext G.1.E G.1.B E' B') : GEnvK Q := ⟨⟨ζ', E', B', henv, hwf⟩, G.2.next opsPar hext hwf⟩

theorem withProof_ok{α : Type} {x : Except String α} {a : α} (h : x = .ok a) : withProof x = .ok ⟨a, h⟩ := by subst h; rfl

/-- The step for a declaration whose value stays. -/
def declX (fs : List Nat) (G : GEnvK P) (ci : ConstantInfo) : Except String (GEnv (ci :: P)) := firstOk (stepDeclK G.1 G.2 ci) fs

/-- An axiom, a theorem or an opaque constant. -/
def plainDecl : ConstantInfo → Bool
  | .axiomInfo _ | .thmInfo _ | .opaqueInfo _ => true
  | _ => false

variable {σ : Sig} {en : Entry G.1.ζ σ} {B' : Binds (G.1.ζ.snoc σ)}

theorem ext_decl {ci : ConstantInfo} (hs : StepData (declX fs G ci) G.1.E en B') : Arith.Ext G.1.E G.1.B (G.1.E.snoc en) B' :=
  have ⟨_, h⟩ := firstOk_ok hs.get
  ext_stepDecl h

theorem run_decl {ci : ConstantInfo} (h : RunAt new fs n P G) (hci : plainDecl ci = true) (hs : StepData (declX fs G ci) G.1.E en B') :
    RunAt new fs (n + 1) (ci :: P) (nextG G hs (ext_decl hs)) := by
  obtain ⟨H, h⟩ := h
  have hx := hs.get
  unfold declX at hx
  unfold RunAt
  cases ci <;> cases hci
  all_goals
    rw [buildC]
    · simp only [h, withProof_ok hx, ConstantInfo.isDefinition, Bool.false_eq_true, ↓reduceDIte]
      exact run_of rfl
    all_goals simp

theorem run_def {v : DefinitionVal} (h : RunAt new fs n P G) (hn : (new v.name).isNone = true)
    (hs : StepData (declX fs G (.defnInfo v)) G.1.E en B') : RunAt new fs (n + 1) (.defnInfo v :: P) (nextG G hs (ext_decl hs)) := by
  obtain ⟨H, h⟩ := h
  have hx := hs.get
  unfold declX at hx
  unfold RunAt
  rw [buildC, h]
  dsimp only
  split
  · rename_i hv; rw [hv] at hn; cases hn
  · rw [withProof_ok hx]
    exact run_of rfl

/-- The step for a definition with a new value. -/
def newX (new : Name → Option Lean.Expr) (fs : List Nat) (G : GEnvK P) (v : DefinitionVal) : Except String (GEnv (.defnInfo v :: P)) :=
  match firstOk (stepDefC (valOf new) G.1 G.2 v) fs with
  | .ok g => .ok g.1
  | .error e => .error e

theorem newX_ok {v : DefinitionVal} {g : GEnv (.defnInfo v :: P)} (h : newX new fs G v = .ok g) :
    ∃ H, firstOk (stepDefC (valOf new) G.1 G.2 v) fs = .ok ⟨g, H⟩ := by
  unfold newX at h
  split at h
  · rename_i g' hg; cases h; exact ⟨g'.2, hg⟩
  · cases h

theorem ext_new {v : DefinitionVal} (hs : StepData (newX new fs G v) G.1.E en B') : Arith.Ext G.1.E G.1.B (G.1.E.snoc en) B' :=
  have ⟨H, _⟩ := newX_ok hs.get
  H.2

theorem run_new {v : DefinitionVal} (h : RunAt new fs n P G) (hn : (new v.name).isSome = true) (hs : StepData (newX new fs G v) G.1.E en B') :
    RunAt new fs (n + 1) (.defnInfo v :: P) (nextG G hs (ext_new hs)) := by
  obtain ⟨H, h⟩ := h
  obtain ⟨H', hx⟩ := newX_ok hs.get
  unfold RunAt
  rw [buildC, h]
  dsimp only
  split
  · rw [hx]
    exact run_of rfl
  · rename_i hv; rw [hv] at hn; cases hn

theorem natOn_eq (d : BlockData) (hl : d.cvs.length = 2) (P : List ConstantInfo) :
    IndBlock.decls (ι := natSig) (fun _ => d.iv) (fun _ c => ctorAt d c.val) (fun _ => d.rv) ++ P = blockOn d P := by
  rw [natDecls_eq d hl]; simp [blockOn]

theorem declsOn_eq (d : BlockData) (P : List ConstantInfo) : IndBlock.decls (IsOf d) (CsOf d) (RsOf d) ++ P = blockOn d P := by
  rw [decls_eq]; simp [blockOn]

/-- The same environment for an equal list of declarations. -/
def onDecls {Q Q' : List ConstantInfo} (hQ : Q = Q') (x : Except String (GEnv Q)) : Except String (GEnv Q') :=
  match x with
  | .ok g => .ok ⟨g.ζ, g.E, g.B, hQ ▸ g.henv, g.hwf⟩
  | .error e => .error e

theorem onDecls_ok {Q Q' : List ConstantInfo} {hQ : Q = Q'} {x : Except String (GEnv Q)} {a : GEnv Q'} (h : onDecls hQ x = .ok a) :
    ∃ g, x = .ok g ∧ a = ⟨g.ζ, g.E, g.B, hQ ▸ g.henv, g.hwf⟩ := by
  match x, h with
  | .ok g, h => exact ⟨g, rfl, (Except.ok.inj h).symm⟩
  | .error _, h => cases h

/-- The step for an inductive type. -/
def blockX (fs : List Nat) (G : GEnvK P) (d : BlockData) : Except String (GEnv (blockOn d P)) :=
  if hN : d.iv.name = ``Nat ∧ d.cvs.length = 2 then
    onDecls (natOn_eq d hN.2 P) (firstOk (fun f => stepNat (SlowW.wOff + f) G.1 d hN.2) fs)
  else onDecls (declsOn_eq d P) (firstOk (fun f => stepBlock (SlowW.wOff + f) G.1 d) fs)

theorem ext_block {d : BlockData} (hs : StepData (blockX fs G d) G.1.E en B') : Arith.Ext G.1.E G.1.B (G.1.E.snoc en) B' := by
  have hx := hs.get
  have key : ∀ a : GEnv (blockOn d P), blockX fs G d = .ok a → Arith.Ext G.1.E G.1.B a.E a.B := by
    intro a ha
    unfold blockX at ha
    split at ha
    all_goals
      obtain ⟨g, hg, rfl⟩ := onDecls_ok ha
      obtain ⟨_, h⟩ := firstOk_ok hg
      exact ext_stepBlockW h
  exact key _ hx

theorem splitCtors_map (cvs : List ConstructorVal) (iv : InductiveVal) (P : List ConstantInfo) :
    splitCtors (cvs.map .ctorInfo ++ .inductInfo iv :: P) = ⟨(cvs, .inductInfo iv :: P), rfl⟩ := by
  apply Subtype.ext
  induction cvs with
  | nil => rfl
  | cons c cvs ih =>
    show (splitCtors (.ctorInfo c :: (cvs.map .ctorInfo ++ .inductInfo iv :: P))).1 = _
    rw [splitCtors]
    generalize splitCtors (cvs.map .ctorInfo ++ .inductInfo iv :: P) = s at ih ⊢
    obtain ⟨⟨_, _⟩, _⟩ := s
    cases ih
    rfl

theorem run_block {d : BlockData} (h : RunAt new fs n P G) (hs : StepData (blockX fs G d) G.1.E en B') :
    RunAt new fs (n + 1) (blockOn d P) (nextG G hs (ext_block hs)) := by
  obtain ⟨H, h⟩ := h
  have key : ∀ (a : GEnv (blockOn d P)) (_ : blockX fs G d = .ok a) (hext : Arith.Ext G.1.E G.1.B a.E a.B),
      ∃ H, buildC new fs (n + 1) (.recInfo d.rv :: (d.cvs.map ConstantInfo.ctorInfo ++ .inductInfo d.iv :: P)) = .ok ⟨⟨a, G.2.next opsPar hext a.hwf⟩, H⟩ := by
    intro a ha hext
    unfold blockX at ha
    rw [buildC, splitCtors_map]
    dsimp only
    rw [h]
    dsimp only
    split at ha
    · rename_i hN
      obtain ⟨g, hg, rfl⟩ := onDecls_ok ha
      rw [dite_eq_left hN, withProof_ok hg]
      obtain ⟨_, hstep⟩ := firstOk_ok hg
      exact ⟨Good.cast (natOn_eq d hN.2 P) (good_stepBlockW H hstep), rfl⟩
    · rename_i hN
      obtain ⟨g, hg, rfl⟩ := onDecls_ok ha
      rw [dite_eq_right hN, withProof_ok hg]
      obtain ⟨_, hstep⟩ := firstOk_ok hg
      exact ⟨Good.cast (declsOn_eq d P) (good_stepBlockW H hstep), rfl⟩
  exact key _ hs.get _

end

/-! ## The whole program -/

/-- What `genB` does with the generated environment. -/
def genOn (u : UserSource) (b : FrontOK u.user → Bool) (G : GEnvK u.user.P) (H : Middle.Inline.Hyd.Prep.Good (valOf u.new) G.1) : Bool :=
  let fs := Middle.Inline.Hyd.envFuels none
  if hv : viewNamesB u.user.view u.user.names = true then
    match slotsCheckD G.1.henv G.1.hwf fs u.user.view (prepView u.user.view u.new) u.user.cfg with
    | .error _ => false
    | .ok ⟨⟨hpre, _, _⟩⟩ =>
      match firstOk (fun f => orErr "main term: not typed, or the new one is not equal by definition"
          (termsAt G.1.henv G.1.hwf f List.nil u.user.e u.main G.2)) fs with
      | .error _ => false
      | .ok ⟨(t, _), ht, _, hq⟩ =>
        have _ := H
        b ⟨⟨u.user.P, G.1.ζ, G.1.E, G.1.B, u.user.view, u.user.cfg, List.nil, u.user.e, t⟩, rfl, rfl, rfl, rfl, rfl,
          ⟨G.1.henv, G.1.hwf, viewAgrees_of_B hv, hpre, ht, hq.imp fun _ h => h.left⟩⟩
  else false

/-- **A check of the generated environment, evaluated on the data.** -/
theorem genB_of_run {u : UserSource} {b : FrontOK u.user → Bool} {G : GEnvK u.user.P}
    (h : RunAt u.new (Middle.Inline.Hyd.envFuels none) u.user.P.length u.user.P G) (hb : genOn u b G h.good = true) : genB u b = true := by
  obtain ⟨H, h⟩ := h
  unfold genOn at hb
  unfold genB frontGenC
  rw [h]
  dsimp only at hb ⊢
  split at hb
  · rename_i hv
    rw [dite_eq_left hv]
    split at hb
    · cases hb
    · rename_i hs
      rw [hs]
      dsimp only
      split at hb
      · cases hb
      · rename_i ht
        rw [ht]
        exact hb
  · cases hb

/-! ## The data and the theorems of a program -/

open Hydropus.Steps (us0 us1 natE addData addTheorem applyArgsT Item itemsOf Built stepItem natPos printE newest declsTy) in
/-- The steps for `u`, a constant or an application with the value `s`, below `name`. -/
def addSteps (name : Name) (uE : Lean.Expr) (s : UserSource) : MetaM Unit := do
  let fs := Middle.Inline.Hyd.envFuels none
  let fsE := mkApp (mkConst ``Middle.Inline.Hyd.envFuels) (mkApp (mkConst ``Option.none us0) (mkConst ``Nat))
  let newE := mkApp (mkConst ``UserSource.new) uE
  let P := s.user.P
  let refl (l : List Level) (ty a : Lean.Expr) := mkApp2 (mkConst ``Eq.refl l) ty a
  let tt := refl us1 (mkConst ``Bool) (mkConst ``Bool.true)
  let go : Middle.FrontProg.EnvLit.Gen.M Unit := do
    let mut b₀ : Built := ⟨List.nil, ⟨_, _, _, .nil, .nil⟩⟩
    let mut PE := mkApp (mkConst ``List.nil us0) (mkConst ``ConstantInfo)
    let mut ζE := mkConst ``Sigs.nil
    let mut EE := mkConst ``Env.nil
    let mut BE := Lean.Expr.lam `n (mkConst ``Name) (mkApp (mkConst ``Option.none us0) (mkApp (mkConst ``MBinding) (mkConst ``Sigs.nil))) .default
    let mut GE := mkConst ``nilG
    let mut i := 0
    let items := (itemsOf P.length P).reverse
    let mut len := P.length - items.length
    let mut run := mkApp3 (mkConst ``run_nil) newE fsE (natE len)
    for it in items do
      let .ok (_, b) := stepItem s.new fs b₀ it | throwError "the typed environment"
      i := i + 1
      let base := name ++ Name.mkSimple s!"n{i}"
      let p := natPos b₀
      let L := (← get).sig.size
      -- the terms of the item: the arguments of its theorems, the entry, the name table after it
      let (item, x, ext, runT, P', σ, en, ι, tab) ← match it, newest b.2.E with
        | .decl ci, en₀ =>
          let nl := ci.levelParams.length
          let tyE := mkApp3 (mkConst ``Metalean.Expr) ζE (natE nl) (natE 0)
          let isNew := (s.new ci.name).isSome
          let (type, mk, v) := match ci with
            | .defnInfo v => (``DefinitionVal, ``ConstantInfo.defnInfo, toExpr v)
            | .thmInfo v => (``TheoremVal, ``ConstantInfo.thmInfo, toExpr v)
            | .axiomInfo v => (``AxiomVal, ``ConstantInfo.axiomInfo, toExpr v)
            | .opaqueInfo v => (``OpaqueVal, ``ConstantInfo.opaqueInfo, toExpr v)
            | _ => (``Unit, ``Unit.unit, mkConst ``Unit.unit)
          if type == ``Unit then throwError "{ci.name}: outside a block"
          let v ← addData (base ++ `decl) (mkConst type) v
          let ciE := mkApp (mkConst mk) v
          let P' := mkApp3 (mkConst ``List.cons us0) (mkConst ``ConstantInfo) ciE PE
          let nameE := mkApp (mkConst ``ConstantInfo.name) ciE
          let (kind, en) ← match en₀ with
            | .type kind t =>
              let t ← addData (base ++ `typ) tyE (← printE p L t tyE)
              let c := if kind matches .axiom then ``Entry.axiom else ``Entry.opaque
              pure (kind, mkApp3 (mkConst c) ζE (natE nl) t)
            | .value t e =>
              let t ← addData (base ++ `typ) tyE (← printE p L t tyE)
              let e ← addData (base ++ `value) tyE (← printE p L e tyE)
              pure (ConstKind.def, mkApp4 (mkConst ``Entry.def) ζE (natE nl) t e)
            | _ => throwError "{ci.name}: no entry of a constant"
          let kindE := Middle.FrontProg.EnvLit.Gen.constKindE kind
          let σ := mkApp2 (mkConst ``Sig.const) kindE (natE nl)
          let tab := mkAppN (mkConst ``setC) #[ζE, BE, nameE, kindE, natE nl]
          let (x, ext, runT) := if isNew then (mkAppN (mkConst ``newX) #[PE, newE, fsE, GE, v], ``ext_new, ``run_new)
            else (mkAppN (mkConst ``declX) #[PE, fsE, GE, ciE], ``ext_decl, if ci.isDefinition then ``run_def else ``run_decl)
          pure ([(`ci, ciE), (`v, v)], x, ext, runT, P', σ, en, (none : Option Lean.Expr), tab)
        | .block d, .block I =>
          let iv ← addData (base ++ `ind) (mkConst ``InductiveVal) (toExpr d.iv)
          let cvs ← d.cvs.zipIdx.mapM fun (cv, i) => addData (base ++ `ctor ++ Name.mkSimple s!"c{i}") (mkConst ``ConstructorVal) (toExpr cv)
          let rv ← addData (base ++ `recr) (mkConst ``RecursorVal) (toExpr d.rv)
          let cvT := mkConst ``ConstructorVal
          let cvsE := cvs.foldr (fun a l => mkApp3 (mkConst ``List.cons us0) cvT a l) (mkApp (mkConst ``List.nil us0) cvT)
          let dE ← addData (base ++ `block) (mkConst ``BlockData) (mkApp3 (mkConst ``BlockData.mk) iv cvsE rv)
          let isNat := d.iv.name = ``Nat ∧ d.cvs.length = 2
          let ι ← if isNat then pure (mkConst ``natSig) else addData (base ++ `sig) (mkConst ``Metalean.IndSig) (mkApp (mkConst ``sigOf) dE)
          let ty := mkApp2 (mkConst ``Metalean.Inductive) ζE ι
          let I ← if isNat then pure (mkApp (mkConst ``natBlockM) ζE) else
            -- as in `printE`, a step with the limit of one declaration: the kernel's work on the items before it is in the same thread
            addData (base ++ `typ) ty (← withCurrHeartbeats (Middle.FrontProg.EnvLit.Gen.inductiveE L I ty))
          pure ([(`d, dE)],mkAppN (mkConst ``blockX) #[PE, fsE, GE, dE], ``ext_block, ``run_block, mkApp2 (mkConst ``blockOn) dE PE,
            mkApp (mkConst ``Sig.inductive) ι, mkApp3 (mkConst ``Entry.inductive) ζE ι I, some ι,
            mkApp3 (mkConst (if isNat then ``natBinds else ``bindsOf)) ζE BE dE)
        | .block d, _ => throwError "{d.iv.name}: no entry of an inductive type"
      let ζ' ← addData (base ++ `sigs) (mkConst ``Sigs) (mkApp2 (mkConst ``Sigs.snoc) ζE σ)
      let E' ← addData (base ++ `env) (mkApp (mkConst ``Env) ζ') (mkApp4 (mkConst ``Env.snoc) ζE σ EE en)
      let tabT := mkApp (mkConst ``Binds) ζ'
      let B' ← addData (base ++ `table) tabT tab
      let P' ← addData (base ++ `decls) declsTy P'
      -- the evaluation
      let dat := #[P', x, ζE, σ, EE, en, B']
      let hs ← addTheorem (base ++ `step) (mkAppN (mkConst ``StepData) dat) <| mkAppN (mkConst ``StepData.mk) <| dat ++
        #[tt, refl us1 (mkConst ``Sigs) ζ', refl us1 (mkApp (mkConst ``Env) ζE) EE, tt, refl us1 tabT B']
      let args := [(`P, PE), (`new, newE), (`fs, fsE), (`n, natE len), (`G, GE), (`σ, σ), (`en, en), (`B', B'), (`h, run), (`hs, hs)] ++ item
      let (extP, extT) ← applyArgsT ext args
      let hext ← addTheorem (base ++ `ext) extT extP
      let G' ← addData (base ++ `gen) (mkApp (mkConst ``GEnvK) P') <| mkAppN (mkConst ``putG) #[PE, P', GE, ζ', E', B',
        mkAppN (mkConst ``StepData.henv) (dat.push hs), mkAppN (mkConst ``StepData.hwf) (dat.push hs), hext]
      let (pf, _) ← applyArgsT runT args
      len := len + 1
      run ← addTheorem (base ++ `run) (mkAppN (mkConst ``RunAt) #[newE, fsE, natE len, P', G']) pf
      modify fun s => { s with pre := s.pre.push ζ', sig := s.sig.push σ, ind := s.ind.push ι }
      b₀ := b
      PE := P'
      ζE := ζ'
      EE := E'
      BE := B'
      GE := G'
    let PU := mkApp (mkConst ``FrontSrc.P) (mkApp (mkConst ``UserSource.user) uE)
    let G ← addData name (mkApp (mkConst ``GEnvK) PU) GE
    discard <| addTheorem (name ++ `run)
      (mkAppN (mkConst ``RunAt) #[newE, fsE, mkApp2 (mkConst ``List.length us0) (mkConst ``ConstantInfo) PU, PU, G]) run
  go.run' { pre := #[mkConst ``Sigs.nil] }

/-- `#io_steps x := u, c` adds the environment `x` of the source `u`, which `#io_source` made from the constant `c`, and the theorem `x.run`. -/
elab "#io_steps " x:ident " := " u:ident ", " c:ident : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  let un ← liftCoreM <| realizeGlobalConstNoOverload u
  let s ← liftCoreM <| (sourceOf {} (mkConst cn)).run'
  let name := (← getCurrNamespace) ++ x.getId
  liftTermElabM <| addSteps name (mkConst un) s.toUserSource

end Hydropus.IO.Instance
