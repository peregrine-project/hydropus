import NaturalModel.Er.Gen.Branch
import NaturalModel.Er.Gen.Ck
import NaturalModel.Er.Gen.Sim
import NaturalModel.Er.Gen.Rec
import NaturalModel.Er.Gen.NameFam
import NaturalModel.Struct3.EmitTLP

/-!
# A checker for the general erasure relation

`ckG fuel C e tb` compares a kernel term `e` with an emitted term `tb`. Its result is a derivation of
`ErG E X C e tb`, or an error; so every answer is correct by its type. It follows the two terms:

* the emitted term is reduced at its head by administrative steps (`simHN`: matchers and projection functions
  are inlined, `β`, a projection as a `case`);
* then a rule of `ErG` is chosen by the shapes of both terms (`shapeCk`);
* if no rule applies, the kernel term makes a step at its head (`headStep`), and the verified checker confirms
  the conversion;
* in a branch of a `case` the recursor at the scrutinee becomes the alternative at the fields (`cvG_branch`);
* a call through a marked variable is accepted if a recursive field is smaller by the guards (`subCk`), or if an
  instance of a given theorem proves that the arguments are smaller in a well-founded relation (`dcWf`).

The checker is incomplete: an error says nothing.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.ProgModel.SlowF (holds_of_toBool checkTypedP)
open EraseProof.ProgModel.SlowW (recSel)
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK.GP (lams)
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)
open NaturalModel.Struct3.WfFix (Γ3 indTy)

/-! ## Results -/

/-- `Ck P`: a derivation of `P` or an error. A notation, so that `do` finds the monad. -/
scoped macro "Ck " p:term:max : term => `(Except Metalean.Frontend.Failure (PLift $p))

def noCk {α : Type} : Except Metalean.Frontend.Failure α := .error .internal

def decCk (P : Prop) [Decidable P] : Ck P := if h : P then .ok ⟨h⟩ else noCk

/-- The first result, or else the second. -/
def orCk {α : Type} (a : Except Metalean.Frontend.Failure α) (b : Unit → Except Metalean.Frontend.Failure α) :
    Except Metalean.Frontend.Failure α :=
  match a with
  | .ok x => .ok x
  | .error _ => b ()

/-- The first result for the elements of a list. -/
def anyCk {α β : Type} (f : α → Except Metalean.Frontend.Failure β) : List α → Except Metalean.Frontend.Failure β
  | [] => noCk
  | a :: as => orCk (f a) fun _ => anyCk f as

def eqLB (a b : LBTerm) : Ck (a = b) := if h : lbEqB a b = true then .ok ⟨lbEqB_sound h⟩ else noCk

variable {ζ : Sigs} {E : Env ζ} {ρ : RParams} {N : Names ζ} {A : AllowG ζ}

/-- **The proofs that a recursion on a well-founded relation needs**, closed terms: `t`, the principle of
induction from `W` in the context `α : Sort u, C : α → Sort v, r : α → α → Prop`; `C` and `h : W`, as functions of
the arguments of the definition; `lems`, theorems with the number of their arguments, whose instances at
variables prove that the calls are smaller. The checker confirms all of them. -/
structure WfData (ζ : Sigs) where
  u : Level 0
  v : Level 0
  W : Expr ζ 0 3
  t : Expr ζ 0 0
  C : Expr ζ 0 0
  h : Expr ζ 0 0
  lems : List (Nat × Expr ζ 0 0)

variable (E ρ N A) in
/-- What the checker is given: the environment, the declarations and the kept heads. -/
structure CkS where
  hE : EnvWF E
  fl : ρ.fl = defaultFlags
  ev : EvClosed ρ
  const : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (z : ZPat nl), Ck (A.const η z)
  ctor : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (z : ZPat ι.nlevels), Ck (A.ctor η z)
  cas : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (z : ZPat ι.nlevels), Ck (A.cas η z)
  quot : ∀ η : Head ζ .quot, Ck (A.quot η)
  /-- The constants of λ□ that are inlined: matchers and projection functions. -/
  inl : Kername → Bool
  /-- The proofs for the measures by a well-founded relation. -/
  wfs : List (WfData ζ) := List.nil

/-! ## Administrative steps -/

/-- A term with the administrative steps that lead to it. -/
abbrev SimTo (ρ : RParams) (m : Nat) (t : LBTerm) : Type := { t' : LBTerm // SimE ρ m t t' }

def hvalCk (ρ : RParams) (m : Nat) : (a : LBTerm) → Ck (HVal ρ m a)
  | .box => .ok ⟨.box⟩
  | .bvar i => do let ⟨h⟩ ← decCk (i < m); pure ⟨.bvar h⟩
  | .lambda .anon b => do let ⟨h⟩ ← decCk (closedn m (.lambda .anon b) = true); pure ⟨.lam h⟩
  | .construct i c .nil => do
    let ⟨h⟩ ← decCk (lbAtom ρ.fl ρ.lenv (.construct i c List.nil) = true); pure ⟨.ctor h⟩
  | _ => noCk

/-- The body of an inlined constant. -/
def simDelta (ρ : RParams) (inl : Kername → Bool) (m : Nat) (k : Kername) : SimTo ρ m (.const k) :=
  if inl k then
    match hl : lookupConst ρ.lenv k with
    | some cb =>
      match hb : cb.cst_body with
      | some b => if hc : closedn 0 b = true then ⟨b, .delta hl hb hc⟩ else ⟨_, .refl _⟩
      | none => ⟨_, .refl _⟩
    | none => ⟨_, .refl _⟩
  else ⟨_, .refl _⟩

/-- An argument: an inlined constant is unfolded, so that `β` finds a value. -/
def simArg (ρ : RParams) (inl : Kername → Bool) (m : Nat) : (a : LBTerm) → SimTo ρ m a
  | .const k => simDelta ρ inl m k
  | a => ⟨a, .refl a⟩

/-- An application whose function is in head form. -/
def simApp (ρ : RParams) (inl : Kername → Bool) (m : Nat)
    (rec : (t : LBTerm) → SimTo ρ m t) (a : LBTerm) : (g : LBTerm) → SimTo ρ m (.app g a)
  | .lambda .anon b =>
    let ⟨a', ha⟩ := simArg ρ inl m a
    match hvalCk ρ m a' with
    | .ok ⟨h⟩ =>
      let ⟨t, ht⟩ := rec (instAt a' 0 b)
      ⟨t, ((SimE.app (.refl _) ha).trans (.beta h)).trans ht⟩
    | .error _ => ⟨.letIn .anon a' b, (SimE.app (.refl _) ha).trans .betaLet⟩
  | g => ⟨.app g a, .refl _⟩

/-- **The head form** of an emitted term. -/
def simHN (ρ : RParams) (hfl : ρ.fl = defaultFlags) (hcl : EvClosed ρ) (inl : Kername → Bool) (m : Nat) :
    Nat → (t : LBTerm) → SimTo ρ m t
  | 0, t => ⟨t, .refl t⟩
  | f + 1, .app g a =>
    let ⟨g', hg⟩ := simHN ρ hfl hcl inl m f g
    let ⟨t, ht⟩ := simApp ρ inl m (simHN ρ hfl hcl inl m f) a g'
    ⟨t, (SimE.app hg (.refl a)).trans ht⟩
  | f + 1, .const k =>
    let ⟨b, hb⟩ := simDelta ρ inl m k
    match b, hb with
    | .const k', hb => ⟨.const k', hb⟩
    | b, hb => let ⟨t, ht⟩ := simHN ρ hfl hcl inl m f b; ⟨t, hb.trans ht⟩
  | _ + 1, .proj p c =>
    match hd : ctorIsPropParsDecl ρ.lenv p.indType 0 with
    | some (false, np, cd) =>
      if h : np = p.paramCount ∧ p.fieldIdx < cd.nargs ∧ closedn m c = true then
        ⟨_, SimE.proj (ns := List.replicate cd.nargs .anon) hfl hcl (by rw [hd, h.1]) (List.length_replicate ..)
          h.2.1 h.2.2⟩
      else ⟨_, .refl _⟩
    | _ => ⟨_, .refl _⟩
  | _ + 1, t => ⟨t, .refl t⟩

/-- The head and the arguments of an emitted application. -/
def unLB : LBTerm → List LBTerm → LBTerm × List LBTerm
  | .app f a, as => unLB f (a :: as)
  | t, as => (t, as)

/-- The head and the arguments of a kernel application. -/
def unE {n : Nat} : Expr ζ 0 n → List (Expr ζ 0 n) → Expr ζ 0 n × List (Expr ζ 0 n)
  | .app f a, as => unE f (a :: as)
  | t, as => (t, as)

/-! ## Steps of the kernel term -/

/-- The right side of the computation rule if the major premise is a constructor of the same block. -/
def iotaOf (E : Env ζ) {n : Nat} (l : Level 0) : (p q : Σ ι, Head ζ (.inductive ι)) → q = p →
    (Fin p.1.nlevels → Level 0) → (Fin p.1.nparams → Expr ζ 0 n) → (Fin p.1.nsorts → Expr ζ 0 n) →
    ((s : Fin p.1.nsorts) → Fin (p.1.nctors s) → Expr ζ 0 n) → (s : Fin q.1.nsorts) → (c : Fin (q.1.nctors s)) →
    (Fin (q.1.ctors s c).nfields → Expr ζ 0 n) → (Fin (q.1.ctors s c).nrecFields → Expr ζ 0 n) → Expr ζ 0 n
  | p, _, rfl => fun ls ps ms mins s c fds rs => (E.get p.2).block.iotaRhs p.2 ls l ps ms mins s c fds rs

/-- One step at the head of a kernel term. It is a proposal: the conversion is checked. -/
def headStep (E : Env ζ) {n : Nat} : Expr ζ 0 n → Option (Expr ζ 0 n)
  | .app (.lam _ b) a => some (b.subst (Subst.id.extend a))
  | .app g a => (headStep E g).map (.app · a)
  | @Expr.const _ _ _ .def _ η ls => some (((E.get η).defValue{ls}).wkClosed)
  | .letE _ v b => some (b.subst (Subst.id.extend v))
  | @Expr.recr _ _ _ ι η s ls l ps ms mins is maj =>
    match maj with
    | @Expr.ctor _ _ _ ι' η' s' c _ _ fds rs =>
      if h : (⟨ι', η'⟩ : Σ ι, Head ζ (.inductive ι)) = ⟨ι, η⟩ then
        some (iotaOf E l ⟨ι, η⟩ ⟨ι', η'⟩ h ls ps ms mins s' c fds rs)
      else none
    | maj => (headStep E maj).map (.recr η s ls l ps ms mins is)
  | _ => none

/-! ## Conversion under guards -/

section cv

variable (hE : EnvWF E) {n : Nat} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n)

def cvG (a b : Expr ζ 0 n) : Ck (CvG E Γ G a b) :=
  match cvCk hE Γ a b with
  | .ok h => .ok ⟨h.down.elim fun _ h => .defeq h⟩
  | .error e => .error e

/-- One of the guards, with its proof of membership. -/
def guardsOf (G : Guards ζ n) : List { p : Expr ζ 0 n × Expr ζ 0 n // p ∈ G } := G.attach

/-- Conversion by the checker, or through one guard. -/
def cvBy (a b : Expr ζ 0 n) : Ck (CvG E Γ G a b) :=
  orCk (cvG hE Γ G a b) fun _ => anyCk (fun ⟨p, hp⟩ => do
    let ⟨h₁⟩ ← cvG hE Γ G a p.1
    let ⟨h₂⟩ ← cvG hE Γ G p.2 b
    let ⟨ha⟩ ← typedCk hE Γ p.1
    let ⟨hb⟩ ← typedCk hE Γ p.2
    pure ⟨.trans h₁ (.trans (.guard hp ha hb) h₂)⟩) (guardsOf G)

end cv

/-! ## Structurally smaller terms -/

section sub

variable (hE : EnvWF E) {n : Nat} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) {ι : IndSig} (η : Head ζ (.inductive ι))
  (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)

/-- The fields of a constructor of the block `η`. -/
structure Fields (ζ : Sigs) (n : Nat) (p : Σ ι, Head ζ (.inductive ι)) where
  s : Fin p.1.nsorts
  c : Fin (p.1.nctors s)
  fds : Fin (p.1.ctors s c).nfields → Expr ζ 0 n
  rs : Fin (p.1.ctors s c).nrecFields → Expr ζ 0 n

/-- The fields, if the term is a constructor of the block `η`. -/
def fieldsOf : Expr ζ 0 n → Option (Fields ζ n ⟨ι, η⟩)
  | @Expr.ctor _ _ _ ι' η' s c _ _ fds rs =>
    if h : (⟨ι', η'⟩ : Σ ι, Head ζ (.inductive ι)) = ⟨ι, η⟩ then some (h ▸ ⟨s, c, fds, rs⟩) else none
  | _ => none

/-- `SubT` with the sort and the indices of the smaller term given. -/
theorem subT_at {s s' : Fin ι.nsorts} (h : s' = s) {is' : Fin (ι.nindices s') → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {t t' : Expr ζ 0 n} {y : IxTm ζ ι n}
    (hi : ∀ i, CvG E Γ G (is i) (is' (Fin.cast (by rw [h]) i))) (ht : CvG E Γ G t t')
    (hs : SubT E Γ G η ls ps (⟨s', is'⟩, t') y) : SubT E Γ G η ls ps (⟨s, is⟩, t) y := by
  subst h
  exact .conv hi ht hs

/-- **A term is smaller**: a recursive field of a constructor to which the guards make `y` equal, at the last
arguments of the term, or smaller than such a field. -/
def subCk : Nat → (x y : IxTm ζ ι n) → Ck (SubT E Γ G η ls ps x y)
  | 0, _, _ => noCk
  | fuel + 1, ⟨⟨s, is⟩, t⟩, ⟨⟨sy, iy⟩, y⟩ => anyCk (fun ⟨p, _⟩ =>
      match fieldsOf η p.2 with
      | none => noCk
      | some ⟨s', c, fds, rs⟩ =>
        if hs : s' = sy then do
          let c : Fin (ι.nctors sy) := hs ▸ c
          let fds : Fin (ι.ctors sy c).nfields → Expr ζ 0 n := by subst hs; exact fds
          let rs : Fin (ι.ctors sy c).nrecFields → Expr ζ 0 n := by subst hs; exact rs
          let ⟨hy⟩ ← cvBy hE Γ G y (.ctor η sy c ls ps fds rs)
          let ⟨hok⟩ ← ctxCk hE Γ
          let ⟨T, hT⟩ ← (recSel 400).infer hE hok (.ctor η sy c ls ps fds rs)
          let ⟨l, hl⟩ ← (recSel 400).checkIsType hE hok T
          let ⟨h0⟩ ← decCk (l.eval ν0 ≠ 0)
          let ⟨h₀⟩ ← substCk hE (((E.get η).block.params ++ ((E.get η).block.ctors sy c).ordinaryTele){ls}) Γ
            (Fin.append ps fds)
          let ⟨hix⟩ ← allCk fun i => cvBy hE Γ G (iy i) (((E.get η).block.ctors sy c).targetIndex ls ps fds i)
          let step (f : Fin (ι.ctors sy c).nrecFields) (ts : Fin ((ι.ctors sy c).recursiveArity f) → Expr ζ 0 n) :
              Ck (SubT E Γ G η ls ps (⟨(ι.ctors sy c).recursiveTarget f, fun i =>
                (((((E.get η).block.ctors sy c).recursive f).indices i){ls}).subst
                  (Fin.append (Fin.append ps fds) ts)⟩, (rs f).apps ts) (⟨sy, iy⟩, y)) := do
            let ⟨h₁⟩ ← substCk hE (((E.get η).block.params ++ ((E.get η).block.ctors sy c).ordinaryTele ++
              (((E.get η).block.ctors sy c).recursive f).tele){ls}) Γ (Fin.append (Fin.append ps fds) ts)
            pure ⟨.step (y := (⟨sy, iy⟩, y)) c fds rs f ts T l hT hl h0 hy h₀ h₁ hix⟩
          anyCk (fun f : Fin (ι.ctors sy c).nrecFields => do
            let as := (unE t List.nil).2
            let k := (ι.ctors sy c).recursiveArity f
            let ts : Fin k → Expr ζ 0 n := fun i => as.getD (as.length - k + i.val) (.sort .zero)
            let ⟨hf⟩ ← step f ts
            orCk (do
                let ⟨e⟩ ← decCk ((ι.ctors sy c).recursiveTarget f = s)
                let ⟨ht⟩ ← cvBy hE Γ G t ((rs f).apps ts)
                let ⟨hi⟩ ← allCk fun i => cvBy hE Γ G (is i) _
                pure ⟨subT_at Γ G η ls ps e hi ht hf⟩)
              fun _ => do
                let ⟨h⟩ ← subCk fuel ⟨⟨s, is⟩, t⟩ _
                pure ⟨.trans h hf⟩) (List.finRange _)
        else noCk) (guardsOf G)

end sub

/-! ## Calls -/

/-- A list as a tuple. -/
def tup {α : Type} (l : List α) (d : α) (k : Nat) : Fin k → α := fun i => l.getD i.val d

theorem ofFn_tup {α : Type} (l : List α) (d : α) {k : Nat} (h : l.length = k) : List.ofFn (tup l d k) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [tup, List.getD_eq_getElem?_getD, h₂]

/-- The typed applications of `f` to `k` variables. -/
def varApps (hE : EnvWF E) {n : Nat} (Γ : Ctx ζ 0 0 n) (f : Expr ζ 0 n) : Nat → List (Expr ζ 0 n)
  | 0 => f :: List.nil
  | k + 1 => (varApps hE Γ f k).flatMap fun g => (List.finRange n).filterMap fun v =>
      if (typedCk hE Γ (.app g (.var v))).toBool then some (.app g (.var v)) else none

/-- **The arguments of a call are smaller** in the relation of `l`, by an instance of a theorem of `d`. The
current value may be replaced along a guard. -/
def dcWf (hE : EnvWF E) {n : Nat} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) (l : WfLab ζ) (d : WfData ζ) (i j K : Nat)
    (prm cur as : List (Expr ζ 0 n)) : Ck (DcG E Γ G ⟨.wf l, i, K, prm, j, cur⟩ as) := do
  let σ' : Subst ζ 0 (l.k i) n := tup (prm ++ as) (.sort .zero) _
  let σ : Subst ζ 0 (l.k j) n := tup (prm ++ cur) (.sort .zero) _
  let C := d.C.wkClosed.appList (List.ofFn σ)
  let h := d.h.wkClosed.appList (List.ofFn σ)
  let r := (l.r j).subst σ
  let x := (l.arg i).subst σ'
  let y := (l.arg j).subst σ
  let ⟨h₁⟩ ← decCk ((prm ++ as).length = l.k i)
  let ⟨h₂⟩ ← decCk ((prm ++ cur).length = l.k j)
  let ⟨ho'⟩ ← ctxCk hE (l.Θ i)
  let ⟨ho⟩ ← ctxCk hE (l.Θ j)
  let ⟨hσ'⟩ ← substCk hE (l.Θ i) Γ σ'
  let ⟨hσ⟩ ← substCk hE (l.Θ j) Γ σ
  let ⟨tr'⟩ ← typedCk hE (l.Θ i) (l.r i)
  let ⟨tr⟩ ← typedCk hE (l.Θ j) (l.r j)
  let ⟨tα'⟩ ← typedCk hE (l.Θ i) (l.α i)
  let ⟨tα⟩ ← typedCk hE (l.Θ j) (l.α j)
  let ⟨ta'⟩ ← tyCk hE (l.Θ i) (l.arg i) (l.α i)
  let ⟨ta⟩ ← tyCk hE (l.Θ j) (l.arg j) (l.α j)
  let ⟨eα⟩ ← cvBy hE Γ G ((l.α i).subst σ') ((l.α j).subst σ)
  let ⟨er⟩ ← cvBy hE Γ G ((l.r i).subst σ') r
  let ⟨ht⟩ ← tyCk hE .nil d.t (indTy d.u d.v d.W)
  let ⟨hW⟩ ← typedCk hE (Γ3 d.u d.v) d.W
  let ⟨hτ⟩ ← substCk hE (Γ3 d.u d.v) Γ (Fin.snoc (α := fun _ => Expr ζ 0 n) (Fin.snoc (α := fun _ => Expr ζ 0 n)
    (Fin.snoc (α := fun _ => Expr ζ 0 n) Fin.elim0 ((l.α j).subst σ)) C) r)
  let ⟨hh⟩ ← tyCk hE Γ h (d.W.subst (Fin.snoc (α := fun _ => Expr ζ 0 n) (Fin.snoc (α := fun _ => Expr ζ 0 n)
    (Fin.snoc (α := fun _ => Expr ζ 0 n) Fin.elim0 ((l.α j).subst σ)) C) r))
  let ⟨tA⟩ ← typedCk hE Γ (.app (.app r x) y)
  let ⟨er'⟩ ← cvBy hE Γ G (.app r x) (.app r x)
  anyCk (fun y' => do
    let ⟨ey⟩ ← cvBy hE Γ G y y'
    let ⟨tA'⟩ ← typedCk hE Γ (.app (.app r x) y')
    anyCk (fun lem => anyCk (fun pr => do
        let ⟨hp⟩ ← tyCk hE Γ pr (.app (.app r x) y')
        pure ⟨.wf l i j K prm cur as σ' σ d.u d.v d.W d.t C h pr (.app (.app r x) y') (ofFn_tup _ _ h₁)
          (ofFn_tup _ _ h₂) ho' ho hσ' hσ tr' tr tα' tα ta' ta eα er ht hW hτ hh hp (.app tA' tA er' ey.symm)⟩)
      (varApps hE Γ lem.2.wkClosed lem.1)) d.lems) (y :: G.map (·.2))

/-- **The arguments of a call are smaller.** The proofs for a measure by a relation are in `wfs`. -/
def dcCk (hE : EnvWF E) (wfs : List (WfData ζ)) {n : Nat} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) :
    (μ : Mark ζ (Lab ζ) n) → (as : List (Expr ζ 0 n)) → Ck (DcG E Γ G μ as)
  | ⟨.str l, i, K, prm, j, cur⟩, as => do
    let σ' : Subst ζ 0 (l.k i) n := tup (prm ++ as) (.sort .zero) _
    let σ : Subst ζ 0 (l.k j) n := tup (prm ++ cur) (.sort .zero) _
    let ⟨h₁⟩ ← decCk ((prm ++ as).length = l.k i)
    let ⟨h₂⟩ ← decCk ((prm ++ cur).length = l.k j)
    let ⟨ho'⟩ ← ctxCk hE (l.Θ i)
    let ⟨ho⟩ ← ctxCk hE (l.Θ j)
    let ⟨hσ'⟩ ← substCk hE (l.Θ i) Γ σ'
    let ⟨hσ⟩ ← substCk hE (l.Θ j) Γ σ
    let ⟨tp'⟩ ← allCk fun p => typedCk hE (l.Θ i) (l.par i p)
    let ⟨ti'⟩ ← allCk fun p => typedCk hE (l.Θ i) (l.ix i p)
    let ⟨tm'⟩ ← typedCk hE (l.Θ i) (l.maj i)
    let ⟨tp⟩ ← allCk fun p => typedCk hE (l.Θ j) (l.par j p)
    let ⟨ti⟩ ← allCk fun p => typedCk hE (l.Θ j) (l.ix j p)
    let ⟨tm⟩ ← typedCk hE (l.Θ j) (l.maj j)
    let ⟨hp⟩ ← allCk fun p => cvBy hE Γ G ((l.par i p).subst σ') ((l.par j p).subst σ)
    let ⟨hs⟩ ← subCk hE Γ G l.η l.ls (fun p => (l.par j p).subst σ) (G.length + 1)
      (⟨l.so i, fun p => (l.ix i p).subst σ'⟩, (l.maj i).subst σ')
      (⟨l.so j, fun p => (l.ix j p).subst σ⟩, (l.maj j).subst σ)
    pure ⟨.str l i j K prm cur as σ' σ (ofFn_tup _ _ h₁) (ofFn_tup _ _ h₂) ho' ho hσ' hσ tp' ti' tm' tp ti tm
      hp hs⟩
  | ⟨.wf l, i, K, prm, j, cur⟩, as => anyCk (fun d => dcWf hE Γ G l d i j K prm cur as) wfs

end NaturalModel.E4.Gen
