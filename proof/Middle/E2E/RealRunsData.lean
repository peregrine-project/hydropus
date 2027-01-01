import Middle.E2E.RealRuns
import NaturalModel.Er.Gen.KleeneAccept

/-!
# From runs of the source to the Lean function, for types of data

`RunsToD P c a b f`: the constant `c : A → B` of the program `P` is a definition, and the source semantics takes `c x` to a value of `f x`, for each
element `x` of `A`. The model and its environment do not occur in it.

* `DTy.srcE`: an element as a source term. `DTy.IsVal`: the values of the source of an element.
* `DTy.Decides`: the source semantics decides the predicates of the subtypes. It holds for types without subtypes (`DTy.Decides.of_plain`).
* `conv_of_runD`: a run of the source gives an equation in each environment of the program.
* `denotes_of_runsD`: `RunsToD` gives the premise `Denotes` of the end theorem.
-/

set_option autoImplicit false

namespace KleeneReal
universe u
open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq EraseProof.ProgModel.Gen
open Metalean (EnvWF Env Sigs Head Defeq TypeEq)
open EraseProof.Test.NVL (nSig nBlock mN mN_typed)
open NaturalModel.E4.Gen (falsum)
open Middle.Feat.WF (noProjB)

/-! ## Elements as terms of the source -/

abbrev nilE (T : Lean.Expr) : Lean.Expr := .app (.const ``List.nil (.zero :: .nil)) T
abbrev consE (T x l : Lean.Expr) : Lean.Expr := .app (.app (.app (.const ``List.cons (.zero :: .nil)) T) x) l
abbrev pairE (S T x y : Lean.Expr) : Lean.Expr := .app (.app (.app (.app (.const ``Prod.mk (.zero :: .zero :: .nil)) S) T) x) y
abbrev subE (T p x q : Lean.Expr) : Lean.Expr := .app (.app (.app (.app (.const ``Subtype.mk (.succ .zero :: .nil)) T) p) x) q

/-- `∀ P : Prop, P → P`. -/
def trueE : Lean.Expr := .forallE `P (.sort .zero) (.forallE `a (.bvar 0) (.bvar 1) .default) .default
/-- Its proof. -/
def trueI : Lean.Expr := .lam `P (.sort .zero) (.lam `a (.bvar 0) (.bvar 0) .default) .default
/-- `∀ P : Prop, P`. -/
def falseE : Lean.Expr := .forallE `P (.sort .zero) (.bvar 0) .default

/-- The type as a source term. -/
def DTy.tyE : {X : Type} → DTy X → Lean.Expr
  | _, .nat => .const ``Nat .nil
  | _, .bool => .const ``Bool .nil
  | _, .list a => .app (.const ``List (.zero :: .nil)) a.tyE
  | _, .prod a b => .app (.app (.const ``Prod (.zero :: .zero :: .nil)) a.tyE) b.tyE
  | _, .sub a s _ _ => .app (.app (.const ``Subtype (.succ .zero :: .nil)) a.tyE) s.p

def listE {Y : Type} (T : Lean.Expr) (e : Y → Lean.Expr) : List Y → Lean.Expr
  | .nil => nilE T
  | .cons y l => consE T (e y) (listE T e l)

def boolE : Bool → Lean.Expr
  | false => .const ``Bool.false .nil
  | true => .const ``Bool.true .nil

/-- The proof of the predicate at the term `x`. -/
def SubSpec.proof (s : SubSpec) (x : Lean.Expr) : Lean.Expr := .app (.app (.const s.yes .nil) x) trueI

/-- **An element as a source term**: a literal, or constructors. -/
def DTy.srcE : {X : Type} → DTy X → X → Lean.Expr
  | _, .nat => fun k => .lit (.natVal k)
  | _, .bool => boolE
  | _, .list a => listE a.tyE a.srcE
  | _, .prod a b => fun p => pairE a.tyE b.tyE (a.srcE p.1) (b.srcE p.2)
  | _, .sub a s _ _ => fun x => subE a.tyE s.p (a.srcE x.1) (s.proof (a.srcE x.1))

/-- The values of a list whose elements have the values `R`. -/
inductive ListVal {Y : Type} (T : Lean.Expr) (R : Lean.Expr → Y → Prop) : Lean.Expr → List Y → Prop
  | nil : ListVal T R (nilE T) .nil
  | cons {x v : Lean.Expr} {y : Y} {l : List Y} : R x y → ListVal T R v l → ListVal T R (consE T x v) (y :: l)

/-- **`v` is a value of the source of the element `x`.** A number has several: literals and successors. An element of a subtype has any proof. -/
def DTy.IsVal : {X : Type} → DTy X → Lean.Expr → X → Prop
  | _, .nat => IsNum
  | _, .bool => fun v b => v = boolE b
  | _, .list a => ListVal a.tyE a.IsVal
  | _, .prod a b => fun v p => ∃ x y, v = pairE a.tyE b.tyE x y ∧ a.IsVal x p.1 ∧ b.IsVal y p.2
  | _, .sub a s _ _ => fun v p => ∃ x q, v = subE a.tyE s.p x q ∧ a.IsVal x p.1

theorem DTy.srcE_val : ∀ {X : Type} (a : DTy X) (x : X), a.IsVal (a.srcE x) x
  | _, .nat, k => .lit k
  | _, .bool, _ => rfl
  | _, .list a, l => by
    show ListVal _ _ (listE _ _ l) l
    induction l with
    | nil => exact .nil
    | cons y l ih => exact .cons (a.srcE_val y) ih
  | _, .prod a b, p => ⟨_, _, rfl, a.srcE_val p.1, b.srcE_val p.2⟩
  | _, .sub a _ _ _, p => ⟨_, _, rfl, a.srcE_val p.1⟩

/-- The type has no subtype in it. -/
def DTy.plainB : {X : Type} → DTy X → Bool
  | _, .nat => true
  | _, .bool => true
  | _, .list a => a.plainB
  | _, .prod a b => a.plainB && b.plainB
  | _, .sub _ _ _ _ => false

/-- **The source semantics decides the Lean predicates of the subtypes**: it takes `dec x` to `∀ P : Prop, P → P` if `Q x` holds, and else to
`∀ P : Prop, P`. This says nothing about the predicate `p` of the source. That `Q` agrees with `p` follows only with the check `realAcceptD`, which types
the proofs of the program that `dec x` and `p x` are equivalent (`DTy.At`); see `sub_agree` in `RealDataInj.lean`. -/
def DTy.Decides (P : List ConstantInfo) : {X : Type} → DTy X → Prop
  | _, .nat => True
  | _, .bool => True
  | _, .list a => a.Decides P
  | _, .prod a b => a.Decides P ∧ b.Decides P
  | _, .sub a s Q _ => a.Decides P ∧ noProjB s.p = true ∧ (∀ x, Q x → Runs P (.app (.const s.dec .nil) (a.srcE x)) trueE) ∧
      ∀ x, ¬ Q x → Runs P (.app (.const s.dec .nil) (a.srcE x)) falseE

theorem DTy.Decides.of_plain {P : List ConstantInfo} : ∀ {X : Type} {a : DTy X}, a.plainB = true → a.Decides P
  | _, .nat, _ => trivial
  | _, .bool, _ => trivial
  | _, .list a, h => DTy.Decides.of_plain (a := a) h
  | _, .prod a b, h => by
    simp only [DTy.plainB, Bool.and_eq_true] at h
    exact ⟨DTy.Decides.of_plain h.1, DTy.Decides.of_plain h.2⟩

theorem DTy.tyE_noProj {P : List ConstantInfo} : ∀ {X : Type} {a : DTy X}, a.Decides P → noProjB a.tyE = true
  | _, .nat, _ => rfl
  | _, .bool, _ => rfl
  | _, .list a, h => by simp [DTy.tyE, noProjB, DTy.tyE_noProj (a := a) h]
  | _, .prod a b, h => by simp [DTy.tyE, noProjB, DTy.tyE_noProj h.1, DTy.tyE_noProj h.2]
  | _, .sub a _ _ _, h => by simp [DTy.tyE, noProjB, DTy.tyE_noProj h.1, h.2.1]

/-! ## The translation to the environment -/

section tr
variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo} {ids : Name → InductiveId}

theorem trLv0 : TrLevels .nil .nil 0 = some Fin.elim0 := by
  simp only [TrLevels, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, List.length_nil, ↓reduceDIte, Option.some.injEq]
  funext x; exact x.elim0

theorem trLv1 : TrLevels .nil (.zero :: .nil) 1 = some lls := by
  simp only [TrLevels, List.mapM_cons, List.mapM_nil, TrLevel]
  refine congrArg some (funext fun i => ?_)
  match i with
  | ⟨0, _⟩ => rfl

theorem trLv1' : TrLevels .nil (.succ .zero :: .nil) 1 = some fun _ => .succ .zero := by
  simp only [TrLevels, List.mapM_cons, List.mapM_nil, TrLevel]
  refine congrArg some (funext fun i => ?_)
  match i with
  | ⟨0, _⟩ => rfl

theorem trLv2 : TrLevels .nil (.zero :: .zero :: .nil) 2 = some ![.zero, .zero] := by
  simp only [TrLevels, List.mapM_cons, List.mapM_nil, TrLevel]
  refine congrArg some (funext fun i => ?_)
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- A saturated head with translated arguments. -/
theorem tr_spine {c : Name} {us : List Level} {b : MBinding ζ} {t : Metalean.Expr ζ 0 0} (hB : B c = some b) (hs : b.isSpecial = true)
    {as : List Lean.Expr} {as' : List (Metalean.Expr ζ 0 0)} (h : List.Forall₂ (TrM E B .nil .nil .nil) as as')
    (ht : SatTr E .nil b us as' t) : TrM E B .nil .nil .nil (mkAppN (.const c us) as.toArray) t := by
  refine TrM.special hB hs h.length_eq (fun i a a' h1 h2 => ?_) ht
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 h2
  exact (List.forall₂_iff_get.1 h).2 i hi hi'

/-- **Inversion**: the translation of a saturated constructor, with its levels. -/
theorem ctor_tr_inv {C : Name} {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ 0 0} {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {order : List Nat} {ls : Fin ι.nlevels → Metalean.Level 0} (hB : B C = some (.ctor η s k order))
    (hlen : as.length = ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)) (hls : TrLevels .nil us ι.nlevels = some ls)
    (h : TrM E B .nil .nil .nil (mkAppN (.const C us) as.toArray) t) :
    ∃ (ps : Fin ι.nparams → Metalean.Expr ζ 0 0) (fds : Fin (ι.ctors s k).nfields → Metalean.Expr ζ 0 0)
      (recFds : Fin (ι.ctors s k).nrecFields → Metalean.Expr ζ 0 0) (fs : List (Metalean.Expr ζ 0 0)), t = .ctor η s k ls ps fds recFds ∧
      (∀ (i : Nat) a a', as[i]? = some a → (List.ofFn ps ++ fs)[i]? = some a' → TrM E B .nil .nil .nil a a') ∧
      ∀ o : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields), ∃ j a, order[o.val]? = some j ∧ fs[j]? = some a ∧ Fin.append fds recFds o = a := by
  obtain ⟨as', hl, hargs, hsat⟩ := TrM.special_inv hB rfl h
  cases hsat with
  | ctorEta _ hlt => omega
  | ctorSat ps fs rest fds recFds hls' hfs _ hperm =>
    have hrest : rest = .nil := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_ofFn] at hl
      omega
    subst hrest
    rw [hls] at hls'
    cases hls'
    refine ⟨ps, fds, recFds, fs, Metalean.Expr.appList_nil _, fun i a a' h1 h2 => hargs i a a' h1 ?_, hperm⟩
    simpa using h2

theorem not_special {c : Name} (h : cstB B c = true) {e : Lean.Expr} (he : e.getAppFn = .const c .nil) : ¬ SpecialHead B e := by
  rintro ⟨c', us, b, h1, h2, h3⟩
  rw [he] at h1
  cases h1
  unfold cstB at h
  rw [h2] at h
  cases b <;> first | (cases h3; done) | simp at h

theorem trueE_tr : TrM E B .nil .nil .nil trueE verum := .forallE (.sort rfl) (.forallE (.bvar rfl) (.bvar rfl))
theorem trueI_tr : TrM E B .nil .nil .nil trueI verumI := .lam (.sort rfl) (.lam (.bvar rfl) (.bvar rfl))
theorem falseE_tr : TrM E B .nil .nil .nil falseE falsum := .forallE (.sort rfl) (.bvar rfl)

theorem DTy.tyE_tr : ∀ {X : Type} (a : DTy X) (h : a.Hd ζ), a.At ids E B h → TrM E B .nil .nil .nil a.tyE (a.data ids h).T
  | _, .nat, η, hat => by
    have := tr_spine (E := E) (us := .nil) hat.ind rfl (as := .nil) (as' := .nil) .nil
      (SatTr.indSat (lps := .nil) (n := 0) (η := η) (s := 0) Fin.elim0 Fin.elim0 .nil trLv0)
    exact this
  | _, .bool, η, hat => by
    have := tr_spine (E := E) (us := .nil) hat.ind rfl (as := .nil) (as' := .nil) .nil
      (SatTr.indSat (lps := .nil) (n := 0) (η := η) (s := 0) Fin.elim0 Fin.elim0 .nil trLv0)
    exact this
  | _, .list a, h, hat => by
    have := tr_spine (E := E) (us := .zero :: .nil) hat.1.ind rfl (as := a.tyE :: .nil) (as' := (a.data ids h.2).T :: .nil)
      (.cons (a.tyE_tr h.2 hat.2) .nil) (SatTr.indSat (lps := .nil) (n := 0) (η := h.1) (s := 0) (fun _ => (a.data ids h.2).T) Fin.elim0 .nil trLv1)
    exact this
  | _, .prod a b, h, hat => by
    have := tr_spine (E := E) (us := .zero :: .zero :: .nil) hat.1.ind rfl (as := a.tyE :: b.tyE :: .nil)
      (as' := (a.data ids h.2.1).T :: (b.data ids h.2.2).T :: .nil)
      (.cons (a.tyE_tr h.2.1 hat.2.1) (.cons (b.tyE_tr h.2.2 hat.2.2) .nil))
      (SatTr.indSat (lps := .nil) (n := 0) (η := h.1) (s := 0) ![(a.data ids h.2.1).T, (b.data ids h.2.2).T] Fin.elim0 .nil trLv2)
    exact this
  | _, .sub a s _ _, h, hat => by
    have := tr_spine (E := E) (us := .succ .zero :: .nil) hat.1.ind rfl (as := a.tyE :: s.p :: .nil)
      (as' := (a.data ids h.2.1).T :: h.2.2.p :: .nil) (.cons (a.tyE_tr h.2.1 hat.2.1) (.cons hat.2.2.p .nil))
      (SatTr.indSat (lps := .nil) (n := 0) (η := h.1) (s := 0) ![(a.data ids h.2.1).T, h.2.2.p] Fin.elim0 .nil trLv1')
    exact this

/-- **The translation of an element as a source term** is the literal. -/
theorem DTy.srcE_tr : ∀ {X : Type} (a : DTy X) (h : a.Hd ζ), a.At ids E B h → ∀ x : X, TrM E B .nil .nil .nil (a.srcE x) ((a.data ids h).lit x)
  | _, .nat, η, hat, x => IsNum.tr hat.ind (hat.ctor (0 : Fin 2) _ rfl) (hat.ctor (1 : Fin 2) _ rfl) rfl rfl (.lit x)
  | _, .bool, η, hat, false =>
    tr_spine (E := E) (us := .nil) (hat.ctor (0 : Fin 2) _ rfl) rfl (as := .nil) (as' := .nil) .nil
      (SatTr.ctorSat (lps := .nil) (n := 0) (η := η) (s := 0) (c := (0 : Fin 2)) Fin.elim0 .nil .nil Fin.elim0 Fin.elim0 trLv0 rfl rfl fun o => o.elim0)
  | _, .bool, η, hat, true =>
    tr_spine (E := E) (us := .nil) (hat.ctor (1 : Fin 2) _ rfl) rfl (as := .nil) (as' := .nil) .nil
      (SatTr.ctorSat (lps := .nil) (n := 0) (η := η) (s := 0) (c := (1 : Fin 2)) Fin.elim0 .nil .nil Fin.elim0 Fin.elim0 trLv0 rfl rfl fun o => o.elim0)
  | _, .list a, h, hat, x => by
    show TrM E B .nil .nil .nil (listE a.tyE a.srcE x) (listLit (a.data ids h.2) h.1 x)
    have hT := a.tyE_tr (ids := ids) h.2 hat.2
    induction x with
    | nil =>
      exact tr_spine (E := E) (us := .zero :: .nil) (hat.1.ctor (0 : Fin 2) _ rfl) rfl (as := a.tyE :: .nil)
        (as' := (a.data ids h.2).T :: .nil) (.cons hT .nil)
        (SatTr.ctorSat (lps := .nil) (n := 0) (η := h.1) (s := 0) (c := (0 : Fin 2)) (fun _ => (a.data ids h.2).T) .nil .nil Fin.elim0 Fin.elim0 trLv1 rfl rfl
          fun o => o.elim0)
    | cons y l ih =>
      exact tr_spine (E := E) (us := .zero :: .nil) (hat.1.ctor (1 : Fin 2) _ rfl) rfl (as := a.tyE :: a.srcE y :: listE a.tyE a.srcE l :: .nil)
        (as' := (a.data ids h.2).T :: (a.data ids h.2).lit y :: listLit (a.data ids h.2) h.1 l :: .nil)
        (.cons hT (.cons (a.srcE_tr h.2 hat.2 y) (.cons ih .nil)))
        (SatTr.ctorSat (lps := .nil) (n := 0) (η := h.1) (s := 0) (c := (1 : Fin 2)) (fun _ => (a.data ids h.2).T)
          ((a.data ids h.2).lit y :: listLit (a.data ids h.2) h.1 l :: .nil) .nil (fun _ => (a.data ids h.2).lit y)
          (fun _ => listLit (a.data ids h.2) h.1 l) trLv1 rfl rfl
          fun o => match o with
            | ⟨0, _⟩ => ⟨0, _, rfl, rfl, rfl⟩
            | ⟨1, _⟩ => ⟨1, _, rfl, rfl, rfl⟩)
  | _, .prod a b, h, hat, x =>
    tr_spine (E := E) (us := .zero :: .zero :: .nil) (hat.1.ctor (0 : Fin 1) _ rfl) rfl (as := a.tyE :: b.tyE :: a.srcE x.1 :: b.srcE x.2 :: .nil)
      (as' := (a.data ids h.2.1).T :: (b.data ids h.2.2).T :: (a.data ids h.2.1).lit x.1 :: (b.data ids h.2.2).lit x.2 :: .nil)
      (.cons (a.tyE_tr h.2.1 hat.2.1) (.cons (b.tyE_tr h.2.2 hat.2.2)
        (.cons (a.srcE_tr h.2.1 hat.2.1 x.1) (.cons (b.srcE_tr h.2.2 hat.2.2 x.2) .nil))))
      (SatTr.ctorSat (lps := .nil) (n := 0) (η := h.1) (s := 0) (c := (0 : Fin 1)) ![(a.data ids h.2.1).T, (b.data ids h.2.2).T]
        ((a.data ids h.2.1).lit x.1 :: (b.data ids h.2.2).lit x.2 :: .nil) .nil ![(a.data ids h.2.1).lit x.1, (b.data ids h.2.2).lit x.2]
        Fin.elim0 trLv2 rfl rfl
        fun o => match o with
          | ⟨0, _⟩ => ⟨0, _, rfl, rfl, rfl⟩
          | ⟨1, _⟩ => ⟨1, _, rfl, rfl, rfl⟩)
  | _, .sub a s _ _, h, hat, x => by
    have hx := a.srcE_tr h.2.1 hat.2.1 x.1
    have hc := hat.2.2.cst
    rw [Bool.and_eq_true] at hc
    have hq : TrM E B .nil .nil .nil (s.proof (a.srcE x.1)) (.app (.app h.2.2.yes ((a.data ids h.2.1).lit x.1)) verumI) :=
      .app (not_special hc.2 rfl) (.app (not_special hc.2 rfl) hat.2.2.yes hx) trueI_tr
    exact tr_spine (E := E) (us := .succ .zero :: .nil) (hat.1.ctor (0 : Fin 1) _ rfl) rfl (as := a.tyE :: s.p :: a.srcE x.1 :: s.proof (a.srcE x.1) :: .nil)
      (as' := (a.data ids h.2.1).T :: h.2.2.p :: (a.data ids h.2.1).lit x.1 :: .app (.app h.2.2.yes ((a.data ids h.2.1).lit x.1)) verumI :: .nil)
      (.cons (a.tyE_tr h.2.1 hat.2.1) (.cons hat.2.2.p (.cons hx (.cons hq .nil))))
      (SatTr.ctorSat (lps := .nil) (n := 0) (η := h.1) (s := 0) (c := (0 : Fin 1)) ![(a.data ids h.2.1).T, h.2.2.p]
        ((a.data ids h.2.1).lit x.1 :: .app (.app h.2.2.yes ((a.data ids h.2.1).lit x.1)) verumI :: .nil) .nil
        ![(a.data ids h.2.1).lit x.1, .app (.app h.2.2.yes ((a.data ids h.2.1).lit x.1)) verumI] Fin.elim0 trLv1' rfl rfl
        fun o => match o with
          | ⟨0, _⟩ => ⟨0, _, rfl, rfl, rfl⟩
          | ⟨1, _⟩ => ⟨1, _, rfl, rfl, rfl⟩)

/-- The types of data and their literals are typed. -/
theorem DTy.typed (hE : EnvWF E) (N : NaturalModel.E4.Names ζ) : ∀ {X : Type} (a : DTy X) (h : a.Hd ζ), a.At ids E B h → a.Dec ids E h →
    E[.nil] ⊢ (a.data ids h).T : .sort (.succ .zero) ∧ ∀ x, E[.nil] ⊢ (a.data ids h).lit x : (a.data ids h).T
  | _, .nat, _, hat, _ => ⟨mN_typed hat.block, NaturalModel.Struct3.SK.NT.natLit_typed hat.block⟩
  | _, .bool, η, hat, _ => ⟨bool_ty hat.block, (boolSrc (N := N) η hat.block _ _ rfl rfl).lit_ty hE fun k => k.elim⟩
  | _, .list a, h, hat, hd => by
    have ih := a.typed hE N h.2 hat.2 hd
    exact ⟨list_ty _ _ hat.1.block ih.1, (listSrc (N := N) _ h.1 hE hat.1.block ih.1 _ _ rfl rfl).lit_ty hE fun _ => ih.2⟩
  | _, .prod a b, h, hat, hd => by
    have iha := a.typed hE N h.2.1 hat.2.1 hd.1
    have ihb := b.typed hE N h.2.2 hat.2.2 hd.2
    exact ⟨prod_ty _ _ _ hat.1.block iha.1 ihb.1, (prodSrc (N := N) _ _ h.1 hE hat.1.block iha.1 ihb.1 (a.dflt, b.dflt) _ rfl).lit_ty hE
      fun k => match k with | false => iha.2 | true => ihb.2⟩
  | _, .sub a _ _ _, h, hat, hd => by
    have ih := a.typed hE N h.2.1 hat.2.1 hd.1
    exact ⟨sub_ty _ _ _ hat.1.block ih.1 hat.2.2.p_ty, fun x => sub_ctor _ _ _ hE hat.1.block ih.1 hat.2.2.p_ty (ih.2 x.1)
      (sub_yes hat.2.2.yes_ty (ih.2 x.1) (hd.2.1 x.1 x.2))⟩

/-- **Runs of the source decide the predicates in the environment.** -/
theorem DTy.Decides.dec (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hP : SubEnv P P) : ∀ {X : Type} {a : DTy X}, a.Decides P → ∀ {h : a.Hd ζ},
    a.At ids E B h → a.Dec ids E h
  | _, .nat, _, _, _ => trivial
  | _, .bool, _, _, _ => trivial
  | _, .list a, hd, h, hat => DTy.Decides.dec henv hE hP (a := a) hd hat.2
  | _, .prod a b, hd, h, hat => ⟨DTy.Decides.dec henv hE hP hd.1 hat.2.1, DTy.Decides.dec henv hE hP hd.2 hat.2.2⟩
  | _, .sub a s Q _, hd, h, hat => by
    have ih := DTy.Decides.dec henv hE hP hd.1 hat.2.1
    obtain ⟨N, -⟩ := NaturalModel.E4.Gen.exists_names henv
    have hta := a.typed hE N h.2.1 hat.2.1 ih
    have hc := hat.2.2.cst
    rw [Bool.and_eq_true] at hc
    have key : ∀ {y} {v : Lean.Expr} {t : Metalean.Expr ζ 0 0}, noProjB v = true → TrM E B .nil .nil .nil v t →
        Runs P (.app (.const s.dec .nil) (a.srcE y)) v → E[.nil] ⊢ .app h.2.2.dec ((a.data ids h.2.1).lit y) ≡ t : .sort .zero := by
      intro y v t hv ht hrun
      have htr : TrM E B .nil .nil .nil (.app (.const s.dec .nil) (a.srcE y)) (.app h.2.2.dec ((a.data ids h.2.1).lit y)) :=
        .app (not_special hc.1 rfl) hat.2.2.dec (a.srcE_tr h.2.1 hat.2.1 y)
      have hT : E[.nil] ⊢ .app h.2.2.dec ((a.data ids h.2.1).lit y) : .sort .zero := EraseProof.Test.NV1.app_typed hat.2.2.dec_ty (hta.2 y)
      have hev : SrcEval (srcEnv P) (SrcConv E B .nil) _ v := hrun _
      obtain ⟨t', h1, h2⟩ := (SrcDefeq.sound_of henv hE hP (SrcProof.proofSound henv hE hP) hev).1 htr hT
      rwa [Middle.Feat.WF.TrM.det hv h1 ht] at h2
    exact ⟨ih, fun y hy => key rfl trueE_tr (hd.2.2.1 y hy), fun y hy => key rfl falseE_tr (hd.2.2.2 y hy)⟩

/-- A typed constructor is the literal, if its fields are. -/
theorem IndSrc.ctor_eqv (hE : EnvWF E) {N : NaturalModel.E4.Names ζ} {K : Type} {Y : K → Type} {fd : ∀ k, Data ζ (Y k)} {X : Type}
    (I : IndSrc E N fd X) {c : Fin (I.sig.nctors I.si)} {fds : Fin (I.sig.ctors I.si c).nfields → Metalean.Expr ζ 0 0}
    {rfs : Fin (I.sig.ctors I.si c).nrecFields → Metalean.Expr ζ 0 0} {U : Metalean.Expr ζ 0 0} (h : E[.nil] ⊢ .ctor I.η I.si c I.ls I.ps fds rfs : U)
    (a : ∀ f, Y (I.ord c f)) (r : Fin (I.sig.ctors I.si c).nrecFields → X)
    (ha : ∀ f, E[.nil] ⊢ fds f : (fd (I.ord c f)).T → E[.nil] ⊢ fds f ≡ (fd (I.ord c f)).lit (a f) : (fd (I.ord c f)).T)
    (hr : ∀ f, E[.nil] ⊢ rfs f : I.T → E[.nil] ⊢ rfs f ≡ I.lit (r f) : I.T) :
    E[.nil] ⊢ .ctor I.η I.si c I.ls I.ps fds rfs ≡ I.lit (I.con c a r) : I.T := by
  have hB : Metalean.InductiveWF E (E.get I.η).block := (hE.entryWF I.η).block
  obtain ⟨hp, hf, hrf⟩ := Defeq.ctor_typed hE h
  rw [I.lit_con]
  have h := Defeq.ctor_congr (E := E) (Γ := .nil) (η := I.η) (s := I.si) (c := c) (ls := I.ls) hB (Defeq.ind_typed hE I.ty).1
    (fds₁ := fds) (fds₂ := fun f => (fd (I.ord c f)).lit (a f)) (recFds₁ := rfs) (recFds₂ := fun f => I.lit (r f))
    (fun f => by
      have := hf f
      have h2 := ha f (by rw [← I.ordTy₀ c f]; exact this)
      rw [← I.ordTy₀ c f] at h2
      exact h2)
    (fun f => by
      have := hrf f
      have h2 := hr f (by unfold IndSrc.T; rw [← I.recTy₀ c f]; exact this)
      unfold IndSrc.T at h2
      rw [← I.recTy₀ c f] at h2
      exact h2)
  convert h using 2
  funext i
  exact (Fin.cast I.noIdx i).elim0

/-- **A typed translation of a value is the literal**, up to conversion. -/
theorem DTy.IsVal.eqv (hE : EnvWF E) (N : NaturalModel.E4.Names ζ) : ∀ {X : Type} {a : DTy X}, a.Decides P → ∀ {h : a.Hd ζ}, a.At ids E B h →
    a.Dec ids E h → ∀ {v : Lean.Expr} {x : X}, a.IsVal v x → ∀ {t : Metalean.Expr ζ 0 0}, TrM E B .nil .nil .nil v t →
      E[.nil] ⊢ t : (a.data ids h).T → E[.nil] ⊢ t ≡ (a.data ids h).lit x : (a.data ids h).T
  | _, .nat, _, η, hat, _, v, x, hv, t, ht, hty => by
    have := IsNum.tr (E := E) hat.ind (hat.ctor (0 : Fin 2) _ rfl) (hat.ctor (1 : Fin 2) _ rfl) rfl rfl hv
    rw [Middle.Feat.WF.TrM.det (IsNum.noProj hv) ht this] at hty ⊢
    exact hty
  | _, .bool, _, η, hat, _, v, x, hv, t, ht, hty => by
    cases (show v = boolE x from hv)
    have := DTy.srcE_tr (ids := ids) .bool η hat x
    rw [Middle.Feat.WF.TrM.det (by cases x <;> rfl) ht this] at hty ⊢
    exact hty
  | _, .list a, hd, h, hat, hc, v, x, hv, t, ht, hty => by
    change ListVal _ _ _ _ at hv
    have hT := a.tyE_tr (ids := ids) h.2 hat.2
    have hn := DTy.tyE_noProj (a := a) hd
    have ih := a.typed (ids := ids) hE N h.2 hat.2 hc
    let I := listSrc (N := N) (a.data ids h.2) h.1 hE hat.1.block ih.1 _ _ rfl rfl
    induction hv generalizing t with
    | nil =>
      obtain ⟨ps, fds, rfs, fs, rfl, h1, -⟩ := ctor_tr_inv (as := a.tyE :: .nil) (hat.1.ctor (0 : Fin 2) _ rfl) rfl trLv1 ht
      have e0 : ps = fun _ => (a.data ids h.2).T := funext fun i => by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact Middle.Feat.WF.TrM.det hn (h1 0 _ _ rfl rfl) hT
      subst e0
      exact IndSrc.ctor_eqv hE I (c := (0 : Fin 2)) hty (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
    | @cons w v y l hw _ ihl =>
      obtain ⟨ps, fds, rfs, fs, rfl, h1, h2⟩ := ctor_tr_inv (as := a.tyE :: w :: v :: .nil) (hat.1.ctor (1 : Fin 2) _ rfl) rfl trLv1 ht
      have e0 : ps = fun _ => (a.data ids h.2).T := funext fun i => by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact Middle.Feat.WF.TrM.det hn (h1 0 _ _ rfl rfl) hT
      subst e0
      obtain ⟨j, b, j1, j2, j3⟩ := h2 (0 : Fin 2)
      obtain ⟨j', b', j1', j2', j3'⟩ := h2 (1 : Fin 2)
      cases j1; cases j1'
      have k1 : TrM E B .nil .nil .nil w (fds (0 : Fin 1)) := h1 1 _ _ rfl (j2.trans (congrArg some j3.symm))
      have k2 : TrM E B .nil .nil .nil v (rfs (0 : Fin 1)) := h1 2 _ _ rfl (j2'.trans (congrArg some j3'.symm))
      refine IndSrc.ctor_eqv hE I (c := (1 : Fin 2)) hty (fun _ => y) (fun _ => l) (fun f hf => ?_) (fun f hf => ?_)
      · obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact DTy.IsVal.eqv hE N (a := a) hd hat.2 hc hw k1 hf
      · obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ihl _ k2 hf
  | _, .prod a b, hd, h, hat, hc, v, x, hv, t, ht, hty => by
    obtain ⟨w, w', hv, hw, hw'⟩ : ∃ y z, v = pairE a.tyE b.tyE y z ∧ a.IsVal y x.1 ∧ b.IsVal z x.2 := hv
    subst hv
    have iha := a.typed (ids := ids) hE N h.2.1 hat.2.1 hc.1
    have ihb := b.typed (ids := ids) hE N h.2.2 hat.2.2 hc.2
    let I := prodSrc (N := N) (a.data ids h.2.1) (b.data ids h.2.2) h.1 hE hat.1.block iha.1 ihb.1 (a.dflt, b.dflt) _ rfl
    obtain ⟨ps, fds, rfs, fs, rfl, h1, h2⟩ := ctor_tr_inv (as := a.tyE :: b.tyE :: w :: w' :: .nil) (hat.1.ctor (0 : Fin 1) _ rfl) rfl trLv2 ht
    have e0 : ps = ![(a.data ids h.2.1).T, (b.data ids h.2.2).T] := funext fun i => by
      match i with
      | ⟨0, _⟩ => exact Middle.Feat.WF.TrM.det (DTy.tyE_noProj hd.1) (h1 0 _ _ rfl rfl) (a.tyE_tr h.2.1 hat.2.1)
      | ⟨1, _⟩ => exact Middle.Feat.WF.TrM.det (DTy.tyE_noProj hd.2) (h1 1 _ _ rfl rfl) (b.tyE_tr h.2.2 hat.2.2)
    subst e0
    obtain ⟨j, d, j1, j2, j3⟩ := h2 (0 : Fin 2)
    obtain ⟨j', d', j1', j2', j3'⟩ := h2 (1 : Fin 2)
    cases j1; cases j1'
    have k1 : TrM E B .nil .nil .nil w (fds (0 : Fin 2)) := h1 2 _ _ rfl (j2.trans (congrArg some j3.symm))
    have k2 : TrM E B .nil .nil .nil w' (fds (1 : Fin 2)) := h1 3 _ _ rfl (j2'.trans (congrArg some j3'.symm))
    refine IndSrc.ctor_eqv hE I (c := (0 : Fin 1)) hty (fun f => match f with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2) (fun f => f.elim0) (fun f hf => ?_)
      (fun f => f.elim0)
    match f with
    | ⟨0, _⟩ => exact DTy.IsVal.eqv hE N hd.1 hat.2.1 hc.1 hw k1 hf
    | ⟨1, _⟩ => exact DTy.IsVal.eqv hE N hd.2 hat.2.2 hc.2 hw' k2 hf
  | _, .sub a s _ _, hd, h, hat, hc, v, x, hv, t, ht, hty => by
    obtain ⟨w, q, hv, hw⟩ : ∃ y z, v = subE a.tyE s.p y z ∧ a.IsVal y x.1 := hv
    subst hv
    have ih := a.typed (ids := ids) hE N h.2.1 hat.2.1 hc.1
    have hp := hat.2.2.p_ty
    have hb := hat.1.block
    obtain ⟨ps, fds, rfs, fs, rfl, h1, h2⟩ := ctor_tr_inv (as := a.tyE :: s.p :: w :: q :: .nil) (hat.1.ctor (0 : Fin 1) _ rfl) rfl trLv1' ht
    have e0 : ps = ![(a.data ids h.2.1).T, h.2.2.p] := funext fun i => by
      match i with
      | ⟨0, _⟩ => exact Middle.Feat.WF.TrM.det (DTy.tyE_noProj hd.1) (h1 0 _ _ rfl rfl) (a.tyE_tr h.2.1 hat.2.1)
      | ⟨1, _⟩ => exact Middle.Feat.WF.TrM.det hd.2.1 (h1 1 _ _ rfl rfl) hat.2.2.p
    subst e0
    obtain ⟨j, d, j1, j2, j3⟩ := h2 (0 : Fin 2)
    cases j1
    have k1 : TrM E B .nil .nil .nil w (fds (0 : Fin 2)) := h1 2 _ _ rfl (j2.trans (congrArg some j3.symm))
    obtain ⟨-, hf, -⟩ := Defeq.ctor_typed hE hty
    have f0 : E[.nil] ⊢ fds (0 : Fin 2) : (a.data ids h.2.1).T := by have := hf (0 : Fin 2); rw [hb] at this; exact this
    have f1 : E[.nil] ⊢ fds (1 : Fin 2) : .app h.2.2.p (fds (0 : Fin 2)) := by have := hf (1 : Fin 2); rw [hb] at this; exact this
    have g0 := DTy.IsVal.eqv hE N hd.1 hat.2.1 hc.1 hw k1 f0
    have hpa : E[.nil] ⊢ .app h.2.2.p (fds (0 : Fin 2)) ≡ .app h.2.2.p ((a.data ids h.2.1).lit x.1) : .sort .zero := by
      have hs : E[Metalean.Ctx.nil.snoc (a.data ids h.2.1).T] ⊢ .sort .zero : .sort (.succ .zero) := .sortDF
      exact Defeq.appDF ih.1 hs hp g0 (hs.inst_congr g0)
    have g1 := sub_yes hat.2.2.yes_ty (ih.2 x.1) (hc.2.1 x.1 x.2)
    have hB : Metalean.InductiveWF E (E.get h.1).block := (hE.entryWF h.1).block
    have key := Defeq.ctor_congr (E := E) (Γ := .nil) (η := h.1) (s := 0) (c := (0 : Fin 1)) (ls := fun _ => .succ .zero) hB
      (sub_params _ h.1 h.2.2.p hb ih.1 hp) (fds₁ := fds)
      (fds₂ := ![(a.data ids h.2.1).lit x.1, .app (.app h.2.2.yes ((a.data ids h.2.1).lit x.1)) verumI]) (recFds₁ := rfs) (recFds₂ := Fin.elim0)
      (fun f => by
        rw [hb]
        match f with
        | ⟨0, _⟩ => exact g0
        | ⟨1, _⟩ => exact Defeq.proofIrrel hpa.left f1 (TypeEq.conv (TypeEq.ofDefEq hpa.symm) g1))
      (fun f => f.elim0)
    show E[.nil] ⊢ _ ≡ .ctor h.1 0 (0 : Fin 1) (fun _ => .succ .zero) ![(a.data ids h.2.1).T, h.2.2.p]
      ![(a.data ids h.2.1).lit x.1, .app (.app h.2.2.yes ((a.data ids h.2.1).lit x.1)) verumI] Fin.elim0 :
      .ind h.1 0 (fun _ => .succ .zero) ![(a.data ids h.2.1).T, h.2.2.p] Fin.elim0
    convert key using 2

/-- **A run of the source gives an equation** in each environment `E` of the program, for each translation `t` of the constant. -/
theorem conv_of_runD (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hP : SubEnv P P) {X Y : Type} {a : DTy X} {b : DTy Y} {h : a.Hd ζ} {h' : b.Hd ζ}
    (ha : a.At ids E B h) (hb : b.At ids E B h') (da : a.Dec ids E h) (db : b.Decides P) {c : Name} {d : DefinitionVal}
    (hc : findDecl P c = some (.defnInfo d)) {x : X} {y : Y} {v : Lean.Expr}
    (hrun : Runs P (.app (.const c .nil) (a.srcE x)) v) (hv : b.IsVal v y) {t : Metalean.Expr ζ 0 0}
    (ht : TrM E B .nil .nil .nil (.const c .nil) t) (hty : E[.nil] ⊢ t : .forallE (a.data ids h).T (b.data ids h').T.wk) :
    E[.nil] ⊢ .app t ((a.data ids h).lit x) ≡ (b.data ids h').lit y : (b.data ids h').T := by
  obtain ⟨ηc, hB, -⟩ := henv.lookup_def hc
  have hns : ¬ SpecialHead B (.const c .nil) := by
    rintro ⟨c', us, b, h1, h2, h3⟩
    cases h1
    rw [hB] at h2; cases h2; cases h3
  obtain ⟨N, -⟩ := NaturalModel.E4.Gen.exists_names henv
  have hta := a.typed (ids := ids) hE N h ha da
  have htr : TrM E B .nil .nil .nil (.app (.const c .nil) (a.srcE x)) (.app t ((a.data ids h).lit x)) := .app hns ht (a.srcE_tr h ha x)
  have hT : E[.nil] ⊢ .app t ((a.data ids h).lit x) : (b.data ids h').T := by
    have := EraseProof.Test.NV1.app_typed hty (hta.2 x)
    rwa [Metalean.Expr.inst_wk] at this
  have hev : SrcEval (srcEnv P) (SrcConv E B .nil) _ v := hrun _
  obtain ⟨t', h1, h2⟩ := (SrcDefeq.sound_of henv hE hP (SrcProof.proofSound henv hE hP) hev).1 htr hT
  exact h2.trans (hv.eqv hE N db hb (db.dec henv hE hP hb) h1 h2.right)

end tr

/-- **The constant `c` of the program computes the Lean function `f : A → B`**: the source semantics takes `c x` to a value of `f x`, for each `x`; and it
decides the predicates of the subtypes in `A` and `B`, which is no condition for types without subtypes. -/
structure RunsToD {X Y : Type} (P : List ConstantInfo) (c : Name) (a : DTy X) (b : DTy Y) (f : X → Y) : Prop where
  check : defnB P c = true
  run : ∀ x, ∃ v, Runs P (.app (.const c .nil) (a.srcE x)) v ∧ b.IsVal v (f x)
  decides : a.Decides P ∧ b.Decides P := by exact ⟨.of_plain rfl, .of_plain rfl⟩

/-- At `Nat → Nat` this follows from `RunsTo`. -/
theorem RunsTo.toD {P : List ConstantInfo} {c : Name} {f : ℕ → ℕ} (h : RunsTo P c f) : RunsToD P c .nat .nat f := by
  refine ⟨?_, h.run, trivial, trivial⟩
  have := h.check
  unfold runsB at this
  rw [Bool.and_eq_true] at this
  exact this.2

/-- `RunsToD` gives the premise on the predicates of `code_of_denotesD`. -/
theorem RunsToD.dec {P : List ConstantInfo} {c : Name} {X : Bool → Type} {ts : ∀ i, DTy (X i)} {f : X false → X true}
    (h : RunsToD P c (ts false) (ts true) f) {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (k : (i : Bool) → (ts i).Hd ζ) (henv : ProgEnv P ζ E B)
    (hE : EnvWF E) (hat : ∀ i, (ts i).At (idOf P) E B (k i)) : ∀ i, (ts i).Dec (idOf P) E (k i)
  | false => h.decides.1.dec henv hE (subEnv_self henv) (hat false)
  | true => h.decides.2.dec henv hE (subEnv_self henv) (hat true)

/-- **Runs of the source give `Denotes`**, in the form of the premise of `code_of_denotesD`. -/
theorem denotes_of_runsD {P : List ConstantInfo} {c : Name} {X : Bool → Type} {ts : ∀ i, DTy (X i)} {f : X false → X true}
    (h : RunsToD P c (ts false) (ts true) f) {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (k : (i : Bool) → (ts i).Hd ζ) {t : Metalean.Expr ζ 0 0}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hat : ∀ i, (ts i).At (idOf P) E B (k i)) (ht : TrM E B .nil .nil .nil (.const c .nil) t)
    (hty : E[.nil] ⊢ t : tm (fun i => ((ts i).data (idOf P) (k i)).T) (.arr (.data false) (.data true))) :
    Denotes.{u} E (X := X) (fun i => (ts i).data (idOf P) (k i)) (.arr (.data false) (.data true)) f t := by
  obtain ⟨d, hc⟩ := defnB_ok h.check
  choose v hv hv' using h.run
  obtain ⟨N, -⟩ := NaturalModel.E4.Gen.exists_names henv
  have hdec := h.dec k henv hE hat
  have key : ∀ x, Denotes.{u} E (X := X) (fun i => (ts i).data (idOf P) (k i)) (.data true) (f x) (.app t (((ts false).data (idOf P) (k false)).lit x)) :=
    fun x => Denotes.data (X := X) (d := fun i => (ts i).data (idOf P) (k i)) (i := true) (x := f x) hE
      (conv_of_runD henv hE (subEnv_self henv) (hat false) (hat true) (hdec false) h.decides.2 hc (hv x) (hv' x) ht hty)
  intro M H ρ S Q I h1 h2 D hD
  exact Denotes.fo.{u} (X := X) (d := fun i => (ts i).data (idOf P) (k i)) (i := false) (τ := .data true) (f := f) hE
    (fun i => ((ts i).typed hE N (k i) (hat i) (hdec i)).1) hty key S Q I h1 h2 D hD

end KleeneReal
