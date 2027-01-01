import NaturalModel.Er.Gen.KleeneInd
import NaturalModel.Er.Gen.DataBlocks

/-!
# `Bool`, `List` and pairs are types of data

* `boolData_ok`: `Bool`.
* `listData_ok`: `List` over a type of data, so also `List (List Nat)`.
* `prodData_ok`: pairs of two types of data.
* `listRe_two`: a list has more than one realizer, since the model leaves the parameter of a constructor open.

The realizers are stated with the emitted names of the constructors (`n0`, `n1`), not with the names `N` of a proof about a program: a check computes
them from the program.
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open EraseProof.Test.NV1 (bSig bBlock mB mF mT)
open EraseProof.Test.NVS (ppSig mPP mPPmk)
open EraseProof.Test.NVQP (prBlock prLevel mPr_typed)

namespace KleeneReal
universe u

variable {ζ : Sigs} {E : Env ζ} {N : Names ζ} {A : AllowG ζ}

section bool

/-- The literals and the realizers of `Bool`. -/
def boolLit (η : Head ζ (.inductive bSig)) : Bool → Expr ζ 0 0
  | false => .ctor η 0 (0 : Fin 2) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
  | true => .ctor η 0 (1 : Fin 2) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0

/-- `Bool`, with the emitted constructors `n0` and `n1`. -/
def boolRe (n0 n1 : CtorName) : Bool → LBTerm → Prop
  | false, w => ∃ tps : List LBTerm, tps.length = n0.npars ∧ w = ctorTerm n0 tps .nil
  | true, w => ∃ tps : List LBTerm, tps.length = n1.npars ∧ w = ctorTerm n1 tps .nil

def boolCon : Fin 2 → Bool
  | 0 => false
  | 1 => true

theorem bool_ty {η : Head ζ (.inductive bSig)} (hb : (E.get η).block = bBlock) : E[.nil] ⊢ (mB η : Expr ζ 0 0) : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (ℓ := 0) (Γ := .nil) (η := η) (s := 0) (ls := Fin.elim0) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := Fin.elim0)
    (is₂ := Fin.elim0) (fun p => p.elim0) (fun i => i.elim0)
  rw [hb] at h
  exact h

def boolSrc (η : Head ζ (.inductive bSig)) (hb : (E.get η).block = bBlock) (n0 n1 : CtorName) (h0 : N.ctor η 0 0 = n0) (h1 : N.ctor η 0 1 = n1) :
    IndSrc E N (fun k : Empty => (k.elim : Data ζ Empty)) Bool where
  sig := bSig
  η := η
  si := 0
  ls := Fin.elim0
  ps := Fin.elim0
  is := Fin.elim0
  noIdx := rfl
  noFn _ f := f.elim0
  ty := bool_ty hb
  ord _ f := f.elim0
  ordTy _ f := f.elim0
  recTy _ f := f.elim0
  ordTy₀ _ f := f.elim0
  recTy₀ _ f := f.elim0
  con c _ _ := boolCon c
  rank _ := 0
  dflt := false
  rank_lt _ _ _ f := f.elim0
  con_surj x := by
    cases x
    · exact ⟨(0 : Fin 2), fun f => f.elim0, fun f => f.elim0, rfl⟩
    · exact ⟨(1 : Fin 2), fun f => f.elim0, fun f => f.elim0, rfl⟩
  lit := boolLit η
  lit_con c a r := by
    match c with
    | ⟨0, _⟩ => show Expr.ctor η 0 _ _ _ _ _ = _; congr 1 <;> funext i <;> exact i.elim0
    | ⟨1, _⟩ => show Expr.ctor η 0 _ _ _ _ _ = _; congr 1 <;> funext i <;> exact i.elim0
  re := boolRe n0 n1
  re_con c a r w := by
    subst h0 h1
    match c with
    | ⟨0, _⟩ => exact ⟨fun ⟨tps, h1, h2⟩ => ⟨tps, Fin.elim0, Fin.elim0, h1, h2, fun f => f.elim0, fun f => f.elim0⟩,
        fun ⟨tps, ws, rs, h1, h2, _⟩ => ⟨tps, h1, h2⟩⟩
    | ⟨1, _⟩ => exact ⟨fun ⟨tps, h1, h2⟩ => ⟨tps, Fin.elim0, Fin.elim0, h1, h2, fun f => f.elim0, fun f => f.elim0⟩,
        fun ⟨tps, ws, rs, h1, h2, _⟩ => ⟨tps, h1, h2⟩⟩

end bool

section list

variable {Y : Type} (d : Data ζ Y) (η : Head ζ (.inductive lSig))

abbrev lls : Fin 1 → Level 0 := fun _ => .zero

/-- `List d.T`. -/
def listT : Expr ζ 0 0 := .ind η 0 lls (fun _ => d.T) Fin.elim0

def listLit : List Y → Expr ζ 0 0
  | .nil => .ctor η 0 (0 : Fin 2) lls (fun _ => d.T) Fin.elim0 Fin.elim0
  | .cons y l => .ctor η 0 (1 : Fin 2) lls (fun _ => d.T) (fun _ => d.lit y) (fun _ => listLit l)

/-- The realizers of a list, with the emitted constructors `n0` and `n1`: the parameter is open, the head and the tail are realizers. -/
def listRe {Y : Type} (re : Y → LBTerm → Prop) (n0 n1 : CtorName) : List Y → LBTerm → Prop
  | .nil, w => ∃ tps : List LBTerm, tps.length = n0.npars ∧ w = ctorTerm n0 tps .nil
  | .cons y l, w => ∃ (tps : List LBTerm) (a b : LBTerm), tps.length = n1.npars ∧ w = ctorTerm n1 tps (a :: b :: .nil) ∧
      re y a ∧ listRe re n0 n1 l b

def listCon : (c : Fin 2) → (Fin (lSig.ctors 0 c).nfields → Y) → (Fin (lSig.ctors 0 c).nrecFields → List Y) → List Y
  | ⟨0, _⟩, _, _ => .nil
  | ⟨1, _⟩, a, r => .cons (a (0 : Fin 1)) (r (0 : Fin 1))

theorem list_ty (hb : (E.get η).block = lBlock) (hT : E[.nil] ⊢ d.T : .sort (.succ .zero)) : E[.nil] ⊢ listT d η : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := .nil) (η := η) (s := 0) (ls := lls) (ps₁ := fun _ => d.T) (ps₂ := fun _ => d.T) (is₁ := Fin.elim0)
    (is₂ := Fin.elim0) (fun p => by rw [hb]; obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _; exact hT) (fun i => i.elim0)
  rw [hb] at h
  exact h

def listSrc (hE : EnvWF E) (hb : (E.get η).block = lBlock) (hT : E[.nil] ⊢ d.T : .sort (.succ .zero)) (n0 n1 : CtorName)
    (hn0 : N.ctor η 0 0 = n0) (hn1 : N.ctor η 0 1 = n1) : IndSrc E N (fun _ : Unit => d) (List Y) where
  sig := lSig
  η := η
  si := 0
  ls := lls
  ps _ := d.T
  is := Fin.elim0
  noIdx := rfl
  noFn c f := by match c with | ⟨0, _⟩ => exact f.elim0 | ⟨1, _⟩ => rfl
  ty := list_ty d η hb hT
  ord _ _ := ()
  ordTy c f := by
    match c with
    | ⟨0, _⟩ => exact f.elim0
    | ⟨1, h1⟩ =>
      have hps : ∀ p : Fin 1, E[.nil] ⊢ (fun _ : Fin 1 => d.T) p : (E.get η).block.paramType lls (fun _ => d.T) p := fun p => by
        rw [hb]; obtain rfl : p = 0 := Subsingleton.elim _ _; exact hT
      have h := ((hE.entryWF η).block.ctors 0 (⟨1, h1⟩ : Fin 2)).fieldOrdinary (η := η) (Γ := .nil) (ls := lls) f hps
      rw [hb] at h ⊢
      obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact h
  recTy c f := by
    match c with
    | ⟨0, _⟩ => exact f.elim0
    | ⟨1, h1⟩ =>
      have hps : ∀ p : Fin 1, E[.nil] ⊢ (fun _ : Fin 1 => d.T) p : (E.get η).block.paramType lls (fun _ => d.T) p := fun p => by
        rw [hb]; obtain rfl : p = 0 := Subsingleton.elim _ _; exact hT
      have h := ((hE.entryWF η).block.ctors 0 (⟨1, h1⟩ : Fin 2)).fieldRecursive (η := η) (Γ := .nil) (ls := lls) f .nil hps
      rw [hb] at h ⊢
      obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      convert h using 1
      rw [← NaturalModel.Norm.closed_subst _ (fun i => i.elim0)]
      show Expr.ind η 0 lls _ _ = Expr.ind η 0 lls _ _
      congr 1
      · funext p
        rw [NaturalModel.Norm.closed_subst]
        rfl
      · funext i
        exact i.elim0
  ordTy₀ c f fds := by
    match c with
    | ⟨0, _⟩ => exact f.elim0
    | ⟨1, h1⟩ => rw [hb]; rfl
  recTy₀ c f fds := by
    match c with
    | ⟨0, _⟩ => exact f.elim0
    | ⟨1, h1⟩ =>
      rw [hb]
      show Expr.ind η 0 lls _ _ = Expr.ind η 0 lls _ _
      congr 1
      funext i
      exact i.elim0
  con := listCon
  rank := List.length
  dflt := .nil
  rank_lt c a r f := by
    match c with
    | ⟨0, _⟩ => exact f.elim0
    | ⟨1, _⟩ => obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _; exact Nat.lt_succ_self _
  con_surj x := by
    cases x with
    | nil => exact ⟨(0 : Fin 2), fun f => f.elim0, fun f => f.elim0, rfl⟩
    | cons y l => exact ⟨(1 : Fin 2), fun _ => y, fun _ => l, rfl⟩
  lit := listLit d η
  lit_con c a r := by
    match c with
    | ⟨0, _⟩ => show Expr.ctor η 0 _ _ _ _ _ = _; congr 1 <;> funext i <;> exact i.elim0
    | ⟨1, _⟩ =>
      show Expr.ctor η 0 _ _ _ _ _ = _
      congr 1 <;> funext i <;> obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _ <;> rfl
  re := listRe d.re n0 n1
  re_con c a r w := by
    subst hn0 hn1
    match c with
    | ⟨0, _⟩ => exact ⟨fun ⟨tps, h1, h2⟩ => ⟨tps, Fin.elim0, Fin.elim0, h1, h2, fun f => f.elim0, fun f => f.elim0⟩,
        fun ⟨tps, ws, rs, h1, h2, _⟩ => ⟨tps, h1, h2⟩⟩
    | ⟨1, _⟩ =>
      constructor
      · rintro ⟨tps, x, y, h1, h2, h3, h4⟩
        refine ⟨tps, fun _ => x, fun _ => y, h1, h2, fun f => ?_, fun f => ?_⟩
        · obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _; exact h3
        · obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _; exact h4
      · rintro ⟨tps, ws, rs, h1, h2, h3, h4⟩
        exact ⟨tps, ws (0 : Fin 1), rs (0 : Fin 1), h1, h2, h3 (0 : Fin 1), h4 (0 : Fin 1)⟩

/-- **`List` over a type of data is a type of data**, also `List (List Nat)`. The parameter of each constructor is open. -/
theorem listData_ok (hE : EnvWF E) (hb : (E.get η).block = lBlock) (hd : d.OK.{u} E N A) (hA : ∀ z, A.cas η z) (hA' : ∀ z, A.ctor η z)
    {n0 n1 : CtorName} (hn0 : N.ctor η 0 0 = n0) (hn1 : N.ctor η 0 1 = n1)
    (h0 : n0.order = .nil ∧ n0.tag = 0) (h1 : n1.order = 0 :: 1 :: .nil ∧ n1.tag = 1) :
    (⟨listT d η, listLit d η, listRe d.re n0 n1⟩ : Data ζ (List Y)).OK.{u} E N A :=
  IndSrc.ok hE (listSrc d η hE hb hd.ty n0 n1 hn0 hn1) (fun _ => hd) hA hA'
    (fun c => by
      subst hn0 hn1
      match c with
      | ⟨0, _⟩ => show (N.ctor η 0 0).order.Perm _; rw [h0.1]; exact .refl _
      | ⟨1, _⟩ => show (N.ctor η 0 1).order.Perm _; rw [h1.1]; exact .refl _)
    (fun c c' h => by
      subst hn0 hn1
      match c, c' with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact absurd (h0.2.symm.trans (h.trans h1.2)) (by decide)
      | ⟨1, _⟩, ⟨0, _⟩ => exact absurd (h1.2.symm.trans (h.trans h0.2)) (by decide))

end list

theorem boolData_ok (hE : EnvWF E) {η : Head ζ (.inductive bSig)} (hb : (E.get η).block = bBlock) (hA : ∀ z, A.cas η z) (hA' : ∀ z, A.ctor η z)
    {n0 n1 : CtorName} (hn0 : N.ctor η 0 0 = n0) (hn1 : N.ctor η 0 1 = n1)
    (h0 : n0.order = .nil ∧ n0.tag = 0) (h1 : n1.order = .nil ∧ n1.tag = 1) :
    (⟨mB η, boolLit η, boolRe n0 n1⟩ : Data ζ Bool).OK.{u} E N A :=
  IndSrc.ok hE (boolSrc η hb n0 n1 hn0 hn1) (fun k => k.elim) hA hA'
    (fun c => by
      subst hn0 hn1
      match c with
      | ⟨0, _⟩ => show (N.ctor η 0 0).order.Perm _; rw [h0.1]; exact .refl _
      | ⟨1, _⟩ => show (N.ctor η 0 1).order.Perm _; rw [h1.1]; exact .refl _)
    (fun c c' h => by
      subst hn0 hn1
      match c, c' with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact absurd (h0.2.symm.trans (h.trans h1.2)) (by decide)
      | ⟨1, _⟩, ⟨0, _⟩ => exact absurd (h1.2.symm.trans (h.trans h0.2)) (by decide))

section prod
variable {X Y : Type} (d : Data ζ X) (d' : Data ζ Y) (η : Head ζ (.inductive ppSig))

/-- `Prod d.T d'.T`. -/
abbrev prodT : Expr ζ 0 0 := mPP η .zero .zero d.T d'.T

def prodLit (p : X × Y) : Expr ζ 0 0 := mPPmk η .zero .zero d.T d'.T (d.lit p.1) (d'.lit p.2)

/-- The realizers of a pair, with the emitted constructor `n0`: the parameters are open, the components are realizers. -/
def prodRe {X Y : Type} (re : X → LBTerm → Prop) (re' : Y → LBTerm → Prop) (n0 : CtorName) (p : X × Y) (w : LBTerm) : Prop :=
  ∃ (tps : List LBTerm) (a b : LBTerm), tps.length = n0.npars ∧ w = ctorTerm n0 tps (a :: b :: .nil) ∧ re p.1 a ∧ re' p.2 b

abbrev pairTy (X Y : Type) : Bool → Type
  | false => X
  | true => Y

def pairData : (k : Bool) → Data ζ (pairTy X Y k)
  | false => d
  | true => d'

/-- The type of the component `f`. -/
def pairOrd : Fin 2 → Bool
  | 0 => false
  | 1 => true

theorem prod_ty (hb : (E.get η).block = prBlock) (hT : E[.nil] ⊢ d.T : .sort (.succ .zero)) (hT' : E[.nil] ⊢ d'.T : .sort (.succ .zero)) :
    E[.nil] ⊢ prodT d d' η : .sort (.succ .zero) := by
  have h := mPr_typed (Γ := .nil) hb hT hT'
  rwa [show (prLevel .zero .zero : Level 0) = .succ .zero from Level.ext fun ν => by simp [prLevel, Level.eval_max]] at h

def prodSrc (hE : EnvWF E) (hb : (E.get η).block = prBlock) (hT : E[.nil] ⊢ d.T : .sort (.succ .zero))
    (hT' : E[.nil] ⊢ d'.T : .sort (.succ .zero)) (p0 : X × Y) (n0 : CtorName) (hn0 : N.ctor η 0 0 = n0) :
    IndSrc E N (pairData d d') (X × Y) where
  sig := ppSig
  η := η
  si := 0
  ls := ![.zero, .zero]
  ps := ![d.T, d'.T]
  is := Fin.elim0
  noIdx := rfl
  noFn _ f := f.elim0
  ty := prod_ty d d' η hb hT hT'
  ord _ := pairOrd
  ordTy c f := by
    have hps := EraseProof.Test.NVQP.prParams (Γ := .nil) hb hT hT'
    have h := ((hE.entryWF η).block.ctors 0 c).fieldOrdinary (η := η) (Γ := .nil) (ls := ![.zero, .zero]) f hps
    rw [hb] at h ⊢
    match f with
    | ⟨0, _⟩ => exact h
    | ⟨1, _⟩ => exact h
  recTy _ f := f.elim0
  ordTy₀ c f fds := by
    rw [hb]
    match f with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  recTy₀ _ f := f.elim0
  con _ a _ := (a (0 : Fin 2), a (1 : Fin 2))
  rank _ := 0
  dflt := p0
  rank_lt _ _ _ f := f.elim0
  con_surj x := ⟨0, fun f => match f with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2, fun f => f.elim0, rfl⟩
  lit := prodLit d d' η
  lit_con c a r := by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    show Expr.ctor η 0 _ _ _ _ _ = _
    congr 1
    · funext f
      match f with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · funext i; exact i.elim0
  re := prodRe d.re d'.re n0
  re_con c a r w := by
    subst hn0
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    constructor
    · rintro ⟨tps, x, y, h1, h2, h3, h4⟩
      refine ⟨tps, ![x, y], Fin.elim0, h1, h2, fun f => ?_, fun f => f.elim0⟩
      match f with
      | ⟨0, _⟩ => exact h3
      | ⟨1, _⟩ => exact h4
    · rintro ⟨tps, ws, rs, h1, h2, h3, h4⟩
      exact ⟨tps, ws (0 : Fin 2), ws (1 : Fin 2), h1, h2, h3 (0 : Fin 2), h3 (1 : Fin 2)⟩

/-- **Pairs of two types of data are a type of data.** The parameters of the constructor are open. `p0`: the types have elements. -/
theorem prodData_ok (hE : EnvWF E) (hb : (E.get η).block = prBlock) (hd : d.OK.{u} E N A) (hd' : d'.OK.{u} E N A) (p0 : X × Y)
    (hA : ∀ z, A.cas η z) (hA' : ∀ z, A.ctor η z) {n0 : CtorName} (hn0 : N.ctor η 0 0 = n0) (h0 : n0.order = 0 :: 1 :: .nil) :
    (⟨prodT d d' η, prodLit d d' η, prodRe d.re d'.re n0⟩ : Data ζ (X × Y)).OK.{u} E N A :=
  IndSrc.ok hE (prodSrc d d' η hE hb hd.ty hd'.ty p0 n0 hn0) (fun k => match k with | false => hd | true => hd') hA hA'
    (fun c => by
      subst hn0
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      show (N.ctor η 0 0).order.Perm _; rw [h0]; exact .refl _)
    (fun c c' _ => Subsingleton.elim (α := Fin 1) _ _)

end prod

/-- **A list has more than one realizer**: the parameter of `nil` is open, so `FoData.Exact` fails for `List`. -/
theorem listRe_two {Y : Type} (re : Y → LBTerm → Prop) (n0 n1 : CtorName) (h : n0.npars = 1) (a : LBTerm) :
    listRe re n0 n1 .nil (ctorTerm n0 (a :: .nil) .nil) := ⟨a :: .nil, by rw [h]; rfl, rfl⟩

end KleeneReal
