import NaturalModel.HRelStruct.Sem
import MetaleanExt.StructSemantics.Substitution

/-!
# Equations of `denH`, renaming, weakening, substitution and instantiation

The equations `denH_var`, …, `denH_quotInd` unfold one clause of `denH`.

`denH` reads levels off typing witnesses and the values of subterms through `den`, so, as for
Metalean's `den` (`StructSemantics/Substitution.lean`), it commutes with substitutions only on typed
terms. The proof ports Metalean's `den_subst_aux`: one induction on the typing judgement, parameterised by a
class of substitutions (`SubstClassH`), first for renamings (`renClassH`, giving `denH_wk`), then for
all typed substitutions (`allClassH`, giving `denH_subst` and `denH_inst`). The corresponding lemmas
`tmH_rename`, `tmH_wk`, `tmH_subst`, `tmH_inst` for `tmH` hold for all raw terms because
`zden` reads no typing.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet

universe w

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {M : HModelS.{w}} {H₁ : HeadSem ζ M.M₁}
  {H₂ : HeadSem ζ M.M₂} {HR : HeadSemH ζ M} {ν : Param ℓ → Nat}

/-! ## Equations -/

section Equations

variable {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ₁ : Fin n → M.M₁.Obj} {γ₂ : Fin n → M.M₂.Obj}
  {ρ : Fin n → ZFSet.{w}}

@[simp] theorem denH_var (v : Var n) : denH E M H₁ H₂ HR ν Γ (.var v) γ₁ γ₂ ρ = ρ v := by
  rw [denH]

@[simp] theorem denH_sort (l : Level ℓ) :
    denH E M H₁ H₂ HR ν Γ (.sort l) γ₁ γ₂ ρ = M.uR (l.eval ν) := by rw [denH]

@[simp] theorem denH_app (f a : Expr ζ ℓ n) :
    denH E M H₁ H₂ HR ν Γ (.app f a) γ₁ γ₂ ρ =
      Aczel.app (Aczel.app (Aczel.app (denH E M H₁ H₂ HR ν Γ f γ₁ γ₂ ρ)
        (M.code₁ (den E M.M₁ H₁ ν Γ a γ₁))) (M.code₂ (den E M.M₂ H₂ ν Γ a γ₂)))
        (denH E M H₁ H₂ HR ν Γ a γ₁ γ₂ ρ) := by rw [denH]

open Classical in
theorem denH_lam (t : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    denH E M H₁ H₂ HR ν Γ (.lam t e') γ₁ γ₂ ρ =
      if (bodyLevel E (Γ.snoc t) e').eval ν = 0 then ∅ else
      Aczel.lam (M.D₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁))) fun a₁ =>
        Aczel.lam (M.D₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂))) fun a₂ =>
        Aczel.lam (M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ)
            (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁)
            (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂)) fun r =>
          denH E M H₁ H₂ HR ν (Γ.snoc t) e'
            (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁))
            (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂))
            (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r) := by
  rw [denH]

open Classical in
theorem denH_forallE (t : Expr ζ ℓ n) (t' : Expr ζ ℓ (n + 1)) :
    denH E M H₁ H₂ HR ν Γ (.forallE t t') γ₁ γ₂ ρ =
      Aczel.lam (M.D₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ (.forallE t t') γ₁))) fun f₁ =>
        Aczel.lam (M.D₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ (.forallE t t') γ₂))) fun f₂ =>
          (if (tyLevel E (Γ.snoc t) t').eval ν = 0 then trunc else id) <|
          Aczel.pi (M.D₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁))) fun a₁ =>
            Aczel.pi (M.D₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂))) fun a₂ =>
            Aczel.pi (M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ)
                (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁)
                (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂)) fun r =>
              M.witAt (denH E M H₁ H₂ HR ν (Γ.snoc t) t'
                  (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁
                    (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁))
                  (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂
                    (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂))
                  (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r))
                (M.M₁.app (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ (.forallE t t') γ₁)) f₁)
                  (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁))
                (M.M₂.app (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ (.forallE t t') γ₂)) f₂)
                  (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂)) := by
  rw [denH]

@[simp] theorem denH_letE (t v : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    denH E M H₁ H₂ HR ν Γ (.letE t v e') γ₁ γ₂ ρ = denH E M H₁ H₂ HR ν Γ (e'.inst v) γ₁ γ₂ ρ := by
  rw [denH]

@[simp] theorem denH_const {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl))
    (ls : Fin nl → Level ℓ) :
    denH E M H₁ H₂ HR ν Γ (.const η ls) γ₁ γ₂ ρ = HR.const η fun i => (ls i).eval ν := by
  rw [denH]

@[simp] theorem denH_ind {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) :
    denH E M H₁ H₂ HR ν Γ (.ind η s ls ps is) γ₁ γ₂ ρ =
      HR.ind η s (fun i => (ls i).eval ν)
        (fun p => trip E M H₁ H₂ ν Γ (ps p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps p) γ₁ γ₂ ρ))
        (fun i => trip E M H₁ H₂ ν Γ (is i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is i) γ₁ γ₂ ρ)) := by
  rw [denH]

@[simp] theorem denH_ctor {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
    denH E M H₁ H₂ HR ν Γ (.ctor η s c ls ps fds recFds) γ₁ γ₂ ρ =
      HR.ctor η s c (fun i => (ls i).eval ν)
        (fun p => trip E M H₁ H₂ ν Γ (ps p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps p) γ₁ γ₂ ρ))
        (fun f => trip E M H₁ H₂ ν Γ (fds f) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (fds f) γ₁ γ₂ ρ))
        (fun f => trip E M H₁ H₂ ν Γ (recFds f) γ₁ γ₂
          (denH E M H₁ H₂ HR ν Γ (recFds f) γ₁ γ₂ ρ)) := by
  rw [denH]

@[simp] theorem denH_recr {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    denH E M H₁ H₂ HR ν Γ (.recr η s ls l ps ms mins is maj) γ₁ γ₂ ρ =
      HR.recr η s (fun i => (ls i).eval ν) (l.eval ν)
        (fun p => trip E M H₁ H₂ ν Γ (ps p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps p) γ₁ γ₂ ρ))
        (fun t => trip E M H₁ H₂ ν Γ (ms t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms t) γ₁ γ₂ ρ))
        (fun t c => trip E M H₁ H₂ ν Γ (mins t c) γ₁ γ₂
          (denH E M H₁ H₂ HR ν Γ (mins t c) γ₁ γ₂ ρ))
        (fun i => trip E M H₁ H₂ ν Γ (is i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is i) γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ maj γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ maj γ₁ γ₂ ρ)) := by
  rw [denH]

@[simp] theorem denH_quot (η : Head ζ .quot) (l : Level ℓ) (α r : Expr ζ ℓ n) :
    denH E M H₁ H₂ HR ν Γ (.quot η l α r) γ₁ γ₂ ρ =
      HR.quot η (l.eval ν) (trip E M H₁ H₂ ν Γ α γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ α γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ r γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ r γ₁ γ₂ ρ)) := by
  rw [denH]

@[simp] theorem denH_quotMk (η : Head ζ .quot) (l : Level ℓ) (α r a : Expr ζ ℓ n) :
    denH E M H₁ H₂ HR ν Γ (.quotMk η l α r a) γ₁ γ₂ ρ =
      HR.quotMk η (l.eval ν) (trip E M H₁ H₂ ν Γ α γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ α γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ r γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ r γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ a γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ a γ₁ γ₂ ρ)) := by
  rw [denH]

@[simp] theorem denH_quotLift (η : Head ζ .quot) (l₁ l₂ : Level ℓ) (α r β f h a : Expr ζ ℓ n) :
    denH E M H₁ H₂ HR ν Γ (.quotLift η l₁ l₂ α r β f h a) γ₁ γ₂ ρ =
      HR.quotLift η (l₁.eval ν) (l₂.eval ν)
        (trip E M H₁ H₂ ν Γ α γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ α γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ r γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ r γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ β γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ β γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ f γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ f γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ h γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ h γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ a γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ a γ₁ γ₂ ρ)) := by
  rw [denH]

@[simp] theorem denH_quotInd (η : Head ζ .quot) (l : Level ℓ) (α r β f a : Expr ζ ℓ n) :
    denH E M H₁ H₂ HR ν Γ (.quotInd η l α r β f a) γ₁ γ₂ ρ =
      HR.quotInd η (l.eval ν) (trip E M H₁ H₂ ν Γ α γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ α γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ r γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ r γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ β γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ β γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ f γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ f γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ a γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ a γ₁ γ₂ ρ)) := by
  rw [denH]

end Equations

/-! ## Substitution classes -/

section SubstSec

variable (E M H₁ H₂ HR ν)

/-- The relational denotation of `e` commutes with every substitution of the class `C`. -/
def SubstOKH (C : ∀ {n m : Nat}, Subst ζ ℓ n m → Prop) {n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (e : Expr ζ ℓ n) : Prop :=
  ∀ {m : Nat} (Δ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ n m), E[Δ] ⊢ ok → E[Δ] ⊢ σ ⊣ Γ → C σ →
    ∀ (δ₁ : Fin m → M.M₁.Obj) (δ₂ : Fin m → M.M₂.Obj) (ρ : Fin m → ZFSet.{w}),
      denH E M H₁ H₂ HR ν Δ (e.subst σ) δ₁ δ₂ ρ =
        denH E M H₁ H₂ HR ν Γ e (fun v => den E M.M₁ H₁ ν Δ (σ v) δ₁)
          (fun v => den E M.M₂ H₂ ν Δ (σ v) δ₂) (fun v => denH E M H₁ H₂ HR ν Δ (σ v) δ₁ δ₂ ρ)

/-- `SubstOKH` with the substitution law of `den` in both models (for all typed substitutions). -/
def SubstOK3 (C : ∀ {n m : Nat}, Subst ζ ℓ n m → Prop) {n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (e : Expr ζ ℓ n) : Prop :=
  SubstOK E M.M₁ H₁ ν (fun _ => True) Γ e ∧ SubstOK E M.M₂ H₂ ν (fun _ => True) Γ e ∧
    SubstOKH E M H₁ H₂ HR ν C Γ e

/-- A class of substitutions, closed under lifting, whose images weaken for `denH`. -/
structure SubstClassH where
  C : ∀ {n m : Nat}, Subst ζ ℓ n m → Prop
  lift : ∀ {n m : Nat} {σ : Subst ζ ℓ n m}, C σ → C σ.lift
  wk : ∀ {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, C σ →
    E[Δ] ⊢ ok → E[Δ] ⊢ σ ⊣ Γ → ∀ s, E[Δ] ⊢ s typ → ∀ (v : Fin n) (δ₁ : Fin m → M.M₁.Obj)
      (δ₂ : Fin m → M.M₂.Obj) (ρ : Fin m → ZFSet.{w}) (x₁ : M.M₁.Obj) (x₂ : M.M₂.Obj)
      (r : ZFSet.{w}),
      denH E M H₁ H₂ HR ν (Δ.snoc s) (σ v).wk (Fin.snoc (α := fun _ => M.M₁.Obj) δ₁ x₁)
          (Fin.snoc (α := fun _ => M.M₂.Obj) δ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r) =
        denH E M H₁ H₂ HR ν Δ (σ v) δ₁ δ₂ ρ

end SubstSec

theorem lift_envH (K : SubstClassH E M H₁ H₂ HR ν) {n m : Nat} {Γ : Ctx ζ ℓ 0 n}
    {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hC : K.C σ) (hΔ : E[Δ] ⊢ ok) (hσ : E[Δ] ⊢ σ ⊣ Γ)
    {s : Expr ζ ℓ m} (hs : E[Δ] ⊢ s typ) (δ₁ : Fin m → M.M₁.Obj) (δ₂ : Fin m → M.M₂.Obj)
    (ρ : Fin m → ZFSet.{w}) (x₁ : M.M₁.Obj) (x₂ : M.M₂.Obj) (r : ZFSet.{w}) :
    (fun v => denH E M H₁ H₂ HR ν (Δ.snoc s) (σ.lift v) (Fin.snoc (α := fun _ => M.M₁.Obj) δ₁ x₁)
        (Fin.snoc (α := fun _ => M.M₂.Obj) δ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r)) =
      Fin.snoc (α := fun _ => ZFSet.{w}) (fun v => denH E M H₁ H₂ HR ν Δ (σ v) δ₁ δ₂ ρ) r := by
  funext v
  cases v using Fin.lastCases with
  | last => simp
  | cast v => rw [Subst.lift_castSucc, K.wk hC hΔ hσ s hs v δ₁ δ₂ ρ x₁ x₂ r, Fin.snoc_castSucc]

/-! ## The rules -/

section Rules

variable {K : SubstClassH E M H₁ H₂ HR ν}

theorem trip_subst {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {e : Expr ζ ℓ n}
    (h : SubstOK3 E M H₁ H₂ HR ν K.C Γ e) {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
    (hΔ : E[Δ] ⊢ ok) (hσ : E[Δ] ⊢ σ ⊣ Γ) (hC : K.C σ) (δ₁ : Fin m → M.M₁.Obj)
    (δ₂ : Fin m → M.M₂.Obj) (ρ : Fin m → ZFSet.{w}) :
    trip E M H₁ H₂ ν Δ (e.subst σ) δ₁ δ₂ (denH E M H₁ H₂ HR ν Δ (e.subst σ) δ₁ δ₂ ρ) =
      trip E M H₁ H₂ ν Γ e (fun v => den E M.M₁ H₁ ν Δ (σ v) δ₁)
        (fun v => den E M.M₂ H₂ ν Δ (σ v) δ₂)
        (denH E M H₁ H₂ HR ν Γ e (fun v => den E M.M₁ H₁ ν Δ (σ v) δ₁)
          (fun v => den E M.M₂ H₂ ν Δ (σ v) δ₂) (fun v => denH E M H₁ H₂ HR ν Δ (σ v) δ₁ δ₂ ρ)) := by
  simp only [trip]
  rw [h.1 Δ σ hΔ hσ trivial δ₁, h.2.1 Δ σ hΔ hσ trivial δ₂, h.2.2 Δ σ hΔ hσ hC δ₁ δ₂ ρ]

variable {n : Nat} {Γ : Ctx ζ ℓ 0 n}

variable (hE : EnvWF E)
include hE

theorem ok3_var (v : Var n) : SubstOK3 E M H₁ H₂ HR ν K.C Γ (.var v) :=
  ⟨subst_var (K := allClass hE) v, subst_var (K := allClass hE) v, by
    intro m Δ σ _ _ _ δ₁ δ₂ ρ
    simp [Expr.subst]⟩

theorem ok3_sort (l : Level ℓ) : SubstOK3 E M H₁ H₂ HR ν K.C Γ (.sort l) :=
  ⟨subst_sort (K := allClass hE) l, subst_sort (K := allClass hE) l, by
    intro m Δ σ _ _ _ δ₁ δ₂ ρ
    simp [Expr.subst]⟩

theorem ok3_app {f a : Expr ζ ℓ n} (hf : SubstOK3 E M H₁ H₂ HR ν K.C Γ f)
    (ha : SubstOK3 E M H₁ H₂ HR ν K.C Γ a) : SubstOK3 E M H₁ H₂ HR ν K.C Γ (.app f a) :=
  ⟨subst_app (K := allClass hE) hf.1 ha.1, subst_app (K := allClass hE) hf.2.1 ha.2.1, by
    intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
    simp only [Expr.subst, denH_app]
    rw [hf.2.2 Δ σ hΔ hσ hC δ₁ δ₂ ρ, ha.2.2 Δ σ hΔ hσ hC δ₁ δ₂ ρ, ha.1 Δ σ hΔ hσ trivial δ₁,
      ha.2.1 Δ σ hΔ hσ trivial δ₂]⟩

theorem ok3_letE {t v : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
    (h : SubstOK3 E M H₁ H₂ HR ν K.C Γ (e'.inst v)) :
    SubstOK3 E M H₁ H₂ HR ν K.C Γ (.letE t v e') :=
  ⟨subst_letE (K := allClass hE) h.1, subst_letE (K := allClass hE) h.2.1, by
    intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
    simp only [Expr.subst, denH_letE]
    rw [← Expr.inst_subst]
    exact h.2.2 Δ σ hΔ hσ hC δ₁ δ₂ ρ⟩

theorem ok3_lam (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n} {e' t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (he' : E[Γ.snoc t] ⊢ e' : t') (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (iht : SubstOK3 E M H₁ H₂ HR ν K.C Γ t) (ihe' : SubstOK3 E M H₁ H₂ HR ν K.C (Γ.snoc t) e') :
    SubstOK3 E M H₁ H₂ HR ν K.C Γ (.lam t e') := by
  refine ⟨subst_lam (K := allClass hE) hE hΓ ht he' ht' iht.1 ihe'.1,
    subst_lam (K := allClass hE) hE hΓ ht he' ht' iht.2.1 ihe'.2.1, ?_⟩
  intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
  have hts : E[Δ] ⊢ t.subst σ : .sort l₁ := by simpa using ht.substitution hσ
  have hΔt : E[Δ.snoc (t.subst σ)] ⊢ ok := hΔ.snoc ⟨l₁, hts⟩
  have hσ' := SubstWF.lift ⟨l₁, ht⟩ hσ
  have hl : bodyLevel E (Δ.snoc (t.subst σ)) (e'.subst σ.lift) = l₂ :=
    bodyLevel_eq hE hΔt (he'.substitution hσ') (by simpa using ht'.substitution hσ')
  have hl' : bodyLevel E (Γ.snoc t) e' = l₂ := bodyLevel_eq hE (hΓ.snoc ⟨l₁, ht⟩) he' ht'
  simp only [Expr.subst]
  rw [denH_lam, denH_lam, hl, hl', iht.2.2 Δ σ hΔ hσ hC δ₁ δ₂ ρ, iht.1 Δ σ hΔ hσ trivial δ₁,
    iht.2.1 Δ σ hΔ hσ trivial δ₂]
  refine if_congr Iff.rfl rfl ?_
  refine congrArg _ (funext fun a₁ => congrArg _ (funext fun a₂ => congrArg _ (funext fun r => ?_)))
  rw [ihe'.2.2 _ σ.lift hΔt hσ' (K.lift hC), lift_env (allClass hE) trivial hΔ hσ ⟨l₁, hts⟩,
    lift_env (allClass hE) trivial hΔ hσ ⟨l₁, hts⟩, lift_envH K hC hΔ hσ ⟨l₁, hts⟩]

theorem ok3_forallE (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (iht : SubstOK3 E M H₁ H₂ HR ν K.C Γ t) (iht' : SubstOK3 E M H₁ H₂ HR ν K.C (Γ.snoc t) t') :
    SubstOK3 E M H₁ H₂ HR ν K.C Γ (.forallE t t') := by
  have h₁ : SubstOK E M.M₁ H₁ ν (fun _ => True) Γ (.forallE t t') :=
    subst_forallE (K := allClass hE) hE hΓ ht ht' iht.1 iht'.1
  have h₂ : SubstOK E M.M₂ H₂ ν (fun _ => True) Γ (.forallE t t') :=
    subst_forallE (K := allClass hE) hE hΓ ht ht' iht.2.1 iht'.2.1
  refine ⟨h₁, h₂, ?_⟩
  intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
  have hts : E[Δ] ⊢ t.subst σ : .sort l₁ := by simpa using ht.substitution hσ
  have hΔt : E[Δ.snoc (t.subst σ)] ⊢ ok := hΔ.snoc ⟨l₁, hts⟩
  have hσ' := SubstWF.lift ⟨l₁, ht⟩ hσ
  have hl : tyLevel E (Δ.snoc (t.subst σ)) (t'.subst σ.lift) = l₂ :=
    tyLevel_eq hE hΔt (by simpa using ht'.substitution hσ')
  have hl' : tyLevel E (Γ.snoc t) t' = l₂ := tyLevel_eq hE (hΓ.snoc ⟨l₁, ht⟩) ht'
  have e₁ := h₁ Δ σ hΔ hσ trivial δ₁
  have e₂ := h₂ Δ σ hΔ hσ trivial δ₂
  simp only [Expr.subst] at e₁ e₂
  simp only [Expr.subst]
  rw [denH_forallE, denH_forallE, hl, hl', e₁, e₂, iht.2.2 Δ σ hΔ hσ hC δ₁ δ₂ ρ,
    iht.1 Δ σ hΔ hσ trivial δ₁, iht.2.1 Δ σ hΔ hσ trivial δ₂]
  refine congrArg _ (funext fun f₁ => congrArg _ (funext fun f₂ => congrArg _ ?_))
  refine congrArg _ (funext fun a₁ => congrArg _ (funext fun a₂ => congrArg _ (funext fun r => ?_)))
  rw [iht'.2.2 _ σ.lift hΔt hσ' (K.lift hC), lift_env (allClass hE) trivial hΔ hσ ⟨l₁, hts⟩,
    lift_env (allClass hE) trivial hΔ hσ ⟨l₁, hts⟩, lift_envH K hC hΔ hσ ⟨l₁, hts⟩]

theorem ok3_const {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl))
    (ls : Fin nl → Level ℓ) : SubstOK3 E M H₁ H₂ HR ν K.C Γ (.const η ls) :=
  ⟨subst_const (K := allClass hE) η ls, subst_const (K := allClass hE) η ls, by
    intro m Δ σ _ _ _ δ₁ δ₂ ρ
    simp [Expr.subst]⟩

theorem ok3_ind {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} (hps : ∀ p, SubstOK3 E M H₁ H₂ HR ν K.C Γ (ps p))
    (his : ∀ i, SubstOK3 E M H₁ H₂ HR ν K.C Γ (is i)) :
    SubstOK3 E M H₁ H₂ HR ν K.C Γ (.ind η s ls ps is) :=
  ⟨subst_ind (K := allClass hE) (fun p => (hps p).1) (fun i => (his i).1),
    subst_ind (K := allClass hE) (fun p => (hps p).2.1) (fun i => (his i).2.1), by
    intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
    simp only [Expr.subst, denH_ind]
    congr 1
    · funext p; exact trip_subst (hps p) hΔ hσ hC δ₁ δ₂ ρ
    · funext i; exact trip_subst (his i) hΔ hσ hC δ₁ δ₂ ρ⟩

theorem ok3_ctor {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hps : ∀ p, SubstOK3 E M H₁ H₂ HR ν K.C Γ (ps p))
    (hfds : ∀ f, SubstOK3 E M H₁ H₂ HR ν K.C Γ (fds f))
    (hrecFds : ∀ f, SubstOK3 E M H₁ H₂ HR ν K.C Γ (recFds f)) :
    SubstOK3 E M H₁ H₂ HR ν K.C Γ (.ctor η s c ls ps fds recFds) :=
  ⟨subst_ctor (K := allClass hE) (fun p => (hps p).1) (fun f => (hfds f).1)
      (fun f => (hrecFds f).1),
    subst_ctor (K := allClass hE) (fun p => (hps p).2.1) (fun f => (hfds f).2.1)
      (fun f => (hrecFds f).2.1), by
    intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
    simp only [Expr.subst, denH_ctor]
    congr 1
    · funext p; exact trip_subst (hps p) hΔ hσ hC δ₁ δ₂ ρ
    · funext f; exact trip_subst (hfds f) hΔ hσ hC δ₁ δ₂ ρ
    · funext f; exact trip_subst (hrecFds f) hΔ hσ hC δ₁ δ₂ ρ⟩

theorem ok3_recr {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
    (hps : ∀ p, SubstOK3 E M H₁ H₂ HR ν K.C Γ (ps p))
    (hms : ∀ t, SubstOK3 E M H₁ H₂ HR ν K.C Γ (ms t))
    (hmins : ∀ t c, SubstOK3 E M H₁ H₂ HR ν K.C Γ (mins t c))
    (his : ∀ i, SubstOK3 E M H₁ H₂ HR ν K.C Γ (is i))
    (hmaj : SubstOK3 E M H₁ H₂ HR ν K.C Γ maj) :
    SubstOK3 E M H₁ H₂ HR ν K.C Γ (.recr η s ls l ps ms mins is maj) :=
  ⟨subst_recr (K := allClass hE) (fun p => (hps p).1) (fun t => (hms t).1)
      (fun t c => (hmins t c).1) (fun i => (his i).1) hmaj.1,
    subst_recr (K := allClass hE) (fun p => (hps p).2.1) (fun t => (hms t).2.1)
      (fun t c => (hmins t c).2.1) (fun i => (his i).2.1) hmaj.2.1, by
    intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
    simp only [Expr.subst, denH_recr]
    congr 1
    · funext p; exact trip_subst (hps p) hΔ hσ hC δ₁ δ₂ ρ
    · funext t; exact trip_subst (hms t) hΔ hσ hC δ₁ δ₂ ρ
    · funext t c; exact trip_subst (hmins t c) hΔ hσ hC δ₁ δ₂ ρ
    · funext i; exact trip_subst (his i) hΔ hσ hC δ₁ δ₂ ρ
    · exact trip_subst hmaj hΔ hσ hC δ₁ δ₂ ρ⟩

theorem ok3_quot {η : Head ζ .quot} {l : Level ℓ} {α r : Expr ζ ℓ n}
    (hα : SubstOK3 E M H₁ H₂ HR ν K.C Γ α) (hr : SubstOK3 E M H₁ H₂ HR ν K.C Γ r) :
    SubstOK3 E M H₁ H₂ HR ν K.C Γ (.quot η l α r) :=
  ⟨subst_quot (K := allClass hE) hα.1 hr.1, subst_quot (K := allClass hE) hα.2.1 hr.2.1, by
    intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
    simp only [Expr.subst, denH_quot]
    rw [trip_subst hα hΔ hσ hC δ₁ δ₂ ρ, trip_subst hr hΔ hσ hC δ₁ δ₂ ρ]⟩

theorem ok3_quotMk {η : Head ζ .quot} {l : Level ℓ} {α r a : Expr ζ ℓ n}
    (hα : SubstOK3 E M H₁ H₂ HR ν K.C Γ α) (hr : SubstOK3 E M H₁ H₂ HR ν K.C Γ r)
    (ha : SubstOK3 E M H₁ H₂ HR ν K.C Γ a) : SubstOK3 E M H₁ H₂ HR ν K.C Γ (.quotMk η l α r a) :=
  ⟨subst_quotMk (K := allClass hE) hα.1 hr.1 ha.1,
    subst_quotMk (K := allClass hE) hα.2.1 hr.2.1 ha.2.1, by
    intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
    simp only [Expr.subst, denH_quotMk]
    rw [trip_subst hα hΔ hσ hC δ₁ δ₂ ρ, trip_subst hr hΔ hσ hC δ₁ δ₂ ρ,
      trip_subst ha hΔ hσ hC δ₁ δ₂ ρ]⟩

theorem ok3_quotLift {η : Head ζ .quot} {l₁ l₂ : Level ℓ} {α r β f h a : Expr ζ ℓ n}
    (hα : SubstOK3 E M H₁ H₂ HR ν K.C Γ α) (hr : SubstOK3 E M H₁ H₂ HR ν K.C Γ r)
    (hβ : SubstOK3 E M H₁ H₂ HR ν K.C Γ β) (hf : SubstOK3 E M H₁ H₂ HR ν K.C Γ f)
    (hh : SubstOK3 E M H₁ H₂ HR ν K.C Γ h) (ha : SubstOK3 E M H₁ H₂ HR ν K.C Γ a) :
    SubstOK3 E M H₁ H₂ HR ν K.C Γ (.quotLift η l₁ l₂ α r β f h a) :=
  ⟨subst_quotLift (K := allClass hE) hα.1 hr.1 hβ.1 hf.1 hh.1 ha.1,
    subst_quotLift (K := allClass hE) hα.2.1 hr.2.1 hβ.2.1 hf.2.1 hh.2.1 ha.2.1, by
    intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
    simp only [Expr.subst, denH_quotLift]
    rw [trip_subst hα hΔ hσ hC δ₁ δ₂ ρ, trip_subst hr hΔ hσ hC δ₁ δ₂ ρ,
      trip_subst hβ hΔ hσ hC δ₁ δ₂ ρ, trip_subst hf hΔ hσ hC δ₁ δ₂ ρ,
      trip_subst hh hΔ hσ hC δ₁ δ₂ ρ, trip_subst ha hΔ hσ hC δ₁ δ₂ ρ]⟩

theorem ok3_quotInd {η : Head ζ .quot} {l : Level ℓ} {α r β f a : Expr ζ ℓ n}
    (hα : SubstOK3 E M H₁ H₂ HR ν K.C Γ α) (hr : SubstOK3 E M H₁ H₂ HR ν K.C Γ r)
    (hβ : SubstOK3 E M H₁ H₂ HR ν K.C Γ β) (hf : SubstOK3 E M H₁ H₂ HR ν K.C Γ f)
    (ha : SubstOK3 E M H₁ H₂ HR ν K.C Γ a) :
    SubstOK3 E M H₁ H₂ HR ν K.C Γ (.quotInd η l α r β f a) :=
  ⟨subst_quotInd (K := allClass hE) hα.1 hr.1 hβ.1 hf.1 ha.1,
    subst_quotInd (K := allClass hE) hα.2.1 hr.2.1 hβ.2.1 hf.2.1 ha.2.1, by
    intro m Δ σ hΔ hσ hC δ₁ δ₂ ρ
    simp only [Expr.subst, denH_quotInd]
    rw [trip_subst hα hΔ hσ hC δ₁ δ₂ ρ, trip_subst hr hΔ hσ hC δ₁ δ₂ ρ,
      trip_subst hβ hΔ hσ hC δ₁ δ₂ ρ, trip_subst hf hΔ hσ hC δ₁ δ₂ ρ,
      trip_subst ha hΔ hσ hC δ₁ δ₂ ρ]⟩

end Rules

/-! ## The induction -/

theorem denH_subst_aux (hE : EnvWF E) (K : SubstClassH E M H₁ H₂ HR ν) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    E[Γ] ⊢ ok → SubstOK3 E M H₁ H₂ HR ν K.C Γ e₁ ∧ SubstOK3 E M H₁ H₂ HR ν K.C Γ e₂ := by
  induction h with
  | var => exact fun _ => ⟨ok3_var hE _, ok3_var hE _⟩
  | symm _ ih => exact fun hΓ => (ih hΓ).symm
  | trans _ _ ih₁ ih₂ => exact fun hΓ => ⟨(ih₁ hΓ).1, (ih₂ hΓ).2⟩
  | sortDF => exact fun _ => ⟨ok3_sort hE _, ok3_sort hE _⟩
  | constDF => exact fun _ => ⟨ok3_const hE _ _, ok3_const hE _ _⟩
  | indDF _ _ ihps ihis =>
    exact fun hΓ => ⟨ok3_ind hE (fun p => (ihps p hΓ).1) (fun i => (ihis i hΓ).1),
      ok3_ind hE (fun p => (ihps p hΓ).2) (fun i => (ihis i hΓ).2)⟩
  | ctorDF _ _ _ _ _ _ ihps ihfds ihrecFds _ _ _ =>
    exact fun hΓ => ⟨ok3_ctor hE (fun p => (ihps p hΓ).1) (fun f => (ihfds f hΓ).1)
        (fun f => (ihrecFds f hΓ).1),
      ok3_ctor hE (fun p => (ihps p hΓ).2) (fun f => (ihfds f hΓ).2) (fun f => (ihrecFds f hΓ).2)⟩
  | recrDF _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj _ =>
    exact fun hΓ => ⟨ok3_recr hE (fun p => (ihps p hΓ).1) (fun t => (ihms t hΓ).1)
        (fun t c => (ihmins t c hΓ).1) (fun i => (ihis i hΓ).1) (ihmaj hΓ).1,
      ok3_recr hE (fun p => (ihps p hΓ).2) (fun t => (ihms t hΓ).2)
        (fun t c => (ihmins t c hΓ).2) (fun i => (ihis i hΓ).2) (ihmaj hΓ).2⟩
  | appDF _ _ _ _ _ _ _ ihf iha _ =>
    exact fun hΓ => ⟨ok3_app hE (ihf hΓ).1 (iha hΓ).1, ok3_app hE (ihf hΓ).2 (iha hΓ).2⟩
  | lamDF ht ht₁ ht₂ he₁ he₂ iht _ _ ihe₁ ihe₂ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
    exact ⟨ok3_lam hE hΓ ht.left he₁.left ht₁ (iht hΓ).1 (ihe₁ hΓ₁).1,
      ok3_lam hE hΓ ht.right he₂.right ht₂ (iht hΓ).2 (ihe₂ hΓ₂).2⟩
  | forallEDF ht h₁ h₂ iht ih₁ ih₂ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
    exact ⟨ok3_forallE hE hΓ ht.left h₁.left (iht hΓ).1 (ih₁ hΓ₁).1,
      ok3_forallE hE hΓ ht.right h₂.right (iht hΓ).2 (ih₂ hΓ₂).2⟩
  | defeqDF _ _ _ ih => exact ih
  | beta ht ht' he' _ _ _ iht _ ihe' ihe _ ihb =>
    intro hΓ
    have hΓt := hΓ.snoc ⟨_, ht⟩
    exact ⟨ok3_app hE (ok3_lam hE hΓ ht he' ht' (iht hΓ).1 (ihe' hΓt).1) (ihe hΓ).1,
      (ihb hΓ).1⟩
  | zeta _ _ _ _ _ _ _ ihb => exact fun hΓ => ⟨ok3_letE hE (ihb hΓ).1, (ihb hΓ).1⟩
  | @eta n Γ _ _ e t t' ht ht' htw hew _ iht _ _ ihew ihe =>
    intro hΓ
    have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨_, ht⟩
    have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have hvar := hΓt.var (Fin.last n)
      rwa [Ctx.get_last] at hvar
    have htwk' := ht'.wkFrom Γ #t[t] t
    have hbody : E[Γ.snoc t] ⊢ .app e.wk (.var (Fin.last n)) : t' := by
      have hb := Defeq.appDF htw htwk' hew hvar (by rw [Expr.inst_wkFrom_last]; exact ht')
      rwa [Expr.inst_wkFrom_last] at hb
    exact ⟨ok3_lam hE hΓ ht hbody ht' (iht hΓ).1
      (ok3_app hE (ihew hΓt).1 (ok3_var hE _)), (ihe hΓ).1⟩
  | etaStruct _ _ _ _ _ ihmaj ihr => exact fun hΓ => ⟨(ihr hΓ).1, (ihmaj hΓ).1⟩
  | proofIrrel _ _ _ _ ih₁ ih₂ => exact fun hΓ => ⟨(ih₁ hΓ).1, (ih₂ hΓ).1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact fun hΓ => ⟨(ihl hΓ).1, (ihr hΓ).1⟩
  | quotDF _ _ ihα ihr =>
    exact fun hΓ => ⟨ok3_quot hE (ihα hΓ).1 (ihr hΓ).1, ok3_quot hE (ihα hΓ).2 (ihr hΓ).2⟩
  | quotMkDF _ _ _ ihα ihr iha =>
    exact fun hΓ => ⟨ok3_quotMk hE (ihα hΓ).1 (ihr hΓ).1 (iha hΓ).1,
      ok3_quotMk hE (ihα hΓ).2 (ihr hΓ).2 (iha hΓ).2⟩
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact fun hΓ => ⟨ok3_quotLift hE (ihα hΓ).1 (ihr hΓ).1 (ihβ hΓ).1 (ihf hΓ).1 (ihh hΓ).1
        (iha hΓ).1,
      ok3_quotLift hE (ihα hΓ).2 (ihr hΓ).2 (ihβ hΓ).2 (ihf hΓ).2 (ihh hΓ).2 (iha hΓ).2⟩
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha _ =>
    exact fun hΓ => ⟨ok3_quotInd hE (ihα hΓ).1 (ihr hΓ).1 (ihβ hΓ).1 (ihf hΓ).1 (iha hΓ).1,
      ok3_quotInd hE (ihα hΓ).2 (ihr hΓ).2 (ihβ hΓ).2 (ihf hΓ).2 (iha hΓ).2⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact fun hΓ => ⟨(ihl hΓ).1, (ihr hΓ).1⟩
  | delta _ _ _ ihv => exact fun hΓ => ⟨ok3_const hE _ _, (ihv hΓ).1⟩

/-! ## Renamings, weakening, substitution, instantiation -/

/-- Substitutions by variables. -/
def renClassH : SubstClassH E M H₁ H₂ HR ν where
  C σ := ∀ v, ∃ w, σ v = .var w
  lift := by
    intro n m σ hσ v
    cases v using Fin.lastCases with
    | last => exact ⟨_, Subst.lift_last σ⟩
    | cast v =>
      obtain ⟨w, hw⟩ := hσ v
      exact ⟨_, by rw [Subst.lift_castSucc, hw]; rfl⟩
  wk := by
    intro n m Γ Δ σ hC _ _ s _ v δ₁ δ₂ ρ x₁ x₂ r
    obtain ⟨w, hw⟩ := hC v
    rw [hw]
    change denH E M H₁ H₂ HR ν _ (.var _) _ _ _ = _
    simp [Ren.wkFrom]

/-- **Weakening** of the relational denotation. -/
theorem denH_wk (hE : EnvWF E) {m : Nat} {Δ : Ctx ζ ℓ 0 m} (hΔ : E[Δ] ⊢ ok) {s : Expr ζ ℓ m}
    (hs : E[Δ] ⊢ s typ) {u T : Expr ζ ℓ m} (hu : E[Δ] ⊢ u : T) (δ₁ : Fin m → M.M₁.Obj)
    (δ₂ : Fin m → M.M₂.Obj) (ρ : Fin m → ZFSet.{w}) (x₁ : M.M₁.Obj) (x₂ : M.M₂.Obj)
    (r : ZFSet.{w}) :
    denH E M H₁ H₂ HR ν (Δ.snoc s) u.wk (Fin.snoc (α := fun _ => M.M₁.Obj) δ₁ x₁)
        (Fin.snoc (α := fun _ => M.M₂.Obj) δ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r) =
      denH E M H₁ H₂ HR ν Δ u δ₁ δ₂ ρ := by
  have h := (denH_subst_aux hE (renClassH (M := M) (H₁ := H₁) (H₂ := H₂) (HR := HR) (ν := ν))
    hu hΔ).1.2.2 (Δ.snoc s) Subst.wk (hΔ.snoc hs) (SubstWF.wk s hΔ) (fun v => ⟨_, rfl⟩)
    (Fin.snoc δ₁ x₁) (Fin.snoc δ₂ x₂) (Fin.snoc ρ r)
  rw [Expr.subst_wk] at h
  rw [h]
  congr 1 <;> funext v <;> simp [Subst.wk]

/-- All typed substitutions. -/
def allClassH (hE : EnvWF E) : SubstClassH E M H₁ H₂ HR ν where
  C _ := True
  lift _ := trivial
  wk := by
    intro n m Γ Δ σ _ hΔ hσ s hs v δ₁ δ₂ ρ x₁ x₂ r
    exact denH_wk hE hΔ hs (hσ v) δ₁ δ₂ ρ x₁ x₂ r

/-- **Substitution is composition**, for the relational denotation. -/
theorem denH_subst (hE : EnvWF E) {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
    (hΓ : E[Γ] ⊢ ok) (hΔ : E[Δ] ⊢ ok) {σ : Subst ζ ℓ n m} (hσ : E[Δ] ⊢ σ ⊣ Γ) {e t : Expr ζ ℓ n}
    (he : E[Γ] ⊢ e : t) (δ₁ : Fin m → M.M₁.Obj) (δ₂ : Fin m → M.M₂.Obj)
    (ρ : Fin m → ZFSet.{w}) :
    denH E M H₁ H₂ HR ν Δ (e.subst σ) δ₁ δ₂ ρ =
      denH E M H₁ H₂ HR ν Γ e (fun v => den E M.M₁ H₁ ν Δ (σ v) δ₁)
        (fun v => den E M.M₂ H₂ ν Δ (σ v) δ₂) (fun v => denH E M H₁ H₂ HR ν Δ (σ v) δ₁ δ₂ ρ) :=
  (denH_subst_aux hE (allClassH hE (M := M) (H₁ := H₁) (H₂ := H₂) (HR := HR) (ν := ν)) he
    hΓ).1.2.2 Δ σ hΔ hσ trivial δ₁ δ₂ ρ

/-- **Instantiation** of a bound variable, for the relational denotation. -/
theorem denH_inst (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t v : Expr ζ ℓ n}
    {e' t' : Expr ζ ℓ (n + 1)} (he' : E[Γ.snoc t] ⊢ e' : t') (hv : E[Γ] ⊢ v : t)
    (γ₁ : Fin n → M.M₁.Obj) (γ₂ : Fin n → M.M₂.Obj) (ρ : Fin n → ZFSet.{w}) :
    denH E M H₁ H₂ HR ν Γ (e'.inst v) γ₁ γ₂ ρ =
      denH E M H₁ H₂ HR ν (Γ.snoc t) e' (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ (den E M.M₁ H₁ ν Γ v γ₁))
        (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ (den E M.M₂ H₂ ν Γ v γ₂))
        (Fin.snoc (α := fun _ => ZFSet.{w}) ρ (denH E M H₁ H₂ HR ν Γ v γ₁ γ₂ ρ)) := by
  have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc (Defeq.regular hv)
  rw [Expr.inst, denH_subst hE hΓt hΓ (SubstWF.inst hΓ hv) he' γ₁ γ₂ ρ]
  congr 1 <;> funext i <;> cases i using Fin.lastCases <;> simp [Subst.id]

end NaturalModel.HRelStruct
