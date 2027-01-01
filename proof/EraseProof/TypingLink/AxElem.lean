import NaturalModel.Tower.AxExt
import EraseProof.Test.NVADefs

/-!
# Elements of the types of `propext` and `Classical.choice`

The block of `Iff` (`Nonempty`) of a program is the literal one of Metalean only up to conversion, so the axiom of the program is not
literally the one of `ClassicalEnv`. In an environment with the literal block and the classical axiom, the recursor of the program's
`Iff` gives an element of the program's axiom (`propext_elem`, `choice_elem`). The recursor enters by its type only (`iffRecT`,
`nonemptyRecT`), so no block is unfolded.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TypingLink

open Metalean (Sigs Sig Env Ctx Head ConstKind Expr Defeq EnvWF Level IndSig Subst Ren)
open Metalean.ClassicalEnv (propextType classicalChoiceType)
open EraseProof.Test (subst_extend_apply)
open EraseProof.Test.NV1 (app_typed typed_of_eq var_of_get)
open EraseProof.Test.NVA

variable {ζ : Sigs}

/-- A type with two parameters, none of the counts being literal. -/
def ind2 {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (hi : ι.nindices s = 0) {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (a b : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind η s ls (fun p => if p.val = 0 then a else b) fun i => absurd i.isLt (by omega)

/-- A type with one parameter. -/
def ind1 {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (hi : ι.nindices s = 0) {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (a : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind η s ls (fun _ => a) fun i => absurd i.isLt (by omega)

/-- `Eq.{1} Prop a b`, as in `propextType`. -/
def eqP (η : Head ζ (.inductive Metalean.Eq.sig)) {ℓ n : Nat} (a b : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind η ⟨0, by decide⟩ (fun _ => .succ .zero) ![.prop, a] ![b]

/-- The motive `fun _ : X => R`. -/
def mot {ℓ n : Nat} (X R : Expr ζ ℓ n) : Expr ζ ℓ n := .lam X R.wk

section
variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {hi : ι.nindices s = 0} {ℓ n m : Nat} {ls : Fin ι.nlevels → Level ℓ}
  {a b : Expr ζ ℓ n}

@[simp] theorem ind2_subst (σ : Subst ζ ℓ n m) : (ind2 η s hi ls a b).subst σ = ind2 η s hi ls (a.subst σ) (b.subst σ) := by
  simp only [ind2, Expr.subst]
  congr 1
  · funext p; split <;> rfl
  · funext i; exact absurd i.isLt (by omega)

@[simp] theorem ind2_rename (ρ : Ren n m) : (ind2 η s hi ls a b).rename ρ = ind2 η s hi ls (a.rename ρ) (b.rename ρ) := by
  simp only [ind2, Expr.rename]
  congr 1
  · funext p; split <;> rfl
  · funext i; exact absurd i.isLt (by omega)

@[simp] theorem ind1_subst (σ : Subst ζ ℓ n m) : (ind1 η s hi ls a).subst σ = ind1 η s hi ls (a.subst σ) := by
  simp only [ind1, Expr.subst]
  congr 1
  funext i; exact absurd i.isLt (by omega)

@[simp] theorem ind1_rename (ρ : Ren n m) : (ind1 η s hi ls a).rename ρ = ind1 η s hi ls (a.rename ρ) := by
  simp only [ind1, Expr.rename]
  congr 1
  funext i; exact absurd i.isLt (by omega)

@[simp] theorem ind2_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) : (ind2 η s hi ls a b).map pre = ind2 (η.map pre) s hi ls (a.map pre) (b.map pre) := by
  simp only [ind2, Expr.map]
  congr 1
  · funext p; split <;> rfl
  · funext i; exact absurd i.isLt (by omega)

@[simp] theorem ind1_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) : (ind1 η s hi ls a).map pre = ind1 (η.map pre) s hi ls (a.map pre) := by
  simp only [ind1, Expr.map]
  congr 1
  funext i; exact absurd i.isLt (by omega)

@[simp] theorem eqP_rename (η : Head ζ (.inductive Metalean.Eq.sig)) (ρ : Ren n m) : (eqP η a b).rename ρ = eqP η (a.rename ρ) (b.rename ρ) := by
  simp [eqP, Expr.rename, funext_iff, Fin.forall_fin_one, Fin.forall_fin_two]

@[simp] theorem eqP_subst (η : Head ζ (.inductive Metalean.Eq.sig)) (σ : Subst ζ ℓ n m) :
    (eqP η a b).subst σ = eqP η (a.subst σ) (b.subst σ) := by
  simp [eqP, Expr.subst, funext_iff, Fin.forall_fin_one, Fin.forall_fin_two]

@[simp] theorem mot_subst (X R : Expr ζ ℓ n) (σ : Subst ζ ℓ n m) : (mot X R).subst σ = mot (X.subst σ) (R.subst σ) := by
  simp [mot, Expr.subst]

@[simp] theorem mot_rename (X R : Expr ζ ℓ n) (ρ : Ren n m) : (mot X R).rename ρ = mot (X.rename ρ) (R.rename ρ) := by
  simp [mot, Expr.rename, Expr.wk, Expr.wkFrom]

end

/-- An abstraction over a well-formed type. -/
theorem lam_typed {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {b B : Expr ζ ℓ (n + 1)} (hA : E[Γ] ⊢ A typ)
    (hb : E[Γ.snoc A] ⊢ b : B) : E[Γ] ⊢ .lam A b : .forallE A B := by
  obtain ⟨_, hA⟩ := hA
  obtain ⟨_, hB⟩ := hb.regular
  exact .lamDF hA hB hB hb hb

theorem mot_typed {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {X R : Expr ζ ℓ n} {l : Level ℓ} (hX : E[Γ] ⊢ X typ)
    (hR : E[Γ] ⊢ R : .sort l) : E[Γ] ⊢ mot X R : .forallE X (.sort l) :=
  lam_typed hX (hR.wk X)

/-- A constant motive applied to anything is its value. -/
theorem mot_app {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {X R c T : Expr ζ ℓ n}
    (h : E[Γ] ⊢ .app (mot X R) c : T) : E[Γ] ⊢ .app (mot X R) c ≡ R : T := by
  have := Metalean.WHRedS.defeq hE hΓ (.single .beta) h
  rwa [Expr.inst_wk] at this

/-- The same for types. -/
theorem mot_app_ty {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {X R c : Expr ζ ℓ n}
    (h : E[Γ] ⊢ .app (mot X R) c typ) : E[Γ] ⊢ .app (mot X R) c ≡ R typ :=
  .ofDefEq (mot_app hE hΓ h.choose_spec)

/-- Bring substitutions and renamings to the leaves. -/
syntax (name := _axs) "axs" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| axs $[$loc]?) => `(tactic| simp [Expr.inst, Expr.subst, Expr.rename, Subst.lift, subst_extend_apply, Subst.id, Expr.wk,
      Expr.wkFrom, Ren.wkFrom, Ren.lift] $[$loc]?)

/-! ## `Classical.choice` -/

/-- The type of `Nonempty.rec`; `c₀` is `Nonempty.intro` applied to the field. -/
def nonemptyRecT {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (hi : ι.nindices s = 0) (ls : Fin ι.nlevels → Level 1)
    (c₀ : Expr ζ 1 3) : Expr ζ 1 0 :=
  .forallE (.sort (.param 0)) (.forallE (.forallE (ind1 η s hi ls #0) .prop)
    (.forallE (.forallE #0 (.app #1 c₀)) (.forallE (ind1 η s hi ls #0) (.app #1 #3))))

section
variable {F : Env ζ} {η' : Head ζ (.inductive Metalean.Nonempty.sig)}

/-- `Nonempty a` of the literal block. -/
def neT (η' : Head ζ (.inductive Metalean.Nonempty.sig)) {n : Nat} (a : Expr ζ 1 n) : Expr ζ 1 n :=
  .ind η' ⟨0, by decide⟩ (fun _ => .param ⟨0, by decide⟩) ![a] ![]

@[simp] theorem neT_rename {n m : Nat} {a : Expr ζ 1 n} (ρ : Ren n m) : (neT η' a).rename ρ = neT η' (a.rename ρ) := by
  simp [neT, Expr.rename, funext_iff, Fin.forall_fin_one]

@[simp] theorem neT_subst {n m : Nat} {a : Expr ζ 1 n} (σ : Subst ζ 1 n m) : (neT η' a).subst σ = neT η' (a.subst σ) := by
  simp [neT, Expr.subst, funext_iff, Fin.forall_fin_one]

theorem neT_typed (hb : (F.get η').block = Metalean.Nonempty.block) {n : Nat} {Γ : Ctx ζ 1 0 n} {a : Expr ζ 1 n}
    (ha : F[Γ] ⊢ a : .sort (.param 0)) : F[Γ] ⊢ neT η' a : .prop := by
  suffices h : F[Γ] ⊢ neT η' a : .sort (F.get η').block.level{fun _ : Fin 1 => (.param 0 : Level 1)} by
    simpa [hb, Metalean.Nonempty.block] using h
  apply Defeq.indDF
  · intro p; fin_cases p; rw [hb]; exact ha
  · exact fun i => Fin.elim0 i

/-- `Nonempty.intro x` of the literal block. -/
theorem neT_intro (hb : (F.get η').block = Metalean.Nonempty.block) {n : Nat} {Γ : Ctx ζ 1 0 n} {a x : Expr ζ 1 n}
    (ha : F[Γ] ⊢ a : .sort (.param 0)) (hx : F[Γ] ⊢ x : a) : ∃ y, F[Γ] ⊢ y : neT η' a := by
  have h0 := neT_typed hb ha
  have h := Defeq.ctorDF (E := F) (Γ := Γ) (η := η') (s := ⟨0, by decide⟩) (c := ⟨0, by decide⟩) (ls := fun _ => .param ⟨0, by decide⟩)
    (ps₁ := ![a]) (ps₂ := ![a]) (fds₁ := ![x]) (fds₂ := ![x]) (recFds₁ := ![]) (recFds₂ := ![])
    (fieldLevels := ![.param 0]) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => by fin_cases p; rw [hb]; exact ha)
    (fun f => by fin_cases f; rw [hb]; simp [Expr.subst]; exact hx)
    (fun f => Fin.elim0 f)
    (fun f => by fin_cases f; rw [hb]; simp [Metalean.Ctor.ordinaryFieldExpr, Expr.subst]; exact ha)
    (fun f => Fin.elim0 f)
    (by
      rw [hb]
      convert h0 using 2
      · simp only [neT]; congr 1; funext i; exact i.elim0
      · simp only [neT]; congr 1; funext i; exact i.elim0
      · simp [Metalean.Nonempty.block])
  refine ⟨_, typed_of_eq h ?_⟩
  simp only [neT]; congr 1; funext i; exact i.elim0

theorem choice_elem (hF : EnvWF F) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} (hi : ι.nindices s = 0)
    {ls : Fin ι.nlevels → Level 1} {r c : Expr ζ 1 0} {c₀ : Expr ζ 1 3} (hb : (F.get η').block = Metalean.Nonempty.block)
    (hT : F[.nil] ⊢ .forallE (.sort (.param 0)) (.forallE (ind1 η s hi ls #0) #0) typ)
    (hr : F[.nil] ⊢ r : nonemptyRecT η s hi ls c₀) (hc : F[.nil] ⊢ c : classicalChoiceType η') :
    ∃ a, F[.nil] ⊢ a : .forallE (.sort (.param 0)) (.forallE (ind1 η s hi ls #0) #0) := by
  obtain ⟨hS, hT⟩ := hT.choose_spec.forallE_inv
  obtain ⟨hN, -⟩ := hT.choose_spec.forallE_inv
  let Γ₁ : Ctx ζ 1 0 1 := Ctx.nil.snoc (.sort (.param 0))
  let Γ₂ : Ctx ζ 1 0 2 := Γ₁.snoc (ind1 η s hi ls #0)
  have h1 : F[Γ₁] ⊢ ok := .snoc .nil hS
  have h2 : F[Γ₂] ⊢ ok := .snoc h1 hN
  have hα : F[Γ₂] ⊢ #0 : .sort (.param 0) := var_of_get h2 ⟨0, by decide⟩ (by arsx [Γ₁, Γ₂])
  have hh : F[Γ₂] ⊢ #1 : ind1 η s hi ls #0 := var_of_get h2 ⟨1, by decide⟩ (by arsx [Γ₁, Γ₂])
  have hM : F[Γ₂] ⊢ mot (ind1 η s hi ls #0) (neT η' #0) : .forallE (ind1 η s hi ls #0) .prop :=
    mot_typed hh.regular (neT_typed hb hα)
  -- the recursor at the parameter and the motive
  obtain ⟨c₁, r1⟩ : ∃ c₁ : Expr ζ 1 4, F[Γ₂] ⊢ .app r.wkClosed #0 : .forallE (.forallE (ind1 η s hi ls #0) .prop)
      (.forallE (.forallE #0 (.app #2 c₁)) (.forallE (ind1 η s hi ls #0) (.app #2 #4))) := by
    have r1 := app_typed (hr.wkClosed (Γ := Γ₂)) (t := .sort (.param 0)) (a := #0) hα
    simp only [Expr.inst, ind1_rename, ind1_subst, Expr.rename, Expr.subst] at r1
    exact ⟨_, r1⟩
  obtain ⟨c₂, r2⟩ : ∃ c₂ : Expr ζ 1 3, F[Γ₂] ⊢ .app (.app r.wkClosed #0) (mot (ind1 η s hi ls #0) (neT η' #0)) :
      .forallE (.forallE #0 (.app (mot (ind1 η s hi ls #0) (neT η' #0)) c₂))
        (.forallE (ind1 η s hi ls #0) (.app (mot (ind1 η s hi ls #0) (neT η' #0)) #3)) := by
    have r2 := app_typed r1 hM
    axs at r2
    exact ⟨_, r2⟩
  -- the minor premise
  obtain ⟨⟨_, hd⟩, -⟩ := r2.regular.choose_spec.forallE_inv
  obtain ⟨hA, hB⟩ := hd.forallE_inv
  have h3 : F[Γ₂.snoc #0] ⊢ ok := .snoc h2 hA
  obtain ⟨y, hy⟩ := neT_intro hb (Γ := Γ₂.snoc #0) (a := #0) (x := #2) (var_of_get h3 ⟨0, by decide⟩ (by arsx [Γ₁, Γ₂]))
    (var_of_get h3 ⟨2, by decide⟩ (by arsx [Γ₁, Γ₂]))
  have hm := lam_typed hA ((mot_app_ty hF h3 hB).symm.conv hy)
  have r3 := app_typed r2 hm
  axs at r3
  have r4 := app_typed r3 hh
  axs at r4
  have r5 := (mot_app_ty hF h2 r4.regular).conv r4
  -- the classical axiom
  have r6 := app_typed (hc.wkClosed (Γ := Γ₂)) (t := .sort (.param 0)) (a := #0) hα
  have r7 := app_typed (typed_of_eq r6 (T' := .forallE (neT η' #0) #0) (by
    axs; simp [neT, funext_iff, Fin.forall_fin_one])) r5
  exact ⟨_, lam_typed hS (lam_typed hN (typed_of_eq r7 (by axs)))⟩

end

/-! ## `propext` -/

/-- The type of `Iff.rec.{0}`; `c₀` is `Iff.intro` applied to the fields. -/
def iffRecT {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (hi : ι.nindices s = 0) (ls : Fin ι.nlevels → Level 0)
    (c₀ : Expr ζ 0 5) : Expr ζ 0 0 :=
  .forallE .prop (.forallE .prop (.forallE (.forallE (ind2 η s hi ls #0 #1) .prop)
    (.forallE (.forallE (.forallE #0 #1) (.forallE (.forallE #1 #0) (.app #2 c₀))) (.forallE (ind2 η s hi ls #0 #1) (.app #2 #4)))))

section
variable {F : Env ζ} {η' : Head ζ (.inductive Metalean.Iff.sig)}

/-- `a ↔ b` of the literal block. -/
def ifT (η' : Head ζ (.inductive Metalean.Iff.sig)) {n : Nat} (a b : Expr ζ 0 n) : Expr ζ 0 n :=
  .ind η' ⟨0, by decide⟩ ![] ![a, b] ![]

@[simp] theorem ifT_rename {n m : Nat} {a b : Expr ζ 0 n} (ρ : Ren n m) : (ifT η' a b).rename ρ = ifT η' (a.rename ρ) (b.rename ρ) := by
  simp [ifT, Expr.rename, funext_iff, Fin.forall_fin_two]

@[simp] theorem ifT_subst {n m : Nat} {a b : Expr ζ 0 n} (σ : Subst ζ 0 n m) : (ifT η' a b).subst σ = ifT η' (a.subst σ) (b.subst σ) := by
  simp [ifT, Expr.subst, funext_iff, Fin.forall_fin_two]

theorem propextType_eq (ηeq : Head ζ (.inductive Metalean.Eq.sig)) :
    propextType ηeq η' = .forallE .prop (.forallE .prop (.forallE (ifT η' #0 #1) (eqP ηeq #0 #1))) := rfl

theorem ifT_typed (hb : (F.get η').block = Metalean.Iff.block) {n : Nat} {Γ : Ctx ζ 0 0 n} {a b : Expr ζ 0 n}
    (ha : F[Γ] ⊢ a : .prop) (hb' : F[Γ] ⊢ b : .prop) : F[Γ] ⊢ ifT η' a b : .prop := by
  suffices h : F[Γ] ⊢ ifT η' a b : .sort (F.get η').block.level{(![] : Fin 0 → Level 0)} by
    simpa [hb, Metalean.Iff.block] using h
  apply Defeq.indDF
  · intro p; fin_cases p <;> rw [hb]
    · exact ha
    · exact hb'
  · exact fun i => Fin.elim0 i

theorem eqP_typed {ηeq : Head ζ (.inductive Metalean.Eq.sig)} (hbe : (F.get ηeq).block = Metalean.Eq.block) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {a b : Expr ζ 0 n} (ha : F[Γ] ⊢ a : .prop) (hb : F[Γ] ⊢ b : .prop) : F[Γ] ⊢ eqP ηeq a b : .prop := by
  suffices h : F[Γ] ⊢ eqP ηeq a b : .sort (F.get ηeq).block.level{fun _ : Fin 1 => (.succ .zero : Level 0)} by
    simpa [hbe, Metalean.Eq.block] using h
  apply Defeq.indDF
  · intro p; fin_cases p <;> rw [hbe]
    · exact .sortDF
    · exact ha
  · intro i; fin_cases i; rw [hbe]; exact hb

/-- `Iff.intro x y` of the literal block. -/
theorem ifT_intro (hb : (F.get η').block = Metalean.Iff.block) {n : Nat} {Γ : Ctx ζ 0 0 n} {a b x y : Expr ζ 0 n}
    (ha : F[Γ] ⊢ a : .prop) (hb' : F[Γ] ⊢ b : .prop) (hx : F[Γ] ⊢ x : .forallE a b.wk) (hy : F[Γ] ⊢ y : .forallE b a.wk) :
    ∃ z, F[Γ] ⊢ z : ifT η' a b := by
  have h0 := ifT_typed hb ha hb'
  have hab : ∀ {a b : Expr ζ 0 n}, F[Γ] ⊢ a : .prop → F[Γ] ⊢ b : .prop →
      F[Γ] ⊢ .forallE a b.wk : .sort (.imax .zero .zero) := fun ha hb => Defeq.forallEDF ha (hb.wk _) (hb.wk _)
  have h := Defeq.ctorDF (E := F) (Γ := Γ) (η := η') (s := ⟨0, by decide⟩) (c := ⟨0, by decide⟩) (ls := ![])
    (ps₁ := ![a, b]) (ps₂ := ![a, b]) (fds₁ := ![x, y]) (fds₂ := ![x, y]) (recFds₁ := ![]) (recFds₂ := ![])
    (fieldLevels := ![.imax .zero .zero, .imax .zero .zero]) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => by
      fin_cases p <;> rw [hb]
      · exact ha
      · exact hb')
    (fun f => by
      fin_cases f <;> rw [hb]
      · simp [Expr.subst, Subst.lift]; exact hx
      · simp [Expr.subst, Subst.lift]; exact hy)
    (fun f => Fin.elim0 f)
    (fun f => by
      fin_cases f <;> rw [hb]
      · simp [Metalean.Ctor.ordinaryFieldExpr, Expr.subst, Subst.lift]; exact hab ha hb'
      · simp [Metalean.Ctor.ordinaryFieldExpr, Expr.subst, Subst.lift]; exact hab hb' ha)
    (fun f => Fin.elim0 f)
    (by
      rw [hb]
      convert h0 using 2
      · simp only [ifT]; congr 1; funext i; exact i.elim0
      · simp only [ifT]; congr 1; funext i; exact i.elim0
      · simp [Metalean.Iff.block])
  refine ⟨_, typed_of_eq h ?_⟩
  simp only [ifT]; congr 1; funext i; exact i.elim0

theorem propext_elem (hF : EnvWF F) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} (hi : ι.nindices s = 0)
    {ls : Fin ι.nlevels → Level 0} {ηeq : Head ζ (.inductive Metalean.Eq.sig)} {r c : Expr ζ 0 0} {c₀ : Expr ζ 0 5}
    (hbe : (F.get ηeq).block = Metalean.Eq.block) (hb : (F.get η').block = Metalean.Iff.block)
    (hT : F[.nil] ⊢ .forallE .prop (.forallE .prop (.forallE (ind2 η s hi ls #0 #1) (eqP ηeq #0 #1))) typ)
    (hr : F[.nil] ⊢ r : iffRecT η s hi ls c₀) (hc : F[.nil] ⊢ c : propextType ηeq η') :
    ∃ a, F[.nil] ⊢ a : .forallE .prop (.forallE .prop (.forallE (ind2 η s hi ls #0 #1) (eqP ηeq #0 #1))) := by
  rw [propextType_eq] at hc
  obtain ⟨hP, hT⟩ := hT.choose_spec.forallE_inv
  obtain ⟨hP', hT⟩ := hT.choose_spec.forallE_inv
  obtain ⟨hI, hEq⟩ := hT.choose_spec.forallE_inv
  let Γ₁ : Ctx ζ 0 0 1 := Ctx.nil.snoc .prop
  let Γ₂ : Ctx ζ 0 0 2 := Γ₁.snoc .prop
  let Γ₃ : Ctx ζ 0 0 3 := Γ₂.snoc (ind2 η s hi ls #0 #1)
  have h1 : F[Γ₁] ⊢ ok := .snoc .nil hP
  have h2 : F[Γ₂] ⊢ ok := .snoc h1 hP'
  have h3 : F[Γ₃] ⊢ ok := .snoc h2 hI
  have ha : F[Γ₃] ⊢ #0 : .prop := var_of_get h3 ⟨0, by decide⟩ (by arsx [Γ₁, Γ₂, Γ₃])
  have hb₁ : F[Γ₃] ⊢ #1 : .prop := var_of_get h3 ⟨1, by decide⟩ (by arsx [Γ₁, Γ₂, Γ₃])
  have hh : F[Γ₃] ⊢ #2 : ind2 η s hi ls #0 #1 := var_of_get h3 ⟨2, by decide⟩ (by arsx [Γ₁, Γ₂, Γ₃])
  have hR : F[Γ₃] ⊢ eqP ηeq #0 #1 : .prop := eqP_typed hbe ha hb₁
  have hM := mot_typed hh.regular hR
  obtain ⟨c₁, r1⟩ : ∃ c₁ : Expr ζ 0 7, F[Γ₃] ⊢ .app r.wkClosed #0 : .forallE .prop (.forallE (.forallE (ind2 η s hi ls #0 #3) .prop)
      (.forallE (.forallE (.forallE #0 #3) (.forallE (.forallE #3 #0) (.app #4 c₁))) (.forallE (ind2 η s hi ls #0 #3) (.app #4 #6)))) := by
    have r1 := app_typed (hr.wkClosed (Γ := Γ₃)) (t := .prop) (a := #0) ha
    simp only [Expr.inst, ind2_rename, ind2_subst, Expr.rename, Expr.subst] at r1
    exact ⟨_, r1⟩
  obtain ⟨c₂, r2⟩ : ∃ c₂ : Expr ζ 0 6, F[Γ₃] ⊢ .app (.app r.wkClosed #0) #1 : .forallE (.forallE (ind2 η s hi ls #0 #1) .prop)
      (.forallE (.forallE (.forallE #0 #1) (.forallE (.forallE #1 #0) (.app #3 c₂))) (.forallE (ind2 η s hi ls #0 #1) (.app #3 #5))) := by
    have r2 := app_typed r1 hb₁
    axs at r2
    exact ⟨_, r2⟩
  obtain ⟨c₃, r3⟩ : ∃ c₃ : Expr ζ 0 5, F[Γ₃] ⊢ .app (.app (.app r.wkClosed #0) #1) (mot (ind2 η s hi ls #0 #1) (eqP ηeq #0 #1)) :
      .forallE (.forallE (.forallE #0 #1) (.forallE (.forallE #1 #0) (.app (mot (ind2 η s hi ls #0 #1) (eqP ηeq #0 #1)) c₃)))
        (.forallE (ind2 η s hi ls #0 #1) (.app (mot (ind2 η s hi ls #0 #1) (eqP ηeq #0 #1)) #4)) := by
    have r3 := app_typed r2 hM
    axs at r3
    exact ⟨_, r3⟩
  -- the minor premise
  obtain ⟨⟨_, hd⟩, -⟩ := r3.regular.choose_spec.forallE_inv
  obtain ⟨hA, ⟨_, hd⟩⟩ := hd.forallE_inv
  obtain ⟨hB, hC⟩ := hd.forallE_inv
  let Γ₄ : Ctx ζ 0 0 4 := Γ₃.snoc (.forallE #0 #1)
  let Γ₅ : Ctx ζ 0 0 5 := Γ₄.snoc (.forallE #1 #0)
  have h4 : F[Γ₄] ⊢ ok := .snoc h3 hA
  have h5 : F[Γ₅] ⊢ ok := .snoc h4 hB
  have ha' : F[Γ₅] ⊢ #0 : .prop := var_of_get h5 ⟨0, by decide⟩ (by arsx [Γ₁, Γ₂, Γ₃, Γ₄, Γ₅])
  have hb' : F[Γ₅] ⊢ #1 : .prop := var_of_get h5 ⟨1, by decide⟩ (by arsx [Γ₁, Γ₂, Γ₃, Γ₄, Γ₅])
  obtain ⟨z, hz⟩ := ifT_intro hb ha' hb' (x := #3) (y := #4) (var_of_get h5 ⟨3, by decide⟩ (by arsx [Γ₁, Γ₂, Γ₃, Γ₄, Γ₅]))
    (var_of_get h5 ⟨4, by decide⟩ (by arsx [Γ₁, Γ₂, Γ₃, Γ₄, Γ₅]))
  -- the classical axiom at the two propositions
  obtain ⟨y, hy⟩ : ∃ y, F[Γ₅] ⊢ y : eqP ηeq #0 #1 := by
    have q1 := app_typed (hc.wkClosed (Γ := Γ₅)) (t := .prop) (a := #0) ha'
    have q2 := app_typed (typed_of_eq q1 (T' := .forallE .prop (.forallE (ifT η' #0 #5) (eqP ηeq #0 #5))) (by axs)) hb'
    have q3 := app_typed (typed_of_eq q2 (T' := .forallE (ifT η' #0 #1) (eqP ηeq #0 #1)) (by axs)) hz
    exact ⟨_, typed_of_eq q3 (by axs)⟩
  have hm := lam_typed hA (lam_typed hB ((mot_app_ty hF h5 hC).symm.conv hy))
  have r4 := app_typed r3 hm
  axs at r4
  have r5 := app_typed r4 hh
  axs at r5
  have r6 := (mot_app_ty hF h3 r5.regular).conv r5
  exact ⟨_, lam_typed hP (lam_typed hP' (lam_typed hI r6))⟩

end

end TypingLink
