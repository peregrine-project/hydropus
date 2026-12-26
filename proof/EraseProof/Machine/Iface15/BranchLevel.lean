import EraseProof.MachineEnv.FOTy
import EraseProof.Core.Steps
import EraseProof.Machine.Trav.M.NatI
import NaturalModel.Norm.Norm4VarSep

/-!
# The successor branch of `Nat.casesOn.{u}` is not erasable

A branch `s a` of a typed spine `Nat.casesOn.{u} motive n z s` has the type `motive _ : Sort l`, `l` the
translation of `u`. A term is erasable when its type is a proposition or an arity:

* a proposition has `l = 0`;
* an arity has a level that is not `0` at any valuation (`shape_level_ne`: the sort of `Π x : A. Sort v`
  is `imax _ (v + 1)`).

So where `l` is `0` at one valuation and not at another, as for a level *parameter* `u`, the branch is not
erasable, whatever the motive, the branch and the locals are (`not_erasable_of_level`). Where `l` is
not `0`, the branch is not erasable when its type is not an arity: a Π-type into an inductive type
(`EndInd`) or a variable applied to arguments (`VarHead`).

* `PiMot`, `CasesTy`: the shape of the translated type of `Nat.casesOn`;
* `casesSpine_typed`, `branch_app_typed`: the type of the branch, from the typing of the spine alone.

The statement is about the typing with `u` a parameter. At the instance `u := 0` the motive may be a
proposition, and then the branch is a proof.

Counterpart: none in MetaRocq (its `tCase` is not a constant applied to a motive); compare MetaRocq's
`Is_type_or_proof` (`MR E/EArities.v`).
-/

open Lean Erasure EraseProof
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)

namespace EraseProof.Machine.Iface15

open EraseProof.MachineEnv EraseProof.MachineEnv.FO NaturalModel.Norm

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- **The level of a sort under Π-binders is not `0` at any valuation.** Counterpart: none. -/
theorem shape_level_ne (hE : EnvWF E) {n : Nat} {X : Metalean.Expr ζ ℓ n} (hX : Shape X) :
    ∀ {Γ : Ctx ζ ℓ 0 n} {l : Metalean.Level ℓ}, E[Γ] ⊢ ok → E[Γ] ⊢ X : .sort l →
      ∀ ν, l.eval ν ≠ 0 := by
  induction hX with
  | sort =>
    intro Γ l hΓ h ν
    rw [TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ h Defeq.sortDF)]
    simp
  | forallE _ ih =>
    intro Γ l hΓ h ν
    obtain ⟨l₁, l₂, hA, hB, hs⟩ := Defeq.forallE_ty_inv h
    rw [TypeEq.sort_inj hE hΓ hs]
    have h2 := ih (.snoc hΓ ⟨_, hA⟩) hB ν
    have := Nat.le_imax_right (n := Metalean.Level.eval ν l₁) (m := Metalean.Level.eval ν l₂)
    simp only [Metalean.Level.eval_imax]
    omega

/-- The level of an arity is not `0` at any valuation. -/
theorem arity_level_ne (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {T : Metalean.Expr ζ ℓ n} {l : Metalean.Level ℓ} (hT : E[Γ] ⊢ T : .sort l) (h : IsArity E Γ T)
    (ν) : l.eval ν ≠ 0 := by
  obtain ⟨X, hX, hTX⟩ := arity_shape h
  obtain ⟨k, hk⟩ := TypeEq.sort_uniq hE hΓ hTX
  obtain rfl := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hk.left hT)
  exact shape_level_ne hE hX hΓ hk.right ν

/-- **A term is not erasable when the level of its type is not `0` and its type is not an arity.** -/
theorem not_erasable_of (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {t T : Metalean.Expr ζ ℓ n} {l : Metalean.Level ℓ} (ht : E[Γ] ⊢ t : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l ≠ .zero) (ha : ∀ X, Shape X → ¬ E[Γ] ⊢ T ≡ X typ) : ¬ IsErasable E Γ t := by
  rintro ⟨T', ht', hT'⟩
  have hq : E[Γ] ⊢ T' ≡ T typ := Defeq.uniqTy hE hΓ ht' ht
  rcases hT' with hT' | hT'
  · obtain ⟨X, hX, hTX⟩ := arity_shape hT'
    exact ha X hX (hq.symm.trans hTX)
  · exact hl (TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hT (prop_of_typeEq hE hΓ hT' hq)))

/-- **A term is not erasable when the level of its type is `0` at one valuation and not at another.**
Counterpart: none. -/
theorem not_erasable_of_level (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {t T : Metalean.Expr ζ ℓ n} {l : Metalean.Level ℓ} (ht : E[Γ] ⊢ t : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l ≠ .zero) (hz : ∃ ν, l.eval ν = 0) : ¬ IsErasable E Γ t := by
  refine not_erasable_of hE hΓ ht hT hl fun X hX hTX => ?_
  obtain ⟨ν, hν⟩ := hz
  obtain ⟨k, hk⟩ := TypeEq.sort_uniq hE hΓ hTX
  obtain rfl := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hk.left hT)
  exact shape_level_ne hE hX hΓ hk.right ν hν

/-! ## Types that are not arities -/

/-- A Π-type into an inductive type. -/
inductive EndInd : {n : Nat} → Metalean.Expr ζ ℓ n → Prop
  | ind {n : Nat} {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Metalean.Level ℓ} {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} : EndInd (.ind η s ls ps is)
  | forallE {n : Nat} {A : Metalean.Expr ζ ℓ n} {B : Metalean.Expr ζ ℓ (n + 1)} :
      EndInd B → EndInd (.forallE A B)

theorem EndInd.subst {m : Nat} {F : Metalean.Expr ζ ℓ m} (hF : EndInd F) :
    ∀ {n : Nat} (σ : Metalean.Subst ζ ℓ m n), EndInd (F.subst σ) := by
  induction hF with
  | ind => intro n σ; simp only [Metalean.Expr.subst]; exact .ind
  | forallE _ ih => intro n σ; simp only [Metalean.Expr.subst]; exact .forallE (ih _)

/-- **A Π-type into an inductive type is not an arity.** Counterpart: none. -/
theorem EndInd.not_shape (hE : EnvWF E) {n : Nat} {F : Metalean.Expr ζ ℓ n} (hF : EndInd F) :
    ∀ {Γ : Ctx ζ ℓ 0 n} {X : Metalean.Expr ζ ℓ n}, E[Γ] ⊢ ok → Shape X → ¬ E[Γ] ⊢ F ≡ X typ := by
  induction hF with
  | ind =>
    intro Γ X hΓ hX h
    cases hX with
    | sort => exact TypeEq.sort_ne_ind hE hΓ h.symm
    | forallE => exact TypeEq.forallE_ne_ind hE hΓ h.symm
  | forallE _ ih =>
    intro Γ X hΓ hX h
    cases hX with
    | sort => exact TypeEq.sort_ne_forallE hE hΓ h.symm
    | forallE hY =>
      obtain ⟨_, hu⟩ := h.left
      have hA := (Defeq.forallE_inv hu).1
      exact ih (.snoc hΓ hA) hY (TypeEq.forallE_inj hE hΓ h).2.1

/-- **A variable applied to arguments is not an arity.** Counterpart: none. -/
theorem varHead_not_shape (hE : EnvWF E) {n : Nat} {F : Metalean.Expr ζ ℓ n} (hF : VarHead F)
    {Γ : Ctx ζ ℓ 0 n} {X : Metalean.Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok) (hX : Shape X) :
    ¬ E[Γ] ⊢ F ≡ X typ := by
  intro h
  cases hX with
  | sort => exact varHead_not_sort hE hΓ hF h
  | forallE => exact varHead_not_forallE hE hΓ hF h

/-! ## The type of `Nat.casesOn` -/

/-- **Metalean's `Nat`** at a head of signature `natSig`. -/
def natM {n : Nat} (ηN : Head ζ (.inductive natSig)) : Metalean.Expr ζ ℓ n :=
  .ind ηN 0 ![] ![] ![]

theorem natM_subst {n k : Nat} (ηN : Head ζ (.inductive natSig)) (σ : Metalean.Subst ζ ℓ n k) :
    (natM ηN : Metalean.Expr ζ ℓ n).subst σ = natM ηN := by
  simp only [natM, Metalean.Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

theorem natM_rename {n k : Nat} (ηN : Head ζ (.inductive natSig)) (ρ : Metalean.Ren n k) :
    (natM ηN : Metalean.Expr ζ ℓ n).rename ρ = natM ηN := by
  simp only [natM, Metalean.Expr.rename]
  congr 1 <;> funext i <;> exact i.elim0

theorem natM_instL {ℓ' n : Nat} (ηN : Head ζ (.inductive natSig))
    (ls : Metalean.Param ℓ → Metalean.Level ℓ') :
    (natM ηN : Metalean.Expr ζ ℓ n){ls} = natM ηN := by
  simp only [natM, Metalean.Expr.inst_ind]
  congr 1 <;> funext i <;> exact i.elim0

section
variable {ηN : Head ζ (.inductive natSig)}

/-- **`k` binders, then a binder whose domain is `Π n : Nat. M _`**, `M` a term of the context before
the binders: the shape of the type of `Nat.casesOn motive` at `k = 2` (major, zero minor, successor
minor) and `M = motive`. -/
def PiMot (ηN : Head ζ (.inductive natSig)) :
    (k : Nat) → {n : Nat} → Metalean.Expr ζ ℓ n → Metalean.Expr ζ ℓ n → Prop
  | 0, _, M, K => ∃ S R, K = .forallE (.forallE (natM ηN) (.app M.wk S)) R
  | k + 1, _, M, K => ∃ X Y, K = .forallE X Y ∧ PiMot ηN k M.wk Y

theorem piMot_subst : ∀ (k : Nat) {n m : Nat} {M K : Metalean.Expr ζ ℓ n}
    (σ : Metalean.Subst ζ ℓ n m), PiMot ηN k M K → PiMot ηN k (M.subst σ) (K.subst σ)
  | 0, _, _, M, _, σ, ⟨S, R, rfl⟩ =>
      ⟨S.subst σ.lift, R.subst σ.lift, by
        simp only [Metalean.Expr.subst, Metalean.Expr.wk_subst_lift, natM_subst]⟩
  | k + 1, _, _, M, _, σ, ⟨X, Y, rfl, hY⟩ =>
      ⟨X.subst σ, Y.subst σ.lift, rfl, by
        rw [← Metalean.Expr.wk_subst_lift]; exact piMot_subst k σ.lift hY⟩

/-- **The shape of the type of `Nat.casesOn`** at the level `l` of the motive:
`Π (motive : Π _ : D. Sort l). Π major. Π zero. Π (succ : Π n : Nat. motive _). _`. -/
def CasesTy (ηN : Head ζ (.inductive natSig)) {n : Nat} (l : Metalean.Level ℓ)
    (K : Metalean.Expr ζ ℓ n) : Prop :=
  ∃ D Y, K = .forallE (.forallE D (.sort l)) Y ∧ PiMot ηN 2 (.var (Fin.last n)) Y

theorem casesTy_subst {n m : Nat} {l : Metalean.Level ℓ} {K : Metalean.Expr ζ ℓ n}
    (σ : Metalean.Subst ζ ℓ n m) (h : CasesTy ηN l K) : CasesTy ηN l (K.subst σ) := by
  obtain ⟨D, Y, rfl, hY⟩ := h
  refine ⟨D.subst σ, Y.subst σ.lift, rfl, ?_⟩
  have := piMot_subst 2 σ.lift hY
  simpa [Metalean.Expr.subst] using this

theorem casesTy_wkClosed {l : Metalean.Level ℓ} {K : Metalean.Expr ζ ℓ 0} (h : CasesTy ηN l K) :
    ∀ {n : Nat}, CasesTy ηN l (K.wkClosed : Metalean.Expr ζ ℓ n)
  | 0 => h
  | n + 1 => by
    have := casesTy_subst (Metalean.Subst.wk) (casesTy_wkClosed h (n := n))
    rw [Metalean.Expr.subst_wk] at this
    exact this

theorem piMot_instL {ℓ' : Nat} (ls : Metalean.Param ℓ → Metalean.Level ℓ') :
    ∀ (k : Nat) {n : Nat} {M K : Metalean.Expr ζ ℓ n}, PiMot ηN k M K → PiMot ηN k (M{ls}) (K{ls})
  | 0, _, M, _, ⟨S, R, rfl⟩ => ⟨S{ls}, R{ls}, by simp [natM_instL]⟩
  | k + 1, _, M, _, ⟨X, Y, rfl, hY⟩ =>
      ⟨X{ls}, Y{ls}, by simp, by
        have := piMot_instL ls k hY
        simpa using this⟩

theorem casesTy_instL {ℓ' n : Nat} (ls : Metalean.Param ℓ → Metalean.Level ℓ') {l : Metalean.Level ℓ}
    {K : Metalean.Expr ζ ℓ n} (h : CasesTy ηN l K) : CasesTy ηN (l{ls}) (K{ls}) := by
  obtain ⟨D, Y, rfl, hY⟩ := h
  refine ⟨D{ls}, Y{ls}, by simp, ?_⟩
  have := piMot_instL ls 2 hY
  simpa using this

/-- **An application of a function of known Π-type** in a well-formed context: the argument has the
domain, and the application's type is the instantiated codomain. -/
theorem app_typeEq (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {f a X T : Metalean.Expr ζ ℓ n} {Y : Metalean.Expr ζ ℓ (n + 1)}
    (hf : E[Γ] ⊢ f : .forallE X Y) (h : E[Γ] ⊢ .app f a : T) :
    E[Γ] ⊢ a : X ∧ E[Γ] ⊢ T ≡ Y.inst a typ := by
  obtain ⟨X', Y', hf', ha, hT⟩ := Defeq.app_inv h
  obtain ⟨hX, hY, -⟩ := (Defeq.uniqTy hE hΓ hf' hf).forallE_inj hE hΓ
  exact ⟨hX.conv ha, hT.trans (TypeEq.inst_congr₂ hY ha)⟩

/-- **The motive and the branch of a typed spine of a constant of `Nat.casesOn`'s type.** -/
theorem casesSpine_typed (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {c M x z s K T : Metalean.Expr ζ ℓ n} {l : Metalean.Level ℓ} (hc : E[Γ] ⊢ c : K)
    (hK : CasesTy ηN l K) (h : E[Γ] ⊢ .app (.app (.app (.app c M) x) z) s : T) :
    (∃ D, E[Γ] ⊢ M : .forallE D (.sort l)) ∧
      ∃ S, E[Γ] ⊢ s : .forallE (natM ηN) (.app M.wk S) := by
  obtain ⟨_, _, h3, -, -⟩ := Defeq.app_inv h
  obtain ⟨_, _, h2, -, -⟩ := Defeq.app_inv h3
  obtain ⟨_, _, h1, -, -⟩ := Defeq.app_inv h2
  obtain ⟨D, Y, rfl, hY⟩ := hK
  obtain ⟨hM, hT1⟩ := app_typeEq hE hΓ hc h1
  have hY := piMot_subst 2 (Metalean.Subst.id.extend M) hY
  have hlast : (Metalean.Expr.var (Fin.last n) : Metalean.Expr ζ ℓ (n + 1)).subst
      (Metalean.Subst.id.extend M) = M := by simp [Metalean.Expr.subst]
  rw [hlast] at hY
  obtain ⟨X1, Y1, e1, hY1⟩ := hY
  have h1' := hT1.conv h1
  rw [Metalean.Expr.inst, e1] at h1'
  obtain ⟨-, hT2⟩ := app_typeEq hE hΓ h1' h2
  have hY1 := piMot_subst 1 (Metalean.Subst.id.extend x) hY1
  rw [show M.wk.subst (Metalean.Subst.id.extend x) = M from Metalean.Expr.inst_wk M x] at hY1
  obtain ⟨X2, Y2, e2, hY2⟩ := hY1
  have h2' := hT2.conv h2
  rw [Metalean.Expr.inst, e2] at h2'
  obtain ⟨-, hT3⟩ := app_typeEq hE hΓ h2' h3
  have hY2 := piMot_subst 0 (Metalean.Subst.id.extend z) hY2
  rw [show M.wk.subst (Metalean.Subst.id.extend z) = M from Metalean.Expr.inst_wk M z] at hY2
  obtain ⟨S, R, e3⟩ := hY2
  have h3' := hT3.conv h3
  rw [Metalean.Expr.inst, e3] at h3'
  exact ⟨⟨D, hM⟩, S, (app_typeEq hE hΓ h3' h).1⟩

/-- **The type of the branch applied**: `motive _` at the level of the motive. -/
theorem branch_app_typed (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {M s a D N T : Metalean.Expr ζ ℓ n} {S : Metalean.Expr ζ ℓ (n + 1)} {l : Metalean.Level ℓ}
    (hM : E[Γ] ⊢ M : .forallE D (.sort l)) (hs : E[Γ] ⊢ s : .forallE N (.app M.wk S))
    (h : E[Γ] ⊢ .app s a : T) :
    ∃ b, E[Γ] ⊢ .app s a : .app M b ∧ E[Γ] ⊢ .app M b : .sort l := by
  obtain ⟨-, hT⟩ := app_typeEq hE hΓ hs h
  have e : (Metalean.Expr.app M.wk S).inst a = .app M (S.inst a) := by
    rw [Metalean.Expr.inst, Metalean.Expr.subst,
      show M.wk.subst (Metalean.Subst.id.extend a) = M from Metalean.Expr.inst_wk M a]
    rfl
  rw [e] at hT
  obtain ⟨k, hk⟩ := TypeEq.sort_uniq hE hΓ hT
  obtain ⟨-, hl⟩ := app_typeEq hE hΓ hM hk.right
  exact ⟨S.inst a, hT.conv h, hl.conv hk.right⟩

/-- **A λ-motive applied is its body instantiated.** -/
theorem motive_beta (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {A b D : Metalean.Expr ζ ℓ n} {C : Metalean.Expr ζ ℓ (n + 1)} {l : Metalean.Level ℓ}
    (hM : E[Γ] ⊢ .lam A C : .forallE D (.sort l)) (h : E[Γ] ⊢ .app (.lam A C) b : .sort l) :
    E[Γ] ⊢ .app (.lam A C) b ≡ C.inst b typ := by
  obtain ⟨t', ⟨k, hA⟩, hC, hT⟩ := Defeq.lam_inv hM
  obtain ⟨hD, -, hs⟩ := hT.forallE_inj hE hΓ
  have hC' : E[Γ.snoc A] ⊢ C : .sort l := hs.symm.conv hC
  have hb : E[Γ] ⊢ b : A := hD.conv (app_typeEq hE hΓ hM h).1
  have hi : E[Γ] ⊢ C.inst b : .sort l := hC'.inst_congr hb
  exact .ofDefEq (Defeq.beta (t' := .sort l) hA .sortDF hC' hb .sortDF hi)

end

end EraseProof.Machine.Iface15
