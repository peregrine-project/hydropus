import NaturalModel.CanEq
import NaturalModel.AsmQuotSem

open Metalean.OldSet

/-!
# The quotient in the glued model

As in `AsmQuotSem`, with the glued relation: the carrier of `Quot r` is Metalean's
set-level quotient of the carrier of `A` by the set-level relation of `R`, and a realizer `(T, t)`
of a class `q` is a typed term of a type `≡ Quot α₀ r₀` with `t ≡ Quot.mk α₀ r₀ a₀`, where `(α₀, a₀)`
realises a representative `x` of `q`. The relation is saturated. `Quot.mk` is `quotientMk`,
`Quot.lift` is `quotientLiftResult`, `Quot.ind` is `proof` (`CanQuotAtoms`); under these atoms the
rules of the quotient hold in `canZ E` (`zquotRules_can`).

`can_quot`: a closed `q : Quot r` is `≡ Quot.mk r a` for a closed `a`.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} (E : Env ζ) {ε : Atom ζ 0 → ZFSet.{u}}

/-- The relation of the quotient. -/
def qRelC (η : Head ζ .quot) (n : Nat) (A R q : ZFSet.{u}) (r : CR ζ) : Prop :=
  E[.nil] ⊢ r.2 : r.1 ∧ ∃ (l₀ : Level 0) (α₀ r₀ a₀ : Expr ζ 0 0) (x : ZFSet.{u}),
    x ∈ fst A ∧ RelC A x (α₀, a₀) ∧ q = qmk n A R x ∧
    E[.nil] ⊢ r.1 ≡ .quot η l₀ α₀ r₀ typ ∧ E[.nil] ⊢ r.2 ≡ .quotMk η l₀ α₀ r₀ a₀ : r.1

theorem sat_qRelC (η : Head ζ .quot) (n : Nat) (A R : ZFSet.{u}) : SatP E (qRelC E η n A R) := by
  intro q T t ⟨ht, l₀, α₀, r₀, a₀, x, hx, hxa, hq, hT, htm⟩
  exact ⟨ht, fun T' t' hTT' htt' => ⟨TypeEq.conv hTT' htt'.right, l₀, α₀, r₀, a₀, x, hx, hxa, hq,
    hTT'.symm.trans hT, TypeEq.conv hTT' (htt'.symm.trans htm)⟩⟩

/-- The quotient code. -/
noncomputable def qcodeC (η : Head ζ .quot) (n : Nat) (A R : ZFSet.{u}) : ZFSet.{u} :=
  mkCodeC (quotientCarrier n (fst A) (qrel A R)) (qRelC E η n A R)

theorem fst_qcodeC (η : Head ζ .quot) (n : Nat) (A R : ZFSet.{u}) :
    fst (qcodeC E η n A R) = quotientCarrier n (fst A) (qrel A R) := fst_mkCodeC _ _

theorem qcodeC_mem {η : Head ζ .quot} {n : Nat} {A R : ZFSet.{u}} (hA : A ∈ VC.{u} E n) :
    qcodeC E η n A R ∈ VC.{u} E n :=
  mkCodeC_mem E (quotientCarrier_mem_sort (fst_mem_of_mem_VC E hA)) (sat_qRelC E η n A R)

/-- The quotient code at level `max 1 n`, the level of `Quot` in upstream's `quotDF` (Lean kernel
lean4#14977, lean4#16595: quotients of propositions are types). -/
theorem qcodeC_mem_max {η : Head ζ .quot} {n : Nat} {A R : ZFSet.{u}} (hA : A ∈ VC.{u} E n) :
    qcodeC E η n A R ∈ VC.{u} E (max 1 n) :=
  mkCodeC_mem E (mem_sort_max_one (quotientCarrier_mem_sort (fst_mem_of_mem_VC E hA)))
    (sat_qRelC E η n A R)

/-- The atoms of a quotient head in the glued model; the atoms of its equality type separate. -/
structure CanQuotAtoms {ζ₁ : Sigs} (ε : Atom ζ₁ 0 → ZFSet.{u}) (η : Head ζ₁ .quot)
    (eqHead : Head ζ₁ (.inductive Eq.sig)) (ηr : Head ζ .quot) : Prop where
  quot : ∀ (l : Level 0) (A R : ZFSet.{u}), ε (.quot η l A R) = qcodeC E ηr (l.eval ![]) A R
  quotMk : ∀ (l : Level 0) (A R x : ZFSet.{u}), ε (.quotMk η l A R x) = qmk (l.eval ![]) A R x
  quotLift : ∀ (l₁ l₂ : Level 0) (A R B f h q : ZFSet.{u}),
    ε (.quotLift η l₁ l₂ A R B f h q) = quotientLiftResult (l₁.eval ![]) (l₂.eval ![]) f q
  quotInd : ∀ (l : Level 0) (A R M f q : ZFSet.{u}), ε (.quotInd η l A R M f q) = proof
  eqSep : ∀ (l : Level 0) (B x y w : ZFSet.{u}),
    w ∈ fst (ε (.ind eqHead 0 ![l] ![B, x] ![y])) → x = y

variable {E}

section Gen

variable {ζ₁ : Sigs} {ε : Atom ζ₁ 0 → ZFSet.{u}}

/-- The raw interpretation of the compatibility type. -/
theorem zden_compatTypeC {n : Nat} (γ : Fin n → ZFSet.{u}) (eqHead : Head ζ₁ (.inductive Eq.sig))
    (l : Level 0) (α r β f : Expr ζ₁ 0 n) :
    zden (canZ E) ε ![] γ (Quot.compatType eqHead l α r β f) =
      cpi E (zden (canZ E) ε ![] γ α) fun x =>
        cpi E (zden (canZ E) ε ![] γ α) fun y =>
          cpi E (Aczel.app (Aczel.app (zden (canZ E) ε ![] γ r) x) y) fun _ =>
            ε (.ind eqHead 0 ![l] ![zden (canZ E) ε ![] γ β, Aczel.app (zden (canZ E) ε ![] γ f) x]
              ![Aczel.app (zden (canZ E) ε ![] γ f) y]) := by
  simp! [Quot.compatType, Quot.eqApp, Expr.appList]
  refine congrArg _ (funext fun x => congrArg _ (funext fun y => congrArg _ (funext fun w => ?_)))
  congr 2
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp!
    · obtain rfl := Fin.eq_zero i
      simp!
  · funext i
    obtain rfl := Fin.eq_zero i
    rfl

/-- **Compatibility from equality**: a member of the compatibility type makes `f` constant on
related elements, when the equality atoms separate. -/
theorem compat_respectsC {n : Nat} {γ : Fin n → ZFSet.{u}} {eqHead : Head ζ₁ (.inductive Eq.sig)}
    {l : Level 0} {α r β f : Expr ζ₁ 0 n} {h : ZFSet.{u}}
    (hsep : ∀ (B x y w : ZFSet.{u}), w ∈ fst (ε (.ind eqHead 0 ![l] ![B, x] ![y])) → x = y)
    (hf : zden (canZ E) ε ![] γ f ∈ Aczel.pi (fst (zden (canZ E) ε ![] γ α))
      fun _ => fst (zden (canZ E) ε ![] γ β))
    (hh : h ∈ fst (zden (canZ E) ε ![] γ (Quot.compatType eqHead l α r β f))) :
    ∀ a₁ ∈ fst (zden (canZ E) ε ![] γ α), ∀ a₂ ∈ fst (zden (canZ E) ε ![] γ α),
      Aczel.app (Aczel.app (qrel (zden (canZ E) ε ![] γ α) (zden (canZ E) ε ![] γ r)) a₁) a₂ =
        verum →
      Aczel.app (zden (canZ E) ε ![] γ f) a₁ = Aczel.app (zden (canZ E) ε ![] γ f) a₂ := by
  intro a₁ h₁ a₂ h₂ hr
  rw [qrel_app h₁ h₂] at hr
  rw [zden_compatTypeC] at hh
  simp only [cpi, fst_mkCodeC] at hh
  have k1 := aczel_app_mem_pi' hh h₁
  have k2 := aczel_app_mem_pi' k1 h₂
  have k3 := aczel_app_mem_pi' k2 (show proof ∈ fst (Aczel.app (Aczel.app
    (zden (canZ E) ε ![] γ r) a₁) a₂) by rw [hr]; exact proof_mem_verum)
  exact hsep _ _ _ _ k3

theorem mem_car_sortC {n : Nat} {γ : Fin n → ZFSet.{u}} {l : Level 0} {x : ZFSet.{u}} :
    x ∈ (canZ E).car (zden (canZ E) ε ![] γ (.sort l)) ↔ x ∈ VC.{u} E (l.eval ![]) := by
  show x ∈ fst (csort E _) ↔ _
  rw [csort, fst_mkCodeC]

theorem car_forallE_wkC {n : Nat} {γ : Fin n → ZFSet.{u}} {α β : Expr ζ₁ 0 n} :
    (canZ E).car (zden (canZ E) ε ![] γ (.forallE α β.wk)) =
      Aczel.pi (fst (zden (canZ E) ε ![] γ α)) fun _ => fst (zden (canZ E) ε ![] γ β) := by
  show fst (cpi E _ _) = _
  rw [cpi, fst_mkCodeC]
  simp

theorem arrow_of_forallE_wkC {n : Nat} {γ : Fin n → ZFSet.{u}} {α β : Expr ζ₁ 0 n} {f : ZFSet.{u}}
    (h : f ∈ (canZ E).car (zden (canZ E) ε ![] γ (.forallE α β.wk))) :
    f ∈ quotientArrow (fst (zden (canZ E) ε ![] γ α)) (fst (zden (canZ E) ε ![] γ β)) := by
  rw [car_forallE_wkC] at h
  simpa! [quotientArrow] using h


/-- **The rules of `Quot` hold in the assembly model** for the atoms `AsmQuotAtoms`. -/
theorem zquotRules_can {η : Head ζ₁ .quot} {eqHead : Head ζ₁ (.inductive Eq.sig)}
    {ηr : Head ζ .quot} (Q : CanQuotAtoms E ε η eqHead ηr) : ZQuotRules (canZ E) ε ![] η eqHead where
  quot {n γ l α₁ α₂ r₁ r₂} hα hr := by
    refine ⟨?_, ?_⟩
    · simp only [zden, hα.eq, hr.eq]
    · rw [mem_car_sortC]
      simp only [zden, Q.quot]
      rw [show (Level.max .one l).eval ![] = max 1 (l.eval ![]) by rw [Level.eval_max]; rfl]
      exact qcodeC_mem_max E (mem_car_sortC.mp hα.mem)
  quotMk {n γ l α₁ α₂ r₁ r₂ a₁ a₂} hα hr ha := by
    refine ⟨?_, ?_⟩
    · simp only [zden, hα.eq, hr.eq, ha.eq]
    · show _ ∈ fst _
      simp only [zden, Q.quot, Q.quotMk, fst_qcodeC, qmk]
      exact quotientMk_mem ha.mem
  quotLift {n γ l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂} hα hr hβ hf hh ha := by
    refine ⟨?_, ?_⟩
    · simp only [zden, hα.eq, hr.eq, hβ.eq, hf.eq, hh.eq, ha.eq]
    · have hA := mem_car_sortC.mp hα.mem
      have hB := mem_car_sortC.mp hβ.mem
      have hf' := hf.mem
      have hc := ha.mem
      change _ ∈ fst _ at hc
      show _ ∈ fst _
      simp only [zden, Q.quot, Q.quotLift, fst_qcodeC] at hc ⊢
      have hfp : zden (canZ E) ε ![] γ f₁ ∈ Aczel.pi (fst (zden (canZ E) ε ![] γ α₁))
          fun _ => fst (zden (canZ E) ε ![] γ β₁) := by rwa [car_forallE_wkC] at hf'
      exact liftResult_mem (fst_mem_of_mem_VC E hA) (fst_mem_of_mem_VC E hB)
        (arrow_of_forallE_wkC hf.mem)
        (compat_respectsC (Q.eqSep l₂) hfp hh.mem) hc
  quotInd {n γ l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂} hα hr hβ hf ha := by
    refine ⟨?_, ?_⟩
    · simp only [zden, hα.eq, hr.eq, hβ.eq, hf.eq, ha.eq]
    · have hA := mem_car_sortC.mp hα.mem
      have hc := ha.mem
      have hm := hβ.mem
      have hmin := hf.mem
      change _ ∈ fst _ at hc
      show _ ∈ fst _
      simp only [zden, Q.quot, Q.quotInd, fst_qcodeC] at hc ⊢
      obtain ⟨a, hx, hqa⟩ := quotientCarrier_representation (fst_mem_of_mem_VC E hA) hc
      rw [hqa]
      have hmin' : Aczel.app (zden (canZ E) ε ![] γ f₁) a ∈
          fst (Aczel.app (zden (canZ E) ε ![] γ β₁) (qmk (l.eval ![]) (zden (canZ E) ε ![] γ α₁)
            (zden (canZ E) ε ![] γ r₁) a)) := by
        change _ ∈ fst (cpi E _ _) at hmin
        rw [cpi, fst_mkCodeC] at hmin
        have := aczel_app_mem_pi' hmin hx
        simpa [zden, Q.quotMk] using this
      have hm' : Aczel.app (zden (canZ E) ε ![] γ β₁) (qmk (l.eval ![]) (zden (canZ E) ε ![] γ α₁)
            (zden (canZ E) ε ![] γ r₁) a) ∈ VC.{u} E 0 := by
        change _ ∈ fst (cpi E _ _) at hm
        rw [cpi, fst_mkCodeC] at hm
        have := aczel_app_mem_pi' hm (by
          rw [zden, Q.quot, fst_qcodeC]; exact quotientMk_mem hx)
        simp only [zden, qmk] at this ⊢
        change _ ∈ fst (csort E _) at this
        rwa [csort, fst_mkCodeC] at this
      rw [qmk] at hmin' hm'
      rw [eq_verum_of_mem (fst_mem_of_mem_VC E hm') hmin']
      exact proof_mem_verum
  quotIota {n γ l₁ l₂ α r β f h a} hα hr hβ hf hh ha hlift happ := by
    have hA := mem_car_sortC.mp hα.mem
    have hB := mem_car_sortC.mp hβ.mem
    have hfp : zden (canZ E) ε ![] γ f ∈ Aczel.pi (fst (zden (canZ E) ε ![] γ α))
        fun _ => fst (zden (canZ E) ε ![] γ β) := by
      have hf' := hf.mem; rwa [car_forallE_wkC] at hf'
    have heq : zden (canZ E) ε ![] γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) =
        zden (canZ E) ε ![] γ (.app f a) := by
      simp only [zden, Q.quotLift, Q.quotMk, qmk]
      exact liftResult_mk (fst_mem_of_mem_VC E hA) (fst_mem_of_mem_VC E hB)
        (arrow_of_forallE_wkC hf.mem) (compat_respectsC (Q.eqSep l₂) hfp hh.mem) ha.mem
    exact ⟨heq, heq ▸ happ.mem⟩

end Gen

/-- **Closed elements of a quotient are classes**, with the environment's rules as
hypotheses: a closed `q : Quot r` is `≡ Quot.mk r a` for a closed `a`. -/
theorem can_quot (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E) (O : COpen E ε)
    {η : Head ζ .quot} {eqHead : Head ζ (.inductive Eq.sig)} (Q : CanQuotAtoms E ε η eqHead η)
    {l : Level 0} {α r q : Expr ζ 0 0} (hq : E[.nil] ⊢ q : .quot η l α r) :
    ∃ a, E[.nil] ⊢ a : α ∧ E[.nil] ⊢ q ≡ .quotMk η l α r a : .quot η l α r := by
  have rr := can_closed hrule hE O hq
  change RelC (ε (.quot η l _ _)) _ _ at rr
  rw [Q.quot, qcodeC, relC_mkCodeC] at rr
  obtain ⟨-, -, l₀, α₀, r₀, a₀, x, hx, hxa, -, hT, htm⟩ := rr
  obtain ⟨hl, hα, hr⟩ := TypeEq.quot_inj hE ctxWF_nil hT
  subst hl
  obtain ⟨k, hk⟩ := hq.regular
  obtain ⟨hαty, -⟩ := Defeq.quot_formation_inv hk
  have hVA := den_mem_VC hrule hE hαty (γ := ![]) (fun v => v.elim0)
  have ha₀ : E[.nil] ⊢ a₀ : α₀ := ((sat_of_mem_VC E hVA) _ _ _ hxa).1
  have hαα : E[.nil] ⊢ α ≡ α₀ : .sort l := hα
  have ha : E[.nil] ⊢ a₀ : α := TypeEq.conv (TypeEq.ofDefEq hα.symm) ha₀
  exact ⟨a₀, ha, htm.trans (Defeq.quotMkDF hαα hr ha).symm⟩

end NaturalModel.Can
