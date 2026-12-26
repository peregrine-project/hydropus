import NaturalModel.AsmQuot
import MetaleanExt.Compat.OldSet.SetSemantics.Quotient

open Metalean.OldSet

/-!
# The quotient in the assembly model

An interpretation of Lean's `Quot` in the ZF-presented assembly model `asmZ ρ`, built from
Metalean's set-level quotient (`quotientCarrier`, `quotientMk`, `quotientLift`): for a type code
`A` of level `n` and a relation `R : A → A → Prop` (a function into the codes of `V 0`),

* `qcode n A R = mkCode (quotientCarrier n (fst A) (qrel A R)) P`, where `qrel A R` is the
  set-level relation `x y ↦ fst (R x y)` and a realizer of a class is a realizer of one of its
  representatives (`P q v ↔ ∃ x ∈ fst A, RelZ A x v ∧ q = quotientMk n (fst A) (qrel A R) x`);
* `Quot.mk` is `quotientMk`, `Quot.lift` is Metalean's `quotientLiftResult`, `Quot.ind` is `proof`.

`AsmQuotAtoms ε η eqHead` says that the atoms of the quotient head `η` are these, and that the
atoms of the equality type `eqHead` separate (a member of `fst (Eq B x y)` forces `x = y`).
Under it, the rules of the quotient hold in `asmZ ρ` (`zquotRules_asm`), and so do the laws `AQuot`
of the interpretation of `Quot` used by the realizability theorem (`aquot_of_atoms`).
-/

namespace NaturalModel.Asm

open Metalean NaturalModel.ZSem ZFSet EraseProof NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable (ρ : RParams) {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}

/-! ## The quotient code -/

/-- The set-level relation of a relation code `R` on a type code `A`. -/
noncomputable def qrel (A R : ZFSet.{u}) : ZFSet.{u} :=
  Aczel.lam (fst A) fun x => Aczel.lam (fst A) fun y => fst (Aczel.app (Aczel.app R x) y)

theorem qrel_app {A R x y : ZFSet.{u}} (hx : x ∈ fst A) (hy : y ∈ fst A) :
    Aczel.app (Aczel.app (qrel A R) x) y = fst (Aczel.app (Aczel.app R x) y) := by
  rw [qrel, Aczel.app_lam hx, Aczel.app_lam hy]

/-- The class of `x`. -/
noncomputable def qmk (n : Nat) (A R x : ZFSet.{u}) : ZFSet.{u} :=
  quotientMk n (fst A) (qrel A R) x

/-- The quotient code. -/
noncomputable def qcode (n : Nat) (A R : ZFSet.{u}) : ZFSet.{u} :=
  mkCode (quotientCarrier n (fst A) (qrel A R)) fun q v =>
    ∃ x ∈ fst A, RelZ A x v ∧ q = qmk n A R x

theorem fst_qcode (n : Nat) (A R : ZFSet.{u}) :
    fst (qcode n A R) = quotientCarrier n (fst A) (qrel A R) := fst_mkCode _ _

theorem relZ_qcode {n : Nat} {A R q : ZFSet.{u}} {v : LBTerm} :
    RelZ (qcode n A R) q v ↔ ∃ x ∈ fst A, RelZ A x v ∧ q = qmk n A R x := by
  rw [qcode, relZ_mkCode]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, hx, hv, rfl⟩
    exact ⟨quotientMk_mem hx, x, hx, hv, rfl⟩

theorem qcode_mem {n : Nat} {A R : ZFSet.{u}} (hA : A ∈ V.{u} n) : qcode n A R ∈ V.{u} n :=
  mkCode_mem (quotientCarrier_mem_sort (fst_mem_of_mem_V hA)) _

/-- The quotient code lies in the codes of level `max 1 n`: upstream Metalean types a quotient of
`α : Sort n` in `Sort (max 1 n)`, and the sorts are cumulative from `Prop`
(Metalean's `Metalean.OldSet.mem_sort_max_one`). Literature counterpart: none. -/
theorem qcode_mem_max {n : Nat} {A R : ZFSet.{u}} (hA : A ∈ V.{u} n) :
    qcode n A R ∈ V.{u} (max 1 n) :=
  mkCode_mem (mem_sort_max_one (quotientCarrier_mem_sort (fst_mem_of_mem_V hA))) _

/-! ## The atoms -/

/-- The atoms of a quotient head are the quotient of the assembly model, and the atoms of its
equality type separate. -/
structure AsmQuotAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ .quot)
    (eqHead : Head ζ (.inductive Eq.sig)) : Prop where
  quot : ∀ (l : Level 0) (A R : ZFSet.{u}), ε (.quot η l A R) = qcode (l.eval ![]) A R
  quotMk : ∀ (l : Level 0) (A R x : ZFSet.{u}), ε (.quotMk η l A R x) = qmk (l.eval ![]) A R x
  quotLift : ∀ (l₁ l₂ : Level 0) (A R B f h q : ZFSet.{u}),
    ε (.quotLift η l₁ l₂ A R B f h q) = quotientLiftResult (l₁.eval ![]) (l₂.eval ![]) f q
  quotInd : ∀ (l : Level 0) (A R M f q : ZFSet.{u}), ε (.quotInd η l A R M f q) = proof
  eqSep : ∀ (l : Level 0) (B x y w : ZFSet.{u}), B ∈ V.{u} (l.eval ![]) → x ∈ fst B → y ∈ fst B →
    w ∈ fst (ε (.ind eqHead 0 ![l] ![B, x] ![y])) → x = y

theorem aczel_app_mem_pi' {a x f : ZFSet.{u}} {fn : ZFSet.{u} → ZFSet.{u}}
    (hf : f ∈ Aczel.pi a fn) (hx : x ∈ a) : Aczel.app f x ∈ fn x := by
  have h := Aczel.app_mem hf hx
  exact h

/-- The raw interpretation of the compatibility type. -/
theorem zden_compatType {n : Nat} (γ : Fin n → ZFSet.{u}) (eqHead : Head ζ (.inductive Eq.sig))
    (l : Level 0) (α r β f : Expr ζ 0 n) :
    zden (asmZ ρ) ε ![] γ (Quot.compatType eqHead l α r β f) =
      zpi ρ (zden (asmZ ρ) ε ![] γ α) fun x =>
        zpi ρ (zden (asmZ ρ) ε ![] γ α) fun y =>
          zpi ρ (Aczel.app (Aczel.app (zden (asmZ ρ) ε ![] γ r) x) y) fun _ =>
            ε (.ind eqHead 0 ![l] ![zden (asmZ ρ) ε ![] γ β, Aczel.app (zden (asmZ ρ) ε ![] γ f) x]
              ![Aczel.app (zden (asmZ ρ) ε ![] γ f) y]) := by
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
theorem compat_respects {n : Nat} {γ : Fin n → ZFSet.{u}} {eqHead : Head ζ (.inductive Eq.sig)}
    {l : Level 0} {α r β f : Expr ζ 0 n} {h : ZFSet.{u}}
    (hsep : ∀ (B x y w : ZFSet.{u}), B ∈ V.{u} (l.eval ![]) → x ∈ fst B → y ∈ fst B →
      w ∈ fst (ε (.ind eqHead 0 ![l] ![B, x] ![y])) → x = y)
    (hβ : zden (asmZ ρ) ε ![] γ β ∈ V.{u} (l.eval ![]))
    (hf : zden (asmZ ρ) ε ![] γ f ∈ Aczel.pi (fst (zden (asmZ ρ) ε ![] γ α))
      fun _ => fst (zden (asmZ ρ) ε ![] γ β))
    (hh : h ∈ fst (zden (asmZ ρ) ε ![] γ (Quot.compatType eqHead l α r β f))) :
    ∀ a₁ ∈ fst (zden (asmZ ρ) ε ![] γ α), ∀ a₂ ∈ fst (zden (asmZ ρ) ε ![] γ α),
      Aczel.app (Aczel.app (qrel (zden (asmZ ρ) ε ![] γ α) (zden (asmZ ρ) ε ![] γ r)) a₁) a₂ =
        verum →
      Aczel.app (zden (asmZ ρ) ε ![] γ f) a₁ = Aczel.app (zden (asmZ ρ) ε ![] γ f) a₂ := by
  intro a₁ h₁ a₂ h₂ hr
  rw [qrel_app h₁ h₂] at hr
  rw [zden_compatType] at hh
  simp only [zpi, fst_mkCode] at hh
  have k1 := aczel_app_mem_pi' hh h₁
  have k2 := aczel_app_mem_pi' k1 h₂
  have k3 := aczel_app_mem_pi' k2 (show proof ∈ fst (Aczel.app (Aczel.app
    (zden (asmZ ρ) ε ![] γ r) a₁) a₂) by rw [hr]; exact proof_mem_verum)
  exact hsep _ _ _ _ hβ (aczel_app_mem_pi' hf h₁) (aczel_app_mem_pi' hf h₂) k3

/-! ## Lifting, with compatibility as a hypothesis (Metalean's lemmas, restated) -/

theorem liftResult_mem {n m : Nat} {α r β fn c : ZFSet.{u}}
    (ha : α ∈ S_ n) (hb : β ∈ S_ m) (hf : fn ∈ quotientArrow α β)
    (hcompat : ∀ a₁ ∈ α, ∀ a₂ ∈ α, Aczel.app (Aczel.app r a₁) a₂ = verum →
      Aczel.app fn a₁ = Aczel.app fn a₂)
    (hc : c ∈ quotientCarrier n α r) :
    quotientLiftResult n m fn c ∈ β := by
  cases m with
  | zero =>
    have ⟨a, hx, _⟩ := quotientCarrier_representation ha hc
    have hfx := Aczel.app_mem hf hx
    rw [quotientLiftResult, propVal_zero, eq_verum_of_mem hb hfx]
    exact proof_mem_verum
  | succ k =>
    rw [quotientLiftResult, propVal_succ]
    exact quotientLift_mem ha hf hcompat hc

theorem liftResult_mk {n m : Nat} {α r β fn a : ZFSet.{u}}
    (ha : α ∈ S_ n) (hb : β ∈ S_ m) (hf : fn ∈ quotientArrow α β)
    (hcompat : ∀ a₁ ∈ α, ∀ a₂ ∈ α, Aczel.app (Aczel.app r a₁) a₂ = verum →
      Aczel.app fn a₁ = Aczel.app fn a₂)
    (hx : a ∈ α) :
    quotientLiftResult n m fn (quotientMk n α r a) = Aczel.app fn a := by
  cases m with
  | zero =>
    have hleft := liftResult_mem (m := 0) ha hb hf hcompat (quotientMk_mem hx)
    have hright := Aczel.app_mem hf hx
    exact (mem_verum.mp (eq_verum_of_mem hb hleft ▸ hleft)).trans
      (mem_verum.mp (eq_verum_of_mem hb hright ▸ hright)).symm
  | succ k =>
    rw [quotientLiftResult, propVal_succ]
    exact quotientLift_mk ha hcompat hx

/-! ## The rules of the quotient in the assembly model -/

theorem mem_car_sort {n : Nat} {γ : Fin n → ZFSet.{u}} {l : Level 0} {x : ZFSet.{u}} :
    x ∈ (asmZ ρ).car (zden (asmZ ρ) ε ![] γ (.sort l)) ↔ x ∈ V.{u} (l.eval ![]) := by
  show x ∈ fst (zsort _) ↔ _
  rw [zsort, fst_mkCode]

theorem car_forallE_wk {n : Nat} {γ : Fin n → ZFSet.{u}} {α β : Expr ζ 0 n} :
    (asmZ ρ).car (zden (asmZ ρ) ε ![] γ (.forallE α β.wk)) =
      Aczel.pi (fst (zden (asmZ ρ) ε ![] γ α)) fun _ => fst (zden (asmZ ρ) ε ![] γ β) := by
  show fst (zpi ρ _ _) = _
  rw [zpi, fst_mkCode]
  simp

theorem arrow_of_forallE_wk {n : Nat} {γ : Fin n → ZFSet.{u}} {α β : Expr ζ 0 n} {f : ZFSet.{u}}
    (h : f ∈ (asmZ ρ).car (zden (asmZ ρ) ε ![] γ (.forallE α β.wk))) :
    f ∈ quotientArrow (fst (zden (asmZ ρ) ε ![] γ α)) (fst (zden (asmZ ρ) ε ![] γ β)) := by
  rw [car_forallE_wk] at h
  simpa! [quotientArrow] using h

variable {ρ}

/-- **The rules of `Quot` hold in the assembly model** for the atoms `AsmQuotAtoms`. -/
theorem zquotRules_asm {η : Head ζ .quot} {eqHead : Head ζ (.inductive Eq.sig)}
    (Q : AsmQuotAtoms ε η eqHead) : ZQuotRules (asmZ ρ) ε ![] η eqHead where
  quot {n γ l α₁ α₂ r₁ r₂} hα hr := by
    refine ⟨?_, ?_⟩
    · simp only [zden, hα.eq, hr.eq]
    · rw [mem_car_sort]
      simp only [zden, Q.quot, Level.eval_max, Level.eval_one]
      exact qcode_mem_max ((mem_car_sort ρ).mp hα.mem)
  quotMk {n γ l α₁ α₂ r₁ r₂ a₁ a₂} hα hr ha := by
    refine ⟨?_, ?_⟩
    · simp only [zden, hα.eq, hr.eq, ha.eq]
    · show _ ∈ fst _
      simp only [zden, Q.quot, Q.quotMk, fst_qcode, qmk]
      exact quotientMk_mem ha.mem
  quotLift {n γ l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂} hα hr hβ hf hh ha := by
    refine ⟨?_, ?_⟩
    · simp only [zden, hα.eq, hr.eq, hβ.eq, hf.eq, hh.eq, ha.eq]
    · have hA := (mem_car_sort ρ).mp hα.mem
      have hB := (mem_car_sort ρ).mp hβ.mem
      have hf' := hf.mem
      have hc := ha.mem
      change _ ∈ fst _ at hc
      show _ ∈ fst _
      simp only [zden, Q.quot, Q.quotLift, fst_qcode] at hc ⊢
      have hfp : zden (asmZ ρ) ε ![] γ f₁ ∈ Aczel.pi (fst (zden (asmZ ρ) ε ![] γ α₁))
          fun _ => fst (zden (asmZ ρ) ε ![] γ β₁) := by rwa [car_forallE_wk] at hf'
      exact liftResult_mem (fst_mem_of_mem_V hA) (fst_mem_of_mem_V hB)
        (arrow_of_forallE_wk ρ hf.mem)
        (compat_respects ρ (Q.eqSep l₂) hB hfp hh.mem) hc
  quotInd {n γ l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂} hα hr hβ hf ha := by
    refine ⟨?_, ?_⟩
    · simp only [zden, hα.eq, hr.eq, hβ.eq, hf.eq, ha.eq]
    · have hA := (mem_car_sort ρ).mp hα.mem
      have hc := ha.mem
      have hm := hβ.mem
      have hmin := hf.mem
      change _ ∈ fst _ at hc
      show _ ∈ fst _
      simp only [zden, Q.quot, Q.quotInd, fst_qcode] at hc ⊢
      obtain ⟨a, hx, hqa⟩ := quotientCarrier_representation (fst_mem_of_mem_V hA) hc
      rw [hqa]
      have hmin' : Aczel.app (zden (asmZ ρ) ε ![] γ f₁) a ∈
          fst (Aczel.app (zden (asmZ ρ) ε ![] γ β₁) (qmk (l.eval ![]) (zden (asmZ ρ) ε ![] γ α₁)
            (zden (asmZ ρ) ε ![] γ r₁) a)) := by
        change _ ∈ fst (zpi ρ _ _) at hmin
        rw [zpi, fst_mkCode] at hmin
        have := aczel_app_mem_pi' hmin hx
        simpa [zden, Q.quotMk] using this
      have hm' : Aczel.app (zden (asmZ ρ) ε ![] γ β₁) (qmk (l.eval ![]) (zden (asmZ ρ) ε ![] γ α₁)
            (zden (asmZ ρ) ε ![] γ r₁) a) ∈ V.{u} 0 := by
        change _ ∈ fst (zpi ρ _ _) at hm
        rw [zpi, fst_mkCode] at hm
        have := aczel_app_mem_pi' hm (by
          rw [zden, Q.quot, fst_qcode]; exact quotientMk_mem hx)
        simp only [zden, qmk] at this ⊢
        change _ ∈ fst (zsort _) at this
        rwa [zsort, fst_mkCode] at this
      rw [qmk] at hmin' hm'
      rw [eq_verum_of_mem (fst_mem_of_mem_V hm') hmin']
      exact proof_mem_verum
  quotIota {n γ l₁ l₂ α r β f h a} hα hr hβ hf hh ha hlift happ := by
    have hA := (mem_car_sort ρ).mp hα.mem
    have hB := (mem_car_sort ρ).mp hβ.mem
    have hfp : zden (asmZ ρ) ε ![] γ f ∈ Aczel.pi (fst (zden (asmZ ρ) ε ![] γ α))
        fun _ => fst (zden (asmZ ρ) ε ![] γ β) := by
      have hf' := hf.mem; rwa [car_forallE_wk] at hf'
    have heq : zden (asmZ ρ) ε ![] γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) =
        zden (asmZ ρ) ε ![] γ (.app f a) := by
      simp only [zden, Q.quotLift, Q.quotMk, qmk]
      exact liftResult_mk (fst_mem_of_mem_V hA) (fst_mem_of_mem_V hB)
        (arrow_of_forallE_wk ρ hf.mem) (compat_respects ρ (Q.eqSep l₂) hB hfp hh.mem) ha.mem
    exact ⟨heq, heq ▸ happ.mem⟩

/-- **`AQuot` holds** when the atoms of every quotient head are the quotient of the assembly
model and the equality atoms separate. -/
theorem aquot_of_atoms {E : Env ζ}
    (Q : ∀ η : Head ζ .quot, AsmQuotAtoms ε η (E.get η).eqHead) : AQuot ρ ε E where
  rel η l A R q v := by
    rw [(Q η).quot, relZ_qcode]
    simp only [(Q η).quotMk]
  liftMk := by
    intro n γ η l₁ l₂ α r β f h x hα hr hβ hf hh hx
    have hA := (mem_car_sort ρ).mp hα.mem
    have hB := (mem_car_sort ρ).mp hβ.mem
    have hfp : zden (asmZ ρ) ε ![] γ f ∈ Aczel.pi (fst (zden (asmZ ρ) ε ![] γ α))
        fun _ => fst (zden (asmZ ρ) ε ![] γ β) := by
      have hf' := hf.mem; rwa [car_forallE_wk] at hf'
    rw [(Q η).quotMk, (Q η).quotLift, qmk]
    exact liftResult_mk (fst_mem_of_mem_V hA) (fst_mem_of_mem_V hB)
      (arrow_of_forallE_wk ρ hf.mem) (compat_respects ρ ((Q η).eqSep l₂) hB hfp hh.mem) hx

end NaturalModel.Asm
