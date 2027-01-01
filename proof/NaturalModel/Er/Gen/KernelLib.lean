import NaturalModel.Er.Gen.KernelLibData
import NaturalModel.Er.Gen.AccExample

/-!
# A closed program with mutual recursion and the default setting, with every premise but the tower proved in Lean's kernel

The program is `progL := ev 2`, with `ev` and `od` by mutual recursion. The kernel checks the premises of `value_of_erase_lib`
one by one, on literals: the table with the entries of `ev` and `od` (`tableL_ok`), the class over the table (`progL_class`), the types
of the source (`progL_typed`) and the run of the shipped eraser (`progL_run`). `progL_value`: the emitted program has the value `2` and
no other, and `2` is the only numeral that is equal to `progL` in the environment.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.KernelRun

open Lean Erasure EraseProof EraseProof.Test NaturalModel.LBEvalFuel
open Metalean (EnvWF Env Sigs Head Defeq)
open EraseProof.Test.NVL (nSig mN)

universe u

abbrev eL : Lean.Expr := .const ``progL .nil

/-! ## The view -/

theorem progL_names : namesB (progL_decls ++ progL_pre) = true := by krfl

/-- **The declarations of the program are those of the view.** -/
theorem progL_fromView : FromView viewL PL := by
  intro ci hci
  obtain ⟨ci₀, h, rfl⟩ := List.mem_map.1 hci
  exact ⟨ci₀, by rw [modelDecl_name]; exact findConst_of_names progL_names ci₀ (List.mem_append_left _ h), rfl⟩

/-! ## The table: each entry once, for all programs -/

theorem certEv_deps : collectDeps viewL cfgU (.const ``ev .nil) = .ok certEv.decls := by krfl
theorem certEv_ds : declsIn PL certEv.ds = certEv.ds := by krfl
theorem certEv_check : certEv.check viewL cfgU = true := by krfl
theorem certOd_deps : collectDeps viewL cfgU (.const ``od .nil) = .ok certOd.decls := by krfl
theorem certOd_ds : declsIn PL certOd.ds = certOd.ds := by krfl
theorem certOd_check : certOd.check viewL cfgU = true := by krfl

/-- The table. -/
def tableL : List RecCert := certEv :: certOd :: .nil

theorem tableL_ok : ∀ r ∈ tableL, r.OK viewL cfgU := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact RecCert.ok_of progL_fromView certEv_deps certEv_ds certEv_check
  · obtain rfl := List.mem_singleton.1 hr
    exact RecCert.ok_of progL_fromView certOd_deps certOd_ds certOd_check

/-! ## The program -/

theorem progL_deps : collectDeps viewL cfgU eL = .ok declsL := by krfl
theorem progL_entries : srcSV viewL cfgU declsL eL = .ok entriesL := by krfl
theorem progL_defDeps : defDeps viewL cfgU declsL = depsL := by krfl
theorem progL_ranks : rankL (depsL.length + 1) depsL .nil = tabL := by krfl
theorem progL_classAt : classAt tableL PL viewL cfgU eL declsL entriesL tabL (depsL.length + 1) = .ok () := by krfl

/-- **The program is in the class over the table.** -/
theorem progL_class : inClassC tableL PL viewL cfgU eL = .ok () :=
  (inClassC_eq progL_deps progL_entries progL_defDeps progL_ranks).trans progL_classAt

/-- **The source is typed**: the environment of the program and the type `Nat` of the main term. -/
theorem progL_typed : srcTyped 300 PL eL = true := by krfl

/-- The run of the shipped eraser. -/
theorem progL_run : erasePure viewL cfgU declsL eL = .ok (.untyped outL.1 (some outL.2.1), outL.2.2.1) := by krfl

/-- The emitted program has the value `2`, by evaluation. -/
theorem progL_eval : LBEval defaultFlags outL.1 outL.2.1 (numLB outL.2.2.2 2) := lbEvalEnv_sound (n := 1000) (by krfl)

theorem numLB_inj₂ {i j : InductiveId} : ∀ {m n : ℕ}, numLB i m = numLB j n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => by simp [numLB] at h
  | m + 1, 0, h => by simp [numLB] at h
  | m + 1, n + 1, h => by
    simp only [numLB, LBTerm.app.injEq] at h
    rw [numLB_inj₂ h.2]

/-- **The value of a closed program in the default setting, from the tower only.** -/
theorem progL_value {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    (∃ decls inl, collectDeps viewL cfgU eL = .ok decls ∧
      erasePure viewL cfgU decls eL = .ok (.untyped outL.1 (some outL.2.1), inl)) ∧
    (∀ v, LBEval defaultFlags outL.1 outL.2.1 v ↔ v = numLB outL.2.2.2 2) ∧
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
      ProgEnv PL ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ TrM E B .nil .nil .nil eL t ∧
      E[.nil] ⊢ t : mN ηN ∧ (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = 2) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = 2 := by
  obtain ⟨i, ζ, E, B, ηN, t, h1, h2, h3, h4, h5, n, hn, hj, hp⟩ :=
    value_of_erase_lib hm hi tableL_ok progL_fromView progL_class progL_typed progL_deps progL_run
  have hv := (hn _).1 progL_eval
  have h : n = 2 := (numLB_inj₂ hv).symm
  subst h
  exact ⟨⟨_, _, progL_deps, progL_run⟩, fun v => hv ▸ hn v, ζ, E, B, ηN, t, h1, h2, h3, h4, h5, hj, hp⟩

end NaturalModel.E4.Gen.KernelRun
