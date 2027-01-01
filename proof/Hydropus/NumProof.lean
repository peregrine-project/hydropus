import Hydropus.CorrectTotalNum

/-!
# The number of the source term, by a proof of the equation

`compile_correct_num` finds the number of the source term by evaluation (`numB`). The evaluation stops at a function by well-founded recursion whose
relation is not `<` on `Nat`: in the model `Acc.rec` is a definition by choice and has no reduction rule. `KernelNum` also admits a proof of
the equation, and here the premise is a check of such a proof:

* `numPrfB k n prf ns v s`: in the environment of the class, `prf` is a proof of `s.e = n`. The declarations that `prf` needs are among `ns`.
* `compile_correct_num_prf`, `compile_correct_num_prf_rn`: the end theorems with this premise. The module returns the `n` of the proof.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof Erasure
open Pipeline Pipeline.Spec
open EraseProof.Machine.NV Middle.FrontProg.Closed
open NaturalModel.E4 NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3
open EraseProof.ProgModel.Gen (GEnv trAny eqHead?)
open EraseProof.ProgModel.SlowW (recSel)
open EraseProof.ProgModel.SlowF (checkTypedP ctxWF_nil)
open EraseProof.Test.NVL (nSig nBlock mN)

namespace Hydropus

universe u

/-- The check of the proof `prf` of `e = n` in the environment `g`. -/
def eqNumAt {P : List ConstantInfo} (g : GEnv P) (k n : Nat) (e prf : Lean.Expr) :
    Option (PLift (∃ ηN, g.B ``Nat = some (.ind ηN 0) ∧ (g.E.get ηN).block = nBlock ∧ EqNum g.E g.B ηN e n)) :=
  match natTermAt g k k e, eqHead? g.E g.B, trAny g.E g.B g.hwf k k .nil prf with
  | some ⟨(η, t), h1, h2, ht, hty⟩, some ⟨ηQ, _, hQ⟩, some ⟨p, _⟩ =>
    match checkTypedP (recSel k) g.hwf ctxWF_nil p (Metalean.Quot.eqApp ηQ (.succ .zero) (mN η) t (natLitM η n)) with
    | .ok ⟨hp⟩ => some ⟨⟨η, h1, h2, t, ht, hty, .inr ⟨ηQ, p, hQ, hp⟩⟩⟩
    | .error _ => none
  | _, _, _ => none

/-- **`prf` is a proof of `s.e = n` in a standard environment of the declarations**, as a computation. -/
def numPrfB (k n : Nat) (prf : Lean.Expr) (ns : List Name) (v : EnvView) (s : FrontSrc) : Bool :=
  match buildEnvL k (classP v ns).length (classP v ns) with
  | .error _ => false
  | .ok g => (pre? g.E).isSome && eqB g.E g.B && opsChk (opsKB k) g && (eqNumAt g k n s.e prf).isSome

theorem hasNum_of_prfB {k n : Nat} {prf : Lean.Expr} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : numPrfB k n prf ns v s = true) :
    HasNum (classP v ns) s.e n := by
  unfold numPrfB at h
  split at h
  · cases h
  rename_i g _
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, hQ⟩, h3⟩, h4⟩ := h
  obtain ⟨p, -⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨⟨ηN, hN, hb, hm⟩, -⟩ := Option.isSome_iff_exists.1 h4
  exact ⟨g.ζ, g.E, g.B, ηN, ⟨g.henv, g.hwf, eqOK_of_B hQ, NaturalModel.Tower.Cmp.axOK_classical.of_forall p.1 p.2, hN, hb,
    opsChk_snd (opsK_of_B g) h3⟩, hm⟩

section main

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
  {ds : Array (Decl .impure)} {o : Output} {k k' n : Nat} {prf : Lean.Expr} {ns : List Name} {v : EnvView}
include hm hi

/-- **The module returns the number `n` that `prf` proves for the source term.** As `compile_correct_num`, with a proof in place of the evaluation. -/
theorem compile_correct_num_prf (hbox : boxB s = true) (hcl : inClass k ns v s = true) (hnum : numPrfB k' n prf ns v s = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    o.Correct c n ∧ KernelNum.{u} (classP v ns) s.e n := by
  obtain ⟨m, h1, h2⟩ := compile_correct_total_box_std hm hi hbox hcl hp ho
  have h3 := hasNum_of_prfB hnum
  obtain rfl := h2.eq_of_hasNum h3
  exact ⟨h1, h3, h2⟩

/-- `compile_correct_num_prf` for `kernelPureR`, the compiler with the pass for operations that keep their Lean body. -/
theorem compile_correct_num_prf_rn (hbox : boxRB s = true) (hcl : inClass k ns v s = true) (hnum : numPrfB k' n prf ns v s = true)
    (hp : kernelPureR c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    o.Correct c n ∧ KernelNum.{u} (classP v ns) s.e n := by
  obtain ⟨m, h1, h2⟩ := compile_correct_total_rn hm hi hbox hcl hp ho
  have h3 := hasNum_of_prfB hnum
  obtain rfl := h2.eq_of_hasNum h3
  exact ⟨h1, h3, h2⟩

end main

end Hydropus
