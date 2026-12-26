import Middle.KlSim.Cons
import Middle.InstSpec.Prune
import Middle.InstSpec.Chain
import Middle.LBoxNat.CompositeF
import Middle.FrontProg.Front
import LcnfProof.Init.FunFront
import LcnfProof.Init.FunChkR

/-!
# The checks without the typed run

The soundness lemmas of the checks (`klSimB_sound`, `klSimBN_sound`, … , `klSimE_sound`)
take `lcnfCheck p`, which contains the typed run `typedRunOkD` of the LCNF program at the clock
`p.fuel` (an evaluator run in the static check). Each of them is the composite of two steps:

* the simulation (`klCheck_sound`, `klCheckN_sound`, `klCheckNBSR_sound`, `klCheckF_sound`,
  `klCheckNBool_sound`): the kernel front's evaluation to the numeral of `n` gives a run of the LCNF
  root to `.nat n` in the program with the unbounded successor (`Prog.withSucc`) or with the
  unbounded builtins (`Prog.withNat`);
* the typed run, which fixes the value of the 63-bit program (`rootNat?`).

Here the first step is stated alone for every check (`RunSound chk`: the run in `Prog.withNat`;
a run in `withSucc` is one in `withNat`, `withSucc_withNat_ext`), and the second is replaced by the
type check `Typed.typeCheck` (no evaluator run): if the 63-bit program runs at some clock, the type
check gives the typed run at that clock (`Typed.evalDeclT_of_typeCheck`), with the value of the
unbounded run (determinism, `evalDecl_mono`); otherwise the program overflows (`Overflow63N`: it
runs with the unbounded builtins and has no run with the 63-bit builtins `natPrims63`).

* `lcnfCheckT p`: `checkAll` and `Typed.typeCheck` (`lcnfCheck` with the type check in place of
  the typed run, as `frontKFT` in `Middle/Headline/LcnfTotal.lean`).
* `Overflow63N p`: `Overflow63` with `Prog.withNat` in place of `Prog.withSucc`
  (`overflow63N_of_overflow63`). The program with the builtins `Nat.add`, … runs in `withNat`, not
  in `withSucc` (whose builtins other than the successor are the 63-bit ones), so `Overflow63` is
  not the overflow of a program that the checks with builtins accept.
* `rootNat_or_overflow`: the typed run at some clock with value `n`, or `Overflow63N`.
* `klSimB_soundT`, `klSimBN_soundT` (and the other checks through `soundT_of_runSound`): the
  soundness lemmas with `lcnfCheckT` in place of `lcnfCheck`; the conclusion is `lcnfCheck` and
  `rootNat? = some n` of the program at the clock of the typed run (`fuelAt`), or `Overflow63N`.

Counterparts: MetaRocq's `erases_correct` (typed source, `ErasureCorrectness.v`) for the use of the
type check in place of a run; CertiRocq's `LambdaANF_to_LLVM_correct` (`LLVM_sim_exp.v`) for the
disjunctive conclusion (out of memory there, `Overflow63N` here).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open LcnfProof.AllProg (rootNat? rootNat?_spec)
open Middle.AllProg (natIndP')

namespace Middle.HeadlineL

/-! ## The check without the typed run -/

/-- **`lcnfCheck` without the typed run**: the checks `checkAll` of `erase_lcnf_correct` and the type
check `Typed.typeCheck` in place of `typedRunOkD`. -/
def lcnfCheckT (p : LcnfProg) : Bool :=
  LcnfProof.Checked.checkAll p.pc p.comps p.f && Typed.typeCheck (findConst p.pc.decls) p.comps

/-- The program `p` at the clock `k` of the typed run. -/
def fuelAt (p : LcnfProg) (k : Nat) : LcnfProg := { p with fuel := k }

/-- **The 63-bit overflow, with the unbounded builtins**: the program runs with the unbounded `Nat`
builtins and successor (`Prog.withNat`) and has no run with the 63-bit builtins `natPrims63` at
any clock. -/
def Overflow63N (p : LcnfProg) : Prop :=
  (∃ fuel w, evalDecl p.prog.withNat fuel p.f = .ok w) ∧ ∀ fuel w, evalDecl p.prog fuel p.f ≠ .ok w

/-! ## Runs with the unbounded successor are runs with the unbounded builtins -/

/-- `Prog.withNat` extends `Prog.withSucc` (both on the program of `#erase_lcnf`). -/
theorem withSucc_withNat_ext (F : Name → Option ConstantInfo) (comps : List FromLCNF.Component) :
    Keq.PrimExt (progOfComps F comps).withSucc (progOfComps F comps).withNat where
  decl := rfl
  ctor := rfl
  prim c ar g hc := by
    by_cases hs : (c == ``Nat.succ) = true
    · have hs' : c = ``Nat.succ := by simpa using hs
      subst hs'
      simp only [Prog.withSucc, beq_self_eq_true, ite_true, Option.some.injEq,
        Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨Keq.succInf, by simp [Prog.withNat, Keq.natPrimsInf], fun _ _ h => h⟩
    · have hc' : (progOfComps F comps).prim? c = some (ar, g) := by
        simpa only [Prog.withSucc, hs, Bool.false_eq_true, ite_false] using hc
      exact (Keq.withNat_ext F comps).prim c ar g hc'

/-! ## The simulation step of each check -/

/-- **The simulation step of a check** (`chk lenvE tb p`, the kernel front's program `(lenvE, tb)`
and the LCNF program `p`): the kernel front's evaluation to the numeral of `n` gives a run of the
LCNF root to `n` in the program with the unbounded builtins. -/
def RunSound (chk : GlobalDeclarations → LBTerm → LcnfProg → Bool) : Prop :=
  ∀ (lenvE : GlobalDeclarations) (tb : LBTerm) (p : LcnfProg) (n : Nat), chk lenvE tb p = true →
    LBEval defaultFlags lenvE tb (LM.Init.numL natIndP' n) →
    ∃ k, evalDecl p.prog.withNat k p.f = .ok (.nat n)

theorem RunSound.or {chk chk' : GlobalDeclarations → LBTerm → LcnfProg → Bool}
    (h : RunSound chk) (h' : RunSound chk') : RunSound fun l t p => chk l t p || chk' l t p := by
  intro lenvE tb p n hc hev
  simp only [Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact h lenvE tb p n hc hev
  · exact h' lenvE tb p n hc hev

theorem runSound_klSimB : RunSound (LcnfProof.KlSim.klSimB natIndP') := by
  intro lenvE tb p n h hev
  unfold LcnfProof.KlSim.klSimB at h
  obtain ⟨k, hk⟩ := LcnfProof.KlSim.klCheck_sound h hev
  exact ⟨k, Keq.evalDecl_ext (withSucc_withNat_ext _ _) hk⟩

theorem runSound_klSimBN : RunSound Middle.KlSim.klSimBN := by
  intro lenvE tb p n h hev
  unfold Middle.KlSim.klSimBN at h
  exact LcnfProof.KlSim.klCheckN_sound (fun _ _ _ hk hop => Middle.KlSim.pkN_bin hk hop)
    (fun _ _ _ hk hop => Middle.KlSim.pkN_bool hk hop)
    (fun _ _ _ hk hop => Middle.KlSim.pkN_dec hk hop) h hev

theorem runSound_klSimBM : RunSound Middle.KlSim.klSimBM := by
  intro lenvE tb p n h hev
  unfold Middle.KlSim.klSimBM at h
  simp only [Bool.and_eq_true] at h
  exact LcnfProof.KlSim.klCheckNBSR_sound (fun _ _ _ hk hop => Middle.KlSim.pkN_bin hk hop)
    (fun _ _ _ hk hop => Middle.KlSim.pkN_bool hk hop)
    (fun _ _ _ hk hop => Middle.KlSim.pkN_dec hk hop) h.2 hev

theorem runSound_klSimBT : RunSound Middle.KlSim.klSimBT := by
  intro lenvE tb p n h hev
  unfold Middle.KlSim.klSimBT at h
  exact LcnfProof.KlSim.klCheckNBSR_sound (fun _ _ _ hk hop => Middle.KlSim.pkN_bin hk hop)
    (fun _ _ _ hk hop => Middle.KlSim.pkN_bool hk hop)
    (fun _ _ _ hk hop => Middle.KlSim.pkN_dec hk hop) h hev

theorem runSound_klSimBF : RunSound (LcnfProof.KlSim.klSimBF natIndP') := by
  intro lenvE tb p n h hev
  unfold LcnfProof.KlSim.klSimBF at h
  split at h
  · obtain ⟨k, hk⟩ := LcnfProof.KlSim.klCheckF_sound h hev
    exact ⟨k, Keq.evalDecl_ext (withSucc_withNat_ext _ _) hk⟩
  · cases h

/-- The check of `routeAllLS` (cell `allprog.LS`). -/
theorem runSound_klSimBA : RunSound Middle.KlSim.klSimBA := by
  intro lenvE tb p n h hev
  unfold Middle.KlSim.klSimBA at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact runSound_klSimB lenvE tb p n h hev
  · exact runSound_klSimBN lenvE tb p n h hev
  · exact runSound_klSimBM lenvE tb p n h hev
  · exact runSound_klSimBT lenvE tb p n h hev
  · exact runSound_klSimBF lenvE tb p n h hev

/-- The check (`klCheckNBool`). -/
theorem runSound_klSimBool : RunSound Middle.Feat.Bool.klSimBool := by
  intro lenvE tb p n h hev
  unfold Middle.Feat.Bool.klSimBool at h
  exact LcnfProof.KlSim.klCheckNBool_sound (fun _ _ _ hk hop => Middle.KlSim.pkN_bin hk hop)
    (fun _ _ _ hk hop => Middle.KlSim.pkN_bool hk hop)
    (fun _ _ _ hk hop => Middle.KlSim.pkN_dec hk hop) h hev

/-- The card check (cell `allprog.LSB`). -/
theorem runSound_klSimBAB : RunSound Middle.Feat.Bool.klSimBAB := by
  intro lenvE tb p n h hev
  unfold Middle.Feat.Bool.klSimBAB at h
  exact (runSound_klSimBA.or runSound_klSimBool) lenvE tb p n h hev

/-- The card check with the builtin table (cell `allprog.LST`): it is `klSimBA`
(`klSimBAT_eq`). -/
theorem runSound_klSimBAT : RunSound Middle.Feat.Nat.klSimBAT := by
  rw [Middle.Feat.Nat.klSimBAT_eq]
  exact runSound_klSimBA

/-- The one check of `ECode` (cell `allprog.LE`). -/
theorem runSound_klSimE : RunSound Middle.KlSim.klSimE := by
  intro lenvE tb p n h hev
  unfold Middle.KlSim.klSimE at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact runSound_klSimBA lenvE tb p n h hev
  · exact runSound_klSimBAB lenvE tb p n h hev
  · exact runSound_klSimBAT lenvE tb p n h hev
  · exact runSound_klSimBF lenvE tb p n h hev

/-! ## The typed run or the overflow -/

/-- **The typed run at some clock, or the overflow**: for a program that passes the type check and
whose root runs to `n` with the unbounded builtins, the typed run returns `n` at some clock, or the
program has no 63-bit run (`Overflow63N`). -/
theorem rootNat_or_overflow {p : LcnfProg} {n : Nat}
    (hT : Typed.typeCheck (findConst p.pc.decls) p.comps = true)
    (hrun : ∃ k, evalDecl p.prog.withNat k p.f = .ok (.nat n)) :
    (∃ k, rootNat? (fuelAt p k) = some n) ∨ Overflow63N p := by
  obtain ⟨k, hk⟩ := hrun
  by_cases hr : ∃ fuel w, evalDecl p.prog fuel p.f = .ok w
  · obtain ⟨fuel, w, hw⟩ := hr
    have hwT := Typed.evalDeclT_of_typeCheck hT hw
    have hwN := Keq.evalDecl_ext (Keq.withNat_ext _ _) hw
    have e1 := evalDecl_mono hwN (Nat.le_max_left fuel k)
    have e2 := evalDecl_mono hk (Nat.le_max_right fuel k)
    rw [e1] at e2
    cases e2
    refine .inl ⟨fuel, ?_⟩
    unfold rootNat?
    simp only [fuelAt]
    rw [hwT]
  · exact .inr ⟨⟨k, _, hk⟩, fun fuel w h => hr ⟨fuel, w, h⟩⟩

/-- `lcnfCheck` at the clock of the typed run. -/
theorem lcnfCheck_fuelAt {p : LcnfProg} {k n : Nat} (hk : lcnfCheckT p = true)
    (hr : rootNat? (fuelAt p k) = some n) : lcnfCheck (fuelAt p k) = true := by
  have h := rootNat?_spec hr
  simp only [lcnfCheckT, Bool.and_eq_true] at hk
  simp only [lcnfCheck, lcnfCheckD, Bool.and_eq_true]
  refine ⟨hk.1, ?_⟩
  unfold typedRunOkD
  rw [h]

/-- **The soundness of a check without the typed run**: from `lcnfCheckT`, the check and the kernel
front's evaluation to the numeral of `n`, the program at some clock passes `lcnfCheck` and its
typed run returns `n`, or the program overflows. -/
theorem soundT_of_runSound {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool}
    (hs : RunSound chk) {lenvE : GlobalDeclarations} {tb : LBTerm} {p : LcnfProg}
    (hk : lcnfCheckT p = true) (h : chk lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL natIndP' n)) :
    (∃ k, lcnfCheck (fuelAt p k) = true ∧ rootNat? (fuelAt p k) = some n) ∨ Overflow63N p := by
  have hT : Typed.typeCheck (findConst p.pc.decls) p.comps = true := by
    simp only [lcnfCheckT, Bool.and_eq_true] at hk
    exact hk.2
  rcases rootNat_or_overflow hT (hs lenvE tb p n h hev) with ⟨k, hr⟩ | ho
  · exact .inl ⟨k, lcnfCheck_fuelAt hk hr, hr⟩
  · exact .inr ho

/-- **`klSimB_sound` without the typed run.** -/
theorem klSimB_soundT {lenvE : GlobalDeclarations} {tb : LBTerm} {p : LcnfProg}
    (hk : lcnfCheckT p = true) (h : LcnfProof.KlSim.klSimB natIndP' lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL natIndP' n)) :
    (∃ k, lcnfCheck (fuelAt p k) = true ∧ rootNat? (fuelAt p k) = some n) ∨ Overflow63N p :=
  soundT_of_runSound runSound_klSimB hk h hev

/-- **`klSimBN_sound` without the typed run.** -/
theorem klSimBN_soundT {lenvE : GlobalDeclarations} {tb : LBTerm} {p : LcnfProg}
    (hk : lcnfCheckT p = true) (h : Middle.KlSim.klSimBN lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL natIndP' n)) :
    (∃ k, lcnfCheck (fuelAt p k) = true ∧ rootNat? (fuelAt p k) = some n) ∨ Overflow63N p :=
  soundT_of_runSound runSound_klSimBN hk h hev

/-- **`klSimE_sound` without the typed run.** -/
theorem klSimE_soundT {lenvE : GlobalDeclarations} {tb : LBTerm} {p : LcnfProg}
    (hk : lcnfCheckT p = true) (h : Middle.KlSim.klSimE lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL natIndP' n)) :
    (∃ k, lcnfCheck (fuelAt p k) = true ∧ rootNat? (fuelAt p k) = some n) ∨ Overflow63N p :=
  soundT_of_runSound runSound_klSimE hk h hev

/-- `lcnfCheck` and the type check give `lcnfCheckT` (the typed run of `lcnfCheck` does not give
the type check). -/
theorem lcnfCheckT_of_lcnfCheck {p : LcnfProg} (h : lcnfCheck p = true)
    (hT : Typed.typeCheck (findConst p.pc.decls) p.comps = true) : lcnfCheckT p = true := by
  simp only [lcnfCheck, lcnfCheckD, Bool.and_eq_true] at h
  simp only [lcnfCheckT, Bool.and_eq_true]
  exact ⟨h.1, hT⟩

end Middle.HeadlineL
