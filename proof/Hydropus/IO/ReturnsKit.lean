import Hydropus.IO.ReturnsDrive
import Hydropus.IO.ReturnsLink
import Hydropus.IO.Total

/-!
# Enough memory implies that a program with operations runs to its end

`kit_total` (`Total.lean`) has two cases: the driver performs the operations on the module, or it fails on the model. Here the second case is excluded, for an emitted program
of the class `oneRunB`, by a bound on the cost of the run (`DriveCost`).

* `Output.DriveReturns`: the run at the responses returns, if the memory has room for the cost and the kernels return.
* `driveReturns_of_pure`: from the trace on λpure to a cost and a run that returns.
* `kit_pure`: the trace on λpure of a program of the class for a kit, for all responses.
* **`kit_returns`**: the two together.
-/

set_option autoImplicit false

namespace Hydropus.IO

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Metalean (EnvWF Env Sigs Head Defeq)
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3 NaturalModel.E4
open EraseProof.Test.NVL (nSig nBlock mN)
open Middle.EtaOps
open Pipeline (FrontProg)
open Middle.ComposeK Middle.ComposeK.Iface5
open EraseProof.Machine.NV (frontMDOf frontM_eq)
open Veir (interpretSym)
open PureVeir.Compiler (sym)
open PureVeir.Proof.RcMain (progC)
open PureVeir.Proof.RcEval (EvalKernels)
open Middle.Inline.Big (NumLink ArrExt)

universe u

/-- **The driver gets the operations `ops` and the result `res` from the module at the responses `rs`**, and no object is left, if the cost `R`, `A` of the run fits:
`R < 2^32` references, and `A` bytes free below the heap limit `l`, below `2^64`, and below an address `B` under which the kernels return. `EvalKernels`: the seven kernels for
numbers. `ArrExt`, `ArrReturns`: the kernels on arrays meet their contracts, and they return a word (`arrReturns_of_linked` for linked code). -/
def _root_.Hydropus.Output.DriveReturns (c : Config) (o : Output) (rs : List Nat) (ops : List (Nat × Nat)) (res : Option Nat) (R A : Nat) : Prop :=
  ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧
    (R < 2 ^ 32 → ∀ (l : Nat) (L : NumLink) (B : Nat), EvalKernels (q.M L.rt) B → ArrExt L.ext (PureVeir.Proof.Mpn.Cnt.arrKernels.map sym) → ArrReturns (q.M L.rt) B →
      (q.m₀ L.rt l).nextBase + A ≤ min B (min (2 ^ 64) l) →
      ∃ mem, drive (interpretSym (q.M L.rt)) rs (q.m₀ L.rt l) = .ok (mem, ops, res) ∧ AllFreed (q.m₀ L.rt l) mem ∧ Kept (q.m₀ L.rt l) mem)

/-- **From the trace on λpure to a cost and a run that returns**, for an emitted program of the class `oneRunB`. -/
theorem driveReturns_of_pure {c : Config} {ds : Array (Decl .impure)} {o : Output} (hw : E2E.NatW.wcheck ds = true) (ho : emit c ds = .ok o)
    (hb : o.whole = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat}
    (hs : SmallTrace rs ops res) (H : Trace (PureNum ds) .start rs ops res) :
    ∃ R A, @DriveCost arrPrimCost (progC (srcOf (c.route.dsBig ds))) rs ops res R A ∧ o.DriveReturns c rs ops res R A := by
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  have hS := H.mono (fun a n _ h => passes_num (r := c.route) h) .start
  obtain ⟨R, A, hC⟩ := @driveCost_of_trace arrPrimCost _ _ _ _ (hS.mono (fun a n _ h => @cost_of_pure arrPrimCost _ _ (dsBig_wcheck hw) hk _ _ h) .start)
  refine ⟨R, A, hC, C, q, hq, ht, fun hR l L B hK hE hE' hA => ?_⟩
  have hx := Middle.Inline.Big.arrRuns_whole (M := q.M L.rt) (Middle.Inline.Big.linkedB_arr (Middle.Inline.Checks.gateT_linked hq hg)) hE
  obtain ⟨N, y, -, h1⟩ := drive_returns (route_direct c) hk hc hq hl hg hs hC hR hK hx hE' hA
  rcases back_drive (route_direct c) hk hq hl hg hs (dsBig_wcheck hw) hS L (q.m₀ L.rt l) (.own _ l) with ⟨⟨mem, out⟩, h2, h3, h4, h5⟩ | h2
  · cases h3
    exact ⟨mem, h2, h4, h5⟩
  · obtain ⟨op, e⟩ := h2 N N N N
    cases (h1 N N N N (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)).symm.trans e

/-- In the module of an emitted program no kernel has a body: each is a name that the linked side gives. -/
theorem linked_of_emit {c : Config} {ds : Array (Decl .impure)} {o : Output} (ho : emit c ds = .ok o) (hb : o.whole = true)
    {C : PureVeir.Compiler.Compiled} {q : Middle.RouteRR.RcM.VBuilt} (hq : c.route.emitBig o.pure = some (C, q)) : Middle.Inline.Big.linkedB q = true := by
  obtain ⟨rfl, -, C', q', hq', -, hg, -⟩ := emit_big ho hb
  cases hq.symm.trans hq'
  exact Middle.Inline.Checks.gateT_linked hq hg

/-- **The trace on λpure of a program of the class for a kit**, for all responses, with the premises of `kit_total`. Each trace that a standard environment knows is this one.
(The first steps are those of `kit_total_model`.) -/
theorem kit_pure {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} (hbox : boxB s = true) {P : List ConstantInfo} (hcl : InKit P s) (hp : kernelPure c.route.box s = .ok ds) :
    E2E.NatW.wcheck ds = true ∧ ∀ rs, ∃ ops res, Trace (PureNum ds) .start rs ops res ∧
      ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
        ∀ e₀ ops' res', Trace (EqObs E B ηN e₀ s.e) .start rs ops' res' → ops' = ops ∧ res' = res := by
  obtain ⟨g, j, k, q, hq⟩ := hcl
  obtain ⟨⟨decls, hr⟩, -, H⟩ := nums_of_acceptKit.{u} hm hi (fun hg => opsChk_snd (fun h => opsK_of_B g h) hg) (lenv := q.1) (tb := q.2) hq
  obtain ⟨hcd, inl, hep⟩ := runM_ok hr
  have hL : frontMDOf s.view s.cfg s.e = .ok q := by simp only [frontMDOf, hcd, hep]
  unfold boxB at hbox
  rw [hL] at hbox
  simp only [Bool.and_eq_true] at hbox
  have hwn := wfLBN_of_B hbox.1
  have hod := opsDeclP_of_B hbox.2
  let p : FrontProg := ⟨s.P, .nil, .nil, fun _ => none, s.view, s.cfg, List.nil, s.e, .sort .zero⟩
  obtain ⟨L, hL', hds⟩ := Middle.Word.compileKS_ok (Middle.Word.compileKS_of_run (p := p) (s := s) rfl rfl rfl (kernelPure_ok hp))
  obtain rfl : q = L := by
    rw [frontM_eq] at hL'
    have := hL.symm.trans hL'
    cases this
    rfl
  refine ⟨((tailK4 _ _).wf ((Middle.Word.stageFor s).sound.1 _ _ (etaOps_wfLB_decl hwn hod) rfl) hds).wcheck, fun rs => ?_⟩
  obtain ⟨ops, res, T⟩ := Trace.total (N := fun a n => BoxNum q a n ∧ KitNumStd.{u} P s.e a n) H rs .start
  have T2 : Trace (BoxNum q) .start rs ops res := T.mono_ask (fun _ _ _ _ h => h.1) .start
  refine ⟨ops, res, T2.mono_ask (fun _ _ _ _ h => tail_num hwn hod hds h) .start, fun {ζ E B ηN} S e₀ ops' res' T' => ?_⟩
  have T3 : Trace (BoxNum q) .start rs ops' res' := T'.mono_ask (fun t i n ht h => by
    obtain ⟨n', h1, h2⟩ := H t i ht
    rwa [h2.uniq S e₀ n h]) .start
  exact Trace.unique (fun a n m h1 h2 => enc_injective (AsmNat.LBEvalD.deterministic h1.toD h2.toD)) T3 T2

/-- **The run of a program with operations returns if the memory is large enough**, for all responses, from one check of the program. The premises are those of `kit_total`
and the class `oneRunB` (each closure lacks one argument), which is computed. For every list of responses there are operations `ops`, a result `res` and a cost `R`, `A`
such that every trace that a standard environment knows is `ops` and `res`, and if the numbers are below `2^63`, then the module returns these (`Output.DriveReturns`). There is no
case left in which nothing is stated, but the premises of `Output.DriveReturns` on the memory and the kernels. `driveCostOf` computes `R` and `A`. -/
theorem kit_returns {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true) {P : List ConstantInfo} (hcl : InKit P s)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    ∀ rs, ∃ ops res, (∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
        ∀ e₀ ops' res', Trace (EqObs E B ηN e₀ s.e) .start rs ops' res' → ops' = ops ∧ res' = res) ∧
      (SmallTrace rs ops res → ∃ R A, @DriveCost arrPrimCost (progC (srcOf (c.route.dsBig ds))) rs ops res R A ∧ o.DriveReturns c rs ops res R A) := by
  obtain ⟨hw, H⟩ := kit_pure.{u} (c := c) hm hi hbox hcl hp
  intro rs
  obtain ⟨ops, res, T, hu⟩ := H rs
  exact ⟨ops, res, hu, fun hs => driveReturns_of_pure hw ho hb hc hs T⟩

end Hydropus.IO
