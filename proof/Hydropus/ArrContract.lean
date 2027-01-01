import Hydropus.Correct

/-!
# The theorem of the command with the contracts of the primitives on arrays of words

`PureVeir.arrCalls` is the table of the primitives on arrays of words: each has a kernel that is linked, such as `catcrypt_sha256_absorb_block` for the block
step of SHA-256. `Output.Correct` holds without a premise on these kernels: where one does not meet its contract, the model fails at its call.

* `Output.CorrectArr`: the conclusion **with** the contract of each primitive that the text names (`Middle.Inline.Big.ArrExt`: its `KernelSpec`), and of no
  other. The model of the second case then runs the stubs over the linked kernels as they are, so want of a contract is no cause of a failure.
* `Output.Correct.arr`: every written output that is correct has it. So each theorem `compile_correct…` gives it.

**What is not said**: that the model does not fail. `KernelSpec` holds for a kernel that always fails, as `KernelRuns` does for the seven kernels of numbers.
-/

open Lean Lean.Compiler.LCNF
open Middle.Inline.Hyd Middle.Inline.Big
open Veir PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink
open PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.Used (wholeP)

namespace Hydropus

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

section part
open Middle.Inline.Checks (UsedP fun_iffP)
open PureVeir.Proof.Used PureVeir.Proof.Mpn.Cnt
variable {ctx ctx' : Veir.WfIRContext Veir.OpCode} {K : List ByteArray} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'}

/-- pure-veir's `whole_other` with `UsedP` as the premise. -/
theorem whole_otherP {al fr : Hdl} (hu : UsedP K M M') {n : String} (hf : M.functions[PureVeir.Compiler.sym n]? = none)
    (hne : n ≠ "pg_alloc" ∧ n ≠ "pg_free" ∧ n ≠ "pg_num_alloc" ∧ n ≠ "pg_num_free") :
    interpretSym (whole K (modelExt al fr) M M') (PureVeir.Compiler.sym n) = keepG (keptO K (interpretSym M') (PureVeir.Compiler.sym n)) := by
  rw [interpretSym_ext (M := whole K (modelExt al fr) M M') hf]
  unfold keptO
  by_cases hs : PureVeir.Compiler.sym n ∈ K
  · rw [ite_eq_left hs, interpretSym_ext ((fun_iffP hu hs).mp hf)]
    funext a m
    unfold extO keepG
    simp only [whole, ite_eq_left hs]
    cases M'.externals (PureVeir.Compiler.sym n) with
    | none => rfl
    | some g => rfl
  · rw [ite_eq_right hs]
    funext a m
    unfold extO
    simp only [whole, ite_eq_right hs, modelExt, ite_eq_right (sym_ne hne.1), ite_eq_right (sym_ne hne.2.1), ite_eq_right (sym_ne hne.2.2.1),
      ite_eq_right (sym_ne hne.2.2.2)]

/-- **The contracts in the whole module `M` over the externals of its part `M'`**, from those of the kernels that the part names, for a part that has the same
functions (`UsedP`). -/
theorem arrRuns_partP (hu : UsedP K M M') (hx : arrB M = true) (h : ArrExt M'.externals K) : ArrRuns (interpretSym (wholeP K M M')) := by
  have hk' : ArrRuns (keptO K (interpretSym M')) := fun A hA => by
    have hk : A.kernel ∈ arrKernels := List.mem_map_of_mem hA
    by_cases hK : PureVeir.Compiler.sym A.kernel ∈ K
    · obtain ⟨g, hg, hs⟩ := h A hA hK
      refine kernelSpec_congr (E := fun _ => g) ?_ hs
      funext a m
      have hn := (fun_iffP hu hK).mp (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hx _ hk))
      unfold keptO
      rw [ite_eq_left hK]
      exact (interpretSym_eq_external _ hn hg a m).symm
    · refine kernelSpec_congr (E := keptO List.nil fun _ _ _ => .fail none) ?_ (keptO_arr (K := List.nil) (by simp) _ A hA)
      unfold keptO
      rw [ite_eq_right hK, ite_eq_right (by simp)]
  exact fun A hA => Prim.StubSig.kernelSpec_guard.mpr fun m hi hn dst x vs hd hp => by
    have hk : A.kernel ∈ arrKernels := List.mem_map_of_mem hA
    rw [whole_otherP hu (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hx _ hk)) ((show ∀ n ∈ arrKernels,
      n ≠ "pg_alloc" ∧ n ≠ "pg_free" ∧ n ≠ "pg_num_alloc" ∧ n ≠ "pg_num_free" by decide) _ hk)]
    exact keepG_run (Prim.StubSig.kernelSpec_guard.mp (hk' A hA) m hi hn dst x vs hd hp) fun _ hq => hq.1.globals

/-- `Route.CorrectPart.contract` for a part that builds. -/
theorem contract_part {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q q' : Middle.RouteRR.RcM.VBuilt} {n : Nat}
    (h : r.CorrectPart ds C q q' n) (hq : r.emitBig ds = some (C, q)) (hg : linkedB q = true)
    (hu : Middle.RouteRR.RcM.buildC (partC q.C) = some q') (L : PartLink (partNames q.C)) (hA : ArrExt L.ext (partNames q.C))
    {μ : MemoryState} (hμ : Middle.Inline.FromStartIn (partNames q.C) (L.M q') μ) :
    (∃ res, interpretSym (L.M q') E2E.rootSym #[] μ = .ok res ∧
      PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth) ∨
    ∀ F fi fuel lv, ∃ op, RcNumR.knotP (numRtK (wholeP (partNames q.C) (bare q) (L.M q')) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv E2E.rootSym #[] μ = .fail op := by
  obtain ⟨hC, hb⟩ := Middle.RouteRR.RcM.buildC_ok hu
  rw [hC] at hb
  have e := numRtA_eq (T := E2E.Tm) (arrRuns_partP (K := partNames q.C) (M := bare q) (M' := L.M q')
    (Middle.Inline.Checks.part_same (Middle.Inline.Checks.emitBig_built hq).2 hb) (linkedB_arr hg) hA)
  exact (h L μ hμ).imp_right fun h F fi fuel lv => (h F fi fuel lv).imp fun op h => by rw [← congrFun e F]; exact h
end part

/-- **`Output.Correct` with the contracts of the primitives on arrays of words that the text names**, from every start memory (`FromStart`, `FromStartIn`:
VeIR's own with any heap limit, or any memory with the invariants). A module without its own number functions has none. -/
def Output.CorrectArr (c : Config) (o : Output) (n : Nat) : Prop :=
  if o.whole then ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧
    ∀ (L : NumLink), ArrExt L.ext (PureVeir.Proof.Mpn.Cnt.arrKernels.map PureVeir.Compiler.sym) → ∀ μ, Middle.Inline.FromStart (q.M L.rt) μ →
      (∃ res, interpretSym (q.M L.rt) E2E.rootSym #[] μ = .ok res ∧
        PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth) ∨
      ∀ F fi fuel lv, ∃ op, RcNumR.knotP (numRtK (q.M L.rt) E2E.Tm F) E2E.Tm fi
        (fueled (fuel + 4) (tableLT false c.route.natTag c.route.loops (tableB c.route o.pure C))) lv E2E.rootSym #[] μ = .fail op
  else if o.big then ∃ C q q', c.route.emitBig o.pure = some (C, q) ∧ Middle.RouteRR.RcM.buildC (partC q.C) = some q' ∧ o.text = q'.C.module.print ∧
    ∀ (L : PartLink (partNames q.C)), ArrExt L.ext (partNames q.C) → ∀ μ, Middle.Inline.FromStartIn (partNames q.C) (L.M q') μ →
      (∃ res, interpretSym (L.M q') E2E.rootSym #[] μ = .ok res ∧
        PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth) ∨
      ∀ F fi fuel lv, ∃ op, RcNumR.knotP (numRtK (wholeP (partNames q.C) (bare q) (L.M q')) E2E.Tm F) E2E.Tm fi
        (fueled (fuel + 4) (tableLT false c.route.natTag c.route.loops (tableB c.route o.pure C))) lv E2E.rootSym #[] μ = .fail op
  else o.Correct c n

/-- **A written output that is correct is so with the contracts.** -/
theorem Output.Correct.arr {c : Config} {ds : Array (Decl .impure)} {o : Output} {n : Nat} (hc : o.Correct c n) (h : emit c ds = .ok o) :
    o.CorrectArr c n := by
  obtain ⟨rfl, ⟨-, hu, hb, ht⟩ | ⟨-, hu, -, ht⟩ | ⟨hu, hb, -⟩⟩ := emit_ok h
  · rw [Output.Correct, ite_eq_right (by simp [hu]), ite_eq_left hb] at hc
    rw [Output.CorrectArr, ite_eq_right (by simp [hu]), ite_eq_left hb]
    obtain ⟨C, q, q', hq, hp, e, H⟩ := hc
    obtain ⟨-, C₁, q₁, hq₁, -, hg, -⟩ := Middle.Inline.Checks.bigTextT_ok ht
    cases hq.symm.trans hq₁
    exact ⟨C, q, q', hq, hp, e, fun L hA _ hμ => contract_part H hq (Middle.Inline.Checks.gateT_linked hq hg) hp L hA hμ⟩
  · rw [Output.Correct, ite_eq_left hu] at hc
    rw [Output.CorrectArr, ite_eq_left hu]
    obtain ⟨C, q, hq, e, H⟩ := hc
    obtain ⟨-, C₁, q₁, hq₁, -, hg, -⟩ := Middle.Inline.Checks.bigTextT_ok ht
    cases hq.symm.trans hq₁
    exact ⟨C, q, hq, e, fun L hA _ hμ => H.contract (Middle.Inline.Checks.gateT_linked hq hg) L hA hμ⟩
  · rw [Output.CorrectArr, ite_eq_right (by simp [hu]), ite_eq_right (by simp [hb])]
    exact hc

end Hydropus
