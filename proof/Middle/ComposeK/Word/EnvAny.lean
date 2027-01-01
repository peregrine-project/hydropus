import Middle.ComposeK.PrimP1.ShaChain
import Middle.ComposeK.Word.OpAlt
import PureVeir.Semantics.WordArr
import E2E.WordArrAgree

/-!
# One check of the environment for all programs

`MachineSrc`, the premise of the end theorems on the operations of `Nat`, follows from the check `k1EnvT` of a generated environment, in which
each operation that the program declares has its own entry in a table (`OpAlt.lean`). `machAny` is this check, and `machineSrc_of_any` is what it
gives. So the check of the command (`Prep.prepD`) needs no case for programs with words, with arrays of words or with linked kernels.

* `ArrKernel`, `arrKernels`: one record for each primitive on arrays that is linked to a kernel.
* `arrNames`, `arrEqB`, `eqsAt_of_B`: the equations of the primitives on arrays, computed.
-/

open Lean EraseProof EraseProof.MachineEnv AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Middle.FrontProg.Closed
open Metalean (EnvWF)

namespace Middle.Word

/-- The names of the primitives on arrays of words. -/
def arrNames : List Name := PureVeir.arrCalls.map (·.name)

/-! ## The equations of the primitives on arrays -/

section Check
open Middle.Prim.Chain.Sha (shaEqB shaEq_of baseOps)

/-- **What this project has to know of a primitive on arrays of words**: its record in `PureVeir.arrCalls`, the operation of the front with the same meaning, and a
check of its equation in the typed environment, by the chain of definitions of `PrimP1/Chain.lean`. A kernel that is linked needs one such record in `arrKernels`,
beside the entries of the two tables that the records name (`PureVeir.arrCalls`, `AsmNat.natOpsK`). -/
structure ArrKernel where
  call : PureVeir.ArrCall
  op : NatOp
  mem : op ∈ natOpsK
  name : op.name = call.name
  ar : op.ar = call.args.length
  f : ∀ xs, op.f xs = .nat (call.natF xs)
  /-- The check of the equation, at a depth. -/
  eqB : ∀ {ζ : Metalean.Sigs}, Nat → (E : Metalean.Env ζ) → EnvWF E → Binds ζ → Bool
  /-- The check gives the equation, from those of the operations on numbers. -/
  eq_of : ∀ {ζ : Metalean.Sigs} {k : Nat} {E : Metalean.Env ζ} {hE : EnvWF E} {B : Binds ζ}, eqB k E hE B = true →
    (∀ c o, kernelOp? c = some o → decOp? c = none → c ∉ arrNames → OpEqAt E B c o) → OpEqAt E B op.name op

/-- The block step of SHA-256. -/
def shaKernel : ArrKernel where
  call := PureVeir.shaCall
  op := opSha256Absorb
  mem := by simp [natOpsK]
  name := rfl
  ar := rfl
  f xs := congrArg NatRes.nat (E2E.WordArrAgree.absorbL_eq xs)
  eqB k E hE B := shaEqB (chainDepth k) E hE B
  eq_of h hb := by
    refine shaEq_of h fun o ho => ?_
    have key : ∀ o ∈ baseOps, kernelOp? o.name = some o ∧ decOp? o.name = none ∧ o.name ∉ arrNames := by
      simp only [baseOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩,
        ⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩⟩
    obtain ⟨h1, h2, h3⟩ := key o ho
    exact hb _ o h1 h2 h3

/-- **The records of the kernels on arrays of words.** -/
def arrKernels : List ArrKernel := [shaKernel]

/-- Each entry of `PureVeir.arrCalls` has its record. A new entry without one is an error here. -/
theorem arrKernels_calls : arrKernels.map (·.call) = PureVeir.arrCalls := rfl

/-- The check of the equations of the primitives on arrays that the program declares. -/
def arrEqB {ζ : Metalean.Sigs} (k : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  arrKernels.all fun R => (B R.op.name).isNone || R.eqB k E hE B

theorem kernelOps_nodup : (kernelOps.map (·.name)).Nodup := by decide +kernel

/-- An operation with the name of a primitive on arrays is that of its record. -/
theorem arrOps_mem {op : NatOp} (hop : op ∈ kernelOps) (hn : op.name ∈ arrNames) : ∃ R ∈ arrKernels, op = R.op := by
  rw [arrNames, ← arrKernels_calls, List.map_map, List.mem_map] at hn
  obtain ⟨R, hR, hn⟩ := hn
  have hm : R.op ∈ kernelOps := by
    unfold kernelOps
    exact List.mem_append_right _ R.mem
  exact ⟨R, hR, List.inj_on_of_nodup_map kernelOps_nodup hop hm (hn.symm.trans R.name.symm)⟩

/-- **The equations of the primitives on arrays**, from the two checks. -/
theorem eqsAt_of_B {ζ : Metalean.Sigs} {k k' : Nat} {E : Metalean.Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (h : kernelOpsL arrNames k E hE B = true) (h' : arrEqB k' E hE B = true) : EqsAt arrNames E B := by
  intro op hop hn
  obtain ⟨R, hR, rfl⟩ := arrOps_mem hop hn
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 h' R hR) with hb | hb
  · exact opEqAt_of_none hb
  · exact R.eq_of hb fun c o h1 h2 h3 => (kernelOps_or_L h c o h1 h2).resolve_right fun h => h3 h.2.2

end Check

/-! ## The check of the command -/

/-- **The checks of the kernel operations at the parameters `ks`**: each operation that the program declares by its own entry of `opTable`
(`OpAlt.lean`). An environment that passes `k1EnvB` passes this one (`machAny_of_B`). -/
def machAny (ks : List Nat) {s : FrontSrc} (r : FrontOK s) : Bool := k1EnvT ks r

/-- **`MachineSrc` from the check.** -/
theorem machineSrc_of_any {ks : List Nat} {s : FrontSrc} (r : FrontOK s) (h : machAny ks r = true) :
    MachineSrc r.1.E r.1.B r.1.lps r.1.σ := machineSrc_of_tab r h

/-- The older check `k1EnvB` implies this one. -/
theorem machAny_of_B {ks : List Nat} {k : Nat} (hk : k ∈ ks) {s : FrontSrc} {r : FrontOK s} (h : k1EnvB k r = true) :
    machAny ks r = true := by
  simp only [k1EnvB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hσ, hN⟩, hBo⟩, hNP⟩, hops⟩, hfo⟩ := h
  simp only [machAny, k1EnvT, hσ, hN, hBo, hNP, opTable_of_B hk hops, Bool.and_self, Bool.true_and]
  exact List.any_eq_true.2 ⟨k, hk, hfo⟩

/-- The check for a program that declares a primitive on arrays, `kernelOpsL arrNames` with `arrEqB`, implies the check of the table. -/
theorem opTable_of_arr {ζ : Metalean.Sigs} {ks : List Nat} {k k' : Nat} (hk : k ∈ ks) (hk' : k' ∈ ks) {E : Metalean.Env ζ} {hE : EnvWF E}
    {B : Binds ζ} (h : kernelOpsL arrNames k E hE B = true) (h' : arrEqB k' E hE B = true) : opsTabB opTable ks E hE B = true :=
  opTable_of_L hk h (fun _ h => List.mem_singleton.1 h) fun _ => by
    rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 h' shaKernel (List.mem_singleton.2 rfl)) with hb | hb
    · exact run_of_none hb
    · exact run_of_chk (e := shaC) hk' hb

/-- The checks `k1EnvL`, for no primitive on arrays (`k1EnvW`) and for those of `arrNames`, imply this one. -/
theorem machAny_of_L {ks : List Nat} {k : Nat} (hk : k ∈ ks) {s : FrontSrc} {r : FrontOK s}
    (h : k1EnvW k r = true ∨ k1EnvL arrNames k r = true ∧ ∃ k' ∈ ks, arrEqB k' r.1.E r.2.2.2.2.2.2.hwf r.1.B = true) : machAny ks r = true := by
  have key : ∀ {L}, k1EnvL L k r = true → (kernelOpsL L k r.1.E r.2.2.2.2.2.2.hwf r.1.B = true →
      opsTabB opTable ks r.1.E r.2.2.2.2.2.2.hwf r.1.B = true) → machAny ks r = true := fun h ht => by
    simp only [k1EnvL, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hσ, hN⟩, hBo⟩, hNP⟩, hops⟩, hfo⟩ := h
    simp only [machAny, k1EnvT, hσ, hN, hBo, hNP, ht hops, Bool.and_self, Bool.true_and]
    exact List.any_eq_true.2 ⟨k, hk, hfo⟩
  rcases h with h | ⟨h, k', hk', h'⟩
  · exact key h (opTable_of_W hk)
  · exact key h fun h => opTable_of_arr hk hk' h h'

end Middle.Word
