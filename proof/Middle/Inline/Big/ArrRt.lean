import Middle.Inline.Hyd.Route
import PureVeir.Proof.RcNumR.Front
import PureVeir.Proof.RcNumR.Limit
import PureVeir.Proof.Used.End

/-!
# The number runtime of a module, with the primitives on arrays of words

`Arena.numRt` is the runtime in the model of pure-veir's theorems for the emitter of the command. It answers at the entry points `rtDecls`, and **the stubs
of the primitives on arrays (`PureVeir.arrCalls`) are not among them**: a call of such a primitive fails in this model, whatever the kernel does. So a
conclusion "the run returns the number, or this model fails" says nothing about a program that calls one, also not with the contract of the kernel.

* `numRtA`: `numRt` that answers at the stubs too, by the code of the stub over the module's kernel.
* `linked_numRtA`: it meets `LinkedRt`, so pure-veir's `rcFrontP_linked` holds for it.
* `numRt_le`: `numRt` fails or answers as `numRtA`. So "the model over `numRtA` fails" implies "the model over `numRt` fails" (`fail_of_numRtA`).
* `ArrExt`: the contracts of the kernels on arrays that a text names, for the linked functions.
* `numRtA_eq`: with these contracts `numRtA` is `numRtK`, the runtime over the module's own kernels. Without the contract of a kernel its calls fail in
  `numRtA` (pure-veir's `arrK`).
-/

open Veir Veir.Data PureVeir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.Arena PureVeir.Proof.Loop PureVeir.Proof.RcNumR
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB ownTy ownSym ownName ownSym_sym moduleCnt_own_mask)
open PureVeir.Proof.RcMain.Free (cntRep RtCnt FreeBigOK)
open PureVeir.Proof.RcMain.Free.CntLink (moduleCnt cntRuntime_nla cntKernels cntKernels_runs cntKernels_arr cntKernels_eq objK)
open PureVeir.Proof.Mpn (KernelRuns guardOracle guardExt_eq okOrFail_guard checkedRun checkedRun_ok moduleKernels)
open PureVeir.Proof.Mpn.Cnt

namespace Middle.Inline.Big

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {lp : Bool}

/-- An entry point of the runtime: one of `rtDecls`, or the stub of a primitive on arrays. -/
def IsRtA (s : ByteArray) : Prop := IsRt s ∨ ∃ A ∈ arrCalls, s = sym A.sym

open Classical in
/-- The entry points of the runtime `rt`, with the stubs; other symbols fail. -/
noncomputable def rtNA (rt : CallOracle) : CallOracle := fun s a m => if IsRtA s then rt s a m else .fail none

/-- **The number runtime of the module `M` at the fuel `F`, with the stubs of the primitives on arrays.** -/
noncomputable def numRtA (M : ModuleEnv vctx) (T : MTy → TypeAttr) (F : Nat) : CallOracle := rtNA (moduleCnt M T F)

/-! ## What holds of every entry of the table -/

/-- The conditions on an entry that the proofs use. The knot passes one or two arguments to a function of the runtime (`BelowRt.args3`). -/
theorem arrCalls_stub : ∀ A ∈ arrCalls, 0 < A.args.length ∧ A.args.length < 3 ∧ ownName A.sym = A.sym ∧ ownTy (sym A.sym) = some .ptr ∧
    (∀ x ∈ sgExt (sym A.sym), x.2 = MTy.ptr) ∧ sym A.sym ∉ weakNames.map sym := by
  decide +kernel

theorem stub_mem {A : ArrCall} (hA : A ∈ arrCalls) : Prim.Arr.stubFn A ∈ cntFns := by
  simp only [cntFns, bigFnsC, List.mem_append]
  exact .inr (.inr (.inr (.inr (.inl (.inr (List.mem_map_of_mem hA))))))

theorem isRtA_weak {s : ByteArray} (h : IsRtA s) : s ∉ weakNames.map sym := by
  rcases h with ⟨q, hq, rfl⟩ | ⟨A, hA, rfl⟩
  · exact rtDecls_weak q hq
  · exact (arrCalls_stub A hA).2.2.2.2.2

/-! ## The runtime is linked -/

/-- The results at the stubs are typed results of the module. -/
theorem stub_below (hT : TOK T) (hN : NumHandlers M) (hR : ownShapesB M T = true) (F : Nat) {A : ArrCall} (hA : A ∈ arrCalls)
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : moduleCnt M T F (sym A.sym) a m = .ok r) :
    a.size = A.args.length ∧ interpretSym M (sym A.sym) a m = .ok r ∧ RsConform T .ptr r.2 := by
  obtain ⟨-, -, hn, ht, -, -⟩ := arrCalls_stub A hA
  have h1 : maskOracle M T ownTy (ownSym (sym A.sym)) a m = .ok r := moduleCnt_own_mask hT hN hR F _ _ _ _ h
  rw [ownSym_sym, hn] at h1
  refine ⟨?_, mask_oracleLe M T ownTy _ _ _ _ h1, mask_conforms M T ownTy _ _ _ _ _ _ ht h1⟩
  have := moduleCnt_fit F _ (stub_mem hA) a m r h
  simpa [Prim.Arr.stubFn] using this

theorem numRtA_below (hT : TOK T) (hN : NumHandlers M) (hR : ownShapesB M T = true) (F : Nat) : BelowRt M T (numRtA M T F) := by
  have B := numRt_below hT hN hR F
  have old : ∀ {s a m r}, IsRt s → moduleCnt M T F s a m = .ok r → numRt M T F s a m = .ok r := fun hs h => by
    unfold numRt; rw [rtN_eq hs]; exact h
  have key : ∀ {s a m r}, numRtA M T F s a m = .ok r → IsRtA s ∧ moduleCnt M T F s a m = .ok r := fun {s a m r} h => by
    unfold numRtA rtNA at h
    split at h
    · rename_i hs; exact ⟨hs, h⟩
    · cases h
  refine ⟨fun s ps t a m r hs h => ?_, fun s v m r h => ?_, fun s m r h => ?_, fun s a m r h3 h => ?_⟩ <;>
    obtain ⟨hs' | ⟨A, hA, rfl⟩, h⟩ := key h
  · exact B.dir s ps t a m r hs (old hs' h)
  · obtain ⟨-, h1, h2⟩ := stub_below hT hN hR F hA h
    have e : t = .ptr := (arrCalls_stub A hA).2.2.2.2.1 _ hs
    exact ⟨h1, e ▸ h2⟩
  · exact B.ind s v m r (old hs' h)
  · exact (stub_below hT hN hR F hA h).2
  · exact B.args s m r (old hs' h)
  · have := (stub_below hT hN hR F hA h).1
    have := (arrCalls_stub A hA).1
    simp at *; omega
  · exact B.args3 s a m r h3 (old hs' h)
  · have := (stub_below hT hN hR F hA h).1
    have := (arrCalls_stub A hA).2.1
    omega

theorem numRtA_nla (F : Nat) : OracleNLA (numRtA M T F) := fun s a m r h hm => by
  unfold numRtA rtNA at h
  split at h
  · exact cntRuntime_nla (checkedRun_ok T) F (cntKernels M T) s a m r h hm
  · cases h

theorem rtNA_resp {c₁ c₂ : CallOracle} (h : RespW c₁ c₂) : RespO (rtNA c₁) (rtNA (guardOracle c₂)) := by
  intro s φ hφ a m₁ m₂ hm
  unfold rtNA
  split
  · rename_i hs
    show Ref _ (c₁ s a m₁) (Mpn.guardExt (c₂ s) a m₂)
    rw [guardExt_eq (hm.nla₂ hφ)]
    exact (h s).2 (isRtA_weak hs) φ hφ a m₁ m₂ hm
  · exact .fail

theorem rtCnt_rtNA {rt : CallOracle} (h : RtCnt cntRep rt) : RtCnt cntRep (rtNA rt) :=
  h.of_failOr fun s _ a m => by
    unfold rtNA
    split
    · exact .inr rfl
    · exact .inl ⟨none, rfl⟩

/-- **The number functions of a module and the stubs of its primitives on arrays**, from the contracts of the arithmetic kernels. A kernel on arrays
that does not meet its contract fails in this model (`arrK`), so no premise on it is needed here. -/
theorem linked_numRtA (hT : TOK T) (hN : NumHandlers M) (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (F : Nat) :
    LinkedRt M T lp (numRtA M T F) := by
  refine ⟨numRtA_below hT hN hR F, numRtA_nla F, rtNA (guardOracle (cntRuntime (checkedRun T) T F idealK)),
    .inl (rtNA_resp (cntRuntime_resp (cntKernels_runs hK) (cntKernels_arr M T) F)),
    rtCnt_rtNA (rtCnt_cntRuntime (checkedRun_ok T) hT.int hT.ptr F idealK_runs idealK_arrRuns), ?_⟩
  intro m e n hc
  unfold rtNA
  rw [ite_eq_left (.inl isRt_big)]
  exact okOrFail_guard.mpr fun _ => cntRuntime_freeOK (checkedRun_ok T) hT.ptr F idealK m e n hc

/-! ## The relation to `numRt` -/

/-- `numRt` fails, or it answers as `numRtA`. -/
theorem numRt_le (F : Nat) : OFLe (numRt M T F) (numRtA M T F) := fun s a m => by
  unfold numRt numRtA rtN rtNA
  by_cases h : IsRt s
  · rw [ite_eq_left h, ite_eq_left (.inl h)]; exact .inr rfl
  · rw [ite_eq_right h]; exact .inl rfl

/-- **Where the model with the stubs fails, the model without them fails.** So a conclusion with `numRtA` is stronger than the one with `numRt`. -/
theorem fail_of_numRtA {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {n F : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    (h : ∃ op, knotP (numRtA M T F) T fi fns n s a m = .fail op) : ∃ op, knotP (numRt M T F) T fi fns n s a m = .fail op := by
  rcases knotP_rt_mono (numRt_le F) fi fns n s a m with h1 | h1
  · exact ⟨_, h1⟩
  · rw [h1]; exact h

/-! ## The contracts of the kernels on arrays -/

/-- **The contracts of the kernels on arrays that the text names**: for each primitive of the table whose kernel has its name in `K`, the linked side `ext`
has a function there that meets `KernelSpec` at the signature `sigOf A` of the primitive, on words with allowed bits (`domOf A`): called with the buffer of
the result and the words of the other arguments it fails, or it writes the words of `A.f` there and changes no other byte. As in `KernelRuns`, a kernel
that always fails meets this: when it returns is not said here. -/
def ArrExt (ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))) (K : List ByteArray) : Prop :=
  ∀ A ∈ arrCalls, sym A.kernel ∈ K → ∃ g, ext (sym A.kernel) = some g ∧
    (Prim.Arr.sigOf A).KernelSpec A.kernel (Prim.Arr.domOf A) (Prim.Arr.funOf A) (guardOracle fun _ => g)

/-- A text that names no kernel on arrays asks nothing. -/
theorem arrExt_none {ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))} {K : List ByteArray}
    (h : ∀ A ∈ arrCalls, sym A.kernel ∉ K) : ArrExt ext K := fun A hA hK => absurd hK (h A hA)

/-- `KernelSpec` depends on the oracle at the kernel only. -/
theorem kernelSpec_congr {S : Prim.StubSig} {k : String} {dom : Prim.StubArgs S.args → Prop} {f : Prim.StubArgs S.args → S.res.repr.α}
    {E E' : CallOracle} (e : E (sym k) = E' (sym k)) (h : S.KernelSpec k dom f (guardOracle E)) : S.KernelSpec k dom f (guardOracle E') := by
  refine Prim.StubSig.kernelSpec_guard.mpr fun m hi hn dst x vs hd hp => ?_
  rw [← e]
  exact Prim.StubSig.kernelSpec_guard.mp h m hi hn dst x vs hd hp

/-- The contracts in a module that has all names. -/
theorem arrRuns_whole (hx : PureVeir.Proof.Used.arrB M = true) (h : ArrExt M.externals (arrKernels.map sym)) : ArrRuns (interpretSym M) := fun A hA => by
  have hk : A.kernel ∈ arrKernels := List.mem_map_of_mem hA
  obtain ⟨g, hg, hs⟩ := h A hA (List.mem_map_of_mem hk)
  refine kernelSpec_congr (E := fun _ => g) ?_ hs
  funext a m
  exact (interpretSym_eq_external _ (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hx _ hk)) hg a m).symm

/-- **The contracts in the whole module `M` over the externals of its part `M'`**, from those of the kernels that the part names. -/
theorem arrRuns_part {ctx' : WfIRContext OpCode} {M' : ModuleEnv ctx'} {K : List ByteArray} {k : Nat}
    (hu : PureVeir.Proof.Used.usedB K k M M' = true) (hx : PureVeir.Proof.Used.arrB M = true) (h : ArrExt M'.externals K) :
    ArrRuns (interpretSym (PureVeir.Proof.Used.wholeP K M M')) := by
  refine PureVeir.Proof.Used.whole_arr hu hx fun A hA => ?_
  have hk : A.kernel ∈ arrKernels := List.mem_map_of_mem hA
  by_cases hK : sym A.kernel ∈ K
  · obtain ⟨g, hg, hs⟩ := h A hA hK
    refine kernelSpec_congr (E := fun _ => g) ?_ hs
    funext a m
    have hn := (PureVeir.Proof.Used.fun_iff hu hK).mp (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hx _ hk))
    unfold PureVeir.Proof.Used.keptO
    rw [ite_eq_left hK]
    exact (interpretSym_eq_external _ hn hg a m).symm
  · refine kernelSpec_congr (E := PureVeir.Proof.Used.keptO List.nil fun _ _ _ => .fail none) ?_
      (PureVeir.Proof.Used.keptO_arr (K := List.nil) (by simp) _ A hA)
    unfold PureVeir.Proof.Used.keptO
    rw [ite_eq_right hK, ite_eq_right (by simp)]

/-- **The runtime over the module's own kernels**, those on arrays too, whatever they do. -/
noncomputable def numRtK (M : ModuleEnv vctx) (T : MTy → TypeAttr) (F : Nat) : CallOracle :=
  rtNA (cntRuntime (checkedRun T) T F (objK (moduleKernels M T)))

/-- **With the contracts of the kernels on arrays the stubs run over the module's own kernels**: `numRtA` has no failure for want of a contract. -/
theorem numRtA_eq (h : ArrRuns (interpretSym M)) : numRtA M T = numRtK M T := by
  funext F
  unfold numRtA numRtK moduleCnt
  rw [cntKernels_eq h]

end Middle.Inline.Big
