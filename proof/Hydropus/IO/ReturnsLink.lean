import Hydropus.IO.ReturnsArr
import Hydropus.IO.ArrContract
import Middle.Inline.Big.ArrLink
import PureVeir.Link.Link
import PureVeir.Link.Check

/-!
# The linked code of a kernel on arrays returns

`ArrReturns M B` is the premise of `drive_returns` on the kernels on arrays. Here it follows from what a verified compiler proves of machine code: the code meets its
contract (`Meets`), and the calls of the linked function are runs of this code (`Linked`).

* `lt_nextBase`: the objects of a memory end below its first free address.
* `callRoom_of_base`: there is room for a call, if the stack and the code are above the addresses of the memory.
* `pre_of_kernel`: where the block step of SHA-256 is called with good arguments, the precondition of its contract holds.
* **`arrReturns_of_linked`**: `ArrReturns` for the block step of SHA-256, the one kernel of the table.
* `goodArr`: a link whose kernels return, as an instance: the premises on the kernels can hold together (`goodArr_ext`, `goodArr_returns`, `goodArr_eval`).
-/

set_option autoImplicit false
set_option linter.concreteInstances false

open Veir Veir.Data PureVeir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.Loop PureVeir.Proof.Loop.Conv
open PureVeir.Proof.RcNumR
open PureVeir.Link (Isa Meets OraclePre CallRoom OracleReturns OracleMeets Contract sha256C blockC Word Apart)
open PureVeir.Proof.Mpn.Cnt (arrKernels ArrRuns)
open PureVeir.Proof.Mpn (kernelNames kernelOracle KernelRuns)
open PureVeir.Proof.RcEval (EvalKernels)
open Middle.Inline.Big (NumLink ArrExt LinkedFn)
open Middle.RouteRR.RcM (VBuilt)

namespace Hydropus.IO

/-! ## Room for a call -/

/-- **Every object of a memory ends below its first free address.** -/
theorem lt_nextBase {m : MemoryState} {o : MemoryObject} (h : o ∈ m.objects) : o.base.toNat + o.size < m.nextBase := by
  have key : ∀ (l : List MemoryObject) (p : Nat), p ≤ l.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) p ∧
      ∀ o ∈ l, o.base.toNat + o.size + 1 ≤ l.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) p := by
    intro l
    induction l with
    | nil => exact fun p => ⟨Nat.le_refl _, fun o h => by cases h⟩
    | cons a l ih =>
      intro p
      obtain ⟨h1, h2⟩ := ih (max p (a.base.toNat + a.size + 1))
      refine ⟨by simp only [List.foldl_cons]; omega, fun o ho => ?_⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · simp only [List.foldl_cons]; omega
      · exact h2 o ho
  have h1 := (key m.objects.toList MemoryState.arenaSize.toNat).2 o (Array.mem_toList_iff.2 h)
  have hA : MemoryState.objectAlignment.toNat = 16 := by decide
  rw [Array.foldl_toList] at h1
  simp only [MemoryState.nextBase, hA]
  omega

/-- **There is room for a call** in a memory whose addresses end below `B`, if the stack of the call and the code and its constants are above `B`. -/
theorem callRoom_of_base {I : Isa} {k : I.Code} {c : Contract} {sp B : Nat} {m : MemoryState} (hm : m.nextBase ≤ B) (hf : I.Fits k c sp)
    (hs : B + (c.stack + I.link) ≤ sp) (hx : ∀ q ∈ I.fixed k, B ≤ q.1) : CallRoom I k c sp m := by
  refine ⟨hf, fun o ho _ => .inl ?_, fun o ho _ _ q hq => .inl ?_⟩
  · have := lt_nextBase ho
    simp only [Isa.stack]; omega
  · have := lt_nextBase ho
    have := hx q hq
    omega

/-! ## The block step of SHA-256 -/

/-- **Where the block step is called with good arguments, the precondition of its contract holds**: what follows from the one (`h`) follows from the other. The
precondition is not stated again: pure-veir's `blockSpec_of_meets` is used at a function that is undefined where `Q` does not hold, which no contract allows. -/
theorem pre_of_kernel {stack : Nat} {F : List Word → List Word → List Word} {Q : Array RuntimeValue → MemoryState → Prop}
    (h : ∀ m l b, OraclePre (sha256C stack F) m l b → Q ((sha256C stack F).vals l) m) {m : MemoryState} {dst : Nat}
    {x : Prim.StubArgs (Prim.Arr.sigOf shaCall).args} {vs : List RuntimeValue} (hi : HeapInv m) (hd : Prim.Arr.domOf shaCall x)
    (hp : (Prim.Arr.sigOf shaCall).KernelPre m dst x vs) : Q ((Prim.Arr.sigOf shaCall).dstArg dst ++ vs).toArray m := by
  classical
  let E : LinkedFn := fun a m => if Q a m then .fail none else .ub none
  have hE : OracleMeets E (sha256C stack fun _ _ => Link.ofU (Vector.replicate 8 (0 : UInt64)).toList) := fun m l b hp =>
    .inl ⟨none, ite_eq_left (h m l b ⟨hp.inv, hp.len, hp.live, ⟨hp.pairs.fits, hp.pairs.pairs⟩, hp.before, hp.dom⟩)⟩
  have hS := Link.sha256Spec_of_meets (nm := `Words) (nd := `Words) («rc» := true) (s := shaCall.kernel) (E := fun _ => E)
    (f := fun _ _ => Vector.replicate 8 0) (fun _ _ _ _ => rfl) hE
  by_contra hQ
  have hu : E ((Prim.Arr.sigOf shaCall).dstArg dst ++ vs).toArray m = .ub none := ite_eq_right hQ
  rcases hS m hi dst x vs ⟨fun w hw => Middle.Inline.Big.lt_of_mask (hd.1 w hw), fun w hw => Middle.Inline.Big.lt_of_mask (hd.2.1 w hw)⟩ hp with
    ⟨op, e⟩ | ⟨r, e, -⟩
  · cases hu.symm.trans e
  · cases hu.symm.trans e

/-- In a module that has all names, a call of the symbol of the block step is a call of the linked function. -/
theorem sym_kernel {q : VBuilt} (hg : Middle.Inline.Big.linkedB q = true) {L : NumLink} {g : LinkedFn} (hx : L.ext (sym shaCall.kernel) = some g) :
    interpretSym (q.M L.rt) (sym shaCall.kernel) = g := by
  have h : (q.M L.rt).functions[sym shaCall.kernel]? = none :=
    Option.isNone_iff_eq_none.1 (List.all_eq_true.1 (Middle.Inline.Big.linkedB_arr hg) _ (List.mem_map_of_mem List.mem_cons_self))
  funext a m
  exact interpretSym_eq_external _ h hx a m

section
variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {B : Nat}

/-- **The linked code of the block step returns one word**, in memories whose addresses end below `B`. `I` is a machine and `k` its code for the symbol of the
kernel. `hM`: the code meets the contract. `L`: the calls of `g` are runs of `k`, with the stack pointer `sp m` at a call in the memory `m`. The stack of the call and the
code with its constants are above `B` (`hs`, `hx`), and the stack pointer is as the convention of the machine asks (`hf`). -/
theorem arrReturns_of_linked {stack : Nat} {F : List Word → List Word → List Word} {I : Isa} {k : I.Code} {sp : MemoryState → Nat} {g : LinkedFn}
    (hM : Meets I k (sha256C stack F)) (L : Link.Linked I k (sha256C stack F) sp g) (hg : interpretSym M (sym shaCall.kernel) = g)
    (hf : ∀ m : MemoryState, m.nextBase ≤ B → I.Fits k (sha256C stack F) (sp m))
    (hs : ∀ m : MemoryState, m.nextBase ≤ B → B + (stack + I.link) ≤ sp m) (hx : ∀ q ∈ I.fixed k, B ≤ q.1) : ArrReturns M B := by
  intro A hA m dst x vs hi _ hb hd hp
  obtain rfl : A = shaCall := by simpa [arrCalls] using hA
  rw [hg]
  refine pre_of_kernel (stack := stack) (F := F) (Q := fun a m => m.nextBase ≤ B → ∃ m' y, g a m = .ok (m', #[.int 64 y])) (fun m l b hp hb => ?_) hi hd hp hb
  obtain ⟨⟨m', rs⟩, e⟩ := (Link.link_holds I k _ sp g L hM).2.1 m l b hp (callRoom_of_base hb (hf m hb) (hs m hb) hx)
  obtain ⟨-, s', -, -, e'⟩ := L.call m l _ hp.len e
  cases e'
  exact ⟨m', _, e⟩
end

/-! ## An instance: the premises on the kernels can hold together -/

open Classical in
/-- Kernels that return on all good arguments: pure-veir's for numbers, and for each primitive on arrays the function that writes what the contract says and
returns the word 0. -/
noncomputable def goodK : CallOracle := fun s a m =>
  if s ∈ arrKernels.map sym then idealK s a m >>= fun r => .ok (r.1, #[Mpn.argWord 0]) else kernelOracle s a m

theorem goodK_num {n : String} (h : n ∈ kernelNames) : goodK (sym n) = kernelOracle (sym n) := by
  funext a m
  exact ite_eq_right (Mpn.Cnt.not_arr ((show ∀ n ∈ kernelNames, n ∉ arrKernels by decide) n h))

/-- **The link with these kernels.** -/
noncomputable def goodArr : NumLink := linkOf goodK (Middle.Inline.Big.kernelRuns_congr goodLink.runs fun _ h => goodK_num h)

theorem goodArr_sym : goodArr.ext (sym shaCall.kernel) = some (goodK (sym shaCall.kernel)) := by
  unfold goodArr linkOf extOf
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

/-- On good arguments the block step returns the word 0 and the new state is in place. -/
theorem goodK_run {m : MemoryState} {dst : Nat} {x : Prim.StubArgs (Prim.Arr.sigOf shaCall).args} {vs : List RuntimeValue} (hi : HeapInv m) (hn : NLA m)
    (hd : Prim.Arr.domOf shaCall x) (hp : (Prim.Arr.sigOf shaCall).KernelPre m dst x vs) :
    ∃ m', goodK (sym shaCall.kernel) ((Prim.Arr.sigOf shaCall).dstArg dst ++ vs).toArray m = .ok (m', #[Mpn.argWord 0]) ∧
      Mpn.Writes m m' dst (8 * (Prim.Arr.sigOf shaCall).res.len) ∧
      (Prim.Arr.sigOf shaCall).res.Out m' dst (Prim.Arr.funOf shaCall x) (Mpn.argWord 0) := by
  have hA : shaCall ∈ arrCalls := List.mem_cons_self
  have hs : sym shaCall.kernel ∈ arrKernels.map sym := List.mem_map_of_mem (List.mem_map_of_mem hA)
  rcases Prim.StubSig.kernelSpec_guard.mp (idealK_arrRuns shaCall hA) m hi hn dst x vs hd hp with ⟨op, e⟩ | ⟨r, e, hw, u, -, ho⟩
  · rw [idealK_arr hA] at e
    unfold idealA at e
    split at e <;> cases e
  · refine ⟨r.1, ?_, hw, ho⟩
    unfold goodK
    rw [ite_eq_left hs, e]
    rfl

/-- **The contract of the block step holds in this link.** -/
theorem goodArr_ext (K : List ByteArray) : ArrExt goodArr.ext K := fun A hA _ => by
  obtain rfl : A = shaCall := by simpa [arrCalls] using hA
  refine ⟨_, goodArr_sym, Prim.StubSig.kernelSpec_guard.mpr fun m hi hn dst x vs hd hp => ?_⟩
  obtain ⟨m', e, hw, ho⟩ := goodK_run hi hn hd hp
  exact .inr ⟨_, e, hw, _, rfl, ho⟩

/-- **The kernel of the block step returns in this link**, below every address. -/
theorem goodArr_returns {q : VBuilt} (hg : Middle.Inline.Big.linkedB q = true) (B : Nat) : ArrReturns (q.M goodArr.rt) B := by
  intro A hA m dst x vs hi hn _ hd hp
  obtain rfl : A = shaCall := by simpa [arrCalls] using hA
  obtain ⟨m', e, -⟩ := goodK_run hi hn hd hp
  refine ⟨m', .val (BitVec.ofNat 64 0), ?_⟩
  rw [sym_kernel hg goodArr_sym]
  exact e

/-- **The kernels for numbers return** below every address, in each link that has pure-veir's kernels for numbers. -/
theorem eval_of_kernels {q : VBuilt} (hg : Middle.Inline.Big.linkedB q = true) {L : NumLink} (hL : ∀ n ∈ kernelNames, L.kernels (sym n) = kernelOracle (sym n))
    (B : Nat) : EvalKernels (q.M L.rt) B := by
  have e : ∀ n ∈ kernelNames, interpretSym (q.M L.rt) (sym n) = kernelOracle (sym n) := fun n hn => funext fun a => funext fun m =>
    (interpretSym_eq_external _ (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg n (by simp [hn]))) (L.linked n hn) a m).trans
      (congrFun (congrFun (hL n hn) a) m)
  have K := Used.kernelOracle_ret B
  exact {
    runs := Middle.Inline.Big.kernelRuns_congr K.runs e
    add := by rw [e _ (by decide)]; exact K.add
    sub := by rw [e _ (by decide)]; exact K.sub
    mul := by rw [e _ (by decide)]; exact K.mul
    shift := by rw [e _ (by decide)]; exact K.shift
    bit := fun o => by rw [e _ (by cases o <;> decide)]; exact K.bit o }

theorem goodArr_eval {q : VBuilt} (hg : Middle.Inline.Big.linkedB q = true) (B : Nat) : EvalKernels (q.M goodArr.rt) B :=
  eval_of_kernels hg (fun _ h => goodK_num h) B

/-- The function `g` at the symbol of the block step, and pure-veir's kernels for numbers. -/
noncomputable def codeK (g : LinkedFn) : CallOracle := fun s => if s = sym shaCall.kernel then g else kernelOracle s

theorem codeK_num (g : LinkedFn) {n : String} (h : n ∈ kernelNames) : codeK g (sym n) = kernelOracle (sym n) :=
  ite_eq_right ((show ∀ n ∈ kernelNames, sym n ≠ sym shaCall.kernel by decide) n h)

/-- **The link with `g` as the block step**, for linked code. -/
noncomputable def codeLink (g : LinkedFn) : NumLink := linkOf (codeK g) (Middle.Inline.Big.kernelRuns_congr goodLink.runs fun _ h => codeK_num g h)

theorem codeLink_sym (g : LinkedFn) : (codeLink g).ext (sym shaCall.kernel) = some g := by
  unfold codeLink linkOf extOf codeK
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

/-- **The places of the stack and of the code can be chosen**: `B = 2^40`, the stack pointer `2^47` at each call, the code at `2^48`, for a machine as x86-64, where the
call writes at most 16 bytes below the stack pointer, two arguments are in registers, and a stack pointer `2^47` is aligned. `n`: the number of bytes of the code. -/
theorem places {I : Isa} {k : I.Code} {F : List Word → List Word → List Word} {n : Nat} (hok : I.spOk (2 ^ 47)) (hl : I.link ≤ 16) (ho : I.opnds 2 = 0)
    (hk : I.fixed k = List.cons (2 ^ 48, n) List.nil) (hn : n ≤ 2 ^ 48) :
    I.Fits k (sha256C 16384 F) (2 ^ 47) ∧ 2 ^ 40 + (16384 + I.link) ≤ 2 ^ 47 ∧ ∀ q ∈ I.fixed k, 2 ^ 40 ≤ q.1 := by
  have h1 : (sha256C 16384 F).stack = 16384 := rfl
  have h2 : (sha256C 16384 F).args.length = 2 := rfl
  refine ⟨⟨hok, by decide, by omega, by rw [h2, ho]; decide, fun q hq => ?_⟩, by omega, fun q hq => ?_⟩
  · rw [hk] at hq
    obtain rfl := List.mem_singleton.1 hq
    refine ⟨by dsimp only; omega, .inr ?_⟩
    simp only [Isa.stack, h1, h2, ho]; omega
  · rw [hk] at hq
    obtain rfl := List.mem_singleton.1 hq
    exact (show 2 ^ 40 ≤ 2 ^ 48 by decide)

end Hydropus.IO
