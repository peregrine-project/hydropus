import Hydropus.IO.ReturnsArr

/-!
# The stub of a primitive on arrays returns, within a fixed number of bytes

pure-veir states of the stub that it fails or returns the number (`Prim.Arr.stubFn_spec`), and prices every linked kernel at `2 ^ 64` bytes (`callB_kernels`),
which no memory has. Here: for runs that return, as `RcRet/Mul.lean` has them for the functions on numbers.

* `checkFn_ret`, `check_run`, `place_rule`, **`stubFn_ret`**: pure-veir's proofs of `NumStubProof.lean`, for runs that return, with credits.
* `arrCost A`: the bytes that the stub of `A` takes: the buffer of `res + 1` words, and the header of the number.
* **`limIA_stub`**: over the ideal kernels below `B` the stub returns the number in every memory that has these bytes below `lim ≤ B`.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

open Lean
open Veir Veir.Data PureVeir PureVeir.Impure
open PureVeir.Compiler hiding sigOf

namespace PureVeir.Proof.RcRet.Arr

open PureVeir.Proof PureVeir.Proof.Prim.Arr
open PureVeir.Proof.Prim (RegsArgs Keep rg Pf set_rg params StubArgs StubSig FlatAt flatAt_iff nats nats_length nats_limbs argWords)
open PureVeir.Proof.Mpn hiding FreshIn
open PureVeir.Proof.Mpn.Cnt
open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open PureVeir.Proof.RcLink (TOK)

variable {T : MTy → TypeAttr} {call : CallOracle} {lim : Nat}

/-- The contract of `pg_arr_check`, for runs that return. -/
def CheckRet (f : Ext) : Prop :=
  ∀ (m : MemoryState) (a v n acc : Nat) (mask : UInt64), HeapInv m → NLA m → a < 2 ^ 64 →
    NatObj cntRep m a v → 0 < n → n + 1 < 2 ^ 64 → acc < 2 ^ 64 →
    RcRet.OkOrFail (f #[argPtr a, argWord n, argWord (~~~mask).toNat, argWord acc] m) fun r =>
      r = (m, #[argWord (if arrOk n mask v then acc else 1)])

theorem checkFn_ret {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (F : Nat) :
    CheckRet (RcRet.runFuncCFG T call F checkFn) := by
  intro m a v n acc mask hinv hnla ha hv hn hn64 hacc
  obtain ⟨ls, hvw, rfl⟩ := Cnt.natObj_viewC hv
  replace hv := hvw
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hnm : (~~~mask).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hok := arrOk_view (mask := mask) hn hv
  generalize (~~~mask).toNat = nm at hnm hok ⊢
  refine RcRet.Safe.func (b := ckEntry) (rest := [ckObj, ckWords, hopBlock "start" "head" ([("n", .i 64)]), ckHead, ckTest,
    hopBlock "next" "head" ([("j", .i 64)]), ckYes, ckNo]) rfl rfl (P := fun r => r = (m, #[argWord (if arrOk n mask (lval ls) then acc else 1)])) ?_ F
  have b1 : blockOf checkFn.blocks "obj" = some ckObj := rfl
  have b2 : blockOf checkFn.blocks "words" = some ckWords := rfl
  have b3 : blockOf checkFn.blocks "head" = some ckHead := rfl
  have b4 : blockOf checkFn.blocks "test" = some ckTest := rfl
  have b5 : blockOf checkFn.blocks "yes" = some ckYes := rfl
  have b6 : blockOf checkFn.blocks "no" = some ckNo := rfl
  have hno : ∀ regs, ¬ arrOk n mask (lval ls) = true → RcRet.Enters T call checkFn.blocks
      (fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argWord (if arrOk n mask (lval ls) then acc else 1)]))
      regs (enter m) "no" ([]) := fun regs h => by
    simp only [RcRet.Enters, b6, ckNo]
    run_ops []
    refine RcRet.Safe.step ?_
    run_ops []
    rw [ite_eq_right h]
    exact .ok ⟨argWord 1, by run_ops [], return_self hnla _⟩
  refine RcRet.Safe.step ?_
  simp only [ckEntry, isObjOps]
  run_ops [even_test]
  refine .ok ⟨a % 2 = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => hno _ fun h =>
    h0 (hok.mp h).1.choose_spec.even⟩
  rcases id hv with ⟨x, -, rfl, -⟩ | ⟨d, ho, hN, -⟩
  · simp only [boxWord] at h0; omega
  have ho' := Cnt.cntObj_mono (extends_depth m (m.depth + 1)) ho
  have s1 := Cnt.cntObj_load_size hT ho'
  have s2 := Cnt.cntObj_load_digits hP ho'
  simp only [argWord, argPtr] at s1 s2
  have hl64 : ls.length < 2 ^ 64 := ho.size.1
  simp only [RcRet.Enters, b1, ckObj]
  run_ops [bindInto]
  refine RcRet.Safe.step ?_
  run_ops [gep_ptr a sizeOff ha, s1, Mpn.word_eq hl64 hn64]
  refine .ok ⟨ls.length = n + 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun h1 => hno _ fun h =>
    h1 (hok.mp h).2.1⟩
  simp only [RcRet.Enters, b2, ckWords]
  run_ops [bindInto]
  refine RcRet.Safe.step ?_
  have hnl : n < ls.length := by omega
  have stl := load_limb hT hinv' ho'.limbs.words hnl
  simp only [argWord] at stl
  run_ops [gep_ptr a digitsOff ha, s2, stl, Mpn.word_eq (hN.1 _ (List.getElem_mem hnl)) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨ls[n] = 1, inferInstance, by run_ops [argBit], fun ht => ?_, fun ht => hno _ fun h =>
    ht ((hok.mp h).2.2.1 hnl)⟩
  have hloop := RcRet.Safe.loop (T := T) (call := call) (bs := checkFn.blocks)
    (Q := fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argWord (if arrOk n mask (lval ls) then acc else 1)]))
    (ops := ckHead.ops.toList) (term := ckHead.term)
    (I := fun k regs m' => m' = enter m ∧ regs "d" = some (argPtr d) ∧ regs "k" = some (argWord k) ∧
      regs "z" = some (argWord 0) ∧ regs "o" = some (argWord 1) ∧ regs "nm" = some (argWord nm) ∧
      regs "acc" = some (argWord acc) ∧ k ≤ n ∧ ∀ i (h : i < ls.length), k ≤ i → i < n → ls[i] &&& nm = 0) ?_ ?_
  · refine RcRet.Enters.hop (t := "head") (args := [("n", .i 64)]) rfl ?_
    simp only [RcRet.Enters, b3, ckHead]
    run_ops [bindInto, Option.map_some]
    refine hloop n _ _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _, fun i _ h2 h3 => by omega⟩ <;> run_ops []
  · rintro regs m' ⟨rfl, r1, r2, r3, r4, r5, r6, -, hall⟩
    refine RcRet.Safe.step ?_
    simp only [ckHead]
    run_ops [r2, r3, Mpn.word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [RcRet.Enters, b5, ckYes]
    run_ops [bindInto]
    refine RcRet.Safe.step ?_
    run_ops []
    rw [ite_eq_left (hok.mpr ⟨⟨d, ho⟩, h1, fun _ => ht, fun i hi hin => hall i hi (Nat.zero_le _) hin⟩)]
    exact .ok ⟨argWord acc, by run_ops [r6], return_self hnla _⟩
  · rintro k ih regs m' ⟨rfl, r1, r2, r3, r4, r5, r6, hk, hall⟩
    have hkl : k < ls.length := by omega
    have hvk := hN.1 _ (List.getElem_mem hkl)
    refine RcRet.Safe.step ?_
    simp only [ckHead]
    run_ops [r2, r3, Mpn.word_eq (show k + 1 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨k + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega), fun _ => ?_⟩
    simp only [RcRet.Enters, b4, ckTest]
    run_ops [bindInto]
    refine RcRet.Safe.step ?_
    have hld := load_limb hT hinv' ho'.limbs.words hkl
    simp only [argWord] at hld
    run_ops [r1, r2, r3, r4, r5, Mpn.word_sub (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel, hld, word_land,
      Mpn.word_eq (show ls[k] &&& nm < 2 ^ 64 from Nat.lt_of_le_of_lt Nat.and_le_left hvk) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨ls[k] &&& nm = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => hno _ fun h' =>
      h ((hok.mp h').2.2.2 k hkl (by omega))⟩
    refine RcRet.Enters.hop (t := "head") (args := [("j", .i 64)]) rfl ?_
    simp only [RcRet.Enters, b3, ckHead]
    run_ops [bindInto, Option.map_some]
    refine ih _ _ ⟨rfl, by run_ops [r1], by run_ops [], by run_ops [r3], by run_ops [r4], by run_ops [r5],
      by run_ops [r6], by omega, fun i hi h2 h3 => ?_⟩
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · exact h
    · exact hall i hi h2 h3

/-- Evaluates operations on the registers `rg`: pure-veir's `run_rg`. -/
local macro "run_rg" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [ops_const, ops_binop, ops_icmp, ops_cast, ops_gep, ops_load, ops_store, execOps_nil, execOp,
    ptrOf_word, regInt_eq, intOfVal_some, set_rg, set_kv, argPtr, argWord, castSem, LLVM.IntPred.fromNat, Interp.bind_ok,
    Interp.pure_eq, constWord, constLit, reduceCtorEq, false_and, and_false, true_and, and_self, and_true,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ↓reduceIte, ↓reduceDIte,
    $ls,*])

/-- **The checks**: `c` stays if every argument passes, and is 1 else. -/
theorem check_run (hck : CheckRet (call (sym "pg_arr_check"))) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m)
    {os : List MOp} {R : Regs × MemoryState → Prop} : ∀ (as : List (Nat × UInt64)) (i : Nat)
    (xs : List (Pointer × Nat)) (regs : Regs) (c : Nat), xs.length = as.length →
    (∀ a ∈ as, 0 < a.1 ∧ a.1 + 1 < 2 ^ 64) → (∀ x ∈ xs, NatObj cntRep m x.1.address.toNat x.2) →
    RegsArgs regs i (linkArgs xs) → regs (rg .c i) = some (argWord c) → c < 2 ^ 64 →
    (∀ regs', Keep [.k, .m, .c] regs regs' → regs' (rg .c (i + as.length)) =
        some (argWord (if ((as.zip (xs.map (·.2))).all fun p => arrOk p.1.1 p.1.2 p.2) = true then c else 1)) →
      RcRet.OkOrFail (execOps T call os (regs', m)) R) →
    RcRet.OkOrFail (execOps T call (checkOps as i ++ os) (regs, m)) R
  | [], i, [], regs, c, _, _, _, _, hc, _, h => h regs (Keep.refl _ _) (by simpa using hc)
  | [], _, _ :: _, _, _, hl, _, _, _, _, _, _ => by simp at hl
  | _ :: _, _, [], _, _, hl, _, _, _, _, _, _ => by simp at hl
  | a :: as, i, x :: xs, regs, c, hl, has, hxs, hr, hc, hc64, h => by
    obtain ⟨ha1, ha2⟩ := has a (by simp)
    obtain ⟨hx1, hx2⟩ := hr
    have hx1 : regs (rg .x i) = some (argPtr x.1.address.toNat) := by rw [hx1, argPtr, ptrAt_toNat]
    simp only [checkOps, List.cons_append]
    run_rg []
    refine RcRet.okOrFail_call [argPtr x.1.address.toNat, argWord a.1, argWord (~~~a.2).toNat, argWord c]
      (by run_rg [hx1, hc]) (hck m _ x.2 a.1 c a.2 hinv hnla (UInt64.toNat_lt _) (hxs x (by simp)) ha1 ha2 hc64) ?_
    intro m' rs he
    cases he
    refine ⟨_, rfl, ?_⟩
    refine check_run hck hinv hnla as (i + 1) xs _ (if arrOk a.1 a.2 x.2 = true then c else 1) (by simpa using hl)
      (fun b hb => has b (by simp [hb])) (fun y hy => hxs y (by simp [hy])) (hx2.congr fun j _ => by run_rg [])
      (by run_rg []) (by split <;> omega) fun regs' hk h' => ?_
    refine h regs' (Keep.trans (((((Keep.refl _ regs).set (by simp) i _).set (by simp) i _).set (by simp) (i + 1) _)) hk) ?_
    rw [show i + (a :: as).length = i + 1 + as.length by simp; omega, h']
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    by_cases h1 : arrOk a.1 a.2 x.2 = true
    · simp only [h1, ite_true, true_and]
    · simp only [h1, ite_false, false_and, ite_self, Bool.false_eq_true]

/-- **The copy of the argument that the kernel updates.** -/
theorem place_rule (hC : RcRet.CallsC lim call) {A : ArrCall} (hA : okB A = true) {m m1 : MemoryState} (hinv : HeapInv m1)
    (hn : NLA m1) {rp : Nat} (hh : HeapHolds m1 rp (8 * A.res)) {x : StubArgs (argTys A.args)} {ds : List Nat}
    {regs : Regs} (hd : Digs m A.args x ds) (hr : RegsP regs 0 ds)
    (hm : ∀ d ls, LimbsAt m d ls → LimbsAt m1 d ls ∧ Apart d (8 * ls.length) rp (8 * A.res))
    (r1 : regs (rg .d 0) = some (argPtr rp)) {os : List MOp} {R : Regs × MemoryState → Prop}
    (h : ∀ m2 regs', Writes m1 m2 rp (8 * A.res) → FlatAt m2 rp ((sigOf A).preload x) →
      Keep [.n, .z, .u] regs regs' → RcRet.OkOrFail (execOps T call os (regs', m2)) R) :
    RcRet.OkOrFail (execOps T call (placeOps A ++ os) (regs, m1)) R := by
  cases hj : A.inPl with
  | none =>
    simp only [placeOps, hj, List.nil_append]
    refine h m1 regs (Writes.refl _ _ _) ?_ (Keep.refl _ _)
    simp only [StubSig.preload, sigOf, hj]
    intro k hk; simp at hk
  | some j =>
    obtain ⟨a, ha, hal⟩ := (okB_iff hA).2.2.2 j hj
    obtain ⟨d, h1, h2, h3⟩ := digs_get hd hr ha
    rw [Nat.zero_add] at h1
    obtain ⟨h4, h5⟩ := hm _ _ h2
    have hlen : (nats (argWords (argTys A.args) x j)).length = A.res := by rw [nats_length, h3, hal]
    rw [hlen] at h5
    simp only [placeOps, hj, List.cons_append, List.nil_append]
    run_rg []
    refine RcRet.okOrFail_call [argPtr rp, argPtr d, argWord A.res, argWord 0] (by run_rg [r1, h1])
      (RcRet.copy_rule hC.incr hinv hn hlen h4.words (LiveHolds.of_heapHolds hh) (by
        unfold Apart at h5; unfold BelowOrPast; omega)) ?_
    rintro m2 rs ⟨e, hw, hd2⟩
    refine ⟨_, e, h m2 _ hw ?_ ((((Keep.refl _ regs).set (by simp) 0 _).set (by simp) 1 _).set (by simp) 1 _)⟩
    simp only [StubSig.preload, sigOf, hj]
    have hh2 : HeapHolds m2 rp (8 * (argWords (argTys A.args) x j).length) := by
      rw [h3, hal]; exact hw.heapHolds hh
    exact (flatAt_iff hh2).mpr ⟨by simpa using hh2, hd2.2⟩

/-- **The bytes that the stub of `A` takes**: the buffer of `res + 1` words, and the object of the number. -/
def arrCost (A : ArrCall) : Nat := cell (8 * (A.res + 1)) + 48

/-- The kernel of `A` returns on good arguments in the memories of a run with `nextBase ≤ lim`, and writes the words of `A.f`. -/
def KernRet (lim : Nat) (A : ArrCall) (f : Ext) : Prop :=
  ∀ m dst x vs, HeapInv m → NLA m → m.nextBase ≤ lim → domOf A x → (sigOf A).KernelPre m dst x vs →
    RcRet.OkOrFail (f ((sigOf A).dstArg dst ++ vs).toArray m) fun r =>
      Writes m r.1 dst (8 * (sigOf A).res.len) ∧ ∃ u, r.2 = #[u] ∧ (sigOf A).res.Out r.1 dst (funOf A x) u

/-- **The stub returns the number** in every memory with its bytes below `lim`, for every signature with `okB`. -/
theorem stubFn_ret {sg : IntegerType.Signedness} (_hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (hC : RcRet.CallsC lim call)
    (hck : CheckRet (call (sym "pg_arr_check"))) {A : ArrCall} (hA : okB A = true)
    (hK : KernRet lim A (call (sym A.kernel))) (F c : Nat) (m : MemoryState) (xs : List (Pointer × Nat)) (hinv : HeapInv m) (hnla : NLA m)
    (hrm : RcRet.Room lim (arrCost A + c) m) (hl : xs.length = A.args.length) (hxs : ∀ x ∈ xs, NatObj cntRep m x.1.address.toNat x.2) :
    RcRet.OkOrFail (RcRet.runFuncCFG T call F (stubFn A) (linkArgs xs).toArray m) (RcRet.RetN lim c m (A.natF (xs.map (·.2)))) := by
  obtain ⟨hA1, hA2, hA3, -⟩ := okB_iff hA
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hnla' : NLA (enter m) := hnla.depth_succ
  have hxs' : ∀ x ∈ xs, NatObj cntRep (enter m) x.1.address.toNat x.2 := fun x hx =>
    (hxs x hx).mono (extends_depth m _)
  obtain ⟨regs, hb, hr⟩ := bind_params A.args 0 (linkArgs xs) (by simpa using hl)
  refine RcRet.Safe.func (fn := stubFn A) (b := stEntry A) (rest := [stGo A, stNo]) rfl hb (P := RcRet.RetN lim c m (A.natF (xs.map (·.2)))) ?_ F
  have b1 : blockOf (stubFn A).blocks "go" = some (stGo A) := rfl
  have b2 : blockOf (stubFn A).blocks "no" = some stNo := rfl
  refine RcRet.Safe.step ?_
  simp only [stEntry]
  run_rg []
  refine check_run hck hinv' hnla' A.args 0 xs _ 0 hl (fun a ha => by have := hA1 a ha; omega) hxs'
    (hr.congr fun j _ => by run_rg []) (by run_rg []) (by decide) fun regs1 hk1 hc1 => ?_
  rw [Nat.zero_add] at hc1
  have hok : ((A.args.zip (xs.map (·.2))).all fun p => arrOk p.1.1 p.1.2 p.2) = A.okArgs (xs.map (·.2)) := rfl
  rw [hok] at hc1
  run_rg [hc1, Mpn.word_eq (show (if A.okArgs (xs.map (·.2)) = true then 0 else 1) < 2 ^ 64 by split <;> decide)
    (show 0 < 2 ^ 64 by decide)]
  refine .ok ⟨A.okArgs (xs.map (·.2)) = true, inferInstance, ?_, fun h1 => ?_, fun h1 => ?_⟩
  · by_cases h1 : A.okArgs (xs.map (·.2)) = true <;> simp [h1, argBit] <;> rfl
  · -- the call of the kernel
    simp only [RcRet.Enters, b1, stGo]
    simp only [List.mapM_nil, Option.pure_def, bindInto]
    refine RcRet.Safe.step ?_
    have hr1 : RegsArgs regs1 0 (linkArgs xs) := by
      refine RegsArgs.congr (fun j _ => ?_) hr
      rw [hk1 .x j (by simp)]; run_rg []
    refine (?_ : ∀ R1 : Regs, RegsArgs R1 0 (linkArgs xs) → RcRet.OkOrFail (execOps T call (goOps A) (R1, enter m)) fun s =>
      RcRet.Exits T call (stubFn A).blocks (fun r => RcRet.RetN lim c m (A.natF (xs.map (·.2))) (r.2.popFrame m.depth, #[r.1])) s.1 s.2
        (.ret (rg .h 0, .ptr))) _ (hr1.congr fun j _ => by run_rg [])
    clear hc1 hk1 hr1 regs1
    intro regs1 hr1
    generalize hns : xs.map (·.2) = ns at *
    simp only [goOps]
    run_rg []
    refine RcRet.okOrFail_call [argWord (8 * (A.res + 1))] (by run_rg []) (by
      rw [hC.alloc]
      exact RcRet.alloc_ruleC (c := 48 + c) (RcRet.Own.refl hinv' (hrm.enter.sub (by unfold arrCost; omega))) hnla' (n := 8 * (A.res + 1)) (by omega)) ?_
    rintro m1 rs ⟨ho1, hn1, -, rp, rfl, -, hrp, hlt, hob, -, hfr⟩
    refine ⟨_, rfl, ?_⟩
    obtain ⟨regs2, ds, g1, g2, g3, g4⟩ := dig_run (call := call) hP ho1.ext A.args 0 xs
      ((regs1.set (rg .s 0) (argWord (8 * (A.res + 1)))).set (rg .d 0) (argPtr rp)) hl (fun a ha => (hA1 a ha).1) hxs'
      (hr1.congr fun j _ => by run_rg []) (by rw [hns, hok]; exact h1)
    rw [hns] at g4
    have g1 := g1
    simp only [argWord] at g1
    rw [g1]
    have hh1 := objAt_holds hob
    have hap : ∀ d ls, LimbsAt (enter m) d ls → Apart d (8 * ls.length) rp (8 * A.res) := fun d ls h => by
      have := hfr.apart (LiveHolds.of_heapHolds h.1)
      unfold Apart at this ⊢; omega
    refine place_rule hC hA ho1.heap hn1 (hh1.sub (Nat.le_refl _) (by omega)) g4 g3
      (fun d ls h => ⟨h.mono ho1.ext, hap d ls h⟩) (by rw [g2 .d 0 (by simp)]; run_rg []) ?_
    intro m2 regs3 w2 hpre hk3
    have hi2 := w2.heapInv ho1.heap
    have hn2 := w2.nla hn1
    have r2 : regs3 (rg .d 0) = some (argPtr rp) := by
      rw [hk3 .d 0 (by simp), g2 .d 0 (by simp)]; run_rg []
    have hrP : RegsP regs3 0 ds := g3.congr fun j _ => hk3 .p j (by simp)
    obtain ⟨vs, k1, k2⟩ := kernel_args (m2 := m2) (dst := rp) (len := 8 * A.res) (sigOf A).sel (fun d ls h =>
      ⟨w2.limbsAt (h.mono ho1.ext) (hap d ls h), hap d ls h⟩) A.args 0 _ ds g4 hrP
    have hjoin : (sigOf A).mode ≠ .join := by simp only [sigOf]; cases A.inPl <;> simp
    have hsplit : (sigOf A).mode.split = false := by simp only [sigOf]; cases A.inPl <;> rfl
    have hops : (sigOf A).operands.mapM (fun a => regs3 a.1) = some ((sigOf A).dstArg rp ++ vs) := by
      have e : (sigOf A).operands = (rg .d 0, MTy.ptr) :: Prim.kernelArgs (sigOf A).sel (argTys A.args) 0 := by
        unfold StubSig.operands
        rw [ite_eq_right hjoin]; rfl
      rw [e]
      simp only [List.mapM_cons, r2, k1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rfl
    have hin : (sigOf A).inputs (mkArgs A.args ns) = Prim.selIns (sigOf A).sel (argTys A.args) 0 (mkArgs A.args ns) := by
      unfold StubSig.inputs
      rw [ite_eq_right hjoin]; rfl
    have hKP : (sigOf A).KernelPre m2 rp (mkArgs A.args ns) vs :=
      ⟨fun _ => w2.heapHolds (show HeapHolds m1 rp (8 * A.res) from hh1.sub (Nat.le_refl _) (by omega)), by rw [hin]; exact k2, hpre,
        fun ha => StubSig.kSep_apart hsplit ha _ _⟩
    have hns' : ns.length = A.args.length := by rw [← hns, List.length_map]; exact hl
    refine RcRet.okOrFail_call _ hops (hK m2 rp (mkArgs A.args ns) vs hi2 hn2 (ho1.room.writes w2).next (allowed_mk _ _ hns' h1) hKP) ?_
    rintro m3 rs ⟨w3, u, hu, hout⟩
    refine ⟨u, hu, ?_⟩
    have w3 : Writes m2 m3 rp (8 * A.res) := w3
    have hh3 := w3.heapHolds (w2.heapHolds hh1)
    have hout : FlatAt m3 rp (A.f (listsOf A.args (mkArgs A.args ns))).toList := hout
    generalize hys : A.f (listsOf A.args (mkArgs A.args ns)) = ys at hout
    have hyl : ys.toList.length = A.res := Vector.length_toList
    have hlim : LimbsAt m3 rp (nats ys.toList) :=
      (flatAt_iff (hh3.sub (Nat.le_refl _) (by rw [hyl]; omega))).mp hout
    obtain ⟨m4, st, w4, d4⟩ := store_limb (w := 1) (w3.heapInv hi2)
      (LiveHolds.of_heapHolds (hh3.sub (a' := rp + 8 * A.res) (n' := 8) (by omega) (by omega))) (by decide)
    simp only [argWord] at st
    run_rg [r2, gep_ptr rp (8 * A.res) (show rp < 2 ^ 64 by omega), st]
    have ho4 : RcRet.Own lim (48 + c) (enter m) m4 ([(enter m).objects.size]) :=
      ((ho1.writes w2 (hfr.sub (Nat.le_refl _) (by omega)) hinv').writes w3 (hfr.sub (Nat.le_refl _) (by omega))
        hinv').writes w4 (hfr.sub (by omega) (by omega)) hinv'
    refine RcRet.nat_retC hC.nat hinv hnla ho4 (w4.nla (w3.nla hn2)) (j := m.objects.size) (s := 8 * (A.res + 1))
      (n := A.res + 1) (ls := nats ys.toList ++ [1]) (Nat.le_refl _)
      (objAt_congr (objAt_congr (objAt_congr hob w2.objects) w3.objects) w4.objects) (by omega) (Nat.le_refl _)
      (limbs_append.mpr ⟨nats_limbs _, limbs_cons.mpr ⟨by decide, Limbs.nil⟩⟩) ?_ (by simp) hrp ?_ (by simp)
      (fun _ h => h) (by run_rg [r2]) (by run_rg [])
    · refine WordBytes.append (w4.limbsAt hlim (by simp)).2.2 ?_
      rw [nats_length, hyl]; exact d4.2.2
    · rw [lval_pack, ArrCall.natF, ite_eq_left h1, ← hys, listsOf_mk _ _ hns']; rfl
  · -- an argument is not an array: the result is 0
    simp only [RcRet.Enters, b2, stNo]
    simp only [List.mapM_nil, Option.pure_def, bindInto]
    refine RcRet.Safe.step ?_
    run_rg []
    refine .ok ⟨argPtr (boxWord 0), by run_rg [boxWord], ?_⟩
    show RcRet.RetN lim c m _ ((enter m).popFrame m.depth, #[argPtr (boxWord 0)])
    rw [return_self hnla]
    exact RcRet.retN_box (RcRet.Own.refl hinv (hrm.sub (by omega))) (by decide) (by rw [ArrCall.natF, ite_eq_right h1])

/-! ## Over the ideal kernels -/

open PureVeir.Proof.Loop PureVeir.Proof.Loop.Conv
open PureVeir.Proof.RcNumR
open PureVeir.Proof.RcMain (fueled)
open Hydropus.IO
open Middle.Inline.Big (arrCalls_stub stub_mem)

variable {B : Nat}

/-- The ideal kernels on arrays return below `B`. -/
theorem kernRet_ideal (hB : lim ≤ B) {A : ArrCall} (hA : A ∈ arrCalls) : KernRet lim A (rtLimA T B (sym A.kernel)) := by
  intro m dst x vs hinv hnla hnb hd hp
  have hk : A.kernel ∈ arrKernels := List.mem_map_of_mem hA
  have e : rtLimA T B (sym A.kernel) (((sigOf A).dstArg dst ++ vs).toArray) m = idealKA B (sym A.kernel) (((sigOf A).dstArg dst ++ vs).toArray) m :=
    limC_const (cntRuntime_fle _) fun N => by
      dsimp only
      rw [cntRuntime_base _ _ (List.mem_append_right _ (List.mem_append_right _ hk))]
      unfold baseOracleC
      rw [ite_eq_right (sym_ne ((show ∀ k ∈ arrKernels, k ≠ "pg_free" by decide) _ hk)), ite_eq_left (List.mem_map_of_mem hk)]
  rw [e, idealKA_eq (Nat.le_trans hnb hB)]
  have h : ArrP A ((sigOf A).dstArg dst ++ vs).toArray m ∧ ∃ r, Prim.Sat.Good (sigOf A)
      (domOf A) (funOf A) ((sigOf A).dstArg dst ++ vs).toArray m r :=
    ⟨⟨hinv, dst, x, vs, hd, hp, rfl⟩, Prim.Sat.good_ex (sigOf_ok A hA) _ hinv hp⟩
  refine ⟨h.2.choose, ?_, h.2.choose_spec dst x vs hd hp rfl⟩
  rw [idealK_arr hA]; unfold idealA; rw [dite_eq_left h]

theorem checkFn_mem : checkFn ∈ cntFns := by simp [cntFns, limbFnsC]

/-- **The stub over the ideal run-time functions below `B` returns the number**, in every memory with its bytes below `lim ≤ B`. -/
theorem rtLimA_stub (hT : TOK T) (hB : lim ≤ B) {A : ArrCall} (hA : A ∈ arrCalls) (c : Nat) (m : MemoryState) (xs : List (Pointer × Nat))
    (hinv : HeapInv m) (hnla : NLA m) (hrm : RcRet.Room lim (arrCost A + c) m) (hl : xs.length = A.args.length)
    (hxs : ∀ x ∈ xs, NatObj cntRep m x.1.address.toNat x.2) :
    RcRet.OkOrFail (rtLimA T B (sym A.sym) (linkArgs xs).toArray m) (RcRet.RetN lim c m (A.natF (xs.map (·.2)))) := by
  obtain ⟨sg, h64⟩ := hT.int 64
  obtain ⟨pa, hP⟩ := hT.ptr
  have hS := rtLimA_self (T := T) hB
  have hck : CheckRet (rtLimA T B (sym "pg_arr_check")) := fun m a v n acc mask g1 g2 g3 g4 g5 g6 g7 =>
    hS.pass checkFn checkFn_mem _ _ _ ⟨RcRet.tokP hT _, RcRet.tokI hT _ _, RcRet.tokI hT _ _, RcRet.tokI hT _ _, trivial⟩
      (fun _ e => by cases e; exact RcRet.res_w hT rfl) (checkFn_ret h64 hP 0 m a v n acc mask g1 g2 g3 g4 g5 g6 g7)
  refine hS.pass (stubFn A) (stub_mem hA) _ _ _ ?_ (fun _ => RcRet.retN_res hT)
    (stubFn_ret h64 hP (RcRet.lowCalls_self hT hS).div.mul.limb hck (arrCalls_ok A hA) (kernRet_ideal hB hA) 0 c m xs hinv hnla hrm hl hxs)
  show RcLink.ConfL T (A.args.map fun _ => .ptr) (linkArgs xs)
  have : ∀ (as : List (Nat × UInt64)) (xs : List (Pointer × Nat)), xs.length = as.length → RcLink.ConfL T (as.map fun _ => MTy.ptr) (linkArgs xs) := by
    intro as
    induction as with
    | nil => intro xs h; obtain rfl := List.length_eq_zero_iff.1 h; trivial
    | cons a as ih =>
      intro xs h
      cases xs with
      | nil => simp at h
      | cons x xs => exact ⟨RcRet.tokP hT _, ih xs (by simpa using h)⟩
  exact this _ _ hl

/-- The same through the limit of the knot, for a program that has no function with the name of the stub. -/
theorem limIA_stub {t : List (ByteArray × MFunc)} (hT : TOK T) (hB : lim ≤ B) {A : ArrCall} (hA : A ∈ arrCalls)
    (hf : ∀ N, (fueled N t).find? (fun q => q.1 == sym A.sym) = none) (c : Nat) (m : MemoryState) (xs : List (Pointer × Nat))
    (hinv : HeapInv m) (hnla : NLA m) (hrm : RcRet.Room lim (arrCost A + c) m) (hl : xs.length = A.args.length)
    (hxs : ∀ x ∈ xs, NatObj cntRep m x.1.address.toNat x.2) :
    RcRet.OkOrFail (limIA T B t (sym A.sym) (linkArgs xs).toArray m) (RcRet.RetN lim c m (A.natF (xs.map (·.2)))) := by
  rw [limIA_rt B ((show ∀ A ∈ arrCalls, A.sym ≠ "pg_inc" ∧ A.sym ≠ "pg_dec" ∧ A.sym ≠ "pg_free" ∧ A.sym ≠ "pg_alloc" by decide +kernel) A hA)
    (.inr ⟨A, hA, rfl⟩) hf]
  exact rtLimA_stub hT hB hA c m xs hinv hnla hrm hl hxs

end PureVeir.Proof.RcRet.Arr
