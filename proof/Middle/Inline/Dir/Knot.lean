import Middle.Inline.Dir.Spec

/-!
# The run of a checked counted program with calls of closures on registers

The theorems of `RcReuse/{KnotB,CheckR,RunR}.lean` for the table `tableRD pd` of `DirApply/KnotR.lean`: `tableR` with the
companions `cloD pd` and `applyDir pd applyRCLit`, for any `pd` with `k ≤ pd k`. The premises are those of the theorems for `tableR`.

* `applySpecC_knotD`: `ApplySpecC` at every level of the knot;
* `callSpecCB_of_checkD`: `callSpecCB_of_checkR` for `tableRD pd`;
* `rcMainD_num_freed`, `rcMainD_num_freed_emit`: `rcMainR_num_freed`, `rcMainR_num_freed_emit` for `tableRD pd`.
-/

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof.Ren
open PureVeir.Proof.Dir (cloD)
open PureVeir.Proof.RcMain.Live.Bor (Dom.params)
open PureVeir.Proof.RcMain.Free.Reu (tableRD tableRD_fst)

variable {T : MTy → TypeAttr} {pd : Nat → Nat}

/-- **`ApplySpecC` at level `n` of the knot**, with calls on registers, from the declarations at the levels below. -/
theorem applySpecC_knotD [LiveB] [OvfRt] {gs : List Name} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {R : RtCtx} {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (Cs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop)
    (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hCs : ∀ g ∈ Cs, g ∈ gs) (hCfl : ∀ g ∈ Cs, fl g = List.replicate (ar g) true) (hpd : ∀ k, k ≤ pd k)
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyDir pd applyRCLit))
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) =
      some (s', Fw, cloD pd (mangle (nameStr g)) (ar g)))
    (hpos : ∀ g ∈ Cs, 0 < ar g)
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) (n : Nat)
    (hP : ∀ m < n, ∀ g ∈ gs, CallSpecCB R Pg (knotRC T fi fns m) g (fl g) (Bf g) (Pre g)) :
    ApplySpecC R Pg (knotRC T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  by_cases hC0 : Cs = []
  · exact ApplySpecC.of_local fun vc vx ⟨g, hg, _⟩ => by rw [hC0] at hg; cases hg
  obtain ⟨s, F, hfa⟩ := hfa hC0
  cases n with
  | zero => exact applySpecC_of_fail fun a m => ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 a m⟩
  | succ n =>
    obtain ⟨hi, hde, hfr, hall⟩ := knotRC_rt T fi fns n
    refine applySpecC_dirProg hT8 hT hT16 hTp fi hi hde hfr hall (F := F)
      (fun a m => ?_) har hPar hbig hpd fun g hg => ?_
    · show rcLim T fi [] _ (sym "pg_apply_1") a m = _
      rw [rcLim_other hs1 hs2 hs3 hs4]
      simp only [hfa]
    obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
    unfold CloSpecD
    cases n with
    | zero =>
      split
      · exact ⟨fun _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, knotRC_zero_fn h1 h2 h3 h4 _ m⟩⟩
      · exact cloSpecNC_knot_zero h1 h2 h3 h4
    | succ k =>
      obtain ⟨s', Fw, hfw⟩ := hclo g hg
      have hc : CallSpecC R Pg (knotRC T fi fns k) g (ar g) (Bf g) (Pre g) :=
        CallSpecCB.toC (by rw [← hCfl g hg]; exact hP k (by omega) g (hCs g hg))
      unfold cloD at hfw
      split
      · rename_i hd
        rw [ite_eq_left hd] at hfw
        refine cloSpecDC_of_callSpecC (T := T) (Fw := Fw) (fun a m => ?_) hc
        show rcLim T fi [] _ (R.cloSym g) a m = _
        rw [rcLim_other h1 h2 h3 h4]
        simp only [hfw]
      · rename_i hd
        rw [ite_eq_right hd] at hfw
        exact cloSpecNC_knot_succ hTp (hpos g hg) hfw h1 h2 h3 h4 hc

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}

/-- **`CallSpecCB` for every declaration of a checked program with reuse, with calls on registers**, at every level of the
    knot. The premises are those of `callSpecCB_of_checkR`. -/
theorem callSpecCB_of_checkD [LiveB] [OvfRt] (hpd : ∀ k, k ≤ pd k) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) :
    ∀ n, ∀ g ∈ dr.map (·.name), CallSpecCB (rtR dr ss) (progR dr ss)
      (knotRC T fi (fueled (fuel + 4) (tableRD pd dr ss Cs Bs)) n) g (F g) (costF (progR dr ss) g)
      (PreE (progR dr ss) Cs (arR dr ss) g) := by
  have hfr := rcFragR_sound h
  have htyp := typR_of_check hfr
  have hndt : ((tableRD pd dr ss Cs Bs).map (·.1)).Nodup := by
    rw [tableRD_fst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) hfr.nodup
  have hlook : ∀ s fn, (s, fn) ∈ tableRD pd dr ss Cs Bs →
      (fueled (fuel + 4) (tableRD pd dr ss Cs Bs)).find? (fun q => q.1 == s) = some (s, fuel + 4, fn) :=
    fun s fn hm => fueled_find (fuel + 4) (find_of_mem hndt hm)
  have mD : ∀ d ∈ dr, mangle (nameStr d.name) ∈ namesR dr ss Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mC : ∀ g ∈ Cs, mangle (nameStr g) ++ "._clo" ∈ namesR dr ss Cs Bs := fun g hg =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
  have mB : ∀ f ∈ Bs, mangle (nameStr f) ∈ namesR dr ss Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))))
  have mS : ∀ s ∈ ss, mangle (nameStr (skName s)) ∈ namesR dr ss Cs Bs := fun s hs =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))
  have hrt : ∀ s ∈ rtNames,
      (fueled (fuel + 4) (tableRD pd dr ss Cs Bs)).find? (fun q => q.1 == sym s) = none := by
    intro s hs
    rw [List.find?_eq_none]
    intro q hq
    simp only [beq_iff_eq]
    intro e
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    have : q'.1 ∈ (tableRD pd dr ss Cs Bs).map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
    rw [tableRD_fst] at this
    obtain ⟨s', hs', he⟩ := List.mem_map.1 this
    have hss : s' = s := sym_inj (he.trans e)
    subst hss
    exact (hfr.names _ hs').2 hs
  have hPar : ∀ g ∈ Cs, (progR dr ss).arity? g = some (arR dr ss g) := by
    intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (hfr.clo g hg).1
    obtain ⟨d', -, hd', -⟩ := hfr.decl d hd
    simp [arR, IProg.arity?, hd']
  refine callSpecCB_knot_groupJA hT8 hT hT16 hT64 hTp fi (N := false) (R := rtR dr ss) rfl
    (fueled (fuel + 4) (tableRD pd dr ss Cs Bs)) (dr.map (·.name)) (arR dr ss) F
    (costF (progR dr ss)) (PreE (progR dr ss) Cs (arR dr ss))
    (ProgAx (rtR dr ss) (progR dr ss) Cs Bs (arR dr ss) (costF (progR dr ss)) (PreE (progR dr ss) Cs (arR dr ss))
      (ExR (rtR dr ss) (progR dr ss) F Cs ss (arR dr ss))) rfl ?_ fun n hP => ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
    obtain ⟨d', hm', hd', hn, b, tys, hdr⟩ := hfr.decl d hd
    rw [← hn] at hd' ⊢
    obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.names _ (mD d' hm')).1
    obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcomp d' hm')
    have hc : ∃ ms', Compiler.compileDecl (progR dr ss) {} d' false = .ok (fn, ms') := by
      unfold compCR at hfn
      split at hfn
      · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
      · cases hfn
    obtain ⟨ms', hc⟩ := hc
    have ht : (sym (mangle (nameStr d'.name)), fn) ∈ tableRD pd dr ss Cs Bs :=
      List.mem_append_left _ (List.mem_map.2 ⟨d', hm', by rw [hfn]; rfl⟩)
    have htl : tys.length = d'.params.size := by simpa using mapM_rtyOf_length _ _ hdr.htys
    refine ⟨d', fn, b, tys, {}, ms', fuel + 4, Yv d'.name, hd', hdr.val, hdr.htys, hdr.obj, hdr.res, hdr.self,
      hdr.nodup, hc, hlook _ _ ht, n1, n2, n3, n4, by simp [arR, IProg.arity?, hd'], hdr.fl, hdr.bor, ?_⟩
    intro c hspecs hax vs hlen _ hpre k
    obtain ⟨⟨n, w, hcall⟩, hvs⟩ := hpre
    cases n with
    | zero => simp [callDecl] at hcall
    | succ n =>
      have hcall' := hcall
      simp only [callDecl, hd', hdr.val, hlen, beq_self_eq_true, ite_true] at hcall'
      have hcost : costF (progR dr ss) d'.name vs =
          costCode (progR dr ss) n (bindParams [] (declParams d') vs) b := by
        rw [← costCall_eq_costF _ (n := n + 1) (by rw [hcall]; simp)]
        simp only [costCall, hd', hdr.val, hlen, beq_self_eq_true, ite_true]
      have hS : SpecR (rtR dr ss) (progR dr ss) F c Cs Bs (spR ss) (arR dr ss) := by
        refine ⟨fun f fd ps hs hsp => ?_, hax.2.2.reset, hax.2.2.reuse, hax.1, hax.2.1, ?_, htyp⟩
        · rcases progR_decl hs.1 with ⟨hm, rfl⟩ | ⟨s, hsm, rfl, rfl⟩
          · exact hspecs _ (List.mem_map.2 ⟨fd, hm, rfl⟩)
          · obtain ⟨t, n, rfl⟩ := spR_none (hfr.sem s hsm).1 hsp
            exact hax.2.2.reuseD t n hsm
        · intro g hg; exact ⟨rfl, rfl, by have := (hfr.clo g hg).2.2.1; omega⟩
      refine frag_of_own hS hdr.own n w [] _ _ _ [] (fun _ h => h) (fun _ h => by cases h)
        (fun y _ t ht => by rw [tParams_find] at ht; split at ht <;> simp_all [TEnv.find]) (invP_decl rfl htl hdr.obj hdr.nodup hlen hvs)
        (Dom.params (fun x h => by simp [TEnv.find] at h) (by simpa [declParams] using hlen.symm)) hcall'
        (Nat.le_of_eq hcost.symm)
  · exact applySpecC_knotD (gs := dr.map (·.name)) hT8 hT hT16 hTp fi _ Cs (arR dr ss) F _ _ hPar
      (fun g hg => (hfr.clo g hg).1) (fun g hg => (hfr.clo g hg).2.2.2) hpd
      (fun _ => ⟨_, _, hlook _ _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩)
      (fun g hg => ⟨_, _, hlook _ _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩)
      (fun g hg => (hfr.clo g hg).2.1) (fun g hg => rcNames_sound (hfr.names _ (mC g hg)).1)
      (fun _ _ => rfl) (fun g hg => (hfr.clo g hg).2.2.1) n hP
  · intro f hf ps rt hs
    have h1 := hfr.prim f hf
    exact primSpecC_knot (Pg := progR dr ss) rfl hrt h1 (by simp [progR, h1])
      (fun fn hfn => hlook _ _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, by rw [hfn]; rfl⟩))))))
      (hfr.names _ (mB f hf)).1 hs n
  · exact exR_knot hT8 hT hT16 hTp fi fuel hfr (fun s hs => hlook _ _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.2 ⟨s, hs, rfl⟩)))))) (fun s hs => (hfr.names _ (mS s hs)).1) n

/-- The run of a checked counted program with reuse and calls on registers, with the final counted heap: `rcMainR_live`. -/
theorem rcMainD_live [OvfRt] [LiveB] (hpd : ∀ k, k ≤ pd k) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : LiveB.on → m.objects.size ≤ LiveB.b) (n : Nat) :
    OkOrFail (knotRC T fi (fueled (fuel + 4) (tableRD pd dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧
        ∃ U G, CHeap [] U r.1 G [2 * k + 1] ∧ CClosed G [2 * k + 1]) := by
  have hfr := rcFragR_sound h
  have hfl : F root = [] := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
    obtain ⟨d', -, hd', hn, b, tys, hdr⟩ := hfr.decl d hd
    have h1 := hdr.fl
    have h2 : d'.params.size = 0 := by simpa [arR, IProg.arity?, hd'] using har
    rw [hn, h2] at h1
    exact List.eq_nil_of_length_eq_zero h1
  have hS := callSpecCB_of_checkD hpd hT8 hT hT16 hT64 hTp fi fuel h hcomp n root hroot
  rw [hfl] at hS
  have hs := hS.spec [] [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl rfl
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) (fun _ h => by cases h)
    (cHeap_init m hb) cClosed_init (by simpa [total, selT] using hcost) ⟨⟨n₀, _, hrun⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, -, -, -, hrel, hch, hcl, -⟩
  obtain rfl := callDecl_det hrun hw
  have hno' : NatObj NatRep.none m₀' p k := by simpa [RObj, rtR] using hrel
  rcases hno' with ⟨hk, rfl⟩ | ⟨-, hf⟩
  · exact ⟨hk, hr, U, G, hch, hcl⟩
  · exact hf.elim

/-- **With reset, reuse and calls on registers the run returns the right number and frees every object that it allocates**:
    `rcMainR_num_freed` for `tableRD pd`. -/
theorem rcMainD_num_freed [OvfRt] (hpd : ∀ k, k ≤ pd k) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (knotRC T fi (fueled (fuel + 4) (tableRD pd dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  letI : LiveB := ⟨True, m.objects.size⟩
  refine OkOrFail.mono (rcMainD_live hpd hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hcost hinv hgl
    (fun _ => Nat.le_refl _) n) ?_
  rintro r ⟨hk, hr, U, G, hch, hcl⟩
  have hl := hch.live trivial
  exact ⟨⟨hk, hr, U, G, hch.toCHeap, hcl⟩, fun i o hi hbi hf =>
    none_of_box_acyc
      (fun i o h1 h2 h3 h4 => hl.all i o h1 h2 h3 h4 (by simp)) hl.pos hl.rank
      hch.toCHeap (by omega) hi hbi hf⟩

/-- **The run of the emitted functions with calls on registers returns the right number and frees every object that it
    allocates**: `rcMainR_num_freed_emit` for `tableRD pd`. -/
theorem rcMainD_num_freed_emit [OvfRt] (hpd : ∀ k, k ≤ pd k) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : ((tableRD pd dr ss Cs Bs).all fun q => inlOK q.2) = true)
    (hbig : ((tableRD pd dr ss Cs Bs).all fun q => q.1 != sym "pg_free_big") = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRCN T fi (inlFns (fueled (fuel + 4) (tableRD pd dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  refine knotRCN_okOrFail (fun q hq => ?_) (knotRC_inl_okOrFail fi _ (fun q hq => ?_) n hnla
    (rcMainD_num_freed hpd hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hcost hinv hgl n))
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
    simpa using List.all_eq_true.1 hbig q'' hq''
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact List.all_eq_true.1 hinl q' hq'

end PureVeir.Proof.RcMain.Live.Reu
