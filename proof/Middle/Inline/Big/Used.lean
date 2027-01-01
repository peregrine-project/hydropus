import Middle.Inline.Big.Answered
import PureVeir.Compiler.Used
import PureVeir.Proof.Used.End
import PureVeir.Proof.Mpn.Runtime

/-!
# The part of the module that a run can reach

The module of `Route.emitBig` has all functions of the run-time system and all of pure-veir's number functions. A program needs few of them. `partOf` gives
the module with the functions that a run from the entry can reach by calls and by taken addresses (`pruneMod`), and only that module is printed, compiled
and linked.

* `partOf`: the smaller module, built by `buildModule`, only if the check `partB` of pure-veir holds for the two built modules. `pruneMod` is not
  trusted. The only root is the entry: `runtime/hydropus_rt.c` calls no other function of the module.
* `PartLink`: the linked side of the smaller module. **It asks for a linked function only if the smaller module has its name.** `NumLink.part`: every linked
  side of the whole module is one.
* `Route.CorrectPart`: the conclusion of `Route.CorrectBig` for the run of the smaller module, from its own start memory. In the second case the model that
  fails is that of the whole module over the externals of the part (`wholeP`).
* `Route.correctPart`: it holds. The checks of the functions are those of `gateM`, on the whole built module.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.Mpn (KernelRuns kernelNames)
open PureVeir.Proof.Used (KeptP KeptN keptO partB partB_sound wholeP)
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.Inline.Big

open Middle.Inline.Hyd Middle.Inline.Dir
open Middle.RouteRR.RcM (VBuilt FewFuncs buildC)
open Middle.RouteRR.Rc0 (RcRt eV)
open Middle.RouteRR.RcR (srcDs)
open Middle.RouteRR.RcR (cntR)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

/-! ## The smaller module -/

/-- The names that a run from the entry can reach. -/
def partNames (C : Compiled) : List ByteArray := (usedNames partRoots C.module).map sym

/-- The module with the functions of these names. -/
def partC (C : Compiled) : Compiled := { C with module := pruneMod partRoots C.module }

/-- More than the operations of a block and the blocks of a function of the module (`partFuel_ok`), for `partB`: with a smaller number the check would be false. -/
def partFuel (C : Compiled) : Nat := (C.module.funcs.map fun f => f.blocks.length + (f.blocks.map (·.ops.size)).sum).sum + 1

/-- **The number suffices for every module.** -/
theorem partFuel_ok {C : Compiled} {f : MFunc} (hf : f ∈ C.module.funcs) : f.blocks.length ≤ partFuel C ∧ ∀ β ∈ f.blocks, β.ops.size < partFuel C := by
  have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun f : MFunc => f.blocks.length + (f.blocks.map (·.ops.size)).sum) hf)
  unfold partFuel
  refine ⟨by omega, fun β hβ => ?_⟩
  have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun β : MBlock => β.ops.size) hβ)
  omega

/-- **The smaller module, if it passes the check.** -/
def partOf (q : VBuilt) : Option VBuilt :=
  match buildC (partC q.C) with
  | some q' => if partB (partNames q.C) (partFuel q.C) (bare q) (bare q') E2E.rootSym then some q' else none
  | none => none

theorem partOf_ok {q q' : VBuilt} (h : partOf q = some q') :
    q'.C = partC q.C ∧ Middle.RouteRR.RcM.buildModule q'.C.module = some q'.b ∧
      partB (partNames q.C) (partFuel q.C) (bare q) (bare q') E2E.rootSym = true := by
  unfold partOf at h
  split at h
  · rename_i q₁ h1
    split at h
    · rename_i h2
      cases h
      exact ⟨(Middle.RouteRR.RcM.buildC_ok h1).1, (Middle.RouteRR.RcM.buildC_ok h1).2, h2⟩
    · cases h
  · cases h

/-- The smaller module has no more functions. -/
theorem partOf_few {q q' : VBuilt} (h : partOf q = some q') (hl : FewFuncs q) : FewFuncs q' := by
  unfold FewFuncs at hl ⊢
  rw [(partOf_ok h).1]
  exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hl

/-! ## The linked side -/

/-- **The linked side of a module with the names `K`**: the functions of `NumLink`, each only if its name is in `K`. -/
structure PartLink (K : List ByteArray) where
  ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
  alloc : sym "pg_alloc" ∈ K → ext (sym "pg_alloc") = some pgAlloc
  free : sym "pg_free" ∈ K → ext (sym "pg_free") = some pgFreeModel
  numAlloc : sym "pg_num_alloc" ∈ K → ext (sym "pg_num_alloc") = some pgAlloc
  numFree : sym "pg_num_free" ∈ K → ext (sym "pg_num_free") = some pgFreeModel
  /-- The kernels, as calls. -/
  kernels : CallOracle
  runs : KernelRuns kernels
  linked : ∀ n ∈ kernelNames, sym n ∈ K → ext (sym n) = some (kernels (sym n))

/-- Every linked side of the whole module is one of its part. -/
def NumLink.part (L : NumLink) (K : List ByteArray) : PartLink K :=
  ⟨L.ext, fun _ => L.alloc, fun _ => L.free, fun _ => L.numAlloc, fun _ => L.numFree, L.kernels, L.runs, fun n hn _ => L.linked n hn⟩

/-- The built module with these externals. -/
def PartLink.M {K : List ByteArray} (L : PartLink K) (q : VBuilt) : ModuleEnv q.b.ctx := { functions := q.b.functions, externals := L.ext }

/-- VeIR's start memory with heap limit `l`. -/
abbrev PartLink.m₀ {K : List ByteArray} (L : PartLink K) (q : VBuilt) (l : Nat) : MemoryState := MemoryState.ofModule (L.M q) l

/-- The check does not depend on the linked side. -/
theorem partB_ext {K : List ByteArray} (L : PartLink K) (K' : List ByteArray) (k : Nat) (q q' : VBuilt) (s : ByteArray) :
    partB K' k (bare q) (L.M q') s = partB K' k (bare q) (bare q') s := rfl

/-! ## The conclusion -/

/-- **The conclusion for the smaller module `q'` of `q`**: for every linked side `L` and every start memory `μ` (`FromStartIn`: VeIR's own with any heap limit, or any memory with the
three invariants and only symbols of the part)

* the run of `q'` returns the number `n`, of any size, and leaves only the objects of this number, none if `n < 2^63`;
* or an operation of the model fails at every fuel and level. The model is that of the whole module over the externals of the part. -/
def _root_.Middle.Inline.Hyd.Route.CorrectPart (r : Route) (ds : Array (Decl .impure)) (C : Compiled) (q q' : VBuilt) (n : Nat) : Prop :=
  ∀ (L : PartLink (partNames q.C)) (μ : MemoryState), FromStartIn (partNames q.C) (L.M q') μ →
    (∃ res, interpretSym (L.M q') E2E.rootSym #[] μ = .ok res ∧
      PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth) ∨
    ∀ F fi fuel lv, ∃ op, RcNumR.knotP (numRtA (wholeP (partNames q.C) (bare q) (L.M q')) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv E2E.rootSym #[] μ = .fail op

/-- The conclusion from VeIR's own start memory, for every heap limit: the form before other starts were covered. -/
theorem _root_.Middle.Inline.Hyd.Route.CorrectPart.own {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q q' : VBuilt} {n : Nat}
    (h : r.CorrectPart ds C q q' n) (l : Nat) (L : PartLink (partNames q.C)) :
    (∃ res, interpretSym (L.M q') E2E.rootSym #[] (L.m₀ q' l) = .ok res ∧
      PureVeir.Proof.RcMain.Free.RunFreed (L.m₀ q' l).objects.size n res ∧ NLA res.1 ∧ res.1.depth = (L.m₀ q' l).depth) ∨
    ∀ F fi fuel lv, ∃ op, RcNumR.knotP (numRtA (wholeP (partNames q.C) (bare q) (L.M q')) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv E2E.rootSym #[] (L.m₀ q' l) = .fail op :=
  h L _ (.own _ _ l)

/-! ## The premises of pure-veir's theorems, from the computed ones -/

/-- A name of the part without a body in the whole module has none in the smaller one. -/
theorem part_none {q q' : VBuilt} {K : List ByteArray} {k : Nat} {s₀ s : ByteArray} (h : partB K k (bare q) (bare q') s₀ = true) (hs : s ∈ K)
    (hn : q.b.functions[s]? = none) : q'.b.functions[s]? = none :=
  (PureVeir.Proof.Used.fun_iff (M := bare q) (M' := bare q') (partB_sound h).1 hs).mp hn

theorem PartLink.keptP {K : List ByteArray} (L : PartLink K) (q' : VBuilt) : KeptP K (L.M q') := ⟨L.alloc, L.free⟩

theorem PartLink.keptN {K : List ByteArray} (L : PartLink K) (q' : VBuilt) : KeptN K (L.M q') := ⟨L.numAlloc, L.numFree⟩

/-- The contracts of the kernels that the part keeps. -/
theorem PartLink.keptK {K : List ByteArray} (L : PartLink K) {q q' : VBuilt} {k : Nat} {s₀ : ByteArray}
    (h : partB K k (bare q) (bare q') s₀ = true) (hg : linkedB q = true) : KernelRuns (keptO K (interpretSym (L.M q'))) := by
  have e : ∀ n ∈ kernelNames, sym n ∈ K → interpretSym (L.M q') (sym n) = L.kernels (sym n) := fun n hn hs => funext fun a => funext fun m =>
    interpretSym_eq_external _ (part_none h hs (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg n (by simp [hn])))) (L.linked n hn hs) a m
  have hm : KernelRuns PureVeir.Proof.Mpn.kernelOracle := PureVeir.Proof.Mpn.kernelOracle_models.runs
  have hk : ∀ n ∈ kernelNames, keptO K (interpretSym (L.M q')) (sym n) = L.kernels (sym n) ∨
      keptO K (interpretSym (L.M q')) (sym n) = PureVeir.Proof.Mpn.kernelOracle (sym n) := fun n hn => by
    unfold keptO
    split
    · rename_i hs
      exact .inl (e n hn hs)
    · exact .inr rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hk PureVeir.Proof.Mpn.addName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.add, hm.add]
  · rcases hk PureVeir.Proof.Mpn.subName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.sub, hm.sub]
  · rcases hk PureVeir.Proof.Mpn.mulName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.mul, hm.mul]
  · rcases hk PureVeir.Proof.Mpn.andName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.and, hm.and]
  · rcases hk PureVeir.Proof.Mpn.iorName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.ior, hm.ior]
  · rcases hk PureVeir.Proof.Mpn.xorName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.xor, hm.xor]
  · rcases hk PureVeir.Proof.Mpn.shiftName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.shift, hm.shift]

/-- The start memory of the smaller module lies below `2^64`. -/
theorem part_heap {q q' : VBuilt} (hu : partOf q = some q') (hl : FewFuncs q) {K : List ByteArray} (L : PartLink K) (l : Nat) :
    (L.m₀ q' l).nextBase < 2 ^ 64 := by
  have h1 := Middle.RouteRR.RcM.build_nextBase (partOf_ok hu).2.1 (M := L.M q') rfl rfl l
  have h2 := partOf_few hu hl
  unfold FewFuncs at h2
  show (MemoryState.ofModule (L.M q') l).nextBase < 2 ^ 64
  omega

/-! ## The theorem -/

theorem emitBig_emitR {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q)) :
    emitR eV LcnfProof.PassB.mainName (srcDs (r.dsBig ds)) r.kind = .ok C := by
  unfold Route.emitBig at hq
  split at hq
  · rename_i C' hC'
    obtain ⟨q', -, e⟩ := Option.map_eq_some_iff.1 hq
    cases e
    exact hC'
  · cases hq

/-- **From the λpure program to VeIR, for the part of the module and a number of any size.** The premises are those of `Route.correctBig`, and `hu`: the
smaller module passed `partB`. -/
theorem _root_.Middle.Inline.Hyd.Route.correctPart {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q q' : VBuilt} {n : Nat}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true)
    (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q) (hg : gateM r ds C q = true) (hu : partOf q = some q') : r.CorrectPart ds C q q' n := by
  intro L μ hμ
  obtain ⟨k, hr⟩ := source_run hm hw hk
  simp only [gateM, gateOn, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hg
  obtain ⟨-, -, hU⟩ := partOf_ok hu
  have h0 := (Middle.RouteRR.RcR.rcCheckR0_parts hk).1
  have hW := partB_sound (M := bare q) (M' := L.M q') hU
  obtain ⟨m1, m2, m3, m4⟩ := hμ.facts (part_heap hu hl L) hW.2.2.1
  have hP := L.keptP q'
  have hN := L.keptN q'
  exact (RcNumR.rcFrontP_linked (d := r.direct) (on := r.natTag) (lp := r.loops) (M := wholeP (partNames q.C) (bare q) (L.M q'))
    (rt := numRtA (wholeP (partNames q.C) (bare q) (L.M q')) E2E.Tm) ⟨tm_ptr, tm_int⟩
    (PureVeir.Proof.Used.whole_rc hW.2.1 hP.alloc hP.free)
    (linked_numRtA ⟨tm_ptr, tm_int⟩ (PureVeir.Proof.Used.whole_num hW.2.1 hN.alloc hN.free) g2
      (PureVeir.Proof.Used.whole_runs hW.1 hW.2.1 (L.keptK hU g1)))
    rfl h0 (emitBig_emitR hq) (applyFnRC_eq (progFull (srcDs (r.dsBig ds)))) g3 g4 g5 g6 hr
    m1 m2 m3).imp_left (PureVeir.Proof.Used.part_run (M := bare q) (M' := L.M q') hU m4)

/-- **The conclusion with the contracts of the kernels on arrays that the part names** (`ArrExt`): the run returns the number, or the model fails that runs
the stubs over the linked kernels as they are (`numRtK`). -/
theorem _root_.Middle.Inline.Hyd.Route.CorrectPart.contract {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q q' : VBuilt} {n : Nat}
    (h : r.CorrectPart ds C q q' n) (hg : linkedB q = true) (hu : partOf q = some q') (L : PartLink (partNames q.C))
    (hA : ArrExt L.ext (partNames q.C)) {μ : MemoryState} (hμ : FromStartIn (partNames q.C) (L.M q') μ) :
    (∃ res, interpretSym (L.M q') E2E.rootSym #[] μ = .ok res ∧
      PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth) ∨
    ∀ F fi fuel lv, ∃ op, RcNumR.knotP (numRtK (wholeP (partNames q.C) (bare q) (L.M q')) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv E2E.rootSym #[] μ = .fail op := by
  have e := numRtA_eq (T := E2E.Tm) (arrRuns_part (partB_sound (M := bare q) (M' := L.M q') (partOf_ok hu).2.2).1 (linkedB_arr hg) hA)
  simpa only [e] using h L μ hμ

/-- **The conclusion before the stubs were in the model** follows, for every program. -/
theorem _root_.Middle.Inline.Hyd.Route.CorrectPart.noStub {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q q' : VBuilt} {n : Nat}
    (h : r.CorrectPart ds C q q' n) (L : PartLink (partNames q.C)) {μ : MemoryState} (hμ : FromStartIn (partNames q.C) (L.M q') μ) :
    (∃ res, interpretSym (L.M q') E2E.rootSym #[] μ = .ok res ∧
      PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth) ∨
    ∀ F fi fuel lv, ∃ op, RcNumR.knotP (Arena.numRt (wholeP (partNames q.C) (bare q) (L.M q')) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv E2E.rootSym #[] μ = .fail op :=
  (h L μ hμ).imp_right fun h F fi fuel lv => fail_of_numRtA (h F fi fuel lv)

/-! ## The text -/

/-- The text of the smaller module, if there is one and VeIR reads it from the text. -/
def partText (q : VBuilt) : Except String String :=
  match partOf q with
  | some q' => Middle.RouteRR.RcM.checkedText q'.C
  | none => .error "the check of the part of the module that a run can reach is false"

/-- The names that the emitted functions can call and the model of the conclusion does not answer (`unanswered`). -/
def unansweredOn (r : Route) (ds' : Array (Decl .impure)) (C : Compiled) : List String :=
  unanswered (tableLT false r.natTag r.loops (tableOn r ds' C))

/-- The message for such names. -/
def unansweredMsg (l : List String) : String :=
  s!"the program calls {", ".intercalate (l.map (s!"`{·}`"))}, which the model of the correctness theorem does not have, so the theorem would say nothing"

/-- What `out` gives for the module with its own number functions, only after all computed premises, and only if the model of the conclusion answers each
name that the program can call. -/
def _root_.Middle.Inline.Hyd.Route.bigText (out : VBuilt → Except String String) (r : Route) (ds : Array (Decl .impure)) : Except String String :=
  let p := r.dsGateBig ds
  let ds' := p.1
  if p.2 then
    match emitR eV LcnfProof.PassB.mainName (srcDs ds') r.kind with
    | .error e => .error s!"emitter: {e}"
    | .ok C => match unansweredOn r ds' C with
      | .nil => match buildC (bigC r.direct r.natTag r.loops C) with
        | none => .error "buildModule gives no module"
        | some q =>
          if q.C.module.funcs.length < 2 ^ 59 then
            if gateOn r ds' C q then out q else .error "a check of the module with its own number functions is false"
          else .error "too many functions"
      | l => .error (unansweredMsg l)
  else .error "the gate for numbers of any size rejects the program"

/-- **The text of the module with its own number functions**, of the part that a run can reach: only after all computed premises, and only if VeIR reads the
built module from it. -/
def _root_.Middle.Inline.Hyd.Route.textBig (r : Route) (ds : Array (Decl .impure)) : Except String String := r.bigText partText ds

/-- **The text of the whole module with its own number functions**, for a driver that calls more functions of it than the entry
(`runtime/hydropus_io.c` calls `pg_apply_1`, `pg_inc` and `pg_dec`). -/
def _root_.Middle.Inline.Hyd.Route.textWhole (r : Route) (ds : Array (Decl .impure)) : Except String String :=
  r.bigText (fun q => Middle.RouteRR.RcM.checkedText q.C) ds

/-- What a result of `Route.bigText` has passed. -/
theorem _root_.Middle.Inline.Hyd.Route.bigText_ok {out : VBuilt → Except String String} {r : Route} {ds : Array (Decl .impure)} {txt : String}
    (h : r.bigText out ds = .ok txt) :
    Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true ∧
      ∃ C q, r.emitBig ds = some (C, q) ∧ FewFuncs q ∧ gateM r ds C q = true ∧ out q = .ok txt := by
  unfold Route.bigText at h
  dsimp only at h
  split at h
  · rename_i hk
    rw [Route.dsGateBig_snd] at hk
    refine ⟨hk, ?_⟩
    split at h
    · cases h
    · rename_i C hC
      split at h
      · split at h
        · cases h
        · rename_i q hq
          split at h
          · rename_i hl
            split at h
            · rename_i hg
              refine ⟨C, q, ?_, hl, hg, h⟩
              unfold Route.emitBig Route.dsBig
              rw [hC]
              simp only [hq, Option.map_some]
            · cases h
          · cases h
      · cases h
  · cases h

/-- **The model of the conclusion answers each name that the functions of a written text can call**: so its failure is one of the allocator, of a kernel, or of
a count, and never that it lacks the function. -/
theorem _root_.Middle.Inline.Hyd.Route.bigText_answers {out : VBuilt → Except String String} {r : Route} {ds : Array (Decl .impure)} {txt : String}
    (h : r.bigText out ds = .ok txt) {C : Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q)) {s : String}
    (hs : s ∈ calledNames (tableLT false r.natTag r.loops (tableB r ds C))) : Answers (tableLT false r.natTag r.loops (tableB r ds C)) s := by
  refine answers_of_nil ?_ hs
  have hC := emitBig_emitR hq
  unfold Route.bigText at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · rename_i C' hC'
      split at h
      · rename_i hu
        obtain rfl : C' = C := Except.ok.inj (hC'.symm.trans hC)
        exact hu
      · cases h
  · cases h

/-- **A written text passed all computed premises.** -/
theorem _root_.Middle.Inline.Hyd.Route.textBig_ok {r : Route} {ds : Array (Decl .impure)} {txt : String} (h : r.textBig ds = .ok txt) :
    Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true ∧
      ∃ C q q', r.emitBig ds = some (C, q) ∧ FewFuncs q ∧ gateM r ds C q = true ∧ partOf q = some q' ∧ txt = q'.C.module.print := by
  obtain ⟨hk, C, q, hq, hl, hg, h⟩ := Route.bigText_ok h
  unfold partText at h
  split at h
  · rename_i q' hu
    exact ⟨hk, C, q, q', hq, hl, hg, hu, (Middle.RouteRR.RcR.checkedText_ok h).1⟩
  · cases h

/-- `Route.textBig_ok` for the text of the whole module. -/
theorem _root_.Middle.Inline.Hyd.Route.textWhole_ok {r : Route} {ds : Array (Decl .impure)} {txt : String} (h : r.textWhole ds = .ok txt) :
    Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true ∧
      ∃ C q, r.emitBig ds = some (C, q) ∧ FewFuncs q ∧ gateM r ds C q = true ∧ txt = q.C.module.print := by
  obtain ⟨hk, C, q, hq, hl, hg, h⟩ := Route.bigText_ok h
  exact ⟨hk, C, q, hq, hl, hg, (Middle.RouteRR.RcR.checkedText_ok h).1⟩

/-- **The theorem of a written text of the whole module**, from the value of the λpure program, for a number of any size. -/
theorem _root_.Middle.Inline.Hyd.Route.textWhole_correct {r : Route} {ds : Array (Decl .impure)} {txt : String} {n : Nat} (hm : PureN.Eval ds n)
    (hw : wcheck ds = true) (h : r.textWhole ds = .ok txt) :
    ∃ C q, r.emitBig ds = some (C, q) ∧ txt = q.C.module.print ∧ r.CorrectBig ds C q n := by
  obtain ⟨hk, C, q, hq, hl, hg, ht⟩ := Route.textWhole_ok h
  exact ⟨C, q, hq, ht, Route.correctBig hm hw hk hq hl hg⟩

/-- **The theorem of a written text**, from the value of the λpure program, for a number of any size. -/
theorem _root_.Middle.Inline.Hyd.Route.textBig_correct {r : Route} {ds : Array (Decl .impure)} {txt : String} {n : Nat} (hm : PureN.Eval ds n)
    (hw : wcheck ds = true) (h : r.textBig ds = .ok txt) :
    ∃ C q q', r.emitBig ds = some (C, q) ∧ partOf q = some q' ∧ txt = q'.C.module.print ∧ r.CorrectPart ds C q q' n := by
  obtain ⟨hk, C, q, q', hq, hl, hg, hu, ht⟩ := Route.textBig_ok h
  exact ⟨C, q, q', hq, hu, ht, Route.correctPart hm hw hk hq hl hg hu⟩

end Middle.Inline.Big
