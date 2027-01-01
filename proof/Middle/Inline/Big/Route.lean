import Middle.Inline.Hyd.Route
import Middle.Inline.Big.ArrRt
import Middle.Inline.Big.Decls
import PureVeir.Proof.RcNumR.Front

/-!
# The route to a module for numbers of any size

The module has pure-veir's own functions for numbers of `2^63` or more, where the module of `Route.text` calls those of Lean.

* `NumLink`: the linked side of a module that has its own number functions: the allocator of the objects, that of the numbers, and the seven
  kernels with their contract `KernelRuns`. **These are the only assumptions on linked code.**
* `bigC`: the module: the passes of the route, then pure-veir's own number functions in place of the declarations of them.
* `gateM`: the computed premises on the module. The shapes are computed on the built module, without the linked side (`shapes_ext`).
* `Route.CorrectBig`: the conclusion: for every heap limit and every linked side the run returns the number `n`, of any size, and leaves only
  its objects (none if `n < 2^63`), or an operation of the model fails at every fuel and level.
* `Route.correctBig`: it holds, from the value of the λpure program. The passes on λpure (specialisation, inliner, `trapW`) come before the
  emitter and are those of `Route.ds`; `Route.dsBig` chooses the program with or without the copies by the gate of this module.
* `Big/Used.lean`: the part of the module that a run can reach, and the text, `Route.textBig`.
* `Big/Returns.lean`: for a run without closures, the causes of a failure.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.Mpn (KernelRuns kernelNames)
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.Inline.Big

open Middle.Inline.Hyd Middle.Inline.Dir
open Middle.RouteRR.RcM (VBuilt FewFuncs buildC)
open Middle.RouteRR.Rc0 (RcRt eV)
open Middle.RouteRR.RcR (srcDs cntR)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

/-- The contract of the kernels at another oracle with the same kernels. -/
theorem kernelRuns_congr {K K' : CallOracle} (h : KernelRuns K) (e : ∀ n ∈ kernelNames, K' (sym n) = K (sym n)) : KernelRuns K' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e _ (by simp [kernelNames])]
  · exact h.add
  · exact h.sub
  · exact h.mul
  · exact h.and
  · exact h.ior
  · exact h.xor
  · exact h.shift

/-! ## The λpure program that the emitter gets -/

/-- The λpure program for this module: the one with the copies for function arguments if the gate of this module accepts it, else the one without
them (`Route.ds`, with `rcCheckB` for `Route.gateP`), and the result of the gate. -/
def _root_.Middle.Inline.Hyd.Route.dsGateBig (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) × Bool :=
  let ds' := r.pureDs ds
  if Middle.Inline.Tag.rcCheckB r.kind ds' then (ds', true) else if r.spec = 0 then (ds', false) else
    let ds₀ := { r with spec := 0 }.pureDs ds
    (ds₀, Middle.Inline.Tag.rcCheckB r.kind ds₀)

def _root_.Middle.Inline.Hyd.Route.dsBig (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) := (r.dsGateBig ds).1

theorem _root_.Middle.Inline.Hyd.Route.dsGateBig_snd (r : Route) (ds : Array (Decl .impure)) :
    (r.dsGateBig ds).2 = Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) := by
  unfold Route.dsBig Route.dsGateBig
  dsimp only
  by_cases h1 : Middle.Inline.Tag.rcCheckB r.kind (r.pureDs ds) = true <;> by_cases h2 : r.spec = 0 <;> simp [h1, h2]

theorem _root_.Middle.Inline.Hyd.Route.dsBig_ind {r : Route} {ds : Array (Decl .impure)} {M : Array (Decl .impure) → Prop}
    (h : ∀ r : Route, M (r.pureDs ds)) : M (r.dsBig ds) := by
  unfold Route.dsBig Route.dsGateBig
  dsimp only
  split
  · exact h r
  · split
    · exact h r
    · exact h _

/-- **The copies cost no program** here either: what the gate accepts without them, it accepts with them. -/
theorem _root_.Middle.Inline.Hyd.Route.gateBig_spec {r : Route} {ds : Array (Decl .impure)}
    (h : ({ r with spec := 0 }.dsGateBig ds).2 = true) : (r.dsGateBig ds).2 = true := by
  have h0 : Middle.Inline.Tag.rcCheckB r.kind ({ r with spec := 0 }.pureDs ds) = true := by
    unfold Route.dsGateBig at h
    dsimp only at h
    split at h
    · assumption
    · cases h
  unfold Route.dsGateBig
  dsimp only
  split
  · rfl
  · split
    · rename_i h1 h2
      have e : { r with spec := 0 } = r := by cases r; cases h2; rfl
      rw [e] at h0
      exact absurd h0 h1
    · exact h0

/-! ## The module -/

/-- **The linked side of a module with its own number functions.** -/
structure NumLink where
  ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
  alloc : ext (sym "pg_alloc") = some pgAlloc
  free : ext (sym "pg_free") = some pgFreeModel
  numAlloc : ext (sym "pg_num_alloc") = some pgAlloc
  numFree : ext (sym "pg_num_free") = some pgFreeModel
  /-- The kernels, as calls. -/
  kernels : CallOracle
  runs : KernelRuns kernels
  linked : ∀ n ∈ kernelNames, ext (sym n) = some (kernels (sym n))

/-- It is a linked side of the theorems of today. -/
def NumLink.rt (L : NumLink) : RcRt := ⟨L.ext, L.alloc, L.free⟩

/-- The own number functions, in place of the declarations with these names (`Big/Decls.lean`). -/
def addOwn (C : Compiled) : Compiled :=
  let own := NumAlloc.ownFns ++ ownDecls
  { C with module := { C.module with funcs := (C.module.funcs.filter fun f => !(own.any fun g => g.name == f.name)) ++ own } }

/-- **The module of the route with its own number functions.** -/
def bigC (d on lp : Bool) (C : Compiled) : Compiled := addOwn (Arena.arMod false on (loopMod lp (dirMod d applyRCLit inlineDec C)))

/-- The module and the functions that the model runs. -/
def _root_.Middle.Inline.Hyd.Route.emitBig (r : Route) (ds : Array (Decl .impure)) : Option (Compiled × VBuilt) :=
  match emitR eV LcnfProof.PassB.mainName (srcDs (r.dsBig ds)) r.kind with
  | .ok C => (buildC (bigC r.direct r.natTag r.loops C)).map (C, ·)
  | .error _ => none

/-- The functions without the jumps and `natTag`; `ds'` is the program that the emitter gets. -/
abbrev tableOn (r : Route) (ds' : Array (Decl .impure)) (C : Compiled) : List (ByteArray × MFunc) :=
  tableSD r.direct C LcnfProof.PassB.mainName (cntR r.kind ds')

abbrev tableB (r : Route) (ds : Array (Decl .impure)) (C : Compiled) : List (ByteArray × MFunc) := tableOn r (r.dsBig ds) C

/-- **The conclusion**, for the output `C` of the emitter and the built module `q`: for every linked side `L` and every start memory `μ` (`FromStart`: VeIR's own with any heap limit,
or any memory with the three invariants)

* the run returns the number `n`, of any size, and leaves only the objects of this number, none if `n < 2^63`;
* or an operation of the model fails at every fuel and level: the allocator refuses a request, a kernel fails, or a count reaches `2^32`.

The second case names no cause. For a run without closures `Route.returnsBig` does; **for a run with closures there is no such theorem**, and the tests are the
only evidence that such a run does not fall under the second case.

**Primitives on arrays of words** (`PureVeir.arrCalls`, such as the block step of SHA-256): the model has their stubs (`numRtA`), and a call of one fails in
it if the linked kernel does not meet its contract. With the contracts (`ArrExt`) the failure is one of the model over the linked kernels as they are
(`Route.CorrectBig.contract`).

A product below `2^63` uses no linked kernel, whatever its factors are (`PureVeir.Proof.run_mul`): the module tests the high word of the product. The same
holds in `Route.Correct`, where a larger product is the linked `lean_nat_overflow_mul`. -/
def _root_.Middle.Inline.Hyd.Route.CorrectBig (r : Route) (ds : Array (Decl .impure)) (C : Compiled) (q : VBuilt) (n : Nat) : Prop :=
  ∀ (L : NumLink) (μ : MemoryState), FromStart (q.M L.rt) μ →
    (∃ res, interpretSym (q.M L.rt) E2E.rootSym #[] μ = .ok res ∧
      PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth) ∨
    ∀ F fi fuel lv, ∃ op, RcNumR.knotP (numRtA (q.M L.rt) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv E2E.rootSym #[] μ = .fail op

/-- The conclusion from VeIR's own start memory, for every heap limit: the form before other starts were covered. -/
theorem _root_.Middle.Inline.Hyd.Route.CorrectBig.own {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} {n : Nat}
    (h : r.CorrectBig ds C q n) (l : Nat) (L : NumLink) :
    (∃ res, interpretSym (q.M L.rt) E2E.rootSym #[] (q.m₀ L.rt l) = .ok res ∧
      PureVeir.Proof.RcMain.Free.RunFreed (q.m₀ L.rt l).objects.size n res ∧ NLA res.1 ∧ res.1.depth = (q.m₀ L.rt l).depth) ∨
    ∀ F fi fuel lv, ∃ op, RcNumR.knotP (numRtA (q.M L.rt) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv E2E.rootSym #[] (q.m₀ L.rt l) = .fail op :=
  h L _ (.own _ l)

/-- The built module without a linked side. -/
def bare (q : VBuilt) : ModuleEnv q.b.ctx := { functions := q.b.functions, externals := fun _ => none }

/-- The functions of the linked side have no body in the module, those on arrays of words neither. -/
def linkedB (q : VBuilt) : Bool :=
  ("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: (kernelNames ++ PureVeir.Proof.Mpn.Cnt.arrKernels)).all fun n =>
    (q.b.functions[sym n]?).isNone

theorem linkedB_arr {q : VBuilt} (h : linkedB q = true) : PureVeir.Proof.Used.arrB (bare q) = true :=
  List.all_eq_true.2 fun n hn => List.all_eq_true.1 h n (by simp [hn])

/-- The computed premises on the emitted and the built module, for the program `ds'` that the emitter gets. -/
def gateOn (r : Route) (ds' : Array (Decl .impure)) (C : Compiled) (q : VBuilt) : Bool :=
  let t := tableOn r ds' C
  linkedB q && NumAlloc.ownShapesB (bare q) E2E.Tm && loopChk r.loops t && rcOutL false r.natTag r.loops t &&
    rcParsedL (bare q) E2E.Tm false r.natTag r.loops t
      (Arena.arMod false r.natTag (loopMod r.loops (dirMod r.direct applyRCLit inlineDec C))) &&
    Free.Reu.tagsRB (cntR r.kind ds').dr

/-- **The computed premises on the emitted and the built module.** -/
def gateM (r : Route) (ds : Array (Decl .impure)) (C : Compiled) (q : VBuilt) : Bool := gateOn r (r.dsBig ds) C q

/-- The shapes do not depend on the linked side. -/
theorem shapes_ext (q : VBuilt) (rt : RcRt) (T : MTy → TypeAttr) :
    NumAlloc.ownShapesB (q.M rt) T = NumAlloc.ownShapesB (bare q) T := rfl

theorem parsed_ext (q : VBuilt) (rt : RcRt) (T : MTy → TypeAttr) (a on lp : Bool) (t : List (ByteArray × MFunc)) (C : Compiled) :
    rcParsedL (q.M rt) T a on lp t C = rcParsedL (bare q) T a on lp t C := rfl

/-- What the computed premises give for the linked side `L` and the heap limit `l`: the premises of pure-veir's theorems on the module. -/
structure Facts (r : Route) (ds : Array (Decl .impure)) (C : Compiled) (q : VBuilt) (l : Nat) (L : NumLink) : Prop where
  handlers : RcHandlers (q.M L.rt)
  numHandlers : NumAlloc.NumHandlers (q.M L.rt)
  kernels : KernelRuns (interpretSym (q.M L.rt))
  emitted : emitR eV LcnfProof.PassB.mainName (srcDs (r.dsBig ds)) r.kind = .ok C
  heap : HeapInv (q.m₀ L.rt l)
  globals : GlobalsOK (q.m₀ L.rt l)

/-- Every start memory of the module has the three invariants. -/
theorem start_facts {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (L : NumLink) {μ : MemoryState} (hμ : FromStart (q.M L.rt) μ) : HeapInv μ ∧ GlobalsOK μ ∧ NLA μ := by
  refine hμ.facts fun l => ?_
  unfold Route.emitBig at hq
  split at hq
  · obtain ⟨q', hq', e⟩ := Option.map_eq_some_iff.1 hq
    cases e
    exact Middle.RouteRR.RcM.heap_of_few (Middle.RouteRR.RcM.buildC_ok hq').2 hl L.rt l
  · cases hq

theorem facts{r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : linkedB q = true) (l : Nat) (L : NumLink) : Facts r ds C q l L := by
  obtain ⟨hC, hb⟩ : emitR eV LcnfProof.PassB.mainName (srcDs (r.dsBig ds)) r.kind = .ok C ∧
      Middle.RouteRR.RcM.buildModule q.C.module = some q.b := by
    unfold Route.emitBig at hq
    split at hq
    · rename_i C' hC'
      obtain ⟨q', hq', e⟩ := Option.map_eq_some_iff.1 hq
      cases e
      exact ⟨hC', (Middle.RouteRR.RcM.buildC_ok hq').2⟩
    · cases hq
  have hnone : ∀ s ∈ "pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames, (q.M L.rt).functions[sym s]? = none :=
    fun s hs => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg s (by simp only [List.mem_cons, List.mem_append] at hs ⊢; tauto))
  have hheap := ofModule_ok (q.M L.rt) l (Middle.RouteRR.RcM.heap_of_few hb hl L.rt l)
  exact {
    handlers := rcHandlers_of_externals (hnone _ (by simp)) L.alloc (hnone _ (by simp)) L.free
    numHandlers := by
      constructor
      · exact interpretSym_eq_external _ (hnone _ (by simp)) L.numAlloc
      · exact interpretSym_eq_external _ (hnone _ (by simp)) L.numFree
    kernels := kernelRuns_congr L.runs fun n hn => funext fun a => funext fun m =>
      interpretSym_eq_external _ (hnone _ (by simp [hn])) (L.linked n hn) a m
    emitted := hC
    heap := hheap.1
    globals := hheap.2 }

/-- The run of the source program that the emitter gets. -/
theorem source_run {r : Route} {ds : Array (Decl .impure)} {n : Nat} (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) :
    ∃ k, callDecl (progFull (srcDs (r.dsBig ds))) k LcnfProof.PassB.mainName List.nil = .ok (.num n) := by
  obtain ⟨k, hk'⟩ := Route.dsBig_ind (r := r) (M := fun d => PureN.Eval d n) fun _ => Route.pureDs_num hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num (Route.dsBig_ind (r := r) (M := fun d => wcheck d = true) fun _ => Route.pureDs_wcheck hw) hk'
  exact Middle.RouteRR.RcR.callDecl_srcDs (Middle.RouteRR.RcR.rcCheckR0_parts hk).1 hr

/-- **From the λpure program to VeIR, for a number of any size.** `hk`: the check of the λpure and the counted program (`rcCheckR`). -/
theorem _root_.Middle.Inline.Hyd.Route.correctBig {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} {n : Nat}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true)
    (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q) (hg : gateM r ds C q = true) : r.CorrectBig ds C q n := by
  intro L μ hμ
  obtain ⟨k, hr⟩ := source_run hm hw hk
  simp only [gateM, gateOn, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hg
  have P := facts hq hl g1 0 L
  obtain ⟨m1, m2, m3⟩ := start_facts hq hl L hμ
  have h0 := (Middle.RouteRR.RcR.rcCheckR0_parts hk).1
  exact RcNumR.rcFrontP_linked (d := r.direct) (on := r.natTag) (lp := r.loops) (rt := numRtA (q.M L.rt) E2E.Tm) ⟨tm_ptr, tm_int⟩ P.handlers
    (linked_numRtA ⟨tm_ptr, tm_int⟩ P.numHandlers g2 P.kernels) rfl h0 P.emitted
    (applyFnRC_eq (progFull (srcDs (r.dsBig ds)))) g3 g4 g5 g6 hr m1 m2 m3

/-- **The conclusion with the contracts of the kernels on arrays**: the run returns the number, or the model fails that runs the stubs over the linked
kernels as they are (`numRtK`). So a program that calls such a primitive does not fall under the second case for want of a contract. -/
theorem _root_.Middle.Inline.Hyd.Route.CorrectBig.contract {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} {n : Nat}
    (h : r.CorrectBig ds C q n) (hg : linkedB q = true) (L : NumLink) (hA : ArrExt L.ext (PureVeir.Proof.Mpn.Cnt.arrKernels.map sym)) {μ : MemoryState}
    (hμ : FromStart (q.M L.rt) μ) :
    (∃ res, interpretSym (q.M L.rt) E2E.rootSym #[] μ = .ok res ∧
      PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth) ∨
    ∀ F fi fuel lv, ∃ op, RcNumR.knotP (numRtK (q.M L.rt) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv E2E.rootSym #[] μ = .fail op := by
  have e := numRtA_eq (T := E2E.Tm) (arrRuns_whole (M := q.M L.rt) (linkedB_arr hg) hA)
  simpa only [e] using h L μ hμ

/-- **The conclusion before the stubs were in the model**: it follows, so the present one is not weaker for any program. -/
theorem _root_.Middle.Inline.Hyd.Route.CorrectBig.noStub {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} {n : Nat}
    (h : r.CorrectBig ds C q n) (L : NumLink) {μ : MemoryState} (hμ : FromStart (q.M L.rt) μ) :
    (∃ res, interpretSym (q.M L.rt) E2E.rootSym #[] μ = .ok res ∧
      PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth) ∨
    ∀ F fi fuel lv, ∃ op, RcNumR.knotP (Arena.numRt (q.M L.rt) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv E2E.rootSym #[] μ = .fail op :=
  (h L μ hμ).imp_right fun h F fi fuel lv => fail_of_numRtA (h F fi fuel lv)

end Middle.Inline.Big
