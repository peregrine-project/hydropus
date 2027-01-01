import Middle.Inline.Arr.Fast
import Middle.Inline.Arr.Find
import Middle.RouteRR.Rc0.Rename
import E2E.NatWrapSim
import PureVeir.Proof.ArrFront.EmitA
import PureVeir.Proof.ArrFront.PartA

/-!
# Programs with arrays: from the λpure program of the front to the smaller module

The front's λpure program `ds` has arrays as lists. `arrDs` is the program that pure-veir's emitter `emitUA` gets: `ds` with its wrappers for the
builtins on numbers, every variable bound once if `ren`, and the array functions linked to the builtins.

* `front_run`: a run of `ds` that returns a number is a run of `arrDs`.
* `gateArr`: all premises that are computed, on the program, on the module `M` and on the smaller module `M'`.
* **`arr_correct`**: if `ds` returns `n` and `gateArr` holds, VeIR's run of the smaller module returns `n` and frees everything but `n`, or an operation
  of the model fails at every fuel.

The premise on `ds` is `PureN.Eval ds n` of `Pipeline.Spec.Statements`, written out. The premises on the environment (`KeptP`, `KeptN`, `KernelRuns`) are
those of `Middle.Inline.Big.PartLink`, for the linked functions of the smaller module.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.Loop PureVeir.Proof.RcNumR
open PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.RcMain.ArrF PureVeir.Proof.RcMain.Free.Reu.ArrS
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB)
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcMain.Free (cntMode cntModeA cntRep RtCnt FreeBigOK RunFreed CNum)
open PureVeir.Proof.Used
open PureVeir.Proof.ArrFront
open PureVeir.Proof.Mpn.Cnt (cntStart)
open E2E.NatW

attribute [local instance] cntStart

namespace Middle.Inline.Arr

/-- The entry of the front's program. -/
abbrev rootA : Name := LcnfProof.PassB.mainName

/-- The front's program with its wrappers; with `ren`, every variable is bound once. -/
def wrapQ (ren : Bool) (ds : Array (Decl .impure)) : List (Decl .impure) :=
  if ren then Middle.RouteRR.Rc0.renP rootA (wrapDs ds) else wrapDs ds

/-- **The program that pure-veir's emitter gets.** -/
def arrDs (ren : Bool) (I : LinkI) (ds : Array (Decl .impure)) : List (Decl .impure) := linkD I.ents (wrapQ ren ds)

/-- The computed premises on the front's program. -/
def srcArr (A : Fl.Tab) (fuel : Nat) (ren : Bool) (I : LinkI) (ds : Array (Decl .impure)) : Bool :=
  wcheck ds && Middle.RouteRR.Rc0.refsB rootA (wrapDs ds) && linkP primOps A fuel rootA I (wrapQ ren ds)

theorem wrapQ_run {ren : Bool} {ds : Array (Decl .impure)} {n k : Nat} (h : callDecl (progC (wrapDs ds)) k rootA .nil = .ok (.num n)) :
    callDecl (progC (wrapQ ren ds)) k rootA .nil = .ok (.num n) := by
  unfold wrapQ
  split
  · unfold Middle.RouteRR.Rc0.renP
    simp only
    split
    · rename_i hc
      exact Middle.RouteRR.Rc0.callDecl_alpha (Bool.and_eq_true_iff.1 hc).2 h
    · exact h
  · exact h

/-- **A run of the front's program is a run of the linked program** with the builtins of pure-veir. -/
theorem front_run {A : Fl.Tab} {fuel : Nat} {ren : Bool} {I : LinkI} {ds : Array (Decl .impure)} {n : Nat} (h : srcArr A fuel ren I ds = true)
    (hm : ∃ k, LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) k rootA = .ok (.num n)) :
    ∃ k, callDecl (progFull (arrDs ren I ds)) k rootA .nil = .ok (.num n) := by
  simp only [srcArr, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨k, hk⟩ := hm
  obtain ⟨k', hk'⟩ := evalDecl_wrap_num h1 hk
  exact ⟨_, linkP_full h3 (wrapQ_run (Middle.RouteRR.Rc0.callDecl_of_refsB h2 hk'))⟩

/-! ## The program theorem -/

/-- What the computed premises depend on: the tables of the flow checks, the bounds, the settings of the emitter, and the data of the linking. -/
structure ArrI where
  /-- The table of the flow check of the linked program. -/
  A : Fl.Tab
  /-- The table of the flow check of the source of the passes. -/
  B : Fl.Tab
  fuel : Nat
  ren : Bool
  I : LinkI
  /-- The name for an erased argument. -/
  e : FVarId
  K : RcRlink.Kd
  on : Bool
  lp : Bool

/-- The program, the counted program, its closures and its builtins. -/
def ArrI.ds (a : ArrI) (ds : Array (Decl .impure)) : List (Decl .impure) := arrDs a.ren a.I ds
def ArrI.X (a : ArrI) (ds : Array (Decl .impure)) : RcRlink.Cnt := cntOfA a.e rootA (a.ds ds) a.K
def ArrI.Cs (a : ArrI) (ds : Array (Decl .impure)) : List Name := csA rootA (a.ds ds)
def ArrI.Bs (a : ArrI) (ds : Array (Decl .impure)) : List Name := bsA rootA (a.ds ds)
/-- The functions of the module. -/
def ArrI.fns (a : ArrI) (ds : Array (Decl .impure)) : List (ByteArray × MFunc) :=
  finA a.on a.lp (tableA (a.X ds).dr (a.X ds).ss (a.Cs ds) (a.Bs ds))

variable {ctx ctx' : WfIRContext OpCode}

/-- The computed premises on the program. -/
def ArrI.progOK (a : ArrI) (ds : Array (Decl .impure)) : Bool :=
  srcArr a.A a.fuel a.ren a.I ds && rcFragA (a.X ds).dr (a.X ds).ss (a.X ds).F (a.X ds).Yv (a.Cs ds) (a.Bs ds) &&
    outA a.on a.lp (a.X ds).dr (a.X ds).ss (a.Cs ds) (a.Bs ds) && decide (rootA ∈ (a.X ds).dr.map (·.name)) &&
    decide (arA (a.X ds).dr (a.X ds).ss rootA = 0) && srcGateA a.B a.fuel a.fuel a.e rootA (a.ds ds) (a.X ds).dr (a.X ds).ss

/-- The computed premises on the module `M` and on the smaller module `M'` with the names `K`. -/
def ArrI.modOK (a : ArrI) (ds : Array (Decl .impure)) (T : MTy → TypeAttr) (K : List ByteArray) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Bool :=
  ownShapesB M T && shapesA M T (a.fns ds) && partB K a.fuel M M' (sym (mangle (nameStr rootA)))

/-- **All computed premises.** -/
def gateArr (a : ArrI) (ds : Array (Decl .impure)) (T : MTy → TypeAttr) (K : List ByteArray) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Bool :=
  a.progOK ds && a.modOK ds T K M M'

/-- **From the λpure program of the front to the smaller module, with arrays.** If `ds` returns the number `n` and the computed premises hold, then from
every start memory `μ` with the invariants (`HeapInv`, `GlobalsOK`, `NLA`, and only symbols of the smaller module) VeIR's run of the smaller module returns `n`, of any
size, and leaves only the objects of `n`; or an operation of the model of the whole module fails at every fuel and level. VeIR's own start memory is such a memory for every
heap limit (`FromStartIn.facts`). -/
theorem arr_correct {a : ArrI} {ds : Array (Decl .impure)} {T : MTy → TypeAttr} {K : List ByteArray} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {n : Nat}
    (hm : ∃ k, LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) k rootA = .ok (.num n))
    (hg : gateArr a ds T K M M' = true)
    (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hK : KernelRuns (keptO K (interpretSym M')))
    {μ : MemoryState} (hi : HeapInv μ) (hgl : GlobalsOK μ) (hnla : NLA μ) (hG : GIn K μ) :
    (∃ r, interpretSym M' (sym (mangle (nameStr rootA))) #[] μ = .ok r ∧
      RunFreed μ.objects.size n r ∧ NLA r.1 ∧ r.1.depth = μ.depth) ∨
    ∀ Fu fi fuel m, ∃ op, @knotP decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (a.fns ds)) m (sym (mangle (nameStr rootA))) #[] μ = .fail op := by
  simp only [gateArr, ArrI.progOK, ArrI.modOK, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨h7, h8⟩, h9⟩ := hg
  obtain ⟨k, hr⟩ := front_run h1 hm
  exact used_rcFrontA_src hT hM hN h7 hK h2 h3 h8 h9 h4 h5 h6 hr hi hgl hnla hG

end Middle.Inline.Arr
