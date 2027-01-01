import Middle.Inline.Accept.Inl
import Middle.Inline.Big.Class

/-!
# The gate of the module for small numbers follows from the class

`Route.gateP` asks, besides `rcCheckR0`, the check `tagOutB` of the functions with jumps and tagged words, after the inliner of `pg_dec`. **`class_tagOut`**: it
follows from the class `classB`. So **`class_gateP`**: for a program of the class the gate of both modules accepts.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Loop
open PureVeir.Proof.RcTag (tagT tagOKT)
open Middle.Inline.Hyd Middle.Inline.Tag Middle.Inline.Big
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs cntR fuelR rcCheckR0)

namespace Middle.Inline.Accept

variable {on lp : Bool} {K : Kd} {ds : Array (Decl .impure)}

/-- The check of the functions after the inliner, from the checks before it. -/
theorem tagOut_of_chk {X : Cnt} (h1 : loopChk lp (tableGR LcnfProof.PassB.mainName X) = true)
    (h2 : rcOutL false on lp (tableGR LcnfProof.PassB.mainName X) = true) (h3 : rcOutR LcnfProof.PassB.mainName X = true) :
    tagOutB on lp X = true := by
  obtain ⟨hL, hc⟩ := loopChk_sound h1
  have e : tableL lp X = tableLA false lp (tableGR LcnfProof.PassB.mainName X) := by
    show loopT lp (tableIR LcnfProof.PassB.mainName X) = _
    unfold loopT tableIR tableLA loopT
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    show (q.1, loopFnIf lp (inlineDec q.2)) = (q.1, inlineDec (loopFnIf lp q.2))
    rw [hc q hq]
  unfold rcOutL at h2
  simp only [Bool.and_eq_true] at h2
  unfold tagOutB
  simp only [Bool.and_eq_true]
  have e' : tableT on lp X = tableLT false on lp (tableGR LcnfProof.PassB.mainName X) := by
    show tagT on (tableL lp X) = _
    rw [e]
    rfl
  rw [e', e]
  refine ⟨⟨⟨?_, h2.2⟩, h2.1.1.2⟩, h2.1.2⟩
  unfold loopOKT at hL ⊢
  cases lp with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_or] at hL ⊢
    refine List.all_eq_true.2 fun q hq => ?_
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    have h4 := List.all_eq_true.1 hL q' hq'
    rw [Bool.and_eq_true] at h4 ⊢
    unfold rcOutR at h3
    simp only [Bool.and_eq_true] at h3
    refine ⟨?_, loopOK_inline h4.2 (List.all_eq_true.1 h3.1.1 q' hq') (hc q' hq')⟩
    show decide (q'.1 = sym (inlineDec q'.2).name) = true
    rw [inlineDec_name]
    exact h4.1

/-- **The check of the functions with jumps and tagged words follows from the class.** -/
theorem class_tagOut (hp : K.projB = true) (h : classB on ds = true) : tagOutB on lp (cntR K ds) = true := by
  obtain ⟨h1, h2, h3, -⟩ := classB_parts h
  obtain ⟨C, -⟩ := class_emits hp h
  have h5 := Gate.classR_text (e := eV) (K := K) (on := on) (lp := lp) hp fresh_eV h1 h2 h3 false C
  have h6 := class_gate hp h
  exact tagOut_of_chk h5.1 h5.2 (Bool.and_eq_true_iff.1 h6).2

/-- **The gate of the module for small numbers accepts every program of the class.** -/
theorem class_gateP {r : Route} (hd : r.direct = false) (hp : r.kind.projB = true) (h : classB r.natTag ds = true) : r.gateP ds = true := by
  unfold Route.gateP rcCheckTag
  rw [hd, class_tagOut hp h, Bool.or_true, Bool.and_true]
  exact class_gate hp h

end Middle.Inline.Accept
