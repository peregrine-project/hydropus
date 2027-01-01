import Middle.Inline.Accept.TypedMod
import Middle.Inline.Accept.NamesOK

/-!
# The text of a program of the class passes the check `modW`

**`modW_class`**: `modW`, the condition for `buildModule` to give a module, holds of the text for numbers of any size for every program of the class, if the offset of each
field access fits in 32 bits (`gepB`). **`modW_small`**: the same for the text that calls Lean's number functions. The offset is `8 (i + 1)` for the projection `i`, and the
class has no bound on `i`, so `gepB` stays a check of the text. By evaluation (`BigTest.lean`), not proved: a function of the class that reads the field `268435455` of its argument
has a text without `gepB`, and `buildModule` refuses it; with the field `268435454` it is built.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Gate PureVeir.Proof.Loop PureVeir.Proof.RcLink PureVeir.Proof.RcBlink PureVeir.Proof.NumAlloc
open PureVeir.Proof.RcRlink (cntOf cntGate_sound Kd srcD emitR tableGR Cnt)
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs cntR)
open Middle.Inline.Big Middle.Inline.Hyd
open Veir.Data

namespace Middle.Inline.Accept

/-- **The functions of the module of the route** have different names, and each has `fnW` if the offsets of its field accesses fit in 32 bits. -/
theorem route_fnW {on lp : Bool} {K : Kd} {ds : Array (Decl .impure)} {C : Compiled} (hp : K.projB = true) (h : classB on ds = true)
    (hC : emitR eV LcnfProof.PassB.mainName (srcDs ds) K = .ok C) :
    ((Arena.arMod false on (loopMod lp C)).module.funcs.map (·.name)).Nodup ∧
      ∀ fn ∈ (Arena.arMod false on (loopMod lp C)).module.funcs, gepF fn = true → fnW fn = true := by
  obtain ⟨h1, h2, h3, -⟩ := classB_parts h
  have hS : classS LcnfProof.PassB.mainName (srcA ds) = true := by unfold classR at h1; exact (Bool.and_eq_true _ _ ▸ h1).1
  have hK := classR_comp (e := eV) (K := K) hp fresh_eV h1 h2
  obtain ⟨-, p1, p2, p3⟩ := classS_sound (rrd := K.rrd) fresh_eV hS
  have hgate := infer_accepts p1 hp p2 rfl p3
  have hg' := cntGate_sound hgate
  obtain ⟨t1, -⟩ := Gate.classR_text (e := eV) (K := K) (on := on) (lp := lp) hp fresh_eV h1 h2 h3 false C
  have hJ := p1.ju hp (classR_jumps h1)
  have hM := natN_names (dr_names hp p1) (natS_src hS h3)
  have hdr := dr_names hp p1
  rw [srcDs_uq] at hC
  have hX : cntOf eV LcnfProof.PassB.mainName (uqP (srcA ds)) K = _ := cntOf_eq _ _ _ _
  rw [hX] at hK t1
  revert hK t1 hJ
  generalize hXX : cntX List.nil (srcD eV LcnfProof.PassB.mainName (uqP (srcA ds))) LcnfProof.PassB.mainName K = X at *
  intro hK t1 hJ
  have e0 : tableSD false C LcnfProof.PassB.mainName X = tableGR LcnfProof.PassB.mainName X := rfl
  rw [e0] at t1
  have hF := Live.Reu.rcFragR_sound hg'.frag
  have hN : (X.dr.map (·.name)).Nodup := by rw [hdr]; exact p1.nd
  refine ⟨?_, fun fn hfn h4 => ?_⟩
  · have h4 : ((Arena.arMod false on (loopMod lp C)).module.funcs.map (·.name)) = C.module.funcs.map (·.name) := by
      rw [Arena.arMod_funcs, loopMod_funcs, List.map_map, List.map_map]
      refine List.map_congr_left fun g _ => ?_
      show (Middle.Inline.Tag.tagF on (loopFnIf lp g)).name = g.name
      rw [Middle.Inline.Tag.tagF_name, loopFnIf_name]
    rw [h4]
    exact emit_nodup hX hgate hC
  · rcases route_table (on := on) (lp := lp) hX hgate hC t1 fn hfn with ⟨h5, -⟩ | rfl | rfl | rfl | ⟨q, hq, rfl, -⟩
    · exact fnW_decl h5
    · exact counts_W.1
    · exact counts_W.2.1
    · exact counts_W.2.2
    · exact table_fnW hF hN hK hJ hM q hq h4

/-- **The check `modW` for a program of the class**, for the module with its own number functions. -/
theorem modW_class {r : Route} {ds : Array (Decl .impure)} {C : Compiled} (hd : r.direct = false) (hp : r.kind.projB = true)
    (h : classB r.natTag ds = true) (hC : emitR eV LcnfProof.PassB.mainName (srcDs ds) r.kind = .ok C)
    (hg : gepB (bigC r.direct r.natTag r.loops C).module = true) : modW (bigC r.direct r.natTag r.loops C).module = true := by
  obtain ⟨k1, k2⟩ := route_fnW (lp := r.loops) hp h hC
  rw [hd] at hg ⊢
  have hfs : (bigC false r.natTag r.loops C).module.funcs = ((Arena.arMod false r.natTag (loopMod r.loops C)).module.funcs.filter
      fun f => !((ownFns ++ Big.ownDecls).any fun g => g.name == f.name)) ++ (ownFns ++ Big.ownDecls) := rfl
  unfold gepB at hg
  unfold modW
  rw [hfs] at hg ⊢
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨k1.sublist (List.filter_sublist.map _), own_nodup, fun s hs t ht e => ?_⟩
    subst e
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hs
    obtain ⟨g, hgm, h5⟩ := List.mem_map.1 ht
    have h6 := (List.mem_filter.1 hfn).2
    rw [Bool.not_eq_true', List.any_eq_false] at h6
    exact h6 g hgm (by simpa using h5)
  · refine List.all_eq_true.2 fun fn hfn => ?_
    have h4 := List.all_eq_true.1 hg fn hfn
    rcases List.mem_append.1 hfn with hfn | hfn
    · exact k2 fn (List.mem_filter.1 hfn).1 h4
    · exact List.all_eq_true.1 own_W fn hfn

/-- **The same for the module that calls Lean's number functions.** -/
theorem modW_small {r : Route} {ds : Array (Decl .impure)} {C : Compiled} (hd : r.direct = false) (hp : r.kind.projB = true)
    (h : classB r.natTag ds = true) (hC : emitR eV LcnfProof.PassB.mainName (srcDs ds) r.kind = .ok C)
    (hg : gepB (Middle.Inline.Dir.modD r.direct r.natTag r.loops C).module = true) : modW (Middle.Inline.Dir.modD r.direct r.natTag r.loops C).module = true := by
  obtain ⟨k1, k2⟩ := route_fnW (lp := r.loops) hp h hC
  rw [hd] at hg ⊢
  have hfs : (Middle.Inline.Dir.modD false r.natTag r.loops C).module.funcs = (Arena.arMod false r.natTag (loopMod r.loops C)).module.funcs := by
    rw [Arena.arMod_funcs, Middle.Inline.Dir.modD_off, RcTag.natTag_funcs]; rfl
  unfold gepB at hg
  unfold modW
  rw [hfs] at hg ⊢
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨k1, List.all_eq_true.2 fun fn hfn => k2 fn hfn (List.all_eq_true.1 hg fn hfn)⟩

end Middle.Inline.Accept
