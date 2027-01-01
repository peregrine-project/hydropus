import Middle.Inline.Big.Route

/-!
# The functions that the model runs have their shapes in every built module of the route

`shaped_big` is what the check `rcParsedL` is used for, without a computation on the built module. It needs two checks on the list of functions, `loopChk`
and `rcOutL`, and that the names of the own number functions are free in the emitted module (`ownFreeB`): `addOwn` drops an emitted function with such a name.
`own_name_clash`: this last check is needed, since `mangle` keeps `pg_nat_len`.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM
open Lean Lean.Compiler.LCNF EraseProof
open PureVeir.Impure PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.NumAlloc PureVeir.Proof.Arena PureVeir.Proof.RcTag
open Middle.Inline.Big

namespace Middle.Inline.Checks

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode

variable {d on lp : Bool} {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {C : Compiled}

/-- The names of the own functions are free in the emitted module. It is no theorem: `mangle` keeps `pg_nat_len` (`own_name_clash`). -/
def ownFreeB (C : Compiled) : Bool :=
  C.module.funcs.all fun f => f.blocks.isEmpty || !((NumAlloc.ownFns ++ Middle.Inline.Big.ownDecls).any fun g => g.name == f.name)

/-- A declaration of the program can have the name of an own function, so `ownFreeB` stays a check. -/
theorem own_name_clash : (NumAlloc.ownFns.any fun g => g.name == mangle "pg_nat_len") = true := by decide +kernel

theorem big_mem {f : MFunc} (hn : ownFreeB (arMod false on (loopMod lp (dirMod d applyRCLit inlineDec C))) = true)
    (hf : f ∈ (arMod false on (loopMod lp (dirMod d applyRCLit inlineDec C))).module.funcs) (hb : f.blocks ≠ List.nil) :
    f ∈ (bigC d on lp C).module.funcs := by
  refine List.mem_append_left _ (List.mem_filter.2 ⟨hf, ?_⟩)
  have h := List.all_eq_true.1 hn f hf
  simpa [hb] using h

/-- **The functions of the route have their shapes in every built module**, without `rcParsedL`. -/
theorem shaped_big {b : Built} (hb : buildModule (bigC d on lp C).module = some b) {M : ModuleEnv b.ctx}
    (hM : M.functions = b.functions) (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C)
    (hn : ownFreeB (arMod false on (loopMod lp (dirMod d applyRCLit inlineDec C))) = true)
    (hJ : loopChk lp (tableSD d C root X) = true) (hO : rcOutL false on lp (tableSD d C root X) = true) (fuel : Nat) :
    RcBlink.RcShapedN M Tm (fueled fuel (tableLT false on lp (tableSD d C root X))) := by
  obtain ⟨hl, hi, hd⟩ := dir_linkS (d := d) hX h hC (applyFnRC_eq (progFull ds))
  simp only [rcOutL, Bool.and_eq_true] at hO
  have hty : typedRC (fueled fuel (tableLT false on lp (tableSD d C root X))) = true := by rw [typedRC_fueled]; exact hO.1.1.2
  have hmem : ∀ {f : MFunc}, f ∈ (dirMod d applyRCLit inlineDec C).module.funcs →
      (tagFn on (alcFn false (loopFnIf lp f))).blocks ≠ List.nil → tagFn on (alcFn false (loopFnIf lp f)) ∈ (bigC d on lp C).module.funcs :=
    fun hf hb' => big_mem hn (by
      rw [arMod_funcs, loopMod_funcs, List.map_map]; exact List.mem_map.2 ⟨_, hf, rfl⟩) hb'
  have e1 : tagFn on (alcFn false (loopFnIf lp incFnLit)) = incFnLit := by rw [loopFnIf_inc, alcFn_inc, tagFn_inc]
  have e2 : tagFn on (alcFn false (loopFnIf lp decFnI)) = decFnI := by rw [loopFnIf_dec, alcFn_dec, tagFn_dec]
  have n1 : incFnLit.blocks ≠ List.nil := by decide +kernel
  have n2 : decFnI.blocks ≠ List.nil := by decide +kernel
  have m1 := hmem hi
  rw [e1] at m1
  have m2 := hmem hd
  rw [e2] at m2
  refine ⟨build_shaped hb hM (m1 n1) n1 (callTy_tyFor (inc_typed _)),
    build_shaped hb hM (m2 n2) n2 (callTy_decI _), fun q hq => ?_⟩
  have hc := typed_mem hty hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
  have hbd := List.all_eq_true.1 hO.1.2 q₀ hq₀
  obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq₀
  obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
  obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.1 hq₂
  have h3 := hmem (hl q₃ hq₃)
  rw [(loopChk_sound hJ).2 q₃ hq₃] at h3
  have hne : (tagFn on (alcFn false (inlineDec (loopFnIf lp q₃.2)))).blocks ≠ List.nil := by simpa using hbd
  exact build_shaped hb hM (h3 hne) hne (callTy_tyFor hc)

end Middle.Inline.Checks
