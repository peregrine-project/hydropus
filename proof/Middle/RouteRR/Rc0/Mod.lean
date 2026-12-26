import Middle.RouteRR.Rc0.Typ
import PureVeir.Proof.RcFront.Main

/-!
# `rcModB` and `rcOutB` for every checked program

`rcModB ds Cs Bs C` asks that every function that the knot runs be a function of the emitted module `C`
with a body. `emit_link` gives the module's function at each symbol of the table; here are the two counting
functions (`incFn_eq`, `decFn_eq`), the bodies (`compileDecl_blocks`) and the conclusions:

* **`rcModB_of_check`**: `rcCheckB` and a successful run of the emitter give `rcModB`;
* **`rcOutB_of_check`**: with `rcTypB_of_check`, they give the whole check `rcOutB` of the emitted module.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure
open Middle.RtHandlers
open Middle.RtHandlers.TypedGen
open PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcFront

namespace Middle.RouteRR.Rc0.Typ

theorem incFn_eq (P : IProg) : incFn P = .ok incFnLit := by kernel_refl

theorem decFn_eq (P : IProg) : decFn P = .ok decFnLit := by kernel_refl

/-- The module of the counted emitter contains `pg_inc` and `pg_dec`. -/
theorem compileProgRC_counting {P : IProg} {roots : List Name} {C : Compiled}
    (h : compileProgRC P roots = .ok C) : incFnLit ∈ C.module.funcs ∧ decFnLit ∈ C.module.funcs := by
  unfold compileProgRC at h
  obtain ⟨C0, -, h⟩ := ex_bind_ok h
  dsimp only at h
  obtain ⟨ar, -, h⟩ := ex_bind_ok h
  obtain ⟨fi, hi, h⟩ := ex_bind_ok h
  obtain ⟨fd, hd, h⟩ := ex_bind_ok h
  cases h
  rw [incFn_eq] at hi; cases hi
  rw [decFn_eq] at hd; cases hd
  exact ⟨List.mem_append_right _ List.mem_cons_self,
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The emitted function of a declaration without a self tail call has a body. -/
theorem compileDecl_blocks {P : IProg} {ms ms' : ModState} {d : Decl .impure} {body : Code .impure}
    {fn : MFunc} (hv : d.value = .code body) (hself : hasSelfTail d.name body = false)
    (h : PureVeir.Compiler.compileDecl P ms d false = .ok (fn, ms')) : fn.blocks.isEmpty = false := by
  unfold PureVeir.Compiler.compileDecl at h
  simp only [hv, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i ps hps
  split at h
  · cases h
  split at h
  · cases h
  rename_i v hrun
  obtain ⟨blocks, ms1⟩ := v
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  obtain ⟨fs, hg, hbl⟩ := runFn_run hrun
  obtain ⟨names, fs1, ms2, hn, h2⟩ := GenM.bind_ok hg
  rw [mapM_fresh_run] at hn; cases hn
  subst hbl
  simp only [hself, ite_false, Bool.false_eq_true] at h2
  obtain ⟨-, new, term, more, e, -, -⟩ := genCode_struct (T := fun _ => default)
    (call := fun _ _ _ => .fail none) (fun _ _ => True) _ body _ _ _ _ h2
  show fs.blocks.toList.isEmpty = false
  rw [e]; simp

theorem primBody_true : natPrimsC.all (fun f => !((primLit f).getD default).blocks.isEmpty) = true := by
  decide +kernel

section
variable {ds : List (Decl .impure)} {Cs Bs : List Name}

/-- Every function of the table has a body. -/
theorem tableC_body (h : rcFragB ds Cs Bs = true) (hc : compB ds = true) :
    ∀ q ∈ tableC ds Cs Bs, q.2.blocks.isEmpty = false := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    obtain ⟨fn, ms', hrun, hfn, -, -⟩ := decl_run h hc hd
    obtain ⟨b, b', -, hb', hself, -, -⟩ := rcDecl_code (frag_decl h hd).2
    show ((compC (progC ds) d).getD default).blocks.isEmpty = false
    rw [hfn]; exact compileDecl_blocks hb' hself hrun
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
    rfl
  rcases List.mem_cons.mp hq with rfl | hq
  · decide
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    simpa using List.all_eq_true.mp primBody_true f (h.1.1.2 f hf)

end

/-- **`rcModB` from the check of the λpure program and one successful run of the emitter.** -/
theorem rcModB_of_check {e : FVarId} {root : Name} {ds : List (Decl .impure)} {C : Compiled}
    (h : rcCheckB e root ds = true) (hC : emitRC0 e root ds = .ok C) :
    rcModB (dsOf e (reachD root ds) ds) (csOf (reachD root ds) ds) (bsOf (reachD root ds) ds) C = true := by
  have G := gateR_sound h
  obtain ⟨hcomp, hlink⟩ := emit_link h hC
  obtain ⟨hi, hd⟩ := compileProgRC_counting hC
  refine List.all_eq_true.mpr fun fn hfn => ?_
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq]
  rcases List.mem_cons.mp hfn with rfl | hfn
  · exact ⟨rfl, _, hi, rfl⟩
  rcases List.mem_cons.mp hfn with rfl | hfn
  · exact ⟨rfl, _, hd, rfl⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hfn
  exact ⟨tableC_body G.frag hcomp q hq, _, List.mem_of_find?_eq_some (hlink q hq), rfl⟩

/-- **The check `rcOutB` of the emitted module holds for every checked program that is emitted.** -/
theorem rcOutB_of_check {e : FVarId} {root : Name} {ds : List (Decl .impure)} {C : Compiled}
    (h : rcCheckB e root ds = true) (hC : emitRC0 e root ds = .ok C) : rcOutB e root ds C = true := by
  unfold rcOutB
  exact Bool.and_eq_true_iff.mpr ⟨rcTypB_of_check h hC, rcModB_of_check h hC⟩

end Middle.RouteRR.Rc0.Typ
