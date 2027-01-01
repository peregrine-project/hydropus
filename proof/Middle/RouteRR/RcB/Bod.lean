import Middle.RouteRR.Rc0.Mod
import PureVeir.Proof.RcBlink.FrontB

/-!
# The bodies of the module with borrowed parameters, for every checked program

`rcOutBB` has three parts: the inline fast path of `pg_dec` applies to every function of the knot's table
(`inlOK`), the functions after it are typed (`typedRC`), and they have a body. The third part is here a
theorem, as `Typ.rcModB_of_check` for `Rc0`:

* `inlineDec_body`: `inlineDec` keeps a body;
* `tableGB_body`: every function of the table has one;
* **`rcOutBB_of_parts`**: `rcCheckBB`, a successful run of the emitter and the first two parts (`rcInlB`)
  give `rcOutBB`.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcLink PureVeir.Proof.RcFront
open PureVeir.Proof.RcBlink
open Middle.RouteRR.Rc0.Typ (frag_decl compileDecl_blocks primBody_true)

namespace Middle.RouteRR.RcB

/-- The inline fast path of `pg_dec` keeps a body. -/
theorem inlineDec_body {f : MFunc} (h : f.blocks.isEmpty = false) :
    (inlineDec f).blocks.isEmpty = false := by
  -- the blocks do not depend on the name, so `inlineDec_head` applies to `pg_dec` too
  have hn : (inlineDec f).blocks = (inlineDec { f with name := "" }).blocks := rfl
  cases hb : f.blocks with
  | nil => rw [hb] at h; cases h
  | cons b bs =>
    obtain ⟨rest, e⟩ := inlineDec_head { f with name := "" } (by simp) (b := b) (bs := bs) hb
    obtain ⟨q, rest', e', -, -⟩ := splitDec_head b.term 0 b.label b.args List.nil b.ops.toList
    rw [hn, e, e']; rfl

section
variable {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}

/-- Every function of the table before the inline fast path has a body. -/
theorem tableB_body (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hc : compBB ds S projB = true) : ∀ q ∈ tableB ds S projB Cs Bs, q.2.blocks.isEmpty = false := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hc d hd)
    simp only [ownProgB, Bool.and_eq_true] at hown
    have h1 := List.all_eq_true.mp hown.1 d hd
    rw [(frag_decl h hd).1] at h1
    show ((compCB (progC ds) S projB d).getD default).blocks.isEmpty = false
    rw [hfn]
    unfold compCB at hfn
    split at hfn
    · rename_i fn' ms' hrun
      cases hfn
      simp only [ownDeclB] at h1
      split at h1
      · rename_i b b' _ hb'
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        exact compileDecl_blocks hb' (by rw [(rcDeclB_params _ _ _).2.2]; exact h1.1.1.2) hrun
      · cases h1
    · cases hfn
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
    rfl
  rcases List.mem_cons.mp hq with rfl | hq
  · decide
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    simpa using List.all_eq_true.mp primBody_true f (h.1.1.2 f hf)

end

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {projB : Bool} {C : Compiled}

theorem tableGB_body (h : rcCheckBB e root ds projB = true) (hC : emitRCB0 e root ds projB = .ok C) :
    ∀ q ∈ tableGB e root ds projB, q.2.blocks.isEmpty = false := by
  obtain ⟨h1, h2, -⟩ := rcCheckBB_sound h
  exact tableB_body (gateR_sound h1).frag h2 (emit_linkB h hC).1

/-- The part of `rcOutBB` that is evaluated: the inline fast path applies to every function, and the
functions after it are typed. -/
def rcInlB (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) : Bool :=
  (tableGB e root ds projB).all (fun q => inlOK q.2) && typedRC (fueled 0 (tableIB e root ds projB))

/-- **`rcOutBB` from the check of the λpure program, one successful run of the emitter and `rcInlB`.** -/
theorem rcOutBB_of_parts (h : rcCheckBB e root ds projB = true) (hC : emitRCB0 e root ds projB = .ok C)
    (hi : rcInlB e root ds projB = true) : rcOutBB e root ds projB = true := by
  unfold rcOutBB
  refine Bool.and_eq_true_iff.mpr ⟨hi, List.all_eq_true.mpr fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  simp only [Bool.not_eq_true']
  exact inlineDec_body (tableGB_body h hC q' hq')

end Middle.RouteRR.RcB
