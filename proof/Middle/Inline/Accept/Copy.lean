import Middle.Inline.Accept.Scope
import Middle.Inline.Accept.Repair
import Middle.Inline.Arr.Copy

/-!
# The copies of shared constants

The pass P5 of the front (`globDsP`) gives a constant that is made once to the functions as a parameter, and writes each use of it as the copy `let x := y`, an application
without arguments. The emitter has no code for it. The passes on λpure remove the copies; without them the program is refused (`Accept/CopyTest.lean`).

`Arr.Copy.cpDs` is the proved pass that removes them (`cpDs_num`: the program returns the same number). This file: **`class_of_copy`**, a program of the shape of the front,
with the scope check that admits copies (`scP true`), is of the class after `cpDs`. The bounds are those of the program with its copies.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler hiding fresh
open PureVeir.Proof.RcMain hiding okC
open PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink PureVeir.Proof.RcMain.Gate
open Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.PassB (mainName)
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.Inline.Arr.Copy

namespace Middle.Inline.Accept

/-! ## The translation of the operations on `Nat` and the removal of copies commute -/

theorem isCopy_wrap (v : LetValue .impure) : isCopy (wrapLV v) = isCopy v := by cases v <;> rfl

theorem cpLV_wrap (σ : Su) (v : LetValue .impure) : cpLV σ (wrapLV v) = wrapLV (cpLV σ v) := by cases v <;> rfl

mutual
theorem cpC_wrap : ∀ (c : Code .impure) (σ : Su), cpC σ (wrapC c) = wrapC (cpC σ c) ∧ okC σ (wrapC c) = okC σ c
  | .let d k, σ => by
    simp only [wrapC, cpC, okC, isCopy_wrap, cpLV_wrap]
    cases isCopy d.value with
    | some y => exact cpC_wrap k _
    | none => simp only [wrapC, (cpC_wrap k _).1, (cpC_wrap k _).2, and_self]
  | .jp (.mk j b ps t v) k, σ => by
    simp only [wrapC, cpC, okC, (cpC_wrap k _).1, (cpC_wrap k _).2, (cpC_wrap v _).1, (cpC_wrap v _).2, and_self]
  | .cases (.mk tn t x ⟨l⟩), σ => by
    simp only [wrapC, wrapAs, cpC, cpAs, okC, okAs, (cpAl_wrap l σ).1, (cpAl_wrap l σ).2, and_self]
  | .uset _ _ _ k _, σ => by simp only [wrapC, cpC, okC, (cpC_wrap k _).1, (cpC_wrap k _).2, and_self]
  | .sset _ _ _ _ _ k _, σ => by simp only [wrapC, cpC, okC, (cpC_wrap k _).1, (cpC_wrap k _).2, and_self]
  | .inc _ _ _ _ _ _, _ => by simp [wrapC, cpC, okC]
  | .dec _ _ _ _ _ _ _, _ => by simp [wrapC, cpC, okC]
  | .jmp _ _, _ => by simp [wrapC, cpC, okC]
  | .return _, _ => by simp [wrapC, cpC, okC]
  | .unreach _, _ => by simp [wrapC, cpC, okC]
  | .fun _ _ h, _ => nomatch h
  | .oset _ _ _ _ _, _ => by simp [wrapC, cpC, okC]
  | .setTag _ _ _ _, _ => by simp [wrapC, cpC, okC]
  | .del _ _ _, _ => by simp [wrapC, cpC, okC]

theorem cpAl_wrap : ∀ (l : List (Alt .impure)) (σ : Su), cpAl σ (wrapAl l) = wrapAl (cpAl σ l) ∧ okAl σ (wrapAl l) = okAl σ l
  | .nil, _ => by simp [wrapAl, cpAl, okAl]
  | .cons a l, σ => by
    simp only [wrapAl, cpAl, okAl, (cpA_wrap a σ).1, (cpA_wrap a σ).2, (cpAl_wrap l σ).1, (cpAl_wrap l σ).2, and_self]

theorem cpA_wrap : ∀ (a : Alt .impure) (σ : Su), cpA σ (wrapA a) = wrapA (cpA σ a) ∧ okA σ (wrapA a) = okA σ a
  | .ctorAlt _ c _, σ => by simp only [wrapA, cpA, okA, (cpC_wrap c σ).1, (cpC_wrap c σ).2, and_self]
  | .default c, σ => by simp only [wrapA, cpA, okA, (cpC_wrap c σ).1, (cpC_wrap c σ).2, and_self]
  | .alt _ _ _ h, _ => nomatch h
end

theorem cpDecl_wrap (d : Decl .impure) : cpDecl (wrapDecl d) = wrapDecl (cpDecl d) := by
  unfold cpDecl wrapDecl
  cases hv : d.value with
  | code b => simp only [(cpC_wrap b _).1]
  | extern e => rfl

theorem okDecl_wrap (d : Decl .impure) : okDecl (wrapDecl d) = okDecl d := by
  unfold okDecl wrapDecl
  cases hv : d.value with
  | code b => simp only [(cpC_wrap b _).2]
  | extern e => rfl

/-- The wrappers have no copies. -/
theorem cp_wrapper (g : Name) : cpDecl (wrapper g) = wrapper g := by
  have hm : ∀ l : List FVarId, cpArgs List.nil (LcnfProof.PassB.args l) = LcnfProof.PassB.args l := by
    intro l
    have h : ∀ a : Arg .impure, cpArg List.nil a = a := fun a => by cases a <;> rfl
    unfold cpArgs
    rw [show cpArg List.nil = id from funext h, Array.map_id]
  unfold wrapper
  split
  · simp [cpDecl, LcnfProof.PassB.mkDecl, wrapBodyB, cpC, isCopy, cpLV, del, cpAs, cpAl, cpA, boolAlt, ap, hm]
  · simp [cpDecl, LcnfProof.PassB.mkDecl, wrapBody, cpC, isCopy, cpLV, del, ap, hm]

/-- **The module's program after the removal of copies.** -/
theorem wrapDs_cp (ds : Array (Decl .impure)) : wrapDs (ds.map cpDecl) = (wrapDs ds).map cpDecl := by
  unfold wrapDs
  rw [List.map_append, Array.toList_map, List.map_map, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left fun d _ => (cpDecl_wrap d).symm
  · exact List.map_congr_left fun g _ => (cp_wrapper g).symm

/-! ## The scope after the removal -/

/-- The variables of the source are in scope under their new names; a label has its old name. -/
structure Rl (σ : Su) (T T' : TEnv) (K K' : JAr) : Prop where
  ty : ∀ x t, T.find x = some t → T'.find (ap σ x) = some t
  lb : ∀ j n, K j = some n → ap σ j = j ∧ K' j = some n

theorem find_cons (x y : FVarId) (t : RTy) (T : TEnv) : TEnv.find (List.cons (x, t) T) y = if x = y then some t else T.find y := by
  unfold TEnv.find
  rw [List.find?_cons]
  by_cases h : x = y
  · simp [h]
  · have : (x == y) = false := by simpa using h
    simp [this, h]

theorem Rl.cons {σ : Su} {T T' : TEnv} {K K' : JAr} (h : Rl σ T T' K K') {x : FVarId} (hx : fresh x σ = true) (t : RTy) :
    Rl (del x σ) (List.cons (x, t) T) (List.cons (x, t) T') (off1 K x) (off1 K' x) := by
  refine ⟨fun y u hy => ?_, fun j n hj => ?_⟩
  · rw [find_cons] at hy
    split at hy
    · rename_i e; subst e
      rw [ap_del_self, find_cons]; simpa using hy
    · rename_i e
      rw [ap_del e, find_cons, ite_eq_right (ap_ne e hx)]
      exact h.ty y u hy
  · unfold off1 JAr.off at hj ⊢
    split at hj
    · cases hj
    · rename_i hc
      have e : x ≠ j := by rintro rfl; exact hc (by simp)
      rw [ap_del e, ite_eq_right hc]
      exact h.lb j n hj

theorem Rl.copy {σ : Su} {T T' : TEnv} {K K' : JAr} (h : Rl σ T T' K K') {x y : FVarId} {t : RTy} (hy : T.find y = some t) :
    Rl (List.cons (x, ap σ y) (del x σ)) (List.cons (x, t) T) T' (off1 K x) K' := by
  refine ⟨fun z u hz => ?_, fun j n hj => ?_⟩
  · rw [find_cons] at hz
    split at hz
    · rename_i e; subst e; cases hz
      rw [ap]; simp only [beq_self_eq_true, ite_true]
      exact h.ty y _ hy
    · rename_i e
      have e' : (x == z) = false := by simpa using e
      rw [ap, e']
      simp only [Bool.false_eq_true, ite_false]
      rw [ap_del e]; exact h.ty z u hz
  · unfold off1 JAr.off at hj
    split at hj
    · cases hj
    · rename_i hc
      have e : x ≠ j := by rintro rfl; exact hc (by simp)
      have e' : (x == j) = false := by simpa using e
      rw [ap, e']
      simp only [Bool.false_eq_true, ite_false]
      rw [ap_del e]; exact h.lb j n hj

theorem tParams_cons (T : TEnv) (p : FVarId) (ps : List FVarId) : tParams T (List.cons p ps) = tParams (List.cons (p, .obj) T) ps := by
  unfold tParams; simp

theorem off_cons (K : JAr) (p : FVarId) (ps : List FVarId) : K.off (List.cons p ps) = (off1 K p).off ps := by
  funext i
  unfold off1 JAr.off
  by_cases h1 : i = p <;> by_cases h2 : i ∈ ps <;> simp [h1, h2]

theorem off_nil (K : JAr) : K.off List.nil = K := by funext i; simp [JAr.off]

theorem Rl.params : ∀ {ps : List FVarId} {σ : Su} {T T' : TEnv} {K K' : JAr}, Rl σ T T' K K' → freshAll ps σ = true →
    Rl (delAll ps σ) (tParams T ps) (tParams T' ps) (K.off ps) (K'.off ps)
  | .nil, _, _, _, _, _, h, _ => by rw [off_nil, off_nil]; exact h
  | .cons p ps, _, _, _, _, _, h, hf => by
    rw [freshAll, Bool.and_eq_true] at hf
    rw [tParams_cons, tParams_cons, off_cons, off_cons]
    exact Rl.params (h.cons hf.1 .obj) hf.2

theorem find_filter (j x : FVarId) (T : TEnv) : TEnv.find (T.filter fun q => q.1 != j) x = if x = j then none else T.find x := by
  unfold TEnv.find
  rw [List.find?_filter]
  split
  · rename_i e; subst e
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro q _; simp
  · rename_i e
    congr 2
    funext q
    by_cases h : q.1 = x
    · simp [h, e]
    · have : (q.1 == x) = false := by simpa using h
      simp [this]

theorem Rl.label {σ : Su} {T T' : TEnv} {K K' : JAr} (h : Rl σ T T' K K') {j : FVarId} (hj : fresh j σ = true) (n : Nat) :
    Rl (del j σ) (T.filter fun q => q.1 != j) (T'.filter fun q => q.1 != j) (K.on j n) (K'.on j n) := by
  refine ⟨fun x t hx => ?_, fun i m hi => ?_⟩
  · rw [find_filter] at hx
    split at hx
    · cases hx
    · rename_i e
      rw [ap_del (Ne.symm e), find_filter, ite_eq_right (Ne.symm (ap_ne (Ne.symm e) hj))]
      exact h.ty x t hx
  · unfold JAr.on at hi ⊢
    by_cases e : i = j
    · subst e
      rw [ap_del_self]
      refine ⟨rfl, ?_⟩
      simpa using hi
    · have e' : (i == j) = false := by simpa using e
      rw [e'] at hi ⊢
      rw [ap_del (Ne.symm e)]
      exact h.lb i m hi

theorem Rl.args {σ : Su} {T T' : TEnv} {K K' : JAr} (h : Rl σ T T' K K') {as : Array (Arg .impure)} (ha : allObj T as = true) :
    allObj T' (cpArgs σ as) = true := by
  refine List.all_eq_true.2 fun a hm => ?_
  unfold cpArgs at hm
  rw [Array.toList_map] at hm
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
  have h1 := of_decide_eq_true (List.all_eq_true.1 ha b hb)
  refine decide_eq_true ?_
  cases b with
  | fvar x => exact h.ty x _ h1
  | erased => exact h1
  | type _ hh => nomatch hh

theorem cpArgs_size (σ : Su) (as : Array (Arg .impure)) : (cpArgs σ as).size = as.size := by unfold cpArgs; exact Array.size_map ..

theorem Rl.val {σ : Su} {T T' : TEnv} {K K' : JAr} (h : Rl σ T T' K K') {t : RTy} {v : LetValue .impure} (hv : scV true T t v = true)
    (hc : isCopy v = none) : scV false T' t (cpLV σ v) = true := by
  cases v with
  | oproj i x hh =>
    simp only [scV, cpLV, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    exact ⟨h.ty _ _ hv.1, hv.2⟩
  | ctor i as hh =>
    simp only [scV, cpLV, Bool.and_eq_true, cpArgs_size] at hv ⊢
    exact ⟨⟨⟨⟨h.args hv.1.1.1.1, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
  | erased => exact hv
  | lit l => cases l <;> exact hv
  | fap f as hh =>
    simp only [scV, cpLV] at hv ⊢
    rw [Bool.and_eq_true] at hv ⊢
    exact ⟨h.args hv.1, hv.2⟩
  | pap f as hh =>
    simp only [scV, cpLV, Bool.and_eq_true] at hv ⊢
    exact ⟨h.args hv.1, hv.2⟩
  | fvar g as =>
    simp only [scV, cpLV, Bool.and_eq_true, Bool.true_and, Bool.false_and, Bool.or_false, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, cpArgs_size] at hv ⊢
    refine ⟨⟨⟨h.ty _ _ hv.1.1.1, h.args hv.1.1.2⟩, hv.1.2.resolve_right fun e => ?_⟩, hv.2⟩
    obtain ⟨l⟩ := as
    cases l with
    | nil => cases hc
    | cons => simp at e
  | _ => cases hv

theorem isCopy_some {v : LetValue .impure} {y : FVarId} (h : isCopy v = some y) : v = .fvar y ⟨List.nil⟩ := by
  unfold isCopy at h
  split at h
  · cases h; rfl
  · cases h

theorem cpA_tag (σ : Su) (a : Alt .impure) : ctorTag? (cpA σ a) = ctorTag? a := by cases a <;> rfl

theorem cpAl_tags (σ : Su) (l : List (Alt .impure)) : (cpAl σ l).map ctorTag? = l.map ctorTag? := by
  rw [cpAl_map, List.map_map]
  exact List.map_congr_left fun a _ => cpA_tag σ a

theorem all_cpAl {p : Option Nat → Bool} {q : Alt .impure → Bool} (hq : ∀ a, q a = p (ctorTag? a)) (σ : Su) (l : List (Alt .impure)) :
    (cpAl σ l).all q = l.all q := by
  rw [cpAl_map, List.all_map]
  congr 1
  funext a
  show q (cpA σ a) = q a
  rw [hq, hq, cpA_tag]

theorem scX_cp (tn : Name) (σ : Su) (l : List (Alt .impure)) (o : Option RTy) : scX tn (cpAl σ l) o = scX tn l o := by
  cases o with
  | none => rfl
  | some t =>
    cases t with
    | obj => rfl
    | u w =>
      unfold scX RcMain.tagsB
      dsimp only
      congr 1
      · exact all_cpAl (p := fun o => match o with | some k => decide (k < 2 ^ w) | none => true) (fun a => by cases ctorTag? a <;> rfl) σ l
      · exact all_cpAl (p := fun o => match o with | some k => decide (k < 2 ^ 63) && decide (k ≠ 250) | none => true)
          (fun a => by unfold RcBig.tagNB; cases ctorTag? a <;> rfl) σ l

mutual
/-- **The code without its copies is in scope.** -/
theorem sc_cp : ∀ (c : Code .impure) (σ : Su) (T T' : TEnv) (K K' : JAr), Rl σ T T' K K' → okC σ c = true → scC true T K c = true →
    scC false T' K' (cpC σ c) = true
  | .let d k, σ, T, T', K, K', h, ho, hs => by
    rw [scC] at hs
    rw [okC] at ho
    split at hs
    · rename_i t ht
      rw [Bool.and_eq_true] at hs
      rw [cpC]
      cases hc : isCopy d.value with
      | some y =>
        rw [hc] at ho
        have hv := hs.1
        rw [isCopy_some hc] at hv
        simp only [scV, Bool.and_eq_true, decide_eq_true_eq] at hv
        have hs2 := hs.2
        rw [hv.2] at hs2
        exact sc_cp k _ _ _ _ _ (h.copy hv.1.1.1) ho hs2
      | none =>
        rw [hc] at ho
        have ho : (fresh d.fvarId σ && okC (del d.fvarId σ) k) = true := ho
        rw [Bool.and_eq_true] at ho
        show scC false T' K' (.let { d with value := cpLV σ d.value } (cpC (del d.fvarId σ) k)) = true
        rw [scC]
        simp only [ht, Bool.and_eq_true]
        exact ⟨h.val hs.1 hc, sc_cp k _ _ _ _ _ (h.cons ho.1 t) ho.2 hs.2⟩
    · cases hs
  | .jp (.mk j b ps t v) k, σ, T, T', K, K', h, ho, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [okC, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ho
    rw [cpC, scC, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hs.1.1, sc_cp v _ _ _ _ _ (h.params ho.1.1.1) ho.1.1.2 hs.1.2⟩, sc_cp k _ _ _ _ _ (h.label ho.1.2 ps.size) ho.2 hs.2⟩
  | .cases (.mk tn t x ⟨l⟩), σ, T, T', K, K', h, ho, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [okC, okAs] at ho
    rw [cpC, cpAs, scC, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, scAl_cp l σ T T' K K' h ho hs.2⟩
    · have h1 := hs.1.1
      cases hx : T.find x with
      | none => rw [hx] at h1; cases h1
      | some u =>
        rw [hx] at h1
        rw [h.ty x u hx]
        exact (scX_cp tn σ l (some u)).trans h1
    · have h1 := of_decide_eq_true hs.1.2
      refine decide_eq_true ?_
      show ((cpAl σ l).map ctorTag?).Nodup
      rw [cpAl_tags]; exact h1
  | .uset _ _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .jmp j as, σ, T, T', K, K', h, _, hs => by
    rw [scC, Bool.and_eq_true] at hs
    obtain ⟨h1, h2⟩ := h.lb j _ (of_decide_eq_true hs.1)
    rw [cpC, scC, Bool.and_eq_true, h1, cpArgs_size]
    exact ⟨decide_eq_true h2, h.args hs.2⟩
  | .return x, σ, T, T', K, K', h, _, hs => by
    rw [scC] at hs
    rw [cpC, scC]
    exact decide_eq_true (h.ty x _ (of_decide_eq_true hs))
  | .unreach _, _, _, _, _, _, _, _, _ => by simp [cpC, scC]
  | .fun _ _ h, _, _, _, _, _, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, _, _, _, _, _, h => by simp [scC] at h

theorem scAl_cp : ∀ (l : List (Alt .impure)) (σ : Su) (T T' : TEnv) (K K' : JAr), Rl σ T T' K K' → okAl σ l = true → scAl true T K l = true →
    scAl false T' K' (cpAl σ l) = true
  | .nil, _, _, _, _, _, _, _, _ => by rw [cpAl, scAl]
  | .cons a l, σ, T, T', K, K', h, ho, hs => by
    rw [scAl, Bool.and_eq_true] at hs
    rw [okAl, Bool.and_eq_true] at ho
    rw [cpAl, scAl, Bool.and_eq_true]
    exact ⟨scA_cp a σ T T' K K' h ho.1 hs.1, scAl_cp l σ T T' K K' h ho.2 hs.2⟩

theorem scA_cp : ∀ (a : Alt .impure) (σ : Su) (T T' : TEnv) (K K' : JAr), Rl σ T T' K K' → okA σ a = true → scA true T K a = true →
    scA false T' K' (cpA σ a) = true
  | .ctorAlt _ c _, σ, T, T', K, K', h, ho, hs => sc_cp c σ T T' K K' h ho hs
  | .default c, σ, T, T', K, K', h, ho, hs => sc_cp c σ T T' K K' h ho hs
  | .alt _ _ _ h, _, _, _, _, _, _, _, _ => nomatch h
end

/-! ## The calls, the size, the constructors and the shape -/

/-- What the removal of copies keeps, for a list of calls, a size, the bound on constructors and the shape. -/
structure Kp (P P' : IProg) (c c' : Code .impure) : Prop where
  eff : effC c' = effC c
  work : (workC c').length ≤ (workC c).length
  ct : ctC c = true → ctC c' = true
  sh : shC P c → shC P' c'

theorem effL_cp (σ : Su) (v : LetValue .impure) : effL (cpLV σ v) = effL v := by cases v <;> rfl
theorem workV_cp (σ : Su) (v : LetValue .impure) : (workV (cpLV σ v)).length ≤ (workV v).length := by
  cases v <;> exact Nat.le_refl _
theorem ctV_cp (σ : Su) (v : LetValue .impure) : ctV (cpLV σ v) = ctV v := by cases v <;> rfl

/-- The declarations of the two programs have the same number of parameters. -/
def SameP (P P' : IProg) : Prop := (∀ f d, P.decl? f = some d → ∃ d', P'.decl? f = some d' ∧ d'.params = d.params) ∧ ∀ f, P.decl? f = none → P'.decl? f = none

theorem shV_cp {P P' : IProg} (hP : SameP P P') (σ : Su) {e : Lean.Expr} {v : LetValue .impure} (h : shV P e v) : shV P' e (cpLV σ v) := by
  cases v with
  | fap f as hh =>
    rcases h with ⟨d, h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · obtain ⟨d', h5, h6⟩ := hP.1 f d h1
      exact .inl ⟨d', h5, by rw [cpArgs_size, h6]; exact h2, h3⟩
    · exact .inr ⟨hP.2 f h1, h2, h3, fun ps rt e => by rw [cpArgs_size]; exact h4 ps rt e⟩
  | pap f as hh =>
    obtain ⟨d, h1, h2⟩ := h
    obtain ⟨d', h5, h6⟩ := hP.1 f d h1
    exact ⟨d', h5, by rw [cpArgs_size, h6]; exact h2⟩
  | lit l => cases l <;> exact h
  | ctor i as hh => exact h
  | _ => trivial

theorem workC_cases_len (tn : Name) (t : Lean.Expr) (x : FVarId) (l : List (Alt .impure)) :
    (workC (.cases (.mk tn t x ⟨l⟩))).length = (l.map fun a => (workC a.getCode).length).sum := by
  have h : workC (.cases (.mk tn t x ⟨l⟩)) = l.flatMap fun a => workC a.getCode := by
    rw [workC]
    simp [List.flatMap_def, Cases.alts]
  rw [h, List.length_flatMap]

/-- The same, for the alternatives of a `match`. -/
structure KpL (P P' : IProg) (l l' : List (Alt .impure)) : Prop where
  eff : l'.flatMap (fun a => effC a.getCode) = l.flatMap fun a => effC a.getCode
  work : (l'.map fun a => (workC a.getCode).length).sum ≤ (l.map fun a => (workC a.getCode).length).sum
  ct : ctAl l = true → ctAl l' = true
  sh : shAl P l → shAl P' l'

mutual
theorem kp_cp {P P' : IProg} (hP : SameP P P') : ∀ (c : Code .impure) (z : Bool) (T : TEnv) (K : JAr) (σ : Su), scC z T K c = true → Kp P P' c (cpC σ c)
  | .let d k, z, T, K, σ, hs => by
    rw [scC] at hs
    split at hs
    · rw [Bool.and_eq_true] at hs
      rw [cpC]
      cases hc : isCopy d.value with
      | some y =>
        have ih := kp_cp hP k z _ _ (List.cons (d.fvarId, ap σ y) (del d.fvarId σ)) hs.2
        refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
        · rw [effC.eq_def (.let d k)]
          simp only [isCopy_some hc, effL, List.nil_append]
          exact ih.eff
        · rw [workC.eq_def (.let d k)]
          simp only [List.length_append]
          exact Nat.le_trans ih.work (Nat.le_add_left _ _)
        · rw [ctC, Bool.and_eq_true] at h; exact ih.ct h.2
        · rw [shC] at h; exact ih.sh h.2
      | none =>
        have ih := kp_cp hP k z _ _ (del d.fvarId σ) hs.2
        show Kp P P' _ (.let { d with value := cpLV σ d.value } (cpC (del d.fvarId σ) k))
        refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
        · rw [effC, effC, ih.eff, effL_cp]
        · rw [workC, workC, List.length_append, List.length_append]
          exact Nat.add_le_add (workV_cp σ _) ih.work
        · rw [ctC, Bool.and_eq_true] at h ⊢; exact ⟨by rw [ctV_cp]; exact h.1, ih.ct h.2⟩
        · rw [shC] at h ⊢; exact ⟨shV_cp hP σ h.1, ih.sh h.2⟩
    · cases hs
  | .jp (.mk j b ps t v) k, z, T, K, σ, hs => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    have ih1 := kp_cp hP v z _ _ (delAll (ps.toList.map (·.fvarId)) σ) hs.1.2
    have ih2 := kp_cp hP k z _ _ (del j σ) hs.2
    rw [cpC]
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · rw [effC, effC]
      show effC (cpC _ k) ++ effC (cpC _ v) = effC k ++ effC v
      rw [ih1.eff, ih2.eff]
    · rw [workC, workC, List.length_append, List.length_append]
      exact Nat.add_le_add ih1.work ih2.work
    · rw [ctC, Bool.and_eq_true] at h ⊢; exact ⟨ih1.ct h.1, ih2.ct h.2⟩
    · rw [shC] at h ⊢; exact ⟨ih1.sh h.1, ih2.sh h.2⟩
  | .cases (.mk tn t x ⟨l⟩), z, T, K, σ, hs => by
    rw [scC, Bool.and_eq_true] at hs
    have ih := kpl_cp hP l z T K σ hs.2
    rw [cpC, cpAs]
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · rw [effC_cases_eq, effC_cases_eq]; exact ih.eff
    · rw [workC_cases_len, workC_cases_len]; exact ih.work
    · rw [ctC, ctAs] at h ⊢; exact ih.ct h
    · rw [shC, shAs] at h ⊢
      refine ⟨h.1.imp id fun h1 a ha k hk => ?_, ih.sh h.2⟩
      have ha : a ∈ cpAl σ l := ha
      rw [cpAl_map] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [cpA_tag] at hk
      exact h1 b hb k hk
  | .uset _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .jmp j as, _, _, _, σ, _ => by
    rw [cpC]
    exact ⟨by rw [effC_jmp, effC_jmp], by simp [workC], fun _ => by simp [ctC], fun _ => by simp [shC]⟩
  | .return x, _, _, _, σ, _ => by
    rw [cpC]
    exact ⟨by rw [effC_ret, effC_ret], by simp [workC], fun _ => by simp [ctC], fun _ => by simp [shC]⟩
  | .unreach _, _, _, _, σ, _ => ⟨by simp [cpC], by simp [cpC], fun _ => by simp [cpC, ctC], fun _ => by simp [cpC, shC]⟩
  | .fun _ _ h, _, _, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, _, _, h => by simp [scC] at h

theorem kpl_cp {P P' : IProg} (hP : SameP P P') : ∀ (l : List (Alt .impure)) (z : Bool) (T : TEnv) (K : JAr) (σ : Su), scAl z T K l = true →
    KpL P P' l (cpAl σ l)
  | .nil, _, _, _, _, _ => ⟨by rw [cpAl], by rw [cpAl], fun _ => by rw [cpAl, ctAl], fun _ => by rw [cpAl, shAl]; trivial⟩
  | .cons a l, z, T, K, σ, hs => by
    rw [scAl, Bool.and_eq_true] at hs
    have ih1 := kpa_cp hP a z T K σ hs.1
    have ih2 := kpl_cp hP l z T K σ hs.2
    rw [cpAl]
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · rw [List.flatMap_cons, List.flatMap_cons, ih1.1.eff, ih2.eff]
    · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact Nat.add_le_add ih1.1.work ih2.work
    · rw [ctAl, Bool.and_eq_true] at h ⊢; exact ⟨ih1.2.1 h.1, ih2.ct h.2⟩
    · rw [shAl] at h ⊢; exact ⟨ih1.2.2 h.1, ih2.sh h.2⟩

theorem kpa_cp {P P' : IProg} (hP : SameP P P') : ∀ (a : Alt .impure) (z : Bool) (T : TEnv) (K : JAr) (σ : Su), scA z T K a = true →
    Kp P P' a.getCode (cpA σ a).getCode ∧ (ctA a = true → ctA (cpA σ a) = true) ∧ (shA P a → shA P' (cpA σ a))
  | .ctorAlt i c hh, z, T, K, σ, hs => by
    have ih := kp_cp hP c z T K σ hs
    rw [cpA]
    exact ⟨ih, fun h => ih.ct h, fun h => ih.sh h⟩
  | .default c, z, T, K, σ, hs => by
    have ih := kp_cp hP c z T K σ hs
    rw [cpA]
    exact ⟨ih, fun h => ih.ct h, fun h => ih.sh h⟩
  | .alt _ _ _ h, _, _, _, _, _ => nomatch h
end

/-! ## The program -/

theorem cpDecl_name (d : Decl .impure) : (cpDecl d).name = d.name := rfl
theorem cpDecl_params (d : Decl .impure) : (cpDecl d).params = d.params := rfl

theorem same_cp (l : List (Decl .impure)) : SameP (IProg.ofDeclsP l) (IProg.ofDeclsP (l.map cpDecl)) := by
  have h : ∀ f, (IProg.ofDeclsP (l.map cpDecl)).decl? f = ((IProg.ofDeclsP l).decl? f).map cpDecl := by
    intro f
    show (l.map cpDecl).find? (fun d => d.name == f) = (l.find? fun d => d.name == f).map cpDecl
    rw [List.find?_map]; rfl
  exact ⟨fun f d hd => ⟨cpDecl d, by rw [h, hd]; rfl, rfl⟩, fun f hd => by rw [h, hd]; rfl⟩

theorem bodyD_cp {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) : (cpDecl d).value = .code (cpC List.nil b) := by
  unfold cpDecl; simp only [hv]

/-- The calls of a function are the same. -/
theorem refsD_cp {z : Bool} {d : Decl .impure} (hs : scD z d = true) : refsD (cpDecl d) = refsD d := by
  unfold refsD
  cases hv : d.value with
  | code b =>
    have h1 := (scD_iff.1 hs).2.2
    unfold bodyD at h1
    rw [hv] at h1
    rw [bodyD_cp hv]
    dsimp only
    rw [(kp_cp (P := IProg.ofDeclsP List.nil) (same_cp List.nil) b z _ _ List.nil h1).eff]
  | extern e => unfold cpDecl; simp only [hv]

theorem refsN_cp {z : Bool} {l : List (Decl .impure)} (hs : ∀ d ∈ l, scD z d = true) (f : Name) : refsN (l.map cpDecl) f = refsN l f := by
  show (match (l.map cpDecl).find? fun d => d.name == f with | some d => refsD d | none => List.nil) =
    match l.find? fun d => d.name == f with | some d => refsD d | none => List.nil
  rw [List.find?_map]
  show (match (l.find? fun d => d.name == f).map cpDecl with | some d => refsD d | none => List.nil) = _
  cases h : l.find? fun d => d.name == f with
  | none => rfl
  | some d => exact refsD_cp (hs d (List.mem_of_find?_eq_some h))

theorem reachL_cp {z : Bool} {l : List (Decl .impure)} (hs : ∀ d ∈ l, scD z d = true) : ∀ (n : Nat) (todo don : List Name),
    reachL (l.map cpDecl) n todo don = reachL l n todo don
  | 0, _, _ => rfl
  | _ + 1, .nil, _ => rfl
  | n + 1, .cons f fs, don => by
    show (if don.contains f = true then reachL (l.map cpDecl) n fs don else reachL (l.map cpDecl) n (refsN (l.map cpDecl) f ++ fs) (List.cons f don)) =
      if don.contains f = true then reachL l n fs don else reachL l n (refsN l f ++ fs) (List.cons f don)
    rw [reachL_cp hs n, reachL_cp hs n, refsN_cp hs]

theorem reachD_cp {z : Bool} {l : List (Decl .impure)} (hs : ∀ d ∈ l, scD z d = true) (r : Name) : reachD r (l.map cpDecl) = reachD r l := by
  show reachL (l.map cpDecl) (((l.map cpDecl).map fun d => (refsD d).length).sum + 2) _ _ = reachL l ((l.map fun d => (refsD d).length).sum + 2) _ _
  rw [reachL_cp hs, List.map_map]
  congr 3
  exact List.map_congr_left fun d hd => by rw [Function.comp, refsD_cp (hs d hd)]

theorem scP_cp {ds : Array (Decl .impure)} (hsh : Sh ds) (hs : scP true ds = true) (ho : ds.all okDecl = true) : scP false (ds.map cpDecl) = true := by
  have hw : ∀ g, okDecl (wrapper g) = true := by
    intro g
    unfold wrapper
    split
    · simp [okDecl, LcnfProof.PassB.mkDecl, wrapBodyB, okC, isCopy, fresh, okAs, okAl, okA, boolAlt, del]
    · simp [okDecl, LcnfProof.PassB.mkDecl, wrapBody, okC, isCopy, fresh]
  have ho' : ∀ d ∈ wrapDs ds, okDecl d = true := by
    intro d hd
    rcases List.mem_append.1 hd with h | h
    · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 h
      rw [okDecl_wrap]
      exact Array.all_eq_true_iff_forall_mem.1 ho d0 (Array.mem_toList_iff.1 hd0)
    · obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
      exact hw g
  unfold scP
  rw [wrapDs_cp]
  refine List.all_eq_true.2 fun d' hd' => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  obtain ⟨h1, h2, h3⟩ := scD_iff.1 (List.all_eq_true.1 hs d hd)
  refine scD_iff.2 ⟨h1, h2, ?_⟩
  have h4 := ho' d hd
  unfold okDecl at h4
  unfold bodyD at h3 ⊢
  obtain ⟨b, hv, -⟩ := hsh.code d hd
  rw [hv] at h3 h4
  rw [bodyD_cp hv]
  exact sc_cp b List.nil _ _ _ _ ⟨fun _ _ h => h, fun _ _ h => ⟨rfl, h⟩⟩ h4 h3

/-- **The removal of copies keeps the shape.** -/
theorem Sh.cp {ds : Array (Decl .impure)} (h : Sh ds) (hs : scP true ds = true) : Sh (ds.map cpDecl) := by
  refine ⟨?_, ?_, fun d' hd' => ?_, fun d' hd' => ?_⟩
  · have h1 := h.names
    rw [wrapDs_cp]
    simp only [namesP2, namesB2, List.map_map, List.all_map, Function.comp_def, cpDecl_name, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    exact h1
  · obtain ⟨d, hd, e, e0⟩ := h.main
    exact ⟨cpDecl d, by rw [wrapDs_cp]; exact List.mem_map_of_mem hd, e, e0⟩
  · rw [wrapDs_cp] at hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    obtain ⟨b, hv, hb⟩ := h.code d hd
    refine ⟨_, bodyD_cp hv, ?_⟩
    have h1 := (scD_iff.1 (List.all_eq_true.1 hs d hd)).2.2
    unfold bodyD at h1
    rw [hv] at h1
    rw [wrapDs_cp]
    exact (kp_cp (same_cp _) b _ _ _ List.nil h1).sh hb
  · rw [wrapDs_cp] at hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact h.root d hd

/-- **A program of the shape of the front, within the bounds and in scope, is of the class after the removal of its copies.** -/
theorem class_of_copy {on : Bool} {ds : Array (Decl .impure)} (h : Sh ds) (hb : boundB ds = true) (hc : ctP ds = true) (hs : scP true ds = true)
    (ho : ds.all okDecl = true) : classB on (cpDs ds) = true := by
  have e : cpDs ds = ds.map cpDecl := by unfold cpDs; exact ite_eq_left ho
  have hs' := scP_cp h hs ho
  have hsc : ∀ d ∈ wrapDs ds, scD true d = true := List.all_eq_true.1 hs
  have hA : srcA ds = wrapDs ds := srcA_of_sc hs
  have hR : reached (ds.map cpDecl) = (reached ds).map cpDecl := by
    unfold reached
    rw [srcA_of_sc hs', hA, wrapDs_cp, reachD_cp hsc]
    unfold keep
    rw [List.filter_map]; rfl
  have hsub : ∀ d ∈ reached ds, d ∈ wrapDs ds := fun d hd => by rw [← hA]; exact (List.mem_filter.1 hd).1
  have key : ∀ d ∈ reached ds, Kp (IProg.ofDeclsP (wrapDs ds)) (IProg.ofDeclsP ((wrapDs ds).map cpDecl)) (bodyD d) (bodyD (cpDecl d)) := by
    intro d hd
    obtain ⟨b, hv, -⟩ := h.code d (hsub d hd)
    have h1 := (scD_iff.1 (hsc d (hsub d hd))).2.2
    unfold bodyD at h1 ⊢
    rw [bodyD_cp hv]
    rw [hv] at h1 ⊢
    exact kp_cp (same_cp _) b _ _ _ List.nil h1
  rw [e]
  refine class_of_sh (h.cp hs) ?_ ?_ hs'
  · unfold boundB at hb ⊢
    rw [Bool.and_eq_true] at hb ⊢
    refine ⟨List.all_eq_true.2 fun d' hd' => ?_, decide_eq_true (Nat.lt_of_le_of_lt ?_ (of_decide_eq_true hb.2))⟩
    · rw [hR] at hd' ⊢
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      have h1 := List.all_eq_true.1 hb.1 d hd
      rw [Bool.or_eq_true] at h1 ⊢
      refine h1.imp (fun h2 => ?_) id
      rw [Bool.not_eq_true'] at h2 ⊢
      rw [← Bool.not_eq_true] at h2 ⊢
      refine fun h3 => h2 ?_
      obtain ⟨d1, hd1, h4⟩ := List.mem_flatMap.1 (List.contains_iff_mem.1 h3)
      obtain ⟨d2, hd2, rfl⟩ := List.mem_map.1 hd1
      refine List.contains_iff_mem.2 (List.mem_flatMap.2 ⟨d2, hd2, ?_⟩)
      rw [← effC_clos, ← (key d2 hd2).eff, effC_clos]
      exact h4
    · rw [hR]
      show (((reached ds).map cpDecl).map fun d => (workC (bodyD d)).length).sum ≤ ((reached ds).map fun d => (workC (bodyD d)).length).sum
      rw [List.map_map]
      exact List.sum_le_sum fun d hd => (key d hd).work
  · unfold ctP
    rw [hR]
    refine List.all_eq_true.2 fun d' hd' => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact (key d hd).ct (List.all_eq_true.1 hc d hd)

end Middle.Inline.Accept
