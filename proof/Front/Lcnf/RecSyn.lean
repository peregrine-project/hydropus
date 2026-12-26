import LcnfProof.Keq.InstUnused
import LcnfProof.Keq.Impl
import EraseProof.Relation.Inst
import EraseProof.Bridge.Basic
import EraseProof.Bridge.Weak

/-!
# Minor premises that ignore their induction hypotheses (syntax)

A minor premise of a recursor takes the fields of its constructor and then the induction
hypotheses. `ihFreeB n r M`: `M` is `n` λs (the fields) over `r` λs (the induction hypotheses)
whose bound variables occur nowhere below their binders. Then β of `M` on fields and induction
hypotheses does not depend on the induction hypotheses (`betaN_ihFree`).

The `casesOn` alternative of such a minor is its η-expansion over the fields with numerals in
place of the induction hypotheses: `etaAlt n M Ds = fun x₁ … xₙ => M x₁ … xₙ Ds`; β of it on the
fields is `M` applied to the fields and `Ds` (`betaN_etaAlt`).
-/

open Lean

namespace Middle.LcnfInit.RootRecSyn

open LcnfProof.Keq

/-! ## Loose bound variables under lifting and instantiation -/

/-- Lifting by `d` above `s` leaves no loose variable in `[s, s + d)`. -/
theorem bvarFree_liftGen : ∀ (a : Expr) (s d j : Nat), s ≤ j → j < s + d →
    bvarFree (a.liftLooseBVars' s d) j = true
  | .bvar i, s, d, j, h1, h2 => by
    simp only [Expr.liftLooseBVars', bvarFree, bne_iff_ne, ne_eq]
    split <;> omega
  | .app f x, s, d, j, h1, h2 => by
    simp only [Expr.liftLooseBVars', bvarFree, Bool.and_eq_true]
    exact ⟨bvarFree_liftGen f s d j h1 h2, bvarFree_liftGen x s d j h1 h2⟩
  | .lam _ t b _, s, d, j, h1, h2 => by
    simp only [Expr.liftLooseBVars', bvarFree, Bool.and_eq_true]
    exact ⟨bvarFree_liftGen t s d j h1 h2, bvarFree_liftGen b (s + 1) d (j + 1) (by omega) (by omega)⟩
  | .forallE _ t b _, s, d, j, h1, h2 => by
    simp only [Expr.liftLooseBVars', bvarFree, Bool.and_eq_true]
    exact ⟨bvarFree_liftGen t s d j h1 h2, bvarFree_liftGen b (s + 1) d (j + 1) (by omega) (by omega)⟩
  | .letE _ t v b _, s, d, j, h1, h2 => by
    simp only [Expr.liftLooseBVars', bvarFree, Bool.and_eq_true]
    exact ⟨⟨bvarFree_liftGen t s d j h1 h2, bvarFree_liftGen v s d j h1 h2⟩,
      bvarFree_liftGen b (s + 1) d (j + 1) (by omega) (by omega)⟩
  | .mdata _ e, s, d, j, h1, h2 => by
    simp only [Expr.liftLooseBVars', bvarFree]
    exact bvarFree_liftGen e s d j h1 h2
  | .proj _ _ e, s, d, j, h1, h2 => by
    simp only [Expr.liftLooseBVars', bvarFree]
    exact bvarFree_liftGen e s d j h1 h2
  | .const .., _, _, _, _, _ | .sort _, _, _, _, _, _ | .fvar _, _, _, _, _, _
  | .mvar _, _, _, _, _, _ | .lit _, _, _, _, _, _ => by simp [Expr.liftLooseBVars', bvarFree]

/-- Instantiating a variable above `j` keeps `j` free. -/
theorem bvarFree_inst (a : Expr) : ∀ (e : Expr) (d j : Nat), j < d → bvarFree e j = true →
    bvarFree (e.instantiate1' a d) j = true
  | .bvar i, d, j, hj, h => by
    simp only [bvarFree, bne_iff_ne, ne_eq] at h
    simp only [Expr.instantiate1']
    split
    · simp [bvarFree]; omega
    · split
      · exact bvarFree_liftGen a 0 d j (Nat.zero_le _) (by omega)
      · simp [bvarFree]; omega
  | .app f x, d, j, hj, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', bvarFree, Bool.and_eq_true]
    exact ⟨bvarFree_inst a f d j hj h.1, bvarFree_inst a x d j hj h.2⟩
  | .lam _ t b _, d, j, hj, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', bvarFree, Bool.and_eq_true]
    exact ⟨bvarFree_inst a t d j hj h.1, bvarFree_inst a b (d + 1) (j + 1) (by omega) h.2⟩
  | .forallE _ t b _, d, j, hj, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', bvarFree, Bool.and_eq_true]
    exact ⟨bvarFree_inst a t d j hj h.1, bvarFree_inst a b (d + 1) (j + 1) (by omega) h.2⟩
  | .letE _ t v b _, d, j, hj, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', bvarFree, Bool.and_eq_true]
    exact ⟨⟨bvarFree_inst a t d j hj h.1.1, bvarFree_inst a v d j hj h.1.2⟩,
      bvarFree_inst a b (d + 1) (j + 1) (by omega) h.2⟩
  | .mdata _ e, d, j, hj, h => by
    simp only [bvarFree] at h
    simp only [Expr.instantiate1', bvarFree]
    exact bvarFree_inst a e d j hj h
  | .proj _ _ e, d, j, hj, h => by
    simp only [bvarFree] at h
    simp only [Expr.instantiate1', bvarFree]
    exact bvarFree_inst a e d j hj h
  | .const .., _, _, _, _ | .sort _, _, _, _, _ | .fvar _, _, _, _, _
  | .mvar _, _, _, _, _ | .lit _, _, _, _, _ => by simp [Expr.instantiate1', bvarFree]

/-! ## Minors that ignore their induction hypotheses -/

/-- `M` is `n` λs over `r` λs whose bound variables do not occur below their binders. -/
def ihFreeB : Nat → Nat → Expr → Bool
  | n + 1, r, .lam _ _ b _ => ihFreeB n r b
  | 0, r + 1, .lam _ _ b _ => bvarFree b 0 && ihFreeB 0 r b
  | 0, 0, _ => true
  | _, _, _ => false

/-- The shape is kept by instantiation at any depth. -/
theorem ihFreeB_inst (a : Expr) : ∀ (n r : Nat) (M : Expr) (d : Nat), ihFreeB n r M = true →
    ihFreeB n r (M.instantiate1' a d) = true
  | n + 1, r, .lam _ _ b _, d, h => by
    simp only [ihFreeB] at h
    simp only [Expr.instantiate1', ihFreeB]
    exact ihFreeB_inst a n r b (d + 1) h
  | 0, r + 1, .lam _ _ b _, d, h => by
    simp only [ihFreeB, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', ihFreeB, Bool.and_eq_true]
    exact ⟨bvarFree_inst a b (d + 1) 0 (by omega) h.1, ihFreeB_inst a 0 r b (d + 1) h.2⟩
  | 0, 0, M, d, _ => by simp [ihFreeB]
  | n + 1, r, .bvar _, _, h | n + 1, r, .app .., _, h | n + 1, r, .forallE .., _, h
  | n + 1, r, .letE .., _, h | n + 1, r, .mdata .., _, h | n + 1, r, .proj .., _, h
  | n + 1, r, .const .., _, h | n + 1, r, .sort _, _, h | n + 1, r, .fvar _, _, h
  | n + 1, r, .mvar _, _, h | n + 1, r, .lit _, _, h => by simp [ihFreeB] at h
  | 0, r + 1, .bvar _, _, h | 0, r + 1, .app .., _, h | 0, r + 1, .forallE .., _, h
  | 0, r + 1, .letE .., _, h | 0, r + 1, .mdata .., _, h | 0, r + 1, .proj .., _, h
  | 0, r + 1, .const .., _, h | 0, r + 1, .sort _, _, h | 0, r + 1, .fvar _, _, h
  | 0, r + 1, .mvar _, _, h | 0, r + 1, .lit _, _, h => by simp [ihFreeB] at h

/-- β on the induction hypotheses alone does not depend on them. -/
theorem betaN_ihs : ∀ (r : Nat) (N : Expr) (hs hs' : List Expr), ihFreeB 0 r N = true →
    hs.length = r → hs'.length = r → betaN N hs = betaN N hs'
  | 0, N, [], [], _, _, _ => rfl
  | r + 1, .lam _ _ b _, h :: hs, h' :: hs', hN, hl, hl' => by
    simp only [ihFreeB, Bool.and_eq_true] at hN
    simp only [betaN]
    rw [inst_bvarFree h h' b 0 hN.1]
    exact betaN_ihs r _ hs hs' (ihFreeB_inst h' 0 r b 0 hN.2) (by simpa using hl)
      (by simpa using hl')
  | 0, _, _ :: _, _, _, hl, _ | 0, _, _, _ :: _, _, _, hl => by simp at hl
  | r + 1, _, [], _, _, hl, _ | r + 1, _, _, [], _, _, hl => by simp at hl
  | r + 1, .bvar _, _ :: _, _ :: _, hN, _, _ | r + 1, .app .., _ :: _, _ :: _, hN, _, _
  | r + 1, .forallE .., _ :: _, _ :: _, hN, _, _ | r + 1, .letE .., _ :: _, _ :: _, hN, _, _
  | r + 1, .mdata .., _ :: _, _ :: _, hN, _, _ | r + 1, .proj .., _ :: _, _ :: _, hN, _, _
  | r + 1, .const .., _ :: _, _ :: _, hN, _, _ | r + 1, .sort _, _ :: _, _ :: _, hN, _, _
  | r + 1, .fvar _, _ :: _, _ :: _, hN, _, _ | r + 1, .mvar _, _ :: _, _ :: _, hN, _, _
  | r + 1, .lit _, _ :: _, _ :: _, hN, _, _ => by simp [ihFreeB] at hN

/-- **β of a minor that ignores its induction hypotheses** does not depend on them. -/
theorem betaN_ihFree : ∀ (n r : Nat) (M : Expr) (fs hs hs' : List Expr), ihFreeB n r M = true →
    fs.length = n → hs.length = r → hs'.length = r → betaN M (fs ++ hs) = betaN M (fs ++ hs')
  | 0, r, M, [], hs, hs', hM, _, hl, hl' => betaN_ihs r M hs hs' hM hl hl'
  | n + 1, r, .lam _ _ b _, f :: fs, hs, hs', hM, hfl, hl, hl' => by
    simp only [ihFreeB] at hM
    simp only [List.cons_append, betaN]
    exact betaN_ihFree n r _ fs hs hs' (ihFreeB_inst f n r b 0 hM) (by simpa using hfl) hl hl'
  | 0, _, _, _ :: _, _, _, _, hfl, _, _ => by simp at hfl
  | n + 1, _, _, [], _, _, _, hfl, _, _ => by simp at hfl
  | n + 1, r, .bvar _, _ :: _, _, _, hM, _, _, _ | n + 1, r, .app .., _ :: _, _, _, hM, _, _, _
  | n + 1, r, .forallE .., _ :: _, _, _, hM, _, _, _ | n + 1, r, .letE .., _ :: _, _, _, hM, _, _, _
  | n + 1, r, .mdata .., _ :: _, _, _, hM, _, _, _ | n + 1, r, .proj .., _ :: _, _, _, hM, _, _, _
  | n + 1, r, .const .., _ :: _, _, _, hM, _, _, _ | n + 1, r, .sort _, _ :: _, _, _, hM, _, _, _
  | n + 1, r, .fvar _, _ :: _, _, _, hM, _, _, _ | n + 1, r, .mvar _, _ :: _, _, _, hM, _, _, _
  | n + 1, r, .lit _, _ :: _, _, _, hM, _, _, _ => by simp [ihFreeB] at hM

/-! ## The η-expanded alternative -/

/-- `n` λs over `b`. -/
def lamsN : Nat → Expr → Expr
  | 0, b => b
  | n + 1, b => .lam `x (.sort .zero) (lamsN n b) .default

/-- The loose bound variables `n - 1, …, 0`. -/
def bvarsD : Nat → List Expr
  | 0 => []
  | n + 1 => .bvar n :: bvarsD n

/-- The numerals put in place of the induction hypotheses. -/
def dummies (r : Nat) : List Expr := List.replicate r (.lit (.natVal 0))

/-- The body of `etaAlt` below `k` binders, the fields `pre` already instantiated. -/
def etaBody (k : Nat) (M : Expr) (r : Nat) (pre : List Expr) : Expr :=
  mkAppN (M.liftLooseBVars' 0 k)
    (pre.map (·.liftLooseBVars' 0 k) ++ bvarsD k ++ dummies r).toArray

/-- **The alternative of a minor that ignores its `r` induction hypotheses**, over `n` fields. -/
def etaAlt (n : Nat) (M : Expr) (r : Nat) : Expr := lamsN n (etaBody n M r [])

theorem lamsN_inst (f : Expr) : ∀ (k : Nat) (b : Expr) (d : Nat),
    (lamsN k b).instantiate1' f d = lamsN k (b.instantiate1' f (d + k))
  | 0, b, d => rfl
  | k + 1, b, d => by
    simp only [lamsN, Expr.instantiate1']
    rw [lamsN_inst f k b (d + 1), show d + 1 + k = d + (k + 1) by omega]

theorem bvarsD_inst (f : Expr) : ∀ (k d : Nat), k ≤ d →
    (bvarsD k).map (·.instantiate1' f d) = bvarsD k
  | 0, _, _ => rfl
  | k + 1, d, h => by
    simp only [bvarsD, List.map_cons, Expr.instantiate1', show k < d by omega, ite_true]
    rw [bvarsD_inst f k d (by omega)]

theorem dummies_inst (f : Expr) (d : Nat) : ∀ r, (dummies r).map (·.instantiate1' f d) = dummies r
  | 0 => rfl
  | r + 1 => by
    simp only [dummies, List.replicate_succ, List.map_cons, Expr.instantiate1']
    exact congrArg _ (dummies_inst f d r)

theorem foldl_app_inst (f : Expr) (d : Nat) : ∀ (bs : List Expr) (h : Expr),
    (bs.foldl .app h).instantiate1' f d = (bs.map (·.instantiate1' f d)).foldl .app (h.instantiate1' f d)
  | [], _ => rfl
  | b :: bs, h => by
    simp only [List.foldl_cons, List.map_cons]
    rw [foldl_app_inst f d bs]
    rfl

theorem mkAppN_inst' (f : Expr) (d : Nat) (h : Expr) (bs : List Expr) :
    (mkAppN h bs.toArray).instantiate1' f d =
      mkAppN (h.instantiate1' f d) (bs.map (·.instantiate1' f d)).toArray := by
  rw [EraseProof.mkAppN_toArray, EraseProof.mkAppN_toArray, foldl_app_inst]

theorem etaBody_inst (f : Expr) (k : Nat) (M : Expr) (r : Nat) (pre : List Expr) :
    (etaBody (k + 1) M r pre).instantiate1' f k = etaBody k M r (pre ++ [f]) := by
  have hc : ∀ e : Expr, (e.liftLooseBVars' 0 (k + 1)).instantiate1' f k = e.liftLooseBVars' 0 k :=
    fun e => EraseProof.RelInst.inst_lift_cancel f e (Nat.zero_le _) (by omega)
  unfold etaBody
  rw [mkAppN_inst', hc]
  have hb : (bvarsD k).map (·.instantiate1' f k) = bvarsD k := bvarsD_inst f k k (Nat.le_refl _)
  simp only [List.map_append, List.map_map, bvarsD, List.map_cons, Function.comp_def, hc,
    Expr.instantiate1', Nat.lt_irrefl, ite_false, ite_true, hb, dummies_inst, List.append_assoc,
    List.map_nil, List.cons_append, List.nil_append]

theorem betaN_etaBody (M : Expr) (r : Nat) :
    ∀ (fs pre : List Expr), betaN (lamsN fs.length (etaBody fs.length M r pre)) fs =
      etaBody 0 M r (pre ++ fs)
  | [], pre => by simp [lamsN, betaN, etaBody, bvarsD, mkAppN]
  | f :: fs, pre => by
    simp only [List.length_cons, lamsN, betaN]
    rw [lamsN_inst f fs.length _ 0, Nat.zero_add, etaBody_inst,
      betaN_etaBody M r fs (pre ++ [f]), List.append_assoc, List.singleton_append]

/-- **β of the alternative on the fields** is the minor applied to the fields and the numerals. -/
theorem betaN_etaAlt (M : Expr) (r : Nat) (fs : List Expr) :
    betaN (etaAlt fs.length M r) fs = mkAppN M (fs ++ dummies r).toArray := by
  unfold etaAlt
  rw [betaN_etaBody M r fs []]
  simp [etaBody, EraseProof.liftLooseBVars'_zero, bvarsD]

end Middle.LcnfInit.RootRecSyn
