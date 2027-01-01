import Middle.ComposeK.NestFront.Corr
import Middle.ComposeK.NestFront.Lists

/-!
# Lemmas on the relation `NCorr`

* It is stable under lifting (`NCorr.lift`), under the instantiation of a variable by corresponding values (`NCorr.inst`), and, without values,
  under the instantiation of levels, on each side by its own (`NCorr.instL`).
* `NCorr.spine`: two terms that correspond are both spines of constants or both none. In the first case the constants are a pair of the table, with
  corresponding arguments after those of the head (`HSpine`), or both terms are types.
-/

open Lean Erasure EraseProof EraseProof.Machine
open Pipeline.Spec

namespace Middle.NestFront

variable {T : Tab} {V W : Lean.Expr → Prop}

/-! ## Spines -/

theorem mkAppN_append (f : Lean.Expr) (as bs : List Lean.Expr) :
    mkAppN f (as ++ bs).toArray = mkAppN (mkAppN f as.toArray) bs.toArray := by
  simp only [mkAppN_eq_foldl, List.foldl_append]

theorem mkAppN_snoc' (f : Lean.Expr) (as : List Lean.Expr) (a : Lean.Expr) :
    mkAppN f (as ++ [a]).toArray = .app (mkAppN f as.toArray) a := by
  simp only [mkAppN_eq_foldl, List.foldl_append]; rfl

theorem mkAppN_nil' (f : Lean.Expr) : mkAppN f ([] : List Lean.Expr).toArray = f := by
  rw [mkAppN_eq_foldl]; rfl

theorem lift_mkAppN (c : Name) (us : List Level) (s d : Nat) (as : List Lean.Expr) :
    (mkAppN (.const c us) as.toArray).liftLooseBVars' s d =
      mkAppN (.const c us) (as.map (·.liftLooseBVars' s d)).toArray := by
  induction as using List.reverseRecOn with
  | nil => simp only [List.map_nil, mkAppN_nil', Lean.Expr.liftLooseBVars']
  | append_singleton as a ih => rw [List.map_append, List.map_singleton, mkAppN_snoc', mkAppN_snoc', ← ih]; rfl

theorem inst_mkAppN (c : Name) (us : List Level) (y : Lean.Expr) (d : Nat) (as : List Lean.Expr) :
    (mkAppN (.const c us) as.toArray).instantiate1' y d =
      mkAppN (.const c us) (as.map (·.instantiate1' y d)).toArray := by
  induction as using List.reverseRecOn with
  | nil => simp only [List.map_nil, mkAppN_nil', Lean.Expr.instantiate1']
  | append_singleton as a ih => rw [List.map_append, List.map_singleton, mkAppN_snoc', mkAppN_snoc', ← ih]; rfl

theorem instL_mkAppN (ps : List Name) (vs : List Level) (c : Name) (us : List Level) (as : List Lean.Expr) :
    Pure.instLevels ps vs (mkAppN (.const c us) as.toArray) =
      mkAppN (.const c (us.map (Pure.instLevel ps vs))) (as.map (Pure.instLevels ps vs)).toArray := by
  rw [RelLevels.instLevels_mkAppN]; rfl

/-- The head of a term after an operation that keeps constants. -/
theorem getAppFn_lift {e : Lean.Expr} {c : Name} {us : List Level} (h : e.getAppFn = .const c us) (s d : Nat) :
    (e.liftLooseBVars' s d).getAppFn = .const c us := by
  obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn h
  rw [lift_mkAppN]; exact SrcDefeq.getAppFn_mkAppN_const _ _ _

theorem getAppFn_inst {e : Lean.Expr} {c : Name} {us : List Level} (h : e.getAppFn = .const c us) (y : Lean.Expr) (d : Nat) :
    (e.instantiate1' y d).getAppFn = .const c us := by
  obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn h
  rw [inst_mkAppN]; exact SrcDefeq.getAppFn_mkAppN_const _ _ _

theorem getAppFn_instL {e : Lean.Expr} {c : Name} {us : List Level} (h : e.getAppFn = .const c us) (ps : List Name) (vs : List Level) :
    (Pure.instLevels ps vs e).getAppFn = .const c (us.map (Pure.instLevel ps vs)) := by
  obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn h
  rw [instL_mkAppN]; exact SrcDefeq.getAppFn_mkAppN_const _ _ _

theorem HeadIn.lift {p : Name → Bool} {e : Lean.Expr} (h : HeadIn p e) (s d : Nat) : HeadIn p (e.liftLooseBVars' s d) :=
  let ⟨c, us, h, hc⟩ := h; ⟨c, us, getAppFn_lift h s d, hc⟩

theorem HeadIn.inst {p : Name → Bool} {e : Lean.Expr} (h : HeadIn p e) (y : Lean.Expr) (d : Nat) : HeadIn p (e.instantiate1' y d) :=
  let ⟨c, us, h, hc⟩ := h; ⟨c, us, getAppFn_inst h y d, hc⟩

theorem HeadIn.instL {p : Name → Bool} {e : Lean.Expr} (h : HeadIn p e) (ps : List Name) (vs : List Level) : HeadIn p (Pure.instLevels ps vs e) :=
  let ⟨c, _, h, hc⟩ := h; ⟨c, _, getAppFn_instL h ps vs, hc⟩

/-! ## `OkT` -/

/-- The terms with the property have no loose bound variables. -/
structure Closing (V : Lean.Expr → Prop) : Prop where
  lift : ∀ {w}, V w → ∀ s d, w.liftLooseBVars' s d = w
  inst : ∀ {w}, V w → ∀ y d, w.instantiate1' y d = w

theorem Closing.none : Closing fun _ => False := ⟨fun h => h.elim, fun h => h.elim⟩

theorem OkT.mono {e : Lean.Expr} (h : OkT T V e) (hVW : ∀ w, V w → W w) : OkT T W e := by
  induction h with
  | bvar i => exact .bvar i
  | sort u => exact .sort u
  | lit n => exact .lit n
  | lam x t b bi => exact .lam x t b bi
  | forallE x t b bi => exact .forallE x t b bi
  | const us h => exact .const us h
  | app hf _ _ ihf iha => exact .app hf ihf iha
  | data us h _ ih => exact .data us h ih
  | val hw => exact .val (hVW _ hw)

theorem OkT.lift (hV : Closing V) {e : Lean.Expr} (h : OkT T V e) (s d : Nat) : OkT T V (e.liftLooseBVars' s d) := by
  induction h generalizing s with
  | bvar i => exact .bvar _
  | sort u => exact .sort u
  | lit n => exact .lit n
  | lam x t b bi => exact .lam ..
  | forallE x t b bi => exact .forallE ..
  | const us h => exact .const us h
  | app hf _ _ ihf iha => exact .app (hf.lift s d) (ihf s) (iha s)
  | data us h _ ih =>
    rw [lift_mkAppN]
    refine .data us (by rw [List.length_map]; exact h) fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ih p hp s
  | val hw => rw [hV.lift hw]; exact .val hw

theorem OkT.inst (hV : Closing V) {e y : Lean.Expr} (h : OkT T V e) (hy : V y) (d : Nat) : OkT T V (e.instantiate1' y d) := by
  induction h generalizing d with
  | bvar i =>
    simp only [Lean.Expr.instantiate1']
    split
    · exact .bvar i
    · split
      · rw [hV.lift hy]; exact .val hy
      · exact .bvar _
  | sort u => exact .sort u
  | lit n => exact .lit n
  | lam x t b bi => exact .lam ..
  | forallE x t b bi => exact .forallE ..
  | const us h => exact .const us h
  | app hf _ _ ihf iha => exact .app (hf.inst y d) (ihf d) (iha d)
  | data us h _ ih =>
    rw [inst_mkAppN]
    refine .data us (by rw [List.length_map]; exact h) fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ih p hp d
  | val hw => rw [hV.inst hw]; exact .val hw

theorem OkT.instL {e : Lean.Expr} (h : OkT T (fun _ => False) e) (ps : List Name) (vs : List Level) :
    OkT T (fun _ => False) (Pure.instLevels ps vs e) := by
  induction h with
  | bvar i => exact .bvar i
  | sort u => exact .sort _
  | lit n => exact .lit n
  | lam x t b bi => exact .lam ..
  | forallE x t b bi => exact .forallE ..
  | const us h => exact .const _ h
  | app hf _ _ ihf iha => exact .app (hf.instL ps vs) ihf iha
  | data us h _ ih =>
    rw [instL_mkAppN]
    refine .data _ (by rw [List.length_map]; exact h) fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ih p hp
  | val hw => exact hw.elim

/-! ## The rule `head` with one condition on the parameters -/

/-- The parameters of a constructor: each is a type, or corresponds to the parameter of the source at its place. -/
def ParamsOK (T : Tab) (V : Lean.Expr → Prop) (h : Head) (ps qs : List Lean.Expr) : Prop :=
  h.k = .ctor → ∀ (i : Nat) q, qs[i]? = some q → OkT T V q ∨ ∃ p, ps[i]? = some p ∧ NCorr T V p q

theorem NCorr.head' {h : Head} {us us' : List Level} {ps qs : List Lean.Expr} (hh : h ∈ T.heads) (hl : T.lv h us us' = true)
    (hn : ps.length = h.n) (hn' : qs.length = h.n') (hp : ParamsOK T V h ps qs) :
    NCorr T V (mkAppN (.const h.c us) ps.toArray) (mkAppN (.const h.c' us') qs.toArray) := by
  classical
  refine .head (fun i => decide (∃ p q, ps[i]? = some p ∧ qs[i]? = some q ∧ NCorr T V p q)) hh hl hn hn' ?_ ?_ ?_
  · intro hk i q hq hf
    rcases hp hk i q hq with h | ⟨p, hpi, hr⟩
    · exact h
    · exact absurd ⟨p, q, hpi, hq, hr⟩ (of_decide_eq_false hf)
  · intro _ i hf
    obtain ⟨p, _, hpi, -⟩ := of_decide_eq_true hf
    rw [← hn]; exact (List.getElem?_eq_some_iff.1 hpi).1
  · intro _ i p q hpi hq hf
    obtain ⟨p', q', hpi', hq', hr⟩ := of_decide_eq_true hf
    rw [hpi] at hpi'; rw [hq] at hq'
    cases hpi'; cases hq'
    exact hr

/-- The condition of `ParamsOK` from the premises of the rule `head`. -/
theorem paramsOK_of {h : Head} {ps qs : List Lean.Expr} {fl : Nat → Bool} (hn : ps.length = h.n)
    (h1 : h.k = .ctor → ∀ (i : Nat) q, qs[i]? = some q → fl i = false → OkT T V q) (h2 : h.k = .ctor → ∀ i, fl i = true → i < h.n)
    (h3 : h.k = .ctor → ∀ (i : Nat) p q, ps[i]? = some p → qs[i]? = some q → fl i = true → NCorr T V p q) : ParamsOK T V h ps qs := by
  intro hk i q hq
  cases hf : fl i with
  | false => exact .inl (h1 hk i q hq hf)
  | true =>
    have hi : i < ps.length := hn ▸ h2 hk i hf
    exact .inr ⟨ps[i], List.getElem?_eq_getElem hi, h3 hk i _ q (List.getElem?_eq_getElem hi) hq hf⟩

/-! ## Stability -/

theorem NCorr.mono {a b : Lean.Expr} (h : NCorr T V a b) (hVW : ∀ w, V w → W w) : NCorr T W a b := by
  induction h with
  | bvar i => exact .bvar i
  | sort u u' => exact .sort u u'
  | lit n => exact .lit n
  | forallE x x' t t' b b' bi bi' => exact .forallE ..
  | lam x x' t t' bi bi' _ ih => exact .lam _ _ _ _ _ _ ih
  | letE x x' t t' nd nd' _ _ ihv ihb => exact .letE _ _ _ _ _ _ ihv ihb
  | mdata d d' _ ih => exact .mdata d d' ih
  | proj i hS _ ih => exact .proj i hS ih
  | app _ _ ihf iha => exact .app ihf iha
  | head fl hh hl hn hn' h1 h2 _ ih => exact .head fl hh hl hn hn' (fun hk i q hq hf => (h1 hk i q hq hf).mono hVW) h2 ih
  | ty ha hb hok => exact .ty ha hb (hok.mono hVW)

theorem getElem?_map_some {α β : Type} {f : α → β} {l : List α} {i : Nat} {y : β} (h : (l.map f)[i]? = some y) :
    ∃ x, l[i]? = some x ∧ y = f x := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl⟩

theorem NCorr.lift (hV : Closing V) {a b : Lean.Expr} (h : NCorr T V a b) (s d : Nat) :
    NCorr T V (a.liftLooseBVars' s d) (b.liftLooseBVars' s d) := by
  induction h generalizing s with
  | bvar i => exact .bvar _
  | sort u u' => exact .sort u u'
  | lit n => exact .lit n
  | forallE x x' t t' b b' bi bi' => exact .forallE ..
  | lam x x' t t' bi bi' _ ih => exact .lam _ _ _ _ _ _ (ih _)
  | letE x x' t t' nd nd' _ _ ihv ihb => exact .letE _ _ _ _ _ _ (ihv _) (ihb _)
  | mdata d d' _ ih => exact .mdata _ _ (ih _)
  | proj i hS _ ih => exact .proj i hS (ih _)
  | app _ _ ihf iha => exact .app (ihf _) (iha _)
  | head fl hh hl hn hn' h1 h2 _ ih =>
    rw [lift_mkAppN, lift_mkAppN]
    refine .head fl hh hl (by simpa using hn) (by simpa using hn') ?_ h2 ?_
    · intro hk i q hq hf
      obtain ⟨q₀, hq₀, rfl⟩ := getElem?_map_some hq
      exact (h1 hk i q₀ hq₀ hf).lift hV s d
    · intro hk i p q hp hq hf
      obtain ⟨p₀, hp₀, rfl⟩ := getElem?_map_some hp
      obtain ⟨q₀, hq₀, rfl⟩ := getElem?_map_some hq
      exact ih hk i p₀ q₀ hp₀ hq₀ hf s
  | ty ha hb hok => exact .ty (ha.lift s d) (hb.lift s d) (hok.lift hV s d)

/-- **A variable gets corresponding values.** -/
theorem NCorr.inst (hV : Closing V) {a b y z : Lean.Expr} (h : NCorr T V a b) (hy : NCorr T V y z) (hz : V z) (d : Nat) :
    NCorr T V (a.instantiate1' y d) (b.instantiate1' z d) := by
  induction h generalizing d with
  | bvar i =>
    simp only [Lean.Expr.instantiate1']
    split
    · exact .bvar i
    · split
      · exact hy.lift hV 0 d
      · exact .bvar _
  | sort u u' => exact .sort u u'
  | lit n => exact .lit n
  | forallE x x' t t' b b' bi bi' => exact .forallE ..
  | lam x x' t t' bi bi' _ ih => exact .lam _ _ _ _ _ _ (ih _)
  | letE x x' t t' nd nd' _ _ ihv ihb => exact .letE _ _ _ _ _ _ (ihv _) (ihb _)
  | mdata d d' _ ih => exact .mdata _ _ (ih _)
  | proj i hS _ ih => exact .proj i hS (ih _)
  | app _ _ ihf iha => exact .app (ihf _) (iha _)
  | head fl hh hl hn hn' h1 h2 _ ih =>
    rw [inst_mkAppN, inst_mkAppN]
    refine .head fl hh hl (by simpa using hn) (by simpa using hn') ?_ h2 ?_
    · intro hk i q hq hf
      obtain ⟨q₀, hq₀, rfl⟩ := getElem?_map_some hq
      exact (h1 hk i q₀ hq₀ hf).inst hV hz d
    · intro hk i p q hp hq hf
      obtain ⟨p₀, hp₀, rfl⟩ := getElem?_map_some hp
      obtain ⟨q₀, hq₀, rfl⟩ := getElem?_map_some hq
      exact ih hk i p₀ q₀ hp₀ hq₀ hf d
  | ty ha hb hok => exact .ty (ha.inst y d) (hb.inst z d) (hok.inst hV hz d)

/-- The condition on levels is stable under instantiation. -/
def LvStable (T : Tab) : Prop := ∀ h us us' ps vs ps' vs', T.lv h us us' = true →
  T.lv h (us.map (Pure.instLevel ps vs)) (us'.map (Pure.instLevel ps' vs')) = true

theorem NCorr.instL (hT : LvStable T) {a b : Lean.Expr} (h : NCorr T (fun _ => False) a b) (ps : List Name) (vs : List Level)
    (ps' : List Name) (vs' : List Level) : NCorr T (fun _ => False) (Pure.instLevels ps vs a) (Pure.instLevels ps' vs' b) := by
  induction h with
  | bvar i => exact .bvar _
  | sort u u' => exact .sort _ _
  | lit n => exact .lit n
  | forallE x x' t t' b b' bi bi' => exact .forallE ..
  | lam x x' t t' bi bi' _ ih => exact .lam _ _ _ _ _ _ ih
  | letE x x' t t' nd nd' _ _ ihv ihb => exact .letE _ _ _ _ _ _ ihv ihb
  | mdata d d' _ ih => exact .mdata _ _ ih
  | proj i hS _ ih => exact .proj i hS ih
  | app _ _ ihf iha => exact .app ihf iha
  | head fl hh hl hn hn' h1 h2 _ ih =>
    rw [instL_mkAppN, instL_mkAppN]
    refine .head fl hh (hT _ _ _ _ _ _ _ hl) (by simpa using hn) (by simpa using hn') ?_ h2 ?_
    · intro hk i q hq hf
      obtain ⟨q₀, hq₀, rfl⟩ := getElem?_map_some hq
      exact (h1 hk i q₀ hq₀ hf).instL _ _
    · intro hk i p q hp hq hf
      obtain ⟨p₀, hp₀, rfl⟩ := getElem?_map_some hp
      obtain ⟨q₀, hq₀, rfl⟩ := getElem?_map_some hq
      exact ih hk i p₀ q₀ hp₀ hq₀ hf
  | ty ha hb hok => exact .ty (ha.instL ps vs) (hb.instL ps' vs') (hok.instL _ _)

/-! ## Spines of constants -/

/-- Two spines of a pair `h` of the table: `ps` and `qs` belong to the heads, and `as` and `bs` correspond. -/
structure HSpine (T : Tab) (V : Lean.Expr → Prop) (h : Head) (us us' : List Level) (ps qs as bs : List Lean.Expr) : Prop where
  mem : h ∈ T.heads
  lv : T.lv h us us' = true
  len : ps.length = h.n
  len' : qs.length = h.n'
  params : ParamsOK T V h ps qs
  args : List.Forall₂ (NCorr T V) as bs

theorem NCorr.apps {as bs : List Lean.Expr} (h : List.Forall₂ (NCorr T V) as bs) : ∀ {f g : Lean.Expr}, NCorr T V f g →
    NCorr T V (mkAppN f as.toArray) (mkAppN g bs.toArray) := by
  simp only [mkAppN_eq_foldl]
  induction h with
  | nil => exact fun h => h
  | cons ha _ ih => exact fun hf => ih (.app hf ha)

theorem HSpine.rel {h : Head} {us us' : List Level} {ps qs as bs : List Lean.Expr} (H : HSpine T V h us us' ps qs as bs) :
    NCorr T V (mkAppN (.const h.c us) (ps ++ as).toArray) (mkAppN (.const h.c' us') (qs ++ bs).toArray) := by
  rw [mkAppN_append, mkAppN_append]
  exact NCorr.apps H.args (.head' H.mem H.lv H.len H.len' H.params)

/-- **Terms that correspond have corresponding heads.** -/
theorem NCorr.spine {a b : Lean.Expr} (h : NCorr T V a b) :
    ((∀ c us, a.getAppFn ≠ .const c us) ∧ ∀ c us, b.getAppFn ≠ .const c us) ∨
    (∃ h us us' ps qs as bs, HSpine T V h us us' ps qs as bs ∧ a = mkAppN (.const h.c us) (ps ++ as).toArray ∧
      b = mkAppN (.const h.c' us') (qs ++ bs).toArray) ∨
    (HeadIn T.at₀ a ∧ HeadIn T.at₁ b) := by
  induction h with
  | bvar | sort | lit | forallE | lam | letE | mdata | proj => exact .inl ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | @app f f' a a' _ ha ihf _ =>
    rcases ihf with h | ⟨h, us, us', ps, qs, as, bs, H, rfl, rfl⟩ | h
    · exact .inl h
    · refine .inr (.inl ⟨h, us, us', ps, qs, as ++ [a], bs ++ [a'], ⟨H.mem, H.lv, H.len, H.len', H.params, ?_⟩, ?_, ?_⟩)
      · exact List.rel_append H.args (.cons ha .nil)
      · rw [← List.append_assoc, mkAppN_snoc']
      · rw [← List.append_assoc, mkAppN_snoc']
    · exact .inr (.inr h)
  | @head h us us' ps qs fl hh hl hn hn' h1 h2 h3 _ =>
    exact .inr (.inl ⟨h, us, us', ps, qs, [], [], ⟨hh, hl, hn, hn', paramsOK_of hn h1 h2 h3, .nil⟩, by simp, by simp⟩)
  | ty ha hb _ => exact .inr (.inr ⟨ha, hb⟩)

/-- The case of a spine on the side of the source. -/
theorem NCorr.spine_left {c : Name} {us : List Level} {xs : List Lean.Expr} {b : Lean.Expr} (h : NCorr T V (mkAppN (.const c us) xs.toArray) b)
    (hc : T.at₀ c = false) : ∃ h us' ps qs as bs, HSpine T V h us us' ps qs as bs ∧ c = h.c ∧ xs = ps ++ as ∧
      b = mkAppN (.const h.c' us') (qs ++ bs).toArray := by
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us xs
  rcases h.spine with ⟨h1, -⟩ | ⟨g, us₁, us', ps, qs, as, bs, H, h1, h2⟩ | ⟨⟨c', us', h1, h2⟩, -⟩
  · exact absurd hfn (h1 _ _)
  · obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj h1
    exact ⟨g, us',ps, qs, as, bs, H, rfl, rfl, h2⟩
  · rw [hfn] at h1; cases h1; rw [hc] at h2; cases h2

/-- The case of a spine on the side of `p'`. -/
theorem NCorr.spine_right {c : Name} {us' : List Level} {xs : List Lean.Expr} {a : Lean.Expr} (h : NCorr T V a (mkAppN (.const c us') xs.toArray))
    (hc : T.at₁ c = false) : ∃ h us ps qs as bs, HSpine T V h us us' ps qs as bs ∧ c = h.c' ∧ xs = qs ++ bs ∧
      a = mkAppN (.const h.c us) (ps ++ as).toArray := by
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us' xs
  rcases h.spine with ⟨-, h1⟩ | ⟨g, us, us₁, ps, qs, as, bs, H, h1, h2⟩ | ⟨-, ⟨c', us', h1, h2⟩⟩
  · exact absurd hfn (h1 _ _)
  · obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj h2
    exact ⟨g, us,ps, qs, as, bs, H, rfl, rfl, h1⟩
  · rw [hfn] at h1; cases h1; rw [hc] at h2; cases h2

/-! ## Inversions at terms that are no spines of constants -/

theorem NCorr.lam_inv {x : Name} {t b w : Lean.Expr} {bi : BinderInfo} (h : NCorr T V (.lam x t b bi) w) :
    ∃ x' t' b' bi', w = .lam x' t' b' bi' ∧ NCorr T V b b' := by
  generalize hy : Lean.Expr.lam x t b bi = y at h
  cases h with
  | lam _ _ _ _ _ _ hb => cases hy; exact ⟨_, _, _, _, rfl, hb⟩
  | head => exact absurd hy (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | ty ha => subst hy; obtain ⟨_, _, h, -⟩ := ha; cases h
  | _ => cases hy

theorem NCorr.lit_inv {n : Nat} {w : Lean.Expr} (h : NCorr T V (.lit (.natVal n)) w) : w = .lit (.natVal n) := by
  generalize hy : Lean.Expr.lit (.natVal n) = y at h
  cases h with
  | lit => cases hy; rfl
  | head => exact absurd hy (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | ty ha => subst hy; obtain ⟨_, _, h, -⟩ := ha; cases h
  | _ => cases hy

theorem NCorr.mdata_inv {d : MData} {e w : Lean.Expr} (h : NCorr T V (.mdata d e) w) : ∃ d' e', w = .mdata d' e' ∧ NCorr T V e e' := by
  generalize hy : Lean.Expr.mdata d e = y at h
  cases h with
  | mdata _ _ he => cases hy; exact ⟨_, _, rfl, he⟩
  | head => exact absurd hy (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | ty ha => subst hy; obtain ⟨_, _, h, -⟩ := ha; cases h
  | _ => cases hy

theorem NCorr.proj_inv {S : Name} {i : Nat} {e w : Lean.Expr} (h : NCorr T V (.proj S i e) w) :
    ∃ S' e', w = .proj S' i e' ∧ (S, S') ∈ T.projs ∧ NCorr T V e e' := by
  generalize hy : Lean.Expr.proj S i e = y at h
  cases h with
  | proj _ hS he => cases hy; exact ⟨_, _, rfl, hS, he⟩
  | head => exact absurd hy (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | ty ha => subst hy; obtain ⟨_, _, h, -⟩ := ha; cases h
  | _ => cases hy

theorem NCorr.letE_inv {x : Name} {t v b w : Lean.Expr} {nd : Bool} (h : NCorr T V (.letE x t v b nd) w) :
    ∃ x' t' v' b' nd', w = .letE x' t' v' b' nd' ∧ NCorr T V v v' ∧ NCorr T V b b' := by
  generalize hy : Lean.Expr.letE x t v b nd = y at h
  cases h with
  | letE _ _ _ _ _ _ hv hb => cases hy; exact ⟨_, _, _, _, _, rfl, hv, hb⟩
  | head => exact absurd hy (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | ty ha => subst hy; obtain ⟨_, _, h, -⟩ := ha; cases h
  | _ => cases hy

/-- What corresponds to a constant. -/
theorem NCorr.const_inv {c : Name} {us : List Level} {w : Lean.Expr} (h : NCorr T V (.const c us) w) :
    (∃ g us' qs, HSpine T V g us us' List.nil qs List.nil List.nil ∧ c = g.c ∧ w = mkAppN (.const g.c' us') qs.toArray) ∨
      (T.at₀ c = true ∧ HeadIn T.at₁ w ∧ OkT T V w) := by
  generalize hy : Lean.Expr.const c us = y at h
  cases h with
  | head fl hh hl hn hn' h1 h2 h3 =>
    obtain ⟨rfl, rfl, rfl⟩ := SrcDefeq.spine_const hy.symm
    exact .inl ⟨_, _, _, ⟨hh, hl, hn, hn', paramsOK_of hn h1 h2 h3, .nil⟩, rfl, rfl⟩
  | ty ha hb hok => subst hy; obtain ⟨_, _, h, h0⟩ := ha; cases h; exact .inr ⟨h0, hb, hok⟩
  | _ => cases hy

/-- A sort, a `Π` or a λ corresponds to one. -/
theorem NCorr.atom_inv {e w : Lean.Expr} (h : NCorr T V e w) (he : SrcAtom e) : SrcAtom w := by
  have hfn : ∀ c us, e.getAppFn ≠ .const c us := by
    intro c us h'; cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at he h'
  generalize hy : e = y at h
  cases h with
  | sort | lam | forallE => trivial
  | head => exact absurd hy (CasesWhred.ne_mkAppN_const hfn)
  | ty ha => subst hy; obtain ⟨_, _, h, -⟩ := ha; exact absurd h (hfn _ _)
  | _ => subst hy; exact he.elim

/-- An application whose head is no constant, or that is no type and has more arguments than belong to its head. -/
theorem NCorr.app_inv {f a w : Lean.Expr} (h : NCorr T V (.app f a) w) :
    (∃ g b, w = .app g b ∧ NCorr T V f g ∧ NCorr T V a b) ∨
    (∃ h us us' ps qs, HSpine T V h us us' ps qs List.nil List.nil ∧ .app f a = mkAppN (.const h.c us) ps.toArray ∧ w = mkAppN (.const h.c' us') qs.toArray) ∨
    (HeadIn T.at₀ (.app f a) ∧ HeadIn T.at₁ w ∧ OkT T V w) := by
  generalize hy : Lean.Expr.app f a = y at h
  cases h with
  | app hf ha => cases hy; exact .inl ⟨_, _, rfl, hf, ha⟩
  | head fl hh hl hn hn' h1 h2 h3 => exact .inr (.inl ⟨_, _, _, _, _, ⟨hh, hl, hn, hn', paramsOK_of hn h1 h2 h3, .nil⟩, rfl, rfl⟩)
  | ty ha hb hok => exact .inr (.inr ⟨hy ▸ ha, hb, hok⟩)
  | _ => cases hy

/-! ## The check gives the relation -/

theorem headInB_sound {p : Name → Bool} {e : Lean.Expr} (h : headInB p e = true) : HeadIn p e := by
  unfold headInB at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h

/-- What `okAtB` says: at `none` that the term is in the place of a type, at `some n` that it is a constructor with `n` arguments missing. -/
theorem okAtB_sound : ∀ {e : Lean.Expr}, (okAtB T e none = true → OkT T V e) ∧ ∀ n, okAtB T e (some n) = true →
    ∃ c us qs, e = mkAppN (.const c us) (qs : List Lean.Expr).toArray ∧ T.dat c = some (qs.length + n) ∧ ∀ q ∈ qs, OkT T V q
  | .bvar i => ⟨fun _ => .bvar i, fun _ h => by cases h⟩
  | .sort u => ⟨fun _ => .sort u, fun _ h => by cases h⟩
  | .lit (.natVal n) => ⟨fun _ => .lit n, fun _ h => by cases h⟩
  | .lam .. => ⟨fun _ => .lam .., fun _ h => by cases h⟩
  | .forallE .. => ⟨fun _ => .forallE .., fun _ h => by cases h⟩
  | .const c us => by
    constructor
    · intro h
      simp only [okAtB, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact .const us h
      · have := OkT.data (T := T) (V := V) us (qs := List.nil) h (fun q hq => by cases hq)
        rwa [mkAppN_nil'] at this
    · intro n h
      simp only [okAtB, beq_iff_eq] at h
      exact ⟨c, us, List.nil, (mkAppN_nil' _).symm, by simpa using h, fun q hq => by cases hq⟩
  | .app f a => by
    have hf := okAtB_sound (e := f)
    have ha := (okAtB_sound (e := a)).1
    have key : ∀ n, okAtB T f (some (n + 1)) = true → okAtB T a none = true →
        ∃ c us qs, Lean.Expr.app f a = mkAppN (.const c us) (qs : List Lean.Expr).toArray ∧ T.dat c = some (qs.length + n) ∧ ∀ q ∈ qs, OkT T V q := by
      intro n h1 h2
      obtain ⟨c, us, qs, rfl, hd, hq⟩ := hf.2 _ h1
      refine ⟨c, us, qs ++ [a], (mkAppN_snoc' _ _ _).symm, by rw [hd, List.length_append, List.length_singleton]; congr 1; omega, fun q hm => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact hq q hm
      · rw [List.mem_singleton.1 hm]; exact ha h2
    constructor
    · intro h
      simp only [okAtB, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h with ⟨h | h, h2⟩
      · exact .app (headInB_sound h.1) (hf.1 h.2) (ha h2)
      · obtain ⟨c, us, qs, e, hd, hq⟩ := key 0 h h2
        rw [e]; exact .data us hd hq
    · intro n h
      simp only [okAtB, Bool.and_eq_true] at h
      exact key n h.1 h.2
  | .fvar _ | .mvar _ | .letE .. | .mdata .. | .proj .. | .lit (.strVal _) => ⟨fun h => (nomatch h), fun _ h => (nomatch h)⟩

theorem okB_sound {e : Lean.Expr} (h : okB T e = true) : OkT T V e := okAtB_sound.1 h

theorem headB_sound {r : Lean.Expr → Lean.Expr → Bool} (hr : ∀ a b, r a b = true → NCorr T V a b) {a b : Lean.Expr} (h : headB T r a b = true) :
    NCorr T V a b := by
  unfold headB at h
  split at h
  · rename_i c us c' us' ha hb
    obtain ⟨hd, hm, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
    rw [← Steps.mkAppN_spine a, ← Steps.mkAppN_spine b, ha, hb]
    refine .head' hm h3 h1.symm h2.symm fun hk i q hq => ?_
    simp only [hk, (by decide : (Kind.ctor != Kind.ctor) = false), Bool.false_or, List.all_eq_true, Bool.or_eq_true] at h4
    have := h4 (q, i) (List.mem_zipIdx_iff_getElem?.2 hq)
    rcases this with h | h
    · exact .inl (okB_sound h)
    · simp only at h
      split at h
      · exact .inr ⟨_, ‹_›, hr _ _ h⟩
      · cases h
  · cases h

/-- **The check is sound.** -/
theorem corrB_sound : ∀ {k : Nat} {a b : Lean.Expr}, corrB T k a b = true → NCorr T V a b
  | 0, _, _, h => by cases h
  | k + 1, a, b, h => by
    simp only [corrB, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · split at h
      · rw [beq_iff_eq] at h; subst h; exact .bvar _
      · exact .sort _ _
      · rw [beq_iff_eq] at h; subst h; exact .lit _
      · exact .forallE ..
      · exact .lam _ _ _ _ _ _ (corrB_sound h)
      · simp only [Bool.and_eq_true] at h; exact .letE _ _ _ _ _ _ (corrB_sound h.1) (corrB_sound h.2)
      · exact .mdata _ _ (corrB_sound h)
      · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨rfl, h2⟩, h3⟩ := h
        exact .proj _ h2 (corrB_sound h3)
      · simp only [Bool.and_eq_true] at h; exact .app (corrB_sound h.1) (corrB_sound h.2)
      · cases h
    · exact headB_sound (fun _ _ => corrB_sound) h
    · simp only [Bool.and_eq_true] at h
      exact .ty (headInB_sound h.1.1) (headInB_sound h.1.2) (okB_sound h.2)

end Middle.NestFront
