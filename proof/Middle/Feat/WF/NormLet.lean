import Middle.Feat.Rec.WFCheck
import EraseProof.Spec

/-!
# The translation along `normLet` without proof marks

`normN := normLet (fun _ => false)` forgets binder names, binder information and the
non-dependency flag of `let` (and metadata), and marks no proof. Two terms without metadata that
agree after `normN` have the same translations (`trM_normN`): `TrM` reads neither names, binder
information nor `let` flags. Counterpart: α-equivalence in MetaRocq (`eq_term` up to names,
`PCUICEquality.v`), where binder names are annotations that typing ignores.
-/

open Lean Erasure EraseProof
open Middle.Feat.Rec.WFCheck

namespace Middle.Feat.WF

/-- `normLet` without proof marks. -/
abbrev normN : Lean.Expr → Lean.Expr := normLet (fun _ => false)

/-- No metadata node. -/
def NoMData : Lean.Expr → Prop
  | .mdata _ _ => False
  | .app f a => NoMData f ∧ NoMData a
  | .lam _ t b _ | .forallE _ t b _ => NoMData t ∧ NoMData b
  | .letE _ t v b _ => NoMData t ∧ NoMData v ∧ NoMData b
  | .proj _ _ e => NoMData e
  | _ => True

theorem headThm_false (e : Lean.Expr) : headThm (fun _ => false) e = false := by
  unfold headThm; split <;> rfl

theorem normN_app (f a : Lean.Expr) : normN (.app f a) = .app (normN f) (normN a) := by
  show normLet _ _ = _
  rw [normLet, headThm_false]; rfl

theorem normN_const (c : Name) (us : List Level) : normN (.const c us) = .const c us := by
  show normLet _ _ = _
  simp [normLet]

theorem mkAppN_cons (f x : Lean.Expr) (xs : List Lean.Expr) :
    mkAppN f (x :: xs).toArray = mkAppN (.app f x) xs.toArray := by
  simp [mkAppN]; rfl

theorem mkAppN_snoc (f x : Lean.Expr) (xs : List Lean.Expr) :
    mkAppN f (xs ++ [x]).toArray = .app (mkAppN f xs.toArray) x := by
  simp [mkAppN]; rfl

theorem normN_mkAppN : ∀ (xs : List Lean.Expr) (f : Lean.Expr),
    normN (mkAppN f xs.toArray) = mkAppN (normN f) (xs.map normN).toArray
  | [], f => by simp [mkAppN]
  | x :: xs, f => by
    rw [mkAppN_cons, normN_mkAppN xs, normN_app, List.map_cons, mkAppN_cons]

theorem noMData_mkAppN : ∀ (xs : List Lean.Expr) (f : Lean.Expr),
    NoMData (mkAppN f xs.toArray) ↔ NoMData f ∧ ∀ x ∈ xs, NoMData x
  | [], f => by simp [mkAppN]
  | x :: xs, f => by
    rw [mkAppN_cons, noMData_mkAppN xs]
    simp only [NoMData, List.mem_cons, forall_eq_or_imp]
    tauto

/-! ## Inversion -/

theorem normN_eq_const {b : Lean.Expr} {c : Name} {us : List Level} (hb : NoMData b)
    (h : normN b = .const c us) : b = .const c us := by
  cases b <;> simp_all [normLet, NoMData, headThm_false]

theorem normN_eq_bvar {b : Lean.Expr} {i : Nat} (hb : NoMData b) (h : normN b = .bvar i) :
    b = .bvar i := by
  cases b <;> simp_all [normLet, NoMData, headThm_false]

theorem normN_eq_fvar {b : Lean.Expr} {x : FVarId} (hb : NoMData b) (h : normN b = .fvar x) :
    b = .fvar x := by
  cases b <;> simp_all [normLet, NoMData, headThm_false]

theorem normN_eq_sort {b : Lean.Expr} {u : Level} (hb : NoMData b) (h : normN b = .sort u) :
    b = .sort u := by
  cases b <;> simp_all [normLet, NoMData, headThm_false]

theorem normN_eq_lit {b : Lean.Expr} {l : Literal} (hb : NoMData b) (h : normN b = .lit l) :
    b = .lit l := by
  cases b <;> simp_all [normLet, NoMData, headThm_false]

theorem normN_eq_app {b f a : Lean.Expr} (hb : NoMData b) (h : normN b = .app f a) :
    ∃ g y, b = .app g y ∧ normN g = f ∧ normN y = a := by
  cases b <;> simp_all [normLet, NoMData, headThm_false]

theorem normN_eq_lam {b A c : Lean.Expr} (hb : NoMData b)
    (h : normN b = .lam .anonymous A c .default) :
    ∃ x A' c' bi, b = .lam x A' c' bi ∧ normN A' = A ∧ normN c' = c := by
  cases b <;> simp_all [normLet, NoMData, headThm_false]

theorem normN_eq_forallE {b A c : Lean.Expr} (hb : NoMData b)
    (h : normN b = .forallE .anonymous A c .default) :
    ∃ x A' c' bi, b = .forallE x A' c' bi ∧ normN A' = A ∧ normN c' = c := by
  cases b <;> simp_all [normLet, NoMData, headThm_false]

theorem normN_eq_letE {b T v c : Lean.Expr} (hb : NoMData b)
    (h : normN b = .letE .anonymous T v c false) :
    ∃ x T' v' c' nd, b = .letE x T' v' c' nd ∧ normN T' = T ∧ normN v' = v ∧ normN c' = c := by
  cases b <;> simp_all [normLet, NoMData, headThm_false]

theorem normN_eq_proj {b e : Lean.Expr} {S : Name} {i : Nat} (hb : NoMData b)
    (h : normN b = .proj S i e) : ∃ e', b = .proj S i e' ∧ normN e' = e := by
  cases b <;> simp_all [normLet, NoMData, headThm_false]

/-- **A spine of a constant after `normN`** is `normN` of a spine of the constant. -/
theorem normN_eq_spine {c : Name} {us : List Level} :
    ∀ (xs : List Lean.Expr) {b : Lean.Expr}, NoMData b →
      normN b = mkAppN (.const c us) xs.toArray →
      ∃ bs : List Lean.Expr, b = mkAppN (.const c us) bs.toArray ∧ bs.map normN = xs := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro b hb h
    exact ⟨[], normN_eq_const hb (by simpa [mkAppN] using h), rfl⟩
  | append_singleton ys x ih =>
    intro b hb h
    rw [mkAppN_snoc] at h
    obtain ⟨g, y, rfl, hg, hy⟩ := normN_eq_app hb h
    obtain ⟨bs, rfl, hbs⟩ := ih hb.1 hg
    exact ⟨bs ++ [y], by rw [mkAppN_snoc], by simp [hbs, hy]⟩

/-! ## The head of an application spine -/

theorem normN_getAppFn : ∀ {e : Lean.Expr}, NoMData e → (normN e).getAppFn = normN e.getAppFn
  | .app f a, h => by
    rw [normN_app, Lean.Expr.getAppFn, Lean.Expr.getAppFn]
    exact normN_getAppFn h.1
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    simp [normLet, Lean.Expr.getAppFn]
  | .lam .., _ | .forallE .., _ | .letE .., _ | .proj .., _ => by
    simp [normLet, Lean.Expr.getAppFn]
  | .mdata _ _, h => h.elim

theorem noMData_getAppFn : ∀ {e : Lean.Expr}, NoMData e → NoMData e.getAppFn
  | .app _ _, h => by rw [Lean.Expr.getAppFn]; exact noMData_getAppFn h.1
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const _ _, h | .lit _, h
  | .lam .., h | .forallE .., h | .letE .., h | .proj .., h | .mdata .., h => by
    simpa [Lean.Expr.getAppFn] using h

/-- Two terms without metadata that agree after `normN` have the same constant head. -/
theorem getAppFn_const_of_normN {f g : Lean.Expr} (hf : NoMData f) (hg : NoMData g)
    (h : normN f = normN g) {c : Name} {us : List Level} (hc : f.getAppFn = .const c us) :
    g.getAppFn = .const c us := by
  have h1 : normN g.getAppFn = .const c us := by
    rw [← normN_getAppFn hg, ← h, normN_getAppFn hf, hc, normN_const]
  exact normN_eq_const (noMData_getAppFn hg) h1

theorem specialHead_normN {ζ : Metalean.Sigs} {B : Binds ζ} {f g : Lean.Expr} (hf : NoMData f)
    (hg : NoMData g) (h : normN f = normN g) (hs : SpecialHead B g) : SpecialHead B f :=
  let ⟨c, us, b, hc, hb, hsp⟩ := hs
  ⟨c, us, b, getAppFn_const_of_normN hg hf h.symm hc, hb, hsp⟩

/-! ## The transport -/

/-- **The translation along `normN`**: a term without metadata that agrees after `normN` with a
translated term without metadata has the same translation. -/
theorem trM_normN {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {a : Lean.Expr} {t : Metalean.Expr ζ lps.length n} (ha : TrM E B lps Γ Δ a t) :
    ∀ {b : Lean.Expr}, NoMData a → NoMData b → normN a = normN b → TrM E B lps Γ Δ b t := by
  induction ha with
  | bvar h =>
    intro b _ hb hab
    obtain rfl := normN_eq_bvar hb (hab.symm.trans rfl)
    exact .bvar h
  | fvar h =>
    intro b _ hb hab
    obtain rfl := normN_eq_fvar hb (hab.symm.trans rfl)
    exact .fvar h
  | sort h =>
    intro b _ hb hab
    obtain rfl := normN_eq_sort hb (hab.symm.trans rfl)
    exact .sort h
  | const h1 h2 =>
    intro b _ hb hab
    rw [normN_const] at hab
    obtain rfl := normN_eq_const hb hab.symm
    exact .const h1 h2
  | lit h1 h2 h3 =>
    intro b _ hb hab
    obtain rfl := normN_eq_lit hb (hab.symm.trans rfl)
    exact .lit h1 h2 h3
  | @special c us n Γ Δ as as' bnd t hB hsp hlen _ hsat ih =>
    intro b ha hb hab
    rw [normN_mkAppN, normN_const] at hab
    obtain ⟨bs, rfl, hbs⟩ := normN_eq_spine _ hb hab.symm
    have hna := ((noMData_mkAppN _ _).1 ha).2
    have hnb := ((noMData_mkAppN _ _).1 hb).2
    have hlb : bs.length = as.length := by rw [← List.length_map (f := normN), hbs, List.length_map]
    refine .special hB hsp (hlb.trans hlen) (fun i b' a' hb' ha' => ?_) hsat
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hb'
    have hi' : i < as.length := hlb ▸ hi
    have hm : normN as[i] = normN bs[i] := by
      have := congrArg (·[i]?) hbs
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.map_some, Option.some.injEq] at this
      exact this.symm
    exact ih i as[i] a' (List.getElem?_eq_getElem hi') ha'
      (hna _ (List.getElem_mem hi')) (hnb _ (List.getElem_mem hi)) hm
  | app hns _ _ ihf iha =>
    intro b ha hb hab
    rw [normN_app] at hab
    obtain ⟨g, y, rfl, hg, hy⟩ := normN_eq_app hb hab.symm
    exact .app (fun hs => hns (specialHead_normN ha.1 hb.1 hg.symm hs)) (ihf ha.1 hb.1 hg.symm)
      (iha ha.2 hb.2 hy.symm)
  | lam _ _ ihA ihb =>
    intro b ha hb hab
    obtain ⟨x, A', c', bi, rfl, hA, hc⟩ := normN_eq_lam hb (hab.symm.trans rfl)
    exact .lam (ihA ha.1 hb.1 hA.symm) (ihb ha.2 hb.2 hc.symm)
  | forallE _ _ ihA ihb =>
    intro b ha hb hab
    obtain ⟨x, A', c', bi, rfl, hA, hc⟩ := normN_eq_forallE hb (hab.symm.trans rfl)
    exact .forallE (ihA ha.1 hb.1 hA.symm) (ihb ha.2 hb.2 hc.symm)
  | letE _ _ _ ihT ihv ihb =>
    intro b ha hb hab
    obtain ⟨x, T', v', c', nd, rfl, hT, hv, hc⟩ := normN_eq_letE hb (hab.symm.trans rfl)
    exact .letE (ihT ha.1 hb.1 hT.symm) (ihv ha.2.1 hb.2.1 hv.symm) (ihb ha.2.2 hb.2.2 hc.symm)
  | mdata _ _ =>
    intro b ha
    exact ha.elim
  | projStruct hst hi hB _ hty ih =>
    intro b ha hb hab
    obtain ⟨e', rfl, he⟩ := normN_eq_proj hb (hab.symm.trans rfl)
    exact .projStruct hst hi hB (ih ha hb he.symm) hty
  | projProof hi hB hs hc hnr hlt hns _ hty ih =>
    intro b ha hb hab
    obtain ⟨e', rfl, he⟩ := normN_eq_proj hb (hab.symm.trans rfl)
    exact .projProof hi hB hs hc hnr hlt hns (ih ha hb he.symm) hty

end Middle.Feat.WF
