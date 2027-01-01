import Middle.InstSpec.Static
import Middle.LBoxNat.Realizer
import Middle.Shrink.Div.ShrWFun

/-!
# The relation of the local reducer

`RR R lenv lenv' t t'`: the relation `SS` (`Middle/LBoxNat/ShrinkS.lean`) without the inlining of constants, with
two more rules:

* `iota`: a match whose scrutinee is related to an application of a constructor to values is related to the
  branch with these arguments substituted;
* `projIota`: the same for a projection.

The terms that a rule substitutes are `SVal`s: the `VLikeS` of `SS`, and applications of a constructor to `SVal`s. A
closed `SVal` is fixed (`SVal.fixed`): every strict evaluation returns the term itself.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS encLit?)

namespace Middle.Red

open Middle (IsSynVal csubstB_get closednB_get)
open Middle.InstSpec (substArgs closedn_substArgs csubst_substArgs csubst_ctorApps map_drop_eq)
open Middle.LBoxNat

/-- The terms that the reducer substitutes. -/
inductive SVal (R : Realizer) (L : GlobalDeclarations) : LBTerm → Prop
  | v {v : LBTerm} : VLikeS R L v → SVal R L v
  | ctor {i : InductiveId} {c : Nat} {xs : List LBTerm} : (∀ x ∈ xs, SVal R L x) →
      SVal R L (mkApps (.construct i c []) xs)

theorem synVal_fixed {R : Realizer} {L : GlobalDeclarations} {t : LBTerm} (h : IsSynVal t = true) :
    FixedS R L t := fun _ hw => evalS_synVal h hw

/-- A closed `SVal` is fixed. -/
theorem SVal.fixed {R : Realizer} {L : GlobalDeclarations} {v : LBTerm} (h : SVal R L v) :
    EraseProof.closedn 0 v = true → FixedS R L v := by
  induction h with
  | v h =>
    intro hc
    rcases h with h | ⟨i, rfl⟩ | ⟨-, h⟩
    · exact synVal_fixed h
    · simp [EraseProof.closedn] at hc
    · exact h
  | ctor _ ih =>
    intro hc
    exact fixedS_ctorSpine _ fun x hx => ih x hx ((cl_mkApps.mp hc).2 x hx)

theorem SVal.csubst {R : Realizer} {L : GlobalDeclarations} {u v : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hf : FixedS R L u) (h : SVal R L v) (k : Nat) : SVal R L (EraseProof.csubst u k v) := by
  induction h with
  | v h => exact .v (VLikeS.csubst hu (.inr hf) h k)
  | ctor _ ih =>
    rw [csubst_ctorApps]
    refine .ctor fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ih y hy

mutual
/-- The relation of the reducer (see the head of the file). -/
inductive RR (R : Realizer) (lenv lenv' : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : RR R lenv lenv' .box .box
  | bvar (n : Nat) : RR R lenv lenv' (.bvar n) (.bvar n)
  | fvar (x : FVarId) : RR R lenv lenv' (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : RR R lenv lenv' b b' → isLimbs na = false →
      RR R lenv lenv' (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : RR R lenv lenv' b b' → RR R lenv lenv' c c' →
      RR R lenv lenv' (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : RR R lenv lenv' f f' → RR R lenv lenv' a a' →
      RR R lenv lenv' (.app f a) (.app f' a')
  | const (kn : Kername) : RR R lenv lenv' (.const kn) (.const kn)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : RRL R lenv lenv' as as' →
      RR R lenv lenv' (.construct i c as) (.construct i c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      RR R lenv lenv' d d' → RRB R lenv lenv' bs bs' → RR R lenv lenv' (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : RR R lenv lenv' d d' →
      RR R lenv lenv' (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : RRD R lenv lenv' ds ds' →
      RR R lenv lenv' (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : RR R lenv lenv' (.prim p) (.prim p)
  | enc {na : BinderName} {b : LBTerm} : encLit? (.lambda na b) ≠ none →
      closedn 0 (.lambda na b) = true → RR R lenv lenv' (.lambda na b) (.lambda na b)
  | betaSubst {na : BinderName} {f b' a a' : LBTerm} : RR R lenv lenv' f (.lambda na b') →
      RR R lenv lenv' a a' → SVal R lenv' a' → RR R lenv lenv' (.app f a) (Middle.subst a' 0 b')
  | letSubst {na : BinderName} {b v' c c' : LBTerm} : SVal R lenv' v' →
      RR R lenv lenv' b v' → RR R lenv lenv' c c' → RR R lenv lenv' (.letIn na b c) (Middle.subst v' 0 c')
  | iota {ip : InductiveId × Nat} {i : InductiveId} {c : Nat} {d : LBTerm} {xs : List LBTerm}
      {brs brs' : List (List BinderName × LBTerm)} {br' : List BinderName × LBTerm} :
      RR R lenv lenv' d (mkApps (.construct i c []) xs) → (∀ x ∈ xs, SVal R lenv' x) →
      RRB R lenv lenv' brs brs' → brs'[c]? = some br' → (xs.drop ip.2).length = br'.1.length →
      RR R lenv lenv' (.case ip d brs) (substArgs (xs.drop ip.2) br'.2)
  | projIota {p : ProjectionInfo} {i : InductiveId} {d : LBTerm} {xs : List LBTerm} {a' : LBTerm} :
      RR R lenv lenv' d (mkApps (.construct i 0 []) xs) → (∀ x ∈ xs, SVal R lenv' x) →
      xs[p.paramCount + p.fieldIdx]? = some a' → RR R lenv lenv' (.proj p d) a'
/-- `RR` on argument lists. -/
inductive RRL (R : Realizer) (lenv lenv' : GlobalDeclarations) : List LBTerm → List LBTerm → Prop
  | nil : RRL R lenv lenv' [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : RR R lenv lenv' a a' → RRL R lenv lenv' as as' →
      RRL R lenv lenv' (a :: as) (a' :: as')
/-- `RR` on case branches (same binders). -/
inductive RRB (R : Realizer) (lenv lenv' : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : RRB R lenv lenv' [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      RR R lenv lenv' b b' → RRB R lenv lenv' bs bs' → RRB R lenv lenv' ((ns, b) :: bs) ((ns, b') :: bs')
/-- `RR` on fixpoint bodies (same names and indices). -/
inductive RRD (R : Realizer) (lenv lenv' : GlobalDeclarations) :
    List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : RRD R lenv lenv' [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      RR R lenv lenv' b b' → RRD R lenv lenv' ds ds' → RRD R lenv lenv' (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-! ## Lengths and lookups -/

theorem RRL.length {as as' : List LBTerm} (h : RRL R lenv lenv' as as') : as.length = as'.length := by
  induction as generalizing as' with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons _ h' => simp [ih h']

theorem RRD.length {ds ds' : List (@FixDef LBTerm)} (h : RRD R lenv lenv' ds ds') :
    ds.length = ds'.length := by
  induction ds generalizing ds' with
  | nil => cases h; rfl
  | cons d ds ih => cases h with | cons _ h' => simp [ih h']

theorem RRL.get {as as' : List LBTerm} (h : RRL R lenv lenv' as as') {i : Nat} {a : LBTerm}
    (hi : as[i]? = some a) : ∃ a', as'[i]? = some a' ∧ RR R lenv lenv' a a' := by
  induction as generalizing as' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem RRB.get {bs bs' : List (List BinderName × LBTerm)} (h : RRB R lenv lenv' bs bs') {i : Nat}
    {br : List BinderName × LBTerm} (hi : bs[i]? = some br) :
    ∃ b', bs'[i]? = some (br.1, b') ∧ RR R lenv lenv' br.2 b' := by
  induction bs generalizing bs' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem RRD.get {ds ds' : List (@FixDef LBTerm)} (h : RRD R lenv lenv' ds ds') {i : Nat}
    {d : @FixDef LBTerm} (hi : ds[i]? = some d) :
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ RR R lenv lenv' d.body b' := by
  induction ds generalizing ds' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem RRL.append : ∀ {as as' bs bs' : List LBTerm}, RRL R lenv lenv' as as' → RRL R lenv lenv' bs bs' →
    RRL R lenv lenv' (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h' => h'
  | _ :: _, _ :: _, _, _, .cons ha h, h' => .cons ha (RRL.append h h')

theorem RRL.drop : ∀ {as as' : List LBTerm}, RRL R lenv lenv' as as' → ∀ n : Nat,
    RRL R lenv lenv' (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp only [List.drop_nil]; exact .nil
  | _ :: _, _ :: _, .cons ha h, 0 => .cons ha h
  | _ :: _, _ :: _, .cons _ h, n + 1 => RRL.drop h n

theorem RRL.reverse : ∀ {as as' : List LBTerm}, RRL R lenv lenv' as as' →
    RRL R lenv lenv' as.reverse as'.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha h => by
    simp only [List.reverse_cons]
    exact (RRL.reverse h).append (.cons ha .nil)

/-- Related spines. -/
theorem RR.mkApps : ∀ {as as' : List LBTerm}, RRL R lenv lenv' as as' → ∀ {f f' : LBTerm},
    RR R lenv lenv' f f' → RR R lenv lenv' (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | [], [], .nil, _, _, hf => hf
  | _ :: _, _ :: _, .cons ha h, _, _, hf => RR.mkApps h (.app hf ha)

/-! ## Closedness -/

mutual
/-- `RR` preserves closedness. -/
theorem RR.closedn {t t' : LBTerm} : RR R lenv lenv' t t' → ∀ k, closedn k t = true → closedn k t' = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .enc _ _, _, h => h
  | .lambda hb _, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact RR.closedn hb _ h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨RR.closedn hb _ h.1, RR.closedn hc _ h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨RR.closedn hf _ h.1, RR.closedn ha _ h.2⟩
  | .const _, _, h => h
  | .construct has, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact RRL.closedn has _ h
  | .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨RR.closedn hd _ h.1, RRB.closedn hbs _ h.2⟩
  | .proj hd, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact RR.closedn hd _ h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢
    rw [← RRD.length hds]; exact RRD.closedn hds _ h
  | .prim _, _, h => h
  | .betaSubst hf ha _, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    have := RR.closedn hf _ h.1
    simp only [EraseProof.closedn] at this
    exact Middle.closedn_subst _ 0 k this (Nat.zero_le _) (by rw [Nat.sub_zero]; exact RR.closedn ha _ h.2)
  | .letSubst _ hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    exact Middle.closedn_subst _ 0 k (RR.closedn hc _ h.2) (Nat.zero_le _)
      (by rw [Nat.sub_zero]; exact RR.closedn hb _ h.1)
  | .iota hd _ hbs hbr hl, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    have h1 := (cl_mkApps.mp (RR.closedn hd _ h.1)).2
    refine closedn_substArgs _ _ k (fun a ha => h1 a (List.mem_of_mem_drop ha)) ?_
    rw [hl]
    exact cl_getB (RRB.closedn hbs _ h.2) hbr
  | .projIota hd _ ha, k, h => by
    simp only [EraseProof.closedn] at h
    exact (cl_mkApps.mp (RR.closedn hd _ h)).2 _ (List.mem_of_getElem? ha)
theorem RRL.closedn {as as' : List LBTerm} : RRL R lenv lenv' as as' → ∀ k, closednL k as = true →
    closednL k as' = true
  | .nil, _, h => h
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢
    exact ⟨RR.closedn ha _ h.1, RRL.closedn has _ h.2⟩
theorem RRB.closedn {bs bs' : List (List BinderName × LBTerm)} : RRB R lenv lenv' bs bs' → ∀ k,
    closednB k bs = true → closednB k bs' = true
  | .nil, _, h => h
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨RR.closedn hb _ h.1, RRB.closedn hbs _ h.2⟩
theorem RRD.closedn {ds ds' : List (@FixDef LBTerm)} : RRD R lenv lenv' ds ds' → ∀ k,
    closednD k ds = true → closednD k ds' = true
  | .nil, _, h => h
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨RR.closedn hb _ h.1, RRD.closedn hds _ h.2⟩
end

/-! ## Closed substitution -/

mutual
/-- **`RR` is closed under the closed substitution of related closed terms.** -/
theorem RR.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : FixedS R lenv' u') (huu : RR R lenv lenv' u u') {t t' : LBTerm} :
    RR R lenv lenv' t t' → ∀ k, RR R lenv lenv' (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split
      · exact .bvar _
      · exact .bvar _
  | .fvar x, _ => .fvar x
  | .lambda hb hn, k => .lambda (RR.csubst hu hu' hfx huu hb (k + 1)) hn
  | .enc he hc, k => by
    rw [csubst_closedn u _ 0 k hc (Nat.zero_le _), csubst_closedn u' _ 0 k hc (Nat.zero_le _)]
    exact .enc he hc
  | .letIn hb hc, k => .letIn (RR.csubst hu hu' hfx huu hb k) (RR.csubst hu hu' hfx huu hc (k + 1))
  | .app hf ha, k => .app (RR.csubst hu hu' hfx huu hf k) (RR.csubst hu hu' hfx huu ha k)
  | .const kn, _ => .const kn
  | .construct has, k => .construct (RRL.csubst hu hu' hfx huu has k)
  | .case hd hbs, k => .case (RR.csubst hu hu' hfx huu hd k) (RRB.csubst hu hu' hfx huu hbs k)
  | .proj hd, k => .proj (RR.csubst hu hu' hfx huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]
    rw [← RRD.length hds]
    exact .fix (RRD.csubst hu hu' hfx huu hds _)
  | .prim p, _ => .prim p
  | .betaSubst hf ha hv, k => by
    simp only [EraseProof.csubst]
    rw [Middle.csubst_subst hu' _ _ 0 k (Nat.zero_le _), Nat.sub_zero]
    have h1 := RR.csubst hu hu' hfx huu hf k
    simp only [EraseProof.csubst] at h1
    exact .betaSubst h1 (RR.csubst hu hu' hfx huu ha k) (hv.csubst hu' hfx k)
  | .letSubst hv hs hc, k => by
    simp only [EraseProof.csubst]
    rw [Middle.csubst_subst hu' _ _ 0 k (Nat.zero_le _), Nat.sub_zero]
    exact .letSubst (hv.csubst hu' hfx k) (RR.csubst hu hu' hfx huu hs k) (RR.csubst hu hu' hfx huu hc (k + 1))
  | .iota (br' := br') hd hv hbs hbr hl, k => by
    have h1 := RR.csubst hu hu' hfx huu hd k
    rw [csubst_ctorApps] at h1
    have h2 := csubstB_get (u := u') (k := k) hbr
    rw [csubst_substArgs hu', map_drop_eq, hl]
    refine .iota (br' := (br'.1, EraseProof.csubst u' (k + br'.1.length) br'.2)) h1 ?_
      (RRB.csubst hu hu' hfx huu hbs k) h2 ?_
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hv y hy).csubst hu' hfx k
    · rw [← map_drop_eq, List.length_map]; exact hl
  | .projIota hd hv ha, k => by
    have h1 := RR.csubst hu hu' hfx huu hd k
    rw [csubst_ctorApps] at h1
    refine .projIota h1 ?_ (by rw [List.getElem?_map, ha]; rfl)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hv y hy).csubst hu' hfx k
theorem RRL.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : FixedS R lenv' u') (huu : RR R lenv lenv' u u') {as as' : List LBTerm} :
    RRL R lenv lenv' as as' → ∀ k, RRL R lenv lenv' (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (RR.csubst hu hu' hfx huu ha k) (RRL.csubst hu hu' hfx huu has k)
theorem RRB.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : FixedS R lenv' u') (huu : RR R lenv lenv' u u') {bs bs' : List (List BinderName × LBTerm)} :
    RRB R lenv lenv' bs bs' → ∀ k, RRB R lenv lenv' (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (RR.csubst hu hu' hfx huu hb _) (RRB.csubst hu hu' hfx huu hbs k)
theorem RRD.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : FixedS R lenv' u') (huu : RR R lenv lenv' u u') {ds ds' : List (@FixDef LBTerm)} :
    RRD R lenv lenv' ds ds' → ∀ k, RRD R lenv lenv' (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (RR.csubst hu hu' hfx huu hb k) (RRD.csubst hu hu' hfx huu hds k)
end

/-- `RR` is closed under `substl` of related closed terms. -/
theorem RR.substl : ∀ {us us' : List LBTerm}, RRL R lenv lenv' us us' →
    (∀ u ∈ us, EraseProof.closedn 0 u = true) → (∀ u ∈ us', EraseProof.closedn 0 u = true) →
    (∀ u ∈ us', FixedS R lenv' u) →
    ∀ {t t' : LBTerm}, RR R lenv lenv' t t' → RR R lenv lenv' (EraseProof.substl us t) (EraseProof.substl us' t')
  | [], [], _, _, _, _, _, _, h => h
  | u :: us, u' :: us', .cons hu hus, hc, hc', hf, t, t', h => by
    show RR R lenv lenv' (EraseProof.substl us (EraseProof.csubst u 0 t))
      (EraseProof.substl us' (EraseProof.csubst u' 0 t'))
    exact RR.substl hus (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      (fun v hv => hc' v (List.mem_cons_of_mem _ hv)) (fun v hv => hf v (List.mem_cons_of_mem _ hv))
      (RR.csubst (hc u List.mem_cons_self) (hc' u' List.mem_cons_self) (hf u' List.mem_cons_self) hu h 0)

end Middle.Red
