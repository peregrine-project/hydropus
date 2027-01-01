import Middle.ComposeK.Word.Unb.Defs
import Middle.LBoxNat.ShrinkSEval

/-!
# The relation between a term and its represented form: lists, closedness, substitution, inversions

The lemmas on `UB T` that the simulation (`Sim.lean`) needs, in the form of those on `SS` (`LBoxNat/ShrinkS.lean`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.PassB.N (encLit?)
open Middle (noOcc noOccL noOccB noOccD csubst_noOcc noOcc_csubst mkApps_snoc')
open Middle.PG (mkApps_ctor_inj app_eq_ctorSpine)
open NaturalModel.EraseSim2 (cl_mkApps)

namespace Middle.Word

open Middle.LBoxNat

variable {T : TySet}

/-! ## Lists -/

theorem UBL.length : ∀ {as as' : List LBTerm}, UBL T as as' → as.length = as'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [UBL.length h]

theorem UBD.length : ∀ {ds ds' : List (@FixDef LBTerm)}, UBD T ds ds' → ds.length = ds'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [UBD.length h]

theorem UBL.append : ∀ {as as' bs bs' : List LBTerm}, UBL T as as' → UBL T bs bs' → UBL T (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons ha h, h' => .cons ha (UBL.append h h')

theorem UBL.drop : ∀ {as as' : List LBTerm}, UBL T as as' → ∀ n, UBL T (as.drop n) (as'.drop n)
  | _, _, .nil, _ => by simp only [List.drop_nil]; exact .nil
  | _, _, .cons ha h, 0 => .cons ha h
  | _, _, .cons _ h, n + 1 => UBL.drop h n

theorem UBL.reverse : ∀ {as as' : List LBTerm}, UBL T as as' → UBL T as.reverse as'.reverse
  | _, _, .nil => .nil
  | _, _, .cons ha h => by
    simp only [List.reverse_cons]
    exact (UBL.reverse h).append (.cons ha .nil)

theorem UBL.get : ∀ {as as' : List LBTerm}, UBL T as as' → ∀ {i : Nat} {a : LBTerm}, as[i]? = some a →
    ∃ a', as'[i]? = some a' ∧ UB T a a'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hx _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hx⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact UBL.get hs h

theorem UBB.get : ∀ {bs bs' : List (List BinderName × LBTerm)}, UBB T bs bs' → ∀ {i : Nat} {br : List BinderName × LBTerm},
    bs[i]? = some br → ∃ b', bs'[i]? = some (br.1, b') ∧ UB T br.2 b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hx _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hx⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact UBB.get hs h

theorem UBD.get : ∀ {ds ds' : List (@FixDef LBTerm)}, UBD T ds ds' → ∀ {i : Nat} {d : @FixDef LBTerm}, ds[i]? = some d →
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ UB T d.body b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hx _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hx⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact UBD.get hs h

theorem UB.mkApps : ∀ {as as' : List LBTerm}, UBL T as as' → ∀ {f f' : LBTerm}, UB T f f' →
    UB T (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | _, _, .nil, _, _, hf => hf
  | _, _, .cons ha h, _, _, hf => UB.mkApps h (.app hf ha)

/-! ## `boxLets` -/

theorem closedn_boxLets : ∀ (ns : List BinderName) (b : LBTerm) (k : Nat),
    closedn k (boxLets ns b) = closedn (k + ns.length) b
  | [], _, _ => rfl
  | n :: ns, b, k => by
    simp only [boxLets, closedn, Bool.true_and, closedn_boxLets ns b (k + 1), List.length_cons]
    congr 1; omega

theorem csubst_boxLets (u : LBTerm) : ∀ (ns : List BinderName) (b : LBTerm) (k : Nat),
    csubst u k (boxLets ns b) = boxLets ns (csubst u (k + ns.length) b)
  | [], _, _ => rfl
  | n :: ns, b, k => by
    simp only [boxLets, csubst, csubst_boxLets u ns b (k + 1), List.length_cons]
    congr 3; omega

/-! ## Closedness -/

mutual
/-- `UB` preserves closedness. -/
theorem UB.closedn {t t' : LBTerm} : UB T t t' → ∀ k, closedn k t = true → closedn k t' = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .enc _ _, _, h => h
  | .lambda hb _, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact UB.closedn hb _ h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨UB.closedn hb _ h.1, UB.closedn hc _ h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨UB.closedn hf _ h.1, UB.closedn ha _ h.2⟩
  | .const _, _, h => h
  | .construct _ has, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact UBL.closedn has _ h
  | .case _ hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨UB.closedn hd _ h.1, UBB.closedn hbs _ h.2⟩
  | .proj _ hd, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact UB.closedn hd _ h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢
    rw [← UBD.length hds]; exact UBD.closedn hds _ h
  | .prim _, _, h => h
  | .field _ _ hget ha, k, h => UB.closedn ha k ((cl_mkApps.mp h).2 _ (List.mem_of_getElem? hget))
  | .caseF (ns := ns) _ hd hl _ hb, k, h => by
    simp only [EraseProof.closedn, closednB, Bool.and_eq_true, List.length_cons, Bool.and_true] at h ⊢
    refine ⟨UB.closedn hd _ h.1, ?_⟩
    rw [closedn_boxLets, show k + 1 + ns.length = k + (ns.length + 1) by omega]
    exact UB.closedn hb _ h.2
  | .projF _ _ hd, k, h => by
    simp only [EraseProof.closedn] at h; exact UB.closedn hd _ h
theorem UBL.closedn {as as' : List LBTerm} : UBL T as as' → ∀ k, closednL k as = true → closednL k as' = true
  | .nil, _, h => h
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢
    exact ⟨UB.closedn ha _ h.1, UBL.closedn has _ h.2⟩
theorem UBB.closedn {bs bs' : List (List BinderName × LBTerm)} : UBB T bs bs' → ∀ k, closednB k bs = true →
    closednB k bs' = true
  | .nil, _, h => h
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨UB.closedn hb _ h.1, UBB.closedn hbs _ h.2⟩
theorem UBD.closedn {ds ds' : List (@FixDef LBTerm)} : UBD T ds ds' → ∀ k, closednD k ds = true → closednD k ds' = true
  | .nil, _, h => h
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨UB.closedn hb _ h.1, UBD.closedn hds _ h.2⟩
end

/-! ## Closed substitution -/

mutual
/-- **`UB` is closed under the closed substitution of related closed terms.** -/
theorem UB.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (huu : UB T u u') {t t' : LBTerm} : UB T t t' → ∀ k, UB T (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split <;> exact .bvar _
  | .fvar x, _ => .fvar x
  | .lambda hb hn, k => .lambda (UB.csubst hu hu' huu hb (k + 1)) hn
  | .enc he hc, k => by
    rw [csubst_closedn u _ 0 k hc (Nat.zero_le _), csubst_closedn u' _ 0 k hc (Nat.zero_le _)]
    exact .enc he hc
  | .letIn hb hc, k => .letIn (UB.csubst hu hu' huu hb k) (UB.csubst hu hu' huu hc (k + 1))
  | .app hf ha, k => .app (UB.csubst hu hu' huu hf k) (UB.csubst hu hu' huu ha k)
  | .const kn, _ => .const kn
  | .construct hT has, k => .construct hT (UBL.csubst hu hu' huu has k)
  | .case hT hd hbs, k => .case hT (UB.csubst hu hu' huu hd k) (UBB.csubst hu hu' huu hbs k)
  | .proj hT hd, k => .proj hT (UB.csubst hu hu' huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]
    rw [← UBD.length hds]
    exact .fix (UBD.csubst hu hu' huu hds _)
  | .prim p, _ => .prim p
  | .field hT hl hget ha, k => by
    rw [Middle.PG.csubst_mkApps]
    exact .field hT (by simpa using hl) (by simp [hget]) (UB.csubst hu hu' huu ha k)
  | .caseF (nf := nf) (b := b) (ns := ns) hT hd hl hn hb, k => by
    simp only [EraseProof.csubst, csubstB, List.length_cons, csubst_boxLets]
    have e : k + 1 + ns.length = k + (ns.length + 1) := by omega
    rw [e]
    refine .caseF hT (UB.csubst hu hu' huu hd k) hl (fun j hj => ?_) (UB.csubst hu hu' huu hb _)
    exact noOcc_csubst hu b j (k + ns.length) (hn j hj) (by omega)
  | .projF hT h0 hd, k => .projF hT h0 (UB.csubst hu hu' huu hd k)
theorem UBL.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (huu : UB T u u') {as as' : List LBTerm} : UBL T as as' → ∀ k, UBL T (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (UB.csubst hu hu' huu ha k) (UBL.csubst hu hu' huu has k)
theorem UBB.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (huu : UB T u u') {bs bs' : List (List BinderName × LBTerm)} : UBB T bs bs' → ∀ k, UBB T (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (UB.csubst hu hu' huu hb _) (UBB.csubst hu hu' huu hbs k)
theorem UBD.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (huu : UB T u u') {ds ds' : List (@FixDef LBTerm)} : UBD T ds ds' → ∀ k, UBD T (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (UB.csubst hu hu' huu hb k) (UBD.csubst hu hu' huu hds k)
end

theorem UB.substl : ∀ {us us' : List LBTerm}, UBL T us us' → (∀ u ∈ us, EraseProof.closedn 0 u = true) →
    (∀ u ∈ us', EraseProof.closedn 0 u = true) → ∀ {t t' : LBTerm}, UB T t t' →
      UB T (EraseProof.substl us t) (EraseProof.substl us' t')
  | _, _, .nil, _, _, _, _, h => h
  | u :: us, u' :: us', .cons hu hus, hc, hc', t, t', h => by
    show UB T (EraseProof.substl us (EraseProof.csubst u 0 t)) (EraseProof.substl us' (EraseProof.csubst u' 0 t'))
    exact UB.substl hus (fun v hv => hc v (List.mem_cons_of_mem _ hv)) (fun v hv => hc' v (List.mem_cons_of_mem _ hv))
      (UB.csubst (hc u List.mem_cons_self) (hc' u' List.mem_cons_self) hu h 0)

theorem ubL_replicate_box : ∀ n : Nat, UBL T (List.replicate n LBTerm.box) (List.replicate n LBTerm.box)
  | 0 => .nil
  | n + 1 => .cons .box (ubL_replicate_box n)

/-! ## Inversions

A case on `UB T t t'` meets the rule `field`, whose source is a spine; the lemmas rule it out by the head. -/

theorem ne_spine {t : LBTerm} (h : ∀ f a, t ≠ .app f a) {i : InductiveId} {as : List LBTerm} (hl : 0 < as.length) :
    t ≠ EraseProof.mkApps (.construct i 0 []) as := by
  rcases List.eq_nil_or_concat as with rfl | ⟨init, b, rfl⟩
  · cases hl
  · rw [List.concat_eq_append, mkApps_snoc']; exact h _ _

/-- What the inversions ask of the types: a represented type has a field. -/
def Pos (T : TySet) : Prop := ∀ i np nf, T i = some (np, nf) → 0 < nf

theorem TysOK.pos {L : GlobalDeclarations} (h : TysOK L T) : Pos T := fun i np nf e => (h.decl i np nf e).1

theorem ub_box_inv (hp : Pos T) {x : LBTerm} (h : UB T .box x) : x = .box := by
  generalize e : LBTerm.box = t at h
  cases h with
  | field hT hl => exact absurd e (ne_spine (fun _ _ => by simp) (by have := hp _ _ _ hT; omega))
  | box => rfl
  | _ => cases e

theorem ub_prim_inv (hp : Pos T) {p : PrimVal} {x : LBTerm} (h : UB T (.prim p) x) : x = .prim p := by
  generalize e : LBTerm.prim p = t at h
  cases h with
  | field hT hl => exact absurd e (ne_spine (fun _ _ => by simp) (by have := hp _ _ _ hT; omega))
  | prim => rfl
  | _ => cases e

theorem ub_const_inv (hp : Pos T) {c : Kername} {x : LBTerm} (h : UB T (.const c) x) : x = .const c := by
  generalize e : LBTerm.const c = t at h
  cases h with
  | field hT hl => exact absurd e (ne_spine (fun _ _ => by simp) (by have := hp _ _ _ hT; omega))
  | const => rfl
  | _ => cases e

theorem ub_lambda_inv (hp : Pos T) {na : BinderName} {b x : LBTerm} (h : UB T (.lambda na b) x) :
    (∃ b', x = .lambda na b' ∧ UB T b b' ∧ isLimbs na = false) ∨
      (x = .lambda na b ∧ encLit? (.lambda na b) ≠ none ∧ closedn 0 (.lambda na b) = true) := by
  generalize e : LBTerm.lambda na b = t at h
  cases h with
  | field hT hl => exact absurd e (ne_spine (fun _ _ => by simp) (by have := hp _ _ _ hT; omega))
  | lambda hb hn => cases e; exact .inl ⟨_, rfl, hb, hn⟩
  | enc he hc => cases e; exact .inr ⟨rfl, he, hc⟩
  | _ => cases e

theorem ub_letIn_inv (hp : Pos T) {na : BinderName} {b c x : LBTerm} (h : UB T (.letIn na b c) x) :
    ∃ b' c', x = .letIn na b' c' ∧ UB T b b' ∧ UB T c c' := by
  generalize e : LBTerm.letIn na b c = t at h
  cases h with
  | field hT hl => exact absurd e (ne_spine (fun _ _ => by simp) (by have := hp _ _ _ hT; omega))
  | letIn hb hc => cases e; exact ⟨_, _, rfl, hb, hc⟩
  | _ => cases e

theorem ub_fix_inv (hp : Pos T) {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm} (h : UB T (.fix ds i) x) :
    ∃ ds', x = .fix ds' i ∧ UBD T ds ds' := by
  generalize e : LBTerm.fix ds i = t at h
  cases h with
  | field hT hl => exact absurd e (ne_spine (fun _ _ => by simp) (by have := hp _ _ _ hT; omega))
  | fix hd => cases e; exact ⟨_, rfl, hd⟩
  | _ => cases e

theorem ub_ctor0_inv (hp : Pos T) {i : InductiveId} {c : Nat} {x : LBTerm} (h : UB T (.construct i c []) x) :
    x = .construct i c [] ∧ T i = none := by
  generalize e : LBTerm.construct i c [] = t at h
  cases h with
  | field hT hl => exact absurd e (ne_spine (fun _ _ => by simp) (by have := hp _ _ _ hT; omega))
  | construct hT hl => cases e; cases hl; exact ⟨rfl, hT⟩
  | _ => cases e

theorem ub_case_inv (hp : Pos T) {i : InductiveId} {np : Nat} {d x : LBTerm} {bs : List (List BinderName × LBTerm)}
    (h : UB T (.case (i, np) d bs) x) :
    (T i = none ∧ ∃ d' bs', x = .case (i, np) d' bs' ∧ UB T d d' ∧ UBB T bs bs') ∨
    (∃ nf n ns b d' b', T i = some (np, nf) ∧ bs = (n :: ns, b) :: List.nil ∧ x = .letIn n d' (boxLets ns b') ∧ UB T d d' ∧
      ns.length + 1 = nf ∧ (∀ j, j + 1 < nf → noOcc j b = true) ∧ UB T b b') := by
  generalize e : LBTerm.case (i, np) d bs = t at h
  cases h with
  | field hT hl => exact absurd e (ne_spine (fun _ _ => by simp) (by have := hp _ _ _ hT; omega))
  | case hT hd hb => cases e; exact .inl ⟨hT, _, _, rfl, hd, hb⟩
  | caseF hT hd hl hn hb => cases e; exact .inr ⟨_, _, _, _, _, _, hT, rfl, rfl, hd, hl, hn, hb⟩
  | _ => cases e

theorem ub_proj_inv (hp : Pos T) {p : ProjectionInfo} {d x : LBTerm} (h : UB T (.proj p d) x) :
    (T p.indType = none ∧ ∃ d', x = .proj p d' ∧ UB T d d') ∨
    (∃ nf, T p.indType = some (p.paramCount, nf) ∧ p.fieldIdx = 0 ∧ UB T d x) := by
  generalize e : LBTerm.proj p d = t at h
  cases h with
  | field hT hl => exact absurd e (ne_spine (fun _ _ => by simp) (by have := hp _ _ _ hT; omega))
  | proj hT hd => cases e; exact .inl ⟨hT, _, rfl, hd⟩
  | projF hT h0 hd => cases e; exact .inr ⟨_, hT, h0, hd⟩
  | _ => cases e

/-- An application is related by the congruence, or it is a full application of the constructor of a represented type. -/
theorem ub_app_inv {f a x : LBTerm} (h : UB T (.app f a) x) :
    (∃ f' a', x = .app f' a' ∧ UB T f f' ∧ UB T a a') ∨
    (∃ i np nf as y, T i = some (np, nf) ∧ LBTerm.app f a = EraseProof.mkApps (.construct i 0 []) as ∧ as.length = np + nf ∧
      as[np]? = some y ∧ UB T y x) := by
  generalize e : LBTerm.app f a = t at h
  cases h with
  | field hT hl hg ha => exact .inr ⟨_, _, _, _, _, hT, rfl, hl, hg, ha⟩
  | app hf ha => cases e; exact .inl ⟨_, _, rfl, hf, ha⟩
  | _ => cases e

/-- A spine whose head is no constructor of a represented type is related argument by argument. -/
theorem ub_spine_inv {h : LBTerm} (hh : ∀ i np nf, T i = some (np, nf) → EraseProof.headOf h ≠ .construct i 0 []) :
    ∀ (as : List LBTerm) {x : LBTerm}, UB T (EraseProof.mkApps h as) x →
      ∃ h' as', x = EraseProof.mkApps h' as' ∧ UB T h h' ∧ UBL T as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro x hx; exact ⟨x, List.nil, rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro x hx
    rw [mkApps_snoc'] at hx
    rcases ub_app_inv hx with ⟨f', a', rfl, hf, ha⟩ | ⟨i, np, nf, as, y, hT, e, -⟩
    · obtain ⟨h', as', rfl, hh', hs⟩ := ih hf
      exact ⟨h', as' ++ List.cons a' List.nil, by rw [mkApps_snoc'], hh', hs.append (.cons ha .nil)⟩
    · rw [← mkApps_snoc'] at e
      have := congrArg EraseProof.headOf e
      rw [headOf_mkApps, headOf_mkApps] at this
      exact absurd this (hh i np nf hT)

theorem ub_fixApps_inv (hp : Pos T) {ds : List (@FixDef LBTerm)} {i : Nat} {as : List LBTerm} {x : LBTerm}
    (h : UB T (EraseProof.mkApps (.fix ds i) as) x) :
    ∃ ds' as', x = EraseProof.mkApps (.fix ds' i) as' ∧ UBD T ds ds' ∧ UBL T as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ub_spine_inv (fun _ _ _ _ e => by simp [EraseProof.headOf] at e) as h
  obtain ⟨ds', rfl, hd⟩ := ub_fix_inv hp hh
  exact ⟨ds', as', rfl, hd, hs⟩

theorem ub_constApps_inv (hp : Pos T) {c : Kername} {as : List LBTerm} {x : LBTerm}
    (h : UB T (EraseProof.mkApps (.const c) as) x) : ∃ as', x = EraseProof.mkApps (.const c) as' ∧ UBL T as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ub_spine_inv (fun _ _ _ _ e => by simp [EraseProof.headOf] at e) as h
  rw [ub_const_inv hp hh]
  exact ⟨as', rfl, hs⟩

theorem ub_ctorApps_inv (hp : Pos T) {i : InductiveId} {c : Nat} (hi : T i = none) {as : List LBTerm} {x : LBTerm}
    (h : UB T (EraseProof.mkApps (.construct i c []) as) x) :
    ∃ as', x = EraseProof.mkApps (.construct i c []) as' ∧ UBL T as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ub_spine_inv
    (fun j _ _ hj e => by simp only [EraseProof.headOf, LBTerm.construct.injEq] at e; rw [e.1, hj] at hi; cases hi) as h
  rw [(ub_ctor0_inv hp hh).1]
  exact ⟨as', rfl, hs⟩

/-- **A spine of the constructor of a represented type with at most all arguments** is related to nothing but the represented form of its
field, and then it has all arguments. -/
theorem ub_repApps_inv (hp : Pos T) {i : InductiveId} {c np nf : Nat} (hi : T i = some (np, nf)) :
    ∀ (as : List LBTerm), as.length ≤ np + nf → ∀ {x : LBTerm}, UB T (EraseProof.mkApps (.construct i c []) as) x →
      c = 0 ∧ as.length = np + nf ∧ ∃ a, as[np]? = some a ∧ UB T a x := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro _ x hx; have := (ub_ctor0_inv hp hx).2; rw [hi] at this; cases this
  | append_singleton init a ih =>
    intro hl x hx
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    rw [mkApps_snoc'] at hx
    rcases ub_app_inv hx with ⟨f', a', rfl, hf, -⟩ | ⟨j, np', nf', as, y, hT, e, hl', hg, hy⟩
    · have := (ih (by omega) hf).2.1; omega
    · rw [← mkApps_snoc'] at e
      obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj e
      rw [hi] at hT; cases hT
      exact ⟨rfl, hl', y, hg, hy⟩

/-- Without the bound: the constructor is the first one and has all its arguments. -/
theorem ub_repApps_ge (hp : Pos T) {i : InductiveId} {c np nf : Nat} (hi : T i = some (np, nf)) :
    ∀ (as : List LBTerm) {x : LBTerm}, UB T (EraseProof.mkApps (.construct i c []) as) x → c = 0 ∧ np + nf ≤ as.length := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro x hx; have := (ub_ctor0_inv hp hx).2; rw [hi] at this; cases this
  | append_singleton init a ih =>
    intro x hx
    rw [mkApps_snoc'] at hx
    rcases ub_app_inv hx with ⟨f', a', rfl, hf, -⟩ | ⟨j, np', nf', as, y, hT, e, hl', -⟩
    · obtain ⟨h0, hl⟩ := ih hf
      exact ⟨h0, by simp; omega⟩
    · rw [← mkApps_snoc'] at e
      obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj e
      rw [hi] at hT; cases hT
      exact ⟨rfl, by omega⟩

/-! ## Branches that read only the first field -/

mutual
theorem noOcc_low : ∀ (t : LBTerm) (k j : Nat), k ≤ j → noOcc (j + 1) t = true → noOcc j (csubst .box k t) = true
  | .box, _, _, _, _ => rfl
  | .bvar n, k, j, hk, h => by
    simp only [noOcc, bne_iff_ne, ne_eq] at h
    simp only [EraseProof.csubst]
    split
    · rfl
    · split <;> simp only [noOcc, bne_iff_ne, ne_eq] <;> omega
  | .fvar _, _, _, _, _ => rfl
  | .lambda _ b, k, j, hk, h => noOcc_low b (k + 1) (j + 1) (by omega) h
  | .letIn _ b c, k, j, hk, h => by
    simp only [noOcc, Bool.and_eq_true] at h
    simp only [EraseProof.csubst, noOcc, Bool.and_eq_true]
    exact ⟨noOcc_low b k j hk h.1, noOcc_low c (k + 1) (j + 1) (by omega) h.2⟩
  | .app f a, k, j, hk, h => by
    simp only [noOcc, Bool.and_eq_true] at h
    simp only [EraseProof.csubst, noOcc, Bool.and_eq_true]
    exact ⟨noOcc_low f k j hk h.1, noOcc_low a k j hk h.2⟩
  | .const _, _, _, _, _ => rfl
  | .construct _ _ as, k, j, hk, h => noOccL_low as k j hk h
  | .case _ d bs, k, j, hk, h => by
    simp only [noOcc, Bool.and_eq_true] at h
    simp only [EraseProof.csubst, noOcc, Bool.and_eq_true]
    exact ⟨noOcc_low d k j hk h.1, noOccB_low bs k j hk h.2⟩
  | .proj _ d, k, j, hk, h => noOcc_low d k j hk h
  | .fix ds _, k, j, hk, h => by
    simp only [noOcc] at h
    simp only [EraseProof.csubst, noOcc]
    have hl : (csubstD .box (k + ds.length) ds).length = ds.length := length_csubstD _ _ ds
    rw [hl]
    exact noOccD_low ds (k + ds.length) (j + ds.length) (by omega)
      (by rw [show j + ds.length + 1 = j + 1 + ds.length by omega]; exact h)
  | .prim _, _, _, _, _ => rfl
theorem noOccL_low : ∀ (as : List LBTerm) (k j : Nat), k ≤ j → noOccL (j + 1) as = true → noOccL j (csubstL .box k as) = true
  | [], _, _, _, _ => rfl
  | a :: as, k, j, hk, h => by
    simp only [noOccL, Bool.and_eq_true] at h
    simp only [csubstL, noOccL, Bool.and_eq_true]
    exact ⟨noOcc_low a k j hk h.1, noOccL_low as k j hk h.2⟩
theorem noOccB_low : ∀ (bs : List (List BinderName × LBTerm)) (k j : Nat), k ≤ j → noOccB (j + 1) bs = true →
    noOccB j (csubstB .box k bs) = true
  | [], _, _, _, _ => rfl
  | (ns, b) :: bs, k, j, hk, h => by
    simp only [noOccB, Bool.and_eq_true] at h
    simp only [csubstB, noOccB, Bool.and_eq_true]
    exact ⟨noOcc_low b (k + ns.length) (j + ns.length) (by omega)
      (by rw [show j + ns.length + 1 = j + 1 + ns.length by omega]; exact h.1), noOccB_low bs k j hk h.2⟩
theorem noOccD_low : ∀ (ds : List (@FixDef LBTerm)) (k j : Nat), k ≤ j → noOccD (j + 1) ds = true →
    noOccD j (csubstD .box k ds) = true
  | [], _, _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, j, hk, h => by
    simp only [noOccD, Bool.and_eq_true] at h
    simp only [csubstD, noOccD, Bool.and_eq_true]
    exact ⟨noOcc_low b k j hk h.1, noOccD_low ds k j hk h.2⟩
end

/-- Variables that do not occur: the substitution of `us` for them is that of `□`. -/
theorem substl_noOcc : ∀ (us : List LBTerm) (b : LBTerm), (∀ j, j < us.length → noOcc j b = true) →
    substl us b = substl (List.replicate us.length .box) b
  | [], _, _ => rfl
  | u :: us, b, h => by
    show substl us (csubst u 0 b) = substl (List.replicate us.length .box) (csubst .box 0 b)
    rw [csubst_noOcc u .box b 0 (h 0 (by simp))]
    exact substl_noOcc us _ fun j hj => noOcc_low b 0 j (Nat.zero_le _) (h (j + 1) (by simpa using hj))

/-- The substitution of a closed term above `n` variables commutes with `□` for these. -/
theorem substl_box_comm {u : LBTerm} (hu : closedn 0 u = true) : ∀ (n : Nat) (b : LBTerm),
    substl (List.replicate n .box) (csubst u n b) = csubst u 0 (substl (List.replicate n .box) b)
  | 0, _ => rfl
  | n + 1, b => by
    show substl (List.replicate n .box) (csubst .box 0 (csubst u (n + 1) b)) =
      csubst u 0 (substl (List.replicate n .box) (csubst .box 0 b))
    rw [← csubst_comm hu rfl b 0 n (Nat.zero_le _)]
    exact substl_box_comm hu n _

end Middle.Word
