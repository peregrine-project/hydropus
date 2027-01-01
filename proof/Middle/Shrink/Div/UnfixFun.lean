import Middle.Shrink.Div.ShrWFun

/-!
# A fixpoint that does not call itself

A sparse `casesOn` reaches λ□ as `fix T.rec := λ t. case t of …`. After the removal of dead recursor
calls (`RecDeadFun.lean`) many of these fixpoints no longer call themselves, but the strict shrinking
does not unfold a `fix`, so each match builds the fixpoint and a closure per branch. `ufT` replaces a
block of one member `λ na. b`, with principal argument 0 and without an occurrence of the member's own
variable, by `λ na. b`.

`UF t t'`: the congruence of λ□ with this one more rule (`unfix`). It is closed under the closed
substitution of related closed terms (`UF.csubst`) and relates `t` to `ufT t` (`ufT_uf`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (encLit? decS)

namespace Middle.Div

open Middle (noOcc noOcc_csubst csubst_noOcc mkApps_snoc')
open Middle.LBoxNat (AxSame RArg RVal isLimbs encLit_isLimbs decS_some noLimbs noLimbsL noLimbsB
  noLimbsD EnvNoLimbs)

/-! ## The pass -/

/-- One member, a λ with principal argument 0, that does not call itself. -/
def ufOK : List (@FixDef LBTerm) → Nat → Bool
  | [⟨_, .lambda na b, 0⟩], 0 => !isLimbs na && noOcc 1 b
  | _, _ => false

/-- The body of a block of one member, without the member's variable. -/
def ufHead (ds : List (@FixDef LBTerm)) (i : Nat) : LBTerm :=
  match ds with
  | [⟨_, b, _⟩] => csubst .box 0 b
  | _ => .fix ds i

mutual
/-- Every `fix` that does not call itself replaced by its body. -/
def ufT : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (ufT b)
  | .letIn na b c => .letIn na (ufT b) (ufT c)
  | .app f a => .app (ufT f) (ufT a)
  | .const k => .const k
  | .construct i c as => .construct i c (ufL as)
  | .case ip d bs => .case ip (ufT d) (ufB bs)
  | .proj p d => .proj p (ufT d)
  | .fix ds i => if ufOK ds i then ufHead (ufD ds) i else .fix (ufD ds) i
  | .prim p => .prim p
/-- `ufT` on argument lists. -/
def ufL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => ufT a :: ufL as
/-- `ufT` on case branches. -/
def ufB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, ufT b) :: ufB bs
/-- `ufT` on fixpoint bodies. -/
def ufD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, ufT b, r⟩ :: ufD ds
end

/-- **Fixpoints that do not call themselves unfolded**, in the main term and every constant body. -/
def ufProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (PG.mapBodies ufT p.1, ufT p.2)

mutual
/-- The number of fixpoints that `ufT` unfolds. -/
def ufCount : LBTerm → Nat
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => 0
  | .lambda _ b => ufCount b
  | .letIn _ b c => ufCount b + ufCount c
  | .app f a => ufCount f + ufCount a
  | .construct _ _ as => ufCountL as
  | .case _ d bs => ufCount d + ufCountB bs
  | .proj _ d => ufCount d
  | .fix ds i => (if ufOK ds i then 1 else 0) + ufCountD ds
/-- `ufCount` on argument lists. -/
def ufCountL : List LBTerm → Nat
  | [] => 0
  | a :: as => ufCount a + ufCountL as
/-- `ufCount` on case branches. -/
def ufCountB : List (List BinderName × LBTerm) → Nat
  | [] => 0
  | (_, b) :: bs => ufCount b + ufCountB bs
/-- `ufCount` on fixpoint bodies. -/
def ufCountD : List (@FixDef LBTerm) → Nat
  | [] => 0
  | ⟨_, b, _⟩ :: ds => ufCount b + ufCountD ds
end

/-! ## The relation -/

mutual
/-- The congruence with `unfix`. A λ with the binder `limbs` is related only by `enc`. -/
inductive UF : LBTerm → LBTerm → Prop
  | box : UF .box .box
  | bvar (n : Nat) : UF (.bvar n) (.bvar n)
  | fvar (x : FVarId) : UF (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : UF b b' → isLimbs na = false →
      UF (.lambda na b) (.lambda na b')
  | enc {na : BinderName} {b : LBTerm} : encLit? (.lambda na b) ≠ none →
      closedn 0 (.lambda na b) = true → UF (.lambda na b) (.lambda na b)
  | letIn {na : BinderName} {b b' c c' : LBTerm} : UF b b' → UF c c' →
      UF (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : UF f f' → UF a a' → UF (.app f a) (.app f' a')
  | const (kn : Kername) : UF (.const kn) (.const kn)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : UFL as as' →
      UF (.construct i c as) (.construct i c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      UF d d' → UFB bs bs' → UF (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : UF d d' → UF (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : UFD ds ds' → UF (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : UF (.prim p) (.prim p)
  | unfix {nm na : BinderName} {b b' : LBTerm} : isLimbs na = false → noOcc 1 b = true → UF b b' →
      UF (.fix [⟨nm, .lambda na b, 0⟩] 0) (.lambda na (csubst .box 1 b'))
/-- `UF` on argument lists. -/
inductive UFL : List LBTerm → List LBTerm → Prop
  | nil : UFL [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : UF a a' → UFL as as' → UFL (a :: as) (a' :: as')
/-- `UF` on case branches. -/
inductive UFB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : UFB [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      UF b b' → UFB bs bs' → UFB ((ns, b) :: bs) ((ns, b') :: bs')
/-- `UF` on fixpoint bodies. -/
inductive UFD : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : UFD [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      UF b b' → UFD ds ds' → UFD (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

/-- What `ufOK` says. -/
theorem ufOK_eq {ds : List (@FixDef LBTerm)} {i : Nat} (h : ufOK ds i = true) :
    ∃ nm na b, ds = [⟨nm, .lambda na b, 0⟩] ∧ i = 0 ∧ isLimbs na = false ∧ noOcc 1 b = true := by
  unfold ufOK at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact ⟨_, _, _, rfl, rfl, h.1, h.2⟩
  · cases h

/-- A block that `ufT` unfolds, from its related members. -/
theorem UFD.unfix {ds ds' : List (@FixDef LBTerm)} {i : Nat} (hd : UFD ds ds') (h : ufOK ds i = true) :
    UF (.fix ds i) (ufHead ds' i) := by
  obtain ⟨nm, na, b, rfl, rfl, hl, hn⟩ := ufOK_eq h
  cases hd with
  | cons hb hnil =>
    cases hnil
    cases hb with
    | lambda hb _ => exact .unfix hl hn hb
    | enc he _ => rw [encLit_isLimbs he] at hl; cases hl

mutual
theorem ufT_uf : ∀ t : LBTerm, noLimbs t = true → UF t (ufT t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda na b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact .lambda (ufT_uf b h.2) h.1
  | .letIn na b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .letIn (ufT_uf b h.1) (ufT_uf c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .app (ufT_uf f h.1) (ufT_uf a h.2)
  | .const kn, _ => .const kn
  | .construct _ _ as, h => .construct (ufL_uf as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .case (ufT_uf d h.1) (ufB_uf bs h.2)
  | .proj _ d, h => .proj (ufT_uf d (by simpa [noLimbs] using h))
  | .fix ds i, h => by
    have hd := ufD_uf ds (by simpa [noLimbs] using h)
    simp only [ufT]
    split
    · rename_i hu; exact hd.unfix hu
    · exact .fix hd
  | .prim p, _ => .prim p
theorem ufL_uf : ∀ as : List LBTerm, noLimbsL as = true → UFL as (ufL as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (ufT_uf a h.1) (ufL_uf as h.2)
theorem ufB_uf : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true → UFB bs (ufB bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (ufT_uf b h.1) (ufB_uf bs h.2)
theorem ufD_uf : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true → UFD ds (ufD ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (ufT_uf b h.1) (ufD_uf ds h.2)
end

/-! ## Lengths and lookups -/

theorem UFL.length : ∀ {as as' : List LBTerm}, UFL as as' → as.length = as'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

theorem UFD.length : ∀ {ds ds' : List (@FixDef LBTerm)}, UFD ds ds' → ds.length = ds'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

theorem UFL.get : ∀ {as as' : List LBTerm}, UFL as as' → ∀ {i : Nat} {a : LBTerm},
    as[i]? = some a → ∃ a', as'[i]? = some a' ∧ UF a a'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact hs.get h

theorem UFB.get : ∀ {bs bs' : List (List BinderName × LBTerm)}, UFB bs bs' → ∀ {i : Nat}
    {br : List BinderName × LBTerm}, bs[i]? = some br → ∃ b', bs'[i]? = some (br.1, b') ∧ UF br.2 b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact hs.get h

theorem UFD.get : ∀ {ds ds' : List (@FixDef LBTerm)}, UFD ds ds' → ∀ {i : Nat} {d : @FixDef LBTerm},
    ds[i]? = some d → ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ UF d.body b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact hs.get h

theorem UFL.append : ∀ {as as' bs bs' : List LBTerm}, UFL as as' → UFL bs bs' →
    UFL (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons ha hs, h => .cons ha (hs.append h)

theorem UFL.drop : ∀ {as as' : List LBTerm}, UFL as as' → ∀ n, UFL (as.drop n) (as'.drop n)
  | _, _, h, 0 => h
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons _ h, n + 1 => h.drop n

theorem UFL.reverse : ∀ {as as' : List LBTerm}, UFL as as' → UFL as.reverse as'.reverse
  | _, _, .nil => .nil
  | _, _, .cons ha h => by
    simp only [List.reverse_cons]; exact h.reverse.append (.cons ha .nil)

theorem UF.mkApps : ∀ {as as' : List LBTerm}, UFL as as' → ∀ {f f' : LBTerm}, UF f f' →
    UF (mkApps f as) (mkApps f' as')
  | _, _, .nil, _, _, h => h
  | _, _, .cons ha hs, _, _, h => UF.mkApps hs (.app h ha)

/-! ## Closedness and closed substitution -/

mutual
theorem UF.closedn {t t' : LBTerm} : UF t t' → ∀ k, closedn k t = true → closedn k t' = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .enc _ _, _, h => h
  | .const _, _, h => h
  | .prim _, _, h => h
  | .lambda hb _, k, h => by simp only [EraseProof.closedn] at h ⊢; exact hb.closedn _ h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨hb.closedn _ h.1, hc.closedn _ h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨hf.closedn _ h.1, ha.closedn _ h.2⟩
  | .construct has, k, h => by simp only [EraseProof.closedn] at h ⊢; exact has.closedn _ h
  | .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨hd.closedn _ h.1, hbs.closedn _ h.2⟩
  | .proj hd, k, h => by simp only [EraseProof.closedn] at h ⊢; exact hd.closedn _ h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢; rw [← hds.length]; exact hds.closedn _ h
  | .unfix _ _ hb, k, h => by
    simp only [EraseProof.closedn, closednD, Bool.and_eq_true, List.length_cons, List.length_nil] at h ⊢
    exact closedn_csubst rfl _ (k + 1) 1 (hb.closedn _ h.1) (by omega)
theorem UFL.closedn {as as' : List LBTerm} : UFL as as' → ∀ k, closednL k as = true →
    closednL k as' = true
  | .nil, _, h => h
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢; exact ⟨ha.closedn _ h.1, has.closedn _ h.2⟩
theorem UFB.closedn {bs bs' : List (List BinderName × LBTerm)} : UFB bs bs' → ∀ k,
    closednB k bs = true → closednB k bs' = true
  | .nil, _, h => h
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢; exact ⟨hb.closedn _ h.1, hbs.closedn _ h.2⟩
theorem UFD.closedn {ds ds' : List (@FixDef LBTerm)} : UFD ds ds' → ∀ k,
    closednD k ds = true → closednD k ds' = true
  | .nil, _, h => h
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢; exact ⟨hb.closedn _ h.1, hds.closedn _ h.2⟩
end

mutual
/-- `UF` is closed under the closed substitution of related closed terms. -/
theorem UF.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : UF u u') {t t' : LBTerm} :
    UF t t' → ∀ k, UF (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split <;> exact .bvar _
  | .fvar x, _ => .fvar x
  | .const kn, _ => .const kn
  | .prim p, _ => .prim p
  | .enc he hc, k => by
    rw [csubst_closedn u _ 0 k hc (Nat.zero_le _), csubst_closedn u' _ 0 k hc (Nat.zero_le _)]
    exact .enc he hc
  | .lambda hb hn, k => .lambda (UF.csubst hu hu' huu hb (k + 1)) hn
  | .letIn hb hc, k => .letIn (UF.csubst hu hu' huu hb k) (UF.csubst hu hu' huu hc (k + 1))
  | .app hf ha, k => .app (UF.csubst hu hu' huu hf k) (UF.csubst hu hu' huu ha k)
  | .construct has, k => .construct (has.csubst hu hu' huu k)
  | .case hd hbs, k => .case (UF.csubst hu hu' huu hd k) (hbs.csubst hu hu' huu k)
  | .proj hd, k => .proj (UF.csubst hu hu' huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]; rw [← hds.length]; exact .fix (hds.csubst hu hu' huu _)
  | .unfix hl hn hb, k => by
    simp only [EraseProof.csubst, csubstD, List.length_cons, List.length_nil]
    rw [csubst_comm hu' rfl _ 1 (k + 1) (by omega)]
    exact .unfix hl (noOcc_csubst hu _ 1 (k + 1) hn (by omega)) (UF.csubst hu hu' huu hb (k + 1 + 1))
theorem UFL.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : UF u u') {as as' : List LBTerm} :
    UFL as as' → ∀ k, UFL (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (UF.csubst hu hu' huu ha k) (has.csubst hu hu' huu k)
theorem UFB.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : UF u u') {bs bs' : List (List BinderName × LBTerm)} :
    UFB bs bs' → ∀ k, UFB (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (UF.csubst hu hu' huu hb _) (hbs.csubst hu hu' huu k)
theorem UFD.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : UF u u') {ds ds' : List (@FixDef LBTerm)} :
    UFD ds ds' → ∀ k, UFD (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (UF.csubst hu hu' huu hb k) (hds.csubst hu hu' huu k)
end

theorem UF.substl : ∀ {us us' : List LBTerm}, UFL us us' →
    (∀ u ∈ us, EraseProof.closedn 0 u = true) → ∀ {t t' : LBTerm}, UF t t' →
    UF (EraseProof.substl us t) (EraseProof.substl us' t')
  | _, _, .nil, _, _, _, h => h
  | _, _, .cons hu hus, hc, _, _, h =>
    have hc0 := hc _ List.mem_cons_self
    UF.substl hus (fun v hv => hc v (List.mem_cons_of_mem _ hv)) (UF.csubst hc0 (hu.closedn 0 hc0) hu h 0)

/-! ## Inversions -/

theorem uf_box_inv {x : LBTerm} (h : UF .box x) : x = .box := by cases h; rfl

theorem uf_prim_inv {p : PrimVal} {x : LBTerm} (h : UF (.prim p) x) : x = .prim p := by cases h; rfl

/-- A fixpoint is related to a fixpoint, or it is unfolded. -/
theorem uf_fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm} (h : UF (.fix ds i) x) :
    (∃ ds', x = .fix ds' i ∧ UFD ds ds') ∨
      ∃ nm na b b', ds = [⟨nm, .lambda na b, 0⟩] ∧ i = 0 ∧ x = .lambda na (csubst .box 1 b') ∧
        isLimbs na = false ∧ noOcc 1 b = true ∧ UF b b' := by
  cases h with
  | fix hd => exact .inl ⟨_, rfl, hd⟩
  | unfix hl hn hb => exact .inr ⟨_, _, _, _, rfl, rfl, rfl, hl, hn, hb⟩

theorem uf_mkApps_inv {h : LBTerm} : ∀ (as : List LBTerm) {x : LBTerm}, UF (mkApps h as) x →
    ∃ h' as', x = mkApps h' as' ∧ UF h h' ∧ UFL as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro x hx; exact ⟨x, [], rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro x hx
    rw [mkApps_snoc'] at hx
    cases hx with
    | app hf ha =>
      obtain ⟨h', as', rfl, hh', hs⟩ := ih hf
      exact ⟨h', as' ++ [_], by rw [mkApps_snoc'], hh', hs.append (.cons ha .nil)⟩

theorem uf_ctorApps_inv {i : InductiveId} {c : Nat} {as : List LBTerm} {x : LBTerm}
    (h : UF (mkApps (.construct i c []) as) x) :
    ∃ as', x = mkApps (.construct i c []) as' ∧ UFL as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := uf_mkApps_inv as h
  cases hh with | construct hl => cases hl; exact ⟨as', rfl, hs⟩

theorem uf_constApps_inv {c : Kername} {as : List LBTerm} {x : LBTerm}
    (h : UF (mkApps (.const c) as) x) : ∃ as', x = mkApps (.const c) as' ∧ UFL as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := uf_mkApps_inv as h
  cases hh with | const => exact ⟨as', rfl, hs⟩

/-! ## Realized values and arguments -/

theorem UFL.refl_of : ∀ {xs : List LBTerm}, (∀ x ∈ xs, UF x x) → UFL xs xs
  | [], _ => .nil
  | x :: _, h => .cons (h x (by simp)) (UFL.refl_of fun y hy => h y (by simp [hy]))

theorem rval_uf {I : InductiveId → Bool} {t : LBTerm} (h : RVal I t) : UF t t := by
  induction h with
  | prim p => exact .prim p
  | enc n =>
    have hd := LcnfProof.PassB.N.decS_enc n
    have hc := AsmNat.enc_closed n 0
    revert hd hc
    simp only [AsmNat.enc]
    split
    · exact fun _ _ => .prim _
    · intro hd hc
      simp only [AsmNat.limbVal] at hd hc ⊢
      exact .enc (fun e => by simp [decS, e] at hd) hc
  | box => exact .box
  | ctor _ _ ih => exact UF.mkApps (UFL.refl_of ih) (.construct .nil)

theorem UFL.eq_of : ∀ {xs xs' : List LBTerm}, UFL xs xs' → (∀ x ∈ xs, ∀ x', UF x x' → x' = x) → xs' = xs
  | _, _, .nil, _ => rfl
  | _, _, .cons ha h, hx => by
    rw [hx _ (by simp) _ ha, h.eq_of fun y hy => hx y (by simp [hy])]

/-- **`UF` relates an argument only to itself.** -/
theorem rarg_uf_eq {I : InductiveId → Bool} {w : LBTerm} (h : RArg I w) :
    ∀ {w' : LBTerm}, UF w w' → w' = w := by
  induction h with
  | dec hx =>
    intro w' hw
    rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, he⟩
    · exact uf_prim_inv hw
    · cases hw with
      | lambda _ hl => rw [encLit_isLimbs (by rw [he]; simp)] at hl; cases hl
      | enc _ _ => rfl
  | box => exact uf_box_inv
  | prim p => exact uf_prim_inv
  | ctor _ _ ih =>
    intro w' hw
    obtain ⟨as', rfl, hl⟩ := uf_ctorApps_inv hw
    rw [hl.eq_of ih]

/-! ## Unfolding -/

/-- A block that is not unfolded: the members of related blocks are related. -/
theorem cunfoldFix_uf {ds ds' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : UFD ds ds') (hc : closednD (0 + ds.length) ds = true)
    (h : cunfoldFix ds idx = some (n, fn)) : ∃ fn', cunfoldFix ds' idx = some (n, fn') ∧ UF fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d, hdi, rfl, rfl⟩ := h
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  refine ⟨EraseProof.substl (fixSubst ds') b', by simp [cunfoldFix, hb'], UF.substl ?_ ?_ hs⟩
  · simp only [fixSubst, ← hd.length]
    generalize (List.range ds.length).reverse = l
    induction l with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (.fix hd) ih
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc

/-- The unfolding of a block that does not call itself: its body, without the member's variable. -/
theorem cunfoldFix_noOcc {nm na : BinderName} {b : LBTerm} (hn : noOcc 1 b = true) :
    cunfoldFix [⟨nm, .lambda na b, 0⟩] 0 = some (0, .lambda na (csubst .box 1 b)) := by
  show some (0, LBTerm.lambda na (csubst (.fix [⟨nm, .lambda na b, 0⟩] 0) 1 b)) = _
  rw [csubst_noOcc _ .box b 1 hn]

/-! ## The program -/

/-- Related constant bodies, the same inductives, the same axioms. -/
structure EnvUF (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ UF b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i
  ax : AxSame lenv lenv'

variable {lenv lenv' : GlobalDeclarations}

theorem EnvUF.ctor (hE : EnvUF lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = lookupCtor lenv i c := by simp only [lookupCtor, hE.ind i]

theorem EnvUF.ctorParams (hE : EnvUF lenv lenv') (i : InductiveId) (c : Nat) :
    ctorIsPropParsDecl lenv' i c = ctorIsPropParsDecl lenv i c := by
  simp only [ctorIsPropParsDecl, hE.ctor i c]

theorem EnvUF.indParams (hE : EnvUF lenv lenv') (i : InductiveId) :
    indIsPropAndPars lenv' i = indIsPropAndPars lenv i := by simp only [indIsPropAndPars, hE.ind i]

theorem ufProg_env (hL : EnvNoLimbs lenv) : EnvUF lenv (PG.mapBodies ufT lenv) where
  const c cb b hl hb := by
    have hn := hL _ _ _ hl hb
    unfold lookupConst at hl ⊢
    unfold PG.mapBodies
    rw [PG.find?_mapDecl]
    revert hl
    cases lenv.find? (·.1 == c) with
    | none => intro h; cases h
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => intro h; cases h
      | constantDecl cb' =>
        intro h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨body⟩ := cb'
        simp only at hb
        subst hb
        exact ⟨_, _, rfl, rfl, ufT_uf b hn⟩
  ind i := by
    unfold lookupInd PG.mapBodies
    rw [PG.find?_mapDecl]
    cases lenv.find? (·.1 == i.mutualBlockName) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl
  ax c := by
    unfold lookupConst PG.mapBodies
    rw [PG.find?_mapDecl]
    cases lenv.find? (·.1 == c) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

end Middle.Div
