import Middle.LBoxNat.ShrinkSEval
import Middle.Peregrine.Rel

/-!
# The relation of Peregrine's λ□ passes over the strict binary semantics

`PSS R lenv lenv' t t'`: `PS` (`Peregrine/Rel.lean`) with the changes of `SS`
(`LBoxNat/ShrinkS.lean`) for `LBEvalS R`:

* the congruence `lambda`, the source λ of `lamCase` and the branch λs of `caseFun` (`PSSF`)
  have binders other than `limbs` (`isLimbs`); a λ with that binder is related only by `enc`, to
  itself, when it is a closed encoding of a number;
* the evaluation premises of `cseVal` and `lamCase` are in `LBEvalS R` (source and target), and
  `cseVal`'s head shape is `HSameS` (with `isRAxApp`).

`PSS.refl` holds on terms without the binder `limbs` (`noLimbs`). `PSS` is closed under the
closed substitution of related closed terms (`PSS.csubst`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS encLit?)

namespace Middle.LBoxNat

open Middle (noOcc csubstB_get)
open Middle.PG (CT idBody IdBrs pushB CT.closedn IdBrs.closedn IdBrs.get csubstB_closed_eq
  csubstB_pushB csubstB_ne_nil)

mutual
/-- The relation of the passes (see the module docstring). -/
inductive PSS (R : Realizer) (lenv lenv' : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : PSS R lenv lenv' .box .box
  | bvar (n : Nat) : PSS R lenv lenv' (.bvar n) (.bvar n)
  | fvar (x : FVarId) : PSS R lenv lenv' (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : PSS R lenv lenv' b b' → isLimbs na = false →
      PSS R lenv lenv' (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : PSS R lenv lenv' b b' → PSS R lenv lenv' c c' →
      PSS R lenv lenv' (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : PSS R lenv lenv' f f' → PSS R lenv lenv' a a' →
      PSS R lenv lenv' (.app f a) (.app f' a')
  | const (kn : Kername) : PSS R lenv lenv' (.const kn) (.const kn)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : PSSL R lenv lenv' as as' →
      PSS R lenv lenv' (.construct i c as) (.construct i c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      PSS R lenv lenv' d d' → PSSB R lenv lenv' bs bs' → PSS R lenv lenv' (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : PSS R lenv lenv' d d' →
      PSS R lenv lenv' (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : PSSD R lenv lenv' ds ds' →
      PSS R lenv lenv' (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : PSS R lenv lenv' (.prim p) (.prim p)
  | enc {na : BinderName} {b : LBTerm} : encLit? (.lambda na b) ≠ none →
      closedn 0 (.lambda na b) = true → PSS R lenv lenv' (.lambda na b) (.lambda na b)
  | lift {f a : LBTerm} {k : Kername} {cb : ConstantBody} : CT (.app f a) = true →
      lookupConst lenv' k = some cb → cb.cst_body = some (.app f a) →
      PSS R lenv lenv' (.app f a) (.const k)
  | caseId {ind : InductiveId} {d d' : LBTerm} {brs : List (List BinderName × LBTerm)} :
      indIsPropAndPars lenv ind = some (false, 0) → IdBrs ind 0 brs = true →
      PSS R lenv lenv' d d' → PSS R lenv lenv' (.case (ind, 0) d brs) d'
  | appLet {na : BinderName} {F b' f' a a' : LBTerm} : PSS R lenv lenv' F (.letIn na b' f') →
      PSS R lenv lenv' a a' → PSS R lenv lenv' (.app F a) (.letIn na b' (.app f' (lbLift 1 0 a')))
  | deargC {f g : Kername} {cb cb' : ConstantBody} {na : BinderName} {b b' a : LBTerm} :
      lookupConst lenv f = some cb → cb.cst_body = some (.lambda na b) →
      lookupConst lenv' g = some cb' → cb'.cst_body = some (csubst .box 0 b') →
      PSS R lenv lenv' b b' → noOcc 0 b = true → noOcc 0 b' = true →
      PSS R lenv lenv' (.app (.const f) a) (.const g)
  | caseFun {ind : InductiveId} {d d' : LBTerm} {na : BinderName}
      {brs brs' : List (List BinderName × LBTerm)} :
      indIsPropAndPars lenv ind = some (false, 0) → PSS R lenv lenv' d d' →
      PSSF R lenv lenv' brs brs' →
      PSS R lenv lenv' (.case (ind, 0) d brs) (.lambda na (.case (ind, 0) (lbLift 1 0 d') brs'))
  | lamCase {ind : InductiveId} {c : Nat} {na na' : BinderName} {e e' d'' : LBTerm}
      {brs' : List (List BinderName × LBTerm)} {cdecl : ConstructorBody} :
      isLimbs na = false → ctorIsPropParsDecl lenv ind c = some (false, 0, cdecl) → cdecl.nargs = 0 →
      brs'[c]? = some ([], e') → PSS R lenv lenv' e e' → closedn 0 d'' = true →
      LBEvalS R defaultFlags lenv' d'' (.construct ind c []) →
      PSS R lenv lenv' (.lambda na e) (.lambda na' (.case (ind, 0) d'' brs'))
  | appCase {F d' a a' : LBTerm} {ip : InductiveId × Nat} {brs' : List (List BinderName × LBTerm)} :
      PSS R lenv lenv' F (.case ip d' brs') → brs' ≠ [] → PSS R lenv lenv' a a' →
      PSS R lenv lenv' (.app F a) (.case ip d' (pushB a' brs'))
  | cseVal {s w v : LBTerm} : closedn 0 s = true → closedn 0 w = true →
      LBEvalS R defaultFlags lenv s v → PSS R lenv lenv' v w → HSameS R lenv lenv' v w →
      LBEvalS R defaultFlags lenv' w w → PSS R lenv lenv' s w
  | cseArg {na : BinderName} {F₁ F s s' : LBTerm} : PSS R lenv lenv' F₁ F → PSS R lenv lenv' s s' →
      PSS R lenv lenv' (.app (subst s 0 F₁) s) (.letIn na s' (.app F (.bvar 0)))
/-- The branches of `caseFun`: no fields, a λ in the source, its body in the target. -/
inductive PSSF (R : Realizer) (lenv lenv' : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : PSSF R lenv lenv' [] []
  | cons {na : BinderName} {e e' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      PSS R lenv lenv' e e' → isLimbs na = false → PSSF R lenv lenv' bs bs' →
      PSSF R lenv lenv' (([], .lambda na e) :: bs) (([], e') :: bs')
/-- `PSS` on argument lists. -/
inductive PSSL (R : Realizer) (lenv lenv' : GlobalDeclarations) : List LBTerm → List LBTerm → Prop
  | nil : PSSL R lenv lenv' [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : PSS R lenv lenv' a a' → PSSL R lenv lenv' as as' →
      PSSL R lenv lenv' (a :: as) (a' :: as')
/-- `PSS` on case branches (same binders). -/
inductive PSSB (R : Realizer) (lenv lenv' : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : PSSB R lenv lenv' [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      PSS R lenv lenv' b b' → PSSB R lenv lenv' bs bs' → PSSB R lenv lenv' ((ns, b) :: bs) ((ns, b') :: bs')
/-- `PSS` on fixpoint bodies (same names and recursive-argument indices). -/
inductive PSSD (R : Realizer) (lenv lenv' : GlobalDeclarations) :
    List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : PSSD R lenv lenv' [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      PSS R lenv lenv' b b' → PSSD R lenv lenv' ds ds' →
      PSSD R lenv lenv' (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-! ## Reflexivity on terms without the binder `limbs` -/

mutual
theorem PSS.refl : ∀ t : LBTerm, noLimbs t = true → PSS R lenv lenv' t t
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda na b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact .lambda (PSS.refl b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .letIn (PSS.refl b h.1) (PSS.refl c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .app (PSS.refl f h.1) (PSS.refl a h.2)
  | .const kn, _ => .const kn
  | .construct _ _ as, h => .construct (PSSL.refl as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .case (PSS.refl d h.1) (PSSB.refl bs h.2)
  | .proj _ d, h => .proj (PSS.refl d (by simpa [noLimbs] using h))
  | .fix ds _, h => .fix (PSSD.refl ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem PSSL.refl : ∀ as : List LBTerm, noLimbsL as = true → PSSL R lenv lenv' as as
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (PSS.refl a h.1) (PSSL.refl as h.2)
theorem PSSB.refl : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    PSSB R lenv lenv' bs bs
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (PSS.refl b h.1) (PSSB.refl bs h.2)
theorem PSSD.refl : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true → PSSD R lenv lenv' ds ds
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (PSS.refl b h.1) (PSSD.refl ds h.2)
end

/-! ## Lengths and lookups -/

theorem PSSL.length {as as' : List LBTerm} (h : PSSL R lenv lenv' as as') : as.length = as'.length := by
  induction as generalizing as' with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons _ h' => simp [ih h']

theorem PSSD.length {ds ds' : List (@FixDef LBTerm)} (h : PSSD R lenv lenv' ds ds') :
    ds.length = ds'.length := by
  induction ds generalizing ds' with
  | nil => cases h; rfl
  | cons d ds ih => cases h with | cons _ h' => simp [ih h']

theorem PSSL.get {as as' : List LBTerm} (h : PSSL R lenv lenv' as as') {i : Nat} {a : LBTerm}
    (hi : as[i]? = some a) : ∃ a', as'[i]? = some a' ∧ PSS R lenv lenv' a a' := by
  induction as generalizing as' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem PSSB.get {bs bs' : List (List BinderName × LBTerm)} (h : PSSB R lenv lenv' bs bs') {i : Nat}
    {br : List BinderName × LBTerm} (hi : bs[i]? = some br) :
    ∃ b', bs'[i]? = some (br.1, b') ∧ PSS R lenv lenv' br.2 b' := by
  induction bs generalizing bs' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem PSSD.get {ds ds' : List (@FixDef LBTerm)} (h : PSSD R lenv lenv' ds ds') {i : Nat}
    {d : @FixDef LBTerm} (hi : ds[i]? = some d) :
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ PSS R lenv lenv' d.body b' := by
  induction ds generalizing ds' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem PSSF.get {bs bs' : List (List BinderName × LBTerm)} (h : PSSF R lenv lenv' bs bs') {i : Nat}
    {br : List BinderName × LBTerm} (hi : bs[i]? = some br) :
    ∃ na e e', br = ([], .lambda na e) ∧ bs'[i]? = some ([], e') ∧ PSS R lenv lenv' e e' ∧
      isLimbs na = false := by
  induction bs generalizing bs' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hl hxs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; exact ⟨_, _, _, rfl, rfl, hx, hl⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem PSSL.append : ∀ {as as' bs bs' : List LBTerm}, PSSL R lenv lenv' as as' →
    PSSL R lenv lenv' bs bs' → PSSL R lenv lenv' (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h' => h'
  | _ :: _, _ :: _, _, _, .cons ha h, h' => .cons ha (PSSL.append h h')

theorem PSSL.drop : ∀ {as as' : List LBTerm}, PSSL R lenv lenv' as as' → ∀ n : Nat,
    PSSL R lenv lenv' (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp only [List.drop_nil]; exact .nil
  | _ :: _, _ :: _, .cons ha h, 0 => .cons ha h
  | _ :: _, _ :: _, .cons _ h, n + 1 => PSSL.drop h n

theorem PSSL.reverse : ∀ {as as' : List LBTerm}, PSSL R lenv lenv' as as' →
    PSSL R lenv lenv' as.reverse as'.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha h => by
    simp only [List.reverse_cons]
    exact (PSSL.reverse h).append (.cons ha .nil)

/-- Related spines. -/
theorem PSS.mkApps : ∀ {as as' : List LBTerm}, PSSL R lenv lenv' as as' → ∀ {f f' : LBTerm},
    PSS R lenv lenv' f f' → PSS R lenv lenv' (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | [], [], .nil, _, _, hf => hf
  | _ :: _, _ :: _, .cons ha h, _, _, hf => PSS.mkApps h (.app hf ha)


/-! ## Closed substitution -/

mutual
/-- **`PSS` is closed under the closed substitution of related closed terms.** -/
theorem PSS.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : PSS R lenv lenv' u u')
    {t t' : LBTerm} :
    PSS R lenv lenv' t t' → ∀ k, PSS R lenv lenv' (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split
      · exact .bvar _
      · exact .bvar _
  | .fvar x, _ => .fvar x
  | .lambda hb hn, k => .lambda (PSS.csubst hu hu' huu hb (k + 1)) hn
  | .enc he hc, k => by
    rw [csubst_closedn u _ 0 k hc (Nat.zero_le _), csubst_closedn u' _ 0 k hc (Nat.zero_le _)]
    exact .enc he hc
  | .letIn hb hc, k => .letIn (PSS.csubst hu hu' huu hb k) (PSS.csubst hu hu' huu hc (k + 1))
  | .app hf ha, k => .app (PSS.csubst hu hu' huu hf k) (PSS.csubst hu hu' huu ha k)
  | .const kn, _ => .const kn
  | .construct has, k => .construct (PSSL.csubst hu hu' huu has k)
  | .case hd hbs, k => .case (PSS.csubst hu hu' huu hd k) (PSSB.csubst hu hu' huu hbs k)
  | .proj hd, k => .proj (PSS.csubst hu hu' huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]
    rw [← PSSD.length hds]
    exact .fix (PSSD.csubst hu hu' huu hds _)
  | .prim p, _ => .prim p
  | @PSS.lift _ _ _ f a _ _ hct hl hb, k => by
    have hc : EraseProof.closedn 0 (.app f a) = true := CT.closedn hct 0
    rw [csubst_closedn u _ 0 k hc (Nat.zero_le _)]
    exact .lift hct hl hb
  | @PSS.caseId _ _ _ _ _ _ brs hi hid hd, k => by
    simp only [EraseProof.csubst]
    rw [csubstB_closed_eq (IdBrs.closedn hid 0)]
    exact .caseId hi hid (PSS.csubst hu hu' huu hd k)
  | .deargC hl hb hl' hb' sb hn0 hn, k => .deargC hl hb hl' hb' sb hn0 hn
  | .appCase hF hne ha, k => by
    simp only [EraseProof.csubst]
    rw [csubstB_pushB hu']
    have h1 := PSS.csubst hu hu' huu hF k
    simp only [EraseProof.csubst] at h1
    exact .appCase h1 (csubstB_ne_nil hne) (PSS.csubst hu hu' huu ha k)
  | .cseVal hs hw hv hp hh hww, k => by
    rw [csubst_closedn u _ 0 k hs (Nat.zero_le _), csubst_closedn u' _ 0 k hw (Nat.zero_le _)]
    exact .cseVal hs hw hv hp hh hww
  | .cseArg hF hs, k => by
    simp only [EraseProof.csubst]
    rw [csubst_subst hu _ _ 0 k (Nat.zero_le _), Nat.sub_zero]
    have hb : (if k + 1 = 0 then u' else if k + 1 < 0 then LBTerm.bvar (0 - 1) else LBTerm.bvar 0) =
        LBTerm.bvar 0 := by simp
    rw [hb]
    exact .cseArg (PSS.csubst hu hu' huu hF (k + 1)) (PSS.csubst hu hu' huu hs k)
  | .caseFun hi hd hbs, k => by
    simp only [EraseProof.csubst]
    rw [EraseProof.TargetLift.csubst_lbLift hu' 1 _ k 0 (Nat.zero_le _)]
    exact .caseFun hi (PSS.csubst hu hu' huu hd k)
      (PSSF.csubst hu hu' huu hbs k)
  | .lamCase hl hc hn hb he hd hev, k => by
    simp only [EraseProof.csubst]
    rw [csubst_closedn u' _ 0 (k + 1) hd (Nat.zero_le _)]
    have h2 := csubstB_get (u := u') (k := k + 1) hb
    simp only [List.length_nil, Nat.add_zero] at h2
    exact .lamCase hl hc hn h2 (PSS.csubst hu hu' huu he (k + 1)) hd hev
  | .appLet hF ha, k => by
    simp only [EraseProof.csubst]
    rw [EraseProof.TargetLift.csubst_lbLift hu' 1 _ k 0 (Nat.zero_le _)]
    have h1 := PSS.csubst hu hu' huu hF k
    simp only [EraseProof.csubst] at h1
    exact .appLet h1 (PSS.csubst hu hu' huu ha k)
theorem PSSL.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : PSS R lenv lenv' u u') {as as' : List LBTerm} :
    PSSL R lenv lenv' as as' → ∀ k, PSSL R lenv lenv' (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (PSS.csubst hu hu' huu ha k) (PSSL.csubst hu hu' huu has k)
theorem PSSB.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : PSS R lenv lenv' u u')
    {bs bs' : List (List BinderName × LBTerm)} :
    PSSB R lenv lenv' bs bs' → ∀ k, PSSB R lenv lenv' (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (PSS.csubst hu hu' huu hb _) (PSSB.csubst hu hu' huu hbs k)
theorem PSSD.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : PSS R lenv lenv' u u')
    {ds ds' : List (@FixDef LBTerm)} :
    PSSD R lenv lenv' ds ds' → ∀ k, PSSD R lenv lenv' (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (PSS.csubst hu hu' huu hb k) (PSSD.csubst hu hu' huu hds k)
theorem PSSF.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : PSS R lenv lenv' u u')
    {bs bs' : List (List BinderName × LBTerm)} :
    PSSF R lenv lenv' bs bs' → ∀ k, PSSF R lenv lenv' (csubstB u k bs) (csubstB u' (k + 1) bs')
  | .nil, _ => .nil
  | .cons he hl hbs, k => by
    simp only [csubstB, List.length_nil, Nat.add_zero, EraseProof.csubst]
    exact .cons (PSS.csubst hu hu' huu he (k + 1)) hl (PSSF.csubst hu hu' huu hbs k)
end

/-- `PSS` is closed under `substl` of related closed terms. -/
theorem PSS.substl : ∀ {us us' : List LBTerm}, PSSL R lenv lenv' us us' →
    (∀ u ∈ us, EraseProof.closedn 0 u = true) → (∀ u ∈ us', EraseProof.closedn 0 u = true) →
    ∀ {t t' : LBTerm}, PSS R lenv lenv' t t' →
      PSS R lenv lenv' (EraseProof.substl us t) (EraseProof.substl us' t')
  | [], [], _, _, _, _, _, h => h
  | u :: us, u' :: us', .cons hu hus, hc, hc', t, t', h => by
    show PSS R lenv lenv' (EraseProof.substl us (EraseProof.csubst u 0 t))
      (EraseProof.substl us' (EraseProof.csubst u' 0 t'))
    exact PSS.substl hus (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      (fun v hv => hc' v (List.mem_cons_of_mem _ hv))
      (PSS.csubst (hc u List.mem_cons_self) (hc' u' List.mem_cons_self) hu h 0)
