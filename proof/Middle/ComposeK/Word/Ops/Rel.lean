import Middle.ComposeK.Word.Ops.Table
import Middle.ComposeK.Word.Ops.SymS

/-!
# The relation between a program and the program with the realised operations

`WR t t'`: the two terms are equal up to three things.

* `num`: a term that is read as a number, and the same term or the numeral of that number (the realised operations return numerals).
* `word`: two words of a shape of `Ss` with such numbers, below `2 ^ w`. The constructor of the type of a shape occurs in no other way.
* `clos`: a function of the table that has got some but not all arguments: the old and the new body with related arguments.

Lists, substitution, inversions, and the evaluation of templates. `Bd b b' n`: `b` and `b'` are the old and the new body of a function
with `n` arguments.

Counterpart: none.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS)
open LcnfProof.KlSim (fmap spine iidEq iidEq_sound teq teq_sound fv_beq_iff)
open AsmNat (enc)
open Middle (mkApps_snoc')
open Pipeline.Spec

namespace Middle.Word

open Middle.LBoxNat

/-! ## Functions with some arguments -/

/-- The body `t` with the arguments `as` for its first `λ`s. -/
def papp : LBTerm → List LBTerm → Option LBTerm
  | t, [] => some t
  | .lambda _ b, a :: as => papp (csubst a 0 b) as
  | _, _ :: _ => none

theorem papp_snoc : ∀ {as : List LBTerm} {t : LBTerm} {na : BinderName} {m : LBTerm} (a : LBTerm), papp t as = some (.lambda na m) →
    papp t (as ++ List.cons a List.nil) = some (csubst a 0 m)
  | [], t, na, m, a, h => by cases h; rfl
  | x :: as, .lambda _ b, na, m, a, h => papp_snoc (as := as) a h
  | _ :: _, .box, _, _, _, h | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _, _, _, _, h | _ :: _, .letIn .., _, _, _, h
  | _ :: _, .app .., _, _, _, h | _ :: _, .const _, _, _, _, h | _ :: _, .construct .., _, _, _, h | _ :: _, .case .., _, _, _, h
  | _ :: _, .proj .., _, _, _, h | _ :: _, .fix .., _, _, _, h | _ :: _, .prim _, _, _, _, h => by cases h

theorem lamB_csubst (u : LBTerm) : ∀ (n k : Nat) (t : LBTerm), lamB n t = true → lamB n (csubst u k t) = true
  | 0, _, _, _ => rfl
  | n + 1, k, .lambda na b, h => by
    simp only [lamB, Bool.and_eq_true] at h
    simp only [csubst, lamB, Bool.and_eq_true]
    exact ⟨h.1, lamB_csubst u n (k + 1) b h.2⟩
  | _ + 1, _, .box, h | _ + 1, _, .bvar _, h | _ + 1, _, .fvar _, h | _ + 1, _, .letIn .., h | _ + 1, _, .app .., h
  | _ + 1, _, .const _, h | _ + 1, _, .construct .., h | _ + 1, _, .case .., h | _ + 1, _, .proj .., h | _ + 1, _, .fix .., h
  | _ + 1, _, .prim _, h => by cases h

/-- With fewer arguments than `λ`s the result is a `λ`. -/
theorem papp_lam : ∀ {as : List LBTerm} {n : Nat} {t : LBTerm}, lamB n t = true → as.length < n →
    ∃ na m, papp t as = some (.lambda na m) ∧ isLimbs na = false
  | [], n + 1, .lambda na b, h, _ => by
    simp only [lamB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact ⟨na, b, rfl, h.1⟩
  | a :: as, n + 1, .lambda na b, h, hl => by
    simp only [lamB, Bool.and_eq_true] at h
    exact papp_lam (as := as) (lamB_csubst a n 0 b h.2) (by simpa using hl)
  | _, 0, _, _, h => by cases h
  | _, _ + 1, .box, h, _ | _, _ + 1, .bvar _, h, _ | _, _ + 1, .fvar _, h, _ | _, _ + 1, .letIn .., h, _ | _, _ + 1, .app .., h, _
  | _, _ + 1, .const _, h, _ | _, _ + 1, .construct .., h, _ | _, _ + 1, .case .., h, _ | _, _ + 1, .proj .., h, _
  | _, _ + 1, .fix .., h, _ | _, _ + 1, .prim _, h, _ => by cases h

theorem papp_closed : ∀ {as : List LBTerm} {t m : LBTerm}, closedn 0 t = true → (∀ a ∈ as, closedn 0 a = true) → papp t as = some m →
    closedn 0 m = true
  | [], _, _, h, _, e => by cases e; exact h
  | a :: as, .lambda na b, m, h, ha, e =>
    papp_closed (as := as) (closedn_csubst (ha a List.mem_cons_self) b 0 0 h (Nat.le_refl _)) (fun x hx => ha x (List.mem_cons_of_mem _ hx)) e
  | _ :: _, .box, _, _, _, h | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _, _, _, _, h | _ :: _, .letIn .., _, _, _, h
  | _ :: _, .app .., _, _, _, h | _ :: _, .const _, _, _, _, h | _ :: _, .construct .., _, _, _, h | _ :: _, .case .., _, _, _, h
  | _ :: _, .proj .., _, _, _, h | _ :: _, .fix .., _, _, _, h | _ :: _, .prim _, _, _, _, h => by cases h

/-- A `λ` whose binder is not that of a numeral is no numeral. -/
theorem encLit_of_isLimbs {na : BinderName} {b : LBTerm} (h : isLimbs na = false) : encLit? (.lambda na b) = none := by
  cases e : encLit? (.lambda na b) with
  | none => rfl
  | some x => rw [encLit_isLimbs (by rw [e]; simp)] at h; cases h

/-! ## The relation -/

/-- The same term, or the numeral of the number `n`. -/
def NumTo (n : Nat) (d d' : LBTerm) : Prop := decS d = some n ∧ (d' = d ∨ d' = enc n)

theorem NumTo.dec {n : Nat} {d d' : LBTerm} (h : NumTo n d d') : decS d' = some n := by
  rcases h.2 with rfl | rfl
  · exact h.1
  · exact LcnfProof.PassB.N.decS_enc n

section
variable (L : GlobalDeclarations) (Ss : List Shape) (Bd : LBTerm → LBTerm → Nat → Prop)

mutual
/-- **The relation.** -/
inductive WR : LBTerm → LBTerm → Prop
  | box : WR .box .box
  | bvar (n : Nat) : WR (.bvar n) (.bvar n)
  | fvar (x : FVarId) : WR (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : WR b b' → isLimbs na = false → WR (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : WR b b' → WR c c' → WR (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : WR f f' → WR a a' → WR (.app f a) (.app f' a')
  | const (c : Kername) : WR (.const c) (.const c)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : (∀ S ∈ Ss, S.T.ind ≠ i) → WRL as as' →
      WR (.construct i c as) (.construct i c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} : WR d d' → WRB bs bs' →
      WR (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : WR d d' → WR (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : WRD ds ds' → WR (.fix ds i) (.fix ds' i)
  | num {n : Nat} {d d' : LBTerm} : NumTo n d d' → WR d d'
  | word {S : Shape} {n : Nat} {d d' : LBTerm} : S ∈ Ss → NumTo n d d' → n < 2 ^ S.t.w → closedn 0 (S.T.at d) = true →
      closedn 0 (S.T.at d') = true → WR (S.T.at d) (S.T.at d')
  | clos {b b' : LBTerm} {n : Nat} {as as' : List LBTerm} {na na' : BinderName} {m m' : LBTerm} : Bd b b' n → as.length < n → WRL as as' →
      (∀ a ∈ as, closedn 0 a = true) → (∀ a ∈ as', closedn 0 a = true) → (∀ a ∈ as, Ev L a a) →
      papp b as = some (.lambda na m) → papp b' as' = some (.lambda na' m') → closedn 0 (.lambda na m) = true →
      closedn 0 (.lambda na' m') = true → isLimbs na = false ∧ isLimbs na' = false → WR (.lambda na m) (.lambda na' m')
/-- `WR` on arguments. -/
inductive WRL : List LBTerm → List LBTerm → Prop
  | nil : WRL List.nil List.nil
  | cons {a a' : LBTerm} {as as' : List LBTerm} : WR a a' → WRL as as' → WRL (a :: as) (a' :: as')
/-- `WR` on branches. -/
inductive WRB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : WRB List.nil List.nil
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} : WR b b' → WRB bs bs' →
      WRB ((ns, b) :: bs) ((ns, b') :: bs')
/-- `WR` on the bodies of a fixpoint. -/
inductive WRD : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : WRD List.nil List.nil
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} : WR b b' → WRD ds ds' →
      WRD (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end
end

variable {L : GlobalDeclarations} {Ss : List Shape} {Bd : LBTerm → LBTerm → Nat → Prop}

/-! ## Lists -/

theorem WRL.length : ∀ {as as' : List LBTerm}, WRL L Ss Bd as as' → as.length = as'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [WRL.length h]

theorem WRD.length : ∀ {ds ds' : List (@FixDef LBTerm)}, WRD L Ss Bd ds ds' → ds.length = ds'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [WRD.length h]

theorem WRL.append : ∀ {as as' bs bs' : List LBTerm}, WRL L Ss Bd as as' → WRL L Ss Bd bs bs' → WRL L Ss Bd (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons ha h, h' => .cons ha (WRL.append h h')

theorem WRL.drop : ∀ {as as' : List LBTerm}, WRL L Ss Bd as as' → ∀ n, WRL L Ss Bd (as.drop n) (as'.drop n)
  | _, _, .nil, _ => by simp only [List.drop_nil]; exact .nil
  | _, _, .cons ha h, 0 => .cons ha h
  | _, _, .cons _ h, n + 1 => WRL.drop h n

theorem WRL.reverse : ∀ {as as' : List LBTerm}, WRL L Ss Bd as as' → WRL L Ss Bd as.reverse as'.reverse
  | _, _, .nil => .nil
  | _, _, .cons ha h => by
    simp only [List.reverse_cons]
    exact (WRL.reverse h).append (.cons ha .nil)

theorem WRL.get : ∀ {as as' : List LBTerm}, WRL L Ss Bd as as' → ∀ {i : Nat} {a : LBTerm}, as[i]? = some a →
    ∃ a', as'[i]? = some a' ∧ WR L Ss Bd a a'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hx _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hx⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact WRL.get hs h

theorem WRB.get : ∀ {bs bs' : List (List BinderName × LBTerm)}, WRB L Ss Bd bs bs' → ∀ {i : Nat} {br : List BinderName × LBTerm},
    bs[i]? = some br → ∃ b', bs'[i]? = some (br.1, b') ∧ WR L Ss Bd br.2 b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hx _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hx⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact WRB.get hs h

theorem WRD.get : ∀ {ds ds' : List (@FixDef LBTerm)}, WRD L Ss Bd ds ds' → ∀ {i : Nat} {d : @FixDef LBTerm}, ds[i]? = some d →
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ WR L Ss Bd d.body b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hx _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hx⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact WRD.get hs h

theorem WR.mkApps : ∀ {as as' : List LBTerm}, WRL L Ss Bd as as' → ∀ {f f' : LBTerm}, WR L Ss Bd f f' →
    WR L Ss Bd (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | _, _, .nil, _, _, hf => hf
  | _, _, .cons ha h, _, _, hf => WR.mkApps h (.app hf ha)

/-! ## Closedness -/

mutual
theorem WR.closedn {t t' : LBTerm} : WR L Ss Bd t t' → ∀ k, closedn k t = true → closedn k t' = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .lambda hb _, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact WR.closedn hb _ h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨WR.closedn hb _ h.1, WR.closedn hc _ h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨WR.closedn hf _ h.1, WR.closedn ha _ h.2⟩
  | .const _, _, h => h
  | .construct _ has, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact WRL.closedn has _ h
  | .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨WR.closedn hd _ h.1, WRB.closedn hbs _ h.2⟩
  | .proj hd, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact WR.closedn hd _ h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢
    rw [← WRD.length hds]; exact WRD.closedn hds _ h
  | .num hn, k, _ => decS_closed hn.dec k
  | .word _ _ _ _ h', k, _ => closedn_mono _ 0 k h' (Nat.zero_le _)
  | .clos _ _ _ _ _ _ _ _ _ h' _, k, _ => closedn_mono _ 0 k h' (Nat.zero_le _)
theorem WRL.closedn {as as' : List LBTerm} : WRL L Ss Bd as as' → ∀ k, closednL k as = true → closednL k as' = true
  | .nil, _, h => h
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢
    exact ⟨WR.closedn ha _ h.1, WRL.closedn has _ h.2⟩
theorem WRB.closedn {bs bs' : List (List BinderName × LBTerm)} : WRB L Ss Bd bs bs' → ∀ k, closednB k bs = true →
    closednB k bs' = true
  | .nil, _, h => h
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨WR.closedn hb _ h.1, WRB.closedn hbs _ h.2⟩
theorem WRD.closedn {ds ds' : List (@FixDef LBTerm)} : WRD L Ss Bd ds ds' → ∀ k, closednD k ds = true → closednD k ds' = true
  | .nil, _, h => h
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨WR.closedn hb _ h.1, WRD.closedn hds _ h.2⟩
end

/-! ## Closed substitution -/

mutual
/-- `WR` is closed under the substitution of related closed terms. -/
theorem WR.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (huu : WR L Ss Bd u u') {t t' : LBTerm} : WR L Ss Bd t t' → ∀ k, WR L Ss Bd (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split <;> exact .bvar _
  | .fvar x, _ => .fvar x
  | .lambda hb hn, k => .lambda (WR.csubst hu hu' huu hb (k + 1)) hn
  | .letIn hb hc, k => .letIn (WR.csubst hu hu' huu hb k) (WR.csubst hu hu' huu hc (k + 1))
  | .app hf ha, k => .app (WR.csubst hu hu' huu hf k) (WR.csubst hu hu' huu ha k)
  | .const kn, _ => .const kn
  | .construct hT has, k => .construct hT (WRL.csubst hu hu' huu has k)
  | .case hd hbs, k => .case (WR.csubst hu hu' huu hd k) (WRB.csubst hu hu' huu hbs k)
  | .proj hd, k => .proj (WR.csubst hu hu' huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]
    rw [← WRD.length hds]
    exact .fix (WRD.csubst hu hu' huu hds _)
  | .num hn, k => by
    rw [csubst_closedn u _ 0 k (decS_closed hn.1 0) (Nat.zero_le _), csubst_closedn u' _ 0 k (decS_closed hn.dec 0) (Nat.zero_le _)]
    exact .num hn
  | .word hS hn hw h h', k => by
    rw [csubst_closedn u _ 0 k h (Nat.zero_le _), csubst_closedn u' _ 0 k h' (Nat.zero_le _)]
    exact .word hS hn hw h h'
  | .clos h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h h' h₉, k => by
    rw [csubst_closedn u _ 0 k h (Nat.zero_le _), csubst_closedn u' _ 0 k h' (Nat.zero_le _)]
    exact .clos h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h h' h₉
theorem WRL.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (huu : WR L Ss Bd u u') {as as' : List LBTerm} : WRL L Ss Bd as as' → ∀ k, WRL L Ss Bd (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (WR.csubst hu hu' huu ha k) (WRL.csubst hu hu' huu has k)
theorem WRB.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (huu : WR L Ss Bd u u') {bs bs' : List (List BinderName × LBTerm)} : WRB L Ss Bd bs bs' →
      ∀ k, WRB L Ss Bd (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (WR.csubst hu hu' huu hb _) (WRB.csubst hu hu' huu hbs k)
theorem WRD.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (huu : WR L Ss Bd u u') {ds ds' : List (@FixDef LBTerm)} : WRD L Ss Bd ds ds' → ∀ k, WRD L Ss Bd (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (WR.csubst hu hu' huu hb k) (WRD.csubst hu hu' huu hds k)
end

theorem WR.substl : ∀ {us us' : List LBTerm}, WRL L Ss Bd us us' → (∀ u ∈ us, EraseProof.closedn 0 u = true) →
    (∀ u ∈ us', EraseProof.closedn 0 u = true) → ∀ {t t' : LBTerm}, WR L Ss Bd t t' →
      WR L Ss Bd (EraseProof.substl us t) (EraseProof.substl us' t')
  | _, _, .nil, _, _, _, _, h => h
  | u :: us, u' :: us', .cons hu hus, hc, hc', t, t', h => by
    show WR L Ss Bd (EraseProof.substl us (EraseProof.csubst u 0 t)) (EraseProof.substl us' (EraseProof.csubst u' 0 t'))
    exact WR.substl hus (fun v hv => hc v (List.mem_cons_of_mem _ hv)) (fun v hv => hc' v (List.mem_cons_of_mem _ hv))
      (WR.csubst (hc u List.mem_cons_self) (hc' u' List.mem_cons_self) hu h 0)

theorem wrL_replicate_box : ∀ n : Nat, WRL L Ss Bd (List.replicate n LBTerm.box) (List.replicate n LBTerm.box)
  | 0 => .nil
  | n + 1 => .cons .box (wrL_replicate_box n)

/-! ## Templates -/

theorem decS_noFV {t : LBTerm} {n : Nat} (h : decS t = some n) (x : FVarId) : hasFVar x t = false := by
  refine decS_ind (P := fun t => hasFVar x t = false) (fun _ => rfl) (fun _ b ds hd => ?_) h
  simp only [hasFVar]
  exact spine_ind (P := fun b => hasFVar x b = false) rfl (fun f b hf => by simp only [hasFVar, hf, Bool.or_self]) hd

/-- `d` in the place of the number. -/
def atT (d : LBTerm) (t : LBTerm) : LBTerm := fmap (fun x => if x == hole then d else .fvar x) t

theorem Tmpl.at_eq (T : Tmpl) (d : LBTerm) : T.at d = atT d T.tm := rfl

theorem hole_beq : (hole == hole) = true := (fv_beq_iff _ _).mpr rfl

/-- **The value of a template**: if `e` evaluates to `d`, the template with `e` evaluates to the template with `d`. -/
theorem atT_eval {e d : LBTerm} (h : Ev L e d) : ∀ {t : LBTerm} {k : Nat}, tmK L t = some k → Ev L (atT e t) (atT d t) ∧
    (0 < k → ∃ i c as m o cd, atT d t = mkApps (.construct i c List.nil) as ∧ lookupCtor L i c = some (m, o, cd) ∧
      as.length + k = m.npars + cd.nargs)
  | .box, _, hk => by cases hk; exact ⟨.atom rfl, fun h => by cases h⟩
  | .prim _, _, hk => by cases hk; exact ⟨.prim, fun h => by cases h⟩
  | .lambda na b, _, hk => by
    simp only [tmK, Option.map_eq_some_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    simp only [atT, decS_fmap hx]
    exact ⟨decS_eval hx, fun h => by cases h⟩
  | .fvar x, k, hk => by
    simp only [tmK] at hk
    split at hk
    · rename_i hx
      cases hk
      refine ⟨?_, fun h => by cases h⟩
      simp only [atT, fmap, hx, ↓reduceIte]
      exact h
    · cases hk
  | .construct i c .nil, k, hk => by
    simp only [tmK, Option.map_eq_some_iff] at hk
    obtain ⟨⟨m, o, cd⟩, hl, rfl⟩ := hk
    refine ⟨.atom ?_, fun _ => ⟨i, c, List.nil, m, o, cd, rfl, hl, by simp⟩⟩
    simp [lbAtom, hl, fmap, LcnfProof.KlSim.fmapL, atT, defaultFlags]
  | .app f a, k, hk => by
    simp only [tmK] at hk
    split at hk
    · rename_i k' _ hf ha
      cases hk
      obtain ⟨ef, hs⟩ := atT_eval h hf
      obtain ⟨ea, -⟩ := atT_eval h ha
      obtain ⟨i, c, as, m, o, cd, e, hl, hn⟩ := hs (Nat.succ_pos _)
      have hv : AppV L (atT d f) (atT d a) (.app (atT d f) (atT d a)) := by
        rw [e]; exact .ctor hl (by omega)
      refine ⟨hv.eval ef ea, fun _ => ⟨i, c, as ++ List.cons (atT d a) List.nil, m, o, cd, ?_, hl, by simp; omega⟩⟩
      rw [mkApps_snoc', ← e]; rfl
    · cases hk
  | .construct _ _ (_ :: _), _, hk | .bvar _, _, hk | .letIn .., _, hk | .const _, _, hk | .case .., _, hk
  | .proj .., _, hk | .fix .., _, hk => by cases hk

theorem atT_closed{d : LBTerm} (h : closedn 0 d = true) : ∀ {t : LBTerm} {k : Nat}, tmK L t = some k → closedn 0 (atT d t) = true
  | .box, _, _ => rfl
  | .prim _, _, _ => rfl
  | .lambda na b, _, hk => by
    simp only [tmK, Option.map_eq_some_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    simp only [atT, decS_fmap hx]
    exact decS_closed hx 0
  | .fvar x, _, hk => by
    simp only [tmK] at hk
    split at hk
    · rename_i hx; simp only [atT, fmap, hx, ↓reduceIte]; exact h
    · cases hk
  | .construct _ _ .nil, _, _ => rfl
  | .app f a, k, hk => by
    simp only [tmK] at hk
    split at hk
    · rename_i hf ha
      simp only [atT, fmap, closedn, Bool.and_eq_true]
      exact ⟨atT_closed h hf, atT_closed h ha⟩
    · cases hk
  | .construct _ _ (_ :: _), _, hk | .bvar _, _, hk | .letIn .., _, hk | .const _, _, hk | .case .., _, hk
  | .proj .., _, hk | .fix .., _, hk => by cases hk

theorem tmK_onlyHole {x : FVarId} : ∀ {t : LBTerm} {k : Nat}, tmK L t = some k → hasFVar x t = true → x = hole
  | .box, _, _, h | .prim _, _, _, h | .construct _ _ .nil, _, _, h => by cases h
  | .lambda na b, _, hk, h => by
    simp only [tmK, Option.map_eq_some_iff] at hk
    obtain ⟨n, hn, -⟩ := hk
    rw [decS_noFV hn x] at h; cases h
  | .fvar y, _, hk, h => by
    simp only [tmK] at hk
    split at hk
    · rename_i hx
      simp only [hasFVar] at h
      exact ((fv_beq_iff _ _).mp h).trans ((fv_beq_iff _ _).mp hx)
    · cases hk
  | .app f a, k, hk, h => by
    simp only [tmK] at hk
    split at hk
    · rename_i hf ha
      simp only [hasFVar, Bool.or_eq_true] at h
      rcases h with h | h
      · exact tmK_onlyHole hf h
      · exact tmK_onlyHole ha h
    · cases hk
  | .construct _ _ (_ :: _), _, hk, _ | .bvar _, _, hk, _ | .letIn .., _, hk, _ | .const _, _, hk, _
  | .case .., _, hk, _ | .proj .., _, hk, _ | .fix .., _, hk, _ => by cases hk

theorem iidEq_self (i : InductiveId) : iidEq i i = true := by simp [iidEq]

theorem iidEq_ne {i j : InductiveId} (h : (!iidEq i j) = true) : i ≠ j := by
  rintro rfl; simp [iidEq_self] at h

/-- A part of a template that has no word inside, with related numbers. -/
theorem atT_wr {n : Nat} {d d' : LBTerm} (h : NumTo n d d') : ∀ {t : LBTerm} {k : Nat}, tmK L t = some k →
    (∀ S ∈ Ss, noCtor S.T.ind t = true) → WR L Ss Bd (atT d t) (atT d' t)
  | .box, _, _, _ => .box
  | .prim ⟨.primInt, b⟩, _, _, _ => .num (n := b.toNat) ⟨rfl, .inl rfl⟩
  | .lambda na b, _, hk, _ => by
    simp only [tmK, Option.map_eq_some_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    simp only [atT, decS_fmap hx]
    exact .num ⟨hx, .inl rfl⟩
  | .fvar x, _, hk, _ => by
    simp only [tmK] at hk
    split at hk
    · rename_i hx; simp only [atT, fmap, hx, ↓reduceIte]; exact .num h
    · cases hk
  | .construct i c .nil, _, _, hn =>
    .construct (fun S hS => by
      have := hn S hS
      simp only [noCtor, Bool.and_eq_true] at this
      exact iidEq_ne this.1) .nil
  | .app f a, k, hk, hn => by
    simp only [tmK] at hk
    split at hk
    · rename_i hf ha
      have hn' : ∀ S ∈ Ss, noCtor S.T.ind f = true ∧ noCtor S.T.ind a = true := fun S hS => by
        have := hn S hS; simpa only [noCtor, Bool.and_eq_true] using this
      exact .app (atT_wr h hf fun S hS => (hn' S hS).1) (atT_wr h ha fun S hS => (hn' S hS).2)
    · cases hk
  | .construct _ _ (_ :: _), _, hk, _ | .bvar _, _, hk, _ | .letIn .., _, hk, _ | .const _, _, hk, _
  | .case .., _, hk, _ | .proj .., _, hk, _ | .fix .., _, hk, _ => by cases hk

/-! ## Shapes -/

/-- What `shapeOKB` says. -/
structure ShapeOK (L : GlobalDeclarations) (Ss : List Shape) (S : Shape) : Prop where
  bool : S.T.ind ≠ AsmNat.boolInd
  dec : S.T.ind ≠ AsmNat.decInd
  tm : tmK L S.T.tm = some 0
  path : pathB L S.path S.T.tm = true
  form : ∃ ts, S.T.tm = mkApps (.construct S.T.ind 0 List.nil) ts ∧ ∀ S' ∈ Ss, ∀ t ∈ ts, noCtor S'.T.ind t = true

theorem shapeOK_of_B {S : Shape} (h : shapeOKB L Ss S = true) : ShapeOK L Ss S := by
  simp only [shapeOKB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  refine ⟨iidEq_ne h₁, iidEq_ne h₂, h₃, h₄, ?_⟩
  split at h₅
  · rename_i i as hs
    simp only [Bool.and_eq_true, List.all_eq_true] at h₅
    obtain ⟨hi, ha⟩ := h₅
    rw [iidEq_sound hi]
    exact ⟨as, eq_of_spine hs, ha⟩
  · cases h₅

/-- The shapes of the pass. -/
structure ShapesOK (L : GlobalDeclarations) (Ss : List Shape) : Prop where
  shape : ∀ S ∈ Ss, ShapeOK L Ss S
  one : ∀ S ∈ Ss, ∀ S' ∈ Ss, S.T.ind = S'.T.ind → S = S'

theorem shapes_one (h : Ss.all (oneShape Ss) = true) : ∀ S ∈ Ss, ∀ S' ∈ Ss, S.T.ind = S'.T.ind → S = S' := by
  intro S hS S' hS' e
  have := List.all_eq_true.mp h S hS
  simp only [oneShape, beq_iff_eq] at this
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp this
  have h₁ : S ∈ Ss.filter fun S' => iidEq S.T.ind S'.T.ind := List.mem_filter.mpr ⟨hS, iidEq_self _⟩
  have h₂ : S' ∈ Ss.filter fun S' => iidEq S.T.ind S'.T.ind :=
    List.mem_filter.mpr ⟨hS', by rw [e]; exact iidEq_self _⟩
  rw [hx, List.mem_singleton] at h₁ h₂
  rw [h₁, h₂]

theorem atT_mkApps (d : LBTerm) (h : LBTerm) (ts : List LBTerm) : atT d (mkApps h ts) = mkApps (atT d h) (ts.map (atT d)) :=
  LcnfProof.KlSim.fmap_mkApps _ _ _

/-- The arguments of a full or partial application in a template are templates. -/
theorem tmK_apps {i : InductiveId} {c : Nat} : ∀ (ts : List LBTerm) {k : Nat}, tmK L (mkApps (.construct i c List.nil) ts) = some k →
    (∃ m o cd, lookupCtor L i c = some (m, o, cd) ∧ ts.length + k = m.npars + cd.nargs) ∧ ∀ t ∈ ts, ∃ k', tmK L t = some k' := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil =>
    intro k h
    have h' : (lookupCtor L i c).map _ = some k := h
    simp only [Option.map_eq_some_iff] at h'
    obtain ⟨⟨m, o, cd⟩, hl, rfl⟩ := h'
    exact ⟨⟨m, o, cd, hl, by simp⟩, fun _ h => by cases h⟩
  | append_singleton init a ih =>
    intro k h
    rw [mkApps_snoc'] at h
    simp only [tmK] at h
    split at h
    · rename_i hf ha
      cases h
      obtain ⟨⟨m, o, cd, hl, hn⟩, hts⟩ := ih hf
      refine ⟨⟨m, o, cd, hl, by simp; omega⟩, fun t ht => ?_⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact hts t ht
      · simp only [List.mem_singleton] at ht; subst ht; exact ⟨_, ha⟩
    · cases h

/-- A word as an application of its constructor. -/
theorem ShapeOK.at_eq {S : Shape} (h : ShapeOK L Ss S) : ∃ ts : List LBTerm, (∀ d, S.T.at d = mkApps (.construct S.T.ind 0 List.nil) (ts.map (atT d))) ∧
    (∃ m o cd, lookupCtor L S.T.ind 0 = some (m, o, cd) ∧ ts.length = m.npars + cd.nargs) ∧
    ∀ {n : Nat} {d d' : LBTerm}, NumTo n d d' → WRL L Ss Bd (ts.map (atT d)) (ts.map (atT d')) := by
  obtain ⟨ts, e, hn⟩ := h.form
  have ht := h.tm
  rw [e] at ht
  obtain ⟨⟨m, o, cd, hl, hk⟩, hts⟩ := tmK_apps ts ht
  refine ⟨ts, fun d => ?_, ⟨m, o, cd, hl, by omega⟩, fun {n d d'} hd => ?_⟩
  · rw [Tmpl.at_eq, e, atT_mkApps]; rfl
  · have : ∀ l : List LBTerm, (∀ t ∈ l, t ∈ ts) → WRL L Ss Bd (l.map (atT d)) (l.map (atT d')) := by
      intro l
      induction l with
      | nil => intro _; exact .nil
      | cons t l ih =>
        intro hm
        obtain ⟨k', hk'⟩ := hts t (hm t List.mem_cons_self)
        exact .cons (atT_wr hd hk' fun S' hS' => hn S' hS' t (hm t List.mem_cons_self)) (ih fun x hx => hm x (List.mem_cons_of_mem _ hx))
    exact this ts fun _ h => h

theorem ShapeOK.eval {S : Shape} (h : ShapeOK L Ss S) {e d : LBTerm} (he : Ev L e d) : Ev L (S.T.at e) (S.T.at d) := (atT_eval he h.tm).1

theorem ShapeOK.closed {S : Shape} (h : ShapeOK L Ss S) {d : LBTerm} (hd : closedn 0 d = true) : closedn 0 (S.T.at d) = true :=
  atT_closed hd h.tm

/-! ## Inversions -/

/-- `x` is related to the word `t` as a word. -/
def IsWord (Ss : List Shape) (t x : LBTerm) : Prop :=
  ∃ S ∈ Ss, ∃ n d d', NumTo n d d' ∧ n < 2 ^ S.t.w ∧ t = S.T.at d ∧ x = S.T.at d'

theorem isWord_head (hS : ShapesOK L Ss) {t x : LBTerm} (h : IsWord Ss t x) : isConstructApp t = true := by
  obtain ⟨S, hm, n, d, d', -, -, rfl, -⟩ := h
  obtain ⟨ts, e, -⟩ := (hS.shape S hm).at_eq (Bd := fun _ _ _ => False)
  rw [e]; exact shape_ctor

theorem not_word (hS : ShapesOK L Ss) {t x : LBTerm} (h : isConstructApp t = false) : ¬ IsWord Ss t x := fun hw => by
  rw [isWord_head hS hw] at h; cases h

/-- The cases of the relation: a numeral, a word, a function of the table, or the congruence. -/
theorem wr_box_inv (hS : ShapesOK L Ss) {x : LBTerm} (h : WR L Ss Bd .box x) : x = .box := by
  generalize e : LBTerm.box = t at h
  cases h with
  | box => rfl
  | num hn => subst e; cases hn.1
  | word hm hn hw => exact absurd ⟨_, hm, _, _, _, hn, hw, e, rfl⟩ (not_word hS rfl)
  | _ => cases e

theorem wr_const_inv (hS : ShapesOK L Ss) {c : Kername} {x : LBTerm} (h : WR L Ss Bd (.const c) x) : x = .const c := by
  generalize e : LBTerm.const c = t at h
  cases h with
  | const => rfl
  | num hn => subst e; cases hn.1
  | word hm hn hw => exact absurd ⟨_, hm, _, _, _, hn, hw, e, rfl⟩ (not_word hS rfl)
  | _ => cases e

/-- A numeral is related to numerals. -/
theorem wr_num_inv (hS : ShapesOK L Ss) {d x : LBTerm} {n : Nat} (hd : decS d = some n) (h : WR L Ss Bd d x) : NumTo n d x := by
  cases h with
  | num hn => have := hn.1; rw [hd] at this; cases this; exact hn
  | word hm hn hw => exact absurd ⟨_, hm, _, _, _, hn, hw, rfl, rfl⟩ (not_word hS (decS_headOf hd).2)
  | lambda _ hl => rw [show decS (.lambda _ _) = _ from encLit_of_isLimbs hl] at hd; cases hd
  | clos _ _ _ _ _ _ _ _ _ _ hl => rw [show decS (.lambda _ _) = _ from encLit_of_isLimbs hl.1] at hd; cases hd
  | _ => cases hd

/-- What a `λ` is related to. -/
theorem wr_lambda_inv (hS : ShapesOK L Ss) {na : BinderName} {b x : LBTerm} (hn : encLit? (.lambda na b) = none)
    (h : WR L Ss Bd (.lambda na b) x) :
    (∃ b', x = .lambda na b' ∧ WR L Ss Bd b b' ∧ isLimbs na = false) ∨
    (∃ B B' n as as' na' m', Bd B B' n ∧ as.length < n ∧ WRL L Ss Bd as as' ∧ (∀ a ∈ as, closedn 0 a = true) ∧
      (∀ a ∈ as', closedn 0 a = true) ∧ (∀ a ∈ as, Ev L a a) ∧ papp B as = some (.lambda na b) ∧
      papp B' as' = some (.lambda na' m') ∧ x = .lambda na' m' ∧ isLimbs na' = false) := by
  generalize e : LBTerm.lambda na b = t at h
  cases h with
  | lambda hb hl => cases e; exact .inl ⟨_, rfl, hb, hl⟩
  | num hd =>
    subst e
    have hd := hd.1
    rw [show decS (.lambda na b) = _ from hn] at hd; cases hd
  | word hm hd hw => exact absurd ⟨_, hm, _, _, _, hd, hw, e, rfl⟩ (not_word hS rfl)
  | clos h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ _ _ h₉ => cases e; exact .inr ⟨_, _, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, rfl, h₉.2⟩
  | _ => cases e

theorem wr_letIn_inv (hS : ShapesOK L Ss) {na : BinderName} {b c x : LBTerm} (h : WR L Ss Bd (.letIn na b c) x) :
    ∃ b' c', x = .letIn na b' c' ∧ WR L Ss Bd b b' ∧ WR L Ss Bd c c' := by
  generalize e : LBTerm.letIn na b c = t at h
  cases h with
  | letIn hb hc => cases e; exact ⟨_, _, rfl, hb, hc⟩
  | num hn => subst e; cases hn.1
  | word hm hn hw => exact absurd ⟨_, hm, _, _, _, hn, hw, e, rfl⟩ (not_word hS rfl)
  | _ => cases e

theorem wr_fix_inv (hS : ShapesOK L Ss) {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm} (h : WR L Ss Bd (.fix ds i) x) :
    ∃ ds', x = .fix ds' i ∧ WRD L Ss Bd ds ds' := by
  generalize e : LBTerm.fix ds i = t at h
  cases h with
  | fix hd => cases e; exact ⟨_, rfl, hd⟩
  | num hn => subst e; cases hn.1
  | word hm hn hw => exact absurd ⟨_, hm, _, _, _, hn, hw, e, rfl⟩ (not_word hS rfl)
  | _ => cases e

theorem wr_case_inv (hS : ShapesOK L Ss) {ip : InductiveId × Nat} {d x : LBTerm} {bs : List (List BinderName × LBTerm)}
    (h : WR L Ss Bd (.case ip d bs) x) : ∃ d' bs', x = .case ip d' bs' ∧ WR L Ss Bd d d' ∧ WRB L Ss Bd bs bs' := by
  generalize e : LBTerm.case ip d bs = t at h
  cases h with
  | case hd hb => cases e; exact ⟨_, _, rfl, hd, hb⟩
  | num hn => subst e; cases hn.1
  | word hm hn hw => exact absurd ⟨_, hm, _, _, _, hn, hw, e, rfl⟩ (not_word hS rfl)
  | _ => cases e

theorem wr_proj_inv (hS : ShapesOK L Ss) {p : ProjectionInfo} {d x : LBTerm} (h : WR L Ss Bd (.proj p d) x) :
    ∃ d', x = .proj p d' ∧ WR L Ss Bd d d' := by
  generalize e : LBTerm.proj p d = t at h
  cases h with
  | proj hd => cases e; exact ⟨_, rfl, hd⟩
  | num hn => subst e; cases hn.1
  | word hm hn hw => exact absurd ⟨_, hm, _, _, _, hn, hw, e, rfl⟩ (not_word hS rfl)
  | _ => cases e

theorem wr_app_inv {f a x : LBTerm} (h : WR L Ss Bd (.app f a) x) :
    (∃ f' a', x = .app f' a' ∧ WR L Ss Bd f f' ∧ WR L Ss Bd a a') ∨ IsWord Ss (.app f a) x := by
  generalize e : LBTerm.app f a = t at h
  cases h with
  | app hf ha => cases e; exact .inl ⟨_, _, rfl, hf, ha⟩
  | num hn => subst e; cases hn.1
  | word hm hn hw => exact .inr ⟨_, hm, _, _, _, hn, hw, rfl, rfl⟩
  | _ => cases e

theorem wr_ctor0_inv {i : InductiveId} {c : Nat} {x : LBTerm} (h : WR L Ss Bd (.construct i c List.nil) x) :
    (x = .construct i c List.nil ∧ ∀ S ∈ Ss, S.T.ind ≠ i) ∨ IsWord Ss (.construct i c List.nil) x := by
  generalize e : LBTerm.construct i c List.nil = t at h
  cases h with
  | construct hi hl => cases e; cases hl; exact .inl ⟨rfl, hi⟩
  | num hn => subst e; cases hn.1
  | word hm hn hw => exact .inr ⟨_, hm, _, _, _, hn, hw, rfl, rfl⟩
  | _ => cases e

/-- An application whose head is no constructor is related argument by argument. -/
theorem wr_spine_inv (hS : ShapesOK L Ss) {h : LBTerm} (hh : isConstructApp h = false) :
    ∀ (as : List LBTerm) {x : LBTerm}, WR L Ss Bd (EraseProof.mkApps h as) x →
      ∃ h' as', x = EraseProof.mkApps h' as' ∧ WR L Ss Bd h h' ∧ WRL L Ss Bd as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro x hx; exact ⟨x, List.nil, rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro x hx
    rw [mkApps_snoc'] at hx
    rcases wr_app_inv hx with ⟨f', a', rfl, hf, ha⟩ | hw
    · obtain ⟨h', as', rfl, hh', hs⟩ := ih hf
      exact ⟨h', as' ++ List.cons a' List.nil, by rw [mkApps_snoc'], hh', hs.append (.cons ha .nil)⟩
    · refine absurd hw (not_word hS ?_)
      rw [← mkApps_snoc']
      unfold isConstructApp at hh ⊢
      rw [headOf_mkApps]; exact hh

theorem wr_fixApps_inv (hS : ShapesOK L Ss) {ds : List (@FixDef LBTerm)} {i : Nat} {as : List LBTerm} {x : LBTerm}
    (h : WR L Ss Bd (EraseProof.mkApps (.fix ds i) as) x) :
    ∃ ds' as', x = EraseProof.mkApps (.fix ds' i) as' ∧ WRD L Ss Bd ds ds' ∧ WRL L Ss Bd as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := wr_spine_inv hS rfl as h
  obtain ⟨ds', rfl, hd⟩ := wr_fix_inv hS hh
  exact ⟨ds', as', rfl, hd, hs⟩

theorem wr_constApps_inv (hS : ShapesOK L Ss) {c : Kername} {as : List LBTerm} {x : LBTerm}
    (h : WR L Ss Bd (EraseProof.mkApps (.const c) as) x) : ∃ as', x = EraseProof.mkApps (.const c) as' ∧ WRL L Ss Bd as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := wr_spine_inv hS rfl as h
  rw [wr_const_inv hS hh]
  exact ⟨as', rfl, hs⟩

/-- What an application of a constructor is related to: the congruence, or it has at least all arguments and is a word if it has no more. -/
theorem wr_ctorApps_inv (hS : ShapesOK L Ss) {i : InductiveId} {c : Nat} : ∀ (as : List LBTerm) {x : LBTerm},
    WR L Ss Bd (EraseProof.mkApps (.construct i c List.nil) as) x →
    ((∀ S ∈ Ss, S.T.ind ≠ i) ∧ ∃ as', x = EraseProof.mkApps (.construct i c List.nil) as' ∧ WRL L Ss Bd as as') ∨
    (c = 0 ∧ ∃ m o cd, lookupCtor L i 0 = some (m, o, cd) ∧ m.npars + cd.nargs ≤ as.length ∧
      (as.length = m.npars + cd.nargs → IsWord Ss (EraseProof.mkApps (.construct i c List.nil) as) x)) := by
  have hword : ∀ {as : List LBTerm} {x : LBTerm}, IsWord Ss (EraseProof.mkApps (.construct i c List.nil) as) x →
      c = 0 ∧ ∃ m o cd, lookupCtor L i 0 = some (m, o, cd) ∧ m.npars + cd.nargs ≤ as.length ∧
        (as.length = m.npars + cd.nargs → IsWord Ss (EraseProof.mkApps (.construct i c List.nil) as) x) := by
    intro as x hw
    obtain ⟨S, hm, n, d, d', -, -, e, -⟩ := id hw
    obtain ⟨ts, he, ⟨m, o, cd, hl, hn⟩, -⟩ := (hS.shape S hm).at_eq (Bd := Bd)
    rw [he] at e
    obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e
    exact ⟨rfl, m, o, cd, hl, by simp [hn], fun _ => hw⟩
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro x hx
    rcases wr_ctor0_inv hx with ⟨rfl, hi⟩ | hw
    · exact .inl ⟨hi, List.nil, rfl, .nil⟩
    · exact .inr (hword (as := List.nil) hw)
  | append_singleton init a ih =>
    intro x hx
    rw [mkApps_snoc'] at hx
    rcases wr_app_inv hx with ⟨f', a', rfl, hf, ha⟩ | hw
    · rcases ih hf with ⟨hi, as', rfl, hs⟩ | ⟨rfl, m, o, cd, hl, hn, -⟩
      · exact .inl ⟨hi, as' ++ List.cons a' List.nil, by rw [mkApps_snoc'], hs.append (.cons ha .nil)⟩
      · refine .inr ⟨rfl, m, o, cd, hl, by simp; omega, fun e => ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at e
        omega
    · rw [← mkApps_snoc'] at hw
      exact .inr (hword hw)

/-- **A full application of a constructor is related argument by argument**, words included. -/
theorem wr_ctorFull_inv (hS : ShapesOK L Ss) {i : InductiveId} {c np : Nat} {cd : ConstructorBody} {as : List LBTerm} {x : LBTerm}
    (h : WR L Ss Bd (EraseProof.mkApps (.construct i c List.nil) as) x) (hd : ctorIsPropParsDecl L i c = some (false, np, cd))
    (hl : as.length = np + cd.nargs) : ∃ as', x = EraseProof.mkApps (.construct i c List.nil) as' ∧ WRL L Ss Bd as as' := by
  rcases wr_ctorApps_inv hS as h with ⟨-, h⟩ | ⟨rfl, m, o, cd', hc, -, hw⟩
  · exact h
  · simp only [ctorIsPropParsDecl, hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨-, rfl, rfl⟩ := hd
    obtain ⟨S, hm, n, d, d', hn, -, e, rfl⟩ := hw hl
    obtain ⟨ts, he, -, hr⟩ := (hS.shape S hm).at_eq (Bd := Bd)
    rw [he] at e ⊢
    obtain ⟨rfl, -, rfl⟩ := Middle.PG.mkApps_ctor_inj e
    exact ⟨_, rfl, hr hn⟩

/-! ## A term without words is related to itself -/

mutual
theorem wr_refl : ∀ (t : LBTerm), noLimbs t = true → (∀ S ∈ Ss, noCtor S.T.ind t = true) → WR L Ss Bd t t
  | .box, _, _ => .box
  | .bvar n, _, _ => .bvar n
  | .fvar x, _, _ => .fvar x
  | .lambda na b, hl, hn => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hl
    exact .lambda (wr_refl b hl.2 fun S hS => by have := hn S hS; simpa only [noCtor] using this) hl.1
  | .letIn _ b c, hl, hn => by
    simp only [noLimbs, Bool.and_eq_true] at hl
    have hn' : ∀ S ∈ Ss, noCtor S.T.ind b = true ∧ noCtor S.T.ind c = true := fun S hS => by
      have := hn S hS; simpa only [noCtor, Bool.and_eq_true] using this
    exact .letIn (wr_refl b hl.1 fun S hS => (hn' S hS).1) (wr_refl c hl.2 fun S hS => (hn' S hS).2)
  | .app f a, hl, hn => by
    simp only [noLimbs, Bool.and_eq_true] at hl
    have hn' : ∀ S ∈ Ss, noCtor S.T.ind f = true ∧ noCtor S.T.ind a = true := fun S hS => by
      have := hn S hS; simpa only [noCtor, Bool.and_eq_true] using this
    exact .app (wr_refl f hl.1 fun S hS => (hn' S hS).1) (wr_refl a hl.2 fun S hS => (hn' S hS).2)
  | .const c, _, _ => .const c
  | .construct i c as, hl, hn => by
    simp only [noLimbs] at hl
    have hn' : ∀ S ∈ Ss, S.T.ind ≠ i ∧ noCtorL S.T.ind as = true := fun S hS => by
      have := hn S hS
      simp only [noCtor, Bool.and_eq_true] at this
      exact ⟨iidEq_ne this.1, this.2⟩
    exact .construct (fun S hS => (hn' S hS).1) (wrL_refl as hl fun S hS => (hn' S hS).2)
  | .case _ d bs, hl, hn => by
    simp only [noLimbs, Bool.and_eq_true] at hl
    have hn' : ∀ S ∈ Ss, noCtor S.T.ind d = true ∧ noCtorB S.T.ind bs = true := fun S hS => by
      have := hn S hS; simpa only [noCtor, Bool.and_eq_true] using this
    exact .case (wr_refl d hl.1 fun S hS => (hn' S hS).1) (wrB_refl bs hl.2 fun S hS => (hn' S hS).2)
  | .proj _ d, hl, hn => by
    simp only [noLimbs] at hl
    exact .proj (wr_refl d hl fun S hS => by have := hn S hS; simpa only [noCtor] using this)
  | .fix ds _, hl, hn => by
    simp only [noLimbs] at hl
    exact .fix (wrD_refl ds hl fun S hS => by have := hn S hS; simpa only [noCtor] using this)
  | .prim ⟨.primInt, b⟩, _, _ => .num (n := b.toNat) ⟨rfl, .inl rfl⟩
theorem wrL_refl : ∀ (as : List LBTerm), noLimbsL as = true → (∀ S ∈ Ss, noCtorL S.T.ind as = true) → WRL L Ss Bd as as
  | [], _, _ => .nil
  | a :: as, hl, hn => by
    simp only [noLimbsL, Bool.and_eq_true] at hl
    have hn' : ∀ S ∈ Ss, noCtor S.T.ind a = true ∧ noCtorL S.T.ind as = true := fun S hS => by
      have := hn S hS; simpa only [noCtorL, Bool.and_eq_true] using this
    exact .cons (wr_refl a hl.1 fun S hS => (hn' S hS).1) (wrL_refl as hl.2 fun S hS => (hn' S hS).2)
theorem wrB_refl : ∀ (bs : List (List BinderName × LBTerm)), noLimbsB bs = true → (∀ S ∈ Ss, noCtorB S.T.ind bs = true) →
    WRB L Ss Bd bs bs
  | [], _, _ => .nil
  | (_, b) :: bs, hl, hn => by
    simp only [noLimbsB, Bool.and_eq_true] at hl
    have hn' : ∀ S ∈ Ss, noCtor S.T.ind b = true ∧ noCtorB S.T.ind bs = true := fun S hS => by
      have := hn S hS; simpa only [noCtorB, Bool.and_eq_true] using this
    exact .cons (wr_refl b hl.1 fun S hS => (hn' S hS).1) (wrB_refl bs hl.2 fun S hS => (hn' S hS).2)
theorem wrD_refl : ∀ (ds : List (@FixDef LBTerm)), noLimbsD ds = true → (∀ S ∈ Ss, noCtorD S.T.ind ds = true) → WRD L Ss Bd ds ds
  | [], _, _ => .nil
  | ⟨_, b, _⟩ :: ds, hl, hn => by
    simp only [noLimbsD, Bool.and_eq_true] at hl
    have hn' : ∀ S ∈ Ss, noCtor S.T.ind b = true ∧ noCtorD S.T.ind ds = true := fun S hS => by
      have := hn S hS; simpa only [noCtorD, Bool.and_eq_true] using this
    exact .cons (wr_refl b hl.1 fun S hS => (hn' S hS).1) (wrD_refl ds hl.2 fun S hS => (hn' S hS).2)
end

end Middle.Word
