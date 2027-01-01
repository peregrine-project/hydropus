import Middle.Shrink.Div.UnfixFun
import Middle.InstSpec.Redirect

/-!
# Closed fixpoints as recursive constants

Pass B compiles `fix F. λ x. λ y. b` to a function of one argument that returns a closure, and the uncurrying
(`Middle/Uncurry/Defs.lean`) recovers the function of two arguments only for a closed block of one member
whose variable `F` is not captured by an inner function. A block of two members, or an `F` under a λ (`map (λ j. F k j)`),
allocates closures at every call. A constant is known everywhere, so `fcProg` replaces every closed block with λs as
members and principal arguments 0 by constants, one for each member, whose bodies refer to these constants. If the block is
the body of a constant `c`, its member is `c` itself.

* `FC T t t'`: the congruence of λ□ with two more rules, for a table `T` of blocks with the names and the bodies of
  their members: a member is related to its constant (`constF`) and to the body of the constant (`fixL`: the value of the
  constant).
* `fcB`: a check of `FC`, `fcCheck`: one of a program with its table. `fcProg` checks its own result and else returns the
  program as it is, so its theorems (`FixConstVal.lean`, `FixConstSim.lean`) have no hypothesis.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB (tEq tEqD tEq_sound tEqD_sound)
open LcnfProof.PassB.N (encLit? decS)

namespace Middle.Div

open Middle (mkApps_snoc' shrinkCheck)
open Middle.LBoxNat (AxSame RArg RVal isLimbs encLit_isLimbs decS_some noLimbs noLimbsProg)

/-! ## The table -/

/-- The blocks that become constants: the members of a block, and for each member the constant and its body. -/
abbrev FTab := List (List (@FixDef LBTerm) × List (Kername × LBTerm))

/-! ## The relation -/

mutual
/-- The congruence with `constF` and `fixL`. A λ with the binder `limbs` is related only by `enc`. -/
inductive FC (T : FTab) : LBTerm → LBTerm → Prop
  | box : FC T .box .box
  | bvar (n : Nat) : FC T (.bvar n) (.bvar n)
  | fvar (x : FVarId) : FC T (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : FC T b b' → isLimbs na = false →
      FC T (.lambda na b) (.lambda na b')
  | enc {na : BinderName} {b : LBTerm} : encLit? (.lambda na b) ≠ none →
      closedn 0 (.lambda na b) = true → FC T (.lambda na b) (.lambda na b)
  | letIn {na : BinderName} {b b' c c' : LBTerm} : FC T b b' → FC T c c' →
      FC T (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : FC T f f' → FC T a a' → FC T (.app f a) (.app f' a')
  | const (kn : Kername) : FC T (.const kn) (.const kn)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : FCL T as as' →
      FC T (.construct i c as) (.construct i c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      FC T d d' → FCB T bs bs' → FC T (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : FC T d d' → FC T (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : FCD T ds ds' → FC T (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : FC T (.prim p) (.prim p)
  | constF {ds : List (@FixDef LBTerm)} {cs : List (Kername × LBTerm)} {i : Nat} {c : Kername} {b' : LBTerm} :
      (ds, cs) ∈ T → cs[i]? = some (c, b') → FC T (.fix ds i) (.const c)
  | fixL {ds : List (@FixDef LBTerm)} {cs : List (Kername × LBTerm)} {i : Nat} {c : Kername} {b' : LBTerm} :
      (ds, cs) ∈ T → cs[i]? = some (c, b') → FC T (.fix ds i) b'
/-- `FC` on argument lists. -/
inductive FCL (T : FTab) : List LBTerm → List LBTerm → Prop
  | nil : FCL T [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : FC T a a' → FCL T as as' → FCL T (a :: as) (a' :: as')
/-- `FC` on case branches. -/
inductive FCB (T : FTab) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : FCB T [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      FC T b b' → FCB T bs bs' → FCB T ((ns, b) :: bs) ((ns, b') :: bs')
/-- `FC` on fixpoint bodies. -/
inductive FCD (T : FTab) : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : FCD T [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      FC T b b' → FCD T ds ds' → FCD T (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

/-- What the table has to satisfy in the target environment `L'`: a block is closed, and its member `i`, with principal argument
0, unfolds to a λ that is related to the body of its constant. -/
structure TabOK (L' : GlobalDeclarations) (T : FTab) : Prop where
  closed : ∀ ds cs, (ds, cs) ∈ T → ∀ i, closedn 0 (.fix ds i) = true
  mem : ∀ ds cs, (ds, cs) ∈ T → ∀ i c b', cs[i]? = some (c, b') →
    lookupConst L' c = some ⟨some b'⟩ ∧ closedn 0 b' = true ∧
      ∃ na b₁ b₁', cunfoldFix ds i = some (0, .lambda na b₁) ∧ b' = .lambda na b₁' ∧ isLimbs na = false ∧ FC T b₁ b₁'

variable {T : FTab} {L' : GlobalDeclarations}

/-! ## Lengths and lookups -/

theorem FCL.length : ∀ {as as' : List LBTerm}, FCL T as as' → as.length = as'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

theorem FCD.length : ∀ {ds ds' : List (@FixDef LBTerm)}, FCD T ds ds' → ds.length = ds'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

theorem FCL.get : ∀ {as as' : List LBTerm}, FCL T as as' → ∀ {i : Nat} {a : LBTerm},
    as[i]? = some a → ∃ a', as'[i]? = some a' ∧ FC T a a'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact hs.get h

theorem FCB.get : ∀ {bs bs' : List (List BinderName × LBTerm)}, FCB T bs bs' → ∀ {i : Nat}
    {br : List BinderName × LBTerm}, bs[i]? = some br → ∃ b', bs'[i]? = some (br.1, b') ∧ FC T br.2 b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact hs.get h

theorem FCD.get : ∀ {ds ds' : List (@FixDef LBTerm)}, FCD T ds ds' → ∀ {i : Nat} {d : @FixDef LBTerm},
    ds[i]? = some d → ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ FC T d.body b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact hs.get h

theorem FCL.append : ∀ {as as' bs bs' : List LBTerm}, FCL T as as' → FCL T bs bs' →
    FCL T (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons ha hs, h => .cons ha (hs.append h)

theorem FCL.drop : ∀ {as as' : List LBTerm}, FCL T as as' → ∀ n, FCL T (as.drop n) (as'.drop n)
  | _, _, h, 0 => h
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons _ h, n + 1 => h.drop n

theorem FCL.reverse : ∀ {as as' : List LBTerm}, FCL T as as' → FCL T as.reverse as'.reverse
  | _, _, .nil => .nil
  | _, _, .cons ha h => by
    simp only [List.reverse_cons]; exact h.reverse.append (.cons ha .nil)

theorem FC.mkApps : ∀ {as as' : List LBTerm}, FCL T as as' → ∀ {f f' : LBTerm}, FC T f f' →
    FC T (mkApps f as) (mkApps f' as')
  | _, _, .nil, _, _, h => h
  | _, _, .cons ha hs, _, _, h => FC.mkApps hs (.app h ha)

/-! ## Closedness and closed substitution -/

mutual
theorem FC.closedn (hT : TabOK L' T) {t t' : LBTerm} : FC T t t' → ∀ k, closedn k t = true → closedn k t' = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .enc _ _, _, h => h
  | .const _, _, h => h
  | .prim _, _, h => h
  | .lambda hb _, k, h => by simp only [EraseProof.closedn] at h ⊢; exact hb.closedn hT _ h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨hb.closedn hT _ h.1, hc.closedn hT _ h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨hf.closedn hT _ h.1, ha.closedn hT _ h.2⟩
  | .construct has, k, h => by simp only [EraseProof.closedn] at h ⊢; exact has.closedn hT _ h
  | .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨hd.closedn hT _ h.1, hbs.closedn hT _ h.2⟩
  | .proj hd, k, h => by simp only [EraseProof.closedn] at h ⊢; exact hd.closedn hT _ h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢; rw [← hds.length]; exact hds.closedn hT _ h
  | .constF _ _, _, _ => rfl
  | .fixL hm hi, k, _ => closedn_mono _ 0 k (hT.mem _ _ hm _ _ _ hi).2.1 (Nat.zero_le k)
theorem FCL.closedn (hT : TabOK L' T) {as as' : List LBTerm} : FCL T as as' → ∀ k, closednL k as = true →
    closednL k as' = true
  | .nil, _, h => h
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢; exact ⟨ha.closedn hT _ h.1, has.closedn hT _ h.2⟩
theorem FCB.closedn (hT : TabOK L' T) {bs bs' : List (List BinderName × LBTerm)} : FCB T bs bs' → ∀ k,
    closednB k bs = true → closednB k bs' = true
  | .nil, _, h => h
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢; exact ⟨hb.closedn hT _ h.1, hbs.closedn hT _ h.2⟩
theorem FCD.closedn (hT : TabOK L' T) {ds ds' : List (@FixDef LBTerm)} : FCD T ds ds' → ∀ k,
    closednD k ds = true → closednD k ds' = true
  | .nil, _, h => h
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢; exact ⟨hb.closedn hT _ h.1, hds.closedn hT _ h.2⟩
end

mutual
/-- `FC` is closed under the closed substitution of related closed terms. -/
theorem FC.csubst (hT : TabOK L' T) {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : FC T u u') {t t' : LBTerm} :
    FC T t t' → ∀ k, FC T (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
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
  | .lambda hb hn, k => .lambda (FC.csubst hT hu hu' huu hb (k + 1)) hn
  | .letIn hb hc, k => .letIn (FC.csubst hT hu hu' huu hb k) (FC.csubst hT hu hu' huu hc (k + 1))
  | .app hf ha, k => .app (FC.csubst hT hu hu' huu hf k) (FC.csubst hT hu hu' huu ha k)
  | .construct has, k => .construct (has.csubst hT hu hu' huu k)
  | .case hd hbs, k => .case (FC.csubst hT hu hu' huu hd k) (hbs.csubst hT hu hu' huu k)
  | .proj hd, k => .proj (FC.csubst hT hu hu' huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]; rw [← hds.length]; exact .fix (hds.csubst hT hu hu' huu _)
  | .constF hm hi, k => by
    rw [csubst_closedn u _ 0 k (hT.closed _ _ hm _) (Nat.zero_le _)]
    exact .constF hm hi
  | .fixL hm hi, k => by
    rw [csubst_closedn u _ 0 k (hT.closed _ _ hm _) (Nat.zero_le _),
      csubst_closedn u' _ 0 k (hT.mem _ _ hm _ _ _ hi).2.1 (Nat.zero_le _)]
    exact .fixL hm hi
theorem FCL.csubst (hT : TabOK L' T) {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : FC T u u') {as as' : List LBTerm} :
    FCL T as as' → ∀ k, FCL T (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (FC.csubst hT hu hu' huu ha k) (has.csubst hT hu hu' huu k)
theorem FCB.csubst (hT : TabOK L' T) {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : FC T u u') {bs bs' : List (List BinderName × LBTerm)} :
    FCB T bs bs' → ∀ k, FCB T (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (FC.csubst hT hu hu' huu hb _) (hbs.csubst hT hu hu' huu k)
theorem FCD.csubst (hT : TabOK L' T) {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : FC T u u') {ds ds' : List (@FixDef LBTerm)} :
    FCD T ds ds' → ∀ k, FCD T (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (FC.csubst hT hu hu' huu hb k) (hds.csubst hT hu hu' huu k)
end

theorem FC.substl (hT : TabOK L' T) : ∀ {us us' : List LBTerm}, FCL T us us' →
    (∀ u ∈ us, EraseProof.closedn 0 u = true) → ∀ {t t' : LBTerm}, FC T t t' →
    FC T (EraseProof.substl us t) (EraseProof.substl us' t')
  | _, _, .nil, _, _, _, h => h
  | _, _, .cons hu hus, hc, _, _, h =>
    have hc0 := hc _ List.mem_cons_self
    FC.substl hT hus (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      (FC.csubst hT hc0 (hu.closedn hT 0 hc0) hu h 0)

/-! ## Inversions -/

theorem fc_box_inv {x : LBTerm} (h : FC T .box x) : x = .box := by cases h; rfl

theorem fc_prim_inv {p : PrimVal} {x : LBTerm} (h : FC T (.prim p) x) : x = .prim p := by cases h; rfl

/-- A fixpoint is related to a fixpoint, or it is in the table. -/
theorem fc_fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm} (h : FC T (.fix ds i) x) :
    (∃ ds', x = .fix ds' i ∧ FCD T ds ds') ∨
      ∃ cs c b', (ds, cs) ∈ T ∧ cs[i]? = some (c, b') ∧ (x = .const c ∨ x = b') := by
  cases h with
  | fix hd => exact .inl ⟨_, rfl, hd⟩
  | constF hm hi => exact .inr ⟨_, _, _, hm, hi, .inl rfl⟩
  | fixL hm hi => exact .inr ⟨_, _, _, hm, hi, .inr rfl⟩

theorem fc_mkApps_inv {h : LBTerm} : ∀ (as : List LBTerm) {x : LBTerm}, FC T (mkApps h as) x →
    ∃ h' as', x = mkApps h' as' ∧ FC T h h' ∧ FCL T as as' := by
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

theorem fc_ctorApps_inv {i : InductiveId} {c : Nat} {as : List LBTerm} {x : LBTerm}
    (h : FC T (mkApps (.construct i c []) as) x) :
    ∃ as', x = mkApps (.construct i c []) as' ∧ FCL T as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := fc_mkApps_inv as h
  cases hh with | construct hl => cases hl; exact ⟨as', rfl, hs⟩

theorem fc_constApps_inv {c : Kername} {as : List LBTerm} {x : LBTerm}
    (h : FC T (mkApps (.const c) as) x) : ∃ as', x = mkApps (.const c) as' ∧ FCL T as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := fc_mkApps_inv as h
  cases hh with | const => exact ⟨as', rfl, hs⟩

/-! ## Realized values and arguments -/

theorem FCL.refl_of : ∀ {xs : List LBTerm}, (∀ x ∈ xs, FC T x x) → FCL T xs xs
  | [], _ => .nil
  | x :: _, h => .cons (h x (by simp)) (FCL.refl_of fun y hy => h y (by simp [hy]))

theorem rval_fc {I : InductiveId → Bool} {t : LBTerm} (h : RVal I t) : FC T t t := by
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
  | ctor _ _ ih => exact FC.mkApps (FCL.refl_of ih) (.construct .nil)

theorem FCL.eq_of : ∀ {xs xs' : List LBTerm}, FCL T xs xs' → (∀ x ∈ xs, ∀ x', FC T x x' → x' = x) → xs' = xs
  | _, _, .nil, _ => rfl
  | _, _, .cons ha h, hx => by
    rw [hx _ (by simp) _ ha, h.eq_of fun y hy => hx y (by simp [hy])]

/-- **`FC` relates an argument only to itself.** -/
theorem rarg_fc_eq {I : InductiveId → Bool} {w : LBTerm} (h : RArg I w) :
    ∀ {w' : LBTerm}, FC T w w' → w' = w := by
  induction h with
  | dec hx =>
    intro w' hw
    rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, he⟩
    · exact fc_prim_inv hw
    · cases hw with
      | lambda _ hl => rw [encLit_isLimbs (by rw [he]; simp)] at hl; cases hl
      | enc _ _ => rfl
  | box => exact fc_box_inv
  | prim p => exact fc_prim_inv
  | ctor _ _ ih =>
    intro w' hw
    obtain ⟨as', rfl, hl⟩ := fc_ctorApps_inv hw
    rw [hl.eq_of ih]

/-! ## Unfolding -/

/-- A block that stays: the members of related blocks are related. -/
theorem cunfoldFix_fc (hT : TabOK L' T) {ds ds' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : FCD T ds ds') (hc : closednD (0 + ds.length) ds = true)
    (h : cunfoldFix ds idx = some (n, fn)) : ∃ fn', cunfoldFix ds' idx = some (n, fn') ∧ FC T fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d, hdi, rfl, rfl⟩ := h
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  refine ⟨EraseProof.substl (fixSubst ds') b', by simp [cunfoldFix, hb'], FC.substl hT ?_ ?_ hs⟩
  · simp only [fixSubst, ← hd.length]
    generalize (List.range ds.length).reverse = l
    induction l with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (.fix hd) ih
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc

/-! ## The environments -/

/-- Related constant bodies, the same inductives, the same axioms, and the table. -/
structure EnvFC (T : FTab) (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ FC T b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i
  ax : AxSame lenv lenv'
  tab : TabOK lenv' T

variable {lenv lenv' : GlobalDeclarations}

theorem EnvFC.ctor (hE : EnvFC T lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = lookupCtor lenv i c := by simp only [lookupCtor, hE.ind i]

theorem EnvFC.ctorParams (hE : EnvFC T lenv lenv') (i : InductiveId) (c : Nat) :
    ctorIsPropParsDecl lenv' i c = ctorIsPropParsDecl lenv i c := by
  simp only [ctorIsPropParsDecl, hE.ctor i c]

theorem EnvFC.indParams (hE : EnvFC T lenv lenv') (i : InductiveId) :
    indIsPropAndPars lenv' i = indIsPropAndPars lenv i := by simp only [indIsPropAndPars, hE.ind i]

/-! ## The check of the relation -/

/-- The two rules of the table: `t'` is the constant of the member `i` of `ds`, or its body. -/
def fcTab (T : FTab) (ds : List (@FixDef LBTerm)) (i : Nat) (t' : LBTerm) : Bool :=
  T.any fun e => tEqD e.1 ds && match e.2[i]? with
    | some (c, b') => tEq (.const c) t' || tEq b' t'
    | none => false

mutual
/-- A check of `FC T`. -/
def fcB (T : FTab) : LBTerm → LBTerm → Bool
  | .box, t' => tEq .box t'
  | .bvar n, t' => tEq (.bvar n) t'
  | .fvar x, t' => tEq (.fvar x) t'
  | .const c, t' => tEq (.const c) t'
  | .prim p, t' => tEq (.prim p) t'
  | .lambda na b, .lambda na' b' => decide (na = na') &&
      ((!isLimbs na && fcB T b b') ||
        ((encLit? (.lambda na b)).isSome && closedn 0 (.lambda na b) && tEq b b'))
  | .letIn na b c, .letIn na' b' c' => decide (na = na') && fcB T b b' && fcB T c c'
  | .app f a, .app f' a' => fcB T f f' && fcB T a a'
  | .construct i c as, .construct i' c' as' => decide (i = i') && decide (c = c') && fcBL T as as'
  | .case ip d bs, .case ip' d' bs' => decide (ip = ip') && fcB T d d' && fcBB T bs bs'
  | .proj p d, .proj p' d' => decide (p = p') && fcB T d d'
  | .fix ds i, .fix ds' j => (decide (i = j) && fcBD T ds ds') || fcTab T ds i (.fix ds' j)
  | .fix ds i, t' => fcTab T ds i t'
  | _, _ => false
/-- `fcB` on argument lists. -/
def fcBL (T : FTab) : List LBTerm → List LBTerm → Bool
  | [], [] => true
  | a :: as, a' :: as' => fcB T a a' && fcBL T as as'
  | _, _ => false
/-- `fcB` on case branches. -/
def fcBB (T : FTab) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Bool
  | [], [] => true
  | (ns, b) :: bs, (ns', b') :: bs' => decide (ns = ns') && fcB T b b' && fcBB T bs bs'
  | _, _ => false
/-- `fcB` on fixpoint bodies. -/
def fcBD (T : FTab) : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Bool
  | [], [] => true
  | ⟨nm, b, r⟩ :: ds, ⟨nm', b', r'⟩ :: ds' =>
    decide (nm = nm') && fcB T b b' && decide (r = r') && fcBD T ds ds'
  | _, _ => false
end

theorem fcTab_sound {ds : List (@FixDef LBTerm)} {i : Nat} {t' : LBTerm} (h : fcTab T ds i t' = true) :
    FC T (.fix ds i) t' := by
  simp only [fcTab, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨e, cs⟩, hm, he, h⟩ := h
  obtain rfl := tEqD_sound _ _ he
  simp only at h
  split at h
  · rename_i c b' hi
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [← tEq_sound _ _ h]; exact .constF hm hi
    · rw [← tEq_sound _ _ h]; exact .fixL hm hi
  · cases h

mutual
theorem fcB_sound : ∀ (t t' : LBTerm), fcB T t t' = true → FC T t t'
  | .box, t', h => by simp only [fcB] at h; rw [← tEq_sound _ _ h]; exact .box
  | .bvar n, t', h => by simp only [fcB] at h; rw [← tEq_sound _ _ h]; exact .bvar n
  | .fvar x, t', h => by simp only [fcB] at h; rw [← tEq_sound _ _ h]; exact .fvar x
  | .const c, t', h => by simp only [fcB] at h; rw [← tEq_sound _ _ h]; exact .const c
  | .prim p, t', h => by simp only [fcB] at h; rw [← tEq_sound _ _ h]; exact .prim p
  | .lambda na b, t', h => by
    cases t' <;> simp only [fcB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Option.isSome_iff_ne_none, reduceCtorEq] at h
    obtain ⟨rfl, ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩⟩ := h
    · exact .lambda (fcB_sound _ _ h2) h1
    · rw [← tEq_sound _ _ h3]; exact .enc h1 h2
  | .letIn na b c, t', h => by
    cases t' <;> simp only [fcB, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact .letIn (fcB_sound _ _ h1) (fcB_sound _ _ h2)
  | .app f a, t', h => by
    cases t' <;> simp only [fcB, Bool.and_eq_true, reduceCtorEq] at h
    exact .app (fcB_sound _ _ h.1) (fcB_sound _ _ h.2)
  | .construct i c as, t', h => by
    cases t' <;> simp only [fcB, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨⟨rfl, rfl⟩, h1⟩ := h
    exact .construct (fcBL_sound _ _ h1)
  | .case ip d bs, t', h => by
    cases t' <;> simp only [fcB, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact .case (fcB_sound _ _ h1) (fcBB_sound _ _ h2)
  | .proj p d, t', h => by
    cases t' <;> simp only [fcB, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨rfl, h1⟩ := h
    exact .proj (fcB_sound _ _ h1)
  | .fix ds i, t', h => by
    cases t' with
    | fix ds' j =>
      simp only [fcB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨rfl, h1⟩ | h
      · exact .fix (fcBD_sound _ _ h1)
      · exact fcTab_sound h
    | _ => simp only [fcB] at h; exact fcTab_sound h
theorem fcBL_sound : ∀ (as as' : List LBTerm), fcBL T as as' = true → FCL T as as'
  | [], as', h => by cases as' <;> simp only [fcBL, reduceCtorEq] at h; exact .nil
  | a :: as, as', h => by
    cases as' <;> simp only [fcBL, Bool.and_eq_true, reduceCtorEq] at h
    exact .cons (fcB_sound _ _ h.1) (fcBL_sound _ _ h.2)
theorem fcBB_sound : ∀ (bs bs' : List (List BinderName × LBTerm)), fcBB T bs bs' = true → FCB T bs bs'
  | [], bs', h => by cases bs' <;> simp only [fcBB, reduceCtorEq] at h; exact .nil
  | (ns, b) :: bs, bs', h => by
    rcases bs' with _ | ⟨⟨ns', b'⟩, bs'⟩ <;>
      simp only [fcBB, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact .cons (fcB_sound _ _ h1) (fcBB_sound _ _ h2)
theorem fcBD_sound : ∀ (ds ds' : List (@FixDef LBTerm)), fcBD T ds ds' = true → FCD T ds ds'
  | [], ds', h => by cases ds' <;> simp only [fcBD, reduceCtorEq] at h; exact .nil
  | ⟨nm, b, r⟩ :: ds, ds', h => by
    rcases ds' with _ | ⟨⟨nm', b', r'⟩, ds'⟩ <;>
      simp only [fcBD, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨⟨⟨rfl, h1⟩, rfl⟩, h2⟩ := h
    exact .cons (fcB_sound _ _ h1) (fcBD_sound _ _ h2)
end

/-! ## The check of the table and of the environment -/

/-- The check of one member: `c` is bound to `b'` in `L'`, and `b'` is a closed λ related to the unfolded member. -/
def memB (L' : GlobalDeclarations) (T : FTab) (ds : List (@FixDef LBTerm)) (i : Nat) (c : Kername)
    (b' : LBTerm) : Bool :=
  (match lookupConst L' c with
    | some ⟨some b''⟩ => tEq b'' b'
    | _ => false) && closedn 0 b' &&
  match cunfoldFix ds i, b' with
  | some (0, .lambda na b₁), .lambda na' b₁' => decide (na = na') && !isLimbs na && fcB T b₁ b₁'
  | _, _ => false

/-- The check of `TabOK`. -/
def tabB (L' : GlobalDeclarations) (T : FTab) : Bool :=
  T.all fun e => closedn 0 (.fix e.1 0) && (List.range e.2.length).all fun i => match e.2[i]? with
    | some (c, b') => memB L' T e.1 i c b'
    | none => true

theorem memB_sound {ds : List (@FixDef LBTerm)} {i : Nat} {c : Kername} {b' : LBTerm}
    (h : memB L' T ds i c b' = true) : lookupConst L' c = some ⟨some b'⟩ ∧ closedn 0 b' = true ∧
      ∃ na b₁ b₁', cunfoldFix ds i = some (0, .lambda na b₁) ∧ b' = .lambda na b₁' ∧ isLimbs na = false ∧
        FC T b₁ b₁' := by
  simp only [memB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h2, ?_⟩
  · split at h1
    · rename_i e; rw [e, tEq_sound _ _ h1]
    · cases h1
  · split at h3
    · rename_i na b₁ na' b₁' e
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h3
      obtain ⟨⟨rfl, h4⟩, h5⟩ := h3
      exact ⟨_, _, _, e, rfl, h4, fcB_sound _ _ h5⟩
    · cases h3

theorem tabB_sound (h : tabB L' T = true) : TabOK L' T := by
  simp only [tabB, List.all_eq_true, Bool.and_eq_true, List.mem_range] at h
  refine ⟨fun ds cs hm i => ?_, fun ds cs hm i c b' hi => ?_⟩
  · have := (h _ hm).1
    simpa only [closedn] using this
  · have := (h _ hm).2 i (List.getElem?_eq_some_iff.mp hi).1
    simp only [hi] at this
    exact memB_sound this

/-- The new constants. -/
def fcNews (news : List (Kername × LBTerm)) : GlobalDeclarations :=
  news.map fun c => (c.1, .constantDecl ⟨some c.2⟩)

/-- A constant with a new body. -/
def fcDecl (g : Kername → LBTerm → LBTerm) : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl ⟨some b⟩) => (kn, .constantDecl ⟨some (g kn b)⟩)
  | d => d

/-- The environment of the result: the new constants, then the old declarations with new bodies. -/
def fcEnv (news : List (Kername × LBTerm)) (g : Kername → LBTerm → LBTerm) (L : GlobalDeclarations) :
    GlobalDeclarations := fcNews news ++ L.map (fcDecl g)

theorem fcDecl_fst (g : Kername → LBTerm → LBTerm) : ∀ d : Kername × GlobalDecl, (fcDecl g d).1 = d.1
  | (_, .inductiveDecl _) => rfl
  | (_, .constantDecl ⟨none⟩) => rfl
  | (_, .constantDecl ⟨some _⟩) => rfl

theorem find?_fcDecl (g : Kername → LBTerm → LBTerm) (k : Kername) : ∀ (L : GlobalDeclarations),
    (L.map (fcDecl g)).find? (·.1 == k) = (L.find? (·.1 == k)).map (fcDecl g)
  | [] => rfl
  | (kn, d) :: L => by
    have e : (fcDecl g (kn, d)).1 = kn := fcDecl_fst g _
    simp only [List.map_cons, List.find?_cons, e]
    split
    · rfl
    · exact find?_fcDecl g k L

/-- A lookup in the result: a new constant, whose name the program does not have, or the old declaration. -/
theorem find?_fcEnv {news : List (Kername × LBTerm)} (g : Kername → LBTerm → LBTerm) {L : GlobalDeclarations}
    (hn : ∀ c ∈ news, (L.find? (·.1 == c.1)).isNone = true) (k : Kername) :
    (L.find? (·.1 == k) = none ∧ ∃ x : Kername × LBTerm,
        (fcEnv news g L).find? (·.1 == k) = some (x.1, .constantDecl ⟨some x.2⟩)) ∨
      (fcEnv news g L).find? (·.1 == k) = (L.find? (·.1 == k)).map (fcDecl g) := by
  simp only [fcEnv, List.find?_append, find?_fcDecl]
  cases e : (fcNews news).find? (·.1 == k) with
  | none => right; simp
  | some d =>
    left
    have hm := List.mem_of_find?_eq_some e
    have hk := List.find?_some e
    simp only [fcNews, List.mem_map] at hm
    obtain ⟨c, hc, rfl⟩ := hm
    simp only at hk
    have hk' : c.1 = k := InstSpec.kn_beq_iff.mp hk
    refine ⟨?_, c, by simp⟩
    rw [← hk']
    exact Option.isNone_iff_eq_none.mp (hn c hc)

/-- The check of the environment: new names, and related bodies. -/
def envB (T : FTab) (news : List (Kername × LBTerm)) (g : Kername → LBTerm → LBTerm)
    (L : GlobalDeclarations) : Bool :=
  (news.all fun c => (L.find? (·.1 == c.1)).isNone) &&
    (L.all fun d => match d.2 with
      | .constantDecl ⟨some b⟩ => fcB T b (g d.1 b)
      | _ => true) && tabB (fcEnv news g L) T

theorem envB_sound {news : List (Kername × LBTerm)} {g : Kername → LBTerm → LBTerm} {L : GlobalDeclarations}
    (h : envB T news g L = true) : EnvFC T L (fcEnv news g L) := by
  simp only [envB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hf := find?_fcEnv g h1
  refine ⟨fun c cb b hl hb => ?_, fun i => ?_, fun c => ?_, tabB_sound h3⟩
  · unfold lookupConst at hl ⊢
    rcases hf c with ⟨e, -⟩ | e
    · rw [e] at hl; cases hl
    · rw [e]
      revert hl
      cases e' : L.find? (·.1 == c) with
      | none => intro h; cases h
      | some d =>
        have hm := h2 _ (List.mem_of_find?_eq_some e')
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
          exact ⟨_, _, rfl, rfl, fcB_sound _ _ hm⟩
  · unfold lookupInd
    rcases hf i.mutualBlockName with ⟨e, x, e'⟩ | e
    · rw [e, e']
    · rw [e]
      cases L.find? (·.1 == i.mutualBlockName) with
      | none => rfl
      | some d =>
        obtain ⟨kn, d⟩ := d
        cases d with
        | inductiveDecl _ => rfl
        | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl
  · unfold lookupConst
    rcases hf c with ⟨e, x, e'⟩ | e
    · rw [e, e']; rfl
    · rw [e]
      cases L.find? (·.1 == c) with
      | none => rfl
      | some d =>
        obtain ⟨kn, d⟩ := d
        cases d with
        | inductiveDecl _ => rfl
        | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

/-! ## The pass -/

/-- The registered blocks, with the names of the constants of their members, in the order of registration, and the number
of new names. -/
structure FReg where
  next : Nat := 0
  blocks : Array (List (@FixDef LBTerm) × List Kername) := #[]

/-- The new names. `fcCheck` tests that the program does not have them. -/
def fxName (i : Nat) : Kername := { mp := .MPfile [], id := s!"_fx{i}" }

/-- **The condition**: a closed block of λs with principal arguments 0. Such a block is a value and so is the body of
its constant, so a reference to the constant repeats no evaluation. -/
def fcOK (ds : List (@FixDef LBTerm)) : Bool :=
  closedn 0 (.fix ds 0) && ds.all fun d => d.principalArgIdx == 0 && match d.body with
    | .lambda na _ => !isLimbs na
    | _ => false

/-- The names of the block `ds`; a new block is registered. `own` is a member that has a name already. -/
def fcReg (own : Option (Nat × Kername)) (ds : List (@FixDef LBTerm)) : StateM FReg (List Kername) := fun s =>
  match s.blocks.find? fun e => tEqD e.1 ds with
  | some e => (e.2, s)
  | none =>
    let cs := (List.range ds.length).map fun j => match own with
      | some (i, c) => if j == i then c else fxName (s.next + j)
      | none => fxName (s.next + j)
    (cs, ⟨s.next + ds.length, s.blocks.push (ds, cs)⟩)

mutual
/-- The constants in the place of the blocks that satisfy `fcOK`. -/
def fcT : LBTerm → StateM FReg LBTerm
  | .box => pure .box
  | .bvar n => pure (.bvar n)
  | .fvar x => pure (.fvar x)
  | .const c => pure (.const c)
  | .prim p => pure (.prim p)
  | .lambda na b => if isLimbs na then pure (.lambda na b) else do return .lambda na (← fcT b)
  | .letIn na b c => do return .letIn na (← fcT b) (← fcT c)
  | .app f a => do return .app (← fcT f) (← fcT a)
  | .construct i c as => do return .construct i c (← fcTL as)
  | .case ip d bs => do return .case ip (← fcT d) (← fcTB bs)
  | .proj p d => do return .proj p (← fcT d)
  | .fix ds i =>
    if fcOK ds then do
      match (← fcReg none ds)[i]? with
      | some c => return .const c
      | none => return .fix ds i
    else do return .fix (← fcTD ds) i
/-- `fcT` on argument lists. -/
def fcTL : List LBTerm → StateM FReg (List LBTerm)
  | [] => pure []
  | a :: as => do return (← fcT a) :: (← fcTL as)
/-- `fcT` on case branches. -/
def fcTB : List (List BinderName × LBTerm) → StateM FReg (List (List BinderName × LBTerm))
  | [] => pure []
  | (ns, b) :: bs => do return (ns, ← fcT b) :: (← fcTB bs)
/-- `fcT` on fixpoint bodies. -/
def fcTD : List (@FixDef LBTerm) → StateM FReg (List (@FixDef LBTerm))
  | [] => pure []
  | ⟨nm, b, r⟩ :: ds => do return ⟨nm, ← fcT b, r⟩ :: (← fcTD ds)
end

/-- The bodies of the constants of the registered blocks from the number `k` on. They can register more blocks. -/
def fcLoop : Nat → Nat → FTab → StateM FReg FTab
  | 0, _, T => pure T
  | fuel + 1, k, T => do
    match (← get).blocks[k]? with
    | none => return T
    | some (ds, cs) =>
      let bs ← cs.zipIdx.mapM fun (c, i) => do match cunfoldFix ds i with
        | some (_, b) => return (c, ← fcT b)
        | none => return (c, .box)
      fcLoop fuel (k + 1) ((ds, bs) :: T)

/-- The result of the pass before the check: the table, the new constants, the new bodies, the main term. -/
def fcGen (p : GlobalDeclarations × LBTerm) :
    FTab × List (Kername × LBTerm) × (Kername → LBTerm → LBTerm) × LBTerm :=
  let m : StateM FReg (FTab × List (Kername × LBTerm) × LBTerm) := do
    -- a constant whose body is a block is a member of the block
    for d in p.1 do
      match d.2 with
      | .constantDecl ⟨some (.fix ds i)⟩ => if fcOK ds then discard (fcReg (some (i, d.1)) ds)
      | _ => pure ()
    let bs ← p.1.filterMapM fun d => do match d.2 with
      | .constantDecl ⟨some (.fix ds i)⟩ =>
        if fcOK ds then return none else return some (d.1, ← fcT (.fix ds i))
      | .constantDecl ⟨some b⟩ => return some (d.1, ← fcT b)
      | _ => return none
    let t ← fcT p.2
    let T ← fcLoop 10000 0 []
    return (T, bs, t)
  let (T, bs, t) := (m.run {}).1
  let news := (T.flatMap (·.2)).filter fun c => (p.1.find? (·.1 == c.1)).isNone
  let g (c : Kername) (b : LBTerm) : LBTerm := match b with
    | .fix ds i => if fcOK ds then match T.find? fun e => tEqD e.1 ds with
        | some e => match e.2[i]? with
          | some (_, b') => b'
          | none => b
        | none => b
      else ((bs.find? (·.1 == c)).map (·.2)).getD b
    | _ => ((bs.find? (·.1 == c)).map (·.2)).getD b
  (T, news, g, t)

/-- The check of the result `r` for the program `p`: `p` is closed with closed bodies, and the result is related to it. -/
def fcCheck (p : GlobalDeclarations × LBTerm)
    (r : FTab × List (Kername × LBTerm) × (Kername → LBTerm → LBTerm) × LBTerm) : Bool :=
  shrinkCheck p && envB r.1 r.2.1 r.2.2.1 p.1 && fcB r.1 p.2 r.2.2.2

/-- **The closed fixpoints of a program as recursive constants**, if the check accepts the result. -/
def fcProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let r := fcGen p
  if fcCheck p r then (fcEnv r.2.1 r.2.2.1 p.1, r.2.2.2) else p

/-- `fcProg` returns its argument or a related program, and then its argument is closed with closed bodies. -/
theorem fcProg_spec (p : GlobalDeclarations × LBTerm) : fcProg p = p ∨
    ∃ T, shrinkCheck p = true ∧ EnvFC T p.1 (fcProg p).1 ∧ FC T p.2 (fcProg p).2 := by
  simp only [fcProg]
  split
  · rename_i h
    simp only [fcCheck, Bool.and_eq_true] at h
    exact .inr ⟨_, h.1.1, envB_sound h.1.2, fcB_sound _ _ h.2⟩
  · exact .inl rfl

end Middle.Div
