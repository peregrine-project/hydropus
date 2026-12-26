import NaturalModel.EraseSim2.LogRel
import NaturalModel.AsmModel

open Metalean.OldSet

/-!
# A typed step-indexed relation between the pipeline's λ□ terms and the erasure of Metalean terms

The relation `VRel` is untyped: `VF.box` relates a left `□` to every right value, and its λ
clause quantifies over all `VRel`-related arguments. Consequently the condition on the left major
premise of an eliminator (no `□` where the right value is a constructor of a non-propositional
inductive) cannot be derived from `VRel` for λ-bound majors.

The relation here is indexed by an *erasure skeleton* `TyC` of the type:

* `TyC.er`: propositions, types, universes and type formers (the erasable codes);
* `TyC.ind I ps`: a non-propositional inductive `I` at parameter skeletons `ps`;
* `TyC.pi A B`: a non-dependent function skeleton.

A typing environment `T : TEnv` gives the field skeletons of each constructor (`T.sig`) and a
predicate `T.rz A w` on right values, the realizability of the denotation at `A` (for the
assembly model: `∃ x, (⟦A⟧).rel x w`, see `TEnv.ofAsm`). The clauses (`VT`):

* `er`: left `□`, right any closed value realizing `A`;
* `ctor`: both sides are constructor spines of the same constructor of `I`, the parameters
  closed values with one side `□`, the fields related at the field skeletons; a left `□` is
  excluded;
* `pi`: closed values, and the applications to arguments related at the domain are related at
  the codomain at every smaller index. The clause is applicative: on the left it is the
  evaluation of `.app v va`, on the right the continuation `AppK w wa r i` of the application
  rule that fires (β, fixpoint unfolding, `□`, constructor or congruence). It covers λs,
  fixpoints and partial applications on both sides without a syntactic case for each.

Every clause requires `T.rz A w`, so `VRT k A v w → T.rz A w` (`vrt_rz`): the right component of
the relation is the realizability relation.
-/

namespace NaturalModel.EraseSim4

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real

/-- Erasure skeletons of types. -/
inductive TyC where
  /-- Propositions, types, universes, type formers: erased to `□` by the pipeline. -/
  | er
  /-- A non-propositional inductive at parameter skeletons. -/
  | ind (I : InductiveId) (ps : List TyC)
  /-- Functions. -/
  | pi (A B : TyC)

/-- The typing environment of the relation: constructor field skeletons and the realizability
predicate on right values. -/
structure TEnv where
  /-- `sig I ps c`: the skeletons of the fields (after the parameters) of constructor `c`. -/
  sig : InductiveId → List TyC → Nat → Option (List TyC)
  /-- The right values that realize the denotation at a skeleton. -/
  rz : TyC → LBTerm → Prop

/-- A parameter position: closed values, one of which is `□` (the pipeline or `er` erases it). -/
def PRel (fl : WcbvFlags) (lenv : GlobalDeclarations) (a b : LBTerm) : Prop :=
  closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧ LBEval fl lenv b b ∧
    (a = .box ∨ b = .box)

/-- The right continuation of an application whose function and argument are already evaluated
to `w` and `wa`: the rule-specific remainder of `LBEvalN (.app f a) r` (one per application rule),
with its step count. `appK_inv` and `lbevalN_of_appK` decompose and recompose. -/
inductive AppK (fl : WcbvFlags) (lenv : GlobalDeclarations) : LBTerm → LBTerm → LBTerm → Nat → Prop
  | box {wa : LBTerm} : AppK fl lenv .box wa .box 0
  | beta {na : BinderName} {b wa r : LBTerm} {n : Nat} : LBEvalN fl lenv (csubst wa 0 b) r n →
      AppK fl lenv (.lambda na b) wa r n
  | fix {mfix : List (@FixDef LBTerm)} {idx : Nat} {argsv : List LBTerm} {fn wa r : LBTerm} {n : Nat} :
      fl.with_guarded_fix = true → cunfoldFix mfix idx = some (argsv.length, fn) →
      LBEvalN fl lenv (.app (mkApps fn argsv) wa) r n →
      AppK fl lenv (mkApps (.fix mfix idx) argsv) wa r n
  | fixValue {mfix : List (@FixDef LBTerm)} {idx narg : Nat} {argsv : List LBTerm} {fn wa : LBTerm} :
      fl.with_guarded_fix = true → cunfoldFix mfix idx = some (narg, fn) → argsv.length < narg →
      AppK fl lenv (mkApps (.fix mfix idx) argsv) wa (.app (mkApps (.fix mfix idx) argsv) wa) 0
  | fix' {mfix : List (@FixDef LBTerm)} {idx narg : Nat} {fn wa r : LBTerm} {n : Nat} :
      fl.with_guarded_fix = false → cunfoldFix mfix idx = some (narg, fn) →
      LBEvalN fl lenv (.app fn wa) r n → AppK fl lenv (.fix mfix idx) wa r n
  | construct {ind : InductiveId} {c : Nat} {mdecl : MutualInductiveBody}
      {idecl : OneInductiveBody} {cdecl : ConstructorBody} {args : List LBTerm} {wa : LBTerm} :
      fl.with_constructor_as_block = false → lookupCtor lenv ind c = some (mdecl, idecl, cdecl) →
      args.length < mdecl.npars + cdecl.nargs →
      AppK fl lenv (mkApps (.construct ind c List.nil) args) wa (.app (mkApps (.construct ind c List.nil) args) wa) 0
  | appCong {w wa : LBTerm} :
      (isLambdaT w || (if fl.with_guarded_fix then isFixApp w else isFixT w) || isBoxT w ||
        isConstructApp w || isPrimApp w) = false → AppK fl lenv w wa (.app w wa) 0

section Def
variable (fl : WcbvFlags) (lenv : GlobalDeclarations) (T : TEnv)

/-- Closed values on both sides. -/
def CV (a b : LBTerm) : Prop :=
  closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧ LBEval fl lenv b b

/-- One unfolding of the typed value relation at index `k`, given the relation `L` at smaller
indices. -/
inductive VT (L : Nat → TyC → LBTerm → LBTerm → Prop) (k : Nat) : TyC → LBTerm → LBTerm → Prop
  | er {w : LBTerm} : closedn 0 w = true → LBEval fl lenv w w → T.rz .er w → VT L k .er .box w
  | ctor {I : InductiveId} {ps : List TyC} {c : Nat} {fts : List TyC}
      {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody}
      {pl pr ls rs : List LBTerm} :
      T.sig I ps c = some fts → lookupCtor lenv I c = some (mdecl, idecl, cdecl) →
      fts.length = cdecl.nargs → pl.length = mdecl.npars → List.Forall₂ (PRel fl lenv) pl pr →
      ls.length = fts.length → rs.length = fts.length →
      (∀ (i : Nat) (l r : LBTerm), ls[i]? = some l → rs[i]? = some r → CV fl lenv l r) →
      (∀ (i : Nat) (A : TyC) (l r : LBTerm), fts[i]? = some A → ls[i]? = some l → rs[i]? = some r →
        VT L k A l r) →
      T.rz (.ind I ps) (mkApps (.construct I c List.nil) (pr ++ rs)) →
      VT L k (.ind I ps) (mkApps (.construct I c List.nil) (pl ++ ls))
        (mkApps (.construct I c List.nil) (pr ++ rs))
  | pi {A B : TyC} {v w : LBTerm} : CV fl lenv v w → T.rz (.pi A B) w →
      (∀ j, j < k → ∀ va wa, CV fl lenv va wa → L j A va wa →
        ∀ i, i ≤ j → ∀ r, AppK fl lenv w wa r i →
          ∃ u, LBEval fl lenv (.app v va) u ∧ L (j - i) B u r) →
      VT L k (.pi A B) v w

/-- The typed step-indexed value relation. -/
def VRT (k : Nat) (A : TyC) (v w : LBTerm) : Prop :=
  VT fl lenv T (fun j A v w => if _h : j < k then VRT j A v w else False) k A v w
termination_by k

/-- The typed term relation at index `k` (closed terms). -/
def CRT (k : Nat) (A : TyC) (a b : LBTerm) : Prop :=
  ∀ i, i ≤ k → ∀ w, LBEvalN fl lenv b w i → ∃ v, LBEval fl lenv a v ∧ VRT fl lenv T (k - i) A v w

end Def

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

theorem vrt_eq (k : Nat) (A : TyC) (v w : LBTerm) :
    VRT fl lenv T k A v w =
      VT fl lenv T (fun j A v w => if _h : j < k then VRT fl lenv T j A v w else False) k A v w := by
  rw [VRT]

/-! ## The right component is realizability -/

theorem vt_rz {L : Nat → TyC → LBTerm → LBTerm → Prop} {k : Nat} {A : TyC} {v w : LBTerm}
    (h : VT fl lenv T L k A v w) : T.rz A w := by
  cases h with
  | er _ _ h => exact h
  | ctor _ _ _ _ _ _ _ _ _ h => exact h
  | pi _ h _ => exact h

theorem vrt_rz {k : Nat} {A : TyC} {v w : LBTerm} (h : VRT fl lenv T k A v w) : T.rz A w := by
  rw [vrt_eq] at h; exact vt_rz h

theorem crt_rz {k : Nat} {A : TyC} {a b w : LBTerm} {i : Nat} (h : CRT fl lenv T k A a b)
    (hi : i ≤ k) (hb : LBEvalN fl lenv b w i) : T.rz A w := by
  obtain ⟨_, _, h⟩ := h i hi w hb; exact vrt_rz h

/-! ## Monotonicity -/

theorem vt_mono {k : Nat} {A : TyC} {v w : LBTerm}
    (h : VT fl lenv T (fun j A v w => if _h : j < k then VRT fl lenv T j A v w else False) k A v w) :
    ∀ k', k' ≤ k →
      VT fl lenv T (fun j A v w => if _h : j < k' then VRT fl lenv T j A v w else False) k' A v w := by
  induction h with
  | er h₁ h₂ h₃ => intro k' _; exact .er h₁ h₂ h₃
  | ctor h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ _ h₉ ih =>
    intro k' hk
    exact .ctor h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (fun i A l r hA hl hr => ih i A l r hA hl hr k' hk) h₉
  | pi hcv hrz H =>
    intro k' hk
    refine .pi hcv hrz fun j hj va wa hva hL i hi r hr => ?_
    obtain ⟨u, hu, hr'⟩ := H j (by omega) va wa hva
      (dite_lt_iff.mpr ⟨by omega, (dite_lt_iff.mp hL).2⟩) i hi r hr
    exact ⟨u, hu, dite_lt_iff.mpr ⟨by omega, (dite_lt_iff.mp hr').2⟩⟩

theorem vrt_mono {k k' : Nat} {A : TyC} {v w : LBTerm} (h : VRT fl lenv T k A v w) (hk : k' ≤ k) :
    VRT fl lenv T k' A v w := by
  rw [vrt_eq] at h ⊢; exact vt_mono h k' hk

theorem crt_mono {k k' : Nat} {A : TyC} {a b : LBTerm} (h : CRT fl lenv T k A a b) (hk : k' ≤ k) :
    CRT fl lenv T k' A a b := by
  intro i hi w hw
  obtain ⟨v, hv, hr⟩ := h i (by omega) w hw
  exact ⟨v, hv, vrt_mono hr (by omega)⟩

/-! ## Application: decomposition of the right evaluation -/

theorem appK_inv {f a r : LBTerm} {i : Nat} (h : LBEvalN fl lenv (.app f a) r i) :
    ∃ w wa n₁ n₂ n, LBEvalN fl lenv f w n₁ ∧ LBEvalN fl lenv a wa n₂ ∧ AppK fl lenv w wa r n ∧
      i = n₁ + n₂ + n + 1 := by
  cases h with
  | box h₁ h₂ => exact ⟨_, _, _, _, 0, h₁, h₂, .box, rfl⟩
  | beta h₁ h₂ h₃ => exact ⟨_, _, _, _, _, h₁, h₂, .beta h₃, rfl⟩
  | fix hg h₁ h₂ hu h₃ => exact ⟨_, _, _, _, _, h₁, h₂, .fix hg hu h₃, rfl⟩
  | fixValue hg h₁ h₂ hu hl => exact ⟨_, _, _, _, 0, h₁, h₂, .fixValue hg hu hl, by omega⟩
  | fix' hg h₁ hu h₂ h₃ => exact ⟨_, _, _, _, _, h₁, h₂, .fix' hg hu h₃, by omega⟩
  | construct hb hl h₁ hlt h₂ => exact ⟨_, _, _, _, 0, h₁, h₂, .construct hb hl hlt, by omega⟩
  | appCong h₁ hn h₂ => exact ⟨_, _, _, _, 0, h₁, h₂, .appCong hn, by omega⟩
  | atom h => simp [lbAtom] at h

theorem lbevalN_of_appK {f a w wa r : LBTerm} {n₁ n₂ n : Nat} (h₁ : LBEvalN fl lenv f w n₁)
    (h₂ : LBEvalN fl lenv a wa n₂) (h : AppK fl lenv w wa r n) :
    LBEvalN fl lenv (.app f a) r (n₁ + n₂ + n + 1) := by
  cases h with
  | box => exact .box h₁ h₂
  | beta h₃ => exact .beta h₁ h₂ h₃
  | fix hg hu h₃ => exact .fix hg h₁ h₂ hu h₃
  | fixValue hg hu hl => exact .fixValue hg h₁ h₂ hu hl
  | fix' hg hu h₃ => have := LBEvalN.fix' hg h₁ hu h₂ h₃; rwa [show n₁ + n₂ + n + 1 = n₁ + n₂ + n + 1 from rfl] at this
  | construct hb hl hlt => exact .construct hb hl h₁ hlt h₂
  | appCong hn => exact .appCong h₁ hn h₂

/-- An application of evaluated function and argument values evaluates as the application of
terms that evaluate to them. -/
theorem lbeval_app_of_vals {f a vf va u : LBTerm} (hf : LBEval fl lenv f vf)
    (ha : LBEval fl lenv a va) (hvf : LBEval fl lenv vf vf) (hva : LBEval fl lenv va va)
    (h : LBEval fl lenv (.app vf va) u) : LBEval fl lenv (.app f a) u := by
  have df : ∀ {x}, LBEval fl lenv vf x → x = vf := fun h => Test.LBEval.deterministic h hvf
  have da : ∀ {x}, LBEval fl lenv va x → x = va := fun h => Test.LBEval.deterministic h hva
  cases h with
  | box h₁ _ => have e₁ := df h₁; subst e₁; exact .box hf ha
  | beta h₁ h₂ h₃ =>
    have e₁ := df h₁; have e₂ := da h₂; subst e₁ e₂; exact .beta hf ha h₃
  | fix hg h₁ h₂ hu h₃ =>
    have e₁ := df h₁; have e₂ := da h₂; subst e₁ e₂; exact .fix hg hf ha hu h₃
  | fixValue hg h₁ h₂ hu hl =>
    have e₁ := df h₁; have e₂ := da h₂; subst e₁ e₂; exact .fixValue hg hf ha hu hl
  | fix' hg h₁ hu h₂ h₃ =>
    have e₁ := df h₁; have e₂ := da h₂; subst e₁ e₂; exact .fix' hg hf hu ha h₃
  | construct hb hl h₁ hlt h₂ =>
    have e₁ := df h₁; have e₂ := da h₂; subst e₁ e₂; exact .construct hb hl hf hlt ha
  | appCong h₁ hn h₂ =>
    have e₁ := df h₁; have e₂ := da h₂; subst e₁ e₂; exact .appCong hf hn ha
  | atom h => simp [lbAtom] at h

/-! ## Values, anti-reduction -/

/-- Related values are related as terms. -/
theorem crt_of_vrt {k : Nat} {A : TyC} {va wa : LBTerm} (hva : LBEval fl lenv va va)
    (hwa : LBEval fl lenv wa wa) (h : VRT fl lenv T k A va wa) : CRT fl lenv T k A va wa := by
  intro i hi w hw
  obtain rfl := Test.LBEval.deterministic hw.toEval hwa
  exact ⟨va, hva, vrt_mono h (by omega)⟩

/-- **Anti-reduction on the left**: a left term whose values include those of `a'`. -/
theorem crt_antired_left {k : Nat} {A : TyC} {a a' b : LBTerm}
    (h : ∀ v, LBEval fl lenv a' v → LBEval fl lenv a v) (H : CRT fl lenv T k A a' b) :
    CRT fl lenv T k A a b := by
  intro i hi w hw
  obtain ⟨v, hv, hr⟩ := H i hi w hw
  exact ⟨v, h v hv, hr⟩

/-- **Anti-reduction on the right**: a right term each of whose evaluations is matched by one of
`b'` in at most as many steps. -/
theorem crt_antired_right {k : Nat} {A : TyC} {a b b' : LBTerm}
    (h : ∀ w i, LBEvalN fl lenv b w i → ∃ i', i' ≤ i ∧ LBEvalN fl lenv b' w i')
    (H : CRT fl lenv T k A a b') : CRT fl lenv T k A a b := by
  intro i hi w hw
  obtain ⟨i', hi', hw'⟩ := h w i hw
  obtain ⟨v, hv, hr⟩ := H i' (by omega) w hw'
  exact ⟨v, hv, vrt_mono hr (by omega)⟩

theorem appK_lambda {na : BinderName} {b wa r : LBTerm} {n : Nat}
    (h : AppK fl lenv (.lambda na b) wa r n) : LBEvalN fl lenv (csubst wa 0 b) r n := by
  generalize e : LBTerm.lambda na b = W at h
  cases h with
  | beta h₃ => cases e; exact h₃
  | fix _ _ _ => exact absurd e.symm (mkApps_fix_ne_lam _)
  | fixValue _ _ _ => exact absurd e.symm (mkApps_fix_ne_lam _)
  | box => cases e
  | fix' _ _ _ => cases e
  | construct _ _ _ =>
    have := congrArg headOf e
    simp [headOf_mkApps, headOf] at this
  | appCong hn => subst e; simp [isLambdaT] at hn

/-- **Anti-reduction by one right β-step**: the β-redex is related at index `k + 1` when its
contractum is related at `k`. -/
theorem crt_beta_right {k : Nat} {A : TyC} {a b w : LBTerm} {na : BinderName}
    (hw : LBEval fl lenv w w) (H : CRT fl lenv T k A a (csubst w 0 b)) :
    CRT fl lenv T (k + 1) A a (.app (.lambda na b) w) := by
  intro i hi r hr
  obtain ⟨wf, wa, n₁, n₂, n, h₁, h₂, hk, rfl⟩ := appK_inv hr
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda h₁
  obtain rfl := Test.LBEval.deterministic h₂.toEval hw
  obtain ⟨v, hv, hrel⟩ := H n (by omega) r (appK_lambda hk)
  exact ⟨v, hv, vrt_mono hrel (by omega)⟩

/-! ## Application -/

theorem vrt_pi_inv {k : Nat} {A B : TyC} {v w : LBTerm} (h : VRT fl lenv T k (.pi A B) v w) :
    CV fl lenv v w ∧ ∀ j, j < k → ∀ va wa, CV fl lenv va wa → VRT fl lenv T j A va wa →
      ∀ i, i ≤ j → ∀ r, AppK fl lenv w wa r i →
        ∃ u, LBEval fl lenv (.app v va) u ∧ VRT fl lenv T (j - i) B u r := by
  rw [vrt_eq] at h
  cases h with
  | pi hcv _ H =>
    refine ⟨hcv, fun j hj va wa hva hL i hi r hr => ?_⟩
    obtain ⟨u, hu, hr'⟩ := H j hj va wa hva (dite_lt_iff.mpr ⟨hj, hL⟩) i hi r hr
    exact ⟨u, hu, (dite_lt_iff.mp hr').2⟩

theorem vrt_pi_intro {k : Nat} {A B : TyC} {v w : LBTerm} (hcv : CV fl lenv v w)
    (hrz : T.rz (.pi A B) w)
    (H : ∀ j, j < k → ∀ va wa, CV fl lenv va wa → VRT fl lenv T j A va wa →
      ∀ i, i ≤ j → ∀ r, AppK fl lenv w wa r i →
        ∃ u, LBEval fl lenv (.app v va) u ∧ VRT fl lenv T (j - i) B u r) :
    VRT fl lenv T k (.pi A B) v w := by
  rw [vrt_eq]
  refine .pi hcv hrz fun j hj va wa hva hL i hi r hr => ?_
  obtain ⟨u, hu, hr'⟩ := H j hj va wa hva (dite_lt_iff.mp hL).2 i hi r hr
  exact ⟨u, hu, dite_lt_iff.mpr ⟨by omega, hr'⟩⟩

/-- **Application** at a fixed index. -/
theorem crt_app (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {k : Nat}
    {A B : TyC} {f f' a a' : LBTerm} (hca : closedn 0 a = true) (hca' : closedn 0 a' = true)
    (hf : CRT fl lenv T k (.pi A B) f f') (ha : CRT fl lenv T k A a a') :
    CRT fl lenv T k B (.app f a) (.app f' a') := by
  intro i hi r hr
  obtain ⟨wf, wa, n₁, n₂, n, h₁, h₂, hk, rfl⟩ := appK_inv hr
  obtain ⟨vf, hvf, hrf⟩ := hf n₁ (by omega) wf h₁
  obtain ⟨va, hva, hra⟩ := ha n₂ (by omega) wa h₂
  have hcv : CV fl lenv va wa := ⟨LBEval.closed hcl hfl hva hca,
    LBEval.closed hcl hfl h₂.toEval hca', hva.idem, h₂.toEval.idem⟩
  obtain ⟨hcvf, H⟩ := vrt_pi_inv hrf
  obtain ⟨u, hu, hru⟩ := H (k - n₁ - n₂ - 1) (by omega) va wa hcv (vrt_mono hra (by omega)) n
    (by omega) r hk
  exact ⟨u, lbeval_app_of_vals hvf hva hcvf.2.2.1 hcv.2.2.1 hu, vrt_mono hru (by omega)⟩

/-! ## Inductive types: the typed condition `P` -/

theorem mkApps_construct_ne_box {I : InductiveId} {c : Nat} :
    ∀ (l : List LBTerm), mkApps (.construct I c List.nil) l ≠ .box := by
  intro l
  induction l using es_rev_ind with
  | hnil => intro h; cases h
  | hsnoc l z _ => rw [es_mkApps_snoc]; intro h; cases h

/-- **Inversion at an inductive skeleton**: both values are spines of the same constructor, with
the parameters related by `PRel` and the fields at the field skeletons. -/
theorem vrt_ind_inv {k : Nat} {I : InductiveId} {ps : List TyC} {v w : LBTerm}
    (h : VRT fl lenv T k (.ind I ps) v w) :
    ∃ (c : Nat) (fts : List TyC) (mdecl : MutualInductiveBody) (idecl : OneInductiveBody)
      (cdecl : ConstructorBody) (pl pr ls rs : List LBTerm),
      T.sig I ps c = some fts ∧ lookupCtor lenv I c = some (mdecl, idecl, cdecl) ∧
      fts.length = cdecl.nargs ∧ pl.length = mdecl.npars ∧ List.Forall₂ (PRel fl lenv) pl pr ∧
      ls.length = fts.length ∧ rs.length = fts.length ∧
      v = mkApps (.construct I c List.nil) (pl ++ ls) ∧
      w = mkApps (.construct I c List.nil) (pr ++ rs) ∧
      (∀ (i : Nat) (l r : LBTerm), ls[i]? = some l → rs[i]? = some r → CV fl lenv l r) ∧
      (∀ (i : Nat) (A : TyC) (l r : LBTerm), fts[i]? = some A → ls[i]? = some l →
        rs[i]? = some r → VRT fl lenv T k A l r) := by
  rw [vrt_eq] at h
  cases h with
  | ctor h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ _ =>
    refine ⟨_, _, _, _, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇, rfl, rfl, h₈, ?_⟩
    intro i A l r hA hl hr
    rw [vrt_eq]
    exact h₉ i A l r hA hl hr

/-- **The typed condition**: a left value related at an inductive skeleton is not `□`. -/
theorem vrt_ind_ne_box {k : Nat} {I : InductiveId} {ps : List TyC} {v w : LBTerm}
    (h : VRT fl lenv T k (.ind I ps) v w) : v ≠ .box := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := vrt_ind_inv h
  exact mkApps_construct_ne_box _

/-- The typed condition `P` of the recursor lemmas, hereditarily: the left values that
are related at the skeleton `A` to some right value at index `k`. -/
def TP (fl : WcbvFlags) (lenv : GlobalDeclarations) (T : TEnv) (k : Nat) (A : TyC) (v : LBTerm) :
    Prop :=
  ∃ w, VRT fl lenv T k A v w

/-- `TP` at an inductive skeleton: a constructor spine (no `□`) whose fields satisfy `TP` at
their skeletons (the inheritance at recursive fields that `FixRel` uses). -/
theorem tp_ind {k : Nat} {I : InductiveId} {ps : List TyC} {v : LBTerm}
    (h : TP fl lenv T k (.ind I ps) v) :
    v ≠ .box ∧ ∃ (c : Nat) (fts : List TyC) (pl ls : List LBTerm),
      T.sig I ps c = some fts ∧ v = mkApps (.construct I c List.nil) (pl ++ ls) ∧
      ls.length = fts.length ∧
      ∀ (i : Nat) (A : TyC) (l : LBTerm), fts[i]? = some A → ls[i]? = some l → TP fl lenv T k A l := by
  obtain ⟨w, hw⟩ := h
  refine ⟨vrt_ind_ne_box hw, ?_⟩
  obtain ⟨c, fts, _, _, _, pl, _, ls, rs, h₁, _, _, _, _, h₆, h₇, rfl, rfl, _, h₉⟩ := vrt_ind_inv hw
  refine ⟨c, fts, pl, ls, h₁, rfl, h₆, fun i A l hA hl => ?_⟩
  have : i < rs.length := by
    have := (List.getElem?_eq_some_iff.mp hA).1; omega
  exact ⟨rs[i], h₉ i A l rs[i] hA hl (List.getElem?_eq_getElem this)⟩

/-! ## First-order skeletons: the typed relation implies `VRel` -/

/-- A set of skeletons closed under constructor fields and without `Π`. -/
def FOSet (T : TEnv) (S : TyC → Prop) : Prop :=
  ∀ A, S A → (∀ B C, A ≠ .pi B C) ∧
    ∀ I ps c fts, A = .ind I ps → T.sig I ps c = some fts → ∀ B ∈ fts, S B

/-- Constructor spines related componentwise (`VRel`, or a right `□` at a parameter position)
are related by `VRel`. -/
theorem vrel_ctorSpine {k : Nat} {I : InductiveId} {c : Nat} {mdecl : MutualInductiveBody}
    {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hl : lookupCtor lenv I c = some (mdecl, idecl, cdecl)) :
    ∀ (ar al : List LBTerm), al.length = ar.length →
      (∀ (i : Nat) a b, al[i]? = some a → ar[i]? = some b → CV fl lenv a b ∧
        (VRel fl lenv k a b ∨ (b = .box ∧ i < mdecl.npars))) →
      VRel fl lenv k (mkApps (.construct I c List.nil) al) (mkApps (.construct I c List.nil) ar) := by
  intro ar
  induction ar using es_rev_ind with
  | hnil =>
    intro al hlen _
    rw [List.length_nil, List.length_eq_zero_iff] at hlen
    subst hlen; exact vrel_ctor k I c
  | hsnoc ar z ih =>
    intro al hlen H
    obtain ⟨al', x, rfl⟩ : ∃ al' x, al = al' ++ [x] := by
      rcases List.eq_nil_or_concat al with h | ⟨L, b, h⟩
      · subst h; simp at hlen
      · exact ⟨L, b, by simpa using h⟩
    simp only [List.length_append, List.length_singleton] at hlen
    have hlen' : al'.length = ar.length := by omega
    rw [es_mkApps_snoc, es_mkApps_snoc]
    have hpre := ih al' hlen' fun i a b ha hb =>
      H i a b (List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1 ▸ ha)
        (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1 ▸ hb)
    have hx := H al'.length x z (by simp) (by simp [hlen'])
    have hf : isConstructApp (mkApps (.construct I c List.nil) al') = true := by
      simp [isConstructApp, headOf_mkApps, headOf]
    have hf' : isConstructApp (mkApps (.construct I c List.nil) ar) = true := by
      simp [isConstructApp, headOf_mkApps, headOf]
    obtain ⟨⟨h₁, h₂, h₃, h₄⟩, hr | ⟨rfl, hi⟩⟩ := hx
    · exact vrel_capp hf hf' h₁ h₂ h₃ h₄ hpre hr
    · rw [vrel_eq] at hpre ⊢
      refine .cpar hf hf' ?_ h₁ h₃ hpre
      simp [paramPos, headOf_mkApps, headOf, hl, nApps_mkApps_ctor]
      omega

/-- **The typed relation implies `VRel` at first-order skeletons**, so the
first-order corollaries of the typed erasure simulation follow from it. (At `Π` it does not: `VRel`'s λ clause
quantifies over all `VRel`-related arguments, including a left `□` against a right
constructor.) -/
theorem vrt_vrel {S : TyC → Prop} (hS : FOSet T S) {k : Nat} {A : TyC} {v w : LBTerm}
    (hA : S A) (h : VRT fl lenv T k A v w) : VRel fl lenv k v w := by
  rw [vrt_eq] at h
  induction h with
  | er _ _ _ => exact vrel_box k _
  | pi _ _ _ => exact absurd rfl ((hS _ hA).1 _ _)
  | @ctor I ps c fts mdecl idecl cdecl pl pr ls rs h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ _ _ ih =>
    have hpl := h₅.length_eq
    refine vrel_ctorSpine h₂ (pr ++ rs) (pl ++ ls) (by simp; omega) fun i a b ha hb => ?_
    by_cases hi : i < pl.length
    · rw [List.getElem?_append_left hi] at ha
      rw [List.getElem?_append_left (by omega)] at hb
      obtain ⟨c₁, c₂, c₃, c₄, hbx⟩ := List.forall₂_iff_get.mp h₅ |>.2 i hi (by omega) |> fun x => by
        have ea := (List.getElem?_eq_some_iff.mp ha).2
        have eb := (List.getElem?_eq_some_iff.mp hb).2
        simp only [List.get_eq_getElem] at x
        rw [ea, eb] at x; exact x
      refine ⟨⟨c₁, c₂, c₃, c₄⟩, ?_⟩
      rcases hbx with rfl | rfl
      · exact .inl (vrel_box k _)
      · exact .inr ⟨rfl, by omega⟩
    · rw [List.getElem?_append_right (by omega)] at ha
      rw [List.getElem?_append_right (by omega)] at hb
      rw [← hpl] at hb
      have hlt : i - pl.length < fts.length := by
        have := (List.getElem?_eq_some_iff.mp ha).1; omega
      have hA' : fts[i - pl.length]? = some fts[i - pl.length] := List.getElem?_eq_getElem hlt
      refine ⟨h₈ _ a b ha hb, .inl ?_⟩
      exact ih _ _ a b hA' ha hb ((hS _ hA).2 I ps c fts rfl h₁ _ (List.getElem_mem hlt))

/-! ## The right component: the realizability -/

universe u

/-- The typing environment over the assembly model: each skeleton denotes an assembly code
(`den`), and a right value realizes the skeleton when it realizes an element of the code
(`c.rel x w`). -/
def TEnv.ofAsm (sig : InductiveId → List TyC → Nat → Option (List TyC))
    (den : TyC → Σ ℓ : Nat, NaturalModel.Asm.AU.{u} ℓ) : TEnv where
  sig := sig
  rz A w := ∃ x : NaturalModel.Asm.AEl (den A).2, (den A).2.rel x w

/-- Over `TEnv.ofAsm`, the right value of a related pair realizes the denotation of the skeleton:
the typed relation is a relational assembly whose right component is the assembly model's. -/
theorem vrt_realizes {sig : InductiveId → List TyC → Nat → Option (List TyC)}
    {den : TyC → Σ ℓ : Nat, NaturalModel.Asm.AU.{u} ℓ} {k : Nat} {A : TyC} {v w : LBTerm}
    (h : VRT fl lenv (TEnv.ofAsm sig den) k A v w) :
    ∃ x : NaturalModel.Asm.AEl (den A).2, (den A).2.rel x w :=
  vrt_rz h

end NaturalModel.EraseSim4
