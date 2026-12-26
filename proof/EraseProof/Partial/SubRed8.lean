import EraseProof.Partial.CostN6
import EraseProof.Source.Defeq
import EraseProof.Source.ProofSound

/-!
# Subject reduction for `SrcEvalDC` with rule instances

`srcEvalDC_sound8`: a run `SrcEvalDC Rule σ (SrcConv E B lps) n e v` preserves typed translations
up to Metalean's definitional equality (`SrcDefeq.Sound`: every typed translation of `e` is
definitionally equal, at its type, to a translation of `v`), together with the argument-wise
evaluation of saturating spines (`SrcDefeq.SpineOK`). The proof is an induction over the costed
runs, with two premises on the rule set `Rule` that the source evaluation without rule instances
does not need:

* `RuleNS8 B Rule`: the conclusions of the rule's instances are not spines of a saturating head
  (an inductive type, a constructor, a recursor, a quotient constant). The head rule is the rule of
  `partial def` and `@[implemented_by]` constants, whose bindings are `.const`. Without it a
  recursor or quotient spine could run by the rule below its arity, and the facts on the
  evaluation of recursor and quotient heads (used by the β and congruence cases) fail.
* `HeadSound8 E B lps Rule`: the typing premise on the head rule. An instance whose premise pairs
  are related by `Sound` relates its conclusion by `Sound` (the instance preserves typed
  translations up to definitional equality). Without rule instances no such premise is needed,
  because every rule of the source evaluation is a Metalean conversion.

`srcEvalDC_typed8`: the form of MetaRocq's `subject_reduction_eval`: a typed translation of `e` at
`T` gives a translation of `v` typed at `T`. `srcEvalDC_ctor_fields8`: a typed term that runs to a
constructor spine has a value whose components have typed translations (the static typed terms and
types of a constructor value's components).

Counterpart: MetaRocq's `subject_reduction_eval` (`MR P/PCUICWcbvEval.v`); the head rule has no
MetaRocq counterpart (PCUIC's `eval` is closed); CompCert's external calls carry the analogous
typing premise (CompCert's `external_call_well_typed`).
-/

open Lean Erasure
open Metalean (Defeq EnvWF WHRed WHRedS TypeEq)

namespace EraseProof.Partial

open SrcDefeq

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {C : Expr → Expr → Prop}
  {Rule : Expr → Expr → List (Expr × Expr) → Prop}

/-- **The rule's conclusions have no saturating head**: no instance of `Rule` concludes at a spine
of a constant with a saturating binding. Counterpart: none (PCUIC's `eval` has no external rule). -/
def RuleNS8 (B : Binds ζ) (Rule : Expr → Expr → List (Expr × Expr) → Prop) : Prop :=
  ∀ e v prems, Rule e v prems → ¬ SpecialHead B e

/-- **The typing premise on the head rule**: an instance whose premise pairs preserve typed
translations up to definitional equality preserves them at its conclusion. Counterpart:
CompCert's `external_call_well_typed`; none in MetaRocq. -/
def HeadSound8 (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (Rule : Expr → Expr → List (Expr × Expr) → Prop) : Prop :=
  ∀ e v prems, Rule e v prems → (∀ p ∈ prems, Sound E B lps p.1 p.2) → Sound E B lps e v

/-- A spine headed by a quotient constant of the program other than the type former `Quot`
evaluates only if its head is a constant of the evaluation environment with an arity (`Quot.mk`,
`Quot.lift`): `Quot.ind` has no rule. -/
theorem quot_head_evalDC8 (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) (hR : RuleNS8 B Rule)
    {n : Nat} {e w : Expr} (hev : SrcEvalDC Rule σ C n e w) :
    ∀ {c : Name} {us : List Level} {bs : List Expr} {q : QuotVal},
      e = mkAppN (.const c us) bs.toArray → findDecl P c = some (.quotInfo q) → q.kind ≠ .type →
      findDecl σ.decls c = some (.quotInfo q) ∧ (quotEvalArity q.kind).isSome := by
  have agree : ∀ {c : Name} {q : QuotVal} {ci : ConstantInfo}, findDecl P c = some (.quotInfo q) →
      findDecl σ.decls c = some ci → ci = .quotInfo q := fun hP hσ => by
    rw [findDecl_sub hsub hσ] at hP; exact Option.some.inj hP
  have head : ∀ {c c' : Name} {us us' : List Level} {as bs : List Expr},
      mkAppN (.const c' us') as.toArray = mkAppN (.const c us) bs.toArray → c' = c := by
    intro c c' us us' as bs hx
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact (foldl_app_const_inj hx).1
  induction hev with
  | beta _ _ _ _ ihf =>
    intro c us bs q hx hq hk
    obtain ⟨bs', -, rfl⟩ := spine_app hx.symm
    exact ihf rfl hq hk
  | appCong _ _ _ _ ihf =>
    intro c us bs q hx hq hk
    obtain ⟨bs', -, rfl⟩ := spine_app hx.symm
    exact ihf rfl hq hk
  | delta hu =>
    intro c us bs q hx hq _
    obtain ⟨-, rfl, -⟩ := spine_const hx.symm
    obtain ⟨d, hd⟩ := unfold?_defn hu
    cases agree hq hd
  | constAtom ha =>
    intro c us bs q hx hq hk
    obtain ⟨-, rfl, -⟩ := spine_const hx.symm
    unfold EvalEnv.isAtom at ha
    split at ha
    · rename_i ci hci
      cases agree hq hci
      cases hk' : q.kind <;> simp [OwnRules, hk'] at ha hk
    · cases ha
  | eta he =>
    intro c us bs q hx hq _
    cases head hx
    unfold EvalEnv.etaSpine? at he
    split at he
    · rename_i ar _ har
      unfold specialArity at har
      split at har
      · rename_i cv hcv; cases agree hq hcv
      · rename_i qv hqv; cases agree hq hqv; exact ⟨hqv, by rw [har]; rfl⟩
      · rename_i rv hrv; cases agree hq hrv
      · obtain ⟨iv, hiv, -⟩ := Option.map_eq_some_iff.1 har
        obtain ⟨d, hd⟩ := casesOn?_defn hiv
        cases agree hq hd
    · cases he
  | ctor hc =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
  | deltaRec hc hdef =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
    cases hdef
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    intro c us bs q hx hq _
    cases head hx
    obtain ⟨d, hd⟩ := casesOn?_defn hcs
    cases agree hq hd
  | quotMk hc hk | quotLift hc hk =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
    exact ⟨hc, by rw [hk]; rfl⟩
  | recIota hc =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
  | recIotaMut hc =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
  | recIotaNested hc =>
    intro c us bs q hx hq _
    cases head hx
    cases agree hq hc
  | head hr =>
    intro c us bs q hx hq _
    obtain ⟨η, hB⟩ := henv.lookup_quot hq
    exact absurd ⟨c, us, _, by rw [hx]; exact getAppFn_mkAppN_const c us bs, hB, rfl⟩
      (hR _ _ _ hr)
  | zeta | proj | projProp | lit | mdata =>
    intro c us bs q hx
    exact absurd hx (ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha =>
    rename_i e
    intro c us bs q hx
    refine absurd hx (ne_mkAppN_const fun _ _ h => ?_)
    cases e <;> simp [SrcAtom, Expr.getAppFn] at ha h

/-- An application with no short spine whose head is an evaluated spine of a quotient constant
other than `Quot`: the spine has at least its arity of arguments, so the application translates to
the application of the translations. -/
theorem quot_app_trDC8 (henv : ProgEnv P ζ E B) (hR : RuleNS8 B Rule) {n : Nat} (hsub : SubEnv σ.decls P) {c : Name}
    {us : List Level} {bs : List Expr} {a w : Expr} {η : Metalean.Head ζ .quot}
    {k : Metalean.Export.QuotKind} {t T : Metalean.Expr ζ lps.length 0}
    (hb : B c = some (.quot η k)) (hkt : k ≠ .type)
    (hf : SrcEvalDC Rule σ C n (mkAppN (.const c us) bs.toArray) w)
    (hns : ¬ ShortSpine σ (.app (mkAppN (.const c us) bs.toArray) a))
    (he : TrM E B lps .nil [] (.app (mkAppN (.const c us) bs.toArray) a) t)
    (ht : E[.nil] ⊢ t : T) :
    ∃ f' a', TrM E B lps .nil [] (mkAppN (.const c us) bs.toArray) f' ∧
      TrM E B lps .nil [] a a' ∧ t = .app f' a' ∧ (∃ F, E[.nil] ⊢ f' : F) ∧
      ∃ A, E[.nil] ⊢ a' : A := by
  obtain ⟨q, hq, rfl, -⟩ := henv.quot_bound hb
  obtain ⟨hqσ, har⟩ := quot_head_evalDC8 henv hsub hR hf rfl hq fun h => hkt (by rw [h]; rfl)
  obtain ⟨ar, har⟩ := Option.isSome_iff_exists.mp har
  have hsa : specialArity σ c = some ar := by simp [specialArity, hqσ, har]
  have hle : ar ≤ bs.length := Nat.le_of_not_lt fun hlt => hns ⟨c, us, ar, by
      change (mkAppN (.const c us) bs.toArray).getAppFn = _; exact getAppFn_mkAppN_const c us _,
    hsa, by rw [getAppNumArgs_app, getAppNumArgs_mkAppN_const]; omega⟩
  have hk : quotArity (quotKindOf q.kind) = ar := by
    cases hqk : q.kind <;> rw [hqk] at har <;> simp [quotEvalArity] at har <;> subst har <;> rfl
  exact TrM.wf_app_quot hb (hk ▸ hle) he ht

/-- A spine headed by a constant with a recursor binding evaluates only if the constant is a
recursor of the evaluation environment, whose arity is Metalean's `recrEnd`: by the η rule, by a
recursor rule, or as the head of an application. -/
theorem rec_head_evalDC8 (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) (hR : RuleNS8 B Rule)
    {n : Nat} {e w : Expr}
    (hev : SrcEvalDC Rule σ C n e w) :
    ∀ {c : Name} {us : List Level} {bs : List Expr} {ι : Metalean.IndSig}
      {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))},
      e = mkAppN (.const c us) bs.toArray → B c = some (.recr η s os) →
      specialArity σ c = some (ι.recrEnd s) := by
  have head : ∀ {c c' : Name} {us us' : List Level} {as bs : List Expr},
      mkAppN (.const c' us') as.toArray = mkAppN (.const c us) bs.toArray → c' = c := by
    intro c c' us us' as bs hx
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact (foldl_app_const_inj hx).1
  have recr : ∀ {c : Name} {ci : ConstantInfo} {ι : Metalean.IndSig}
      {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))},
      findDecl σ.decls c = some ci → B c = some (.recr η s os) →
      specialArity σ c = some (ι.recrEnd s) := by
    intro c ci ι η s os hc hb
    obtain ⟨rv, rfl, har⟩ := henv.recr_arity (findDecl_sub hsub hc) hb
    simp [specialArity, hc, ← har]
  induction hev with
  | beta _ _ _ _ ihf =>
    intro c us bs ι η s os hx hb
    obtain ⟨bs', -, rfl⟩ := spine_app hx.symm
    exact ihf rfl hb
  | appCong _ _ _ _ ihf =>
    intro c us bs ι η s os hx hb
    obtain ⟨bs', -, rfl⟩ := spine_app hx.symm
    exact ihf rfl hb
  | delta hu =>
    intro c us bs ι η s os hx hb
    obtain ⟨-, rfl, -⟩ := spine_const hx.symm
    obtain ⟨d, hd⟩ := unfold?_defn hu
    exact (defn_not_special henv hsub hd hb rfl).elim
  | constAtom ha =>
    intro c us bs ι η s os hx hb
    obtain ⟨-, rfl, -⟩ := spine_const hx.symm
    rcases isAtom_ind henv hsub ha hb rfl with ⟨iv, hiv⟩ | ⟨q, hq, -⟩
    · obtain ⟨_, _, _, hB, -⟩ := henv.lookup_ind (findDecl_sub hsub hiv)
      rw [hB] at hb; cases hb
    · obtain ⟨_, hB⟩ := henv.lookup_quot (findDecl_sub hsub hq)
      rw [hB] at hb; cases hb
  | eta he =>
    intro c us bs ι η s os hx hb
    cases head hx
    unfold EvalEnv.etaSpine? at he
    split at he
    · exact recr ‹_› hb
    · cases he
  | ctor hc =>
    intro c us bs ι η s os hx hb
    cases head hx
    obtain ⟨_, _, _, _, _, hB, -⟩ := henv.lookup_ctor (findDecl_sub hsub hc)
    rw [hB] at hb; cases hb
  | deltaRec hc =>
    intro c us bs ι η s os hx hb
    cases head hx
    exact recr hc hb
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    intro c us bs ι η s os hx hb
    cases head hx
    obtain ⟨d, hd⟩ := casesOn?_defn hcs
    exact (defn_not_special henv hsub hd hb rfl).elim
  | quotMk hc | quotLift hc =>
    intro c us bs ι η s os hx hb
    cases head hx
    obtain ⟨_, hB⟩ := henv.lookup_quot (findDecl_sub hsub hc)
    rw [hB] at hb; cases hb
  | recIota hcr =>
    intro c us bs ι η s os hx hb
    cases head hx
    exact recr hcr hb
  | recIotaMut hcr =>
    intro c us bs ι η s os hx hb
    cases head hx
    exact recr hcr hb
  | recIotaNested hcr =>
    intro c us bs ι η s os hx hb
    cases head hx
    exact recr hcr hb
  | head hr =>
    intro c us bs ι η s os hx hb
    exact absurd ⟨c, us, _, by rw [hx]; exact getAppFn_mkAppN_const c us bs, hb, rfl⟩
      (hR _ _ _ hr)
  | zeta | proj | projProp | lit | mdata =>
    intro c us bs ι η s os hx
    exact absurd hx (ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha =>
    rename_i e
    intro c us bs ι η s os hx
    refine absurd hx (ne_mkAppN_const fun _ _ h => ?_)
    cases e <;> simp [SrcAtom, Expr.getAppFn] at ha h

/-- An application with no short spine whose head is an evaluated recursor spine: the spine has at
least its arity of arguments, so the application translates to the application of the
translations. -/
theorem rec_app_trDC8 (henv : ProgEnv P ζ E B) (hR : RuleNS8 B Rule) {n : Nat} (hsub : SubEnv σ.decls P) {c : Name}
    {us : List Level} {bs : List Expr} {a w : Expr} {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))}
    {t T : Metalean.Expr ζ lps.length 0}
    (hb : B c = some (.recr η s os)) (hf : SrcEvalDC Rule σ C n (mkAppN (.const c us) bs.toArray) w)
    (hns : ¬ ShortSpine σ (.app (mkAppN (.const c us) bs.toArray) a))
    (he : TrM E B lps .nil [] (.app (mkAppN (.const c us) bs.toArray) a) t)
    (ht : E[.nil] ⊢ t : T) :
    ∃ f' a', TrM E B lps .nil [] (mkAppN (.const c us) bs.toArray) f' ∧
      TrM E B lps .nil [] a a' ∧ t = .app f' a' ∧ (∃ F, E[.nil] ⊢ f' : F) ∧
      ∃ A, E[.nil] ⊢ a' : A := by
  have hsa := rec_head_evalDC8 henv hsub hR hf rfl hb
  have hle : ι.recrEnd s ≤ bs.length := Nat.le_of_not_lt fun hlt => hns ⟨c, us, _, by
      change (mkAppN (.const c us) bs.toArray).getAppFn = _; exact getAppFn_mkAppN_const c us _,
    hsa, by rw [getAppNumArgs_app, getAppNumArgs_mkAppN_const]; omega⟩
  exact RecWhred.TrM.wf_app_recr hb hle he ht

/-- The case of the β rule. -/
theorem case_betaDC8 (henv : ProgEnv P ζ E B) (hR : RuleNS8 B Rule) {n : Nat} (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {f a a' b v : Expr} {x : Name}
    {A : Expr} {bi : BinderInfo} (hns : ¬ ShortSpine σ (.app f a))
    (hfev : SrcEvalDC Rule σ C n f (.lam x A b bi))
    (ihf : Sound E B lps f (.lam x A b bi) ∧ SpineOK σ E B lps f (.lam x A b bi))
    (iha : Sound E B lps a a') (ihb : Sound E B lps (b.instantiate1' a') v) :
    Sound E B lps (.app f a) v ∧ SpineOK σ E B lps (.app f a) v := by
  have hlam : ∀ c us (bs : List Expr) (bb : MBinding ζ), f = mkAppN (.const c us) bs.toArray → B c = some bb →
      bb.isSpecial = true → (∀ η k, bb = .quot η k → k = .type) →
      (∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) os,
        bb ≠ .recr η s os) → False := by
    intro c us bs bb hf hb hs hq hr
    subst hf
    obtain ⟨-, vs, hv, -⟩ := ihf.2 c us bs bb rfl hb hs hq hr (spine_cond hns)
    have := congrArg Expr.getAppFn hv
    rw [getAppFn_mkAppN_const] at this
    cases this
  refine ⟨fun {t T} he ht => ?_, ?_⟩
  · obtain ⟨f', a'', hf', ha'', rfl, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ : ∃ f' a'', TrM E B lps .nil [] f f' ∧
        TrM E B lps .nil [] a a'' ∧ t = .app f' a'' ∧ (∃ F, E[.nil] ⊢ f' : F) ∧
        ∃ A, E[.nil] ⊢ a'' : A := by
      by_cases hsp : SpecialHead B f
      · obtain ⟨c, us, bb, hfn, hb, hs⟩ := hsp
        obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
        by_cases hq : ∃ η k, bb = .quot η k ∧ k ≠ .type
        · obtain ⟨η, k, rfl, hk⟩ := hq
          exact quot_app_trDC8 henv hR hsub hb hk hfev hns he ht
        · by_cases hr : ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι))
              (s : Fin ι.nsorts) (os : List (List (List Nat))), bb = .recr η s os
          · obtain ⟨ι, η, s, os, rfl⟩ := hr
            exact rec_app_trDC8 henv hR hsub hb hfev hns he ht
          · exact (hlam c us bs bb rfl hb hs
              (fun η k h => Classical.byContradiction fun hk => hq ⟨η, k, h, hk⟩)
              fun ι η s os h => hr ⟨ι, η, s, os, h⟩).elim
      · exact TrM.wf_app hE nil_ok hsp he ht
    obtain ⟨tl, htl, hdl⟩ := ihf.1 hf' hF
    obtain ⟨ta, hta, hda⟩ := iha ha'' hA₁
    obtain ⟨A₀, b₀, rfl, hb₀⟩ := CasesWhred.trM_lam_inv htl
    have h1 : E[.nil] ⊢ .app f' a'' ≡ .app (.lam A₀ b₀) ta : T :=
      DCong.defeq hE not_false (.app (.leaf hdl) (.leaf hda)) nil_ok (DCong.CtxConv.refl nil_ok) ht
    have h2 := WHRed.beta_defeq hE nil_ok h1.right
    obtain ⟨X, Y, hl, hta', -⟩ := h1.right.app_inv
    obtain ⟨T₀, -, hb₀T, hπ⟩ := hl.lam_inv
    have htaA : E[.nil] ⊢ ta : A₀ := (TypeEq.forallE_inj hE nil_ok hπ).1.conv hta'
    obtain ⟨tb, htb, hdb⟩ := TrM.inst hE nil_ok henv.metaOrderOK hb₀ hta htaA hb₀T
    obtain ⟨t', ht', hd'⟩ := ihb htb hdb.left
    exact ⟨t', ht', dtrans hE (dtrans hE (dtrans hE h1 h2) hdb.symm) hd'⟩
  · intro c us bs bb h hb hs hq hr _
    obtain ⟨bs', rfl, rfl⟩ := spine_app h.symm
    exact (hlam c us bs' bb rfl hb hs hq hr).elim

/-- The case of the application congruence rule. -/
theorem case_appCongDC8 (henv : ProgEnv P ζ E B) (hR : RuleNS8 B Rule) {n : Nat} (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {f a f' a' : Expr} (hns : ¬ ShortSpine σ (.app f a)) (hfev : SrcEvalDC Rule σ C n f f')
    (hnb : ¬ BlocksCong σ f')
    (ihf : Sound E B lps f f' ∧ SpineOK σ E B lps f f') (iha : Sound E B lps a a') :
    Sound E B lps (.app f a) (.app f' a') ∧ SpineOK σ E B lps (.app f a) (.app f' a') := by
  refine ⟨fun {t T} he ht => ?_, ?_⟩
  · have general := app_tr_sound hE ihf.1 iha ht
    by_cases hsp : SpecialHead B f
    · obtain ⟨c, us, bb, hfn, hb, hs⟩ := hsp
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
      by_cases hq : ∃ η k, bb = .quot η k ∧ k ≠ .type
      · obtain ⟨η, k, rfl, hk⟩ := hq
        obtain ⟨f'', a'', hf', ha'', h₁, h₂, h₃⟩ := quot_app_trDC8 henv hR hsub hb hk hfev hns he ht
        exact general f'' a'' hf' ha'' h₁ h₂ h₃
      by_cases hr : ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι))
          (s : Fin ι.nsorts) (os : List (List (List Nat))), bb = .recr η s os
      · obtain ⟨ι, η, s, os, rfl⟩ := hr
        obtain ⟨f'', a'', hf', ha'', h₁, h₂, h₃⟩ := rec_app_trDC8 henv hR hsub hb hfev hns he ht
        exact general f'' a'' hf' ha'' h₁ h₂ h₃
      obtain ⟨hk, vs, rfl, hall⟩ := ihf.2 c us bs bb rfl hb hs
        (fun η k h => Classical.byContradiction fun hk => hq ⟨η, k, h, hk⟩)
        (fun ι η s os h => hr ⟨ι, η, s, os, h⟩) (spine_cond hns)
      rcases hk with ⟨iv, hiv⟩ | ⟨cv, hcv⟩ | ⟨q, hqd, hqk⟩
      · obtain ⟨ι, η, s, hB, -⟩ := henv.lookup_ind (findDecl_sub hsub hiv)
        rw [← mkAppN_snoc] at he
        obtain ⟨t', ht', hd⟩ := special_congr hE hB rfl he ht
          (fun hsat => satTr_ind_typed hsat ht) (CasesWhred.forall₂_snoc hall iha)
        exact ⟨t', by rwa [mkAppN_snoc] at ht', hd⟩
      · exact absurd (blocksCong_ctor (getAppFn_mkAppN_const c us vs) hcv) hnb
      · obtain ⟨η, hB⟩ := henv.lookup_quot (findDecl_sub hsub hqd)
        rw [hqk] at hB
        rw [← mkAppN_snoc] at he
        obtain ⟨t', ht', hd⟩ := special_congr hE hB rfl he ht
          (fun hsat => satTr_quotType_typed hsat ht) (CasesWhred.forall₂_snoc hall iha)
        exact ⟨t', by rwa [mkAppN_snoc] at ht', hd⟩
    · obtain ⟨f'', a'', hf', ha'', h₁, h₂, h₃⟩ := TrM.wf_app hE nil_ok hsp he ht
      exact general f'' a'' hf' ha'' h₁ h₂ h₃
  · intro c us bs bb h hb hs hq hr _
    obtain ⟨bs', rfl, rfl⟩ := spine_app h.symm
    obtain ⟨hk, vs, rfl, hall⟩ := ihf.2 c us bs' bb rfl hb hs hq hr (spine_cond hns)
    exact ⟨hk, vs ++ [a'], (mkAppN_snoc c us vs a').symm, CasesWhred.forall₂_snoc hall iha⟩




/-- `SpineOK` holds at a term whose head is no saturating binding. -/
theorem spineOK_of_notSpecial8 {e v : Expr} (h : ¬ SpecialHead B e) : SpineOK σ E B lps e v := by
  intro c us bs b he hb hs
  exact absurd ⟨c, us, b, by rw [he]; exact getAppFn_mkAppN_const c us bs, hb, hs⟩ h

/-- **An atom runs only to itself** under `SrcEvalDC`, when the rule's conclusions are constant
spines. -/
theorem srcEvalDC_atom_eq8 (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {e v : Expr} (ha : SrcAtom e) (h : SrcEvalDC Rule σ C n e v) : v = e := by
  have hfn : ∀ c us, e.getAppFn ≠ .const c us := by
    intro c us h'; cases e <;> simp [SrcAtom, Expr.getAppFn] at ha h'
  cases h with
  | atom => rfl
  | head hr =>
    obtain ⟨c, us, hc⟩ := hhc _ _ _ hr
    exact absurd hc (hfn c us)
  | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | quotMk | quotLift | recIota
  | recIotaMut | recIotaNested | deltaRec =>
    exact absurd (getAppFn_mkAppN_const _ _ _) (hfn _ _)
  | beta | appCong | zeta | delta | constAtom | proj | projProp | lit | mdata =>
    simp [SrcAtom] at ha

/-- **Subject reduction for `SrcEvalDC`** with rule instances: a costed run preserves typed
translations up to definitional equality (`SrcDefeq.Sound`), and saturating spines evaluate
argument by argument (`SrcDefeq.SpineOK`), given that the rule's conclusions are constant spines
without a saturating head (`hhc`, `hR`) and the typing premise on the rule (`hH`). Counterpart:
MetaRocq's `subject_reduction_eval` (`MR P/PCUICWcbvEval.v`). -/
theorem srcEvalDC_sound8 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule)
    {n : Nat} {e v : Expr} (hev : SrcEvalDC Rule σ (SrcConv E B lps) n e v) :
    Sound E B lps e v ∧ SpineOK σ E B lps e v := by
  have hproof : ProofSound σ E B lps := SrcProof.proofSound henv hE hsub
  induction hev with
  | beta hns hf _ _ ihf iha ihb => exact case_betaDC8 henv hR hE hsub hns hf ihf iha.1 ihb.1
  | zeta _ _ ihv ihb => exact case_zeta henv hE ihv.1 ihb.1
  | delta hu _ ih => exact case_delta henv hE hsub hu ih.1
  | deltaRec hc hdef _ _ _ _ _ _ hlen _ hconv _ ih ihb =>
    exact case_deltaRec henv hE hsub hc hdef hlen (fun i a v h₁ h₂ => (ih i a v h₁ h₂).1) hconv
      ihb.1
  | constAtom ha => exact case_constAtom henv hsub ha
  | eta he =>
    refine ⟨?_, spineOK_eta henv hsub he⟩
    obtain ⟨ar, har⟩ := etaSpine?_special he
    rcases specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, -⟩ | ⟨rv, hrv, -⟩
    · exact eta_ctor henv hE hsub hcv
        (henv.levelParams_nodup (findDecl_eq_some (findDecl_sub hsub hcv)).1) he
    · exact eta_casesOn henv hE hsub hiv he
    · exact eta_quot henv hE hsub hqv he
    · exact eta_recr henv hE hsub hrv he
  | ctor hc _ hlen' _ ih =>
    exact case_ctor henv hE hsub hc hlen' fun i a v h₁ h₂ => (ih i a v h₁ h₂).1
  | casesIota hcs hlen hm _ hcv halt _ ihm ihb =>
    exact case_casesIota henv hE hsub hcs hlen hm hcv halt ihm.1 ihb.1
  | casesLitZero hcs hnat hlen hm _ halt _ ihm ihb =>
    exact case_casesLit (k := 0) henv hE hsub hcs hnat hlen hm (by simpa using halt) ihm.1 ihb.1
  | casesLitSucc hcs hnat hlen hm _ halt _ ihm ihb =>
    exact case_casesLit henv hE hsub hcs hnat hlen hm (by simpa using halt) ihm.1
      (by simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact ihb.1)
  | casesProof hcs hlen hm _ hsp hl hz hcn hcv hnf hst hps hpi halt _ ihm ihb =>
    obtain ⟨d, hd⟩ := casesOn?_defn hcs
    exact ⟨hproof hcs hlen hm hsp hl hz hcn hcv hnf hst hps hpi halt ihm.1 ihb.1,
      spineOK_defn henv hsub hd⟩
  | quotMk hc hk _ ih => exact case_quotMk henv hE hsub hc hk ih.1
  | quotLift hc hk _ _ hc' hk' _ ihf ihq ihb =>
    exact case_quotLift henv hE hsub hc hk hc' hk' ihf.1 ihq.1 ihb.1
  | recIota hcr hall hcT hblk hni hshape hihs hps hms hmins hlm hmv hatom _ hcv hmi hmk hrfs hrl _ _
      ihmin ihmaj ihih ihb =>
    exact case_recIota henv hE hsub hcr hall hcT hblk hni hshape hihs hps hms hmins hlm
      (fun i m mv h1 h2 => (ihmin i m mv h1 h2).1)
      (fun i m mv mi h1 h2 h3 hne => Classical.byContradiction fun htr =>
        hne (srcEvalDC_atom_eq8 hhc (hatom i m mi h1 h3 htr) (hmv i m mv h1 h2)).symm)
      (sound_trans hE ihmaj.1 (sound_natLitCtor henv hsub hcv)) hcv hmi hmk hrfs hrl
      (fun i f w h1 h2 => (ihih i f w h1 h2).1) ihb.1
  | recIotaMut hcr hT hcT hblk _ hniv hj hshape hihs _ hsib hsort hps hms hmins hlm _ _ hcv hmi hmk
      hrfs hrl _ _ ihmin ihmaj ihih ihb =>
    exact case_recIota_mut henv hE hsub hcr hT hcT hblk hniv hj hshape hihs hps hms hmins hlm
      (fun i m mv h1 h2 => (ihmin i m mv h1 h2).1)
      (sound_trans hE ihmaj.1 (sound_natLitCtor henv hsub hcv)) hcv hmi hmk hrfs hrl
      (fun i h f w h1 h2 h3 => (ihih i h f w h1 h2 h3).1) ihb.1
  | recIotaNested _ _ hind hnn => exact absurd (numNested_eq_zero henv hsub hind) hnn
  | proj _ hcv ha ih => exact case_proj henv hE hsub hcv ha ih.1
  | projProp _ _ _ ih => exact case_projProp henv hE ih.1
  | lit => exact case_refl fun _ _ h => by cases h
  | appCong hns hf hnb _ ihf iha => exact case_appCongDC8 henv hR hE hsub hns hf hnb ihf iha.1
  | mdata _ ih => exact case_mdata ih.1
  | atom h =>
    rename_i e
    cases e <;> simp only [SrcAtom] at h <;> exact case_refl fun _ _ h => by cases h
  | head hr _ ih =>
    exact ⟨hH _ _ _ hr fun p hp => (ih p hp).1, spineOK_of_notSpecial8 (hR _ _ _ hr)⟩

/-- **Type preservation** (MetaRocq's `subject_reduction_eval`, `MR P/PCUICWcbvEval.v`): a typed
translation of a term that runs to a value gives a translation of the value typed at the same
type. -/
theorem srcEvalDC_typed8 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule)
    {n : Nat} {e v : Expr} (hev : SrcEvalDC Rule σ (SrcConv E B lps) n e v)
    {t T : Metalean.Expr ζ lps.length 0} (he : TrM E B lps .nil [] e t) (ht : E[.nil] ⊢ t : T) :
    ∃ tv, TrM E B lps .nil [] v tv ∧ E[.nil] ⊢ tv : T ∧ E[.nil] ⊢ t ≡ tv : T := by
  obtain ⟨tv, h1, h2⟩ := (srcEvalDC_sound8 henv hE hsub hhc hR hH hev).1 he ht
  exact ⟨tv, h1, h2.right, h2⟩

/-- **The components of a constructor value are typed**: a typed translation of a term that runs to
a constructor spine gives typed translations of the spine's arguments (the static typed terms and
types of a constructor value's components). Counterpart: MetaRocq's `subject_reduction_eval`
followed by MetaRocq's inversion of `type_Construct` applied to arguments (MetaRocq's
`PCUICInversion`). -/
theorem srcEvalDC_ctor_fields8 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule)
    {n : Nat} {e : Expr} {c : Name} {us : List Level} {cv : ConstructorVal} {vs : List Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (hev : SrcEvalDC Rule σ (SrcConv E B lps) n e (mkAppN (.const c us) vs.toArray))
    {t T : Metalean.Expr ζ lps.length 0} (he : TrM E B lps .nil [] e t) (ht : E[.nil] ⊢ t : T) :
    ∀ (i : Nat) a, vs[i]? = some a →
      ∃ (a₀ A : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] a a₀ ∧ E[.nil] ⊢ a₀ : A := by
  obtain ⟨tv, htv, htvT, -⟩ := srcEvalDC_typed8 henv hE hsub hhc hR hH hev he ht
  obtain ⟨ι, η, s, k, order, hB, -, -, -, hmo, -⟩ := henv.lookup_ctor (findDecl_sub hsub hc)
  obtain ⟨bs', hlen, hargs, hsat⟩ := TrM.special_inv hB rfl htv
  have hty := satTr_ctor_typed hmo hsat htvT
  intro i a ha
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, bs'[i]? = some a₀ := by
    have hi := (List.getElem?_eq_some_iff.mp ha).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨A, hA⟩ := hty a₀ (List.mem_of_getElem? ha₀)
  exact ⟨a₀, A, hargs i a a₀ ha ha₀, hA⟩

end EraseProof.Partial
