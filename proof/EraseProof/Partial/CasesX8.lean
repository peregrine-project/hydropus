import EraseProof.Partial.CasesN8
import EraseProof.Partial.SpineInv7

/-!
# `casesOn` spines with extra arguments

`casesReduced` and `cases` erase a `casesOn` spine with arguments beyond its arity to the λ□ term
of the spine at the arity applied to the extra arguments' erasures. `fundC7_casesX8` extends the
motive from the spine at the arity (`h0`) to the extra arguments, by induction on them from the
right, as `fundC7_quotLiftX` does for quotients: a `casesOn` constant is a definition of Metalean
(`ProgEnv.lookup_def`), so no static instance of the spine is a special head
(`not_specialHead_cases8`) and the general application case applies; the runs of the spine
beyond its arity that are neither β nor `appCong` are instances of the head rule
(`srcEvalDC_cases_over_inv8`: the `casesOn` rules need exactly the arity, `eta` less).

Counterpart: CertiRocq's `preord_exp_app_compat`; MetaRocq's `erases_correct` at `mkApps` of a
`tCase`.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **The runs of a `casesOn` spine with an argument beyond its arity**: `beta`, `appCong` and the
head rule. -/
theorem srcEvalDC_cases_over_inv8 {c : Name} {us : List Level} {iv : InductiveVal}
    {as : List Lean.Expr} {e : Lean.Expr} {m : Nat} {v : Lean.Expr}
    (hcs : σ.casesOn? c = some iv) (hle : casesArity iv ≤ as.length)
    (h : SrcEvalDC Rule σ C m (.app (mkAppN (.const c us) as.toArray) e) v) :
    (∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      m = c1 + c2 + c3 + 1 ∧
      SrcEvalDC Rule σ C c1 (mkAppN (.const c us) as.toArray) (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 e a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) ∨
    (∃ (c1 c2 : Nat) (f' a' : Lean.Expr), m = c1 + c2 + 1 ∧ v = .app f' a' ∧
      SrcEvalDC Rule σ C c1 (mkAppN (.const c us) as.toArray) f' ∧ ¬ BlocksCong σ f' ∧
      SrcEvalDC Rule σ C c2 e a') ∨
    ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (.app (mkAppN (.const c us) as.toArray) e) v prems ∧
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ m = (prems.map cs1).sum + 1 := by
  obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
  have hsa : specialArity σ c = some (casesArity iv) := by
    unfold specialArity; rw [hd]; simp [hcs]
  generalize hx : Lean.Expr.app (mkAppN (.const c us) as.toArray) e = x at h
  cases h with
  | beta _ h1 h2 h3 => cases hx; exact .inl ⟨_, _, _, _, _, _, _, _, rfl, h1, h2, h3⟩
  | appCong _ h1 hnb h2 => cases hx; exact .inr (.inl ⟨_, _, _, _, rfl, rfl, h1, hnb, h2⟩)
  | head hr hp => subst hx; exact .inr (.inr ⟨_, _, hr, hp, rfl⟩)
  | zeta | proj | projProp | lit | mdata | delta | constAtom => cases hx
  | atom ha => subst hx; simp [SrcAtom] at ha
  | deltaRec hfd hdef hcn =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcn
    cases hcn
  | eta he =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar', har', hlt⟩ := SimCases.etaSpine?_lt he
    rw [hsa] at har'
    cases har'
    simp only [List.length_append, List.length_cons, List.length_nil] at hlt
    omega
  | casesIota hcs' hl | casesLitZero hcs' _ hl | casesLitSucc hcs' _ hl | casesProof hcs' hl =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcs'
    cases hcs'
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    omega
  | ctor hq | quotMk hq | quotLift hq | recIota hq | recIotaMut hq | recIotaNested hq =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hx
    rw [hd] at hq
    cases hq

/-- **No instance of a `casesOn` spine is a special head**: `casesOn` is a definition of
Metalean. -/
theorem not_specialHead_cases8 (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {c : Name}
    {iv : InductiveVal} (hcs : σ.casesOn? c = some iv) (us : List Level) (as : List Lean.Expr) :
    ¬ SpecialHead B (mkAppN (.const c us) as.toArray) := by
  obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub hd)
  rintro ⟨c', us', b, hfn, hb, hs⟩
  rw [SrcDefeq.getAppFn_mkAppN_const] at hfn
  cases hfn
  rw [hB] at hb; cases hb; cases hs


/-- **A `casesOn` spine with extra arguments** (the rules `cases` and `casesReduced` beyond the
arity): the motive of the spine at the arity (`h0`) and of the extra arguments (`ihx`) give the
motive of the spine with them, relative to the head rule's instances at the longer spines
(`hhead`). -/
theorem fundC7_casesX8 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {c : Name} {iv : InductiveVal} {us : List Level} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {args extra : List Lean.Expr} {tb : LBTerm} {extra' : List LBTerm}
    (hcs : σ.casesOn? c = some iv) (hle : casesArity iv ≤ args.length)
    (hlex : extra.length = extra'.length)
    (hxcl : ∀ a' ∈ extra', closedn Δ.length a' = true)
    (hhead : ∀ (es : List Lean.Expr) (es' : List LBTerm), es <+: extra → es' <+: extra' →
      es.length = es'.length →
      ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (instL γs (mkAppN (.const c us) (args ++ es).toArray)) t₀ →
      E[.nil] ⊢ t₀ : T₀ →
      ∀ (v : Lean.Expr) (prems : List (Lean.Expr × Lean.Expr))
        (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (instL γ (mkAppN (.const c us) (args ++ es).toArray)) v prems →
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) → (prems.map cs1).sum + 1 ≤ k →
      ∃ vb, LBEval defaultFlags L (substl γb (mkApps tb es')) vb ∧
        ValRelC7 E B lps Rule σ C L (k - ((prems.map cs1).sum + 1)) T₀ v vb)
    (h0 : FundC7 E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) args.toArray) tb)
    (ihx : ∀ (i : Nat) (x : Lean.Expr) (x' : LBTerm), extra[i]? = some x → extra'[i]? = some x' →
      FundC7 E B lps Rule σ C L K Γ Δ x x') :
    FundC7 E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) (args ++ extra).toArray)
      (mkApps tb extra') := by
  suffices H : ∀ (es : List Lean.Expr) (es' : List LBTerm), es <+: extra → es' <+: extra' →
      es.length = es'.length →
      FundC7 E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) (args ++ es).toArray)
        (mkApps tb es') from
    H extra extra' (List.prefix_refl _) (List.prefix_refl _) hlex
  intro es
  induction es using List.reverseRecOn with
  | nil =>
    intro es' _ _ hl
    obtain rfl : es' = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    have hn : mkApps tb ([] : List LBTerm) = tb := rfl
    rw [hn]
    simpa using h0
  | append_singleton es₀ e ih =>
    intro es' hp hp' hl
    obtain ⟨es₀', e', rfl⟩ : ∃ es₀' e', es' = es₀' ++ [e'] := by
      rcases es'.eq_nil_or_concat with h | ⟨l, x, h⟩
      · subst h; simp at hl
      · exact ⟨l, x, by simpa using h⟩
    have hl₀ : es₀.length = es₀'.length := by simpa using hl
    have hF := ih es₀' ((List.prefix_append es₀ [e]).trans hp)
      ((List.prefix_append es₀' [e']).trans hp') hl₀
    have he : extra[es₀.length]? = some e := by
      obtain ⟨t, ht⟩ := hp
      rw [← ht]; simp
    have he' : extra'[es₀.length]? = some e' := by
      obtain ⟨t, ht⟩ := hp'
      rw [← ht, hl₀]; simp
    have hEe := ihx _ e e' he he'
    have hecl : closedn Δ.length e' = true := hxcl e' (List.mem_of_getElem? he')
    have hsn : mkAppN (.const c us) (args ++ (es₀ ++ [e])).toArray =
        .app (mkAppN (.const c us) (args ++ es₀).toArray) e := by
      rw [← List.append_assoc, SrcDefeq.mkAppN_snoc]
    have hsn' : mkApps tb (es₀' ++ [e']) = .app (mkApps tb es₀') e' :=
      RecEval.mkApps_snoc tb es₀' e'
    have hh := hhead (es₀ ++ [e]) (es₀' ++ [e']) hp hp' hl
    rw [hsn, hsn'] at hh ⊢
    refine fundC7_appX hE hL hrule hunf hpre heta hF hEe
      (fun γs _ => by rw [instL_mkAppN7]; exact not_specialHead_cases8 henv hsub hcs us _) hecl
      (fun k _ γs γ γb hT hR t₀ T₀ ht hty v m hm hv hnβ hncg => ?_)
    have hin := instL_mkAppN7 (c := c) (us := us) γ (args ++ es₀)
    have hv' := hv
    rw [hin] at hv'
    rcases srcEvalDC_cases_over_inv8 hcs (by simp; omega) hv' with
      hb | hcg | ⟨prems, cs1, hr, hp1, rfl⟩
    · exact absurd (by rw [hin]; exact hb) hnβ
    · exact absurd (by rw [hin]; exact hcg) hncg
    · have hh' := hh k γs γ γb hT hR t₀ T₀
      simp only [instL_app, substl_app] at hh'
      exact hh' ht hty v prems cs1 (by rw [hin]; exact hr) hp1 hm


/-- **The alternative applied to erasable fields** (the named premise on the alternative of
`fundC7_casesReducedN_8`, at every erasure of an alternative with its motive): the static/value
alternative applied to `nf` erasable closed fields is simulated by the alternative's erasure
applied to `nf` boxes. At `nf = 0` it is the alternative's motive (`altAppC8_zero`). -/
def AltAppC8 (L : GlobalDeclarations) (K : Nat) : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {alt : Lean.Expr}
    {alt' : LBTerm} (nf : Nat), Erases E B lps σ Γ Δ alt alt' →
    FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt' →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
    ∀ (fs : List Lean.Expr), fs.length = nf → (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (mkAppN (instL γs alt) fs.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
    SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) fs.toArray) v →
    ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate nf .box))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb

/-- `AltAppC8` without fields: the alternative's motive. -/
theorem altAppC8_zero {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm}
    (hF : FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt') :
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
    ∀ (fs : List Lean.Expr), fs.length = 0 → (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (mkAppN (instL γs alt) fs.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
    SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) fs.toArray) v →
    ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate 0 .box))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb := by
  intro k hk γs γ γb hT hR fs hfs _ t₀ T₀ ht hty v c hc hv
  obtain rfl := List.eq_nil_of_length_eq_zero hfs
  have hnil : ∀ x : Lean.Expr, mkAppN x ([] : List Lean.Expr).toArray = x := by
    intro x; rw [mkAppN_eq_foldl]; rfl
  rw [hnil] at ht hv
  exact hF k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv

/-- **`casesReduced` at every erasure, with extra arguments** (the field `casesReduced` of
`FundC7Open`): relative to `SoundSubst8`, the rule's premises, the head rule's own case
(`HeadSimC7`) and `AltAppC8` (the alternative applied to erasable fields; at a constructor without
fields it holds, `altAppC8_zero`), with `natCtorsB`. The spine at the arity is
`fundC7_casesReducedN_8`, the extra arguments `fundC7_casesX8`. -/
theorem fundC7_casesReducedF8 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR' : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule) (hS : SoundSubst8 E B lps)
    (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    (hN : natCtorsB σ.decls = true)
    (hheadS : HeadSimC7 E B lps Rule σ (SrcConv E B lps) L)
    (hAA : AltAppC8 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K)
    {c : Name} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {alt : Lean.Expr}
    {alt' : LBTerm} {us : List Level} {maj : Lean.Expr} {pre extra : List Lean.Expr}
    {extra' : List LBTerm} (hcs : σ.casesOn? c = some iv) (hFE : FieldsErasable E B iv.name)
    (hctors : iv.ctors = [cn]) (hcn : findDecl σ.decls cn = some (.ctorInfo cv))
    (hix : (indexFields cv.numParams cv.type).all (·.isNone) = true)
    (hpl : pre.length = casesMajor iv) (herA : Erases E B lps σ Γ Δ alt alt')
    (hlex : extra.length = extra'.length)
    (herX : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      Erases E B lps σ Γ Δ a a')
    (ihA : FundC7S E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt')
    (ihX : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC7S E B lps Rule σ (SrcConv E B lps) L K Γ Δ a a') :
    FundC7S E B lps Rule σ (SrcConv E B lps) L K Γ Δ
      (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
      (mkApps alt' (List.replicate cv.numFields .box ++ extra')) := by
  intro hcl hok
  obtain ⟨hclA, hclX⟩ := AbsFV.closedn_mkApps.1 hcl
  have hFA := ihA hclA hok
  have hFX : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a →
      extra'[i]? = some a' → FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ a a' :=
    fun i a a' h1 h2 => ihX i a a' h1 h2
      (hclX a' (List.mem_append_right _ (List.mem_of_getElem? h2))) hok
  rw [RecEval.mkApps_append]
  have hX : ∀ (es : List Lean.Expr) (es' : List LBTerm), es <+: extra → es' <+: extra' →
      es.length = es'.length →
      Erases E B lps σ Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ es).toArray)
        (mkApps alt' (List.replicate cv.numFields .box ++ es')) := by
    intro es es' hp hp' hl
    refine Erases.casesReduced hcs hFE hctors hcn hix hpl herA hl fun i a a' h1 h2 => ?_
    obtain ⟨t, ht⟩ := hp
    obtain ⟨t', ht'⟩ := hp'
    refine herX i a a' ?_ ?_
    · rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1
    · rw [← ht', List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]; exact h2
  have he0 := hX [] [] (List.nil_prefix) (List.nil_prefix) rfl
  simp only [List.append_nil] at he0
  have h0 := fundC7_casesReducedN_8 (L := L) (K := K) henv hE hsub hhc hR' hH hS hcs hctors hcn
    (hnat_of_natCtorsB8 henv hsub hN hcs hctors) hFE hpl
    (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk =>
      hheadS he0 k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk)
    (hAA cv.numFields herA hFA)
  refine fundC7_casesX8 henv hE hsub hL hrule hunf hpre heta hcs
    (by simp [casesArity, hctors, hpl]) hlex
    (fun a' ha' => hclX a' (List.mem_append_right _ ha')) ?_ h0 hFX
  intro es es' hp hp' hl k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp1 hk
  have h := hheadS (hX es es' hp hp' hl) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp1 hk
  rw [RecEval.mkApps_append] at h
  exact h


/-- **The field `casesReduced` of `FundC8Open`** (the motive with the λ□ term's dependencies),
relative to the hypotheses of `fundC7_casesReducedF8`: the dependencies of the parts follow from
those of the application (`erasesDeps_mkApps8`). -/
theorem fundC8Open_casesReduced8 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR' : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule) (hS : SoundSubst8 E B lps)
    (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    (hN : natCtorsB σ.decls = true)
    (hheadS : HeadSimC7 E B lps Rule σ (SrcConv E B lps) L)
    (hAA : AltAppC8 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K)
    {c : Name} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {alt : Lean.Expr}
    {alt' : LBTerm} {us : List Level} {maj : Lean.Expr} {pre extra : List Lean.Expr}
    {extra' : List LBTerm} (hcs : σ.casesOn? c = some iv) (hFE : FieldsErasable E B iv.name)
    (hctors : iv.ctors = [cn]) (hcn : findDecl σ.decls cn = some (.ctorInfo cv))
    (hix : (indexFields cv.numParams cv.type).all (·.isNone) = true)
    (hpl : pre.length = casesMajor iv) (herA : Erases E B lps σ Γ Δ alt alt')
    (hlex : extra.length = extra'.length)
    (herX : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      Erases E B lps σ Γ Δ a a')
    (ihA : FundC8S E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt')
    (ihX : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC8S E B lps Rule σ (SrcConv E B lps) L K Γ Δ a a') :
    FundC8S E B lps Rule σ (SrcConv E B lps) L K Γ Δ
      (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
      (mkApps alt' (List.replicate cv.numFields .box ++ extra')) := by
  intro hcl hdeps hok
  obtain ⟨hdA, hdX⟩ := erasesDeps_mkApps8 hdeps
  exact fundC7_casesReducedF8 henv hE hsub hhc hR' hH hS hL hrule hunf hpre heta hN hheadS hAA
    hcs hFE hctors hcn hix hpl herA hlex herX (fun hc hok' => ihA hc hdA hok')
    (fun i a a' h1 h2 hc hok' => ihX i a a' h1 h2 hc
      (hdX a' (List.mem_append_right _ (List.mem_of_getElem? h2))) hok') hcl hok


/-- The field `casesReduced` of `FundC8Open` at the rule `SrcConv`, as a proposition. -/
def CasesReducedFieldD8 (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
    (L : GlobalDeclarations) (K : Nat) : Prop :=
  ∀ {c : Name} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {alt : Lean.Expr}
    {alt' : LBTerm} {us : List Level} {maj : Lean.Expr} {pre extra : List Lean.Expr}
    {extra' : List LBTerm} (_ : σ.casesOn? c = some iv) (_ : FieldsErasable E B iv.name)
    (_ : iv.ctors = [cn]) (_ : findDecl σ.decls cn = some (.ctorInfo cv))
    (_ : (indexFields cv.numParams cv.type).all (·.isNone) = true)
    (_ : pre.length = casesMajor iv) (_ : Erases E B lps σ Γ Δ alt alt')
    (_ : extra.length = extra'.length)
    (_ : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      Erases E B lps σ Γ Δ a a'),
    FundC8S E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt' →
    (∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC8S E B lps Rule σ (SrcConv E B lps) L K Γ Δ a a') →
    FundC8S E B lps Rule σ (SrcConv E B lps) L K Γ Δ
      (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
      (mkApps alt' (List.replicate cv.numFields .box ++ extra'))

/-- **`CasesReducedFieldD8` holds** under the hypotheses of `fundC8Open_casesReduced8`. -/
theorem casesReducedFieldD8_of8 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR' : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule) (hS : SoundSubst8 E B lps)
    (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    (hN : natCtorsB σ.decls = true)
    (hheadS : HeadSimC7 E B lps Rule σ (SrcConv E B lps) L)
    (hAA : AltAppC8 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    CasesReducedFieldD8 E B lps Rule σ L K :=
  fun hcs hFE hctors hcn hix hpl herA hlex herX ihA ihX =>
    fundC8Open_casesReduced8 henv hE hsub hhc hR' hH hS hL hrule hunf hpre heta hN hheadS hAA
      hcs hFE hctors hcn hix hpl herA hlex herX ihA ihX

end

end EraseProof.Partial
