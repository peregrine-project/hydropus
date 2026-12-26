import EraseProof.Partial.QuotLift7

/-!
# The `quotLift` case beyond the arity, over `SrcEvalDC`

`fundC7_quotLiftX`: an erasure by the `quotLift` rule of a `Quot.lift` spine with arguments beyond
its six satisfies `FundC7`, from the case at the arity (`fundC7_quotLift0`, here the hypothesis
`h0`) and the motives of the extra arguments, by induction on the extra arguments from the right:
the spine with one more argument is an application of the shorter spine, whose erasure is the λ□
application (`mkApps_snoc`). The typed image of the application is the application of the images
(`TrM.wf_app_quot`: Metalean's `saturate` applies the node to the arguments beyond the arity), so
the β and `appCong` runs are the general cases of the application (`fundC7_appG`);
the other runs of a quotient spine beyond its arity are instances of the head rule
(`srcEvalDC_quot_over_inv7`).

Counterpart: none in MetaRocq or CertiRocq (Rocq has no primitive quotients); the application
step is CertiRocq's `preord_exp_app_compat`.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **The application case by the typed image of the application**, without a condition on the
head: at a static instance whose typed image is the application of the images
of the function and the argument, the β and `appCong` runs are handled by the general β and
`appCong` cases; relative to the motive's conclusion at the other static instances
(`hspecial`: the head became a constructor, recursor or `casesOn` spine below its arity, whose
image is a saturated node or its η-expansion) and for the other runs (`hother`). -/
theorem fundC7_appG (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : FundC7 E B lps Rule σ C L K Γ Δ f fb) (ha : FundC7 E B lps Rule σ C L K Γ Δ a ab)
    (hspecial : ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      (¬ ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
        TrM E B lps .nil [] (instL γs f) h' ∧ TrM E B lps .nil [] (instL γs a) a₀') →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (hab : closedn Δ.length ab = true)
    (hother : ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      (¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
        c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) →
      (¬ ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
        SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a') →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb) :
    FundC7 E B lps Rule σ C L K Γ Δ (.app f a) (.app fb ab) := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty v c hc hv
  rw [instL_app] at ht hv
  rw [substl_app]
  by_cases hsp' : ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
      TrM E B lps .nil [] (instL γs f) h' ∧ TrM E B lps .nil [] (instL γs a) a₀'
  swap
  · exact hspecial k hkK γs γ γb hT hR t₀ T₀ ht hty hsp' v c hc hv
  by_cases hβ : ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v
  · obtain ⟨c1, c2, c3, x, A', b, a', bi, rfl, h1, h2, h3⟩ := hβ
    obtain ⟨hl1, hl2, hRe⟩ := hR
    have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
        ∀ y ∈ l, Q y := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact h j _ (List.getElem?_eq_getElem hj)
    have hγc : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe j y₀ y yb hy₀ hy hyb).2.2.1
    have hγb : ∀ y ∈ γb, closedn 0 y = true := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
    have hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
        StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x :=
        fun i x₀ x hx₀ hx => by
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ⟨(hRe i x₀ x xb hx₀ hx hxb).1, (hRe i x₀ x xb hx₀ hx hxb).2.1,
        (hRe i x₀ x xb hx₀ hx hxb).2.2.1⟩
    have hab' : closedn γb.length ab = true := by
      have : γb.length = Δ.length := by have := hT.1; omega
      rw [this]; exact hab
    have hγa : LBnd 0 (instL γ a) := by
      have h0 : LBnd 0 (instL γs a) := by
        have := trM_lbnd ht
        simp only [List.countP_nil, LBnd] at this
        exact this.2
      have h1' := lbnd_of_instL γs a h0
      rw [hl1] at h1'
      exact lbnd_instL γ a (fun y hy => closed_lbnd (hγc y hy)) h1'
    exact fundC7_betaG hE
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        hf k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        ha k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      hl1 hlink (fun _ hv => lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hv hγa))
      (fun _ hev => LBEval.closed0 hL hev (closedn_substl γb ab hγb hab')) ht hty hsp' h1 h2 h3 hc
  · by_cases hcg : ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
        SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a'
    · obtain ⟨c1, c2, f', a', rfl, rfl, h1, hnb, h2⟩ := hcg
      exact fundC7_appCongG hE
        (fun t₀ T₀ ht' hty' v' c' hc' hv' => hf k hkK γs γ γb hT hR t₀ T₀ ht' hty' v' c' hc' hv')
        (fun t₀ T₀ ht' hty' v' c' hc' hv' => ha k hkK γs γ γb hT hR t₀ T₀ ht' hty' v' c' hc' hv')
        ht hty hsp' h1 hnb h2 hc
    · exact hother k hkK γs γ γb hT hR t₀ T₀ ht hty v c hc hv hβ hcg

/-- **The `quotLift` case beyond the arity**, from the case at the arity (`h0`), the motives of
the extra arguments (`ihx`), the scope of their erasures (`hxcl`, decidable) and the head rule's
own case at the spines of every length (`hhead`). -/
theorem fundC7_quotLiftX (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {c : Name} {qv : QuotVal} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {us : List Level}
    {α r β f h q : Lean.Expr} {f' q' : LBTerm} {extra : List Lean.Expr} {extra' : List LBTerm}
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .lift)
    (hlex : extra.length = extra'.length)
    (hxcl : ∀ a' ∈ extra', closedn Δ.length a' = true)
    (hhead : ∀ (es : List Lean.Expr) (es' : List LBTerm), es <+: extra → es' <+: extra' →
      es.length = es'.length →
      ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil []
        (instL γs (mkAppN (.const c us) ([α, r, β, f, h, q] ++ es).toArray)) t₀ →
      E[.nil] ⊢ t₀ : T₀ →
      ∀ (v : Lean.Expr) (prems : List (Lean.Expr × Lean.Expr))
        (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (instL γ (mkAppN (.const c us) ([α, r, β, f, h, q] ++ es).toArray)) v prems →
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) → (prems.map cs1).sum + 1 ≤ k →
      ∃ vb, LBEval defaultFlags L (substl γb (mkApps f' (q' :: es'))) vb ∧
        ValRelC7 E B lps Rule σ C L (k - ((prems.map cs1).sum + 1)) T₀ v vb)
    (h0 : FundC7 E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) [α, r, β, f, h, q].toArray)
      (mkApps f' [q']))
    (ihx : ∀ (i : Nat) (x : Lean.Expr) (x' : LBTerm), extra[i]? = some x → extra'[i]? = some x' →
      FundC7 E B lps Rule σ C L K Γ Δ x x') :
    FundC7 E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) ([α, r, β, f, h, q] ++ extra).toArray)
      (mkApps f' (q' :: extra')) := by
  suffices H : ∀ (es : List Lean.Expr) (es' : List LBTerm), es <+: extra → es' <+: extra' →
      es.length = es'.length →
      FundC7 E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) ([α, r, β, f, h, q] ++ es).toArray)
        (mkApps f' (q' :: es')) from
    H extra extra' (List.prefix_refl _) (List.prefix_refl _) hlex
  intro es
  induction es using List.reverseRecOn with
  | nil =>
    intro es' _ _ hl
    obtain rfl : es' = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    exact h0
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
    have hsn : mkAppN (.const c us) ([α, r, β, f, h, q] ++ (es₀ ++ [e])).toArray =
        .app (mkAppN (.const c us) ([α, r, β, f, h, q] ++ es₀).toArray) e := by
      rw [← List.append_assoc, SrcDefeq.mkAppN_snoc]
    have hsn' : mkApps f' (q' :: (es₀' ++ [e'])) = .app (mkApps f' (q' :: es₀')) e' :=
      RecEval.mkApps_snoc f' (q' :: es₀') e'
    have hh := hhead (es₀ ++ [e]) (es₀' ++ [e']) hp hp' hl
    rw [hsn, hsn'] at hh ⊢
    obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
    rw [hk] at hB
    simp only [quotKindOf] at hB
    refine fundC7_appG hE hL hrule hunf hpre heta hF hEe
      (fun k _ γs γ γb hT hR t₀ T₀ ht hty hnd v m hm hv => ?_) hecl
      (fun k _ γs γ γb hT hR t₀ T₀ ht hty v m hm hv hnβ hncg => ?_)
    · exfalso
      apply hnd
      rw [instL_mkAppN7] at ht
      obtain ⟨f₁, a₁, h1, h2, rfl, -, -⟩ := TrM.wf_app_quot hB (by simp [quotArity]) ht hty
      exact ⟨f₁, a₁, rfl, by rw [instL_mkAppN7]; exact h1, h2⟩
    · have hin := instL_mkAppN7 (c := c) (us := us) γ ([α, r, β, f, h, q] ++ es₀)
      have hv' := hv
      rw [hin] at hv'
      rcases srcEvalDC_quot_over_inv7 hc (by rw [hk]; rfl) (by simp) hv' with
        hb | hcg | ⟨prems, cs1, hr, hp1, rfl⟩
      · exact absurd (by rw [hin]; exact hb) hnβ
      · exact absurd (by rw [hin]; exact hcg) hncg
      · have hh' := hh k γs γ γb hT hR t₀ T₀
        simp only [instL_app, substl_app] at hh'
        exact hh' ht hty v prems cs1 (by rw [hin]; exact hr) hp1 hm

end

end EraseProof.Partial
