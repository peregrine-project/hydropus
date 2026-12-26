import EraseProof.Partial.SpineInv7

/-!
# The `quotMk` case of the fundamental lemma over `SrcEvalDC`

`fundC7_quotMk`: an erasure of a `Quot.mk` spine as a `quotMk` node satisfies `FundC7`. The typed
image of the static instance is the node `Expr.quotMk` (`SatTr.quotMk`), typed at a quotient type
(`Defeq.quotMk_inv`); a spine with more than three arguments has no typed image, since a quotient
type is no Π-type (`TypeEq.forallE_ne_quot`). The runs of the value instance are the `quotMk` rule
and the head rule (`srcEvalDC_quot_inv7`). A `quotMk` run evaluates the element; its run is matched
by the element's motive (`ih`), whose λ□ value is the λ□ value of the spine (the erasure of
`Quot.mk α r a` is the erasure of `a`). At a quotient type the function and inductive
clauses of the value relation are vacuous (the type is neither a Π-type nor an inductive type,
`ind_ne_quot7`), and the quotient clause relates the element's value to the λ□ value at the
quotient's carrier, which the `quotLift` case needs.

Counterpart: none in MetaRocq or CertiRocq (Rocq has no primitive quotients); the typed proof's
case is `erases_correct_quotMk` (`Simulation/Quot.lean`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **The `quotMk` case** (a `Quot.mk` spine with more than three arguments has no typed image),
relative to the head rule's own case at this erasure (`hhead`), to the closedness of the
declarations the semantics unfolds, of the η-expansions and of the rule instances (`hrule`, `hunf`,
`hpre`, `heta`), to the closed λ□ environment (`hL`) and to the scope of the element's erasure
(`hacl`, decidable). The value is related by the quotient clause of the value relation: the element's
value is related to the λ□ value at the quotient's carrier (by injectivity of the quotient type in
its model, the program's quotient names being bound to one entry, `ProgEnv.quot_head_unique`). -/
theorem fundC7_quotMk (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {c : Name} {qv : QuotVal} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {us : List Level}
    {α r a : Lean.Expr} {a' : LBTerm} {extra : List Lean.Expr} {extra' : List LBTerm}
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .ctor)
    (hlex : extra.length = extra'.length) (hacl : closedn Δ.length a' = true)
    (hhead : ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (instL γs (mkAppN (.const c us) ([α, r, a] ++ extra).toArray)) t₀ →
      E[.nil] ⊢ t₀ : T₀ →
      ∀ (v : Lean.Expr) (prems : List (Lean.Expr × Lean.Expr))
        (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (instL γ (mkAppN (.const c us) ([α, r, a] ++ extra).toArray)) v prems →
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) → (prems.map cs1).sum + 1 ≤ k →
      ∃ vb, LBEval defaultFlags L (substl γb (mkApps a' extra')) vb ∧
        ValRelC7 E B lps Rule σ C L (k - ((prems.map cs1).sum + 1)) T₀ v vb)
    (ih : FundC7 E B lps Rule σ C L K Γ Δ a a') :
    FundC7 E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) ([α, r, a] ++ extra).toArray)
      (mkApps a' extra') := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty v m hm hv
  have ht0 := ht
  rw [instL_mkAppN7] at ht hv
  obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
  rw [hk] at hB
  simp only [quotKindOf] at hB
  obtain ⟨bs', hlb, hargs, hsat⟩ := TrM.special_inv hB rfl ht
  cases hsat with
  | quotEta _ hlt => simp [quotArity] at hlb hlt; omega
  | @quotMk _ α₀ r₀ a₀ rest _ u hu =>
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons x rest' =>
        exfalso
        obtain ⟨⟨F, hf⟩, -⟩ := InstPre.appList_inv (as := rest') hty
        obtain ⟨A, B', hcf, -, -⟩ := hf.app_inv
        exact EraseProof.TypeEq.forallE_ne_quot hE .nil (Metalean.Defeq.quotMk_inv hcf)
    subst hrest
    obtain rfl : extra = [] := by
      apply List.eq_nil_of_length_eq_zero
      simpa using hlb
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlex.symm)
    simp only [Metalean.Expr.appList, List.foldl_nil] at hty
    obtain ⟨α₁, r₁, a₁, -, -, haT, hres⟩ := hty.quotMk_prem
    have ha₀ : TrM E B lps .nil [] (instL γs a) a₀ := hargs 2 _ _ (by simp) rfl
    rcases srcEvalDC_quot_inv7 hc (by rw [hk]; rfl) hv with
      ⟨-, α1, r1, a1, av, c1, has, rfl, hrun, rfl⟩ | ⟨hk2, -⟩ | ⟨prems, cs1, hr, hp, rfl⟩
    · simp only [List.append_nil, List.map_cons, List.map_nil, List.cons.injEq, and_true] at has
      obtain ⟨rfl, rfl, rfl⟩ := has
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
      have ha0c : LBnd 0 (instL γs a) := by simpa using trM_lbnd ha₀
      have hγa : LBnd 0 (instL γ a) := by
        have h1' := lbnd_of_instL γs a ha0c
        rw [hl1] at h1'
        exact lbnd_instL γ a (fun y hy => closed_lbnd (hγc y hy)) h1'
      obtain ⟨vb, hvb, hrel⟩ := ih k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ a₀ _ ha₀ haT.right av c1
        (by omega) hrun
      have hacl' : closedn γb.length a' = true := by
        have : γb.length = Δ.length := by have := hT.1; omega
        rw [this]; exact hacl
      have hvc : closedn 0 vb = true := LBEval.closed0 hL hvb (closedn_substl γb a' hγb hacl')
      refine ⟨vb, by simpa [mkApps] using hvb, ?_⟩
      obtain ⟨j, hj⟩ : ∃ j, j = k - (c1 + 1) := ⟨_, rfl⟩
      rw [← hj]
      cases j with
      | zero => exact valRelC7_zero
      | succ j =>
        rw [ValRelC7]
        refine .inr ⟨fun A Bd hcd => ?_, fun _ ι' η' s' ls ps is hi => ?_,
          fun θ u' α' r' cq kq hcq hcT => .inr ⟨c, us, qv, _, _, instL γs a, av, a₀, hc, hk, rfl,
            StaticOfC8.mk' (e := a) hrun.toD hl1 hlink, lbnd_closed ha0c,
            lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hrun.toD hγa), hvc,
            RecEval.LBEval.self hvb, ha₀, ?hat, ?hvr⟩,
          fun ι' η' s' ls ps is hi _ => (ind_ne_quot7 hE .nil (hi.symm.trans hres)).elim⟩
        · exfalso
          rcases hcd with rfl | h
          · exact EraseProof.TypeEq.forallE_ne_quot hE .nil hres
          · exact EraseProof.TypeEq.forallE_ne_quot hE .nil (h.symm.trans hres)
        · exact (ind_ne_quot7 hE .nil (hi.symm.trans hres)).elim
        case hat =>
          obtain rfl := henv.quot_head_unique hB hcq
          obtain ⟨rfl, hαα, -⟩ := Metalean.TypeEq.quot_inj hE .nil (hres.symm.trans hcT)
          exact (Metalean.TypeEq.ofDefEq hαα).conv haT.right
        case hvr =>
          obtain rfl := henv.quot_head_unique hB hcq
          obtain ⟨rfl, hαα, -⟩ := Metalean.TypeEq.quot_inj hE .nil (hres.symm.trans hcT)
          exact valRelC7_conv hE (Metalean.TypeEq.ofDefEq hαα) (valRelC7_mono (by omega) hrel)
    · rw [hk] at hk2; cases hk2
    · exact hhead k γs γ γb hT hR _ T₀ ht0 hty v prems cs1
        (by rw [instL_mkAppN7]; exact hr) hp hm

end

end EraseProof.Partial
