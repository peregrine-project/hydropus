import NaturalModel.Norm.Norm1Ty

/-!
# Reflection and reification

`TyU.reflect_reify`: by induction on the reducibility derivation, neutrals at a reducible type
are elements (reflect), elements have normal forms at every renaming (reify), and the type
itself has normal forms at its sort (reify of types). Reify at a proposition returns the
marker of the proposition's normal form (`Nf.marker`); reify at a Π-type extends the context by
the normal form of the domain, reflects the fresh variable and η-expands (`Nf.lam`).

`Ty.reflect_reify` instantiates the universes by strong induction on the closed level.
-/

namespace NaturalModel.Norm

open Metalean

variable {ζ : Sigs}

/-! ## Syntactic lemmas -/

theorem ren_inst {m n : Nat} (ρ : Ren m n) (B : Expr ζ 0 (m + 1)) (a : Expr ζ 0 m) :
    ren ρ (B.inst a) = (B.subst (renS ρ).lift).inst (ren ρ a) :=
  Expr.inst_subst _ _ _

theorem ren_wkFrom {m : Nat} (e : Expr ζ 0 m) : ren (Ren.wkFrom m) e = e.wk := by
  show e.subst (fun v => .var (Ren.wkFrom m v)) = _
  rw [Expr.subst_vars]
  rfl

theorem cod_wk_last {n m : Nat} (B : Expr ζ 0 (n + 1)) (ρ : Ren n m) :
    cod B (Ren.comp (Ren.wkFrom m) ρ) (.var (Fin.last m)) = B.subst (renS ρ).lift := by
  have h : (renS (Ren.comp (Ren.wkFrom m) ρ) : Subst ζ 0 n (m + 1)).lift =
      ((renS ρ).lift).rename (Ren.wkFrom m) := by
    funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.rename, Ren.wkFrom]
    | cast v => simp [Subst.rename, renS, Ren.comp, Ren.wkFrom, Expr.wk, Expr.wkFrom]
  rw [cod, h, ← Expr.subst_rename]
  exact Expr.inst_wkFrom_last _

/-- The weakening renaming is typed. -/
theorem TRen.wk {E : Env ζ} {m : Nat} {Δ : Ctx ζ 0 0 m} {A : Expr ζ 0 m}
    (h : E[Δ.snoc A] ⊢ ok) : TRen E (Δ.snoc A) Δ (Ren.wkFrom m) where
  wf := h
  get v := by
    rw [ren_wkFrom]
    simp [Ren.wkFrom]


section
variable {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n}

/-- A neutral function applied to an argument with normal forms is neutral. -/
theorem NeK.app {f a A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} (hf : NeK E Γ (.forallE A B) f)
    (ha : NfK E Γ A a) : NeK E Γ (B.inst a) (.app f a) := by
  intro m Δ ρ hρ
  obtain ⟨f', hf', hff'⟩ := hf Δ ρ hρ
  obtain ⟨a', ha', haa'⟩ := ha Δ ρ hρ
  have hne := Ne.app (B := B.subst (renS ρ).lift) hf' ha'
  obtain ⟨_, hu⟩ := hff'.regular
  obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hu
  have hty : E[Δ] ⊢ (B.subst (renS ρ).lift).inst (ren ρ a) ≡
      (B.subst (renS ρ).lift).inst a' typ := TypeEq.inst_congr (.ofDefEq hB) haa'
  refine ⟨.app f' a', ?_, ?_⟩
  · rw [ren_inst]; exact hne.convTE hty.symm
  · rw [ren_app, ren_inst]
    exact .appDF hA hB hff' haa' (Defeq.inst_congr hB haa')

theorem NeK.toNfK_sort {A : Expr ζ 0 n} {l : Level 0} (h : NeK E Γ (.sort l) A) :
    NfK E Γ (.sort l) A := by
  intro m Δ ρ hρ
  obtain ⟨e, he, hAe⟩ := h Δ ρ hρ
  exact ⟨e, .neSort he, hAe⟩

theorem nfK_sort (hE : EnvWF E) {l l' : Level 0} (h : E[Γ] ⊢ .sort l : .sort l') :
    NfK E Γ (.sort l') (.sort l) := by
  intro m Δ ρ hρ
  exact ⟨.sort l, (Nf.sort l).convTE (Defeq.uniqTy hE hρ.wf .sortDF (hρ.defeq h)), hρ.defeq h⟩

end

/-- Reflection, reification of elements and reification of the type. -/
def RR (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (T : Expr ζ 0 n) (P : Expr ζ 0 n → Prop) :
    Prop :=
  (∀ e, NeK E Γ T e → P e) ∧ (∀ t, P t → NfK E Γ T t) ∧
    ∀ l, E[Γ] ⊢ T : .sort l → NfK E Γ (.sort l) T

theorem TyU.reflect_reify {E : Env ζ} (hE : EnvWF E) {K : Nat}
    {U : ∀ l : Level 0, lev l < K → ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Prop}
    (hU : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A : Expr ζ 0 n),
      E[Γ] ⊢ ok → E[Γ] ⊢ A : .sort l → U l hl Γ A → NfK E Γ (.sort l) A)
    (hUr : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A : Expr ζ 0 n),
      E[Γ] ⊢ ok → NeK E Γ (.sort l) A → U l hl Γ A)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Prop}
    (h : TyU E K U Γ T P) (hΓ : E[Γ] ⊢ ok) : RR E Γ T P := by
  induction h with
  | prop hT hN hP =>
    refine ⟨fun e he => (hP e).2 (he.typed hΓ), fun t ht => ?_, fun l hl => ?_⟩
    · have htT := (hP t).1 ht
      intro m Δ ρ hρ
      obtain ⟨p', hp', hpp'⟩ := hN Δ ρ hρ
      have htρ : E[Δ] ⊢ ren ρ t : ren ρ _ := hρ.defeq htT
      have hTρ : E[Δ] ⊢ ren ρ _ : .prop := hρ.defeq hT
      have hm : E[Δ] ⊢ marker E Δ p' : p' := marker_typed ((TypeEq.ofDefEq hpp').conv htρ)
      exact ⟨marker E Δ p', (Nf.marker hp' hm).convTE (.ofDefEq hpp'.symm),
        .proofIrrel hTρ htρ ((TypeEq.ofDefEq hpp').symm.conv hm)⟩
    · have hl' := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hT hl)
      subst hl'
      exact hN
  | ne hl hN hP =>
    refine ⟨fun e he => (hP e).2 he, fun t ht => ?_, fun l' hl' => ?_⟩
    · have ht' := (hP t).1 ht
      intro m Δ ρ hρ
      obtain ⟨e, he, hte⟩ := ht' Δ ρ hρ
      obtain ⟨A, hA, hTA⟩ := hN Δ ρ hρ
      exact ⟨e, (Nf.neNe hl hA (he.conv hTA)).conv hTA.symm, hte⟩
    · have hll := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ (hN.typed hΓ) hl')
      subst hll
      exact hN.toNfK_sort
  | univ l hl hT hP =>
    refine ⟨fun e he => (hP e).2 ⟨hT.conv (he.typed hΓ), hUr l hl _ e hΓ (he.convTy hT)⟩,
      fun A hA => ?_, fun l' hl' => ?_⟩
    · obtain ⟨hA1, hA2⟩ := (hP A).1 hA
      exact (hU l hl _ A hΓ hA1 hA2).convTy hT.symm
    · have D := TypeEq.defeq_of_sort hE hΓ hT hl'
      exact (nfK_sort hE D.right).sat D.symm
  | @pi n Γ T A B l₂ P PA PB hl hT hB hA hBc hP ihA ihB =>
    obtain ⟨⟨l₁, hAty⟩, _⟩ := forallE_typ_inv hT
    have dom : ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
        ∃ A', Nf E Δ A' (.sort l₁) ∧ E[Δ] ⊢ ren ρ A ≡ A' : .sort l₁ := by
      intro m Δ ρ hρ
      have := (ihA Δ ρ hρ hρ.wf).2.2 l₁ (hρ.defeq hAty) Δ Ren.id (TRen.id hρ.wf)
      simp only [ren_id_eq, ren_sort] at this
      exact this
    have var : ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m) (A' : Expr ζ 0 m),
        TRen E Δ Γ ρ → E[Δ.snoc A'] ⊢ ok → E[Δ] ⊢ ren ρ A ≡ A' : .sort l₁ →
        PA (Δ.snoc A') (Ren.comp (Ren.wkFrom m) ρ) (.var (Fin.last m)) := by
      intro m Δ ρ A' hρ hok hAA'
      refine (ihA _ _ ((TRen.wk hok).comp hρ) hok).1 _ ?_
      have h0 : NeK E (Δ.snoc A') ((Δ.snoc A').get (Fin.last m)) (.var (Fin.last m)) :=
        NeK.var _
      rw [Ctx.get_last] at h0
      refine h0.convTy ?_
      rw [← ren_ren, ren_wkFrom]
      exact .ofDefEq (hAA'.symm.wk A')
    have hB₁ : ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m) (A' : Expr ζ 0 m),
        TRen E Δ Γ ρ → E[Δ] ⊢ ren ρ A ≡ A' : .sort l₁ →
        E[Δ.snoc A'] ⊢ B.subst (renS ρ).lift : .sort l₂ := by
      intro m Δ ρ A' hρ hAA'
      exact Defeq.snocConvTy (.ofDefEq hAA') (hB.substitution (SubstWF.lift ⟨_, hAty⟩ hρ.substWF))
    refine ⟨fun e he => ?_, fun f hf => ?_, fun l hTl => ?_⟩
    · refine (hP e).2 ⟨he.typed hΓ, fun Δ ρ a hρ ha => ?_⟩
      refine (ihB Δ ρ a hρ ha hρ.wf).1 _ ?_
      have hf' : NeK E Δ (.forallE (ren ρ A) (B.subst (renS ρ).lift)) (ren ρ e) :=
        (he.mono hρ).convTy (hρ.typeEq hT)
      exact hf'.app ((ihA Δ ρ hρ hρ.wf).2.1 a ha)
    · obtain ⟨hfty, hk⟩ := (hP f).1 hf
      intro m Δ ρ hρ
      obtain ⟨A', hA'nf, hAA'⟩ := dom Δ ρ hρ
      have hok : E[Δ.snoc A'] ⊢ ok := hρ.wf.snoc ⟨_, hAA'.right⟩
      have hw := (TRen.wk hok).comp hρ
      have hx := var Δ ρ A' hρ hok hAA'
      obtain ⟨b, hbnf, hbb⟩ := (ihB _ _ _ hw hx hok).2.1 _ (hk _ _ _ hw hx) _ Ren.id
        (TRen.id hok)
      simp only [ren_id_eq, cod_wk_last] at hbnf hbb
      rw [← ren_ren, ren_wkFrom] at hbb
      have hB' := hB₁ Δ ρ A' hρ hAA'
      have hTeq : E[Δ] ⊢ ren ρ T ≡ .forallE A' (B.subst (renS ρ).lift) typ :=
        (hρ.typeEq hT).trans (.ofDefEq (.forallEDF hAA'
          (hB.substitution (SubstWF.lift ⟨_, hAty⟩ hρ.substWF)) hB'))
      refine ⟨.lam A' b, (Nf.lam hA'nf hB' hl hbnf).convTE hTeq.symm, ?_⟩
      have hfPi : E[Δ] ⊢ ren ρ f : .forallE A' (B.subst (renS ρ).lift) :=
        hTeq.conv (hρ.defeq hfty)
      have hwk : E[Δ.snoc A'] ⊢ (ren ρ f).wk :
          .forallE A'.wk ((B.subst (renS ρ).lift).wkFrom m) := by
        have h := hfPi.wk A'
        rwa [show (Expr.forallE A' (B.subst (renS ρ).lift)).wk = _ from
          Expr.wkFrom_forallE (Nat.le_refl _) _ _] at h
      have heta := Defeq.eta hAA'.right hB' (hAA'.right.wk A') hwk hfPi
      have hlam : E[Δ] ⊢ .lam A' (.app (ren ρ f).wk (.var (Fin.last m))) ≡ .lam A' b :
          .forallE A' (B.subst (renS ρ).lift) := .lamDF hAA'.right hB' hB' hbb hbb
      exact hTeq.symm.conv (heta.symm.trans hlam)
    · intro m Δ ρ hρ
      obtain ⟨A', hA'nf, hAA'⟩ := dom Δ ρ hρ
      have hok : E[Δ.snoc A'] ⊢ ok := hρ.wf.snoc ⟨_, hAA'.right⟩
      have hw := (TRen.wk hok).comp hρ
      have hx := var Δ ρ A' hρ hok hAA'
      have hB' := hB₁ Δ ρ A' hρ hAA'
      obtain ⟨B', hB'nf, hBB'⟩ := (ihB _ _ _ hw hx hok).2.2 l₂ (by rw [cod_wk_last]; exact hB')
        _ Ren.id (TRen.id hok)
      simp only [ren_id_eq, cod_wk_last] at hB'nf hBB'
      have hTeq : E[Δ] ⊢ ren ρ T ≡ .forallE A' B' typ :=
        (hρ.typeEq hT).trans ((TypeEq.ofDefEq (.forallEDF hAA'
          (hB.substitution (SubstWF.lift ⟨_, hAty⟩ hρ.substWF)) hB')).trans
          (.ofDefEq (.forallEDF hAA'.right hBB' hBB')))
      have D := TypeEq.defeq_of_sort hE hρ.wf hTeq (hρ.defeq hTl)
      have hs := Defeq.uniqTy hE hρ.wf (.forallEDF hAA'.right hBB'.right hBB'.right) D.right
      exact ⟨_, (Nf.pi hA'nf hB'nf).convTE hs, D⟩

/-- Reflection and reification for `Ty`, by strong induction on the closed level. -/
theorem Ty.reflect_reify {E : Env ζ} (hE : EnvWF E) (K : Nat) :
    ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Prop},
      Ty E K Γ T P → E[Γ] ⊢ ok → RR E Γ T P := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro n Γ T P h hΓ
    rw [Ty_eq] at h
    refine h.reflect_reify hE (fun l hl _ Γ A hΓ hA ⟨_, hP⟩ => (ih (lev l) hl hP hΓ).2.2 l hA)
      (fun l hl _ Γ A hΓ hA => ?_) hΓ
    by_cases hl0 : l = .zero
    · subst hl0
      exact ⟨_, by rw [Ty_eq]; exact .prop (hA.typed hΓ) hA.toNfK_sort fun _ => Iff.rfl⟩
    · exact ⟨_, by rw [Ty_eq]; exact .ne hl0 hA fun _ => Iff.rfl⟩

end NaturalModel.Norm
