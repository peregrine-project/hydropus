import EraseProof.Partial.SoundFrag10
import EraseProof.Partial.Eta7
import EraseProof.Partial.ErasableWk10

/-!
# `SoundSubst8` at binders, statements

`Sound` (`SrcConv`) relates closed Lean terms through their typed translations in the empty
context. Under a binder the instances `instL as e` and `instL bs e` have open bodies, so the
induction of `soundSubst_fragM10` needs `Sound` on open terms in a context of bound locals,
`SoundOpen12` (PCUIC's `conv` in a context), with:

* the closed case (`soundOpen12_nil`: `SoundOpen12` in the empty context is `Sound`);
* reflexivity (`soundOpen12_refl`);
* the λ congruence with context conversion (`SoundOpen12Lam`: convertible domains, bodies
  `SoundOpen12` in the context extended by the first domain), a named premise;
* the closed leaves (`SoundOpen12Leaf`: closed `Sound`-related terms are `SoundOpen12` in every
  context; it needs strengthening of typing), a named premise.

Counterpart: PCUIC's `subst_conv` and `conv_ctx` (`PCUICConversion.v`, `PCUICContextConversion.v`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)

/-- **`Sound` on open terms**: every typed translation of `a` in the context is convertible to a
translation of `b` there, at its type. -/
def SoundOpen12 {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (a b : Lean.Expr) : Prop :=
  ∀ {t T : Metalean.Expr ζ lps.length n}, TrM E B lps Γ Δ a t → E[Γ] ⊢ t : T →
    ∃ t', TrM E B lps Γ Δ b t' ∧ E[Γ] ⊢ t ≡ t' : T

/-- **The λ congruence of `SoundOpen12`** (named premise): related domains and bodies related in
the context extended by the domain's translation give related λs. -/
def SoundOpen12Lam : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A A₂ b b₂ : Lean.Expr} {bi : BinderInfo}, E[Γ] ⊢ ok →
    SoundOpen12 E B lps Γ Δ A A₂ →
    (∀ A' : Metalean.Expr ζ lps.length n, TrM E B lps Γ Δ A A' → E[Γ] ⊢ A' typ →
      SoundOpen12 E B lps (Γ.snoc A') (Δ.pushLam none) b b₂) →
    SoundOpen12 E B lps Γ Δ (.lam x A b bi) (.lam x A₂ b₂ bi)

/-- **Closed leaves** (named premise): closed `Sound`-related terms are `SoundOpen12`-related in
every context of bound locals. -/
def SoundOpen12Leaf : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a b : Lean.Expr},
    ClosedE6 a → ClosedE6 b → SrcDefeq.Sound E B lps a b → E[Γ] ⊢ ok → SoundOpen12 E B lps Γ Δ a b

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- In the empty context `SoundOpen12` is `Sound`. -/
theorem soundOpen12_nil {a b : Lean.Expr} :
    SoundOpen12 E B lps .nil [] a b ↔ SrcDefeq.Sound E B lps a b := Iff.rfl

/-- Reflexivity. -/
theorem soundOpen12_refl {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {a : Lean.Expr} : SoundOpen12 E B lps Γ Δ a a :=
  fun ht hty => ⟨_, ht, hty⟩


/-- **The application congruence of `SoundOpen12`** at a head without a saturating binding
(`TrM.wf_app`; the context version of `SrcDefeq.app_tr_sound`). -/
theorem soundOpen12_app (hE : EnvWF E) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok) {f a f₂ a₂ : Lean.Expr}
    (hns : ¬ SpecialHead B f) (hf : SoundOpen12 E B lps Γ Δ f f₂)
    (ha : SoundOpen12 E B lps Γ Δ a a₂) :
    SoundOpen12 E B lps Γ Δ (.app f a) (.app f₂ a₂) := by
  intro t T he ht
  obtain ⟨f'', a'', hf', ha', rfl, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ := TrM.wf_app hE hΓ hns he ht
  obtain ⟨tf, htf, hdf⟩ := hf hf' hF
  obtain ⟨ta, hta, hda⟩ := ha ha' hA₁
  obtain ⟨t₂, ht₂, hred⟩ := TrM.apps htf (.cons hta .nil)
  have h1 : E[Γ] ⊢ .app f'' a'' ≡ .app tf ta : T :=
    DCong.defeq hE not_false (.app (.leaf hdf) (.leaf hda)) hΓ (DCong.CtxConv.refl hΓ) ht
  have hmk : mkAppN f₂ [a₂].toArray = .app f₂ a₂ := by rw [mkAppN_eq_foldl]; rfl
  rw [hmk] at ht₂
  exact ⟨t₂, ht₂, h1.trans (Metalean.WHRedS.defeq hE hΓ hred h1.right)⟩

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

theorem instLd_app12 (d : Nat) : ∀ (γ : List Lean.Expr) (f a : Lean.Expr),
    instLd d γ (.app f a) = .app (instLd d γ f) (instLd d γ a)
  | [], _, _ => rfl
  | x :: γ, f, a => instLd_app12 d γ (f.instantiate1' x d) (a.instantiate1' x d)

theorem instLd_const12 (d : Nat) {c : Name} {us : List Level} :
    ∀ γ : List Lean.Expr, instLd d γ (.const c us) = .const c us
  | [] => rfl
  | _ :: γ => instLd_const12 d γ

theorem instLd_mdata12 (d : Nat) {md : MData} : ∀ (γ : List Lean.Expr) (e : Lean.Expr),
    instLd d γ (.mdata md e) = .mdata md (instLd d γ e)
  | [], _ => rfl
  | x :: γ, e => instLd_mdata12 d γ (e.instantiate1' x d)

theorem instLd_closed12 {x : Lean.Expr} (hx : ClosedE6 x) (d : Nat) :
    ∀ γ : List Lean.Expr, instLd d γ x = x
  | [] => rfl
  | a :: γ => by
    show instLd d γ (x.instantiate1' a d) = x
    rw [hx.1 a d]
    exact instLd_closed12 hx d γ

/-- A bound variable at or above the depth: the entry of the substitution, or a bound variable. -/
theorem instLd_bvar_ge12 {γ : List Lean.Expr} (hγ : ∀ y ∈ γ, ClosedE6 y) (d i : Nat) :
    instLd d γ (.bvar (d + i)) = (instL γ (.bvar i)).liftLooseBVars' 0 d := by
  have h := instLd_lift7 d γ hγ (.bvar i)
  have hl : (Lean.Expr.bvar i).liftLooseBVars' 0 d = .bvar (d + i) := by
    simp [Lean.Expr.liftLooseBVars', Nat.add_comm]
  rw [hl] at h
  exact h

/-- **The fragment with λ binders**: bound variables, constants, closed terms, applications whose
instances' heads have no saturating binding, and λs. -/
def BFragL12 (B : Binds ζ) (as bs : List Lean.Expr) : Nat → Lean.Expr → Prop
  | _, .bvar _ => True
  | d, .app f x => ¬ SpecialHead B (instLd d as f) ∧ BFragL12 B as bs d f ∧ BFragL12 B as bs d x
  | d, .lam _ A b _ => BFragL12 B as bs d A ∧ BFragL12 B as bs (d + 1) b
  | _, e => ClosedE6 e

/-- **`SoundOpen12` of the instances on the fragment with λ binders**, relative to the λ
congruence (`SoundOpen12Lam`) and to the entries' relation in every well-formed context
(`hopen`). -/
theorem soundOpen_fragLG12 (hE : EnvWF E) (hLam : SoundOpen12Lam E B lps)
    {as bs : List Lean.Expr} (hlen : as.length = bs.length)
    (hcl : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ClosedE6 a ∧ ClosedE6 b)
    (hopen : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n},
        E[Γ] ⊢ ok → SoundOpen12 E B lps Γ Δ a b) :
    ∀ (e : Lean.Expr) (d : Nat) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok → BFragL12 B as bs d e →
      SoundOpen12 E B lps Γ Δ (instLd d as e) (instLd d bs e) := by
  have hcla : ∀ y ∈ as, ClosedE6 y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact (hcl i _ bs[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (hlen ▸ hi))).1
  have hclb : ∀ y ∈ bs, ClosedE6 y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact (hcl i as[i] _ (List.getElem?_eq_getElem (hlen ▸ hi)) (List.getElem?_eq_getElem hi)).2
  intro e
  induction e with
  | bvar j =>
    intro d n Γ Δ hΓ _
    by_cases hj : j < d
    · rw [instLd_bvar_lt7 hj, instLd_bvar_lt7 hj]
      exact soundOpen12_refl
    · obtain ⟨i, rfl⟩ : ∃ i, j = d + i := ⟨j - d, by omega⟩
      rw [instLd_bvar_ge12 hcla, instLd_bvar_ge12 hclb]
      by_cases hi : i < as.length
      · have hb : i < bs.length := hlen ▸ hi
        obtain ⟨hca, hcb⟩ := hcl i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hb)
        rw [instL_bvar hcla (List.getElem?_eq_getElem hi), instL_bvar hclb (List.getElem?_eq_getElem hb),
          hca.2, hcb.2]
        exact hopen i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hb) hΓ
      · rw [instL_bvar_ge (by omega), instL_bvar_ge (by omega), hlen]
        exact soundOpen12_refl
  | app f x ihf ihx =>
    intro d n Γ Δ hΓ ⟨hns, hf, hx⟩
    rw [instLd_app12, instLd_app12]
    intro t T h1 h2
    exact soundOpen12_app (Δ := Δ) hE hΓ hns (ihf d hΓ hf) (ihx d hΓ hx) h1 h2
  | lam y A b bi ihA ihb =>
    intro d n Γ Δ hΓ ⟨hA, hb⟩
    rw [instLd_lam, instLd_lam]
    intro t T h1 h2
    exact hLam (Δ := Δ) (x := y) (bi := bi) hΓ (ihA d hΓ hA)
      (fun A' _ hA'ty => ihb (d + 1) (.snoc hΓ hA'ty) hb) h1 h2
  | const c us =>
    intro d _ _ _ _ _
    rw [instLd_const12, instLd_const12]
    exact soundOpen12_refl
  | fvar | mvar | sort | forallE | letE | lit | mdata | proj =>
    intro d _ _ _ _ h
    rw [instLd_closed12 h, instLd_closed12 h]
    exact soundOpen12_refl

/-- **`SoundOpen12` of the instances on the fragment with λ binders**, relative to
`SoundOpen12Lam` and `SoundOpen12Leaf`. -/
theorem soundOpen_fragL12 (hE : EnvWF E) (hLam : SoundOpen12Lam E B lps)
    (hLeaf : SoundOpen12Leaf E B lps) {as bs : List Lean.Expr} (hlen : as.length = bs.length)
    (hent : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ClosedE6 a ∧ ClosedE6 b ∧ SrcDefeq.Sound E B lps a b) :
    ∀ (e : Lean.Expr) (d : Nat) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok → BFragL12 B as bs d e →
      SoundOpen12 E B lps Γ Δ (instLd d as e) (instLd d bs e) :=
  soundOpen_fragLG12 hE hLam hlen (fun i a b ha hb => ⟨(hent i a b ha hb).1, (hent i a b ha hb).2.1⟩)
    fun i a b ha hb _ _ _ hΓ => by
      obtain ⟨h1, h2, h3⟩ := hent i a b ha hb
      exact hLeaf h1 h2 h3 hΓ

/-- **`SoundSubst8` on the fragment with λ binders**, relative to `SoundOpen12Lam` and
`SoundOpen12Leaf`. -/
theorem soundSubst_fragL12 (hE : EnvWF E) (hLam : SoundOpen12Lam E B lps)
    (hLeaf : SoundOpen12Leaf E B lps) {as bs : List Lean.Expr} (hlen : as.length = bs.length)
    (hent : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ClosedE6 a ∧ ClosedE6 b ∧ SrcDefeq.Sound E B lps a b)
    (e : Lean.Expr) (he : BFragL12 B as bs 0 e) :
    SrcDefeq.Sound E B lps (instL as e) (instL bs e) :=
  soundOpen12_nil.mp (soundOpen_fragL12 hE hLam hLeaf hlen hent e 0 SrcDefeq.nil_ok he)

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}

/-- **The λ congruence of `SoundOpen12`** (`SoundOpen12Lam`): the domains' and bodies'
translations are related by `DCong` (definitional equality at the leaves, the body in the context
extended by the first domain), and the second body's translation is recovered in the context
extended by the second domain from its pre-translation (`PreTr.recover`), typed there by the
inversion of the λ's typing. -/
theorem soundOpen12Lam_of (henv : ProgEnv P ζ E B) (hE : EnvWF E) : SoundOpen12Lam E B lps := by
  intro n Γ Δ x A A₂ b b₂ bi hΓ hA hb t T he ht
  generalize hx : Lean.Expr.lam x A b bi = y at he
  cases he with
  | lam hAt hbt =>
    cases hx
    rename_i A' b'
    obtain ⟨Bt, -, hbty, hT⟩ := ht.lam_inv
    obtain ⟨u, hfa⟩ := hT.right
    obtain ⟨l₁, l₂, hAty, hBty, -⟩ := hfa.forallE_ty_inv
    obtain ⟨A₂', hA₂t, hAA⟩ := hA hAt hAty
    obtain ⟨b₂', hb₂t, hbb⟩ := hb A' hAt ⟨_, hAty⟩ hbt hbty
    have h1 : E[Γ] ⊢ Metalean.Expr.lam A' b' ≡ .lam A₂' b₂' : T :=
      DCong.defeq hE not_false (.lam (.leaf hAA) (.leaf hbb)) hΓ (DCong.CtxConv.refl hΓ) ht
    obtain ⟨B₂, -, hb₂ty, hT₂⟩ := h1.right.lam_inv
    obtain ⟨u₂, hfa₂⟩ := hT₂.right
    obtain ⟨l₃, l₄, hA₂ty, -, -⟩ := hfa₂.forallE_ty_inv
    have hb₂t' : TrM E B lps (Γ.snoc A₂') (Δ.pushLam none) b₂ b₂' :=
      InstPre.PreTr.recover henv.metaOrderOK (InstPre.PreTr.ofTrM hb₂t) (InstPre.Thin.id _)
        (.snoc hΓ ⟨_, hA₂ty⟩) ⟨B₂, by rw [Metalean.Expr.rename_id]; exact hb₂ty⟩
    exact ⟨_, .lam hA₂t hb₂t', h1⟩
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx


/-- **A closed leaf with a typed closed translation** is `SoundOpen12`-related to every
`Sound`-related term in every well-formed context: its translations there are congruent to the
weakening of the closed one (`TrM.dcong`, `trM_wkNilR`), and `Sound` is weakened along
the closed substitution (`Defeq.substitution`). -/
theorem soundOpen12_leafT12 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {a b : Lean.Expr} (hS : SrcDefeq.Sound E B lps a b)
    (htyp : ∃ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] a t₀ ∧ E[.nil] ⊢ t₀ : T₀) :
    SoundOpen12 E B lps Γ Δ a b := by
  intro t T he ht
  obtain ⟨t₀, T₀, he₀, ht₀⟩ := htyp
  have hord := fun c {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) s k o hb =>
    ctorOrder_metaOK10 (ι := ι) henv c η s k o hb
  have hς : E[Γ] ⊢ (fun v => v.elim0 : Metalean.Subst ζ lps.length 0 n) ⊣
      (.nil : Metalean.Ctx ζ lps.length 0 0) := fun v => v.elim0
  have ht₀w := ht₀.substitution hς
  rw [Metalean.Expr.subst_closed, Metalean.Expr.subst_closed] at ht₀w
  have he₀w := Middle.Feat.BrecOn.trM_wkNilR hord (Δ := Δ) hΓ he₀ ht₀w
  have hdc := TrM.dcong he he₀w (LocCong.refl _)
  have h1 : E[Γ] ⊢ t ≡ t₀.wkClosed : T :=
    DCong.defeq₂ hE hdc hΓ hΓ (DCong.CtxConv.refl hΓ) ⟨_, ht₀w⟩ ht
  obtain ⟨t₀', he₀', hd⟩ := hS he₀ ht₀
  have hdw := hd.substitution hς
  rw [Metalean.Expr.subst_closed, Metalean.Expr.subst_closed, Metalean.Expr.subst_closed] at hdw
  have he₀'w := Middle.Feat.BrecOn.trM_wkNilR hord (Δ := Δ) hΓ he₀' hdw.right
  exact ⟨_, he₀'w, h1.trans (Metalean.Defeq.retype hE hΓ hdw h1.right)⟩



/-- **The Π congruence of `SoundOpen12`** (as `soundOpen12Lam_of`, by `DCong.forallE`). -/
theorem soundOpen12_forallE (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {x : Name}
    {A A₂ b b₂ : Lean.Expr} {bi : BinderInfo} (hΓ : E[Γ] ⊢ ok)
    (hA : SoundOpen12 E B lps Γ Δ A A₂)
    (hb : ∀ A' : Metalean.Expr ζ lps.length n, TrM E B lps Γ Δ A A' → E[Γ] ⊢ A' typ →
      SoundOpen12 E B lps (Γ.snoc A') (Δ.pushLam none) b b₂) :
    SoundOpen12 E B lps Γ Δ (.forallE x A b bi) (.forallE x A₂ b₂ bi) := by
  intro t T he ht
  generalize hx : Lean.Expr.forallE x A b bi = y at he
  cases he with
  | forallE hAt hbt =>
    cases hx
    rename_i A' b'
    obtain ⟨l₁, l₂, hAty, hbty, -⟩ := ht.forallE_ty_inv
    obtain ⟨A₂', hA₂t, hAA⟩ := hA hAt hAty
    obtain ⟨b₂', hb₂t, hbb⟩ := hb A' hAt ⟨_, hAty⟩ hbt hbty
    have h1 : E[Γ] ⊢ Metalean.Expr.forallE A' b' ≡ .forallE A₂' b₂' : T :=
      DCong.defeq hE not_false (.forallE (.leaf hAA) (.leaf hbb)) hΓ (DCong.CtxConv.refl hΓ) ht
    obtain ⟨l₃, l₄, hA₂ty, hb₂ty, -⟩ := h1.right.forallE_ty_inv
    have hb₂t' : TrM E B lps (Γ.snoc A₂') (Δ.pushLam none) b₂ b₂' :=
      InstPre.PreTr.recover henv.metaOrderOK (InstPre.PreTr.ofTrM hb₂t) (InstPre.Thin.id _)
        (.snoc hΓ ⟨_, hA₂ty⟩) ⟨_, by rw [Metalean.Expr.rename_id]; exact hb₂ty⟩
    exact ⟨_, .forallE hA₂t hb₂t', h1⟩
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

/-- **The metadata congruence of `SoundOpen12`.** -/
theorem soundOpen12_mdata {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {d : MData} {a a₂ : Lean.Expr}
    (h : SoundOpen12 E B lps Γ Δ a a₂) : SoundOpen12 E B lps Γ Δ (.mdata d a) (.mdata d a₂) := by
  intro t T he ht
  generalize hx : Lean.Expr.mdata d a = y at he
  cases he with
  | mdata he' =>
    cases hx
    obtain ⟨t', ht', hd⟩ := h he' ht
    exact ⟨t', .mdata ht', hd⟩
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

/-- **`SoundSubst8` on the fragment with λ binders, at entries with typed closed translations**
(no premise): `SoundOpen12Lam` by `soundOpen12Lam_of`, the leaves by `soundOpen12_leafT12`. -/
theorem soundSubst_fragLT12 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {as bs : List Lean.Expr}
    (hlen : as.length = bs.length)
    (hent : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ClosedE6 a ∧ ClosedE6 b ∧ SrcDefeq.Sound E B lps a b ∧
        ∃ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] a t₀ ∧ E[.nil] ⊢ t₀ : T₀)
    (e : Lean.Expr) (he : BFragL12 B as bs 0 e) :
    SrcDefeq.Sound E B lps (instL as e) (instL bs e) :=
  soundOpen12_nil.mp (soundOpen_fragLG12 hE (soundOpen12Lam_of henv hE) hlen
    (fun i a b ha hb => ⟨(hent i a b ha hb).1, (hent i a b ha hb).2.1⟩)
    (fun i a b ha hb _ _ _ hΓ => soundOpen12_leafT12 henv hE hΓ (hent i a b ha hb).2.2.1
      (hent i a b ha hb).2.2.2)
    e 0 SrcDefeq.nil_ok he)


/-- **The fragment with binders**: `BFragL12` with Π-types and metadata. -/
def BFragP12 (B : Binds ζ) (as : List Lean.Expr) : Nat → Lean.Expr → Prop
  | _, .bvar _ => True
  | d, .app f x => ¬ SpecialHead B (instLd d as f) ∧ BFragP12 B as d f ∧ BFragP12 B as d x
  | d, .lam _ A b _ => BFragP12 B as d A ∧ BFragP12 B as (d + 1) b
  | d, .forallE _ A b _ => BFragP12 B as d A ∧ BFragP12 B as (d + 1) b
  | d, .mdata _ e => BFragP12 B as d e
  | _, e => ClosedE6 e

/-- **`SoundOpen12` of the instances on the fragment with binders**, relative to the entries'
relation in every well-formed context (`hopen`). -/
theorem soundOpen_fragP12 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {as bs : List Lean.Expr}
    (hlen : as.length = bs.length)
    (hcl : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ClosedE6 a ∧ ClosedE6 b)
    (hopen : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n},
        E[Γ] ⊢ ok → SoundOpen12 E B lps Γ Δ a b) :
    ∀ (e : Lean.Expr) (d : Nat) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok → BFragP12 B as d e →
      SoundOpen12 E B lps Γ Δ (instLd d as e) (instLd d bs e) := by
  have hcla : ∀ y ∈ as, ClosedE6 y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact (hcl i _ bs[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (hlen ▸ hi))).1
  have hclb : ∀ y ∈ bs, ClosedE6 y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact (hcl i as[i] _ (List.getElem?_eq_getElem (hlen ▸ hi)) (List.getElem?_eq_getElem hi)).2
  intro e
  induction e with
  | bvar j =>
    intro d n Γ Δ hΓ _
    by_cases hj : j < d
    · rw [instLd_bvar_lt7 hj, instLd_bvar_lt7 hj]
      exact soundOpen12_refl
    · obtain ⟨i, rfl⟩ : ∃ i, j = d + i := ⟨j - d, by omega⟩
      rw [instLd_bvar_ge12 hcla, instLd_bvar_ge12 hclb]
      by_cases hi : i < as.length
      · have hb : i < bs.length := hlen ▸ hi
        obtain ⟨hca, hcb⟩ := hcl i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hb)
        rw [instL_bvar hcla (List.getElem?_eq_getElem hi), instL_bvar hclb (List.getElem?_eq_getElem hb),
          hca.2, hcb.2]
        exact hopen i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hb) hΓ
      · rw [instL_bvar_ge (by omega), instL_bvar_ge (by omega), hlen]
        exact soundOpen12_refl
  | app f x ihf ihx =>
    intro d n Γ Δ hΓ ⟨hns, hf, hx⟩
    rw [instLd_app12, instLd_app12]
    intro t T h1 h2
    exact soundOpen12_app (Δ := Δ) hE hΓ hns (ihf d hΓ hf) (ihx d hΓ hx) h1 h2
  | lam y A b bi ihA ihb =>
    intro d n Γ Δ hΓ ⟨hA, hb⟩
    rw [instLd_lam, instLd_lam]
    intro t T h1 h2
    exact soundOpen12Lam_of henv hE (Δ := Δ) (x := y) (bi := bi) hΓ (ihA d hΓ hA)
      (fun A' _ hA'ty => ihb (d + 1) (.snoc hΓ hA'ty) hb) h1 h2
  | forallE y A b bi ihA ihb =>
    intro d n Γ Δ hΓ ⟨hA, hb⟩
    rw [instLd_forallE7, instLd_forallE7]
    intro t T h1 h2
    exact soundOpen12_forallE henv hE (Δ := Δ) (x := y) (bi := bi) hΓ (ihA d hΓ hA)
      (fun A' _ hA'ty => ihb (d + 1) (.snoc hΓ hA'ty) hb) h1 h2
  | mdata md e ih =>
    intro d n Γ Δ hΓ he
    rw [instLd_mdata12, instLd_mdata12]
    intro t T h1 h2
    exact soundOpen12_mdata (Δ := Δ) (ih d hΓ he) h1 h2
  | const c us =>
    intro d _ _ _ _ _
    rw [instLd_const12, instLd_const12]
    exact soundOpen12_refl
  | fvar | mvar | sort | letE | lit | proj =>
    intro d _ _ _ _ h
    rw [instLd_closed12 h, instLd_closed12 h]
    exact soundOpen12_refl

/-- **`SoundSubst8` on the fragment with binders (λ, Π, metadata), at entries with typed closed
translations** (no premise). -/
theorem soundSubst_fragPT12 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {as bs : List Lean.Expr}
    (hlen : as.length = bs.length)
    (hent : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ClosedE6 a ∧ ClosedE6 b ∧ SrcDefeq.Sound E B lps a b ∧
        ∃ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] a t₀ ∧ E[.nil] ⊢ t₀ : T₀)
    (e : Lean.Expr) (he : BFragP12 B as 0 e) :
    SrcDefeq.Sound E B lps (instL as e) (instL bs e) :=
  soundOpen12_nil.mp (soundOpen_fragP12 henv hE hlen
    (fun i a b ha hb => ⟨(hent i a b ha hb).1, (hent i a b ha hb).2.1⟩)
    (fun i a b ha hb _ _ _ hΓ => soundOpen12_leafT12 henv hE hΓ (hent i a b ha hb).2.2.1
      (hent i a b ha hb).2.2.2)
    e 0 SrcDefeq.nil_ok he)

end

end EraseProof.Partial
