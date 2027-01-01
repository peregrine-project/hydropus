import NaturalModel.Er.Gen.KleeneReal

/-!
# Types of data of the source, and accepted programs realize Lean elements

* `Data`, `Data.OK`: a Lean type as a type of data of the source, and what it must satisfy in each model with the laws of the tower.
* `Denotes`: a closed source term is a Lean element, in each set model of the environment. Its rules follow the source.
* `Denoted`: `Denotes` together with `Data.OK`, the form to state by itself. `Denotes` alone says nothing if a type of data has no
  realizers (`denotes_vacuous`).
* `Rz.alpha`: realizers do not depend on binder names.
* `realizes_checked`: **each program that the check accepts realizes the Lean element that its source is.**
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final)
open NaturalModel.Struct3 NaturalModel.E4

namespace KleeneReal
universe u
open NaturalModel.Struct3.Anon (an anL mapLenvA)
open NaturalModel.SetModel.Real (Plain)
open NaturalModel.E4.Gen
open NaturalModel.Struct3.BlockKB (MR SR)
open Lean (ConstantInfo)

variable {ζ : Sigs} {E : Env ζ} {ι : Type}

/-! ## The syntactic types -/

/-- The type expression. -/
def tm (T : ι → Expr ζ 0 0) : STy ι → Expr ζ 0 0
  | .data i => T i
  | .arr σ τ => .forallE (tm T σ) (tm T τ).wk

section sem
variable {M : StructModel.{u}} {H : HeadSem ζ M} {T : ι → Expr ζ 0 0}

theorem tm_sem (hE : EnvWF E) (HS : HeadSound E M H ν0) (hT : ∀ i, E[.nil] ⊢ T i : .sort (.succ .zero)) : ∀ σ : STy ι,
    (∃ l, E[.nil] ⊢ tm T σ : .sort l) ∧
      M.decode (den E M H ν0 .nil (tm T σ) Fin.elim0) = ty (fun i => M.decode (den E M H ν0 .nil (T i) Fin.elim0)) σ
  | .data i => ⟨⟨_, hT i⟩, rfl⟩
  | .arr σ τ => by
    obtain ⟨⟨l, h1⟩, e1⟩ := tm_sem hE HS hT σ
    obtain ⟨⟨l', h2⟩, e2⟩ := tm_sem hE HS hT τ
    have hw : E[Ctx.nil.snoc (tm T σ)] ⊢ (tm T τ).wk : .sort l' := by
      have h := h2.wk (tm T σ)
      rwa [show (Expr.sort l' : Expr ζ 0 0).wk = .sort l' by simp [Expr.wk]] at h
    have hok : E[Ctx.nil.snoc (tm T σ)] ⊢ ok := .snoc .nil ⟨_, h1⟩
    refine ⟨⟨_, .forallEDF h1 hw hw⟩, ?_⟩
    show M.decode (den E M H ν0 .nil (.forallE _ _) _) = _
    rw [den_forallE_eq hE hok hw, M.decode_tyVal]
    have e3 : ∀ x : M.Obj, den E M H ν0 (Ctx.nil.snoc (tm T σ)) (tm T τ).wk (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 x) =
        den E M H ν0 .nil (tm T τ) Fin.elim0 := fun x => den_wk hE .nil ⟨_, h1⟩ h2 _ x
    simp only [e3]
    have d2 := decode_of_typ hE HS .nil h2 (γ := Fin.elim0) trivial
    have key : ∀ (A A' : M.Ty) (B : M.Ty) (n : Nat) (b : M.U n), A = A' → (⟨n, b⟩ : M.Ty) = B →
        M.piTy A n (fun _ => b) = M.piTy A' B.1 fun _ => B.2 := by
      rintro A _ _ n b rfl rfl; rfl
    exact key _ _ _ _ _ e1 (d2.symm.trans e2)

end sem

/-! ## Types of data -/

/-- **A Lean type as a type of data of the source**: the type expression, the expression of each element, and its λ□ values. -/
structure Data (ζ : Sigs) (X : Type) where
  T : Expr ζ 0 0
  lit : X → Expr ζ 0 0
  re : X → LBTerm → Prop

/-- What a data type must satisfy, in each model of the environment with the laws of the tower and for each choice of kept heads. One theorem for the
class (`IndSrc.ok`); no premise of a program. -/
structure Data.OK (E : Env ζ) (N : Names ζ) (A : AllowG ζ) {X : Type} (d : Data ζ X) : Prop where
  ty : E[.nil] ⊢ d.T : .sort (.succ .zero)
  lit : ∀ x, E[.nil] ⊢ d.lit x : d.T
  /-- Binder names do not matter. -/
  alpha : ∀ x w w', d.re x w → an w' = an w → d.re x w'
  sem : ∀ {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Q : QuotModel M) (I : IndInterp M),
    Models Q I E H → HeadSound E M H ν0 → BlockLaws E H S N A → CtorFree E H →
      ∃ D : DataM S (M.decode (den E M H ν0 .nil d.T Fin.elim0)) X,
        D.re = d.re ∧ ∀ x, D.val x = den E M H ν0 .nil (d.lit x) Fin.elim0

section denotes
variable {X : ι → Type} (E) (d : ∀ i, Data ζ (X i))

/-- **The closed source term `t` is the Lean element `f`**: in each set model of the environment that has the data types, the value of `t` is
`f`, on realised arguments. Introduction rules below: from conversions for first-order functions, from an open equation for functionals.

If a type of data has no realizers, no model has the data types, and each term is each element (`denotes_vacuous`). So a statement about a term
needs `Data.OK` too: `Denoted`, or the premise `hd` of `realizes_checked`. -/
def Denotes (σ : STy ι) (f : σ.El X) (t : Expr ζ 0 0) : Prop :=
  ∀ {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Q : QuotModel M) (I : IndInterp M),
    Models Q I E H → HeadSound E M H ν0 → ∀ D : ∀ i, DataM S (M.decode (den E M H ν0 .nil (d i).T Fin.elim0)) (X i),
      (∀ i, (D i).re = (d i).re ∧ ∀ x, (D i).val x = den E M H ν0 .nil ((d i).lit x) Fin.elim0) →
        Den D σ f (den E M H ν0 .nil t Fin.elim0)

/-- `Denotes` over types that are types of data. -/
structure Denoted (N : Names ζ) (A : AllowG ζ) (σ : STy ι) (f : σ.El X) (t : Expr ζ 0 0) : Prop where
  isData : ∀ i, (d i).OK.{u} E N A
  denotes : Denotes.{u} E d σ f t

variable {E d}

/-- What `Denoted` says in a model with the laws of the tower: the model has the types of data, and the value of `t` is `f`. -/
theorem Denoted.sem {N : Names ζ} {A : AllowG ζ} {σ : STy ι} {f : σ.El X} {t : Expr ζ 0 0} (h : Denoted.{u} E d N A σ f t)
    {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Q : QuotModel M) (I : IndInterp M)
    (hM : Models Q I E H) (HS : HeadSound E M H ν0) (HB : BlockLaws E H S N A) (hF : CtorFree E H) :
    ∃ D : ∀ i, DataM S (M.decode (den E M H ν0 .nil (d i).T Fin.elim0)) (X i),
      (∀ i, (D i).re = (d i).re) ∧ Den D σ f (den E M H ν0 .nil t Fin.elim0) := by
  have hk := fun i => (h.isData i).sem S Q I hM HS HB hF
  choose D hD using hk
  exact ⟨D, fun i => (hD i).1, h.denotes S Q I hM HS D hD⟩

/-- Data without realizers: **each term denotes each element**. -/
theorem denotes_vacuous (T : Expr ζ 0 0) (l : ℕ → Expr ζ 0 0) (σ : STy Unit) (f : σ.El fun _ => ℕ) (t : Expr ζ 0 0) :
    Denotes.{u} E (fun _ : Unit => (⟨T, l, fun _ _ => False⟩ : Data ζ ℕ)) σ f t := by
  intro M H ρ S Q I hM HS D hD
  obtain ⟨w, -, hw⟩ := (D ()).has (D ()).dflt
  rw [(hD ()).1] at hw
  exact hw.elim

/-- Data: by conversion to the literal. -/
theorem Denotes.data (hE : EnvWF E) {i : ι} {x : X i} {t : Expr ζ 0 0} (h : E[.nil] ⊢ t ≡ (d i).lit x : (d i).T) :
    Denotes.{u} E d (.data i) x t := fun S _ _ _ HS D hD => by
  show _ = _
  rw [(hD i).2, (snd hE HS .nil h (γ := Fin.elim0) trivial).1]

/-- Application, if the argument has a realizer (each accepted program has one). -/
theorem Denotes.fo (hE : EnvWF E) (hT : ∀ i, E[.nil] ⊢ (d i).T : .sort (.succ .zero)) {i : ι} {τ : STy ι} {f : X i → τ.El X} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : tm (fun i => (d i).T) (.arr (.data i) τ)) (h : ∀ x, Denotes.{u} E d τ (f x) (.app t ((d i).lit x))) :
    Denotes.{u} E d (.arr (.data i) τ) f t := fun S Q I hM HS D hD => by
  refine ⟨?_, ?_⟩
  · rw [← (tm_sem hE HS hT (.arr (.data i) τ)).2]
    exact (snd hE HS .nil ht (γ := Fin.elim0) trivial).2
  · rintro x a rfl -
    have := h x S Q I hM HS D hD
    rwa [den_app, ← (hD i).2] at this

/-- Conversion. -/
theorem Denotes.conv (hE : EnvWF E) {σ : STy ι} {f : σ.El X} {t t' T : Expr ζ 0 0} (h : E[.nil] ⊢ t ≡ t' : T)
    (h' : Denotes.{u} E d σ f t') : Denotes.{u} E d σ f t := fun S Q I hM HS D hD => by
  rw [(snd hE HS .nil h (γ := Fin.elim0) trivial).1]
  exact h' S Q I hM HS D hD

variable (E d) in
/-- **An open term with one free variable of type `σ`** is the Lean function `F`. -/
def Denotes1 (σ τ : STy ι) (F : σ.El X → τ.El X) (b : Expr ζ 0 1) : Prop :=
  ∀ {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Q : QuotModel M) (I : IndInterp M),
    Models Q I E H → HeadSound E M H ν0 → ∀ D : ∀ i, DataM S (M.decode (den E M H ν0 .nil (d i).T Fin.elim0)) (X i),
      (∀ i, (D i).re = (d i).re ∧ ∀ x, (D i).val x = den E M H ν0 .nil ((d i).lit x) Fin.elim0) →
        ∀ x a, Den D σ x a → Has D σ x →
          Den D τ (F x) (den E M H ν0 (Ctx.nil.snoc (tm (fun i => (d i).T) σ)) b (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 a))

/-- **A function with an argument of any type**, also a function: from an equation in the context of the argument. -/
theorem Denotes.abs (hE : EnvWF E) (hT : ∀ i, E[.nil] ⊢ (d i).T : .sort (.succ .zero)) {σ τ : STy ι} {F : σ.El X → τ.El X}
    {t : Expr ζ 0 0} {b U : Expr ζ 0 1} (ht : E[.nil] ⊢ t : tm (fun i => (d i).T) (.arr σ τ))
    (h : E[Ctx.nil.snoc (tm (fun i => (d i).T) σ)] ⊢ .app t.wk (.var 0) ≡ b : U) (hb : Denotes1.{u} E d σ τ F b) :
    Denotes.{u} E d (.arr σ τ) F t := fun {M H ρ} S Q I hM HS D hD => by
  have e := (tm_sem (M := M) (H := H) hE HS hT (.arr σ τ)).2
  obtain ⟨⟨l, hσ⟩, eσ⟩ := tm_sem (M := M) (H := H) hE HS hT σ
  refine ⟨by rw [← e]; exact (snd hE HS .nil ht (γ := Fin.elim0) trivial).2, fun x a hx hH => ?_⟩
  have h2 := hb S Q I hM HS D hD x a hx hH
  have hok : E[Ctx.nil.snoc (tm (fun i => (d i).T) σ)] ⊢ ok := .snoc .nil ⟨_, hσ⟩
  have hγ : CtxVal E M H ν0 (Ctx.nil.snoc (tm (fun i => (d i).T) σ)) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 a) :=
    by
    obtain ⟨y, hy⟩ : M.Mem a (M.decode (den E M H ν0 .nil (tm (fun i => (d i).T) σ) Fin.elim0)) := by rw [eσ]; exact hx.mem
    rw [← hy]
    exact ctxVal_snoc (show CtxVal E M H ν0 .nil Fin.elim0 from trivial) y
  rw [← (snd hE HS hok h hγ).1, den_app, den_var, den_wk hE .nil ⟨_, hσ⟩ ht] at h2
  exact h2

/-- The variable. -/
theorem Denotes1.var {σ : STy ι} : Denotes1.{u} E d σ σ (fun x => x) (.var 0) := fun S Q I hM HS D hD x a hx _ => by
  rw [den_var]; exact hx

/-- A closed term. -/
theorem Denotes1.closed (hE : EnvWF E) (hT : ∀ i, E[.nil] ⊢ (d i).T : .sort (.succ .zero)) {σ τ : STy ι} {c : τ.El X} {t U : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : U) (h : Denotes.{u} E d τ c t) : Denotes1.{u} E d σ τ (fun _ => c) t.wk := fun {M H ρ} S Q I hM HS D hD x a _ _ => by
  obtain ⟨⟨l, hσ⟩, -⟩ := tm_sem (M := M) (H := H) hE HS hT σ
  rw [den_wk hE .nil ⟨_, hσ⟩ ht]
  exact h S Q I hM HS D hD

/-- Application to data. (For an argument that is a function a realizer of it is needed.) -/
theorem Denotes1.app {σ τ : STy ι} {i : ι} {F : σ.El X → X i → τ.El X} {G : σ.El X → X i} {b c : Expr ζ 0 1}
    (hb : Denotes1.{u} E d σ (.arr (.data i) τ) F b) (hc : Denotes1.{u} E d σ (.data i) G c) :
    Denotes1.{u} E d σ τ (fun x => F x (G x)) (.app b c) := fun S Q I hM HS D hD x a hx hH => by
  rw [den_app]
  exact (hb S Q I hM HS D hD x a hx hH).2 (G x) _ (hc S Q I hM HS D hD x a hx hH) ((D i).has _)

end denotes

/-! ## Binder names, and the change of the declarations -/

theorem clOK {fl : WcbvFlags} {l₁ l₂ : GlobalDeclarations} (hfl : fl.with_constructor_as_block = false) (hl : mapLenvA l₂ = mapLenvA l₁)
    {ρ₁ ρ₂ : RParams} (h₁ : Ev ρ₁ = LBEval fl l₁) (h₂ : Ev ρ₂ = LBEval fl l₂) {x v y : LBTerm} (hxy : an y = an x) (h : Ev ρ₁ x v) :
    ∃ w, Ev ρ₂ y w ∧ an w = an v := by
  rw [h₁] at h; rw [h₂]
  exact NaturalModel.Adeq.alpha_eval_an hfl hl hxy h

/-- Two parameters with the same reference evaluation up to binder names. -/
structure Same (ρ₁ ρ₂ : RParams) : Prop where
  std₁ : Ev ρ₁ = LBEval defaultFlags ρ₁.lenv
  std₂ : Ev ρ₂ = LBEval defaultFlags ρ₂.lenv
  env : mapLenvA ρ₂.lenv = mapLenvA ρ₁.lenv

theorem Same.symm {ρ₁ ρ₂ : RParams} (h : Same ρ₁ ρ₂) : Same ρ₂ ρ₁ := ⟨h.std₂, h.std₁, h.env.symm⟩

theorem Same.val {ρ₁ ρ₂ : RParams} (h : Same ρ₁ ρ₂) {v : LBTerm} (hv : Val ρ₁ v) : ∃ w, Val ρ₂ w ∧ an w = an v := by
  obtain ⟨w, hw, e⟩ := clOK (y := v) rfl h.env h.std₁ h.std₂ rfl hv.1.1
  exact ⟨w, ⟨⟨hw.idem, fun _ h' => Ev.det h' hw.idem⟩, by rw [← closedn_an, e, closedn_an]; exact hv.2⟩, e⟩

theorem Same.compR {ρ₁ ρ₂ : RParams} (hS : Same ρ₁ ρ₂) {R₁ R₂ : LBTerm → Prop}
    (h : ∀ {r r'}, R₁ r → an r' = an r → Val ρ₂ r' → R₂ r') {t t' : LBTerm} (C : CompR ρ₁ R₁ t) (e : an t' = an t) : CompR ρ₂ R₂ t' := by
  obtain ⟨r, hr, hv, h1⟩ := CompR.get C
  obtain ⟨r', hr', e'⟩ := clOK rfl hS.env hS.std₁ hS.std₂ e hr
  have hv' : Val ρ₂ r' := ⟨⟨hr'.idem, fun _ h' => Ev.det h' hr'.idem⟩, by rw [← closedn_an, e', closedn_an]; exact hv.2⟩
  exact ⟨⟨r', hr'⟩, fun s hs => by
    obtain rfl := Ev.det hs hr'
    exact ⟨hv', h h1 e' hv'⟩⟩

/-- **Realizers do not depend on binder names.** -/
theorem Rz.alpha {X : ι → Type} {re : ∀ i, X i → LBTerm → Prop} (hb : ∀ i x w w', re i x w → an w' = an w → re i x w') :
    ∀ (σ : STy ι) {ρ₁ ρ₂ : RParams}, Same ρ₁ ρ₂ → ∀ {x : σ.El X} {w₁ w₂ : LBTerm}, Rz ρ₁ re σ x w₁ → an w₂ = an w₁ → Val ρ₂ w₂ → Rz ρ₂ re σ x w₂
  | .data _, _, _, _, _, _, _, h, e, _ => hb _ _ _ _ h e
  | .arr σ τ, ρ₁, ρ₂, hS, f, w₁, w₂, h, e, hw => by
    refine ⟨hw, fun x v hv hx => ?_⟩
    obtain ⟨v₁, hv₁, ev⟩ := hS.symm.val hv
    have C := h.2 x v₁ hv₁ (Rz.alpha hb σ hS.symm hx ev hv₁)
    exact hS.compR (fun hr e hr' => Rz.alpha hb τ hS hr e hr') C (by simp only [an, e, ev])

/-! ## Typed source, successful erasure, computed checks, then a realizer -/

section main
variable {P : List ConstantInfo} {B : Binds ζ} {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **Each accepted program realizes the Lean element that its source is.** `t : tm σ` is the translation of the source term `e`; `hcl`, `hS` and
`hmain` are computations on the output `(ρ.lenv, tb)` of the eraser. There is no premise on realizability. -/
theorem realizes_checked (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) (pre : Metalean.ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) {decls : List ConstantInfo} (hsub : SubEnv decls P)
    {X : ι → Type} {d : ∀ i, Data ζ (X i)} {σ : STy ι}
    {e : Lean.Expr} {t : Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : tm (fun i => (d i).T) σ)
    {ρ : RParams} (hfl : ρ.fl = defaultFlags) (hpl : Plain ρ) {S : List At} {sws : List SelfW} {tb : LBTerm}
    (hd : ∀ {N : Names ζ}, NamesOfG P B N → ∀ i, (d i).OK.{u} E N (declAllow (mapLenvA ρ.lenv) N (KeptBy B S)))
    (hcl : lenvClosedB (mapLenvA ρ.lenv) = true) (hck : checkProg decls ρ.lenv S sws e tb = true) :
    (∃ f : σ.El X, CompR ρ (Rz ρ (fun i => (d i).re) σ f) tb) ∧
      ∀ f : σ.El X, Denotes.{u} E d σ f t → CompR ρ (Rz ρ (fun i => (d i).re) σ f) tb := by
  unfold checkProg at hck
  rw [Bool.and_eq_true] at hck
  obtain ⟨hS, hmain⟩ := hck
  obtain ⟨N, hN⟩ := exists_names henv
  obtain ⟨nf, H, hM, hC⟩ := certG_of_src (ρ := runP (mapLenvA ρ.lenv)) hm hi hE pre hax rfl
    (srcTied_of_tied hN fun a ha => tied_of_check henv hE hQ hN hsub hcl (List.all_eq_true.1 hS a ha))
  have C := hC fun _ _ h => h.elim
  have hk := fun i => (hd hN i).sem (SR hm hi (runP (mapLenvA ρ.lenv))) _ _ hM C.sound C.blocks (ctorFree_tower hm hi hE hM)
  choose D hD using hk
  have h0 := erG_closed _ C.wf C.sound C.sys (headLaws_of_src C.wf C.sound C.sys C.blocks C.given C.src)
    (main_of_check henv hE hQ hN hsub hcl hmain he ⟨_, ht⟩) ht
  rw [(tm_sem hE C.sound (fun i => (hd hN i).ty) σ).2] at h0
  obtain ⟨⟨f, hf⟩, h1⟩ := lean_of_model D h0
  have hbox : (fun i => (D i).re) = fun i => (d i).re :=funext fun i => (hD i).1
  have hS : Same (runP (mapLenvA ρ.lenv)) ρ := ⟨Plain.ev rfl, by rw [Plain.ev hpl, hfl], (mapLenvA_idem _).symm⟩
  have h2 : ∀ g, Den D σ g (den E _ H ν0 .nil t Fin.elim0) → CompR ρ (Rz ρ (fun i => (d i).re) σ g) tb := by
    intro g hg
    have h := h1 g hg
    unfold RzD at h
    rw [hbox] at h
    exact hS.compR (fun hr e hr' => Rz.alpha (fun i => (hd hN i).alpha) σ hS hr e hr') h (an_an tb).symm
  exact ⟨⟨f, h2 f hf⟩, fun g hg => h2 g (hg _ _ _ hM C.sound D hD)⟩

end main

end KleeneReal
