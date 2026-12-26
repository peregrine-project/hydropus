import NaturalModel.AsmFund

open Metalean.OldSet

/-!
# Quotients in the assembly model

The quotient operations are atoms of the raw interpretation. `AQuot` states two laws of their
interpretation in the assembly model, about denotations only: a realizer of a class is a realizer
of a representative (`rel`), and the semantic ι-rule of `Quot.lift` at a
representative (`liftMk`). From them the realizability of `Quot.mk`,
`Quot.lift` and `Quot.ind` is proved (`ar_quotMk`, `ar_quotLift`, `ar_quotInd`), so that the
quotient fields of `AOpen` are not hypotheses in `asm_fundamental_q` (with `AOpenE`: constants,
constructors, recursors). The denotation of `β (Quot.mk x)` at the representative is that of
`β a`, and propositions are subsingletons (proof irrelevance).
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ρ : RParams} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}

variable (ρ ε E) in
/-- The laws of the interpretation of `Quot` in the assembly model. -/
structure AQuot : Prop where
  rel : ∀ (η : Head ζ .quot) (l : Level 0) (A R q : ZFSet.{u}) (v : LBTerm),
    RelZ (ε (.quot η l A R)) q v ↔ ∃ x ∈ fst A, RelZ A x v ∧ q = ε (.quotMk η l A R x)
  liftMk : ∀ {n : Nat} (γ : Fin n → ZFSet.{u}) {η : Head ζ .quot} {l₁ l₂ : Level 0}
    {α r β f h : Expr ζ 0 n} (x : ZFSet.{u}),
    ZDefeq (asmZ ρ) ε ![] γ α α (.sort l₁) → ZDefeq (asmZ ρ) ε ![] γ r r (Quot.relType α) →
    ZDefeq (asmZ ρ) ε ![] γ β β (.sort l₂) → ZDefeq (asmZ ρ) ε ![] γ f f (.forallE α β.wk) →
    ZDefeq (asmZ ρ) ε ![] γ h h (Quot.compatType (E.get η).eqHead l₂ α r β f) →
    x ∈ fst (aden ρ ε γ α) →
    ε (.quotLift η l₁ l₂ (aden ρ ε γ α) (aden ρ ε γ r) (aden ρ ε γ β) (aden ρ ε γ f)
      (aden ρ ε γ h) (ε (.quotMk η l₁ (aden ρ ε γ α) (aden ρ ε γ r) x))) =
      Aczel.app (aden ρ ε γ f) x

variable (ρ ε Ep E) in
/-- The open cases without the quotient operations. -/
structure AOpenE : Prop where
  const : ∀ {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l},
    Mot ρ ε Ep Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort l) →
    Mot ρ ε Ep Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed
  ctor : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} {fieldLevels : Fin (ι.ctors s c).nfields → Level 0} {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0},
    (∀ p, Mot ρ ε Ep Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ f, Mot ρ ε Ep Γ (fds₁ f) (fds₂ f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
    (∀ f, Mot ρ ε Ep Γ (recFds₁ f) (recFds₂ f) ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁))) →
    (∀ f, Mot ρ ε Ep Γ (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f) (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f) (.sort (fieldLevels f))) →
    (∀ f, Mot ρ ε Ep Γ (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f) (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f) (.sort (recFieldLevels f))) →
    (Mot ρ ε Ep Γ (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) (.ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂)) (.sort (E.get η).block.level{ls})) →
    Mot ρ ε Ep Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂) (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
  recr : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    ((E.get η).block.RecAllowed l) →
    (∀ p, Mot ρ ε Ep Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ s, Mot ρ ε Ep Γ (ms₁ s) (ms₂ s) ((E.get η).block.motiveType η ls ps₁ l s)) →
    (∀ s c, Mot ρ ε Ep Γ (mins₁ s c) (mins₂ s c) ((E.get η).block.caseFnType η ls ps₁ ms₁ s c)) →
    (∀ i, Mot ρ ε Ep Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    (Mot ρ ε Ep Γ maj₁ maj₂ (.ind η s ls ps₁ is₁)) →
    (Mot ρ ε Ep Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁) (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) →
    Mot ρ ε Ep Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁)

section Sound

variable (hrule : ZRules (asmZ ρ) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **`Quot.mk`** (erased to its argument). -/
theorem ar_quotMk (Q : AQuot ρ ε E) {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l : Level 0}
    {α r α' r' a : Expr ζ 0 n} (ha : E[Γ] ⊢ a : α) (iha : RJ ρ ε Ep Γ a α)
    (heq : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → aden ρ ε γ α' = aden ρ ε γ α ∧ aden ρ ε γ r' = aden ρ ε γ r) :
    RJ ρ ε Ep Γ (.quotMk η l α' r' a) (.quot η l α r) := by
  intro γ hγ σ hσ
  have CA := iha γ hγ σ hσ
  have hq : aden ρ ε γ (.quotMk η l α' r' a) =
      ε (.quotMk η l (aden ρ ε γ α) (aden ρ ε γ r) (aden ρ ε γ a)) := by
    show ε (.quotMk η l (aden ρ ε γ α') (aden ρ ε γ r') (aden ρ ε γ a)) = _
    rw [(heq γ hγ).1, (heq γ hγ).2]
  rw [hq]
  show CompF ρ (ε (.quot η l _ _)) _ (substl σ (er Ep a))
  refine ⟨CA.1, fun w hw => ?_⟩
  obtain ⟨h1, h2, h3⟩ := CA.2 w hw
  exact ⟨h1, h2, (Q.rel η l _ _ _ w).mpr ⟨_, tmem hrule hE ha γ hγ, h3, rfl⟩⟩

/-- **`Quot.lift`** (`Quot.lift f h a` erased to `f a`). -/
theorem ar_quotLift (Q : AQuot ρ ε E) {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot}
    {l₁ l₂ : Level 0} {α r β α' r' β' f h a : Expr ζ 0 n}
    (ihf : RJ ρ ε Ep Γ f (.forallE α β.wk)) (iha : RJ ρ ε Ep Γ a (.quot η l₁ α r))
    (hsem : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ x, x ∈ fst (aden ρ ε γ α) →
      aden ρ ε γ a = ε (.quotMk η l₁ (aden ρ ε γ α) (aden ρ ε γ r) x) →
      aden ρ ε γ (.quotLift η l₁ l₂ α' r' β' f h a) = Aczel.app (aden ρ ε γ f) x) :
    RJ ρ ε Ep Γ (.quotLift η l₁ l₂ α' r' β' f h a) β := by
  intro γ hγ σ hσ
  have CF := ihf γ hγ σ hσ
  have CA := iha γ hγ σ hσ
  have key : ∀ wf wa, Ev ρ (substl σ (er Ep f)) wf → Ev ρ (substl σ (er Ep a)) wa →
      CompF ρ (aden ρ ε γ β) (aden ρ ε γ (.quotLift η l₁ l₂ α' r' β' f h a)) (.app wf wa) := by
    intro wf wa hf' ha'
    obtain ⟨_, _, hwf⟩ := CF.2 wf hf'
    obtain ⟨hwaf, hwac, hwa⟩ := CA.2 wa ha'
    obtain ⟨x, hx, hxw, hq⟩ := (Q.rel η l₁ _ _ _ wa).mp hwa
    change RelZ (zpi ρ _ _) _ _ at hwf
    rw [zpi, relZ_mkCode] at hwf
    have C := hwf.2.2.2 x hx wa hwaf hwac hxw
    rw [hsem γ hγ x hx hq]
    have hw : aden ρ ε (Fin.snoc γ x) β.wk = aden ρ ε γ β := zden_wk _ _ _
    change CompF ρ (aden ρ ε (Fin.snoc γ x) β.wk) _ _ at C
    rw [hw] at C
    exact C
  show CompF ρ _ _ (substl σ (.app (er Ep f) (er Ep a)))
  rw [substl_app]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨wf, hf'⟩ := CF.1
    obtain ⟨wa, ha'⟩ := CA.1
    obtain ⟨r, hr⟩ := (key wf wa hf' ha').1
    exact ⟨r, (evalHyps_holds.appSplit _ _ _).mpr ⟨wf, wa, hf', ha', hr⟩⟩
  · obtain ⟨wf, wa, hf', ha', hr'⟩ := (evalHyps_holds.appSplit _ _ _).mp hr
    exact (key wf wa hf' ha').2 r hr'

/-- **`Quot.ind`** (`Quot.ind f a` erased to `f a`). -/
theorem ar_quotInd (Q : AQuot ρ ε E) {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l : Level 0}
    {α r β α' r' β' f a : Expr ζ 0 n} (hβa : E[Γ] ⊢ .app β a : .prop)
    (ihf : RJ ρ ε Ep Γ f (Quot.minorType η l α r β)) (iha : RJ ρ ε Ep Γ a (.quot η l α r))
    (hmem : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ →
      aden ρ ε γ (.quotInd η l α' r' β' f a) ∈ fst (aden ρ ε γ (.app β a))) :
    RJ ρ ε Ep Γ (.quotInd η l α' r' β' f a) (.app β a) := by
  intro γ hγ σ hσ
  have CF := ihf γ hγ σ hσ
  have CA := iha γ hγ σ hσ
  have m0 : aden ρ ε γ (.app β a) ∈ fst (zsort.{u} 0) := tmem hrule hE hβa γ hγ
  rw [zsort, fst_mkCode] at m0
  have hP := fst_mem_of_mem_V m0
  have key : ∀ wf wa, Ev ρ (substl σ (er Ep f)) wf → Ev ρ (substl σ (er Ep a)) wa →
      CompF ρ (aden ρ ε γ (.app β a)) (aden ρ ε γ (.quotInd η l α' r' β' f a)) (.app wf wa) := by
    intro wf wa hf' ha'
    obtain ⟨_, _, hwf⟩ := CF.2 wf hf'
    obtain ⟨hwaf, hwac, hwa⟩ := CA.2 wa ha'
    obtain ⟨x, hx, hxw, hq⟩ := (Q.rel η l _ _ _ wa).mp hwa
    change RelZ (zpi ρ _ _) _ _ at hwf
    rw [zpi, relZ_mkCode] at hwf
    have C := hwf.2.2.2 x hx wa hwaf hwac hxw
    have e : aden ρ ε (Fin.snoc γ x) (.app β.wk (Quot.minorQuotMk η l α r)) =
        aden ρ ε γ (.app β a) := by
      simp only [aden, Quot.minorQuotMk, zden, zden_wk, Fin.snoc_last]
      exact congrArg _ hq.symm
    change CompF ρ (aden ρ ε (Fin.snoc γ x) (.app β.wk (Quot.minorQuotMk η l α r))) _ _ at C
    rw [e] at C
    refine ⟨C.1, fun r₀ hr => ?_⟩
    obtain ⟨h1, h2, h3⟩ := C.2 r₀ hr
    have hz := mem_of_relZ m0 h3
    have hzq : Aczel.app (aden ρ ε γ f) x = aden ρ ε γ (.quotInd η l α' r' β' f a) :=
      eq_of_mem_truth hP hz (hmem γ hγ)
    exact ⟨h1, h2, hzq ▸ h3⟩
  show CompF ρ _ _ (substl σ (.app (er Ep f) (er Ep a)))
  rw [substl_app]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨wf, hf'⟩ := CF.1
    obtain ⟨wa, ha'⟩ := CA.1
    obtain ⟨r, hr⟩ := (key wf wa hf' ha').1
    exact ⟨r, (evalHyps_holds.appSplit _ _ _).mpr ⟨wf, wa, hf', ha', hr⟩⟩
  · obtain ⟨wf, wa, hf', ha', hr'⟩ := (evalHyps_holds.appSplit _ _ _).mp hr
    exact (key wf wa hf' ha').2 r hr'

/-- **The fundamental lemma of the assembly model**, with the quotient cases proved from the
laws `AQuot` of the interpretation of `Quot`. -/
theorem asm_fundamental_q (hc : Ep.Closed) (O : AOpenE ρ ε Ep E) (Q : AQuot ρ ε E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {e₁ e₂ T : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : T) : Mot ρ ε Ep Γ e₁ e₂ T := by
  have hcl : ErClosed Ep := erClosed hc
  induction h with
  | @var n Γ v l _ _ => exact ⟨ar_var Γ v, ar_var Γ v⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | sortDF =>
    exact ⟨ar_box rfl (tmem hrule hE .sortDF), ar_box rfl (tmem hrule hE .sortDF)⟩
  | indDF p q _ _ =>
    exact ⟨ar_box rfl (tmem hrule hE (Defeq.indDF p q).left),
      ar_box rfl (tmem hrule hE (Defeq.indDF p q).right)⟩
  | forallEDF p q r _ _ _ =>
    exact ⟨ar_box rfl (tmem hrule hE (Defeq.forallEDF p q r).left),
      ar_box rfl (tmem hrule hE (Defeq.forallEDF p q r).right)⟩
  | quotDF p q _ _ =>
    exact ⟨ar_box rfl (tmem hrule hE (Defeq.quotDF p q).left),
      ar_box rfl (tmem hrule hE (Defeq.quotDF p q).right)⟩
  | appDF ht ht' hf ha hi _ _ ihf iha _ =>
    exact ⟨ar_app ihf.1 iha.1 (tmem hrule hE ha.left),
      ar_conv (fun γ hγ => (teq hrule hE hi γ hγ).symm)
        (ar_app ihf.2 iha.2 (tmem hrule hE ha.right))⟩
  | @lamDF n Γ l₁ l₂ t₁ t₂ e₁ e₂ t' ht ht'₁ ht'₂ he₁ he₂ _ _ _ ihe₁ ihe₂ =>
    exact ⟨ar_lam hcl ihe₁.1 (tmem hrule hE (Defeq.lamDF ht ht'₁ ht'₂ he₁ he₂).left),
      ar_conv (teq hrule hE (Defeq.forallEDF ht.symm ht'₂ ht'₁))
        (ar_lam hcl ihe₂.2 (tmem hrule hE
          (Defeq.lamDF ht.right ht'₂ ht'₂ he₂.right he₂.right).left))⟩
  | defeqDF hT _ _ ihe => exact ⟨ar_conv (teq hrule hE hT) ihe.1, ar_conv (teq hrule hE hT) ihe.2⟩
  | @beta n Γ l₁ l₂ e t e' t' ht ht' he' he _ _ _ _ ihe' ihe _ ihres =>
    exact ⟨ar_app (ar_lam hcl ihe'.1 (tmem hrule hE (Defeq.lamDF ht ht' ht' he' he').left))
      ihe.1 (tmem hrule hE he), ihres.1⟩
  | zeta _ _ _ _ _ _ _ i3 => exact ⟨ar_zeta i3.1, i3.1⟩
  | @eta n Γ l₁ l₂ e t t' p0 p1 p2 p3 p4 _ _ _ i3 i4 =>
    have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have h := Defeq.var (Γ := Γ.snoc t) (v := Fin.last n) (l := l₁) (by rw [Ctx.get_last]; exact p2)
      rwa [Ctx.get_last] at h
    have rvar : RJ ρ ε Ep (Γ.snoc t) (.var (Fin.last n)) t.wk := by
      have h := ar_var (ρ := ρ) (ε := ε) (Ep := Ep) (Γ.snoc t) (Fin.last n)
      rwa [Ctx.get_last] at h
    have happ := ar_app i3.1 rvar (tmem hrule hE hvar)
    rw [Expr.inst_wkFrom_last] at happ
    exact ⟨ar_lam hcl happ (tmem hrule hE (Defeq.eta p0 p1 p2 p3 p4).left), i4.1⟩
  | etaStruct _ _ _ _ _ i1 i2 => exact ⟨i2.1, i1.1⟩
  | proofIrrel _ _ _ _ i1 i2 => exact ⟨i1.1, i2.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ i6 i7 => exact ⟨i6.1, i7.1⟩
  | delta _ _ i0 i1 => exact ⟨(O.const i0).1, i1.1⟩
  | constDF _ i0 => exact O.const i0
  | ctorDF _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact O.ctor i0 i1 i2 i3 i4 i5
  | recrDF p0 _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact O.recr p0 i1 i2 i3 i4 i5 i6
  | @quotMkDF n Γ η l α₁ α₂ r₁ r₂ a₁ a₂ p0 p1 p2 _ _ i2 =>
    have hq := Defeq.quotDF (η := η) p0 p1
    exact ⟨ar_quotMk hrule hE Q p2.left i2.1 (fun _ _ => ⟨rfl, rfl⟩),
      ar_conv (teq hrule hE hq.symm)
        (ar_quotMk hrule hE Q (Defeq.defeqDF p0 p2.right) (ar_conv (teq hrule hE p0) i2.2)
          (fun _ _ => ⟨rfl, rfl⟩))⟩
  | @quotLiftDF n Γ η l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ p0 p1 p2 p3 p4 p5 _ _ _ i3 _ i5 =>
    have side1 : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ x, x ∈ fst (aden ρ ε γ α₁) →
        aden ρ ε γ a₁ = ε (.quotMk η l₁ (aden ρ ε γ α₁) (aden ρ ε γ r₁) x) →
        aden ρ ε γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) = Aczel.app (aden ρ ε γ f₁) x := by
      intro γ hγ x hx hq
      show ε (.quotLift η l₁ l₂ _ _ _ _ _ (aden ρ ε γ a₁)) = _
      rw [hq]
      exact Q.liftMk γ x (zsoundness _ hrule hE p0.left γ hγ) (zsoundness _ hrule hE p1.left γ hγ)
        (zsoundness _ hrule hE p2.left γ hγ) (zsoundness _ hrule hE p3.left γ hγ)
        (zsoundness _ hrule hE p4.left γ hγ) hx
    refine ⟨ar_quotLift hrule hE Q i3.1 i5.1 side1, ar_quotLift hrule hE Q i3.2 i5.2 ?_⟩
    intro γ hγ x hx hq
    have e0 := teq hrule hE p0 γ hγ
    have e1 := teq hrule hE p1 γ hγ
    have e2 := teq hrule hE p2 γ hγ
    have e3 := teq hrule hE p3 γ hγ
    have e4 := teq hrule hE p4 γ hγ
    have e5 := teq hrule hE p5 γ hγ
    have := side1 γ hγ x hx (e5.trans hq)
    show ε (.quotLift η l₁ l₂ (aden ρ ε γ α₂) (aden ρ ε γ r₂) (aden ρ ε γ β₂) (aden ρ ε γ f₂)
      (aden ρ ε γ h₂) (aden ρ ε γ a₂)) = _
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5]
    exact this
  | @quotIndDF n Γ η l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ p0 p1 p2 p3 p4 p5 _ _ _ i3 i4 _ =>
    have ⟨_, hQ⟩ := Defeq.regular p4
    have hβa₂ : E[Γ] ⊢ .app β₁ a₂ ≡ .app β₁ a₁ : .prop :=
      Defeq.appDF (l₂ := .succ .zero) hQ Defeq.sortDF p2.left p4.symm Defeq.sortDF
    have d1 := Defeq.quotIndDF p0 p1 p2 p3 p4 p5
    exact ⟨ar_quotInd hrule hE Q p5.left i3.1 i4.1 (tmem hrule hE d1.left),
      ar_conv (teq hrule hE hβa₂)
        (ar_quotInd hrule hE Q hβa₂.left i3.2 i4.2 (tmem hrule hE
          (Defeq.defeqDF hβa₂.symm d1.right)))⟩
end Sound

end NaturalModel.Asm
