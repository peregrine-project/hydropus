import NaturalModel.Tower.CompareNat
import LM.Glue.Rel2Prop

/-!
# The other heads of the comparison

* `eqGood_recr`: `Eq.rec` respects the relation. In every model of the environment the value of
  `Eq.rec m h` is that of `m` (`recrEq_valG`), also when `h` is `propext` or `Quot.sound`.
* `emptyGood_recr`: `False.rec`.
* `constGood_def`: a definition is good as soon as its value satisfies the relation.
* `constGood_natOp`: a constant of type `Nat → … → Nat` with given values at the literals, up to
  conversion.
* `uses_below`: a term from a prefix of the environment uses heads of the prefix only. So the
  definitions of an environment are good one after the other (`constGood_all`).
-/

set_option autoImplicit false

namespace NaturalModel.Tower.Cmp

open CategoryTheory Metalean Metalean.StructSemantics
open EraseProof.Test.NVL (nSig nBlock mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.Struct3 (snd decode_of_typ ν0 AsmStruct RealizerAlg asmTower asmTowerStruct
  ProofOracle OracleOK Allow Uses caseFnType_Eq motiveResult_Eq)
open NaturalModel.Struct3.SK (recrVal)
open NaturalModel.Struct3.SK.NT (natLit_typed)
open EraseProof (natLitM)

universe u v w

variable {ζ : Sigs} {E : Env ζ}

/-! ## `Eq.rec` -/

section eq

variable {η : Head ζ (.inductive Eq.sig)} (hE : EnvWF E) (heq : (E.get η).block = Eq.block)
include hE heq

/-- **The value of `Eq.rec` at a proof** in any model is the value of the minor premise, and the
types of the two have the same value. -/
theorem recrEq_valG {S : StructModel.{u}} {H : HeadSem ζ S} (HS : HeadSound E S H ν0)
    (hv : EqValid H η) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ls : Fin 1 → Level 0}
    {l : Level 0} {ps : Fin 2 → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    {mins : (s : Fin 1) → Fin 1 → Expr ζ 0 n} {is : Fin 1 → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hal : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (his : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls 0 ps is i)
    (hmaj : E[Γ] ⊢ maj : .ind η 0 ls ps is) {γ : Fin n → S.Obj} (hγ : CtxVal E S H ν0 Γ γ) :
    den E S H ν0 Γ (.recr η 0 ls l ps ms mins is maj) γ = den E S H ν0 Γ (mins 0 0) γ ∧
      den E S H ν0 Γ (Inductive.motiveResult (ms 0) is maj) γ =
        den E S H ν0 Γ ((E.get η).block.caseFnType η ls ps ms 0 0) γ := by
  have h0 := hps 0
  have h1 := hps 1
  have hi := his 0
  rw [heq] at h0 h1 hi
  have h0 : E[Γ] ⊢ ps 0 : .sort (ls 0) := h0
  have h1 : E[Γ] ⊢ ps 1 : ps 0 := h1
  have hi : E[Γ] ⊢ is 0 : ps 0 := hi
  have m0 := (snd hE HS hΓ h0 hγ).2
  rw [den_sort] at m0
  have m0 := (mem_sortVal_iff).1 m0
  have m1 := (snd hE HS hΓ h1 hγ).2
  have mi := (snd hE HS hΓ hi hγ).2
  -- reflexivity
  have hidx : ∀ i, E[Γ] ⊢ (fun _ : Fin 1 => ps 1) i :
      (E.get η).block.indexType ls 0 ps (fun _ : Fin 1 => ps 1) i := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [heq]; exact h1
  have hEq : E[Γ] ⊢ .ind η 0 ls ps (fun _ : Fin 1 => ps 1) : .sort .zero := by
    have h := Defeq.indDF (η := η) (s := 0) hps hidx
    rw [heq] at h; exact h
  have hrefl : E[Γ] ⊢ .ctor η 0 0 ls ps Fin.elim0 Fin.elim0 :
      .ind η 0 ls ps (fun _ : Fin 1 => ps 1) := by
    have ht : ((E.get η).block.ctors 0 0).targetIndex ls ps Fin.elim0 = fun _ : Fin 1 => ps 1 := by
      rw [heq]
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := η) (s := 0) (c := 0) (ls := ls) (ps₁ := ps)
      (ps₂ := ps) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0) (recFds₁ := Fin.elim0)
      (recFds₂ := Fin.elim0) (fieldLevels := Fin.elim0) (recFieldLevels := Fin.elim0) hps
      (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
      (by rw [ht]; exact Defeq.indDF hps hidx)
    rwa [ht] at h
  have none_of : ∀ {e : Expr ζ 0 n} {is' : Fin 1 → Expr ζ 0 n}, E[Γ] ⊢ e : .ind η 0 ls ps is' →
      E[Γ] ⊢ .ind η 0 ls ps is' : .sort .zero → den E S H ν0 Γ e γ = none := by
    intro e is' he hT
    have m := (snd hE HS hΓ he hγ).2
    exact S.mem_of_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; rfl) m
  have hind : E[Γ] ⊢ .ind η 0 ls ps is : .sort .zero := by
    have h := Defeq.indDF (η := η) (s := 0) hps his
    rw [heq] at h; exact h
  have e1 := none_of hmaj hind
  have e2 := none_of hrefl hEq
  -- the two sides of the equation have the same value
  have e : den E S H ν0 Γ (ps 1) γ = den E S H ν0 Γ (is 0) γ := by
    obtain ⟨c, hc, hne⟩ := hv (fun i => (ls i).eval ν0) (fun p => den E S H ν0 Γ (ps p) γ)
      (fun i => den E S H ν0 Γ (is i) γ) m0 m1 mi
    have mm := (snd hE HS hΓ hmaj hγ).2
    rw [den_ind, hc, S.decode_tyVal, S.mem_zero] at mm
    exact hne.1 mm.2
  have hisv : (fun i => den E S H ν0 Γ (is i) γ) = fun _ : Fin 1 => den E S H ν0 Γ (ps 1) γ := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact e.symm
  refine ⟨?_, ?_⟩
  · have hres : E[Γ] ⊢ Inductive.motiveResult (ms 0) (fun _ : Fin 1 => ps 1)
        (.ctor η 0 0 ls ps Fin.elim0 Fin.elim0) : .sort l := by
      have h := (hE.entryWF η).block.caseType_typed (s := 0) (c := 0) hΓ hps hms
      have hc : (E.get η).block.caseFnType η ls ps ms 0 0 =
          Inductive.motiveResult (ms 0) (fun _ : Fin 1 => ps 1)
            (.ctor η 0 0 ls ps Fin.elim0 Fin.elim0) := by
        rw [caseFnType_Eq heq, motiveResult_Eq]
      have h : E[Γ] ⊢ (E.get η).block.caseFnType η ls ps ms 0 0 : .sort l := by
        rw [heq] at h ⊢; exact h
      rwa [hc] at h
    have hrec := Defeq.recrDF (E := E) (η := η) (s := 0) hal hps hms hmins hidx hrefl hres
    have hred := WHRed.iota (E := E) (η := η) (ls₁ := ls) (ls₂ := ls) (l := l) (ps₁ := ps)
      (ps₂ := ps) (ms := ms) (mins := mins) (s := 0) (c := 0) (is := fun _ : Fin 1 => ps 1)
      (fds := Fin.elim0) (recFds := Fin.elim0)
    have hrhs : (E.get η).block.iotaRhs η ls l ps ms mins 0 0 Fin.elim0 Fin.elim0 = mins 0 0 := by
      rw [heq]; rfl
    rw [hrhs] at hred
    have hd := (snd hE HS hΓ (WHRedS.defeq hE hΓ (.single hred) hrec) hγ).1
    rw [← hd, den_recr, den_recr, e1, e2, hisv]
  · rw [caseFnType_Eq heq, motiveResult_Eq]
    simp only [den_app]
    rw [e1, e2, e]

/-- **`Eq.rec` respects the relation.** -/
theorem eqGood_recr {M : StructModel.{u}} {J : Type v} {N : J → StructModel.{w}}
    {H₁ : HeadSem ζ M} {H₂ : ∀ j, HeadSem ζ (N j)} {hull : Hull E N H₂}
    {S : AsmStruct M (cmpAlg.{u} hull.val)} (HS₁ : HeadSound E M H₁ ν0)
    (HS₂ : ∀ j, HeadSound E (N j) (H₂ j) ν0) (h₁ : EqValid H₁ η) (h₂ : ∀ j, EqValid (H₂ j) η) :
    RecrGood E H₁ hull S η := by
  intro n Γ s ls l ps ms mins is maj hΓ hal hps hms hmins his hmaj _ ihmins _ γ δ hRC r hv
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain ⟨e₁, e₂⟩ := recrEq_valG hE heq HS₁ h₁ hΓ hal hps hms hmins his hmaj hRC.left
  have h := ihmins 0 0 γ δ hRC r fun j => (hv j).trans
    (recrEq_valG hE heq (HS₂ j) (h₂ j) hΓ hal hps hms hmins his hmaj (hRC.right j)).1
  rw [e₁, e₂]
  exact h

end eq

/-! ## Constants -/

section const

variable {M : StructModel.{u}} {J : Type v} {N : J → StructModel.{w}}
  {H₁ : HeadSem ζ M} {H₂ : ∀ j, HeadSem ζ (N j)} {hull : Hull E N H₂}
  {S : AsmStruct M (cmpAlg.{u} hull.val)} (hE : EnvWF E) (HS₁ : HeadSound E M H₁ ν0)
  (HS₂ : ∀ j, HeadSound E (N j) (H₂ j) ν0)
include hE HS₁

omit hE HS₁ in
/-- A constant is good as soon as it satisfies the relation. -/
theorem constGood_of_rt {k : ConstKind} {nl : ℕ} {η : Head ζ (.const k nl)}
    (h : ∀ ls : Fin nl → Level 0, RT H₁ hull S .nil (.const η ls) ((E.get η).constType{ls})) :
    ConstGood E H₁ hull S η := by
  intro ls u _ _ r hr
  have := h ls Fin.elim0 Fin.elim0 (RC.nil hull S) r (by simpa only [den_const] using hr)
  rwa [den_const] at this

include HS₂

/-- **A definition is good** as soon as its value satisfies the relation. -/
theorem constGood_def {nl : ℕ} {η : Head ζ (.const .def nl)}
    (h : ∀ ls : Fin nl → Level 0,
      RT H₁ hull S .nil ((E.get η).defValue{ls}) ((E.get η).constType{ls})) :
    ConstGood E H₁ hull S η := by
  refine constGood_of_rt fun ls => ?_
  obtain ⟨u, hT⟩ := (hE.entryWF η).type
  have hT := hT.instLevel ls
  have hv := (hE.entryWF η).value.instLevel ls
  have hd : E[.nil] ⊢ .const η ls ≡ (E.get η).defValue{ls} : (E.get η).constType{ls} :=
    Defeq.delta (Γ := .nil) (η := η) (ls := ls) (by simpa using hT.wkClosed (Γ := .nil))
      (hv.wkClosed (Γ := .nil))
  exact rt_conv_tm hE HS₁ HS₂ .nil hd (h ls)

end const

/-! ## Operations of `Nat` -/

section ops

/-- The type `Nat → … → Nat` with `k` arguments. -/
def natArr (η : Head ζ (.inductive nSig)) : ℕ → {n : ℕ} → Expr ζ 0 n
  | 0, _ => mN η
  | k + 1, _ => .forallE (mN η) (natArr η k)

/-- `b` applied to the literals `ys`. -/
def litApps (η : Head ζ (.inductive nSig)) {n : ℕ} (b : Expr ζ 0 n) (ys : List ℕ) : Expr ζ 0 n :=
  ys.foldl (fun e y => .app e (natLitM η y)) b

theorem natArr_subst (η : Head ζ (.inductive nSig)) : ∀ (k : ℕ) {m m' : ℕ} (σ : Subst ζ 0 m m'),
    (natArr η k : Expr ζ 0 m).subst σ = natArr η k
  | 0, _, _, σ => by
    rw [natArr, natArr, mN, mN, Expr.subst]
    congr 1 <;> funext i <;> exact i.elim0
  | k + 1, _, _, σ => by
    rw [natArr, natArr, Expr.subst, natArr_subst η k]
    exact congrArg (fun t => Expr.forallE t _) (natArr_subst η 0 σ)

theorem natArr_typed {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock) :
    ∀ (k : ℕ) {n : ℕ} {Γ : Ctx ζ 0 0 n}, ∃ l : Level 0, l.eval ν0 ≠ 0 ∧ E[Γ] ⊢ natArr η k : .sort l
  | 0, _, _ => ⟨.succ .zero, by simp, indN_typed hn⟩
  | k + 1, _, Γ => by
    obtain ⟨l, hl, h⟩ := natArr_typed hn k (Γ := Γ.snoc (mN η))
    exact ⟨.imax (.succ .zero) l, by rw [Level.eval_imax]; exact ModelCore.imax_ne_zero hl,
      .forallEDF (indN_typed hn) h h⟩

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  {J : Type v} {N : J → StructModel.{w}} {H₂ : ∀ j, HeadSem ζ (N j)}
  (hull : Hull E N H₂) (hΛ : Cardinal.lift.{u} (Cardinal.mk hull.Λ) < κ 0)
  {H₁ : HeadSem ζ (MC hm hi hull hΛ)} {η : Head ζ (.inductive nSig)}
  (hE : EnvWF E) (HS₁ : HeadSound E (MC hm hi hull hΛ) H₁ ν0)
  (HS₂ : ∀ j, HeadSound E (N j) (H₂ j) ν0) (hn : (E.get η).block = nBlock)
  (hok : NaturalModel.Struct3.SK.BlockOK (KC hm hi hull hΛ η) (recrVal (KC hm hi hull hΛ η)) E H₁ η)
include hE HS₁ HS₂ hn hok

/-- **A closed term of type `Nat → … → Nat` whose values at the literals are literals** satisfies the
relation. -/
theorem rt_natArr (f : List ℕ → ℕ) : ∀ (k : ℕ) (e : Expr ζ 0 0), E[.nil] ⊢ e : natArr η k →
    (∀ ys : List ℕ, ys.length = k → E[.nil] ⊢ litApps η e ys ≡ natLitM η (f ys) : mN η) →
    RT H₁ hull (SC hm hi hull hΛ) .nil e (natArr η k)
  | 0, e, _, h => rt_conv_tm hE HS₁ HS₂ .nil (h List.nil rfl)
      (rt_lit hm hi hull hΛ hE HS₁ hn hok _)
  | k + 1, e, he, h => by
    intro γ δ hRC r hv
    obtain ⟨l, hl, hT⟩ := natArr_typed hn k (Γ := Ctx.nil.snoc (mN η))
    have hN : E[(.nil : Ctx ζ 0 0 0)] ⊢ mN η : .sort (.succ .zero) := indN_typed hn
    have hΓt : E[Ctx.nil.snoc (mN η)] ⊢ ok := .snoc .nil ⟨_, hN⟩
    have mf := (snd hE HS₁ .nil he hRC.left).2
    rw [natArr, den_forallE_eq hE hΓt hT, StructModel.decode_tyVal] at mf ⊢
    refine (relO_pi _ hl mf).2 fun x a hx _ s hs => ?_
    obtain ⟨m, hxm, ham⟩ := (relO_natC hm hi hΛ _ hE HS₁ hn hok γ).1 hx
    have hty : E[.nil] ⊢ .app e (natLitM η m) : natArr η k := by
      have h := Defeq.appDF hN hT he (natLit_typed hn m) (hT.inst_congr (natLit_typed hn m))
      rwa [Expr.inst, natArr_subst] at h
    have R := rt_natArr (fun ys => f (m :: ys)) k (.app e (natLitM η m)) hty
      (fun ys hys => h (m :: ys) (by simp [hys])) γ δ hRC s fun j => by
        rw [hs j, den_app, den_lit, hv j, ham j]
    rw [den_app, den_lit, ← hxm] at R
    have e1 : den E (MC hm hi hull hΛ) H₁ ν0 .nil (natArr η k) γ =
        den E (MC hm hi hull hΛ) H₁ ν0 (Ctx.nil.snoc (mN η)) (natArr η k)
          (Fin.snoc (α := fun _ => (MC hm hi hull hΛ).Obj) γ
            ((MC hm hi hull hΛ).enc _ x)) := by
      have := (substFacts (M := MC hm hi hull hΛ) (H := H₁) (ν := ν0) hE).inst .nil hT
        (natLit_typed hn m) γ
      rw [Expr.inst, natArr_subst, den_lit, ← hxm] at this
      exact this
    rw [e1, decode_of_typ hE HS₁ hΓt hT (ctxVal_snoc hRC.left x)] at R
    exact R

/-- **The operations of `Nat` are good**: constants of type `Nat → … → Nat` with literals as values
at the literals, up to conversion. -/
theorem constGood_natOp {k : ConstKind} {nl : ℕ} {θ : Head ζ (.const k nl)} (ar : ℕ)
    (f : List ℕ → ℕ) (hT : ∀ ls : Fin nl → Level 0, (E.get θ).constType{ls} = natArr η ar)
    (h : ∀ (ls : Fin nl → Level 0) (ys : List ℕ), ys.length = ar →
      E[.nil] ⊢ litApps η (.const θ ls) ys ≡ natLitM η (f ys) : mN η) :
    ConstGood E H₁ hull (SC hm hi hull hΛ) θ := by
  refine constGood_of_rt fun ls => ?_
  have hc : E[.nil] ⊢ .const θ ls : (E.get θ).constType{ls} := by
    obtain ⟨l, _, hl⟩ := natArr_typed hn ar (Γ := (.nil : Ctx ζ 0 0 0))
    exact Defeq.constDF (Γ := .nil) (η := θ) (ls := ls) (l := l)
      (show E[.nil] ⊢ (E.get θ).constType{ls} : .sort l by rw [hT ls]; exact hl)
  rw [hT ls] at hc ⊢
  exact rt_natArr hm hi hull hΛ hE HS₁ HS₂ hn hok f ar _ hc (h ls)

omit HS₂ hn hok in
/-- **`False.rec`**: a context with a proof of an empty proposition has no valuation. -/
theorem emptyGood_recr {S : NaturalModel.Struct3.SK.SmallModelK (MC hm hi hull hΛ)} {ι : IndSig}
    {θ : Head ζ (.inductive ι)}
    (hok : NaturalModel.Struct3.SK.BlockOK S (recrVal S) E H₁ θ)
    (hlev : (E.get θ).block.level = .zero) (hc : ∀ s, ι.nctors s = 0) :
    RecrGood E H₁ hull (SC hm hi hull hΛ) θ := by
  intro n Γ s ls l ps ms mins is maj hΓ _ _ _ _ _ hmaj _ _ _ γ δ hRC
  exfalso
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hok
  have hlev₀ : I₀.level = .zero := by
    rw [← NaturalModel.Struct3.SK.block_level_of_pre pre, hlev]
  have hmem := (snd hE HS₁ hΓ hmaj hRC.left).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (MC hm hi hull hΛ).Mem _ ((MC hm hi hull hΛ).decode
    (NaturalModel.Struct3.SK.Block.indVal E₀ _ H₀ I₀ _ _ S s _)) at hmem
  have h0 : Level.eval (fun i => (ls i).eval ν0) (Level.zero : Level ι.nlevels) = 0 := rfl
  simp only [NaturalModel.Struct3.SK.Block.indVal, hlev₀, h0] at hmem
  rw [(MC hm hi hull hΛ).decode_tyVal, (MC hm hi hull hΛ).mem_zero,
    (MC hm hi hull hΛ).prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨-, ⟨t⟩⟩ := hmem
  cases t with
  | sup x a ch => exact Fin.elim0 (Fin.cast (hc s) a.1)

end ops

/-! ## Heads of a prefix -/

/-- `A`, with the constants from the prefix only. -/
def below {ζ₀ : Sigs} (φ : ζ₀ ⟶ ζ) (A : Allow ζ) : Allow ζ :=
  { A with const := fun η => A.const η ∧ ∃ η₀, η = Head.map φ η₀ }

/-- **A term from a prefix uses heads of the prefix.** -/
theorem uses_below {ζ₀ : Sigs} (φ : ζ₀ ⟶ ζ) (pf : ProofOracle ζ) (A : Allow ζ) {n : ℕ}
    (Γ : Ctx ζ 0 0 n) (e : Expr ζ₀ 0 n) (h : Uses pf A Γ (e.map φ)) :
    Uses pf (below φ A) Γ (e.map φ) := by
  match e with
  | .var _ => rw [Expr.map, Uses]; trivial
  | .sort _ => rw [Expr.map, Uses]; trivial
  | .ind .. => rw [Expr.map, Uses]; trivial
  | .quot .. => rw [Expr.map, Uses]; trivial
  | .forallE .. => rw [Expr.map, Uses]; trivial
  | .const η ls =>
    rw [Expr.map, Uses] at h ⊢
    exact h.imp_right fun h => ⟨h, η, rfl⟩
  | .ctor η s c ls ps fds recFds =>
    rw [Expr.map, Uses] at h ⊢
    exact h.imp_right fun ⟨h, h₁, h₂⟩ =>
      ⟨h, fun f => uses_below φ pf A Γ (fds f) (h₁ f), fun f => uses_below φ pf A Γ (recFds f) (h₂ f)⟩
  | .recr η s ls l ps ms mins is maj =>
    rw [Expr.map, Uses] at h ⊢
    exact h.imp_right fun ⟨h, h₁, h₂⟩ =>
      ⟨h, fun s c => uses_below φ pf A Γ (mins s c) (h₁ s c), uses_below φ pf A Γ maj h₂⟩
  | .quotMk η l α r a =>
    rw [Expr.map, Uses] at h ⊢
    exact h.imp_right fun ⟨h, h₁⟩ => ⟨h, uses_below φ pf A Γ a h₁⟩
  | .quotLift η l₁ l₂ α r β f c a =>
    rw [Expr.map, Uses] at h ⊢
    exact h.imp_right fun ⟨h, h₁, h₂⟩ => ⟨h, uses_below φ pf A Γ f h₁, uses_below φ pf A Γ a h₂⟩
  | .quotInd η l α r β f a =>
    rw [Expr.map, Uses] at h ⊢
    exact h.imp_right fun ⟨h, h₁, h₂⟩ => ⟨h, uses_below φ pf A Γ f h₁, uses_below φ pf A Γ a h₂⟩
  | .app f a =>
    rw [Expr.map, Uses] at h ⊢
    exact h.imp_right fun ⟨h₁, h₂⟩ => ⟨uses_below φ pf A Γ f h₁, uses_below φ pf A Γ a h₂⟩
  | .lam t b =>
    rw [Expr.map, Uses] at h ⊢
    exact h.imp_right fun h₁ => uses_below φ pf A _ b h₁
  | .letE t v b =>
    rw [Expr.map, Uses] at h ⊢
    refine h.imp_right fun h₁ => ?_
    rw [← Expr.map_inst] at h₁ ⊢
    exact uses_below φ pf A Γ (b.inst v) h₁
termination_by e.measure
decreasing_by
  all_goals first
    | exact Expr.measure_inst ..
    | exact measure_ctor_field ..
    | exact measure_ctor_recField ..
    | exact Expr.measure_recr_case ..
    | exact Expr.measure_recr_major ..
    | exact Expr.measure_lt (by simp [Expr.headRank]) (by simp [Expr.size, Expr.sizeWith, Var] <;> omega)

/-! ## All constants of an environment -/

/-- The value of a definition of a prefix. -/
theorem defValue_map {ζ₁ ζ₂ : Sigs} (φ : ζ₁ ⟶ ζ₂) {nl : ℕ} (entry : Entry ζ₁ (.const .def nl)) :
    (entry.map φ).defValue = entry.defValue.map φ := by
  cases entry; rfl

section all

variable {M : StructModel.{u}} {J : Type v} {N : J → StructModel.{w}}
  {H₁ : HeadSem ζ M} {H₂ : ∀ j, HeadSem ζ (N j)} {hull : Hull E N H₂}
  {S : AsmStruct M (cmpAlg.{u} hull.val)} (hE : EnvWF E) (HS₁ : HeadSound E M H₁ ν0)
  (HS₂ : ∀ j, HeadSound E (N j) (H₂ j) ν0) {pf : ProofOracle ζ} (hpf : OracleOK E pf)
include hE HS₁ HS₂ hpf

/-- **The constants of a class are good** when each of them is good by itself or is a definition
whose values keep heads of the class only. -/
theorem constGood_all {A : Allow ζ} (hq : ∀ η, ¬ A.quot η)
    (hct : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), A.ctor η → CtorGood E H₁ hull S η)
    (hre : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), A.recr η → RecrGood E H₁ hull S η)
    (hco : ∀ {k : ConstKind} {nl : ℕ} (η : Head ζ (.const k nl)), A.const η →
      ConstGood E H₁ hull S η ∨ ∃ e : k = .def, ∀ ls : Fin nl → Level 0,
        Uses pf A .nil ((E.get (e ▸ η : Head ζ (.const .def nl))).defValue{ls})) :
    Good E H₁ hull S A := by
  have key : ∀ {ζ₀ : Sigs} (E₀ : Env ζ₀) (pre : E₀.as ⟶ E.as) {k : ConstKind} {nl : ℕ}
      (η₀ : Head ζ₀ (.const k nl)), A.const (η₀.map pre.sigs) →
      ConstGood E H₁ hull S (η₀.map pre.sigs) := by
    intro ζ₀ E₀
    induction E₀ with
    | nil => intro _ _ _ η₀; cases η₀
    | @snoc ζ₀ sig E₀ entry ih =>
      intro pre k nl η₀ hA
      let st : E₀.as ⟶ (E₀.snoc entry).as := (Env.Prefix.step .refl : Env.Prefix E₀ (E₀.snoc entry))
      let pre₀ : E₀.as ⟶ E.as := st ≫ pre
      have hs : pre₀.sigs = Env.Prefix.sigs st ≫ pre.sigs := Env.forget.map_comp st pre
      have hthere : ∀ {k : ConstKind} {nl : ℕ} (θ : Head ζ₀ (.const k nl)),
          (Head.there θ).map pre.sigs = θ.map pre₀.sigs := fun θ => by
        rw [hs]; exact ((Head.functor _).map_comp_apply (Env.Prefix.sigs st) pre.sigs θ).symm
      cases η₀ with
      | there η₀ => rw [hthere] at hA ⊢; exact ih pre₀ η₀ hA
      | here =>
        rcases hco _ hA with h | ⟨e, h⟩
        · exact h
        subst e
        have hval : (E.get (Head.here.map pre.sigs)).defValue = entry.defValue.map pre₀.sigs := by
          rw [Env.get_map pre Head.here, hs]
          refine (defValue_map pre.sigs _).trans ?_
          refine (congrArg (Expr.map pre.sigs) (defValue_map (Env.Prefix.sigs st) entry)).trans ?_
          exact ((Expr.functor nl 0).map_comp_apply (Env.Prefix.sigs st) pre.sigs entry.defValue).symm
        have HG : Good E H₁ hull S (below pre₀.sigs A) :=
          ⟨fun η ⟨hη, η₁, e⟩ => by subst e; exact ih pre₀ η₁ hη, hct, hre, hq⟩
        refine constGood_def hE HS₁ HS₂ fun ls => ?_
        refine fundamentalN hE HS₁ HS₂ hpf HG .nil ((hE.entryWF _).value.instLevel ls) ?_
        have h := h ls
        dsimp only at h
        rw [hval, ← Expr.map_instL] at h ⊢
        exact uses_below pre₀.sigs pf A .nil _ h
  exact ⟨fun η hA => key E (Env.Prefix.refl) η hA, hct, hre, hq⟩

end all

end NaturalModel.Tower.Cmp
