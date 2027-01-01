import Hydropus.Univ.PartialFund
import Hydropus.Univ.PartialTree
import NaturalModel.Er.Gen.Oracles

/-!
# The oracles over a set of judgements, and their laws

`CvJ`, `AbJ`, `SubJ`, `DcJ` are the oracles `CvG`, `AbG`, `SubT`, `DcG` with members of `J` where the laws use soundness, and without the types of
the sides of a conversion. The laws: `CvJ.den_eq` (a conversion keeps the value), `AbJ.not_ok` (contradictory guards hold at no valuation),
`DcJ.sound` (a smaller call is smaller in the measure `genR`). `SubJ`, `DcJ` and the last law are the text of `Er/Gen/Oracles.lean` with the edits
below. The measure of a structural call is well founded at the instances where `J` has a constructor (`ChildJ`).
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean EraseProof
open NaturalModel.Struct3 (ν0)

partial_transport Metalean.StructSemantics.den_subst Metalean.StructSemantics.den_recr Metalean.StructSemantics.ModelCore.lam_zero
  NaturalModel.E4.Gen.GuardsOK Metalean.StructSemantics.mem_app_forallE Metalean.StructSemantics.isTrue_forallE
  Metalean.StructSemantics.IsTrue.mem_none NaturalModel.Struct3.WfFix.WfSem NaturalModel.Struct3.WfFix.ctxVal_mem NaturalModel.E4.Gen.genR_wf
  NaturalModel.E4.Gen.rdV_eq Metalean.StructSemantics.den_apps Metalean.StructSemantics.ctxVal_subst

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.E4
open _root_.NaturalModel.E4.Gen (Guards Typed falsum)

variable {ζ : Sigs}

/-- A substitution whose terms have their judgements in `J`. -/
def SubstJ (J : Judg ζ) {m n : ℕ} (Θ : Ctx ζ 0 0 m) (Γ : Ctx ζ 0 0 n) (σ : Subst ζ 0 m n) : Prop := ∀ v, J Γ (σ v) (σ v) ((Θ.get v).subst σ)

set_option autoImplicit true in
/-- **Conversion under the guards `G`**, with `J` at a kernel conversion, at the bodies of `λ`, at proofs and at proofs of equations. -/
inductive CvJ (E : Env ζ) (J : Judg ζ) : {n : ℕ} → (Γ : Ctx ζ 0 0 n) → (G : Guards ζ n) → Expr ζ 0 n → Expr ζ 0 n → Prop
  | defeq : J Γ a b T → CvJ E J Γ G a b
  | guard : (a, b) ∈ G → CvJ E J Γ G a b
  | symm : CvJ E J Γ G a b → CvJ E J Γ G b a
  | trans : CvJ E J Γ G a b → CvJ E J Γ G b c → CvJ E J Γ G a c
  | lam {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {A : Expr ζ 0 n} {l l' : Level 0} {b b' B : Expr ζ 0 (n + 1)}
      (G₀ : Guards ζ n) : E[Γ] ⊢ A : .sort l → J (Γ.snoc A) b b B → J (Γ.snoc A) b' b' B → J (Γ.snoc A) B B (.sort l') →
      (∀ p ∈ G₀, p ∈ G ∧ Typed E Γ p.1 ∧ Typed E Γ p.2) →
      CvJ E J (Γ.snoc A) (G₀.map fun p => (p.1.wk, p.2.wk)) b b' → CvJ E J Γ G (.lam A b) (.lam A b')
  | subst {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {m : ℕ} (Θ : Ctx ζ 0 0 m) (σ₁ σ₂ : Subst ζ 0 m n) (F B : Expr ζ 0 m) :
      E[Θ] ⊢ ok → E[Θ] ⊢ F : B → SubstWF E Θ Γ σ₁ → SubstWF E Θ Γ σ₂ →
      (∀ v, CvJ E J Γ G (σ₁ v) (σ₂ v)) → CvJ E J Γ G (F.subst σ₁) (F.subst σ₂)
  | proofs : J Γ a a A → J Γ A A (.sort .zero) → J Γ b b B → J Γ B B (.sort .zero) → CvJ E J Γ G a b
  | eqn {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {pr A α a b : Expr ζ 0 n} {l l' : Level 0} (ηeq : Head ζ (.inductive Eq.sig)) :
      (E.get ηeq).block = Eq.block → J Γ pr pr A → CvJ E J Γ G A (Quot.eqApp ηeq l α a b) →
      J Γ (Quot.eqApp ηeq l α a b) (Quot.eqApp ηeq l α a b) (.sort l') → J Γ α α (.sort l) → J Γ a a α → J Γ b b α → CvJ E J Γ G a b
  | app : CvJ E J Γ G f f' → CvJ E J Γ G a a' → CvJ E J Γ G (.app f a) (.app f' a')
  | ind {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
      {ps ps' : Fin ι.nparams → Expr ζ 0 n} {is is' : Fin (ι.nindices s) → Expr ζ 0 n} :
      (∀ p, CvJ E J Γ G (ps p) (ps' p)) → (∀ i, CvJ E J Γ G (is i) (is' i)) → CvJ E J Γ G (.ind η s ls ps is) (.ind η s ls ps' is')
  | ctor {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
      {ls : Fin ι.nlevels → Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
      {fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 n} {rs rs' : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} :
      (∀ p, CvJ E J Γ G (ps p) (ps' p)) → (∀ f, CvJ E J Γ G (fds f) (fds' f)) → (∀ f, CvJ E J Γ G (rs f) (rs' f)) →
      CvJ E J Γ G (.ctor η s c ls ps fds rs) (.ctor η s c ls ps' fds' rs')
  | recr {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
      {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' : Expr ζ 0 n} : (∀ i, CvJ E J Γ G (is i) (is' i)) →
      CvJ E J Γ G maj maj' → CvJ E J Γ G (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps ms mins is' maj')

/-- **The guards contradict each other**: a proposition with a proof is equal under the guards to one that implies every proposition. -/
def AbJ (E : Env ζ) (J : Judg ζ) {n : ℕ} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) : Prop :=
  ∃ pr A F q : Expr ζ 0 n, J Γ pr pr A ∧ CvJ E J Γ G A F ∧ J Γ q q (.forallE F falsum)

variable {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {J : Judg ζ}

variable (E H J) in
/-- The equations of `J` are valid in the model. -/
def EqJ : Prop := ∀ (ηeq : Head ζ (.inductive Eq.sig)) (l l' : Level 0) {n : ℕ} (Γ : Ctx ζ 0 0 n) (α a b : Expr ζ 0 n),
  (E.get ηeq).block = Eq.block → J Γ (Quot.eqApp ηeq l α a b) (Quot.eqApp ηeq l α a b) (.sort l') → EqValid H ηeq fun i => (![l] i).eval ν0

/-- The value of a `Π`-type into propositions. -/
theorem den_pi0 (hE : EnvWF E) {n : ℕ} {Γ : Ctx ζ 0 0 n} {t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {l : Level 0} (hΓt : E[Γ.snoc t] ⊢ ok)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l) (hl : l.eval ν0 = 0) (γ : Fin n → M.Obj) : ∃ c, den E M H ν0 Γ (.forallE t t') γ = M.tyVal ⟨0, c⟩ := by
  rw [den_forallE_eq hE hΓt ht']; generalize l.eval ν0 = k at *; subst hl; exact ⟨_, rfl⟩

/-- An application whose type is a proposition, at a member of the domain. -/
theorem mem_app0 (hE : EnvWF E) {n : ℕ} {Γ : Ctx ζ 0 0 n} {t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {l : Level 0} (hΓt : E[Γ.snoc t] ⊢ ok)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l) (hl : l.eval ν0 = 0) {γ : Fin n → M.Obj} {f a : M.Obj}
    (hf : M.Mem f (M.decode (den E M H ν0 Γ (.forallE t t') γ))) (ha : M.Mem a (M.decode (den E M H ν0 Γ t γ)))
    (hB : ∃ c, den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ a) = M.tyVal ⟨0, c⟩) :
    M.Mem (M.app f a) (M.decode (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ a))) := by
  obtain ⟨x, rfl⟩ := ha; obtain ⟨c, hc⟩ := hB
  have h := mem_app_forallE hE hΓt ht' hf rfl x
  rw [hl, hc, M.decodeAt_tyVal'] at h
  rwa [hc, M.decode_tyVal]

section laws
variable (hE : EnvWF E) (HJ : JSound E H J) (hEq : EqJ E H J)
include hE HJ hEq

/-- **The conversion over `J` keeps the value** where the guards hold: the law `SysJ.cv`. -/
theorem CvJ.den_eq {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {G : Guards ζ n} {a b : Expr ζ 0 n} (h : CvJ E J Γ G a b) {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν0 Γ γ) (hG : GuardsOK E H Γ G γ) : den E M H ν0 Γ a γ = den E M H ν0 Γ b γ := by
  induction h with
  | defeq h => exact (HJ.snd h hΓ γ hγ).1
  | guard h => exact hG _ h
  | symm _ ih => exact (ih hΓ hγ hG).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ hΓ hγ hG).trans (ih₂ hΓ hγ hG)
  | @lam n Γ G A l l' b b' B G₀ hA hb hb' hB h₀ _ ih =>
    have hΓA := hΓ.snoc ⟨_, hA⟩
    rw [den_lam_eq hE hΓA (HJ.defeq hb) (HJ.defeq hB), den_lam_eq hE hΓA (HJ.defeq hb') (HJ.defeq hB)]
    by_cases hl : l'.eval ν0 = 0
    · rw [hl, ModelCore.lam_zero, ModelCore.lam_zero]
    · have key := fun x => ih hΓA (ctxVal_snoc hγ x) fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        obtain ⟨hq', ⟨_, h1⟩, ⟨_, h2⟩⟩ := h₀ q hq
        exact ((substFacts hE).wk hΓ ⟨_, hA⟩ h1 _ _).trans ((hG q hq').trans ((substFacts hE).wk hΓ ⟨_, hA⟩ h2 _ _).symm)
      choose g hg using body_mem hγ (HJ.snd hB hΓA) (HJ.snd hb hΓA)
      rw [M.lam_eq _ hl _ g (fun x => (hg x).symm), M.lam_eq _ hl _ g (fun x => (key x).symm.trans (hg x).symm)]
  | subst Θ σ₁ σ₂ F B hΘ hF h₁ h₂ _ ih =>
    rw [den_subst hE hΘ hΓ h₁ hF, den_subst hE hΘ hΓ h₂ hF]
    exact congrArg _ (funext fun v => ih v hΓ hγ hG)
  | proofs ha hA hb hB =>
    have pr : ∀ {c C}, J _ c c C → J _ C C (.sort .zero) → den E M H ν0 _ c γ = none := fun {c C} hc hC => by
      have h := (HJ.snd hc hΓ γ hγ).2
      rw [HJ.decode hΓ hγ hC] at h
      exact ((ModelCore.mem_zero M.toModelCore).1 h).1
    rw [pr ha hA, pr hb hB]
  | @eqn n Γ G pr A α a b l l' ηeq he hp _ hQ hα ha hb ih =>
    have hp' := (HJ.snd hp hΓ γ hγ).2
    rw [ih hΓ hγ hG] at hp'
    have hα' := (HJ.snd hα hΓ γ hγ).2; rw [den_sort] at hα'
    obtain ⟨c, hc, hcc⟩ := hEq ηeq l l' Γ α a b he hQ (good_of_mem_sortVal hα') (fun p => den E M H ν0 Γ ((![α, a] : Fin 2 → Expr ζ 0 n) p) γ)
      (fun i => den E M H ν0 Γ ((![b] : Fin 1 → Expr ζ 0 n) i) γ) (mem_sortVal_iff.mp hα') (HJ.snd ha hΓ γ hγ).2 (HJ.snd hb hΓ γ hγ).2
    rw [Quot.eqApp, den_ind] at hp'
    erw [hc, M.decode_tyVal] at hp'
    exact hcc.1 ⟨hp'.choose⟩
  | app _ _ ihf iha => rw [den_app, den_app, ihf hΓ hγ hG, iha hΓ hγ hG]
  | ind _ _ ihp ihi => rw [den_ind, den_ind, funext fun p => ihp p hΓ hγ hG, funext fun i => ihi i hΓ hγ hG]
  | ctor _ _ _ ihp ihf ihr =>
    rw [den_ctor, den_ctor, funext fun p => ihp p hΓ hγ hG, funext fun f => ihf f hΓ hγ hG, funext fun f => ihr f hΓ hγ hG]
  | recr _ _ ihi ihm => rw [den_recr, den_recr, funext fun i => ihi i hΓ hγ hG, ihm hΓ hγ hG]

/-- **Contradictory guards hold at no valuation**: the law `SysJ.ab`. -/
theorem AbJ.not_ok {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {G : Guards ζ n} (h : AbJ E J Γ G) {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν0 Γ γ) : ¬ GuardsOK E H Γ G γ := by
  intro hG
  obtain ⟨pr, A, F, q, hp, hc, hq⟩ := h
  have hp' := (HJ.snd hp hΓ γ hγ).2
  rw [hc.den_eq hE HJ hEq hΓ hγ hG] at hp'
  obtain ⟨⟨_, hF⟩, -⟩ := (HJ.defeq hq).regular.choose_spec.forallE_inv
  have hΓ1 := hΓ.snoc ⟨_, hF⟩
  have hS : E[Γ.snoc F] ⊢ .sort .zero : .sort (.succ .zero) := .sortDF
  have hΓ2 := hΓ1.snoc ⟨_, hS⟩
  have hv : E[(Γ.snoc F).snoc (.sort .zero)] ⊢ .var (Fin.last _) : .sort .zero :=
    EraseProof.Test.NV1.var_of_get hΓ2 _ (by simp [Expr.wk, Expr.wkFrom])
  have h1 := mem_app0 hE hΓ1 (.forallEDF hS hv hv) (by simp [Level.eval_imax, Nat.imax, Level.eval_zero]) (HJ.snd hq hΓ γ hγ).2 hp'
    (den_pi0 hE hΓ2 hv rfl _)
  let c : M.U 0 := M.propEquiv.symm ⟨False⟩
  have h2 := mem_app0 hE hΓ2 hv rfl h1 (a := M.tyVal ⟨0, c⟩) (by rw [den_sort, sortVal, M.decode_tyVal]; exact M.tyVal_mem_univ M.good_zero c)
    ⟨c, by rw [den_var, Fin.snoc_last]⟩
  rw [den_var, Fin.snoc_last, M.decode_tyVal] at h2
  have := (M.prop_nonempty_iff c).1 ⟨h2.choose⟩
  simp [c] at this

end laws

variable (E H J) in
/-- The recursive arguments are well founded at the instances where `J` has a constructor. -/
def ChildJ : Prop := ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n)
  (rs : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n) (T : Expr ζ 0 n), J Γ (.ctor η s c ls ps fds rs) (.ctor η s c ls ps fds rs) T →
  ∀ pv, WellFounded (Child E H η (fun i => (ls i).eval ν0) pv)

end Pm.NaturalModel.E4.Gen

open Pm.NaturalModel.E4.Gen (Judg JSound EqJ ChildJ SubstJ CvJ CvJ.den_eq mem_app0 den_pi0)

/-! ## Induction along a relation, from one judgement of `J` -/

partial_source NaturalModel.Tower.WfPrem skip den_typeEq app_den_lam with
  "(HS : HeadSound E M H ν0)" => "{J : Judg ζ} (HJ : JSound E H J)" "HS" => "HJ"
  "omit HJ in\n/-- `Π`-types" => "end sem\nend NaturalModel.Struct3.WfFix\n#exit\n/-- "
  "M.Mem (o x) (M.decode (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ x)))) :" =>
    "M.Mem (o x) ⟨l.eval ν0, M.decodeAt (l.eval ν0) (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ x))⟩) :"
  "by rw [← decode_of_typ hE HJ hΓt ht' (ctxVal_snoc hγ x)]; exact ho _ ⟨x, rfl⟩" => "ho _ ⟨x, rfl⟩"
  "exact tyVal_mem_sortVal _ rfl" => "erw [sortVal, M.decodeAt_tyVal']; exact M.tyVal_mem_univ M.good_zero _"
  "⟨_, a0⟩ a1 g4" => "⟨_, a0⟩ (.sortDF (l := .zero)) g4" "E[.nil] ⊢ t : indTy u v W" => "J .nil t t (indTy u v W)"
  "ht.regular" => "(HJ.defeq ht).regular" "snd hE HJ hΓ0 ht g0" => "HJ.snd ht hΓ0 _ g0"
  "  obtain ⟨α, C, r, rfl⟩ := eq_snoc3 γ\n  have hγ' := hγ\n  obtain ⟨⟨⟨-, m0⟩" =>
    "  have hΓ7 := hΓ6.snoc ⟨_, t6⟩
  have p6 := app_typed (t := #0) (t' := .sort .zero) (var_of_get hΓ7 4 rfl) (var_of_get hΓ7 6 rfl)
  have p5 := Defeq.forallEDF t6 p6 p6; have p4 := Defeq.forallEDF t5 p5 p5; have p3 := Defeq.forallEDF t4 p4 p4
  have p2 := Defeq.forallEDF t3 p3 p3; have p1 := Defeq.forallEDF t2 p2 p2
  obtain ⟨α, C, r, rfl⟩ := eq_snoc3 γ\n  have hγ' := hγ\n  obtain ⟨⟨⟨-, m0⟩"
  "mem_appM hE HJ hΓ0 t0 p0 g0 f0 m0" => "mem_app0 hE hΓ1 (Defeq.forallEDF t1 p1 p1) (by simp [Level.eval_imax]) f0 m0 (den_pi0 hE hΓ2 p1 (by simp [Level.eval_imax]) _)"
  "mem_appM hE HJ hΓ1 t1 p1 g1 f1 m1" => "mem_app0 hE hΓ2 p1 (by simp [Level.eval_imax]) f1 m1 (den_pi0 hE hΓ3 p2 (by simp [Level.eval_imax]) _)"
  "mem_appM hE HJ hΓ2 t2 p2 g2 f2 m2" => "mem_app0 hE hΓ3 p2 (by simp [Level.eval_imax]) f2 m2 (den_pi0 hE hΓ4 p3 (by simp [Level.eval_imax]) _)"
  "mem_appM hE HJ hΓ3 t3 p3 g3 f3 hh" => "mem_app0 hE hΓ4 p3 (by simp [Level.eval_imax]) f3 hh (den_pi0 hE hΓ5 p4 (by simp [Level.eval_imax]) _)"
  "mem_appM hE HJ hΓ4 t4 p4 g4 f4 mP" => "mem_app0 hE hΓ5 p4 (by simp [Level.eval_imax]) f4 mP (den_pi0 hE hΓ6 p5 (by simp [Level.eval_imax]) _)"
  "  have k7 : E" => "  have hΔ9 := hΔ8.snoc ⟨_, e0⟩
  have k9 := app_typed (t := #0) (t' := .sort .zero) (var_of_get hΔ9 4 rfl) (var_of_get hΔ9 6 rfl)\n  have k7 : E"
  "mem_appM hE HJ hΔ6 d0 d1 g6 mq (a := y) (by rw [den_var]; exact my)" =>
    "mem_app0 hE hΔ8 (.forallEDF e0 k9 k9) (by simp [Level.eval_imax]) mq (a := y) (by rw [den_var]; exact my) (den_pi0 hE hΔ9 k9 rfl _)"
  "mem_appM hE HJ hΔ8 e0 e1 (ctxVal_mem g6 (x := y) (by rw [den_var]; exact my)) r1\n        (a := p) (by simp only [den_app, den_var]; exact mp)" =>
    "mem_app0 hE hΔ9 k9 rfl r1 (a := p) (by simp only [den_app, den_var]; exact mp) ⟨c y, by simp only [den_app, den_var]; exact hP _ my⟩"
  "mem_appM hE HJ hΓ5 t5 p5 g5 f5 hstep.mem_none" =>
    "mem_app0 hE hΓ6 p5 (by simp [Level.eval_imax]) f5 hstep.mem_none (den_pi0 hE hΓ7 p6 rfl _)"
  "mem_appM hE HJ hΓ6 t6 p6 g6 f6 (a := x) (by rw [den_var]; exact mx)" =>
    "mem_app0 hE hΓ7 p6 rfl f6 (a := x) (by rw [den_var]; exact mx) ⟨c x, by simp only [den_app, den_var]; exact hP _ mx⟩"

/-! ## The measure -/

partial_source NaturalModel.Er.Gen.Child with
  "(hok : SK.BlockOK S R E H η) (us : Fin ι.nlevels → Nat)" => "(us : Fin ι.nlevels → Nat) (hok : SK.BlockOK S R E H η us)"
  "(HS₀ _)" => "HS₀" "SK.inductiveWF_of_snoc" => "_root_.Metalean.StructSemantics.inductiveWF_of_snoc"
  "SK.block_of_pre" => "_root_.NaturalModel.Struct3.SK.block_of_pre" "SK.Block.fieldTele_ok" => "_root_.NaturalModel.Struct3.SK.Block.fieldTele_ok"

partial_source NaturalModel.Er.Gen.Oracles skip den_proof CvG.den_eq AbG.not_ok sysOK_gen with
  "(Γ3 indTy WfSem wfSem_of_term relOf eq_of_mem)" => "(WfSem wfSem_of_term relOf)\nopen _root_.NaturalModel.Struct3.WfFix (Γ3 indTy)"
  "(HS : HeadSound E M H ν0)" => "{J : Judg ζ} (HJ : JSound E H J)" "HS" => "HJ"
  "(hEq : ∀ ηeq : Head ζ (.inductive Eq.sig), (E.get ηeq).block = Eq.block → EqValid H ηeq)" => "(hEq : EqJ E H J)"
  "SubT (E : Env ζ)" => "SubJ (E : Env ζ) (J : Judg ζ)" "SubT E" => "SubJ E J" "theorem SubT" => "theorem SubJ" "CvG E" => "CvJ E J"
  "DcG (E : Env ζ)" => "DcJ (E : Env ζ) (J : Judg ζ)" "DcG E" => "DcJ E J" "theorem DcG" => "theorem DcJ"
  "E[Γ] ⊢ .ctor η y.1.1 c ls ps fds recFds : T → E[Γ] ⊢ T : .sort l →" =>
    "J Γ (.ctor η y.1.1 c ls ps fds recFds) (.ctor η y.1.1 c ls ps fds recFds) T → J Γ T T (.sort l) →"
  "SubstWF E (((E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele ++" =>
    "SubstJ J (((E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele ++"
  "E[l.Θ j] ⊢ l.arg j : l.α j →" => "E[l.Θ j] ⊢ l.arg j : l.α j → J Γ ((l.arg i).subst σ') ((l.arg i).subst σ') ((l.α i).subst σ') →
      J Γ ((l.arg j).subst σ) ((l.arg j).subst σ) ((l.α j).subst σ) →"
  "E[.nil] ⊢ t : indTy u v W →" => "J .nil t t (indTy u v W) →" "SubstWF E (Γ3 u v) Γ" => "SubstJ J (Γ3 u v) Γ"
  "E[Γ] ⊢ h : W.subst (" => "J Γ h h (W.subst (" "→\n      -- the call is smaller" => ") →\n      -- the call is smaller"
  "E[Γ] ⊢ pr : A → CvJ E J Γ G A\n        (.app" => "J Γ pr pr A → CvJ E J Γ G A\n        (.app"
  "(hσ : SubstWF E Θ Γ σ) {γ : Fin n → M.Obj}\n    (hγ : CtxVal E M H ν0 Γ γ) : CtxVal" =>
    "(hσ : SubstJ J Θ Γ σ) {γ : Fin n → M.Obj}\n    (hγ : CtxVal E M H ν0 Γ γ) : CtxVal"
  "hσ fun v => (snd hE HJ hΓ (hσ v) hγ).2" => "(fun v => HJ.defeq (hσ v)) fun v => (HJ.snd (hσ v) hΓ γ hγ).2"
  "snd hE HJ hΓ hty hγ" => "HJ.snd hty hΓ γ hγ" "decode_of_typ hE HJ hΓ hT hγ" => "HJ.decode hΓ hγ hT"
  "(CtxWF.instLevel ls hrec) hΓ hσ (ht" => "(CtxWF.instLevel ls hrec) hΓ (fun v => HJ.defeq (hσ v)) (ht"
  "(hC : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (us : Fin ι.nlevels → Nat)\n      (pv : Fin ι.nparams → M.Obj), WellFounded (Child E H η us pv))\n    {n" =>
    "(hC : ChildJ E H J)\n    {n"
  "    have key := hsub.sound" => "    have hC' : ∀ {x y}, SubJ E J Γ G l.η l.ls (fun p => (l.par j p).subst σ) x y →
        ∀ pv, WellFounded (Child E H l.η (fun i => (l.ls i).eval ν0) pv) := fun hs => by
      induction hs with
      | step c fds rs f ts T k hty => exact hC _ _ _ _ _ _ _ _ hty
      | conv _ _ _ ih => exact ih
      | trans _ _ ih _ => exact ih
    have key := hsub.sound"
  "⟨?_, hC _ _ _, ?_⟩" => "⟨?_, hC' hsub _, ?_⟩" "tα' tα ta' ta eα er" => "tα' tα ta' ta ja' ja eα er"
  "SK.Block.fieldTele_ok" => "_root_.NaturalModel.Struct3.SK.Block.fieldTele_ok" "l.pV E H" => "StrLab.pV E H l"
  "have em : l.mV E H" => "have em : StrLab.mV E H l" "have em' : l.mV E H" => "have em' : StrLab.mV E H l"
  "l.kV E H" => "WfLab.kV E H l" "l.mV E H (prm" => "WfLab.mV E H l (prm"
  "unfold genR\n    dsimp only" => "change WfLab.kV E H l _ (i, _) = WfLab.kV E H l _ (j, _) ∧
      WellFounded (relOf (WfLab.kV E H l _ (j, _)).1 (WfLab.kV E H l _ (j, _)).2) ∧
      relOf (WfLab.kV E H l _ (j, _)).1 (WfLab.kV E H l _ (j, _)).2 (WfLab.mV E H l _ (i, _)) (WfLab.mV E H l _ (j, _))"
  "Γ3_ok ht" => "Γ3_ok (HJ.defeq ht)" "den_subst hE hΓ3 hΓ hτ" => "den_subst hE hΓ3 hΓ (fun v => HJ.defeq (hτ v))"
  "snd hE HJ hΓ hh hγ" => "HJ.snd hh hΓ γ hγ" "snd hE HJ hΓ hpr hγ" => "HJ.snd hpr hΓ γ hγ"
  "snd hE HJ hΓ (ta'.substitution hσ') hγ" => "HJ.snd ja' hΓ γ hγ" "snd hE HJ hΓ (ta.substitution hσ) hγ" => "HJ.snd ja hΓ γ hγ"

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.Struct3.SK
open _root_.NaturalModel.E4.Gen (Sys Lab SimE)

/-- **The oracles over the judgements in the bound are correct** in a model with valid heads, as that of `EnvP.exists_jsoundK`. -/
theorem sysJ_ok {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {Q : QuotModel M} {S : SmallModelK M} {W : Insts ζ} {G : ℕ → Prop}
    {ρ : _root_.NaturalModel.SetModel.Real.RParams} {J : Judg ζ} (hE : EnvWF E) (hok : HeadOKK Q S E H W) (HJ : JSound E H J)
    (hJ : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → DG E G W ν0 Γ a b t) (X : Sys ζ (Lab ζ))
    (hpf : _root_.NaturalModel.Struct3.OracleOK E X.pf) :
    SysJ E H ρ (genR E H) { X with Cv := CvJ E J, Ab := AbJ E J, Sim := SimE ρ, Dc := DcJ E J } := by
  have hEq : EqJ E H J := fun ηeq l l' n Γ α a b he h => SK.eqValid_of_blockOK S _ hE (hok.ind _ _ (hJ h).jp.1) he
  have hC : ChildJ E H J := fun η s c ls ps fds rs T h => child_wf hE _ (hok.ind _ _ (hJ h).jp.1)
  exact ⟨hpf, fun hΓ h _ hγ hG => h.den_eq hE HJ hEq hΓ hγ hG, fun hΓ h _ hγ => h.not_ok hE HJ hEq hΓ hγ, fun h => h, genR_wf E H,
    fun hΓ h _ hγ hG => h.sound hE HJ hEq hC hΓ hγ hG⟩

end Pm.NaturalModel.E4.Gen

/-- info: 'Pm.NaturalModel.E4.Gen.sysJ_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pm.NaturalModel.E4.Gen.sysJ_ok
