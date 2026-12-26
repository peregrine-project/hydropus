import LM.Glue.RealTag
import LM.Glue.Rel2Nat
import LM.Glue.Rel2Prop
import NaturalModel.Struct3.NatRec
import NaturalModel.Struct3.NatProg

/-!
# The λ□ numerals

`lbNum k` is the unary λ□ numeral `k` at the inductive `iidN`: `k` applications of the successor
constructor (index `1`) to the zero constructor (index `0`).
-/

namespace LM.Glue

open Metalean Metalean.StructSemantics LM LM.LeanModel
open EraseProof hiding natSig
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_app substl_closed final_box)
open NaturalModel.Struct3
open NaturalModel.Struct3.NatI (ρN iidN recHN fixN fnN ev_c0 final_c0 ev_c1 final_c1 ev_c1_iff
  ev_fixN_app ev_head ev_fnN_zero ev_fnN_succ)
open CaseTrees.Indexed.NatBlock

universe u w

/-! ## λ□ numerals -/

/-- The λ□ numeral `k`. -/
def lbNum : Nat → LBTerm
  | 0 => .construct iidN 0 List.nil
  | k + 1 => .app (.construct iidN 1 List.nil) (lbNum k)

theorem val_lbNum : ∀ k, Val ρN (lbNum k)
  | 0 => ⟨final_c0, rfl⟩
  | k + 1 => ⟨final_c1 (val_lbNum k).1, by
      simp only [lbNum, closedn, Bool.and_eq_true]; exact ⟨rfl, (val_lbNum k).2⟩⟩

theorem lbNum_inj : ∀ {k m : Nat}, lbNum k = lbNum m → k = m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => LBTerm.noConfusion h
  | _ + 1, 0, h => LBTerm.noConfusion h
  | _ + 1, _ + 1, h => congrArg _ (lbNum_inj (LBTerm.app.inj h).2)

/-! ## Any structural model -/

section Any

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ}

/-- **Application**, at the level of values. -/
theorem compR_app_val (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {t f a : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (hl : l₂.eval ν0 ≠ 0)
    (ha : E[Γ] ⊢ a : t) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) {wf wa : LBTerm}
    (hf : S.RelO (M.decode (den E M H ν0 Γ (.forallE t t') γ)) (den E M H ν0 Γ f γ) wf)
    (hva : Val ρ wa) (hra : S.RelO (M.decode (den E M H ν0 Γ t γ)) (den E M H ν0 Γ a γ) wa) :
    CompR ρ (S.RelO (M.decode (den E M H ν0 Γ (t'.inst a) γ)) (den E M H ν0 Γ (.app f a) γ))
      (.app wf wa) := by
  have C := comp_app_val hE HS hΓ ht ht' hl hγ hf hva hra
  rw [den_app, (substFacts hE).inst hΓ ht' ha γ]
  exact C

/-- The application of a term to `k` boxes. -/
def appBoxes (t : LBTerm) : Nat → LBTerm
  | 0 => t
  | k + 1 => .app (appBoxes t k) .box

theorem substl_appBoxes (σ : List LBTerm) (t : LBTerm) :
    ∀ k, substl σ (appBoxes t k) = appBoxes (substl σ t) k
  | 0 => rfl
  | k + 1 => by rw [appBoxes, substl_app, substl_closed σ .box rfl, substl_appBoxes σ t k, appBoxes]

/-- **A function of `k` proofs** applied to `k` boxes computes its value at proofs. -/
theorem compR_appBoxes (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n} :
    ∀ {k : Nat} (Δ : Ctx ζ 0 n (n + k)) {e : Expr ζ 0 (n + k)} {l : Level 0},
      E[Γ ++ Δ] ⊢ ok → E[Γ ++ Δ] ⊢ e : .sort l → l.eval ν0 ≠ 0 →
      ∀ {γ : Fin n → M.Obj} {F : M.Obj} {w : LBTerm},
      CtxVal E M H ν0 (Γ ++ Δ) (Fin.append γ fun _ : Fin k => none) →
      CompR ρ (S.RelO (M.decode (den E M H ν0 Γ (Δ.pi e) γ)) F) w →
      CompR ρ (S.RelO (M.decode (den E M H ν0 (Γ ++ Δ) e (Fin.append γ fun _ : Fin k => none)))
        (appChain F fun _ : Fin k => none)) (appBoxes w k) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil =>
    intro e l _ _ _ γ F w _ hW
    rw [append_zero' γ]
    exact hW
  | snoc k Δ t ih =>
    intro e l hΓΔ he hl γ F w hγ hW
    have hΓΔ' : E[Γ ++ Δ] ⊢ ok := by cases hΓΔ; assumption
    obtain ⟨u0, ht⟩ : E[Γ ++ Δ] ⊢ t typ := by cases hΓΔ; assumption
    rw [append_const_succ γ] at hγ ⊢
    have h1 := hγ.1
    have h2 := hγ.2
    simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
    change CtxVal E M H ν0 (Γ ++ Δ) _ at h1
    change M.Mem none (M.decode (den E M H ν0 (Γ ++ Δ) t _)) at h2
    change E[(Γ ++ Δ).snoc t] ⊢ ok at hΓΔ
    change E[(Γ ++ Δ).snoc t] ⊢ e : .sort l at he
    have hP' : E[Γ ++ Δ] ⊢ .forallE t e : .sort (.imax u0 l) := .forallEDF ht he he
    have hl' : (Level.imax u0 l).eval ν0 ≠ 0 := by
      rw [Level.eval_imax]; exact ModelCore.imax_ne_zero hl
    have C := ih hΓΔ' hP' hl' h1 hW
    have hz := level_of_mem_none h2
    refine compR_app ρ C.1 ⟨_, (final_box ρ).1⟩ fun wf wa hwf hwa => ?_
    rw [(final_box ρ).2 wa hwa]
    exact comp_app_val hE HS hΓΔ' ht he hl h1 (C.2 wf hwf).2 (val_box ρ) ((S.relO_zero hz _).2 h2)

variable (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
include hE HS

/-- A closed certificate at a node: when its type is no proposition, the oracle keeps it. -/
theorem pf_false (hpf : OracleOK E pf) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {e T : Expr ζ 0 n} {l : Level 0} (he : E[Γ] ⊢ e : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0) : pf Γ e = false := by
  simpa using (hpf Γ _ _ l hΓ he hT).not.2 hl

include hpf

/-- **Large elimination from `Eq`**, in every structural model. -/
theorem real_recrEqV {Sm : SmallModel M} {η : Head ζ (.inductive Eq.sig)}
    (hok : BlockOK Sm (recrVal Sm) E H η) (heq : (E.get η).block = Eq.block)
    (hEp : ∀ x m, Ep.recr η 0 (x :: List.nil) m = x) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin 1} {ls : Fin 1 → Level 0} {l : Level 0} {ps : Fin 2 → Expr ζ 0 n}
    {ms : Fin 1 → Expr ζ 0 n} {mins : (s : Fin 1) → Fin 1 → Expr ζ 0 n} {is : Fin 1 → Expr ζ 0 n}
    {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (his : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' : Fin 2 → Expr ζ 0 n} {ms' : Fin 1 → Expr ζ 0 n}
    {mins' : (s : Fin 1) → Fin 1 → Expr ζ 0 n} {is' : Fin 1 → Expr ζ 0 n} {maj' : Expr ζ 0 n}
    (hd' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' ≡ .recr η s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (ihmins : ∀ s c, Real E H S Ep pf Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c)) :
    Real E H S Ep pf Γ (.recr η s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hres hl
  have hp := pf_false hE HS hpf hΓ hd'.left hres hl
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep pf Γ (mins' s c)) =
      erS Ep pf Γ (mins' 0 0) :: List.nil := by
    simp [List.ofFn_succ]
  have CM := ihmins 0 0 γ σ hσ
  obtain ⟨e₁, e₂⟩ := recrEq_val (l := l) (ms := ms) (mins := mins) hE HS hok heq hΓ hps his hmaj hγ
  have e : erS Ep pf Γ (.recr η 0 ls l ps' ms' mins' is' maj') = erS Ep pf Γ (mins' 0 0) := by
    rw [erS, boxIf_of_not hp]
    erw [hL]
    exact hEp _ _
  rw [e, (snd hE HS hΓ hd' hγ).1, e₁, e₂, ← (snd hE HS hΓ (hmins' 0 0) hγ).1]
  exact CM

/-- **Large elimination from a propositional structure**, in every structural model: the minor
premise applied to one box for each field. -/
theorem real_recrPropV {Sm : SmallModel M} {nl np k nidx : Nat}
    {η : Head ζ (.inductive (propSig nl np k nidx))} (hok : BlockOK Sm (recrVal Sm) E H η)
    (hlev : (E.get η).block.level = .zero)
    (hfl : ∀ f, (((E.get η).block.ctors 0 0).ordinary f).level = .zero)
    (hEp : ∀ x m, Ep.recr η 0 (x :: List.nil) m = appBoxes x k)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1} {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n} {mins : (s : Fin 1) → Fin 1 → Expr ζ 0 n}
    {is : Fin nidx → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' : Fin np → Expr ζ 0 n} {ms' : Fin 1 → Expr ζ 0 n}
    {mins' : (s : Fin 1) → Fin 1 → Expr ζ 0 n} {is' : Fin nidx → Expr ζ 0 n} {maj' : Expr ζ 0 n}
    (hd' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' ≡ .recr η s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (ihmins : ∀ s c, Real E H S Ep pf Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c)) :
    Real E H S Ep pf Γ (.recr η s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hres hl
  have hp := pf_false hE HS hpf hΓ hd'.left hres hl
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep pf Γ (mins' s c)) =
      erS Ep pf Γ (mins' 0 0) :: List.nil := by
    simp [List.ofFn_succ]
  have CM := ihmins 0 0 γ σ hσ
  obtain ⟨hv, hc, ht⟩ := recrProp_val (mins := mins) hE HS hok hlev hfl hΓ hps hms hmaj hγ
  have hB := (hE.entryWF η).block
  have hΓcase := (hB.caseTele (s := 0) (c := 0) hΓ hps hms).appendCtxWF hΓ
  have hct := hB.caseType_typed (s := 0) (c := 0) hΓ hps hms
  have e : erS Ep pf Γ (.recr η 0 ls l ps' ms' mins' is' maj') =
      appBoxes (erS Ep pf Γ (mins' 0 0)) k := by
    rw [erS, boxIf_of_not hp]
    erw [hL]
    exact hEp _ _
  rw [e, substl_appBoxes, (snd hE HS hΓ hd' hγ).1, hv, ← ht,
    ← (snd hE HS hΓ (hmins' 0 0) hγ).1]
  exact compR_appBoxes hE HS _ hΓcase hct hl hc CM

omit hpf in
/-- **Empty propositions** (`False`): the context has no valuation. -/
theorem real_emptyV {Sm : SmallModel M} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hok : BlockOK Sm (recrVal Sm) E H η) (hlev : (E.get η).block.level = .zero)
    {s : Fin ι.nsorts} (hc : ι.nctors s = 0) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is) (e T : Expr ζ 0 n) : Real E H S Ep pf Γ e T := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hok
  have hlev₀ : I₀.level = .zero := by rw [← block_level_of_pre pre, hlev]
  exact real_of_empty Sm hE HS (I := I₀) (fun us pv iv => by rw [hX.ind Head.here]; rfl) hlev₀ hc hΓ
    hmaj e T

end Any

/-! ## `Nat` -/

section Nat

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive natSig)} {M : LeanModel.{w}}
  {H : HeadSem ζ (ctagged M)}

/-- The realizers of the elements of small types: numerals at the values of numerals. -/
def natNB (H : HeadSem ζ (ctagged M)) (η : Head ζ (.inductive natSig)) (o : RawE M) (v : LBTerm) :
    Prop := ∃ k, strip (vnum H η k) = some o ∧ v = lbNum k

variable (M) in
/-- The assembly structure with `Nat` realised by numerals. -/
noncomputable abbrev asmN (H : HeadSem ζ (ctagged M)) (η : Head ζ (.inductive natSig)) :
    AsmStruct (ctagged M) (kleene.{w} ρN) := asmT M ρN (natNB H η)

variable {Ep : ErParams ζ} {pf : ProofOracle ζ}
variable (hE : EnvWF E) (HS : HeadSound E (ctagged M) H ν0) (hpf : OracleOK E pf)
  (hok : BlockOK (ctaggedSmall M) (recrVal (ctaggedSmall M)) E H η) (hb : (E.get η).block = natBlock)
include hE HS hok hb

/-- **The realizers at `Nat`**: the numeral `k` at the value of `k`. -/
theorem relO_natR {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {γ : Fin n → (ctagged M).Obj}
    (hγ : CtxVal E _ H ν0 Γ γ) {o : (ctagged M).Obj} {v : LBTerm} :
    (asmN M H η).RelO ((ctagged M).decode (den E _ H ν0 Γ (natT η) γ)) o v ↔
      ∃ k, o = vnum H η k ∧ v = lbNum k := by
  have hm : ∀ k, (ctagged M).Mem (vnum H η k) ((ctagged M).decode (den E _ H ν0 Γ (natT η) γ)) :=
    fun k => by
      have h := (snd hE HS hΓ (numN_typed hb k) hγ).2
      rwa [den_numN] at h
  obtain ⟨c, hc⟩ := natTy hok hb (Γ := Γ) γ
  rw [hc] at hm ⊢
  constructor
  · rintro ⟨x, rfl, hr⟩
    have hr : (1 : Nat) = 0 ∨ natNB H η ⟨1, c, x⟩ v := hr
    obtain ⟨k, h, h'⟩ := hr.resolve_left Nat.one_ne_zero
    obtain ⟨y, hy⟩ := hm k
    refine ⟨k, ?_, h'⟩
    rw [← hy, (ctagged M).enc_ne_zero Nat.one_ne_zero] at h
    have e : y = x := eq_of_heq (Sigma.mk.inj_iff.1
      (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2)).2
    rw [← hy, e]
  · rintro ⟨k, rfl, rfl⟩
    obtain ⟨y, hy⟩ := hm k
    refine ⟨y, hy, Or.inr ⟨k, ?_, rfl⟩⟩
    rw [← hy, (ctagged M).enc_ne_zero Nat.one_ne_zero]; rfl

omit hE HS hok in
theorem natT_sort {n : Nat} {Γ : Ctx ζ 0 0 n} : E[Γ] ⊢ natT η : .sort (.succ .zero) := natT_typed hb

include hpf

/-- **The constructors of `Nat` are realised by the constructors of λ□.** -/
theorem real_ctorNat
    (hEp : ∀ c args, Ep.ctor η 0 c args = mkApps (.construct iidN c List.nil) args)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1} {c : Fin (natSig.nctors s)}
    {ls : Fin 0 → Level 0} {ps : Fin 0 → Expr ζ 0 n}
    {fds : Fin (natSig.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (natSig.ctors s c).nrecFields → Expr ζ 0 n}
    (hty : E[Γ] ⊢ .ctor η s c ls ps fds recFds : natT η)
    (ih : ∀ f, Real E H (asmN M H η) Ep pf Γ (recFds f) (natT η)) :
    Real E H (asmN M H η) Ep pf Γ (.ctor η s c ls ps fds recFds) (natT η) := by
  obtain rfl : s = 0 := Subsingleton.elim _ _
  have hp := pf_false hE HS hpf hΓ hty (natT_sort hb) (by simp)
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  match c with
  | ⟨0, _⟩ =>
    have e : erS Ep pf Γ (.ctor η 0 ⟨0, by decide⟩ ls ps fds recFds) = lbNum 0 := by
      rw [erS, boxIf_of_not hp]
      exact hEp 0 _
    rw [e, substl_closed _ _ (val_lbNum 0).2]
    exact compR_val ρN (val_lbNum 0) ((relO_natR hE HS hok hb hΓ hγ).2 ⟨0, den_ctor0 _ _ _ _, rfl⟩)
  | ⟨1, _⟩ =>
    have e : erS Ep pf Γ (.ctor η 0 ⟨1, by decide⟩ ls ps fds recFds) =
        .app (.construct iidN 1 List.nil) (erS Ep pf Γ (recFds (0 : Fin 1))) := by
      rw [erS, boxIf_of_not hp]
      exact hEp 1 _
    rw [e, substl_app, substl_closed _ _ rfl]
    have CA := ih (0 : Fin 1) γ σ hσ
    obtain ⟨w0, hw0⟩ := CA.1
    obtain ⟨hv0, hr0⟩ := CA.2 w0 hw0
    obtain ⟨k, hk, rfl⟩ := (relO_natR hE HS hok hb hΓ hγ).1 hr0
    refine ⟨⟨_, ev_c1 hw0⟩, fun r hr => ?_⟩
    rw [(ev_c1_iff hw0).1 hr]
    exact ⟨val_lbNum (k + 1), (relO_natR hE HS hok hb hΓ hγ).2 ⟨k + 1, den_ctor1 _ _ _ _ hk, rfl⟩⟩

/-- **The recursor of `Nat` is realised by the λ□ fixpoint.** -/
theorem real_recrNat (hEp : ∀ xs m, Ep.recr η 0 xs m = mkApps recHN (xs ++ m :: List.nil))
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1} {ls : Fin 0 → Level 0} {l : Level 0}
    {ps : Fin 0 → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    {mins : (s : Fin 1) → Fin (natSig.nctors s) → Expr ζ 0 n} {is : Fin 0 → Expr ζ 0 n}
    {maj : Expr ζ 0 n}
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' : Fin 0 → Expr ζ 0 n} {ms' : Fin 1 → Expr ζ 0 n}
    {mins' : (s : Fin 1) → Fin (natSig.nctors s) → Expr ζ 0 n} {is' : Fin 0 → Expr ζ 0 n}
    {maj' : Expr ζ 0 n}
    (hd' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' ≡ .recr η s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind η s ls ps is)
    (ihmins : ∀ s c, Real E H (asmN M H η) Ep pf Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c))
    (ihmaj : Real E H (asmN M H η) Ep pf Γ maj' (.ind η s ls ps is)) :
    Real E H (asmN M H η) Ep pf Γ (.recr η s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hres hl
  have hp := pf_false hE HS hpf hΓ hd'.left hres hl
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get η).block.caseFnType η ls ps ms s c :=
    fun s c => (hmins' s c).right
  have hm0 := hms 0
  rw [motiveType_nat hb] at hm0
  have hty : ∀ k, E[Γ] ⊢ .app (ms 0) (numN η k) : .sort l := fun k =>
    Defeq.appDF (natT_typed hb) .sortDF hm0 (numN_typed hb k) .sortDF
  have hrec : ∀ k, E[Γ] ⊢ .recr η 0 ls l ps ms mins Fin.elim0 (numN η k) :
      .app (ms 0) (numN η k) := fun k =>
    Defeq.recrDF (is₁ := Fin.elim0) (is₂ := Fin.elim0) (recAllowedN hb l) (fun p => p.elim0) hms
      hmins (fun i => i.elim0) (by erw [ind_natT]; exact numN_typed hb k) (hty k)
  -- the values of the minor premises
  obtain ⟨zv, hzv⟩ := (ihmins 0 0 γ σ hσ).1
  obtain ⟨hZv, hZr⟩ := (ihmins 0 0 γ σ hσ).2 zv hzv
  obtain ⟨sv, hsv⟩ := (ihmins 0 1 γ σ hσ).1
  obtain ⟨hSv, hSr⟩ := (ihmins 0 1 γ σ hσ).2 sv hsv
  rw [(snd hE HS hΓ (hmins' 0 0) hγ).1, caseFnType_nat0 hb] at hZr
  rw [(snd hE HS hΓ (hmins' 0 1) hγ).1, caseFnType_nat1 hb] at hSr
  -- the recursor at the numerals
  have key : ∀ k, CompR ρN ((asmN M H η).RelO
      ((ctagged M).decode (den E _ H ν0 Γ (.app (ms 0) (numN η k)) γ))
      (den E _ H ν0 Γ (.recr η 0 ls l ps ms mins Fin.elim0 (numN η k)) γ))
      (.app (fnN zv sv) (lbNum k)) := by
    intro k
    induction k with
    | zero =>
      have hred := WHRed.iota (E := E) (η := η) (ls₁ := ls) (ls₂ := Fin.elim0) (l := l) (ps₁ := ps)
        (ps₂ := Fin.elim0) (ms := ms) (mins := mins) (s := 0) (c := 0) (is := Fin.elim0)
        (fds := Fin.elim0) (recFds := Fin.elim0)
      have he : (E.get η).block.iotaRhs η ls l ps ms mins 0 0 Fin.elim0 Fin.elim0 = mins 0 0 := by
        rw [hb]; rfl
      rw [he] at hred
      have hd := WHRedS.defeq hE hΓ (.single hred) (hrec 0)
      have hev := ev_fnN_zero hZv.2 hSv.2 (sv := sv) hZv.1
      refine compR_fwd (fun r hr => ?_) (compR_val ρN hZv ?_)
      · rw [hZv.1.2 r hr]; exact hev
      · rw [show den E _ H ν0 Γ (.recr η 0 ls l ps ms mins Fin.elim0 (numN η 0)) γ =
          den E _ H ν0 Γ (mins 0 0) γ from (snd hE HS hΓ hd hγ).1]
        exact hZr
    | succ k ih =>
      have hred := WHRed.iota (E := E) (η := η) (ls₁ := ls) (ls₂ := Fin.elim0) (l := l) (ps₁ := ps)
        (ps₂ := Fin.elim0) (ms := ms) (mins := mins) (s := 0) (c := 1) (is := Fin.elim0)
        (fds := Fin.elim0) (recFds := ![numN η k])
      rw [iotaRhs_nat1 hb] at hred
      have hd := WHRedS.defeq hE hΓ (.single hred) (hrec (k + 1))
      have hf := hmins 0 1
      rw [caseFnType_nat1 hb] at hf
      obtain ⟨_, hP⟩ := hf.regular
      obtain ⟨l1, l2, ht, ht', -⟩ := Defeq.forallE_ty_inv hP
      have hnk := numN_typed (Γ := Γ) hb k
      have hf1 := Defeq.appDF ht ht' hf hnk (ht'.inst_congr hnk)
      have hB1 : E[Γ] ⊢ _ : .sort l2 := ht'.inst_congr hnk
      have e1 : (Expr.forallE (.app (ms 0).wk (.var (Fin.last n)))
          (.app (ms 0).wk.wk (succT η (.var (Fin.last n).castSucc)))).inst (numN η k) =
          .forallE (.app (ms 0) (numN η k)) (.app (ms 0).wk (succT η (numN η k)).wk) := by
        simp [Expr.inst, Expr.subst, succT_subst]
        refine ⟨Expr.inst_wk _ _, congrArg Expr.wk (Expr.inst_wk _ _), ?_⟩
        rw [← Expr.subst_wk, ← Expr.subst_wk, succT_subst]
      have hB1' := hB1
      rw [e1] at hf1 hB1'
      have hC : E[Γ.snoc (.app (ms 0) (numN η k))] ⊢ .app (ms 0).wk (succT η (numN η k)).wk :
          .sort l := (hty (k + 1)).wk _
      have hPi := Defeq.forallEDF (hty k) hC hC
      have hl2 : l2.eval ν0 ≠ 0 := by
        rw [TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hB1' hPi), Level.eval_imax]
        exact ModelCore.imax_ne_zero hl
      have h1 := compR_app_val (S := asmN M H η) hE HS hΓ ht ht' hl2 hnk hγ hSr (val_lbNum k)
        ((relO_natR hE HS hok hb hΓ hγ).2 ⟨k, den_numN k, rfl⟩)
      rw [e1] at h1
      have hA := compR_fwd (fun r hr => ev_fixN_app hZv.2 hSv.2 (.atom rfl) (val_lbNum k).1.1 hr) ih
      refine compR_fwd (fun r hr => ev_fnN_succ hZv.2 hSv.2 (val_lbNum k).1 (val_lbNum k).2 hr) ?_
      refine compR_app ρN h1.1 hA.1 fun wf wa hwf hwa => ?_
      have h2 := compR_app_val (S := asmN M H η) hE HS hΓ (hty k) hC hl (hrec k) hγ
        (h1.2 wf hwf).2 (hA.2 wa hwa).1 (hA.2 wa hwa).2
      have e2 : (Expr.app (ms 0).wk (succT η (numN η k)).wk).inst
          (.recr η 0 ls l ps ms mins Fin.elim0 (numN η k)) = .app (ms 0) (numN η (k + 1)) := by
        show Expr.app ((ms 0).wk.inst _) ((succT η (numN η k)).wk.inst _) = _
        rw [Expr.inst_wk, Expr.inst_wk, numN]
      rw [e2] at h2
      rw [show den E _ H ν0 Γ (.recr η 0 ls l ps ms mins Fin.elim0 (numN η (k + 1))) γ =
        den E _ H ν0 Γ (.app (.app (mins 0 1) (numN η k))
          (.recr η 0 ls l ps ms mins Fin.elim0 (numN η k))) γ from (snd hE HS hΓ hd hγ).1]
      exact h2
  -- the major premise
  obtain ⟨w, hw⟩ := (ihmaj γ σ hσ).1
  obtain ⟨-, hwr⟩ := (ihmaj γ σ hσ).2 w hw
  erw [ind_natT ls ps is] at hwr
  rw [(snd hE HS hΓ hmaj' hγ).1] at hwr
  obtain ⟨k, hk, rfl⟩ := (relO_natR hE HS hok hb hΓ hγ).1 hwr
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep pf Γ (mins' s c)) =
      erS Ep pf Γ (mins' 0 0) :: erS Ep pf Γ (mins' 0 1) :: List.nil := by
    simp [List.ofFn_succ]
  have e : erS Ep pf Γ (.recr η 0 ls l ps' ms' mins' is' maj') =
      .app (.app (.app recHN (erS Ep pf Γ (mins' 0 0))) (erS Ep pf Γ (mins' 0 1)))
        (erS Ep pf Γ maj') := by
    rw [erS, boxIf_of_not hp]
    erw [hL]
    exact hEp _ _
  rw [e, substl_app, substl_app, substl_app, substl_closed _ recHN rfl]
  have C := compR_fwd (fun r hr => ev_fixN_app hZv.2 hSv.2 (ev_head hZv.2 hSv.2 hzv hsv) hw hr)
    (key k)
  obtain rfl : is = Fin.elim0 := funext fun i => i.elim0
  rw [(snd hE HS hΓ hd' hγ).1]
  show CompR ρN ((asmN M H η).RelO ((ctagged M).decode (den E _ H ν0 Γ (.app (ms 0) maj) γ)) _) _
  rw [den_app, den_recr] at C ⊢
  rw [den_numN, ← hk] at C
  exact C

end Nat

end LM.Glue
