import NaturalModel.Struct3.Fund

/-!
# The fundamental theorem by induction on Metalean's judgement

`Allow ζ` selects the heads (constants, constructors, recursors, quotient operations) that a
program may use outside proofs. `Uses A pf Γ e`: every node of `e` that the erasure visits and
does not erase (the oracle `pf` answers `false`) has an allowed head. A node that the oracle
erases is a proof and needs nothing (`real_pf`).

`real_fundamental`: for every derivation `E[Γ] ⊢ e₁ ≡ e₂ : t` in a well-formed context, each side
that uses only allowed heads is realised by its erasure (`FT`). Proved cases: variables, `symm`,
`trans`, sorts, inductive types (as types), application, `λ`, `Π`, conversion, `β`, `η`, `ζ`
(`let`), proof irrelevance, quotient types (as types), `Quot.ind` (a proof). The rules for
constants, constructors, recursors, structure `η`, `ι`, `Quot.mk`, `Quot.lift`, the quotient `ι`
and `δ` are the fields of `OpenCases`, each with the premises of its rule and the induction
hypotheses for them; the fields of the heads that `A` does not allow are discharged in general
(`OpenCases` constructors in `FundOpen.lean`).
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  (S : AsmStruct M (kleene.{u} ρ)) (Ep : ErParams ζ) (pf : ProofOracle ζ)

/-- The heads that a program may use outside proofs. -/
structure Allow (ζ : Sigs) where
  const : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → Prop
  ctor : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop
  recr : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop
  quot : Head ζ .quot → Prop

variable (A : Allow ζ)

/-- Every node of the term that the erasure keeps has an allowed head. -/
def Uses : {n : Nat} → Ctx ζ 0 0 n → Expr ζ 0 n → Prop
  | _, _, .var _ => True
  | _, _, .sort _ => True
  | _, Γ, e@(.const η _) => pf Γ e = true ∨ A.const η
  | _, _, .ind .. => True
  | _, Γ, e@(.ctor η _ _ _ _ fds recFds) =>
    pf Γ e = true ∨ (A.ctor η ∧ (∀ f, Uses Γ (fds f)) ∧ ∀ f, Uses Γ (recFds f))
  | _, Γ, e@(.recr η _ _ _ _ _ mins _ maj) =>
    pf Γ e = true ∨ (A.recr η ∧ (∀ s c, Uses Γ (mins s c)) ∧ Uses Γ maj)
  | _, _, .quot .. => True
  | _, Γ, e@(.quotMk η _ _ _ a) => pf Γ e = true ∨ (A.quot η ∧ Uses Γ a)
  | _, Γ, e@(.quotLift η _ _ _ _ _ f _ a) => pf Γ e = true ∨ (A.quot η ∧ Uses Γ f ∧ Uses Γ a)
  | _, Γ, e@(.quotInd η _ _ _ _ f a) => pf Γ e = true ∨ (A.quot η ∧ Uses Γ f ∧ Uses Γ a)
  | _, Γ, e@(.app f a) => pf Γ e = true ∨ (Uses Γ f ∧ Uses Γ a)
  | _, Γ, e@(.lam t b) => pf Γ e = true ∨ Uses (Γ.snoc t) b
  | _, _, .forallE .. => True
  | _, Γ, e@(.letE _ v b) => pf Γ e = true ∨ Uses Γ (b.inst v)
termination_by _ _ e => e.measure
decreasing_by
  all_goals first
    | exact Expr.measure_inst ..
    | exact measure_ctor_field ..
    | exact measure_ctor_recField ..
    | exact Expr.measure_recr_case ..
    | exact Expr.measure_recr_major ..
    | exact Expr.measure_lt (by simp [Expr.headRank]) (by simp [Expr.size, Expr.sizeWith, Var] <;> omega)

variable (E H) in
/-- The motive: in a well-formed context, each side that uses only allowed heads is realised. -/
def FT {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ t : Expr ζ 0 n) : Prop :=
  E[Γ] ⊢ ok → (Uses pf A Γ e₁ → Real E H S Ep pf Γ e₁ t) ∧ (Uses pf A Γ e₂ → Real E H S Ep pf Γ e₂ t)

variable (E H) in
/-- **The rules not proved here**, with their premises and induction hypotheses. -/
structure OpenCases : Prop where
  -- the rule premises and their induction hypotheses, as in `Defeq`
  const : ∀ {n nl : Nat} {kind : ConstKind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nl)}
    {ls : Fin nl → Level 0} {l : Level 0},
    E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l →
    FT E H S Ep pf A Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort l) →
    FT E H S Ep pf A Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed
  ctor : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂}
    {fieldLevels : Fin (ι.ctors s c).nfields → Level 0}
    {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0},
    E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) →
    (∀ p, FT E H S Ep pf A Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ f, FT E H S Ep pf A Γ (fds₁ f) (fds₂ f)
      ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
    (∀ f, FT E H S Ep pf A Γ (recFds₁ f) (recFds₂ f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
        (Fin.append ps₁ fds₁))) →
    (∀ f, FT E H S Ep pf A Γ (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f)
      (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f) (.sort (fieldLevels f))) →
    (∀ f, FT E H S Ep pf A Γ (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f)
      (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f)
      (.sort (recFieldLevels f))) →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    FT E H S Ep pf A Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
  recr : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    (E.get η).block.RecAllowed l →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s) →
    (∀ s c, E[Γ] ⊢ mins₁ s c ≡ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ →
    E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ :
      .sort l →
    (∀ p, FT E H S Ep pf A Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ s, FT E H S Ep pf A Γ (ms₁ s) (ms₂ s) ((E.get η).block.motiveType η ls ps₁ l s)) →
    (∀ s c, FT E H S Ep pf A Γ (mins₁ s c) (mins₂ s c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ s c)) →
    (∀ i, FT E H S Ep pf A Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    FT E H S Ep pf A Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
    FT E H S Ep pf A Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  quotMk : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l α₁ α₂ r₁ r₂ a₁ a₂},
    E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ → E[Γ] ⊢ a₁ ≡ a₂ : α₁ →
    FT E H S Ep pf A Γ α₁ α₂ (.sort l) → FT E H S Ep pf A Γ a₁ a₂ α₁ →
    FT E H S Ep pf A Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) (.quot η l α₁ r₁)
  quotLift : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot}
    {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
    E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁ → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ → E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂ →
    E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    FT E H S Ep pf A Γ β₁ β₂ (.sort l₂) → FT E H S Ep pf A Γ f₁ f₂ (.forallE α₁ β₁.wk) →
    FT E H S Ep pf A Γ a₁ a₂ (.quot η l₁ α₁ r₁) →
    FT E H S Ep pf A Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁
  delta : ∀ {n nlevels : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const .def nlevels)} {ls u},
    E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u →
    FT E H S Ep pf A Γ (E.get η).defValue{ls}.wkClosed (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed →
    FT E H S Ep pf A Γ (.const η ls) (E.get η).defValue{ls}.wkClosed (E.get η).constType{ls}.wkClosed

variable {S Ep pf A}

/-- **The fundamental theorem** (total correctness): in a well-formed context, both sides of
every derivation are realised by their erasures. -/
theorem real_fundamental (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hc : Ep.Closed) (OC : OpenCases E H S Ep pf A) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {e₁ e₂ t : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) : FT E H S Ep pf A Γ e₁ e₂ t := by
  induction h with
  | var _ => exact fun hΓ => ⟨fun _ => real_var hE HS hpf hΓ _, fun _ => real_var hE HS hpf hΓ _⟩
  | symm _ ih => exact fun hΓ => (ih hΓ).symm
  | trans _ _ ih₁ ih₂ => exact fun hΓ => ⟨(ih₁ hΓ).1, (ih₂ hΓ).2⟩
  | sortDF =>
    exact fun hΓ => ⟨fun _ => real_type hE HS hΓ .sortDF (erS_sort _),
      fun _ => real_type hE HS hΓ .sortDF (erS_sort _)⟩
  | indDF hps his =>
    intro hΓ
    have hd := Defeq.indDF hps his
    exact ⟨fun _ => real_type hE HS hΓ hd.left (by rw [erS]),
      fun _ => real_type hE HS hΓ hd.right (by rw [erS])⟩
  | appDF ht ht' hf ha hti _ _ ihf iha _ =>
    intro hΓ
    have hd := Defeq.appDF ht ht' hf ha hti
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · rw [Uses] at hu
      rcases hu with hp | ⟨hu₁, hu₂⟩
      · exact real_pf hE HS hpf hΓ hd.left hp
      · exact real_app hE HS hpf hΓ ht ht' hf.left ha.left hti.left ((ihf hΓ).1 hu₁)
          ((iha hΓ).1 hu₂)
    · rw [Uses] at hu
      rcases hu with hp | ⟨hu₁, hu₂⟩
      · exact real_pf hE HS hpf hΓ hd.right hp
      · exact real_conv hE HS hΓ hti.symm (real_app hE HS hpf hΓ ht ht' hf.right ha.right
          hti.right ((ihf hΓ).2 hu₁) ((iha hΓ).2 hu₂))
  | lamDF ht ht₁ ht₂ he₁ he₂ _ _ _ ihe₁ ihe₂ =>
    intro hΓ
    have hd := Defeq.lamDF ht ht₁ ht₂ he₁ he₂
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · rw [Uses] at hu
      rcases hu with hp | hu
      · exact real_pf hE HS hpf hΓ hd.left hp
      · exact real_lam hE HS hpf hc hΓ ht.left ht₁ he₁.left ((ihe₁ (hΓ.snoc ⟨_, ht.left⟩)).1 hu)
    · rw [Uses] at hu
      rcases hu with hp | hu
      · exact real_pf hE HS hpf hΓ hd.right hp
      · exact real_conv hE HS hΓ (Defeq.forallEDF ht.symm ht₂ ht₁)
          (real_lam hE HS hpf hc hΓ ht.right ht₂ he₂.right ((ihe₂ (hΓ.snoc ⟨_, ht.right⟩)).2 hu))
  | forallEDF ht h₁ h₂ =>
    intro hΓ
    have hd := Defeq.forallEDF ht h₁ h₂
    exact ⟨fun _ => real_type hE HS hΓ hd.left (erS_forallE _ _),
      fun _ => real_type hE HS hΓ hd.right (erS_forallE _ _)⟩
  | defeqDF ht _ _ ihe =>
    exact fun hΓ => ⟨fun hu => real_conv hE HS hΓ ht ((ihe hΓ).1 hu),
      fun hu => real_conv hE HS hΓ ht ((ihe hΓ).2 hu)⟩
  | beta ht ht' he' he hti hb _ _ ihe' ihe _ ihb =>
    intro hΓ
    have hd := Defeq.beta ht ht' he' he hti hb
    have hlam := Defeq.lamDF ht ht' ht' he' he'
    refine ⟨fun hu => ?_, (ihb hΓ).1⟩
    rw [Uses] at hu
    rcases hu with hp | ⟨hu₁, hu₂⟩
    · exact real_pf hE HS hpf hΓ hd.left hp
    rw [Uses] at hu₁
    rcases hu₁ with hp | hu₁
    · have h0 := (hpf _ _ _ _ hΓ hlam (Defeq.forallEDF ht ht' ht')).1 hp
      rw [Level.eval_imax] at h0
      exact real_proof hE HS hpf hΓ hd.left hti
        (by by_contra hb; exact ModelCore.imax_ne_zero hb h0)
    · exact real_app hE HS hpf hΓ ht ht' hlam he hti
        (real_lam hE HS hpf hc hΓ ht ht' he' ((ihe' (hΓ.snoc ⟨_, ht⟩)).1 hu₁)) ((ihe hΓ).1 hu₂)
  | @eta n Γ l₁ l₂ e t t' ht ht' htw hew he _ _ _ ihew ihe =>
    intro hΓ
    have hd := Defeq.eta ht ht' htw hew he
    have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨_, ht⟩
    have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have hvar := hΓt.var (Fin.last n)
      rwa [Ctx.get_last] at hvar
    have htwk' := ht'.wkFrom Γ #t[t] t
    have hti : E[Γ.snoc t] ⊢ (t'.wkFrom n).inst (.var (Fin.last n)) : .sort l₂ := by
      rw [Expr.inst_wkFrom_last]; exact ht'
    have hbody := Defeq.appDF htw htwk' hew hvar hti
    rw [Expr.inst_wkFrom_last] at hbody
    refine ⟨fun hu => ?_, (ihe hΓ).1⟩
    rw [Uses] at hu
    rcases hu with hp | hu
    · exact real_pf hE HS hpf hΓ hd.left hp
    rw [Uses] at hu
    rcases hu with hp | ⟨hu₁, -⟩
    · have h0 := (hpf _ _ _ _ hΓt hbody ht').1 hp
      exact real_proof hE HS hpf hΓ hd.left (Defeq.forallEDF ht ht' ht')
        (by rw [Level.eval_imax, h0, Nat.imax_zero_right])
    · have hb := real_app hE HS hpf hΓt htw htwk' hew hvar hti ((ihew hΓt).1 hu₁)
        (by have := real_var hE HS hpf (S := S) (Ep := Ep) hΓt (Fin.last _)
            rwa [Ctx.get_last] at this)
      rw [Expr.inst_wkFrom_last] at hb
      exact real_lam hE HS hpf hc hΓ ht ht' hbody hb
  | zeta ht hv hr hb _ _ _ ihb =>
    intro hΓ
    have hd := Defeq.zeta ht hv hr hb
    refine ⟨fun hu => ?_, (ihb hΓ).1⟩
    rw [Uses] at hu
    rcases hu with hp | hu
    · exact real_pf hE HS hpf hΓ hd.left hp
    · exact real_zeta hE HS hpf hΓ hd.left hr ((ihb hΓ).1 hu)
  | proofIrrel hp h₁ h₂ =>
    intro hΓ
    exact ⟨fun _ => real_proof hE HS hpf hΓ h₁ hp rfl, fun _ => real_proof hE HS hpf hΓ h₂ hp rfl⟩
  | @quotDF _ _ η _ _ _ _ _ hα hr _ _ =>
    intro hΓ
    have hd := Defeq.quotDF (η := η) hα hr
    exact ⟨fun _ => real_type hE HS hΓ hd.left (by rw [erS]),
      fun _ => real_type hE HS hΓ hd.right (by rw [erS])⟩
  | quotIndDF hα hr hβ hf ha hap =>
    intro hΓ
    have hd := Defeq.quotIndDF hα hr hβ hf ha hap
    exact ⟨fun _ => real_proof hE HS hpf hΓ hd.left hap.left rfl,
      fun _ => real_proof hE HS hpf hΓ hd.right hap.left rfl⟩
  | constDF ht iht => exact OC.const ht iht
  | ctorDF hps hfds hrec hfl hrl htgt ihps ihfds ihrec _ _ _ =>
    exact OC.ctor (Defeq.ctorDF hps hfds hrec hfl hrl htgt) ihps ihfds ihrec ‹_› ‹_› hps
  | recrDF hal hps hms hmins his hmaj hres ihps ihms ihmins ihis ihmaj _ =>
    exact OC.recr hal hps hms hmins his hmaj hres ihps ihms ihmins ihis ihmaj
  | etaStruct _ _ _ _ _ ihmaj ihreb => exact fun hΓ => ⟨(ihreb hΓ).1, (ihmaj hΓ).1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact fun hΓ => ⟨(ihl hΓ).1, (ihr hΓ).1⟩
  | quotMkDF hα hr ha ihα _ iha => exact OC.quotMk hα hr ha ihα iha
  | quotLiftDF hα hr hβ hf hh ha _ _ ihβ ihf _ iha =>
    exact OC.quotLift hα hr hβ hf hh ha ihβ ihf iha
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihap => exact fun hΓ => ⟨(ihl hΓ).1, (ihap hΓ).1⟩
  | delta ht hv _ ihv => exact OC.delta ht ihv

end NaturalModel.Struct3
