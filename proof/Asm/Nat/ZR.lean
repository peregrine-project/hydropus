import Asm.Nat.Laws
import NaturalModel.AsmFund

open Metalean.OldSet

/-!
# Realizability over `LBEvalD R`

`asmZR ρ R` is the ZF presentation `asmZ ρ` (`NaturalModel/AsmZ.lean`) with the
evaluation `LBEvalD R` (λ□ with the axioms realised by `R`); `RJR`, `AOpenD` and
`asm_fundamentalR` are `RJ`, `AOpen` and `asm_fundamental` (`AsmReal.lean`, `AsmFund.lean`) over
it, with `Ev`/`Final` replaced by `EvR`/`FinalR`. The only additional hypothesis is `RGood R` (the
realizer's results are values), which the application case uses to split an evaluation
(`LBEvalD.appSplit`). This is the fundamental lemma of the
assembly model over λ□ with realised axioms: the soundness theorem in which the `Nat` block's
laws (`Block.lean`, `Laws.lean`) are the open cases of `Nat`'s constants, constructors and
recursor.
-/

namespace AsmNat

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem NaturalModel.Asm
open NaturalModel.SetModel.Real
open LcnfProof.Sim (Realizer)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

section ZR

variable (ρ : RParams) (R : Realizer)

theorem finalR_box : FinalR ρ R .box :=
  ⟨.atom (by simp [lbAtom]), fun _ h => LBEvalD.deterministic h (.atom (by simp [lbAtom]))⟩

theorem finalR_lambda (na : BinderName) (b : LBTerm) : FinalR ρ R (.lambda na b) :=
  ⟨.atom (by simp [lbAtom]), fun _ h => LBEvalD.deterministic h (.atom (by simp [lbAtom]))⟩

/-- β with a final argument, both directions. -/
theorem evR_app_lambda {na : BinderName} {b w r : LBTerm} (hw : FinalR ρ R w) :
    EvR ρ R (.app (.lambda na b) w) r ↔ EvR ρ R (csubst w 0 b) r := by
  constructor
  · intro h
    have hl : ∀ x, EvR ρ R (.lambda na b) x → x = .lambda na b :=
      fun x hx => (finalR_lambda ρ R na b).2 x hx
    cases h with
    | box hf _ => cases hl _ hf
    | beta hf ha hr =>
      cases hl _ hf
      rw [hw.2 _ ha] at hr
      exact hr
    | fix _ hf _ _ _ | fixValue _ hf _ _ _ | construct _ _ hf _ _ | axPartial hf _ _ _ _
    | axFull hf _ _ _ _ _ =>
      exact absurd (congrArg headOf (hl _ hf)) (by simp [headOf_mkApps, headOf])
    | fix' _ hf _ _ _ => cases hl _ hf
    | appCong hf hc _ =>
      cases hl _ hf
      simp [isLambdaT] at hc
    | atom ha => simp [lbAtom] at ha
  · intro h
    exact .beta (.atom (by simp [lbAtom])) hw.1 h

end ZR

section ZR2

variable (ρ : RParams) (R : Realizer)

/-- `CompF` over `LBEvalD R`. -/
def CompFR (T z : ZFSet.{u}) (t : LBTerm) : Prop :=
  (∃ w, EvR ρ R t w) ∧ ∀ w, EvR ρ R t w → FinalR ρ R w ∧ closedn 0 w = true ∧ RelZ T z w

/-- Kleene realizability for `∀`. -/
def piRelR (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) (f : ZFSet.{u}) (v : LBTerm) : Prop :=
  FinalR ρ R v ∧ closedn 0 v = true ∧ ∀ x ∈ fst A, ∀ vx, FinalR ρ R vx → closedn 0 vx = true →
    RelZ A x vx → CompFR ρ R (F x) (Aczel.app f x) (.app v vx)

/-- The denotation of `Sort ℓ`. -/
noncomputable def zsort (ℓ : Nat) : ZFSet.{u} := mkCode (V ℓ) fun _ v => v = .box

/-- The denotation of `∀`. -/
noncomputable def zpiR (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  mkCode (Aczel.pi (fst A) fun x => fst (F x)) (piRelR ρ R A F)

/-- **The assembly model, presented in ZF.** -/
noncomputable def asmZR : ZModel.{u} where
  car := fst
  sort := zsort
  pi := zpiR ρ R
  sort_mem l := by
    show zsort l ∈ fst (zsort (l + 1))
    rw [zsort, fst_mkCode]
    exact mkCode_mem (V_mem l) _
  pi_congr A F G h := by
    unfold zpiR
    rw [Aczel.pi_congr (fun x hx => congrArg fst (h x hx))]
    refine mkCode_congr fun f _ v => ?_
    unfold piRelR
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [h x hx]
  car_pi _ _ A F _ _ := fst_mkCode _ _
  pi_mem l₁ l₂ A F hA hF := by
    show zpiR ρ R A F ∈ fst (zsort _)
    rw [zsort, fst_mkCode]
    refine mkCode_mem (pi_mem_sort_imax (fst_mem_of_mem_V (by rwa [zsort, fst_mkCode] at hA))
      fun x hx => ?_) _
    exact fst_mem_of_mem_V (by have := hF x hx; rwa [zsort, fst_mkCode] at this)
  prop_irrel p hp a ha b hb := by
    have hp' : p ∈ V.{u} 0 := by
      have := hp
      simp only [zsort, fst_mkCode] at this
      exact this
    exact eq_of_mem_truth (fst_mem_of_mem_V hp') ha hb


end ZR2

section ZR3

variable (ρ : RParams) (R : Realizer) {ζ : Sigs} (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ)

/-- The denotation in the assembly model at universe parameters `![]`. -/
noncomputable abbrev adenR {n : Nat} (γ : Fin n → ZFSet.{u}) (e : Expr ζ 0 n) : ZFSet.{u} :=
  zden (asmZR ρ R) ε ![] γ e

/-- Realizers of a valuation: closed final values, innermost variable first. -/
def CtxRR {n : Nat} (Γ : Ctx ζ 0 0 n) (γ : Fin n → ZFSet.{u}) (σ : List LBTerm) : Prop :=
  σ.length = n ∧ (∀ t ∈ σ, FinalR ρ R t ∧ closedn 0 t = true) ∧
    ∀ (v : Fin n) (hj : n - 1 - v.val < σ.length),
      RelZ (adenR ρ R ε γ (Γ.get v)) (γ v) σ[n - 1 - v.val]

/-- **The realizability judgement** of the assembly model. -/
def RJR {n : Nat} (Γ : Ctx ζ 0 0 n) (t A : Expr ζ 0 n) : Prop :=
  ∀ γ : Fin n → ZFSet.{u}, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ σ, CtxRR ρ R ε Γ γ σ →
    CompFR ρ R (adenR ρ R ε γ A) (adenR ρ R ε γ t) (substl σ (er Ep t))

variable {ρ R ε Ep}

theorem CtxRR.snoc {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → ZFSet.{u}} {σ : List LBTerm}
    {A : Expr ζ 0 n} {x : ZFSet.{u}} {w : LBTerm} (h : CtxRR ρ R ε Γ γ σ) (hwf : FinalR ρ R w)
    (hwc : closedn 0 w = true) (hw : RelZ (adenR ρ R ε γ A) x w) :
    CtxRR ρ R ε (Γ.snoc A) (Fin.snoc γ x) (w :: σ) := by
  obtain ⟨hlen, hcl, hv⟩ := h
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hwf, hwc⟩
    · exact hcl t ht
  · intro v hj
    cases v using Fin.lastCases with
    | last =>
      have e : n + 1 - 1 - (Fin.last n).val = 0 := by simp
      simp only [e, List.getElem_cons_zero, Ctx.get_last, Fin.snoc_last]
      simpa using hw
    | cast v =>
      have e : n + 1 - 1 - (Fin.castSucc v).val = (n - 1 - v.val) + 1 := by
        simp only [Fin.val_castSucc]; omega
      simp only [e, List.getElem_cons_succ, Ctx.get_castSucc, Fin.snoc_castSucc]
      have := hv v (by simp [hlen]; omega)
      simpa using this

theorem compFR_final {T z : ZFSet.{u}} {w : LBTerm} (hf : FinalR ρ R w) (hc : closedn 0 w = true)
    (hr : RelZ T z w) : CompFR ρ R T z w :=
  ⟨⟨w, hf.1⟩, fun w' h => (hf.2 w' h) ▸ ⟨hf, hc, hr⟩⟩

theorem relZ_sort {l : Nat} {z : ZFSet.{u}} : RelZ (zsort l) z .box ↔ z ∈ V.{u} l := by
  rw [zsort, relZ_mkCode]
  simp

/-! ## Case lemmas -/

/-- **`ζ`**. -/
theorem arR_zeta {n : Nat} {Γ : Ctx ζ 0 0 n} {t v r : Expr ζ 0 n} {e' : Expr ζ 0 (n + 1)}
    (ih : RJR ρ R ε Ep Γ (e'.inst v) r) : RJR ρ R ε Ep Γ (.letE t v e') r := by
  intro γ hγ σ hσ
  have hd : adenR ρ R ε γ (.letE t v e') = adenR ρ R ε γ (e'.inst v) := by
    rw [adenR, adenR, zden_inst]; rfl
  have c := ih γ hγ σ hσ
  rw [hd]
  show CompFR ρ R _ _ (substl σ (erCore Ep (zn (.letE t v e'))))
  rw [zn_letE]
  exact c

/-- **Variables.** -/
theorem arR_var {n : Nat} (Γ : Ctx ζ 0 0 n) (v : Fin n) : RJR ρ R ε Ep Γ (.var v) (Γ.get v) := by
  intro γ _ σ ⟨hlen, hcl, hv⟩
  have hj : n - 1 - v.val < σ.length := by omega
  show CompFR ρ R _ _ (substl σ (.bvar (n - 1 - v.val)))
  rw [substl_bvar _ _ (fun t ht => (hcl t ht).2) hj]
  have hm := hcl _ (List.getElem_mem hj)
  exact compFR_final hm.1 hm.2 (hv v hj)

/-- **Terms erased to `□` at a sort.** -/
theorem arR_box {n : Nat} {Γ : Ctx ζ 0 0 n} {t : Expr ζ 0 n} {l : Level 0}
    (ht : er Ep t = .box)
    (hmem : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → adenR ρ R ε γ t ∈ fst (adenR ρ R ε γ (.sort l))) :
    RJR ρ R ε Ep Γ t (.sort l) := by
  intro γ hγ σ _
  rw [ht, substl_box]
  refine compFR_final (finalR_box ρ R) rfl ?_
  have h : adenR ρ R ε γ t ∈ fst (zsort (l.eval ![])) := hmem γ hγ
  rw [zsort, fst_mkCode] at h
  show RelZ (zsort _) _ _
  rw [relZ_sort]
  exact h

/-- **`λ`.** -/
theorem arR_lam (hcl : ErClosed Ep) {n : Nat} {Γ : Ctx ζ 0 0 n} {A : Expr ζ 0 n}
    {b B : Expr ζ 0 (n + 1)} (ih : RJR ρ R ε Ep (Γ.snoc A) b B)
    (hmem : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ →
      adenR ρ R ε γ (.lam A b) ∈ fst (adenR ρ R ε γ (.forallE A B))) :
    RJR ρ R ε Ep Γ (.lam A b) (.forallE A B) := by
  intro γ hγ σ hσ
  obtain ⟨hlen, hσc, _⟩ := hσ
  have hσcl : ∀ t ∈ σ, closedn 0 t = true := fun t ht => (hσc t ht).2
  show CompFR ρ R _ _ (substl σ (.lambda .anon (er Ep b)))
  have hclosed : closedn 0 (substl σ (.lambda .anon (er Ep b))) = true := by
    refine TargetLift.closedn_substl _ _ 0 hσcl ?_
    rw [hlen, Nat.zero_add]
    exact hcl (.lam A b)
  rw [substl_lambda] at hclosed ⊢
  refine compFR_final (finalR_lambda ρ R _ _) hclosed ?_
  show RelZ (zpiR ρ R _ _) _ _
  rw [zpiR, relZ_mkCode]
  have hm : adenR ρ R ε γ (.lam A b) ∈ fst (zpiR ρ R (adenR ρ R ε γ A) fun x => adenR ρ R ε (Fin.snoc γ x) B) :=
    hmem γ hγ
  rw [zpiR, fst_mkCode] at hm
  refine ⟨hm, finalR_lambda ρ R _ _, hclosed, fun x hx vx hvf hvc hvx => ?_⟩
  have happ : Aczel.app (adenR ρ R ε γ (.lam A b)) x = adenR ρ R ε (Fin.snoc γ x) b :=
    Aczel.app_lam hx
  have hb := ih (Fin.snoc γ x) (ZCtx.snoc hγ hx) (vx :: σ)
    (CtxRR.snoc ⟨hlen, hσc, ‹_›⟩ hvf hvc hvx)
  rw [happ]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := hb.1
    refine ⟨r, (evR_app_lambda ρ R hvf).mpr ?_⟩
    rwa [csubst_substl1 hvc _ _ hσcl]
  · have hr' := (evR_app_lambda ρ R hvf).mp hr
    rw [csubst_substl1 hvc _ _ hσcl] at hr'
    exact hb.2 r hr'

/-- **Application.** -/
theorem arR_app {n : Nat} {Γ : Ctx ζ 0 0 n} {A f a : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)}
    (hR : RGood R ρ.fl ρ.lenv)
    (ihf : RJR ρ R ε Ep Γ f (.forallE A B)) (iha : RJR ρ R ε Ep Γ a A)
    (ma : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → adenR ρ R ε γ a ∈ fst (adenR ρ R ε γ A)) :
    RJR ρ R ε Ep Γ (.app f a) (B.inst a) := by
  intro γ hγ σ hσ
  have CF := ihf γ hγ σ hσ
  have CA := iha γ hγ σ hσ
  have hB : adenR ρ R ε γ (B.inst a) = adenR ρ R ε (Fin.snoc γ (adenR ρ R ε γ a)) B := by
    rw [adenR, zden_inst]
  have key : ∀ wf wa, EvR ρ R (substl σ (er Ep f)) wf → EvR ρ R (substl σ (er Ep a)) wa →
      CompFR ρ R (adenR ρ R ε (Fin.snoc γ (adenR ρ R ε γ a)) B)
        (Aczel.app (adenR ρ R ε γ f) (adenR ρ R ε γ a)) (.app wf wa) := by
    intro wf wa hf ha
    obtain ⟨_, _, hwf⟩ := CF.2 wf hf
    obtain ⟨hwaf, hwac, hwa⟩ := CA.2 wa ha
    change RelZ (zpiR ρ R _ _) _ _ at hwf
    rw [zpiR, relZ_mkCode] at hwf
    exact hwf.2.2.2 _ (ma γ hγ) wa hwaf hwac hwa
  rw [hB]
  show CompFR ρ R _ _ (substl σ (.app (er Ep f) (er Ep a)))
  rw [substl_app]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨wf, hf⟩ := CF.1
    obtain ⟨wa, ha⟩ := CA.1
    obtain ⟨r, hr⟩ := (key wf wa hf ha).1
    exact ⟨r, (LBEvalD.appSplit hR).mpr ⟨wf, wa, hf, ha, hr⟩⟩
  · obtain ⟨wf, wa, hf, ha, hr'⟩ := (LBEvalD.appSplit hR).mp hr
    exact (key wf wa hf ha).2 r hr'

/-- **Conversion.** -/
theorem arR_conv {n : Nat} {Γ : Ctx ζ 0 0 n} {t A B : Expr ζ 0 n}
    (hAB : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → adenR ρ R ε γ A = adenR ρ R ε γ B)
    (ih : RJR ρ R ε Ep Γ t A) : RJR ρ R ε Ep Γ t B := by
  intro γ hγ σ hσ
  rw [← hAB γ hγ]
  exact ih γ hγ σ hσ


variable {ρ : RParams} {R : Realizer} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}

variable (ρ R ε Ep) in
/-- The motive of the induction on derivations: both sides are realised. -/
def MotR {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ T : Expr ζ 0 n) : Prop :=
  RJR ρ R ε Ep Γ e₁ T ∧ RJR ρ R ε Ep Γ e₂ T

set_option hygiene false in
local notation:65 "⊩[" Γ "] " e₁:51 " ≡ " e₂:51 " : " t:lead => MotR ρ R ε Ep Γ e₁ e₂ t
set_option hygiene false in
local notation:65 "⊩[" Γ "] " e:51 " : " t:lead => MotR ρ R ε Ep Γ e e t

variable (ρ R ε Ep E) in
/-- **The open cases**: closure of the realizability judgement under the rules of the
environment. -/
structure AOpenD : Prop where
  /-- Closure under `constDF`. -/
  const : ∀ {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l},
    (⊩[Γ] (E.get η).constType{ls}.wkClosed : .sort l) →
    ⊩[Γ] .const η ls : (E.get η).constType{ls}.wkClosed

  /-- Closure under `ctorDF`. -/
  ctor : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} {fieldLevels : Fin (ι.ctors s c).nfields → Level 0} {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0},
    (∀ p, ⊩[Γ] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, ⊩[Γ] fds₁ f ≡ fds₂ f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, ⊩[Γ] recFds₁ f ≡ recFds₂ f : (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) →
    (∀ f, ⊩[Γ] ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f)) →
    (∀ f, ⊩[Γ] ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f : .sort (recFieldLevels f)) →
    (⊩[Γ] .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡ .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) : .sort (E.get η).block.level{ls}) →
    ⊩[Γ] .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ : .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)

  /-- Closure under `recrDF`. -/
  recr : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    ((E.get η).block.RecAllowed l) →
    (∀ p, ⊩[Γ] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ s, ⊩[Γ] ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s) →
    (∀ s c, ⊩[Γ] mins₁ s c ≡ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c) →
    (∀ i, ⊩[Γ] is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    (⊩[Γ] maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁) →
    (⊩[Γ] Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l) →
    ⊩[Γ] .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : Inductive.motiveResult (ms₁ s) is₁ maj₁

  /-- Closure under `quotMkDF`. -/
  quotMk : ∀ {n} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l α₁ α₂ r₁ r₂ a₁ a₂},
    (⊩[Γ] α₁ ≡ α₂ : .sort l) → (⊩[Γ] r₁ ≡ r₂ : Quot.relType α₁) → (⊩[Γ] a₁ ≡ a₂ : α₁) →
    ⊩[Γ] .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁

  /-- Closure under `quotLiftDF`. -/
  quotLift : ∀ {n} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot}
      {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
    (⊩[Γ] α₁ ≡ α₂ : .sort l₁) → (⊩[Γ] r₁ ≡ r₂ : Quot.relType α₁) → (⊩[Γ] β₁ ≡ β₂ : .sort l₂) →
    (⊩[Γ] f₁ ≡ f₂ : .forallE α₁ β₁.wk) →
    (⊩[Γ] h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁) →
    (⊩[Γ] a₁ ≡ a₂ : .quot η l₁ α₁ r₁) →
    ⊩[Γ] .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡ .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁

  /-- Closure under `quotIndDF`. -/
  quotInd : ∀ {n} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂},
    (⊩[Γ] α₁ ≡ α₂ : .sort l) → (⊩[Γ] r₁ ≡ r₂ : Quot.relType α₁) →
    (⊩[Γ] β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁) → (⊩[Γ] f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁) →
    (⊩[Γ] a₁ ≡ a₂ : .quot η l α₁ r₁) → (⊩[Γ] .app β₁ a₁ ≡ .app β₂ a₂ : .prop) →
    ⊩[Γ] .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁

section Sound

variable (hrule : ZRules (asmZR ρ R) E ε ![]) (hE : EnvWF E)
include hrule hE

theorem tmemR {n : Nat} {Γ : Ctx ζ 0 0 n} {t A : Expr ζ 0 n} (h : E[Γ] ⊢ t : A) :
    ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → adenR ρ R ε γ t ∈ fst (adenR ρ R ε γ A) :=
  fun γ hγ => (zsoundness (asmZR ρ R) hrule hE h γ hγ).mem

theorem teqR {n : Nat} {Γ : Ctx ζ 0 0 n} {A B T : Expr ζ 0 n} (h : E[Γ] ⊢ A ≡ B : T) :
    ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → adenR ρ R ε γ A = adenR ρ R ε γ B :=
  fun γ hγ => (zsoundness (asmZR ρ R) hrule hE h γ hγ).eq

/-- **The fundamental lemma of the assembly model**, with the environment's rules as
hypotheses: both sides of every derivable judgement are realised. -/
theorem asm_fundamentalR (hR : RGood R ρ.fl ρ.lenv) (hc : Ep.Closed) (O : AOpenD ρ R ε Ep E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {e₁ e₂ T : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : T) : MotR ρ R ε Ep Γ e₁ e₂ T := by
  have hcl : ErClosed Ep := erClosed hc
  induction h with
  | @var n Γ v l _ _ => exact ⟨arR_var Γ v, arR_var Γ v⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | sortDF =>
    exact ⟨arR_box rfl (tmemR hrule hE .sortDF), arR_box rfl (tmemR hrule hE .sortDF)⟩
  | indDF p q _ _ =>
    exact ⟨arR_box rfl (tmemR hrule hE (Defeq.indDF p q).left),
      arR_box rfl (tmemR hrule hE (Defeq.indDF p q).right)⟩
  | forallEDF p q r _ _ _ =>
    exact ⟨arR_box rfl (tmemR hrule hE (Defeq.forallEDF p q r).left),
      arR_box rfl (tmemR hrule hE (Defeq.forallEDF p q r).right)⟩
  | quotDF p q _ _ =>
    exact ⟨arR_box rfl (tmemR hrule hE (Defeq.quotDF p q).left),
      arR_box rfl (tmemR hrule hE (Defeq.quotDF p q).right)⟩
  | appDF ht ht' hf ha hi _ _ ihf iha _ =>
    exact ⟨arR_app hR ihf.1 iha.1 (tmemR hrule hE ha.left),
      arR_conv (fun γ hγ => (teqR hrule hE hi γ hγ).symm)
        (arR_app hR ihf.2 iha.2 (tmemR hrule hE ha.right))⟩
  | @lamDF n Γ l₁ l₂ t₁ t₂ e₁ e₂ t' ht ht'₁ ht'₂ he₁ he₂ _ _ _ ihe₁ ihe₂ =>
    exact ⟨arR_lam hcl ihe₁.1 (tmemR hrule hE (Defeq.lamDF ht ht'₁ ht'₂ he₁ he₂).left),
      arR_conv (teqR hrule hE (Defeq.forallEDF ht.symm ht'₂ ht'₁))
        (arR_lam hcl ihe₂.2 (tmemR hrule hE
          (Defeq.lamDF ht.right ht'₂ ht'₂ he₂.right he₂.right).left))⟩
  | defeqDF hT _ _ ihe => exact ⟨arR_conv (teqR hrule hE hT) ihe.1, arR_conv (teqR hrule hE hT) ihe.2⟩
  | @beta n Γ l₁ l₂ e t e' t' ht ht' he' he _ _ _ _ ihe' ihe _ ihres =>
    exact ⟨arR_app hR (arR_lam hcl ihe'.1 (tmemR hrule hE (Defeq.lamDF ht ht' ht' he' he').left))
      ihe.1 (tmemR hrule hE he), ihres.1⟩
  | zeta _ _ _ _ _ _ _ i3 => exact ⟨arR_zeta i3.1, i3.1⟩
  | @eta n Γ l₁ l₂ e t t' p0 p1 p2 p3 p4 _ _ _ i3 i4 =>
    have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have h := Defeq.var (Γ := Γ.snoc t) (v := Fin.last n) (l := l₁) (by rw [Ctx.get_last]; exact p2)
      rwa [Ctx.get_last] at h
    have rvar : RJR ρ R ε Ep (Γ.snoc t) (.var (Fin.last n)) t.wk := by
      have h := arR_var (ρ := ρ) (R := R) (ε := ε) (Ep := Ep) (Γ.snoc t) (Fin.last n)
      rwa [Ctx.get_last] at h
    have happ := arR_app hR i3.1 rvar (tmemR hrule hE hvar)
    rw [Expr.inst_wkFrom_last] at happ
    exact ⟨arR_lam hcl happ (tmemR hrule hE (Defeq.eta p0 p1 p2 p3 p4).left), i4.1⟩
  | etaStruct _ _ _ _ _ i1 i2 => exact ⟨i2.1, i1.1⟩
  | proofIrrel _ _ _ _ i1 i2 => exact ⟨i1.1, i2.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ i6 i7 => exact ⟨i6.1, i7.1⟩
  | delta _ _ i0 i1 => exact ⟨(O.const i0).1, i1.1⟩
  | constDF _ i0 => exact O.const i0
  | ctorDF _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact O.ctor i0 i1 i2 i3 i4 i5
  | recrDF p0 _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact O.recr p0 i1 i2 i3 i4 i5 i6
  | quotMkDF _ _ _ i0 i1 i2 => exact O.quotMk i0 i1 i2
  | quotLiftDF _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact O.quotLift i0 i1 i2 i3 i4 i5
  | quotIndDF _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact O.quotInd i0 i1 i2 i3 i4 i5

/-- The fundamental lemma for typing judgements. -/
theorem asm_fundamentalR_typing (hR : RGood R ρ.fl ρ.lenv) (hc : Ep.Closed) (O : AOpenD ρ R ε Ep E) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {t A : Expr ζ 0 n} (h : E[Γ] ⊢ t : A) : RJR ρ R ε Ep Γ t A :=
  (asm_fundamentalR hrule hE hR hc O h).1

end Sound


end ZR3

/-! ## Without realised axioms: `asmZ` -/

section None

variable (ρ : RParams) (hb : ρ.fl.with_constructor_as_block = false) (hpl : NaturalModel.SetModel.Real.Plain ρ)
include hb hpl

theorem compFR_none (T z : ZFSet.{u}) (t : LBTerm) :
    CompFR ρ (fun _ => none) T z t ↔ CompF ρ T z t := by
  simp only [CompFR, CompF, evR_none ρ hb hpl, finalR_none ρ hb hpl]

theorem zpiR_none (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) :
    zpiR ρ (fun _ => none) A F = zpi ρ A F := by
  unfold zpiR zpi
  congr 1
  funext f v
  simp only [piRelR, NaturalModel.Asm.piRel, finalR_none ρ hb hpl, compFR_none ρ hb hpl]

/-- With no realised axiom, `asmZR` is `asmZ`. -/
theorem asmZR_none : asmZR.{u} ρ (fun _ => none) = asmZ ρ := by
  unfold asmZR asmZ
  congr 1
  funext A F
  exact zpiR_none ρ hb hpl A F

end None

end AsmNat
