import NaturalModel.AsmZ

open Metalean.OldSet

/-!
# Realizability as soundness for the assembly model

The realizability judgement over `asmZ`: at every valuation `γ` of `Γ` in the assembly model and
every list `σ` of closed final realizers of the variables (`CtxR`), the closed erasure of `t`
evaluates, and every result is a closed final value realising `⟦t⟧γ` at `⟦A⟧γ` (`CompF`):

```
RJ Γ t A := ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ σ, CtxR Γ γ σ →
  CompF ρ (zden (asmZ ρ) ε ![] γ A) (zden (asmZ ρ) ε ![] γ t) (substl σ (er Ep t))
```

The displayed type of a type expression is the relation of the denotation `⟦A⟧γ` in the assembly
model. The facts used about it are facts about `zden`:

| fact | where |
|---|---|
| results are closed and final | `CompF`; `piRel` quantifies over closed final arguments |
| realizers of a context, variables | `CtxR` |
| sorts | `relZ_sort` (`□` realises the elements of `V ℓ`) |
| context extension | `CtxR.snoc` (the valuation in the model is `Fin.snoc γ x`) |
| `Π` | definitional (`zpi`, `relZ_mkCode`) |
| instantiation | `zden_inst` |
| weakening | `zden_wk` |
| conversion | `zsoundness` (judgementally equal types have equal denotations) |
| quotients | not needed by the core rules; the quotient rules are open (`AOpen`) |

Case lemmas: `ar_var`, `ar_box`, `ar_lam`, `ar_app`, `ar_conv`, `ar_zeta`; `asm_fundamental` is the
induction over Metalean's rules, with the rules of the environment (constants, constructors,
recursors, the quotient operations) as the fields of `AOpen`.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable (ρ : RParams) {ζ : Sigs} (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ)

/-- The denotation in the assembly model at universe parameters `![]`. -/
noncomputable abbrev aden {n : Nat} (γ : Fin n → ZFSet.{u}) (e : Expr ζ 0 n) : ZFSet.{u} :=
  zden (asmZ ρ) ε ![] γ e

/-- Realizers of a valuation: closed final values, innermost variable first. -/
def CtxR {n : Nat} (Γ : Ctx ζ 0 0 n) (γ : Fin n → ZFSet.{u}) (σ : List LBTerm) : Prop :=
  σ.length = n ∧ (∀ t ∈ σ, Final ρ t ∧ closedn 0 t = true) ∧
    ∀ (v : Fin n) (hj : n - 1 - v.val < σ.length),
      RelZ (aden ρ ε γ (Γ.get v)) (γ v) σ[n - 1 - v.val]

/-- **The realizability judgement** of the assembly model. -/
def RJ {n : Nat} (Γ : Ctx ζ 0 0 n) (t A : Expr ζ 0 n) : Prop :=
  ∀ γ : Fin n → ZFSet.{u}, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ σ, CtxR ρ ε Γ γ σ →
    CompF ρ (aden ρ ε γ A) (aden ρ ε γ t) (substl σ (er Ep t))

variable {ρ ε Ep}

theorem CtxR.snoc {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → ZFSet.{u}} {σ : List LBTerm}
    {A : Expr ζ 0 n} {x : ZFSet.{u}} {w : LBTerm} (h : CtxR ρ ε Γ γ σ) (hwf : Final ρ w)
    (hwc : closedn 0 w = true) (hw : RelZ (aden ρ ε γ A) x w) :
    CtxR ρ ε (Γ.snoc A) (Fin.snoc γ x) (w :: σ) := by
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
        simp only [Fin.coe_castSucc]; omega
      simp only [e, List.getElem_cons_succ, Ctx.get_castSucc, Fin.snoc_castSucc]
      have := hv v (by simp [hlen]; omega)
      simpa using this

theorem compF_final {T z : ZFSet.{u}} {w : LBTerm} (hf : Final ρ w) (hc : closedn 0 w = true)
    (hr : RelZ T z w) : CompF ρ T z w :=
  ⟨⟨w, hf.1⟩, fun w' h => (hf.2 w' h) ▸ ⟨hf, hc, hr⟩⟩

theorem relZ_sort {l : Nat} {z : ZFSet.{u}} : RelZ (zsort l) z .box ↔ z ∈ V.{u} l := by
  rw [zsort, relZ_mkCode]
  simp

/-! ## Case lemmas -/

/-- **`ζ`**. -/
theorem ar_zeta {n : Nat} {Γ : Ctx ζ 0 0 n} {t v r : Expr ζ 0 n} {e' : Expr ζ 0 (n + 1)}
    (ih : RJ ρ ε Ep Γ (e'.inst v) r) : RJ ρ ε Ep Γ (.letE t v e') r := by
  intro γ hγ σ hσ
  have hd : aden ρ ε γ (.letE t v e') = aden ρ ε γ (e'.inst v) := by
    rw [aden, aden, zden_inst]; rfl
  have c := ih γ hγ σ hσ
  rw [hd]
  show CompF ρ _ _ (substl σ (erCore Ep (zn (.letE t v e'))))
  rw [zn_letE]
  exact c

/-- **Variables.** -/
theorem ar_var {n : Nat} (Γ : Ctx ζ 0 0 n) (v : Fin n) : RJ ρ ε Ep Γ (.var v) (Γ.get v) := by
  intro γ _ σ ⟨hlen, hcl, hv⟩
  have hj : n - 1 - v.val < σ.length := by omega
  show CompF ρ _ _ (substl σ (.bvar (n - 1 - v.val)))
  rw [substl_bvar _ _ (fun t ht => (hcl t ht).2) hj]
  have hm := hcl _ (List.getElem_mem hj)
  exact compF_final hm.1 hm.2 (hv v hj)

/-- **Terms erased to `□` at a sort.** -/
theorem ar_box {n : Nat} {Γ : Ctx ζ 0 0 n} {t : Expr ζ 0 n} {l : Level 0}
    (ht : er Ep t = .box)
    (hmem : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → aden ρ ε γ t ∈ fst (aden ρ ε γ (.sort l))) :
    RJ ρ ε Ep Γ t (.sort l) := by
  intro γ hγ σ _
  rw [ht, substl_box]
  refine compF_final (final_box ρ) rfl ?_
  have h : aden ρ ε γ t ∈ fst (zsort (l.eval ![])) := hmem γ hγ
  rw [zsort, fst_mkCode] at h
  show RelZ (zsort _) _ _
  rw [relZ_sort]
  exact h

/-- **`λ`.** -/
theorem ar_lam (hcl : ErClosed Ep) {n : Nat} {Γ : Ctx ζ 0 0 n} {A : Expr ζ 0 n}
    {b B : Expr ζ 0 (n + 1)} (ih : RJ ρ ε Ep (Γ.snoc A) b B)
    (hmem : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ →
      aden ρ ε γ (.lam A b) ∈ fst (aden ρ ε γ (.forallE A B))) :
    RJ ρ ε Ep Γ (.lam A b) (.forallE A B) := by
  intro γ hγ σ hσ
  obtain ⟨hlen, hσc, _⟩ := hσ
  have hσcl : ∀ t ∈ σ, closedn 0 t = true := fun t ht => (hσc t ht).2
  show CompF ρ _ _ (substl σ (.lambda .anon (er Ep b)))
  have hclosed : closedn 0 (substl σ (.lambda .anon (er Ep b))) = true := by
    refine TargetLift.closedn_substl _ _ 0 hσcl ?_
    rw [hlen, Nat.zero_add]
    exact hcl (.lam A b)
  rw [substl_lambda] at hclosed ⊢
  refine compF_final (final_lambda ρ _ _) hclosed ?_
  show RelZ (zpi ρ _ _) _ _
  rw [zpi, relZ_mkCode]
  have hm : aden ρ ε γ (.lam A b) ∈ fst (zpi ρ (aden ρ ε γ A) fun x => aden ρ ε (Fin.snoc γ x) B) :=
    hmem γ hγ
  rw [zpi, fst_mkCode] at hm
  refine ⟨hm, final_lambda ρ _ _, hclosed, fun x hx vx hvf hvc hvx => ?_⟩
  have happ : Aczel.app (aden ρ ε γ (.lam A b)) x = aden ρ ε (Fin.snoc γ x) b :=
    Aczel.app_lam hx
  have hb := ih (Fin.snoc γ x) (ZCtx.snoc hγ hx) (vx :: σ)
    (CtxR.snoc ⟨hlen, hσc, ‹_›⟩ hvf hvc hvx)
  rw [happ]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := hb.1
    refine ⟨r, (ev_app_lambda ρ hvf).mpr ?_⟩
    rwa [csubst_substl1 hvc _ _ hσcl]
  · have hr' := (ev_app_lambda ρ hvf).mp hr
    rw [csubst_substl1 hvc _ _ hσcl] at hr'
    exact hb.2 r hr'

/-- **Application.** -/
theorem ar_app {n : Nat} {Γ : Ctx ζ 0 0 n} {A f a : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)}
    (ihf : RJ ρ ε Ep Γ f (.forallE A B)) (iha : RJ ρ ε Ep Γ a A)
    (ma : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → aden ρ ε γ a ∈ fst (aden ρ ε γ A)) :
    RJ ρ ε Ep Γ (.app f a) (B.inst a) := by
  intro γ hγ σ hσ
  have CF := ihf γ hγ σ hσ
  have CA := iha γ hγ σ hσ
  have hB : aden ρ ε γ (B.inst a) = aden ρ ε (Fin.snoc γ (aden ρ ε γ a)) B := by
    rw [aden, zden_inst]
  have key : ∀ wf wa, Ev ρ (substl σ (er Ep f)) wf → Ev ρ (substl σ (er Ep a)) wa →
      CompF ρ (aden ρ ε (Fin.snoc γ (aden ρ ε γ a)) B)
        (Aczel.app (aden ρ ε γ f) (aden ρ ε γ a)) (.app wf wa) := by
    intro wf wa hf ha
    obtain ⟨_, _, hwf⟩ := CF.2 wf hf
    obtain ⟨hwaf, hwac, hwa⟩ := CA.2 wa ha
    change RelZ (zpi ρ _ _) _ _ at hwf
    rw [zpi, relZ_mkCode] at hwf
    exact hwf.2.2.2 _ (ma γ hγ) wa hwaf hwac hwa
  rw [hB]
  show CompF ρ _ _ (substl σ (.app (er Ep f) (er Ep a)))
  rw [substl_app]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨wf, hf⟩ := CF.1
    obtain ⟨wa, ha⟩ := CA.1
    obtain ⟨r, hr⟩ := (key wf wa hf ha).1
    exact ⟨r, (evalHyps_holds.appSplit _ _ _).mpr ⟨wf, wa, hf, ha, hr⟩⟩
  · obtain ⟨wf, wa, hf, ha, hr'⟩ := (evalHyps_holds.appSplit _ _ _).mp hr
    exact (key wf wa hf ha).2 r hr'

/-- **Conversion.** -/
theorem ar_conv {n : Nat} {Γ : Ctx ζ 0 0 n} {t A B : Expr ζ 0 n}
    (hAB : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → aden ρ ε γ A = aden ρ ε γ B)
    (ih : RJ ρ ε Ep Γ t A) : RJ ρ ε Ep Γ t B := by
  intro γ hγ σ hσ
  rw [← hAB γ hγ]
  exact ih γ hγ σ hσ

end NaturalModel.Asm
