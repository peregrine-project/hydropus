import EraseProof.Machine.Iface11.FragWEnv
import EraseProof.Machine.Iface15.CasesStepC
import EraseProof.Machine.Iface12.TravT

/-!
# The fragment `QC`: `QW` with the check on `Nat.casesOn` spines

* `casesB`: the check on every `Nat.casesOn` of a term. Its level is a level parameter or never `0`
  (`levNZB`); when it is not a parameter, the motive, if present, is `fun _ => T₁ → … → I a₁ … aₖ`, `I`
  an inductive type (`motEndB`),
  and the bare constant is not (under λs) an argument (`casesTailB`; there the motive would become a
  free variable by application). `QC`: the terms of `QW` that pass `casesB`;
* `spineOK_QC`: every `Nat.casesOn` spine of `QC` passes `SpineOK` in every context, so
  `casesOnOK_QC`: the premise `CasesOnOK` of the `Nat.casesOn` step holds at `QC`;
* the closure conditions at `QC`, from those at `QW`; `fvClC_QC`: closure under application to a
  variable, not asked at `Nat.rec` and `Nat.casesOn` heads (`FvClC`);
* `casesReadB`, `mutEnvMRA_of_CB`: `MutEnvMRA` at `QC` from `MutEnvMRA` at `QW` and a check.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface15

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame
  EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Iface9
  EraseProof.Machine.Iface10 EraseProof.Machine.Iface11

/-! ## The check -/

/-- The constant `Nat.casesOn` at a level that is not a level parameter. -/
def natCasesB : Lean.Expr → Bool
  | .const c us => c == ``Nat.casesOn && !levParamB us
  | _ => false

/-- λs over the constant `Nat.casesOn` at a level that is not a level parameter. -/
def casesTailB : Lean.Expr → Bool
  | .lam _ _ b _ => casesTailB b
  | .const c us => natCasesB (.const c us)
  | _ => false

/-- **The check on the `Nat.casesOn` spines of a term.** Counterpart: none. -/
def casesB (decls : List ConstantInfo) : Lean.Expr → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .mvar _ => true
  | .sort _ => true
  | .const c us => !(c == ``Nat.casesOn) || levNZB us
  | .app f a => casesB decls f && casesB decls a &&
      ((!natCasesB f || motEndB decls a) && !casesTailB a)
  | .lam _ t b _ => casesB decls t && casesB decls b
  | .forallE _ t b _ => casesB decls t && casesB decls b
  | .letE _ t v b _ => casesB decls t && casesB decls v && casesB decls b
  | .lit _ => true
  | .mdata _ e => casesB decls e
  | .proj _ _ b => casesB decls b

section
variable {decls : List ConstantInfo}

theorem indAppB_instantiate1' (y : FVarId) (e : Lean.Expr) : ∀ d k : Nat,
    indAppB decls (e.instantiate1' (.fvar y) d) k = indAppB decls e k := by
  induction e with
  | app f a ihf _ => intro d k; exact ihf d (k + 1)
  | bvar i =>
    intro d k
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | _ => intro d k; rfl

theorem endIndB_instantiate1' (y : FVarId) (e : Lean.Expr) : ∀ d : Nat,
    endIndB decls (e.instantiate1' (.fvar y) d) = endIndB decls e := by
  induction e with
  | forallE _ t b _ _ ihb => intro d; exact ihb (d + 1)
  | app f a _ _ => intro d; exact indAppB_instantiate1' y (.app f a) d 0
  | bvar i =>
    intro d
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | _ => intro d; rfl

theorem motEndB_instantiate1' (y : FVarId) (e : Lean.Expr) (d : Nat) :
    motEndB decls (e.instantiate1' (.fvar y) d) = motEndB decls e := by
  cases e with
  | lam _ t b _ => exact endIndB_instantiate1' y b (d + 1)
  | bvar i =>
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | _ => rfl

theorem natCasesB_instantiate1' (y : FVarId) (e : Lean.Expr) (d : Nat) :
    natCasesB (e.instantiate1' (.fvar y) d) = natCasesB e := by
  cases e with
  | bvar i =>
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | _ => rfl

theorem casesTailB_instantiate1' (y : FVarId) (e : Lean.Expr) : ∀ d : Nat,
    casesTailB (e.instantiate1' (.fvar y) d) = casesTailB e := by
  induction e with
  | lam _ t b _ _ ihb => intro d; exact ihb (d + 1)
  | bvar i =>
    intro d
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | _ => intro d; rfl

/-- **The check does not see the instantiation of a bound variable by a free one.** -/
theorem casesB_instantiate1' (y : FVarId) (e : Lean.Expr) : ∀ d : Nat,
    casesB decls (e.instantiate1' (.fvar y) d) = casesB decls e := by
  induction e with
  | bvar i =>
    intro d
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | app f a ihf iha =>
    intro d
    simp only [Lean.Expr.instantiate1', casesB, ihf, iha, natCasesB_instantiate1',
      motEndB_instantiate1', casesTailB_instantiate1']
  | lam _ t b _ iht ihb => intro d; simp only [Lean.Expr.instantiate1', casesB, iht, ihb]
  | forallE _ t b _ iht ihb => intro d; simp only [Lean.Expr.instantiate1', casesB, iht, ihb]
  | letE _ t v b _ iht ihv ihb => intro d; simp only [Lean.Expr.instantiate1', casesB, iht, ihv, ihb]
  | mdata _ e ih => intro d; exact ih d
  | proj _ _ e ih => intro d; exact ih d
  | _ => intro d; rfl

theorem natCasesB_of_tail {f : Lean.Expr} (h : casesTailB f = false) : natCasesB f = false := by
  cases f <;> first | rfl | exact h

/-- A term other than the bare `Nat.casesOn` at a non-parameter level keeps the check when it is applied
to a variable. -/
theorem casesB_fvapp {f : Lean.Expr} (x : FVarId) (h : casesB decls f = true)
    (hn : natCasesB f = false) : casesB decls (.app f (.fvar x)) = true := by
  simp [casesB, casesTailB, h, hn]

/-- A prefix of a spine with the check has the check. -/
theorem casesB_foldl_prefix : ∀ (ys : List Lean.Expr) {g : Lean.Expr},
    casesB decls (ys.foldl mkApp g) = true → casesB decls g = true
  | [], _, h => h
  | y :: ys, g, h => by
    have h' := casesB_foldl_prefix ys (g := mkApp g y) h
    simp only [casesB, Bool.and_eq_true] at h'
    exact h'.1.1

/-- **A `Nat.casesOn` spine with the check passes `SpineOK` in every context.** Counterpart: none. -/
theorem spineOK_of_casesB {ζ : Metalean.Sigs} {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) (us : List Level)
    (as : List Lean.Expr) (h : casesB decls (mkAppN (.const ``Nat.casesOn us) as.toArray) = true) :
    SpineOK decls Δ us as := by
  have h' : casesB decls (as.foldl mkApp (.const ``Nat.casesOn us)) = true := by
    simpa [mkAppN, Array.foldl_toList] using h
  have h0 := casesB_foldl_prefix as h'
  simp only [casesB, beq_self_eq_true, Bool.not_true, Bool.false_or] at h0
  cases hp : levParamB us with
  | true => exact .inl hp
  | false =>
    refine .inr ⟨h0, fun m hm => .inl ?_⟩
    cases as with
    | nil => cases hm
    | cons a as =>
      obtain rfl : a = m := Option.some.inj hm
      have h1 := casesB_foldl_prefix as (g := mkApp (.const ``Nat.casesOn us) a) h'
      simp only [casesB, natCasesB, hp, beq_self_eq_true, Bool.not_false, Bool.and_self,
        Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
      exact h1.2.1

end

/-! ## The fragment -/

-- `RecFlag` has a default instance and the lemmas are for every instance.
set_option linter.concreteInstances false

/-- The fragment test: `fragQWB` and the check on `Nat.casesOn`. -/
def fragQCB [RecFlag] (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)
    (e : Lean.Expr) : Bool :=
  fragQWB view cfg decls e && casesB decls e

/-- The fragment of the test. -/
def QC [RecFlag] (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) :
    Prop :=
  QW view cfg decls e ∧ casesB decls e = true

theorem qc_of_B [RecFlag] {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {e : Lean.Expr} (h : fragQCB view cfg decls e = true) : QC view cfg decls e :=
  Bool.and_eq_true_iff.1 h

section
variable [RecFlag] {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}

theorem hQm_QC : ∀ {d e}, QC view cfg decls (.mdata d e) → QC view cfg decls e :=
  fun h => ⟨hQm_QW h.1, h.2⟩

theorem hQl_QC : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    QC view cfg decls (.lam x A b bi) → QC view cfg decls (b.instantiate1' (.fvar y)) := by
  intro x A b bi y h
  refine ⟨hQl_QW h.1, ?_⟩
  have h2 := h.2
  simp only [casesB, Bool.and_eq_true] at h2
  rw [casesB_instantiate1']
  exact h2.2

theorem hQv_QC : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool},
    QC view cfg decls (.letE x T v b nd) → QC view cfg decls v ∧ FrameM.MachineFreeM cfg v := by
  intro x T v b nd h
  have h2 := h.2
  simp only [casesB, Bool.and_eq_true] at h2
  exact ⟨⟨(hQv_QW h.1).1, h2.1.2⟩, (hQv_QW h.1).2⟩

theorem hQb_QC : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId},
    QC view cfg decls (.letE x T v b nd) → QC view cfg decls (b.instantiate1' (.fvar y)) := by
  intro x T v b nd y h
  refine ⟨hQb_QW h.1, ?_⟩
  have h2 := h.2
  simp only [casesB, Bool.and_eq_true] at h2
  rw [casesB_instantiate1']
  exact h2.2

theorem hQp_QC : ∀ {s i b}, QC view cfg decls (.proj s i b) → QC view cfg decls b :=
  fun h => ⟨hQp_QW h.1, h.2⟩

theorem hQfv_QC : ∀ x, QC view cfg decls (.fvar x) := fun x => ⟨hQfv_QW x, rfl⟩

theorem hQapp_QC : ∀ f a, QC view cfg decls (.app f a) → QC view cfg decls f ∧ QC view cfg decls a := by
  intro f a h
  have h2 := h.2
  simp only [casesB, Bool.and_eq_true] at h2
  exact ⟨⟨(hQapp_QW f a h.1).1, h2.1.1⟩, ⟨(hQapp_QW f a h.1).2, h2.1.2⟩⟩

theorem fragLAM_QC : FragLAM (QC view cfg decls) := ⟨hQl_QC, hQapp_QC⟩

/-- **`FvClC` at `QC`**. Counterpart: none. -/
theorem fvClC_QC : Iface14.FvClC (QC view cfg decls) := by
  refine ⟨fun f x c us hf hc hN h => ⟨hQfvapp_QW.head f x c us hf hc h.1, casesB_fvapp x h.2 ?_⟩,
    fun e => (QW view cfg decls e ∧ natRecTailB decls e = false) ∧ casesB decls e = true ∧
      casesTailB e = false, fun _ h => ⟨h.1.1, h.2.1⟩, ?_, ?_, ?_⟩
  · cases f with
    | const c' us' =>
      simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simp [natCasesB, hN]
    | _ => rfl
  · rintro z A b bi y ⟨⟨h, ht⟩, h2, ht2⟩
    simp only [casesB, Bool.and_eq_true] at h2
    exact ⟨⟨hQl_QW h, by rw [natRecTailB_instantiate1']; exact ht⟩,
      by rw [casesB_instantiate1']; exact h2.2, by rw [casesTailB_instantiate1']; exact ht2⟩
  · rintro f x ⟨⟨h, ht⟩, h2, ht2⟩
    exact ⟨⟨fvapp_QW x h (natRecConstB_of_tail ht), rfl⟩, casesB_fvapp x h2 (natCasesB_of_tail ht2), rfl⟩
  · intro f a h
    have h1 := h.1
    have h2 := h.2
    simp only [QW, fragQWB, Bool.and_eq_true, Bool.not_eq_true'] at h1
    simp only [casesB, Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact ⟨⟨h1.1.2, h1.2.2.2⟩, h2.1.2, h2.2.2⟩

/-- **The old closure condition is false at `QC`** wherever `Nat.casesOn` is admitted: the bare constant
at a successor level is in the fragment, its application to a variable is not. So the short spines of
`Nat.casesOn` need the exemption of `FvClC`. Counterpart: none. -/
theorem not_fvCl_QC (hc : constQWB view cfg decls ``Nat.casesOn = true) :
    ¬ Iface14.FvCl (QC view cfg decls) := by
  intro h
  have h1 := h.head (Lean.Expr.const ``Nat.casesOn (List.cons (Level.succ Level.zero) List.nil)) ⟨`x⟩
    _ _ rfl (by decide) ⟨hc, rfl⟩
  exact Bool.false_ne_true h1.2

theorem hsplit_QC {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} :
    ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → QC view cfg decls (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        QC view cfg decls (natLimbSplit k) ∧ ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧
          ∃ T, E[Γ] ⊢ t' : T := by
  intro lps n Γ Δ k t hk hq
  have h1 := hq.1
  simp only [QW, fragQWB, decide_eq_true_eq] at h1
  omega

theorem fragCasesNV_QC : FragCasesNV cfg (QC view cfg decls) :=
  ⟨fun hi c us xs h => fragCasesNV_QW.notInt hi c us xs h.1,
    fun us xs h => fragCasesNV_QW.natLamV us xs h.1, fun us xs h => fragCasesNV_QW.natMF us xs h.1⟩

theorem hsuccQ_QC : ∀ e us, QC view cfg decls e → e.getAppFn = .const ``Nat.succ us →
    QC view cfg decls (.lit (.natVal 1)) :=
  fun e us h he => ⟨hsuccQ_QW e us h.1 he, rfl⟩

/-- **The recursor premise with the wider recursor heads at `QC`**, for both recursor tests (`recHead_QW`).
Counterpart: none. -/
theorem hRecQTI_QC : EraseProof.Machine.Iface12.HRecQTI view cfg decls (QC view cfg decls) := by
  intro e c us rv ls h he hrv _
  rcases recHead_QW h.1 he hrv with hn | hs | ⟨-, ht⟩
  · exact .inl hn
  · exact .inr (.inl hs)
  · exact .inr (.inr (.inl ht))

theorem hTypRN_QC {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    (hG : CoreEnvM E B P decls view cfg) : HTypRN E B decls (QC view cfg decls) :=
  fun e us rv ls h => hTypRN_QW hG e us rv ls h.1

/-- **Every `Nat.casesOn` spine of `QC` passes the check of the restricted member.** -/
theorem spineOK_QC {ζ : Metalean.Sigs} {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) (us : List Level)
    (as : List Lean.Expr) (h : QC view cfg decls (mkAppN (.const ``Nat.casesOn us) as.toArray)) :
    SpineOK decls Δ us as :=
  spineOK_of_casesB Δ us as h.2

/-- **The premise of the `Nat.casesOn` step holds at `QC`** in every environment of a program whose
declaration of `Nat.casesOn` passes `casesOnTyB`. Counterpart: none. -/
theorem casesOnOK_QC {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    (hG : CoreEnvM E B P decls view cfg)
    (hD : Trav.FrameM.DeclsOK ⟨decls, view⟩ cfg) (hNv : NatEnvM E B) (hOp : OpTypes E B)
    (hlB : ∀ ηB : Metalean.Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηB 0) →
      (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} ≠ .zero)
    (hty : casesOnTyB P = true) : CasesOnOK E B cfg decls (QC view cfg decls) :=
  .of_R spineOK_QC (casesNatOracleMR_of hG hD hNv hOp hlB hty)

end

/-- The recursor premise at `QC` with the default recursor test. -/
theorem hRecQR_QC {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} :
    HRecQR view cfg decls (QC view cfg decls) :=
  fun e c us rv ls h => hRecQR_QW e c us rv ls h.1

/-! ## `MutEnvMRA` at `QC` from checks -/

section
variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}

/-- The check on every term the eraser reads from the closure: the types, the values and the
predefinitions of the declarations that are not axiomatized. -/
def casesReadB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => axNameB view cfg decls ci.name ||
    (casesB decls ci.type && (Iface8.valuesReadB view cfg decls ci).all (casesB decls) &&
      match preDef? view cfg ci with
      | some p => !(EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone ||
          casesB decls p
      | none => true)

/-- **`MutEnvMRA` at `QC`** from the one at `QW` and the check. Counterpart: none. -/
theorem mutEnvMRA_of_CB [RecFlag] {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} (hM : Iface8.MutEnvMRA E B P decls view cfg (QW view cfg decls))
    (h : casesReadB view cfg decls = true) :
    Iface8.MutEnvMRA E B P decls view cfg (QC view cfg decls) := by
  refine ⟨hM.inj, hM.pre, hM.preConsts, fun ci hci hn p hp hcs => ?_, fun ci hci hn x hx hrd => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hM.preRead ci hci hn p hp hcs
    have h := List.all_eq_true.1 h ci hci
    simp only [axNameB_false hn, Bool.false_or, hp, hcs, Bool.not_true, Bool.and_eq_true] at h
    exact ⟨h1, h2, ⟨h3, h.2⟩, h4⟩
  · have h := List.all_eq_true.1 h ci hci
    simp only [axNameB_false hn, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨hM.readQ ci hci hn x hx hrd, ?_⟩
    rcases Iface8.readExpr_casesP hx hrd with rfl | hm
    · exact h.1.1
    · exact h.1.2 x hm

end

end EraseProof.Machine.Iface15
