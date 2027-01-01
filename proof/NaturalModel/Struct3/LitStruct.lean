import NaturalModel.Struct3.MultiBlockInst
import EraseProof.Oracle.Infer


set_option autoImplicit false

/-!
# `Nat` literals for the erasure `erS`

The translation sends the literal `k` to the unary numeral `natLitM ηNat k` (`TrM.lit`).
This file states the literal rules for the erasure `erS` and its model.

* `numX iid k`: the λ□ numeral over the inductive `iid` (constructor `0`, then `k` applications of
  constructor `1`);
* `erS_natLitM`: at an erasure that sends the constructors of `Nat` to `construct iid c` and an
  oracle that answers `false` on numerals, the erasure of the literal is `numX iid k`; the
  erasure of `Nat.succ` applied to a literal is the next numeral (`erS_succ_natLitM`);
* `pf_natLitM`: a correct oracle answers `false` on numerals when the sort of `Nat` is not `Prop`;
* `numX_final`: the numeral is a final λ□ value in every `ρ` that declares `iid` with the
  arities of `Nat` (`GEnvC ρ iid 2 (0, 1)`);
* `real_natLitM`: the numeral realizes the denotation of the literal (from the fundamental
  theorem);
* `lit_delta`: the representation of `nat := .peanoLit` (the λ□ constant `natLitName k`)
  evaluates as the numeral when the λ□ environment declares that constant with the numeral as
  body.
-/

namespace NaturalModel.Struct3.LitStruct

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS boxIf boxIf_of_not ProofOracle OracleOK)
open NaturalModel.Struct3.SK.GP

/-- The λ□ numeral over the inductive `iid`. -/
def numX (iid : InductiveId) : Nat → LBTerm
  | 0 => .construct iid 0 List.nil
  | k + 1 => .app (.construct iid 1 List.nil) (numX iid k)

variable {ζ : Sigs}

/-! ## The erasure of a literal -/

/-- **The erasure of a literal is the numeral.** -/
theorem erS_natLitM {Ep : ErParams ζ} {pf : ProofOracle ζ} {ηNat : Head ζ (.inductive natSig)}
    {iid : InductiveId}
    (hEpc : ∀ s c args, Ep.ctor ηNat s c args = mkApps (.construct iid c List.nil) args)
    {n : Nat} (Γ : Ctx ζ 0 0 n) (hpf : ∀ k, pf Γ (natLitM ηNat k) = false) :
    ∀ k, erS Ep pf Γ (natLitM ηNat k) = numX iid k
  | 0 => by
    have h0 := hpf 0
    rw [natLitM] at h0
    rw [natLitM, erS, boxIf_of_not h0, hEpc]
    rfl
  | k + 1 => by
    have ih := erS_natLitM hEpc Γ hpf k
    have h1 := hpf (k + 1)
    rw [natLitM] at h1
    rw [natLitM, erS, boxIf_of_not h1, hEpc]
    simp only [List.ofFn_zero, List.nil_append, List.ofFn_succ, Fin.isValue]
    simp only [Matrix.cons_val_fin_one]
    rw [ih]
    rfl

/-- **`Nat.succ` on a literal**: the erasure of `Nat.succ (natLitM k)` is the numeral `k + 1`. -/
theorem erS_succ_natLitM {Ep : ErParams ζ} {pf : ProofOracle ζ} {ηNat : Head ζ (.inductive natSig)}
    {iid : InductiveId}
    (hEpc : ∀ s c args, Ep.ctor ηNat s c args = mkApps (.construct iid c List.nil) args)
    {n : Nat} (Γ : Ctx ζ 0 0 n) (hpf : ∀ k, pf Γ (natLitM ηNat k) = false) (k : Nat) :
    erS Ep pf Γ (.ctor ηNat 0 1 ![] ![] ![] ![natLitM ηNat k]) = numX iid (k + 1) :=
  erS_natLitM hEpc Γ hpf (k + 1)

/-- **A correct oracle does not classify a numeral as a proof** when the sort of `Nat` is not
`Prop`. -/
theorem pf_natLitM {E : Env ζ} {pf : ProofOracle ζ} (hpf : OracleOK E pf)
    {ηNat : Head ζ (.inductive natSig)}
    (hlev : Level.eval ν0 ((E.get ηNat).block.level{(![] : Fin 0 → Level 0)} : Level 0) ≠ 0)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (k : Nat) : pf Γ (natLitM ηNat k) = false := by
  have ht := EraseProof.OracleInfer.natLitM_typed (E := E) (lps := List.nil) (Γ := Γ) ηNat k
  have hind : E[Γ] ⊢ (.ind ηNat 0 ![] ![] ![] : Expr ζ 0 n) :
      .sort ((E.get ηNat).block.level{(![] : Fin 0 → Level 0)}) := .indDF (fun p => p.elim0) (fun i => i.elim0)
  have := hpf Γ _ _ _ hΓ ht hind
  cases h : pf Γ (natLitM ηNat k)
  · rfl
  · exact absurd (this.1 h) hlev

/-! ## The numeral is a value -/

variable {ρ : RParams} {iid : InductiveId}

theorem numX_final [hρ : GEnvC ρ iid 2 (fun c => (fun _ => 0) c + c.val)] :
    ∀ k, Final ρ (numX iid k)
  | 0 => final_mkApps_ctorX (ρ := ρ) (iid := iid) (k := fun c => (fun _ => 0) c + c.val) (0 : Fin 2)
      (ws := List.nil) (fun _ h => nomatch h) (by simp)
  | k + 1 => by
    have := final_mkApps_ctorX (ρ := ρ) (iid := iid) (k := fun c => (fun _ => 0) c + c.val)
      (1 : Fin 2) (ws := [numX iid k]) (fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; exact numX_final k) (by simp)
    exact this

theorem numX_eval [GEnvC ρ iid 2 (fun c => (fun _ => 0) c + c.val)] (k : Nat) :
    Ev ρ (numX iid k) (numX iid k) :=
  (numX_final k).1

theorem numX_closed (iid : InductiveId) : ∀ k m, closedn m (numX iid k) = true
  | 0, _ => rfl
  | k + 1, m => by simp only [numX, closedn, Bool.and_eq_true]; exact ⟨rfl, numX_closed iid k m⟩

/-! ## `Nat.rec` on a numeral -/

section rec

variable [hρ : GEnvC ρ iid 2 (fun c => (fun _ => 0) c + c.val)]

/-- The erased recursor of `Nat` (`EpSnocG` at `Nat`'s shape). -/
abbrev recNat (iid : InductiveId) : LBTerm :=
  recGPI iid 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 0)

/-- **ι at the numeral `0`**: the erased recursor at `numX 0` evaluates as the first minor
premise. -/
theorem ev_recNat_zero (xs vs : Fin 2 → LBTerm) (hxs : ∀ i, Ev ρ (xs i) (vs i))
    (hvs : ∀ i, closedn 0 (vs i) = true) (hvf : ∀ i, Ev ρ (vs i) (vs i)) {r : LBTerm}
    (hr : Ev ρ (vs 0) r) :
    Ev ρ (mkApps (.app (recNat iid) (numX iid 0)) (List.ofFn xs)) r := by
  have h0 := numX_eval (ρ := ρ) (iid := iid) 0
  refine ev_recGP (k := fun _ => 0) (j := fun c => c.val) (ar := fun _ _ => 0) (0 : Fin 2)
    (ws := Fin.elim0) (rs := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0) h0 h0 xs vs hxs hvs hvf
    ?_
  exact hr

/-- **ι at the numeral `k + 1`**: the erased recursor at `numX (k + 1)` evaluates as the second
minor premise applied to `numX k` and the recursive call at `numX k`. -/
theorem ev_recNat_succ (k : Nat) (xs vs : Fin 2 → LBTerm) (hxs : ∀ i, Ev ρ (xs i) (vs i))
    (hvs : ∀ i, closedn 0 (vs i) = true) (hvf : ∀ i, Ev ρ (vs i) (vs i)) {r : LBTerm}
    (hr : Ev ρ (mkApps (vs 1) (numX iid k ::
      mkApps (recNat iid) (numX iid k :: vs 0 :: vs 1 :: List.nil) :: List.nil)) r) :
    Ev ρ (mkApps (.app (recNat iid) (numX iid (k + 1))) (List.ofFn xs)) r := by
  have h1 := numX_eval (ρ := ρ) (iid := iid) (k + 1)
  refine ev_recGP (k := fun _ => 0) (j := fun c => c.val) (ar := fun _ _ => 0) (1 : Fin 2)
    (ws := Fin.elim0) (rs := ![numX iid k]) (fun i => i.elim0)
    (fun i => by fin_cases i; exact numX_closed iid k 0) h1 h1 xs vs hxs hvs hvf ?_
  simp only [ihValPI, lams, List.ofFn_succ, List.ofFn_zero]
  exact hr

end rec

/-! ## The representation of `nat := .peanoLit` -/

/-- **δ of a λ□ constant with a body.** Under `nat := .peanoLit`, the eraser emits the literal
`k` as the constant `natLitName k`, declared as a λ□ axiom (no body), which has no
λ□ value. In a λ□ environment that declares it with the numeral as body (the realisation the
backend provides), it evaluates as the numeral. -/
theorem const_delta {kn : Kername} {decl : ConstantBody} {b : LBTerm}
    (hl : lookupConst ρ.lenv kn = some decl) (hb : decl.cst_body = some b) (v : LBTerm) :
    Ev ρ (.const kn) v ↔ Ev ρ b v := by
  constructor
  · intro h
    cases h.inv with
    | delta hl' hb' hev =>
      rw [hl] at hl'
      cases hl'
      rw [hb] at hb'
      cases hb'
      exact hev
    | atom ha => simp [lbAtom] at ha
    | axConst hk =>
      have h' := ρ.sys.axK_none hk
      rw [hl] at h'
      cases h'
      cases hb
  · intro h
    exact .delta hl hb h

/-- **The literal under `nat := .peanoLit`** evaluates as the numeral `numX iid k` when the λ□
environment declares the constant `natLitName k` with that body. -/
theorem lit_delta [GEnvC ρ iid 2 (fun c => (fun _ => 0) c + c.val)] {k : Nat} {decl : ConstantBody}
    (hl : lookupConst ρ.lenv (toKername (Erasure.natLitName k)) = some decl)
    (hb : decl.cst_body = some (numX iid k)) :
    Ev ρ (.const (toKername (Erasure.natLitName k))) (numX iid k) :=
  (const_delta hl hb _).2 (numX_eval k)

/-! ## The numeral realizes the literal -/

section real

universe u

variable {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {S : AsmStruct M (kleene.{u} ρ)}
  {Ep : ErParams ζ} {A : Allow ζ}

open NaturalModel.Struct3 (Uses canonPf canonPf_ok real_fundamentalX) in
/-- **The numeral realizes the denotation of the literal**, in every model with `OpenCasesX`
whose erasure sends the constructors of `Nat` to the constructors of `iid`. -/
theorem real_natLitM [GEnvC ρ iid 2 (fun c => (fun _ => 0) c + c.val)] (hE : EnvWF E)
    (HS : HeadSound E M H ν0) (hc : Ep.Closed) (OC : OpenCasesX E H S Ep (canonPf E) A)
    {ηNat : Head ζ (.inductive natSig)}
    (hEpc : ∀ s c args, Ep.ctor ηNat s c args = mkApps (.construct iid c List.nil) args)
    (hlev : Level.eval ν0 ((E.get ηNat).block.level{(![] : Fin 0 → Level 0)} : Level 0) ≠ 0)
    (k : Nat) (hu : Uses (canonPf E) A Ctx.nil (natLitM ηNat k)) :
    S.RelO (M.decode (den E M H ν0 Ctx.nil (.ind ηNat 0 ![] ![] ![]) Fin.elim0))
      (den E M H ν0 Ctx.nil (natLitM ηNat k) Fin.elim0) (numX iid k) := by
  have ht := EraseProof.OracleInfer.natLitM_typed (E := E) (lps := List.nil) (Γ := Ctx.nil) ηNat k
  have hev : Ev ρ (erS Ep (canonPf E) Ctx.nil (natLitM ηNat k)) (numX iid k) := by
    rw [erS_natLitM hEpc Ctx.nil (fun k => pf_natLitM (canonPf_ok hE) hlev .nil k)]
    exact numX_eval k
  exact (((real_fundamentalX hE HS (canonPf_ok hE) hc OC ht) .nil).1 hu Fin.elim0 List.nil rfl
    |>.2 _ hev).2

end real

end NaturalModel.Struct3.LitStruct
