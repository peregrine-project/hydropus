import EraseProof.Simulation.Ind
import LcnfProof.ProgModel.EraseLit

/-!
# Literal results

A program whose source value is a Nat literal (for example `0`, the value of
`instOfNatNat 0`) has no `FirstOrderValue` (constructor spines only). `erase_correct` relates the literal to an erasure `vb`; `erases_lit_inv`: that
erasure is the unary numeral, because a literal is not erasable (`lit_not_erasable`: its
translation is a constructor of `Nat`, a type in `Type`, after `SimInd.ctor_not_erasable`).
-/

open Lean Erasure
open Metalean (Defeq EnvWF)

namespace EraseProof.ProgModel.Gen

open SimInd NaturalModel.LitSmall

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name}

/-- **A Nat literal is not erasable** when `Nat` of the evaluation environment is a type of a
non-zero sort. -/
theorem lit_not_erasable (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {iv : InductiveVal} (hiv : findDecl σ.decls ``Nat = some (.inductInfo iv)) {n : Nat}
    {u : Level} (har : arityShape iv.type = some (n, u)) (hnz : u.isNeverZero = true) (k : Nat) :
    ¬ ErasableS E B lps .nil List.nil (.lit (.natVal k)) := by
  rintro ⟨t', htr, hEr⟩
  obtain ⟨ηNat, hB, rfl⟩ := CasesWhred.trM_lit_inv htr
  have hP := SrcDefeq.findDecl_sub hsub hiv
  have hname : iv.name = ``Nat := (findDecl_eq_some hP).2
  rw [← hname] at hB hP
  obtain ⟨a, hk, ha, -, hL⟩ := SrcProof.ind_level henv hE hP hB har
  obtain ⟨T', hT', hk'⟩ := hEr
  have hl : (E.get ηNat).block.level{(![] : Fin 0 → Metalean.Level lps.length)} ≠
      (Metalean.Level.zero : Metalean.Level lps.length) := by
    rw [hL (![] : Fin 0 → Metalean.Level lps.length)]
    intro h0
    have h1 := congrArg (Metalean.Level.eval (fun _ => 0)) h0
    rw [Metalean.Level.eval_inst, Metalean.Level.eval_zero] at h1
    have := isNeverZero_tr hnz ha (Metalean.Level.eval (fun _ => 0) ∘
      (fun i : Fin iv.levelParams.length => (![] : Fin 0 → Metalean.Level lps.length) (i.cast hk.symm)))
    omega
  cases k with
  | zero => exact IsErasable.ctor_not hE SrcDefeq.nil_ok hl hT' ⟨T', hT', hk'⟩
  | succ k => exact IsErasable.ctor_not hE SrcDefeq.nil_ok hl hT' ⟨T', hT', hk'⟩

/-- **The erasure of a literal is the unary numeral.** -/
theorem erases_lit_inv (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {iv : InductiveVal} (hiv : findDecl σ.decls ``Nat = some (.inductInfo iv)) {n : Nat}
    {u : Level} (har : arityShape iv.type = some (n, u)) (hnz : u.isNeverZero = true)
    {iid : InductiveId} (hid : IndIdOf σ ``Nat = some iid) :
    ∀ (k : Nat) {vb : LBTerm}, Erases E B lps σ .nil List.nil (.lit (.natVal k)) vb →
      vb = natLB iid k := by
  intro k
  induction k with
  | zero =>
    intro vb her
    generalize hx : Expr.lit (.natVal 0) = x at her
    cases her with
    | litZero hid' => cases hx; rw [hid] at hid'; cases hid'; rfl
    | box hb => cases hx; exact absurd hb (lit_not_erasable henv hE hsub hiv har hnz 0)
    | litSucc => cases hx
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix =>
      exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj | mdata => cases hx
  | succ k ih =>
    intro vb her
    generalize hx : Expr.lit (.natVal (k + 1)) = x at her
    cases her with
    | litSucc hid' h' =>
      cases hx; rw [hid] at hid'; cases hid'; rw [ih h']; rfl
    | box hb => cases hx; exact absurd hb (lit_not_erasable henv hE hsub hiv har hnz (k + 1))
    | litZero => cases hx
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix =>
      exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj | mdata => cases hx

end EraseProof.ProgModel.Gen
