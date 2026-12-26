import Middle.ComposeK.Iface10.EndAnd
import CLAccept.G3.Lookup
import EraseProof.Test.NV1Model

/-!
# Toward a front program of `andS`

`lean_veir_and` (`EndAnd.lean`) states the end-to-end theorem at every front program of `andS`
with `FrontHyp` and `MachineSrc`. Such a program exists for the test program with main term
`Nat.ble 1 2` over the same declarations (`bleEnvB`, kernel). `FrontHyp`'s only parts that depend on the main term are
its translation and the typing of the translation; `MachineSrc` does not depend on it. Steps:

* `trM_app_const_lit`, `typed_app_const_lit`: an application of a definition `c : Nat → T`
  without universe parameters to a literal has a typed translation in every well-formed
  environment with `ProgEnv` and `NatBinds`;
* `natFunDefB`, `natFunDef_of_B`, `natFunDef_k1nvBRoot`: `k1nvBRoot : Nat → Bool` (kernel);
* `frontHyp_machineSrc_and`: a front program of `andS` with `FrontHyp` and `MachineSrc`, from
  the `Nat.ble` program with its main term replaced;
* `lean_veir_andN`: the end-to-end statement at that program with every premise discharged
  (`lean_veir_and`);
* `frontHyp_machineSrc_natFun`, `lean_veir_natFun`: the same for every main term `c k` over
  the same declarations, from the checks `natFunDefB`, `frontChecksVB` and `frontEndB`; at
  `k1nvOps 2`: `natFun_checks_ops` (kernel), `lean_veir_opsN`.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open Middle.ComposeK (compileK4E)
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface10

open Middle.ComposeK.Iface9 (frontEndB leanVeirAt_of_travAt)
open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 Middle.ComposeK.Iface8

/-- **The translation of `c k`** for a definition `c` without universe parameters and a literal
`k`. Counterpart: `ML Frontend/Translate.lean:325-330` (constant and application). -/
theorem trM_app_const_lit {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hN : NatBinds B) {c : Name}
    {v : DefinitionVal} (hc : findDecl P c = some (.defnInfo v)) (hlp : v.levelParams = [])
    (k : Nat) : ∃ t, TrM E B List.nil .nil List.nil (.app (.const c List.nil) (.lit (.natVal k))) t := by
  obtain ⟨η, hB, -⟩ := ProgEnv.lookup_defType henv hc
  obtain ⟨ηNat, o₀, o₁, hN0, hZ, hS⟩ := hN
  obtain ⟨ls, hls⟩ : ∃ ls, TrLevels List.nil List.nil v.levelParams.length = some ls := by
    simp [TrLevels, hlp]
  refine ⟨_, .app ?_ (.const hB hls) (.lit hN0 hZ hS)⟩
  rintro ⟨c', us', b, hfn, hb, hsp⟩
  simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at hfn
  obtain ⟨rfl, rfl⟩ := hfn
  rw [hB] at hb
  cases hb
  cases hsp

/-- **The translation of `c k` is typed**, for a definition `c : Nat → T` without universe
parameters and a literal `k`, in a well-formed environment with `ProgEnv` and `NatBinds`: the
declared type translates to a Π-type whose domain is `Nat`'s inductive (`SatTr.indSat` without
arguments), at which the literal is typed (`natLitM_typed`). Counterpart:
`ML Typing/Defs.lean:46, 99` (`constDF`, `appDF`). -/
theorem typed_app_const_lit {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hE : Metalean.EnvWF E) (hN : NatBinds B)
    {c : Name} {v : DefinitionVal} (hc : findDecl P c = some (.defnInfo v))
    (hlp : v.levelParams = []) {x : Name} {bi : BinderInfo} {T : Lean.Expr}
    (hty : v.type = .forallE x (.const ``Nat List.nil) T bi) (k : Nat) :
    ∃ t, TrM E B List.nil .nil List.nil (.app (.const c List.nil) (.lit (.natVal k))) t ∧
      ∃ U, E[.nil] ⊢ t : U := by
  obtain ⟨⟨name, lp, ty⟩, val, hints, safety, all⟩ := v
  simp only at hlp hty
  subst hlp hty
  obtain ⟨η, hB, hT⟩ := ProgEnv.lookup_defType henv hc
  obtain ⟨A', b', hAb, hA, hb⟩ := EraseProof.SrcDefeq.trM_forallE_inv hT
  obtain ⟨ηNat, o₀, o₁, hN0, hZ, hS⟩ := hN
  obtain ⟨bs', hlen, -, hsat⟩ := TrM.special_inv (bs := List.nil) hN0 rfl hA
  obtain rfl : bs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
  cases hsat with
  | indSat ps is rest hTL =>
    refine ⟨.app (.const η Fin.elim0) (natLitM ηNat k), .app ?_ (.const hB ?_) (.lit hN0 hZ hS), ?_⟩
    · rintro ⟨c', us', b, hfn, hb', hsp⟩
      simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at hfn
      obtain ⟨rfl, rfl⟩ := hfn
      rw [hB] at hb'
      cases hb'
      cases hsp
    · simp only [TrLevels, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        List.length_nil, ↓reduceDIte, Option.some.injEq]
      funext i
      exact i.elim0
    · have heq : (E.get η).constType{(Fin.elim0 : Fin 0 → Metalean.Level 0)}.wkClosed =
          .forallE (.ind ηNat 0 ![] ![] ![])
            (b'{(Fin.elim0 : Fin 0 → Metalean.Level 0)}) := by
        rw [hAb]
        simp [Metalean.Expr.appList, Metalean.Expr.wkClosed]
      exact ⟨_, EraseProof.Test.NV1.app_typed (EraseProof.Test.NV1.const_typed hE η _ heq)
        (EraseProof.OracleInfer.natLitM_typed ηNat k)⟩
  | indEta hTL hlt => exact (Nat.not_lt_zero _ hlt).elim

/-- `c` is a definition without universe parameters whose type is a Π-type over `Nat`. -/
def natFunDefB (P : List ConstantInfo) (c : Name) : Bool :=
  match findDecl P c with
  | some (.defnInfo v) => v.levelParams.isEmpty &&
      match v.type with
      | .forallE _ (.const n us) _ _ => n == ``Nat && us.isEmpty
      | _ => false
  | _ => false

/-- **`natFunDefB` is sound.** Counterpart: none. -/
theorem natFunDef_of_B {P : List ConstantInfo} {c : Name} (h : natFunDefB P c = true) :
    ∃ v, findDecl P c = some (.defnInfo v) ∧ v.levelParams = [] ∧
      ∃ x bi T, v.type = .forallE x (.const ``Nat List.nil) T bi := by
  unfold natFunDefB at h
  split at h
  · rename_i v hv
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨hlp, hty⟩ := h
    refine ⟨v, hv, hlp, ?_⟩
    split at hty
    · rename_i x n us T bi heq
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hty
      obtain ⟨rfl, rfl⟩ := hty
      exact ⟨x, bi, T, heq⟩
    · cases hty
  · cases h

set_option maxHeartbeats 0 in
/-- `k1nvBRoot : Nat → Bool` in the program of `andS` (kernel evaluation). Counterpart: none. -/
theorem natFunDef_k1nvBRoot : natFunDefB andS.P ``k1nvBRoot = true := by decide +kernel

/-- **A front program of `andS` with `FrontHyp` and `MachineSrc`**: the `Nat.ble` program
(`bleEnvB`; same declarations, view and configuration) with the main term `k1nvBRoot 2`,
translated and typed by `typed_app_const_lit`; `MachineSrc` does not read the main term.
Counterpart: none. -/
theorem frontHyp_machineSrc_and :
    ∃ p : FrontProg, p.P = andS.P ∧ p.view = andS.view ∧ p.cfg = andS.cfg ∧ p.lps = [] ∧
      p.e = andS.e ∧ FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ := by
  obtain ⟨p, hP, hv, hc, hl, -, hF, hM⟩ := frontHyp_machineSrc_of_check bleEnvB
  obtain ⟨P, ζ, E, B, view, cfg, lps, e, t⟩ := p
  simp only at hP hv hc hl
  subst hl
  obtain ⟨v, hfind, hlp, x, bi, T, hty⟩ := natFunDef_of_B natFunDef_k1nvBRoot
  obtain ⟨t', htr, U, hU⟩ := typed_app_const_lit hF.henv hF.hwf hM.natBinds
    (show findDecl P ``k1nvBRoot = _ by rw [hP]; exact hfind) hlp hty 2
  exact ⟨⟨P, ζ, E, B, view, cfg, [], andS.e, t'⟩, hP, hv, hc, rfl, rfl,
    ⟨hF.henv, hF.hwf, hF.hview, hF.hpre, htr, ⟨U, hU⟩⟩, hM⟩

/-- **Lean to VeIR at the program of `k1nvBRoot 2`, through the chain at `QR`, every premise
discharged**: a front program whose declarations, view, configuration and main term are those
of `andS` (the closure holds `Bool.and` and its `Bool.rec` spine), with `FrontHyp`, at which every
compilation to VeIR computes the number the Lean program evaluates to. Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one program. -/
theorem lean_veir_andN :
    ∃ p : FrontProg, p.P = andS.P ∧ p.view = andS.view ∧ p.cfg = andS.cfg ∧ p.lps = [] ∧
      p.e = andS.e ∧ FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  obtain ⟨p, hP, hv, hc, hl, he, hF, hM⟩ := frontHyp_machineSrc_and
  exact ⟨p, hP, hv, hc, hl, he, hF, lean_veir_and p hP hv hc he hF hM⟩

/-- **A front program for every main term `c k`** over the declarations of the `Nat.ble` program,
for a definition `c : Nat → T` without universe parameters (`natFunDefB`): that program
(`bleEnvB`) with its main term replaced (`typed_app_const_lit`). Counterpart: none. -/
theorem frontHyp_machineSrc_natFun {c : Name} (hc : natFunDefB bleS'.P c = true) (k : Nat) :
    ∃ p : FrontProg, p.P = bleS'.P ∧ p.view = bleS'.view ∧ p.cfg = bleS'.cfg ∧ p.lps = [] ∧
      p.e = .app (.const c List.nil) (.lit (.natVal k)) ∧ FrontHyp p ∧
      MachineSrc p.E p.B p.lps p.σ := by
  obtain ⟨p, hP, hv, hcf, hl, -, hF, hM⟩ := frontHyp_machineSrc_of_check bleEnvB
  obtain ⟨P, ζ, E, B, view, cfg, lps, e, t⟩ := p
  simp only at hP hv hcf hl
  subst hl
  obtain ⟨v, hfind, hlp, x, bi, T, hty⟩ := natFunDef_of_B hc
  obtain ⟨t', htr, U, hU⟩ := typed_app_const_lit hF.henv hF.hwf hM.natBinds
    (show findDecl P c = _ by rw [hP]; exact hfind) hlp hty k
  exact ⟨⟨P, ζ, E, B, view, cfg, [], .app (.const c List.nil) (.lit (.natVal k)), t'⟩, hP, hv, hcf,
    rfl, rfl, ⟨hF.henv, hF.hwf, hF.hview, hF.hpre, htr, ⟨U, hU⟩⟩, hM⟩

/-- **Lean to VeIR at every main term `c k` over these declarations from three checks**: the
definition's shape (`natFunDefB`), the bundle at `QR` (`frontChecksVB`) and the remaining premises
(`frontEndB`) at the front source; every premise of the end-to-end statement discharged.
Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one program. -/
theorem lean_veir_natFun {c : Name} {k : Nat} (hc : natFunDefB bleS'.P c = true)
    (hV : frontChecksVB ⟨bleS'.names, bleS'.view, bleS'.cfg,
      .app (.const c List.nil) (.lit (.natVal k))⟩ = true)
    (hE : frontEndB ⟨bleS'.names, bleS'.view, bleS'.cfg,
      .app (.const c List.nil) (.lit (.natVal k))⟩ = true) :
    ∃ p : FrontProg, p.P = bleS'.P ∧ p.view = bleS'.view ∧ p.cfg = bleS'.cfg ∧ p.lps = [] ∧
      p.e = .app (.const c List.nil) (.lit (.natVal k)) ∧ FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hF, hM⟩ := frontHyp_machineSrc_natFun hc k
  simp only [frontEndB, Bool.and_eq_true] at hE
  obtain ⟨⟨h1, h2⟩, h4⟩ := hE
  refine ⟨p, hP, hv, hcf, hl, he, hF, ?_⟩
  have hat := leanVeirAt_of_travAt p (travMRStatementFNAt_of_frontV hV p hP hv hcf he)
  exact hat hF (by rw [hcf]; rfl) (by rw [hcf]; rfl) hM
    (by rw [hP, hv, hcf]; exact collectMHyp_iff.1 h1) (by rw [hP]; exact casesShapeOK_of_B h2)
    (satSideFR_of_B (by rw [hv, hcf, he]; exact h4))

set_option maxHeartbeats 0 in
/-- The checks of `lean_veir_natFun` at `k1nvOps 2` (kernel evaluation). Counterpart: none. -/
theorem natFun_checks_ops :
    natFunDefB bleS'.P ``k1nvOps = true ∧
      frontChecksVB ⟨bleS'.names, bleS'.view, bleS'.cfg,
        .app (.const ``k1nvOps List.nil) (.lit (.natVal 2))⟩ = true ∧
      frontEndB ⟨bleS'.names, bleS'.view, bleS'.cfg,
        .app (.const ``k1nvOps List.nil) (.lit (.natVal 2))⟩ = true := by
  decide +kernel

/-- **Lean to VeIR at `k1nvOps 2 = Nat.sub (Nat.shiftLeft (Nat.add 2 1) 1) 1`** over the same
declarations, every premise discharged (`lean_veir_natFun`). Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one program. -/
theorem lean_veir_opsN :
    ∃ p : FrontProg, p.P = bleS'.P ∧ p.view = bleS'.view ∧ p.cfg = bleS'.cfg ∧ p.lps = [] ∧
      p.e = .app (.const ``k1nvOps List.nil) (.lit (.natVal 2)) ∧ FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n :=
  lean_veir_natFun natFun_checks_ops.1 natFun_checks_ops.2.1 natFun_checks_ops.2.2

end Middle.ComposeK.Iface10
