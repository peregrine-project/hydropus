import Pipeline.Spec.StatementsD

/-!
# Programs whose `Nat.casesOn` spines have λ successor alternatives

The traversal erases the successor branch of `Nat.casesOn n z s` as the erasure of the term
`s (Nat.sub n 1)` (`visitCasesOn`). When the head of `s` is special, as in
`Nat.casesOn n 0 Nat.succ`, the result does not have the form of the rule `ErasesMR.casesNat`, an
erasure of `s` applied to the erasure of `Nat.sub n 1`. The following condition excludes this case.

* `SuccLamOK P e`: in the values of the declarations of `P` and in the main term `e`, every
  `Nat.casesOn` spine with at least four arguments has a λ as its successor alternative
  (`succLamB`; Lean's compiled matchers produce λs).
* `succLamOK_of_B`: the Boolean check `succLamOKB` implies `SuccLamOK`.

Counterpart: none (MetaRocq erases its `tCase` branch-wise, `E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Pipeline.Spec

/-- At an application spine headed by `Nat.casesOn` with at least four arguments, the fourth
argument (the successor alternative) is a λ. -/
def succSpineB (e : Lean.Expr) : Bool :=
  match e.getAppFn with
  | .const n _ =>
    if n == ``Nat.casesOn then
      match (e.getAppArgs[3]? : Option Lean.Expr) with
      | some (Lean.Expr.lam _ _ _ _) => true
      | some _ => false
      | none => true
    else true
  | _ => true

/-- **Every `Nat.casesOn` spine of a term has a λ successor alternative** (every subterm, types
included). Decidable. -/
def succLamB : Lean.Expr → Bool
  | e@(.app f a) => succSpineB e && succLamB f && succLamB a
  | .lam _ t b _ => succLamB t && succLamB b
  | .forallE _ t b _ => succLamB t && succLamB b
  | .letE _ t v b _ => succLamB t && succLamB v && succLamB b
  | .mdata _ e => succLamB e
  | .proj _ _ e => succLamB e
  | .bvar _ => true
  | .fvar _ => true
  | .mvar _ => true
  | .sort _ => true
  | .const _ _ => true
  | .lit _ => true

/-- **The program's `Nat.casesOn` spines have λ successor alternatives**: in
the value of every declaration of the program and in the main term. Reference: none. -/
def SuccLamOK (P : List ConstantInfo) (e : Lean.Expr) : Prop :=
  (∀ ci ∈ P, ∀ v, ci.value? (allowOpaque := true) = some v → succLamB v = true) ∧ succLamB e = true

/-- The check of `SuccLamOK`. -/
def succLamOKB (P : List ConstantInfo) (e : Lean.Expr) : Bool :=
  P.all (fun ci => match ci.value? (allowOpaque := true) with
    | some v => succLamB v
    | none => true) && succLamB e

theorem succLamOK_of_B {P : List ConstantInfo} {e : Lean.Expr} (h : succLamOKB P e = true) :
    SuccLamOK P e := by
  unfold succLamOKB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun ci hci v hv => ?_, h.2⟩
  have := h.1 ci hci
  rw [hv] at this
  exact this

/-- **K1, the erasure, over `erasePureD`, with λ successor alternatives** (the
correction of `erasePureD_erasesMR_statement` after its counterexample): the pinned erasure
statement with the premise `SuccLamOK P e`. Reference: `erase_correct`, its erasure part
(`MR E/ErasureFunctionProperties.v:172`). -/
def erasePureD_erasesMR_statementL : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOKC E B view cfg P →
    cfg.nat = .machine → SuccLamOK P e →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      collectDepsMachine view cfg e = .ok decls → erasePureD view cfg decls e = .ok (p, inl) →
      ∃ lenv tb, p = .untyped lenv (some tb) ∧
        EraseProof.Machine.ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
        EraseProof.Machine.ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧
        LenvClosed lenv ∧ WfLB (lenv, tb) ∧
        EraseProof.Machine.MachineLenv E B (evalEnvOf view cfg decls) lenv

/-- The pinned erasure statement implies the corrected one. -/
theorem erasePureD_erasesMR_statementL_of (h : erasePureD_erasesMR_statement) :
    erasePureD_erasesMR_statementL :=
  fun henv hwf hview hpre hnat _ => h henv hwf hview hpre hnat

/-- **K1, the front form with λ successor alternatives**: `K1_frontM_statement` with
`SuccLamOK p.P p.e` added to the precondition. Reference: `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`). -/
def K1_frontM_statementL : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → SuccLamOK p.P p.e →
    frontM p = .ok q → WfLB q ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval q n

/-- **K1 as a pass with λ successor alternatives** (`k1PassD` with `SuccLamOK` in the
precondition). -/
def k1PassDL (H : K1_frontM_statementL) : PassI LeanMN LBoxN where
  Err := EraseError
  compile := frontM
  pre p := FrontHyp p ∧ p.cfg.nat = .machine ∧ EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ SuccLamOK p.P p.e
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq =>
    (H _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hq).1
  correct := fun {p q n} hp hq hv =>
    ⟨n, (H p q hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hq).2 n hv, rfl⟩

/-! ## Saturated realised operations -/

/-- Every occurrence of a realised operation (`natOpOf`) is applied to at least its arity
(`axAr`), `k` arguments being applied at the current position. -/
def opsSatAux : Nat → Lean.Expr → Bool
  | k, .app f a => opsSatAux (k + 1) f && opsSatAux 0 a
  | k, .const c _ =>
    match LcnfProof.PassB.N.natOpOf (toKername c) with
    | some _ => decide (LcnfProof.PassB.N.axAr (toKername c) ≤ k)
    | none => true
  | k, .mdata _ e => opsSatAux k e
  | _, .lam _ t b _ => opsSatAux 0 t && opsSatAux 0 b
  | _, .forallE _ t b _ => opsSatAux 0 t && opsSatAux 0 b
  | _, .letE _ t v b _ => opsSatAux 0 t && opsSatAux 0 v && opsSatAux 0 b
  | _, .proj _ _ e => opsSatAux 0 e
  | _, .bvar _ => true
  | _, .fvar _ => true
  | _, .mvar _ => true
  | _, .sort _ => true
  | _, .lit _ => true

/-- **The realised operations occur saturated** in the values and the compiled pre-definitions
(`preDef?`, which the eraser reads for recursive definitions) of the collected declarations and in
the main term (the source condition of `WfLB.sat`, `WfLB.satL`; the T6); the
pre-definitions' `Nat.casesOn` spines have λ successor alternatives (`SuccLamOK` reads the
values). Reference: none. -/
def OpsSatOK (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) :
    Prop :=
  (∀ ci ∈ decls, ∀ v, ci.value? (allowOpaque := true) = some v → opsSatAux 0 v = true) ∧
    (∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      opsSatAux 0 pre = true ∧ succLamB pre = true) ∧
    opsSatAux 0 e = true

/-- The check of `OpsSatOK`. -/
def opsSatOKB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) :
    Bool :=
  decls.all (fun ci => match ci.value? (allowOpaque := true) with
    | some v => opsSatAux 0 v
    | none => true) &&
  decls.all (fun ci => match preDef? view cfg ci with
    | some pre => opsSatAux 0 pre && succLamB pre
    | none => true) && opsSatAux 0 e

theorem opsSatOK_of_B {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {e : Lean.Expr} (h : opsSatOKB view cfg decls e = true) : OpsSatOK view cfg decls e := by
  unfold opsSatOKB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨fun ci hci v hv => ?_, fun ci hci pre hp => ?_, h.2⟩
  · have := h.1.1 ci hci
    rw [hv] at this
    exact this
  · have := h.1.2 ci hci
    rw [hp, Bool.and_eq_true] at this
    exact this

/-- `OpsSatOK` of the closure that `collectDepsMachine` computes for a program. -/
def OpsSatF (p : FrontProg) : Prop :=
  ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls → OpsSatOK p.view p.cfg decls p.e

/-- The check of `OpsSatF` on a view, a configuration and a main term. -/
def opsSatFB (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match collectDepsMachine view cfg e with
  | .ok decls => opsSatOKB view cfg decls e
  | .error _ => false

theorem opsSatF_of_B {p : FrontProg} (h : opsSatFB p.view p.cfg p.e = true) : OpsSatF p := by
  intro decls hcd
  unfold opsSatFB at h
  rw [hcd] at h
  exact opsSatOK_of_B h

/-- **K1, the erasure, over `erasePureD`, with λ successor alternatives and saturated realised
operations** (the correction of `erasePureD_erasesMR_statement` after its two
counterexamples, `Iface3.not_erasePureD_erasesMR_statement` and
`Iface3.not_erasePureD_erasesMR_statementL`): `erasePureD_erasesMR_statementL` with the premise
`OpsSatOK view cfg decls e` on the collected declarations. Reference: `erase_correct`, its erasure part
(`MR E/ErasureFunctionProperties.v:172`). -/
def erasePureD_erasesMR_statementLS : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOKC E B view cfg P →
    cfg.nat = .machine → SuccLamOK P e →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      collectDepsMachine view cfg e = .ok decls → OpsSatOK view cfg decls e →
      erasePureD view cfg decls e = .ok (p, inl) →
      ∃ lenv tb, p = .untyped lenv (some tb) ∧
        EraseProof.Machine.ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
        EraseProof.Machine.ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧
        LenvClosed lenv ∧ WfLB (lenv, tb) ∧
        EraseProof.Machine.MachineLenv E B (evalEnvOf view cfg decls) lenv

/-- The statement with λ successor alternatives implies the one with saturated operations. -/
theorem erasePureD_erasesMR_statementLS_of_L (h : erasePureD_erasesMR_statementL) :
    erasePureD_erasesMR_statementLS :=
  fun henv hwf hview hpre hnat hL _ ht hty hcd _ hep => h henv hwf hview hpre hnat hL ht hty hcd hep

/-- **K1, the front form with λ successor alternatives and saturated operations**. Reference:
`erase_correct` (`MR E/ErasureFunctionProperties.v:657`). -/
def K1_frontM_statementLS : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → SuccLamOK p.P p.e →
    OpsSatF p → frontM p = .ok q → WfLB q ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval q n

/-- **K1 as a pass with λ successor alternatives and saturated operations**. -/
def k1PassDLS (H : K1_frontM_statementLS) : PassI LeanMN LBoxN where
  Err := EraseError
  compile := frontM
  pre p := FrontHyp p ∧ p.cfg.nat = .machine ∧ EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ SuccLamOK p.P p.e ∧
    OpsSatF p
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq =>
    (H _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 hq).1
  correct := fun {p q n} hp hq hv =>
    ⟨n, (H p q hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2
      hq).2 n hv, rfl⟩

end Pipeline.Spec
