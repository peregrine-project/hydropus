import Middle.InstSpec.Redirect
import EraseProof.Machine.Trav.M.NoLimbsT
import EraseProof.Machine.Iface3.SatSubst
import EraseProof.Machine.NV.Progs
import EraseProof.Machine.Iface4.Assemble
import Middle.ComposeK.EtaOps.Decl

/-!
# `OpsDeclP` of the eraser's output from the dependency relation

`Middle.EtaOps.OpsDeclP` says that every realised operation of a λ□ program (main term and stored
bodies) is an axiom of its environment, declared without body. The pass `etaOps` needs it. This file
proves `OpsDeclP` of the eraser's output from the conjuncts the erasure statements state.

* `opsDecl_of_erasesDepsMR`: a λ□ term related by `ErasesDepsMR` has every realised operation
  declared without body, when the environment satisfies `AxNoBody` (a field of `WfLBN`): every
  constant of such a term is found by `lookupConst` (the rules `const` and `natRec`), and
  `AxNoBody` says that a realised operation found has no body.
* `opsDeclEnv_of_entriesMR`: the same of every stored body under `EntriesMR` (every entry with a
  body is reached by `ErasesDepsMR`); the body of `Nat.rec` (`natRecMachineBody`) mentions
  `Nat.beq` and `Nat.sub`, which the rule `natRec` declares without body.
* `opsDeclP_of_entriesMR`: `OpsDeclP (lenv, tb)` from the two; the main term needs only
  `ErasesDepsMR`, the stored bodies need `EntriesMR`.

Counterpart: MetaRocq's `erases_deps` (`MR E/Extract.v:306`) gives its `declared_constant` of every
constant of an erased term; `OpsDeclP` is that fact for the realised operations, with no body.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N Pipeline Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)
open Middle.EtaOps (opsDecl opsDeclL opsDeclB opsDeclD opsDeclEnv OpsDeclP)

namespace Middle.ComposeK.Iface5

open EraseProof.Machine EraseProof.Machine.Iface4

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

theorem opsDeclL_of_all (lenv : GlobalDeclarations) : ∀ (ts : List LBTerm),
    (∀ t ∈ ts, opsDecl lenv t = true) → opsDeclL lenv ts = true
  | List.nil, _ => rfl
  | t :: ts, h => by
    simp only [Middle.EtaOps.opsDeclL, Bool.and_eq_true]
    exact ⟨h t (List.mem_cons_self ..),
      opsDeclL_of_all lenv ts (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

theorem opsDeclB_of_all (lenv : GlobalDeclarations) : ∀ (bs : List (List BinderName × LBTerm)),
    (∀ br ∈ bs, opsDecl lenv br.2 = true) → opsDeclB lenv bs = true
  | List.nil, _ => rfl
  | (ns, b) :: bs, h => by
    simp only [Middle.EtaOps.opsDeclB, Bool.and_eq_true]
    exact ⟨h (ns, b) (List.mem_cons_self ..),
      opsDeclB_of_all lenv bs (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

theorem opsDeclD_of_all (lenv : GlobalDeclarations) : ∀ (ds : List (@FixDef LBTerm)),
    (∀ d ∈ ds, opsDecl lenv d.body = true) → opsDeclD lenv ds = true
  | List.nil, _ => rfl
  | d :: ds, h => by
    simp only [Middle.EtaOps.opsDeclD, Bool.and_eq_true]
    exact ⟨h d (List.mem_cons_self ..),
      opsDeclD_of_all lenv ds (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

/-- A constant that `lookupConst` finds satisfies `opsDecl` under `AxNoBody`. -/
theorem opsDecl_const_of_lookup (hax : LcnfProof.LBEnv.G0.N.AxNoBody lenv) {kn : Kername}
    {cb : ConstantBody} (hl : lookupConst lenv kn = some cb) : opsDecl lenv (.const kn) = true := by
  simp only [Middle.EtaOps.opsDecl, hl, Option.any_some]
  cases h : natOpOf kn with
  | none => rfl
  | some op =>
    rw [hax kn (by simp [h]) cb hl]
    rfl

/-- **The realised operations of a term related by `ErasesDepsMR` are declared without body**
under `AxNoBody`. Counterpart: MetaRocq's `erases_deps` (`MR E/Extract.v:306`), the
`declared_constant` premise of its constructor `erases_deps_tConst`. -/
theorem opsDecl_of_erasesDepsMR (hax : LcnfProof.LBEnv.G0.N.AxNoBody lenv) {t : LBTerm}
    (h : ErasesDepsMR E B σ lenv t) : opsDecl lenv t = true := by
  induction h with
  | box => rfl
  | bvar => rfl
  | fvar => rfl
  | lambda _ ih => simpa only [Middle.EtaOps.opsDecl] using ih
  | letIn _ _ ih1 ih2 => simp only [Middle.EtaOps.opsDecl, ih1, ih2, Bool.and_self]
  | app _ _ ih1 ih2 => simp only [Middle.EtaOps.opsDecl, ih1, ih2, Bool.and_self]
  | const _ hl _ _ _ _ => exact opsDecl_const_of_lookup hax hl
  | construct _ _ _ ih =>
    simp only [Middle.EtaOps.opsDecl]
    exact opsDeclL_of_all lenv _ ih
  | case _ _ _ _ ih1 ih2 =>
    simp only [Middle.EtaOps.opsDecl, ih1, Bool.true_and]
    exact opsDeclB_of_all lenv _ ih2
  | proj _ _ _ ih => simpa only [Middle.EtaOps.opsDecl] using ih
  | fix _ ih =>
    simp only [Middle.EtaOps.opsDecl]
    exact opsDeclD_of_all lenv _ ih
  | prim => rfl
  | natRec hl _ _ _ _ => exact opsDecl_const_of_lookup hax hl

/-- **The stored body of a constant that `ErasesDepsMR` reaches satisfies `opsDecl`** under
`AxNoBody`: an erased declaration's body is related by `ErasesDepsMR`, and the body of `Nat.rec`
mentions only `Nat.beq` and `Nat.sub`, declared without body. Counterpart: none. -/
theorem opsDecl_body_of_erasesDepsMR_const (hax : LcnfProof.LBEnv.G0.N.AxNoBody lenv)
    {kn : Kername} {cb : ConstantBody} {b : LBTerm} (h : ErasesDepsMR E B σ lenv (.const kn))
    (hl : lookupConst lenv kn = some cb) (hb : cb.cst_body = some b) : opsDecl lenv b = true := by
  cases h with
  | const _ hl' _ hbody _ =>
    rw [hl] at hl'
    cases hl'
    exact opsDecl_of_erasesDepsMR hax (hbody b hb)
  | natRec hl' _ _ h4 h5 =>
    rw [hl] at hl'
    cases hl'
    cases hb
    simp [Erasure.natRecMachineBody, Middle.EtaOps.opsDecl, Middle.EtaOps.opsDeclB,
      Middle.EtaOps.opsDeclD, h4, h5]

/-- **Every stored body satisfies `opsDecl`** under `EntriesMR` and `AxNoBody`. Counterpart:
none. -/
theorem opsDeclEnv_of_entriesMR (hax : LcnfProof.LBEnv.G0.N.AxNoBody lenv)
    (h : EntriesMR E B σ lenv) : opsDeclEnv lenv = true := by
  unfold Middle.EtaOps.opsDeclEnv
  rw [List.all_eq_true]
  intro d hd
  split
  · rename_i cb hcb
    split
    · rename_i b hb
      rcases h d hd cb hcb with hn | ⟨hl, hr⟩
      · rw [hn] at hb; cases hb
      · exact opsDecl_body_of_erasesDepsMR_const hax hr hl hb
    · rfl
  · rfl

/-- **`OpsDeclP` of an erased program** from `ErasesDepsMR` of the main term, `EntriesMR` and
`AxNoBody`. Counterpart: none. -/
theorem opsDeclP_of_entriesMR (hax : LcnfProof.LBEnv.G0.N.AxNoBody lenv) {tb : LBTerm}
    (hd : ErasesDepsMR E B σ lenv tb) (hen : EntriesMR E B σ lenv) : OpsDeclP (lenv, tb) :=
  ⟨opsDeclEnv_of_entriesMR hax hen, opsDecl_of_erasesDepsMR hax hd⟩

/-! ## The erasure statement with `OpsDeclP` in its conclusion -/

/-- **K1, the erasure, without `OpsSatOK`, with the declared realised operations**:
`erasePureD_erasesMR_statementLE` with `OpsDeclP (lenv, tb)` added to the conclusion.
Reference: `erase_correct`, its erasure part (`MR E/ErasureFunctionProperties.v:172`). -/
def erasePureD_erasesMR_statementLED : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOKC E B view cfg P →
    cfg.nat = .machine → SuccLamOK P e →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      collectDepsMachine view cfg e = .ok decls →
      erasePureD view cfg decls e = .ok (p, inl) →
      ∃ lenv tb, p = .untyped lenv (some tb) ∧
        EraseProof.Machine.ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
        EraseProof.Machine.ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧
        LenvClosed lenv ∧ WfLBN (lenv, tb) ∧ OpsDeclP (lenv, tb) ∧
        EraseProof.Machine.MachineLenv E B (evalEnvOf view cfg decls) lenv

/-- `…LED` gives `…LE` (a conjunct dropped). -/
theorem erasePureD_erasesMR_statementLE_of_LED (h : erasePureD_erasesMR_statementLED) :
    erasePureD_erasesMR_statementLE := by
  intro ζ E B P decls lps e view cfg p inl henv hwf hview hpre hnat hL t ht hty hcd hep
  obtain ⟨lenv, tb, hp, her, hd, hlc, hw, -, hm⟩ := h henv hwf hview hpre hnat hL ht hty hcd hep
  exact ⟨lenv, tb, hp, her, hd, hlc, hw, hm⟩

/-- **The main-term half of `OpsDeclP` from `…LE`'s conclusion**: `ErasesDepsMR` of the main
term and `WfLBN.axNoBody`. -/
theorem opsDecl_main_of_LE {σ : EvalEnv} {lenv : GlobalDeclarations} {tb : LBTerm}
    (hd : ErasesDepsMR E B σ lenv tb) (hw : WfLBN (lenv, tb)) : opsDecl lenv tb = true :=
  opsDecl_of_erasesDepsMR hw.axNoBody hd

end Middle.ComposeK.Iface5
