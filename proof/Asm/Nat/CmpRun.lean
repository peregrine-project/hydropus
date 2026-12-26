import Asm.Nat.Run

/-!
# The eraser's run on comparisons

A comparison `op a b` (`CmpExp`, `Erase.lean`) of two expressions of the fragment, with `op` a
declaration of type `Nat → Nat → Bool` (`Nat.beq`, `Nat.ble`, `Nat.blt`) that the eraser emits as
a λ□ axiom: the oracle answers `false` when `Bool` is declared as an inductive of type `Type`
(`isErasable_cmp`), and the pure eraser emits `CmpExp.toLB`, declares the operations as axioms, and
the emitted program evaluates under `LBEvalP RNat` to the λ□ value of the result
(`erasePure_cmp_eval`).
-/

open Lean Erasure EraseProof EraseProof.TravFrame

namespace AsmNat

/-- `Nat → Nat → Bool`. -/
def cmpTy : Expr :=
  .forallE `a (.const ``Nat List.nil) (.forallE `b (.const ``Nat List.nil) (.const ``Bool List.nil)
    .default) .default

/-- `Bool` is an inductive of type `Type` without universe parameters. -/
def BoolDecl (decls : List ConstantInfo) : Prop :=
  ∃ iv : InductiveVal, findConst decls ``Bool = some (.inductInfo iv) ∧
    iv.levelParams = [] ∧ iv.type = .sort (.succ .zero)

/-- The expression of a comparison. -/
def CmpExp.toExpr (e : CmpExp) : Lean.Expr := .app (.app (.const e.name List.nil) e.a.toExpr) e.b.toExpr

variable {decls : List ConstantInfo}

theorem inferType_cmp (e : CmpExp) (hop : OpTy decls e.name cmpTy) (f : Nat) (ls : List Local) :
    Pure.inferType ⟨decls⟩ (f + 3) ls List.nil e.toExpr = .ok (.const ``Bool List.nil) := by
  obtain ⟨ci, hf, hl, ht, _⟩ := hop
  simp [CmpExp.toExpr, Pure.inferType, hf, hl, ht, cmpTy, Pure.instLevels, Pure.whnf,
    Expr.instantiate1']
  rfl

/-- **The oracle on comparisons**: not erasable. -/
theorem isErasable_cmp (hB : BoolDecl decls) (e : CmpExp) (hop : OpTy decls e.name cmpTy)
    (f : Nat) (ls : List Local) : Pure.isErasable ⟨decls⟩ (f + 3) ls e.toExpr = .ok false := by
  obtain ⟨iv, hN, hlp, hty⟩ := hB
  have hT := inferType_cmp e hop f ls
  have hA : Pure.isArity ⟨decls⟩ (f + 3) ls (.const ``Bool List.nil) = .ok false := by
    simp [Pure.isArity, hN, Pure.whnf]; rfl
  have hS : Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.const ``Bool List.nil) =
      .ok (.sort (.succ .zero)) := by
    have hlp' : (ConstantInfo.inductInfo iv).levelParams = [] := hlp
    have hty' : (ConstantInfo.inductInfo iv).type = .sort (.succ .zero) := hty
    simp [Pure.inferType, hN, hlp', hty', Pure.instLevels, Pure.instLevel]; rfl
  obtain ⟨ci, hf, _, _, hnt⟩ := hop
  cases ci with
  | thmInfo tv => exact absurd rfl (hnt tv)
  | _ =>
    simp only [CmpExp.toExpr] at hT ⊢
    simp [Pure.isErasable, Erasure.spine, hf, hT, hA, hS, Pure.whnf, Pure.alwaysZero, bind,
      Except.bind, pure, Except.pure]

variable {pc : PureCtx} {tc : TravCtx} {ps : PureState}

/-- **The run of the traversal on a comparison.** -/
theorem run_cmp (hD : OracleDecls pc.decls) (hB : BoolDecl pc.decls)
    (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none) (e : CmpExp)
    (hl : e.a.Lits ∧ e.b.Lits) (hop : OpTy pc.decls e.name cmpTy)
    (hax : e.a.OpsAx pc.decls ∧ e.b.OpsAx pc.decls)
    (hem : OpEmit pc tc.config e.name ∧ e.a.Emit pc tc.config ∧ e.b.Emit pc tc.config)
    (hinl : pc.view.inlineAttr? e.name = none ∧ e.a.NoInline pc.view ∧ e.b.NoInline pc.view)
    (fuel : Nat) (hfu : max e.a.need e.b.need + 4 ≤ fuel) (st : ErasureState) (H : AxSt st) :
    ∃ st', (visitExpr (m := PureM) fuel e.toExpr).runPure st tc pc ps =
      .ok ((e.toLB, st'), ps) ∧ AxSt st' ∧ Mono st st' ∧ (st'.constants[e.name]?).isSome ∧
        e.a.Reg st' ∧ e.b.Reg st' := by
  obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 4 := ⟨fuel - 4, by omega⟩
  have hga : e.a.need ≤ g := by omega
  have hgb : e.b.need ≤ g := by omega
  have hg3 : 3 ≤ g := le_trans (NExp.need_ge _) hga
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
  obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run (ps := ps) hem.1 hinl.1 hfix H g'
  obtain ⟨st₂, h2, H2, m2, r2⟩ := run_nexp (ps := ps) hD hcfg hfix e.a hl.1 hax.1 hem.2.1
    hinl.2.1 (g' + 3) hga st₁ H1
  obtain ⟨st₃, h3, H3, m3, r3⟩ := run_nexp (ps := ps) hD hcfg hfix e.b hl.2 hax.2 hem.2.2
    hinl.2.2 (g' + 3) hgb st₂ H2
  refine ⟨st₃, ?_, H3, (m1.trans m2).trans m3, ?_, NExp.Reg.mono m3 r2, r3⟩
  · have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals e.toExpr = .ok false := by
      rw [oracleFuel_eq]
      exact isErasable_cmp hB e hop _ _
    simp only [CmpExp.toExpr] at he ⊢
    rw [visitExpr_app_step he, visitApp_app2, visitConstApp_op2 hem.1, runPure_bind, h1, hbind,
      visitAppArgs_two, h2, hbind, h3, hbind]
    rfl
  · obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
    rw [m3 _ kn (m2 _ kn hk')]; rfl

/-- **The pure eraser on a comparison**, and the evaluation of the emitted program. -/
theorem erasePure_cmp_eval {view : EnvView} {cfg : ErasureConfig}
    (hD : OracleDecls decls) (hB : BoolDecl decls) (hcfg : cfg.nat = .machine) (e : CmpExp)
    (hf : e.Frag) (hop : OpTy decls e.name cmpTy) (hax : e.a.OpsAx decls ∧ e.b.OpsAx decls)
    (hem : OpEmit ⟨decls, view⟩ cfg e.name ∧ e.a.Emit ⟨decls, view⟩ cfg ∧ e.b.Emit ⟨decls, view⟩ cfg)
    (hinl : view.inlineAttr? e.name = none ∧ e.a.NoInline view ∧ e.b.NoInline view)
    (hfuel : max e.a.need e.b.need + 4 ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.toLB), inl) ∧
      e.Axs lenv ∧ ∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv e.toLB (e.resT e.den) := by
  obtain ⟨st', hrun, H, _, hr, ra, rb⟩ := run_cmp (pc := ⟨decls, view⟩) (tc := { «config» := cfg })
    (ps := {}) hD hB hcfg rfl e ⟨NExp.Frag.lits hf.2.1, NExp.Frag.lits hf.2.2⟩ hop hax hem hinl
    travFuel hfuel {} axSt_empty
  have hax' : e.Axs st'.gdecls := by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp hr
    obtain ⟨rfl, hl⟩ := H.reg _ kn hk
    exact ⟨hl, NExp.Reg.axs H ra, NExp.Reg.axs H rb⟩
  refine ⟨st'.gdecls, st'.inlinings, ?_, hax', fun fl => (e.eval hf hax').toP⟩
  unfold erasePure
  rw [hrun]
  rfl

/-! ## Non-vacuity: `Nat.beq (2 ^ 100 + 1) (2 ^ 100 + 1)` -/

namespace NonVacuity

/-- `Bool` as Lean declares it. -/
def Bool_ind : InductiveVal :=
  { name := ``Bool, levelParams := [], type := .sort (.succ .zero), numParams := 0,
    numIndices := 0, all := [``Bool], ctors := [``Bool.false, ``Bool.true], numNested := 0,
    isRec := false, isUnsafe := false, isReflexive := false }

/-- `DN` with `Nat.beq` as an axiom of type `Nat → Nat → Bool` and `Bool`. -/
def DB : List ConstantInfo :=
  .axiomInfo { name := ``Nat.beq, levelParams := [], type := cmpTy, isUnsafe := false } ::
    DN ++ [.inductInfo Bool_ind]

/-- The view over `DB`. -/
def viewB : EnvView where
  find? := findConst DB
  isExtern _ := false
  inlineAttr? _ := none
  implementedBy? _ := none

/-- `Nat.beq n1 n1`, both sides above the machine-integer range. -/
def c1 : CmpExp := { name := ``Nat.beq, f := fun a b => a == b, dec := false, a := n1, b := n1 }

theorem c1_frag : c1.Frag := ⟨rfl, n1_frag, n1_frag⟩

theorem c1_den : c1.den = true := by decide

theorem oracleDecls_DB : OracleDecls DB := ⟨⟨EraseProof.Test.NVL.Nat_ind, rfl, rfl, rfl⟩⟩

theorem boolDecl_DB : BoolDecl DB := ⟨Bool_ind, rfl, rfl, rfl⟩

theorem n1_opsAx_DB : n1.OpsAx DB :=
  ⟨OpTy.ax rfl rfl rfl, ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩, trivial⟩

theorem n1_emit_DB : n1.Emit ⟨DB, viewB⟩ cfgM :=
  ⟨.inl ⟨_, rfl⟩, ⟨.inl ⟨_, rfl⟩, trivial, trivial⟩, trivial⟩

theorem n1_noInline_B : n1.NoInline viewB := ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩

/-- The erasure of `Nat.beq (2 ^ 100 + 1) (2 ^ 100 + 1)` evaluates to `Bool.true`'s λ□ value. -/
theorem c1_eval : ∃ lenv inl,
    erasePure viewB cfgM DB c1.toExpr = .ok (.untyped lenv (some c1.toLB), inl) ∧
      c1.Axs lenv ∧ ∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv c1.toLB (boolT true) :=
  erasePure_cmp_eval oracleDecls_DB boolDecl_DB rfl c1 c1_frag (OpTy.ax rfl rfl rfl)
    ⟨n1_opsAx_DB, n1_opsAx_DB⟩ ⟨.inl ⟨_, rfl⟩, n1_emit_DB, n1_emit_DB⟩
    ⟨rfl, n1_noInline_B, n1_noInline_B⟩ (by decide)

end NonVacuity

end AsmNat
