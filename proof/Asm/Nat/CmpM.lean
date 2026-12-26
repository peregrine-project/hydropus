import Asm.Nat.DecRun

/-!
# Comparisons and decisions over the fragment with `Nat.succ`

`CmpM`: `op a b` with `a`, `b` in `MExp` (literals, operations, `Nat.succ`, `Nat.zero`) and `op`
of type `Nat → Nat → Bool` or `(a b : Nat) → Decidable P`. The run (`run_cmpM`) keeps the state
invariant `NatInv`; the emitted program evaluates under `LBEvalP RNat` to `boolT` or `decT` of the
value (`erasePure_cmpM_eval`).
-/

open Lean Erasure EraseProof EraseProof.TravFrame

namespace AsmNat

/-- A comparison or decision over `MExp`. -/
structure CmpM where
  name : Name
  f : Nat → Nat → Bool
  dec : Bool
  a : MExp
  b : MExp

namespace CmpM

/-- The Lean expression. -/
def toExpr (e : CmpM) : Lean.Expr := .app (.app (.const e.name List.nil) e.a.toExpr) e.b.toExpr

/-- The `CmpExp` of the eraser's output. -/
def toC (e : CmpM) : CmpExp := { name := e.name, f := e.f, dec := e.dec, a := e.a.toN, b := e.b.toN }

end CmpM

variable {decls : List ConstantInfo}

/-- The oracle on comparisons, for any arguments. -/
theorem isErasable_cmpA (hB : BoolDecl decls) {n : Name} (hop : OpTy decls n cmpTy) (A B : Expr)
    (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 3) ls (.app (.app (.const n List.nil) A) B) = .ok false := by
  obtain ⟨iv, hN, hlp, hty⟩ := hB
  obtain ⟨ci, hf, hl, ht, hnt⟩ := hop
  have hT : Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.app (.app (.const n List.nil) A) B) =
      .ok (.const ``Bool List.nil) := by
    simp [Pure.inferType, hf, hl, ht, cmpTy, Pure.instLevels, Pure.whnf, Expr.instantiate1']
    rfl
  have hA : Pure.isArity ⟨decls⟩ (f + 3) ls (.const ``Bool List.nil) = .ok false := by
    simp [Pure.isArity, hN, Pure.whnf]; rfl
  have hS : Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.const ``Bool List.nil) =
      .ok (.sort (.succ .zero)) := by
    have hlp' : (ConstantInfo.inductInfo iv).levelParams = [] := hlp
    have hty' : (ConstantInfo.inductInfo iv).type = .sort (.succ .zero) := hty
    simp [Pure.inferType, hN, hlp', hty', Pure.instLevels, Pure.instLevel]; rfl
  cases ci with
  | thmInfo tv => exact absurd rfl (hnt tv)
  | _ =>
    simp [Pure.isErasable, Erasure.spine, hf, hT, hA, hS, Pure.whnf, Pure.alwaysZero, bind,
      Except.bind, pure, Except.pure]

/-- The type of the operation: `Nat → Nat → Bool` for a comparison, `(a b : Nat) → Decidable P`
for a decision, with `Bool` or `Decidable` declared. -/
def CmpTy (decls : List ConstantInfo) (e : CmpM) : Prop :=
  (e.dec = false ∧ BoolDecl decls ∧ OpTy decls e.name cmpTy) ∨
    (e.dec = true ∧ DecDecl decls ∧ ∃ P, OpTy decls e.name (decTy P))

theorem CmpTy.erasable {e : CmpM} (h : CmpTy decls e) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ oracleFuel ls e.toExpr = .ok false := by
  rw [oracleFuel_eq]
  rcases h with ⟨_, hB, hop⟩ | ⟨_, hDec, P, hop⟩
  · exact isErasable_cmpA hB hop _ _ _ _
  · exact isErasable_dec hDec hop _ _ _ _

variable {pc : PureCtx} {tc : TravCtx} {ps : PureState}

/-- **The run of the traversal on `CmpM`**, from any state with `NatInv`. -/
theorem run_cmpM (hD : OracleDecls pc.decls) (hN : NatCtorDecls pc)
    (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none)
    (hAdd : OpEmit pc tc.config ``Nat.add ∧ pc.view.inlineAttr? ``Nat.add = none) (e : CmpM)
    (hty : CmpTy pc.decls e) (hl : e.a.toN.Lits ∧ e.b.toN.Lits)
    (hax : e.a.OpsAx pc.decls ∧ e.b.OpsAx pc.decls)
    (hem : (OpEmit pc tc.config e.name ∧ pc.view.inlineAttr? e.name = none ∧
      KFresh (toKername e.name)) ∧ e.a.Emit pc tc.config ∧ e.b.Emit pc tc.config)
    (fuel : Nat) (hfu : max e.a.need e.b.need + 4 ≤ fuel) (st : ErasureState) (H : NatInv st) :
    ∃ st', (visitExpr (m := PureM) fuel e.toExpr).runPure st tc pc ps =
      .ok ((e.toC.toLB, st'), ps) ∧ NatInv st' ∧ MonoP st st' ∧ (st'.constants[e.name]?).isSome ∧
        e.a.toN.Reg st' ∧ e.b.toN.Reg st' := by
  obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 4 := ⟨fuel - 4, by omega⟩
  have hga : e.a.need ≤ g := by omega
  have hgb : e.b.need ≤ g := by omega
  have hg3 : 3 ≤ g := le_trans (MExp.need_ge _) hga
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
  obtain ⟨⟨hE, hinl, hnb⟩, hema, hemb⟩ := hem
  obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run' (ps := ps) hE hinl hnb hfix H g'
  obtain ⟨st₂, h2, H2, m2, r2⟩ := run_mexp (ps := ps) hD hN hcfg hfix hAdd e.a hl.1 hax.1 hema
    (g' + 3) hga st₁ H1
  obtain ⟨st₃, h3, H3, m3, r3⟩ := run_mexp (ps := ps) hD hN hcfg hfix hAdd e.b hl.2 hax.2 hemb
    (g' + 3) hgb st₂ H2
  refine ⟨st₃, ?_, H3, (m1.trans m2).trans m3, ?_, NExp.Reg.mono m3.mono r2, r3⟩
  · have he := hty.erasable tc.locals
    simp only [CmpM.toExpr] at he ⊢
    rw [visitExpr_app_step he, visitApp_app2, visitConstApp_op2 hE, runPure_bind, h1, hbind,
      visitAppArgs_two, h2, hbind, h3, hbind]
    rfl
  · obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
    rw [m3.mono _ kn (m2.mono _ kn hk')]; rfl

/-- **The pure eraser on `CmpM`**, and the evaluation of the emitted program to `boolT` or `decT`
of the value. -/
theorem erasePure_cmpM_eval {view : EnvView} {cfg : ErasureConfig}
    (hD : OracleDecls decls) (hN : NatCtorDecls ⟨decls, view⟩) (hcfg : cfg.nat = .machine)
    (hAdd : OpEmit ⟨decls, view⟩ cfg ``Nat.add ∧ view.inlineAttr? ``Nat.add = none) (e : CmpM)
    (hty : CmpTy decls e) (hf : e.toC.Frag) (hax : e.a.OpsAx decls ∧ e.b.OpsAx decls)
    (hem : (OpEmit ⟨decls, view⟩ cfg e.name ∧ view.inlineAttr? e.name = none ∧
      KFresh (toKername e.name)) ∧ e.a.Emit ⟨decls, view⟩ cfg ∧ e.b.Emit ⟨decls, view⟩ cfg)
    (hfuel : max e.a.need e.b.need + 4 ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.toC.toLB), inl) ∧
      e.toC.Axs lenv ∧
      ∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv e.toC.toLB (e.toC.resT e.toC.den) := by
  obtain ⟨st', hrun, H, _, hr, ra, rb⟩ := run_cmpM (pc := ⟨decls, view⟩) (tc := { «config» := cfg })
    (ps := {}) hD hN hcfg rfl hAdd e hty ⟨NExp.Frag.lits hf.2.1, NExp.Frag.lits hf.2.2⟩ hax hem
    travFuel hfuel {} natInv_empty
  have hax' : e.toC.Axs st'.gdecls := by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp hr
    obtain ⟨rfl, hl⟩ := H.ax.reg _ kn hk
    exact ⟨hl, NExp.Reg.axs H.ax ra, NExp.Reg.axs H.ax rb⟩
  refine ⟨st'.gdecls, st'.inlinings, ?_, hax', fun fl => (e.toC.eval hf hax').toP⟩
  unfold erasePure
  rw [hrun]
  rfl

/-! ## Non-vacuity: `Nat.beq (Nat.succ (2 ^ 100)) (Nat.add (2 ^ 100) 1)` -/

namespace NonVacuity

/-- `Nat.beq (Nat.succ (2 ^ 100)) (Nat.add (2 ^ 100) 1)`. -/
def cm1 : CmpM :=
  { name := ``Nat.beq, f := fun a b => a == b, dec := false,
    a := .succ (.app2 ``Nat.pow Nat.pow (.lit 2) (.lit 100)),
    b := .app2 ``Nat.add Nat.add (.app2 ``Nat.pow Nat.pow (.lit 2) (.lit 100)) (.lit 1) }

theorem cm1_den : cm1.toC.den = true := by decide

theorem natCtorDecls_DB : NatCtorDecls ⟨DB, viewB⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem cm1_eval : ∃ lenv inl,
    erasePure viewB cfgM DB cm1.toExpr = .ok (.untyped lenv (some cm1.toC.toLB), inl) ∧
      cm1.toC.Axs lenv ∧ ∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv cm1.toC.toLB (boolT true) :=
  erasePure_cmpM_eval oracleDecls_DB natCtorDecls_DB rfl ⟨.inl ⟨_, rfl⟩, rfl⟩ cm1
    (.inl ⟨rfl, boolDecl_DB, OpTy.ax rfl rfl rfl⟩)
    ⟨rfl, ⟨rfl, ⟨rfl, frag_lit (by decide), frag_lit (by decide)⟩, frag_lit (by decide)⟩,
      ⟨rfl, ⟨rfl, frag_lit (by decide), frag_lit (by decide)⟩, frag_lit (by decide)⟩⟩
    ⟨⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩,
      ⟨OpTy.ax rfl rfl rfl, ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩, trivial⟩⟩
    ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, trivial, trivial⟩,
      ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, trivial, trivial⟩, trivial⟩⟩
    (by decide)

end NonVacuity

end AsmNat
