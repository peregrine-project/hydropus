import Asm.Nat.Block
import Asm.Nat.NonVacuity
import EraseProof.Core.Frame

/-!
# The eraser under `nat := .machine`

What the eraser's correctness proof needs at `Nat` under `nat := .machine`, and how far it is
reached.

## Literals

`visitLiteral` under `.machine` emits `primN k = enc k` for `k ≤ machineMaxLiteral`
(`visitLiteral_machine_le`). Above the bound it erases the Lean term `natLimbSplit k =
Nat.add (Nat.shiftLeft (k >>> 62) 62) (k % 2 ^ 62)` (`visitLiteral_machine_gt`);
`BigLit.lean` proves the run and the evaluation to `enc k` for every `k`.

## The existing correctness theorems do not cover `.machine` literals

The theorems over the pure fragment assume `collectDeps view cfg e = .ok decls`; `collectDeps`
reports a Nat literal under `.machine` as outside the pure fragment (`collectDeps_machine_lit`,
kernel run on the first program of `NonVacuity.lean`), and the literal rules of the specification
are those of `.peano` (unary numerals).

## The `.machine` fragment over `Nat`

`NExp`: first-order `Nat` expressions built from literals and the operations of `RNat` with `Nat`
results. `NExp.toExpr` is the Lean expression, `NExp.toLB` the λ□ term that the eraser emits for it
(literal ↦ `primN k`, an operation ↦ the λ□ axiom of its name applied to the translated arguments), `NExp.den` its value.
Proved: `NExp.eval` (the term evaluates under `LBEvalD RNat`, hence `LBEvalP RNat`, to `enc` of
the value, given the operations as axioms of the environment), `NExp.realises` (in `asmModelR ρ
RNat` the term realises the value at `anat`), and for the constants the `Π`-realisation
(`natPrim2_realisesR`, the case `AOpenK` of a constant). Not reached: that the eraser's run on
every expression of the fragment emits `NExp.toLB` (traversal reasoning about `visitApp` and
`visitConst` of `@[extern]` constants under `.machine`); it is the field `run` of
`MachineEraseHyp`, checked by kernel runs on the programs of `NonVacuity.lean` (`machineEraseHyp_e1`,
`machineEraseHyp_e2`). `BigLit.lean` proves the run without this hypothesis (`erasePure_nexpX`,
`erasePure_machine_realisesX`) for declarations in which each operation is an axiom or a definition tagged
`@[extern]` (as Lean's own `Nat.add`, under `extern := .preferAxiom`), not a theorem, of type
`Nat → Nat` or `Nat → Nat → Nat`, without an inline attribute, and for expressions within the
traversal's fuel.
-/

open Lean Erasure EraseProof LcnfProof.Sim
open ZFSet NaturalModel.SetModel NaturalModel.Asm
open NaturalModel.SetModel.Real (RParams)

namespace AsmNat

/-! ## Literals in the traversal -/

section Lit

variable {pc : PureCtx} {st : ErasureState} {tc : TravCtx} {ps : PureState} {fuel k : Nat}

/-- **Below the bound** the eraser's literal under `nat := .machine` is `enc k`. -/
theorem visitLiteral_machine_le (hcfg : tc.config.nat = .machine)
    (hk : k ≤ machineMaxLiteral) :
    (visitLiteral (m := PureM) (fuel + 1) (.natVal k)).runPure st tc pc ps =
      .ok ((enc k, st), ps) := by
  rw [visitLiteral, TravFrame.runPure_read_bind, hcfg]
  dsimp only
  simp only [hk, ↓reduceIte]
  rw [enc_small hk]
  rfl

/-- **Above the bound** the eraser continues on the Lean term `natLimbSplit k` (the
run on it is `run_lit` in `BigLit.lean`). -/
theorem visitLiteral_machine_gt (hcfg : tc.config.nat = .machine)
    (hk : machineMaxLiteral < k) :
    (visitLiteral (m := PureM) (fuel + 1) (.natVal k)).runPure st tc pc ps =
      (visitExpr (m := PureM) fuel (natLimbSplit k)).runPure st tc pc ps := by
  rw [visitLiteral, TravFrame.runPure_read_bind, hcfg]
  dsimp only
  simp only [Nat.not_le.mpr hk, ↓reduceIte]

theorem enc_ne_box (k : Nat) : enc k ≠ .box := by
  unfold enc
  split <;> simp [primN, limbVal]

end Lit

open NonVacuity in
/-- Kernel instance: `collectDeps` reports the program `e1` as outside the pure fragment, so the
existing correctness theorems, which assume `collectDeps … = .ok decls`, do not apply to it. -/
theorem collectDeps_machine_lit :
    collectDeps viewN cfgM e1 = .error (.outOfFragment "Nat literal under nat := .machine") := by
  krfl

/-! ## The fragment -/

/-- First-order `Nat` expressions over literals and operations with `Nat` results. -/
inductive NExp
  | lit (k : Nat)
  | app1 (name : Name) (f : Nat → Nat) (a : NExp)
  | app2 (name : Name) (f : Nat → Nat → Nat) (a b : NExp)

namespace NExp

/-- The Lean expression. -/
def toExpr : NExp → Lean.Expr
  | lit k => .lit (.natVal k)
  | app1 n _ a => .app (.const n List.nil) a.toExpr
  | app2 n _ a b => .app (.app (.const n List.nil) a.toExpr) b.toExpr

/-- The λ□ term the eraser emits under `nat := .machine`. -/
def toLB : NExp → LBTerm
  | lit k => primN k
  | app1 n _ a => .app (.const (toKername n)) a.toLB
  | app2 n _ a b => AsmNat.app2 n a.toLB b.toLB

/-- The value. -/
def den : NExp → Nat
  | lit k => k
  | app1 _ f a => f a.den
  | app2 _ f a b => f a.den b.den

/-- In the fragment: literals up to the bound, and each operation is the operation of `RNat`'s
table under its name. -/
def Frag : NExp → Prop
  | lit k => k ≤ machineMaxLiteral
  | app1 n f a => RNat (toKername n) = some (1, (op1 n fun x => .nat (f x)).g) ∧ a.Frag
  | app2 n f a b => RNat (toKername n) = some (2, (op2 n fun x y => .nat (f x y)).g) ∧
      a.Frag ∧ b.Frag

/-- Each operation is a λ□ axiom of `lenv`. -/
def Axs (lenv : GlobalDeclarations) : NExp → Prop
  | lit _ => True
  | app1 n _ a => IsAx lenv n ∧ a.Axs lenv
  | app2 n _ a b => IsAx lenv n ∧ a.Axs lenv ∧ b.Axs lenv

variable {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **Evaluation**: the emitted term evaluates to `enc` of the value. -/
theorem eval : ∀ (e : NExp), e.Frag → e.Axs lenv → LBEvalD RNat fl lenv e.toLB (enc e.den)
  | lit k, hk, _ => by
    simp only [toLB, den]
    rw [← enc_small hk]
    exact enc_evalD k
  | app1 n f a, ⟨hR, ha⟩, ⟨hl, hax⟩ => by
    have hc : LBEvalD RNat fl lenv (LBTerm.const (toKername n)) (mkApps (LBTerm.const (toKername n)) List.nil) :=
      .axConst hl hR (by omega)
    exact .axFull (vs := List.nil) hc hl hR rfl (eval a ha hax)
      (natOp_g_enc (op1 n fun x => .nat (f x)) ([a.den]) rfl)
  | app2 n f a b, ⟨hR, ha, hb⟩, ⟨hl, hax, hbx⟩ =>
    LBEvalD.ax2 hl hR (eval a ha hax) (eval b hb hbx)
      (natOp_g_enc (op2 n fun x y => .nat (f x y)) ([a.den, b.den]) rfl)

/-- The same evaluation in `LBEvalP RNat`, the relation of `LcnfProof.Sim`. -/
theorem evalP (e : NExp) (hf : e.Frag) (ha : e.Axs lenv) :
    LBEvalP RNat fl lenv e.toLB (enc e.den) := (eval e hf ha).toP

/-- **Realisation in `asmModelR ρ RNat`**: the emitted term realises the value at `anat`. -/
theorem realises {ρ : RParams} (e : NExp) (hf : e.Frag) (ha : e.Axs ρ.lenv) :
    CompR.{u} ρ RNat anat (natEl e.den) e.toLB :=
  compR_of (eval e hf ha) (enc_evalD _) (enc_closed0 _) ((anat_rel _ _).mpr rfl)

end NExp

/-! ## Comparisons: operations with `Bool` and decision results -/

/-- A comparison `op a b` of two expressions of the fragment, with a `Bool` result (`Nat.beq`,
`Nat.ble`, `Nat.blt`) or a decision (`Nat.decEq`, `Nat.decLt`, `Nat.decLe`, by its `decide`). -/
structure CmpExp where
  name : Name
  f : Nat → Nat → Bool
  dec : Bool
  a : NExp
  b : NExp

namespace CmpExp

/-- The λ□ result of the comparison: `boolT` or `decT`. -/
def resT (e : CmpExp) (r : Bool) : LBTerm := if e.dec then decT r else boolT r

/-- The emitted term. -/
def toLB (e : CmpExp) : LBTerm := AsmNat.app2 e.name e.a.toLB e.b.toLB

/-- The value. -/
def den (e : CmpExp) : Bool := e.f e.a.den e.b.den

/-- In the fragment: the operation is `RNat`'s operation under its name. -/
def Frag (e : CmpExp) : Prop :=
  RNat (toKername e.name) =
    some (2, (op2 e.name fun x y => if e.dec then .dec (e.f x y) else .bool (e.f x y)).g) ∧
    e.a.Frag ∧ e.b.Frag

/-- The operations are λ□ axioms. -/
def Axs (lenv : GlobalDeclarations) (e : CmpExp) : Prop :=
  IsAx lenv e.name ∧ e.a.Axs lenv ∧ e.b.Axs lenv

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **Evaluation of a comparison** to the λ□ value of its result. -/
theorem eval (e : CmpExp) (hf : e.Frag) (ha : e.Axs lenv) :
    LBEvalD RNat fl lenv e.toLB (e.resT e.den) := by
  obtain ⟨hR, hfa, hfb⟩ := hf
  obtain ⟨hl, haa, hab⟩ := ha
  refine LBEvalD.ax2 hl hR (e.a.eval hfa haa) (e.b.eval hfb hab) ?_
  have := natOp_g_enc (op2 e.name fun x y => if e.dec then .dec (e.f x y) else .bool (e.f x y))
    ([e.a.den, e.b.den]) rfl
  refine this.trans ?_
  unfold resT den
  cases e.dec <;> rfl

/-- The result is a value when `Bool` and `Decidable` are declared as the eraser declares them; the
eraser declares them only for programs that use them, so a comparison alone evaluates to a
constructor term that the emitted environment does not declare. -/
theorem final (e : CmpExp) (hb : fl.with_constructor_as_block = false) (henv : BoolDecEnv lenv)
    (r : Bool) : FinalD RNat fl lenv (e.resT r) := by
  unfold resT
  cases e.dec
  · exact boolT_final hb henv r
  · exact decT_final hb henv r

end CmpExp

/-! ## The constants: `Π`-realisation in `asmModelR` -/

/-- The curried binary function on `ℕ` as an element of the `Π`-code `anat → anat → anat`. -/
noncomputable def fun2El (ρ : RParams) (F : Nat → Nat → Nat) :
    AEl (apiR.{u} ρ RNat anat fun _ => apiR ρ RNat anat fun _ => anat) :=
  (spiEquiv anat.car fun _ => (apiR ρ RNat anat fun _ => anat).car).symm fun x =>
    (spiEquiv anat.car fun _ => anat.car).symm fun y => natEl (F (snatEquiv x) (snatEquiv y))

/-- **A binary operation's axiom realises it** at `anat → anat → anat` in `asmModelR ρ RNat`
(the constant case, `AOpenK`, for the `Nat` axioms). -/
theorem natPrim2_realisesR {ρ : RParams} {n : Name} {F : Nat → Nat → Nat}
    (hR : RNat (toKername n) = some (2, (op2 n fun x y => .nat (F x y)).g))
    (hl : IsAx ρ.lenv n) :
    (apiR.{u} ρ RNat anat fun _ => apiR ρ RNat anat fun _ => anat).rel (fun2El ρ F)
      (natPrim n) := by
  have hc : EvR ρ RNat (natPrim n) (mkApps (LBTerm.const (toKername n)) List.nil) :=
    .axConst hl hR (by omega)
  refine ⟨⟨hc, fun w hw => LBEvalD.deterministic hw hc⟩, rfl, fun x vx _ _ hx => ?_⟩
  cases hx
  have hp : EvR ρ RNat (.app (natPrim n) (enc (snatEquiv x)))
      (mkApps (LBTerm.const (toKername n)) ([enc (snatEquiv x)])) :=
    .axPartial (vs := List.nil) hc hl hR (by simp) (enc_evalD _)
  refine compR_of hp hp (by simp [mkApps, closedn, enc_closed0]) ?_
  simp only [fun2El]
  refine ⟨⟨hp, fun w hw => LBEvalD.deterministic hw hp⟩, by simp [mkApps, closedn, enc_closed0], fun y vy _ _ hy => ?_⟩
  cases hy
  have hf : EvR ρ RNat (.app (mkApps (LBTerm.const (toKername n)) ([enc (snatEquiv x)]))
      (enc (snatEquiv y))) (enc (F (snatEquiv x) (snatEquiv y))) :=
    .axFull (vs := ([enc (snatEquiv x)])) hp hl hR rfl (enc_evalD _)
      (natOp_g_enc (op2 n fun x y => .nat (F x y)) ([snatEquiv x, snatEquiv y]) rfl)
  refine compR_of hf (enc_evalD _) (enc_closed0 _) ?_
  show _ = enc (snatEquiv _)
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-! ## The open step: the eraser's run on the fragment -/

/-- The operations of an expression are `@[extern]` declarations of the view. -/
def NExp.InView (view : EnvView) : NExp → Prop
  | .lit _ => True
  | .app1 n _ a => view.isExtern n = true ∧ (view.find? n).isSome ∧ a.InView view
  | .app2 n _ a b => view.isExtern n = true ∧ (view.find? n).isSome ∧ a.InView view ∧ b.InView view

/-- **The step of the eraser's correctness proof under `nat := .machine` that is not reached**:
on every expression of the fragment whose operations the view declares `@[extern]`, the pure
eraser's run emits `NExp.toLB` and declares the operations as λ□ axioms. Reason: this is a
statement about the traversal (`visitApp`, `visitConst`, `visitMutual`'s `@[extern]` branch,
`addAxiom`, and the erasability oracle on the arguments), whose lemmas (`EraseProof.Core`) are
proved for the paths of `nat := .peano` with `collectDeps` succeeding; kernel runs check it on the
programs `n1` and `n2` (`machineEraseHyp_e1`, `machineEraseHyp_e2`). -/
structure MachineEraseHyp (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) :
    Prop where
  run : ∀ e : NExp, e.Frag → e.InView view → ∃ lenv inl,
    erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.toLB), inl) ∧ e.Axs lenv

/-- **The eraser side under `nat := .machine`**, from the open step: the program emitted for an
expression of the fragment evaluates under `LBEvalP RNat` to `enc` of its value, and realises the
value at `anat` in `asmModelR ρ RNat` for every `ρ` over the emitted environment. -/
theorem erase_machine_realises {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (H : MachineEraseHyp view cfg decls) (e : NExp) (hf : e.Frag) (hv : e.InView view) :
    ∃ lenv inl, erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.toLB), inl) ∧
      (∀ fl, LBEvalP RNat fl lenv e.toLB (enc e.den)) ∧
      ∀ ρ : RParams, ρ.lenv = lenv → CompR.{u} ρ RNat anat (natEl e.den) e.toLB := by
  obtain ⟨lenv, inl, hrun, hax⟩ := H.run e hf hv
  refine ⟨lenv, inl, hrun, fun fl => e.evalP hf hax, fun ρ hρ => ?_⟩
  subst hρ
  exact e.realises hf hax

/-! ## The open step on two programs -/

namespace NonVacuity

/-- `2 ^ 100 + 1` in the fragment. -/
def n1 : NExp := .app2 ``Nat.add Nat.add (.app2 ``Nat.pow Nat.pow (.lit 2) (.lit 100)) (.lit 1)

theorem n1_toExpr : n1.toExpr = e1 := by krfl
theorem n1_toLB : n1.toLB = T1 := rfl
theorem n1_den : n1.den = v1 := rfl
theorem frag_lit {k : Nat} (h : k ≤ machineMaxLiteral) : (NExp.lit k).Frag := h

theorem n1_frag : n1.Frag :=
  ⟨rfl, ⟨rfl, frag_lit (by decide), frag_lit (by decide)⟩, frag_lit (by decide)⟩

/-- The open step holds on `n1`. -/
theorem machineEraseHyp_e1 : ∃ lenv inl,
    erasePure viewN cfgM DN n1.toExpr = .ok (.untyped lenv (some n1.toLB), inl) ∧ n1.Axs lenv :=
  ⟨L1, List.nil, n1_toExpr ▸ hpure1, ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩⟩

/-- The gcd program in the fragment. -/
def n2 : NExp :=
  .app2 ``Nat.gcd Nat.gcd (.app2 ``Nat.mul Nat.mul (.app2 ``Nat.pow Nat.pow (.lit 2) (.lit 100)) (.lit 3))
    (.app2 ``Nat.mul Nat.mul (.app2 ``Nat.pow Nat.pow (.lit 2) (.lit 90)) (.lit 9))

theorem n2_toExpr : n2.toExpr = e2 := by krfl
theorem n2_toLB : n2.toLB = T2 := rfl

theorem machineEraseHyp_e2 : ∃ lenv inl,
    erasePure viewN cfgM DN n2.toExpr = .ok (.untyped lenv (some n2.toLB), inl) ∧ n2.Axs lenv :=
  ⟨L2, List.nil, n2_toExpr ▸ hpure2, ⟨rfl, ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩, ⟨rfl, ⟨rfl, trivial, trivial⟩,
    trivial⟩⟩⟩

/-- The program `n1` through `NExp.realises`, with every hypothesis discharged. -/
theorem e1_realises (ρ : RParams) (hρ : ρ.lenv = L1) :
    CompR.{u} ρ RNat anat (natEl v1) T1 := by
  have := n1.realises (ρ := ρ) n1_frag (by rw [hρ]; exact ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩)
  exact this

end NonVacuity

end AsmNat
