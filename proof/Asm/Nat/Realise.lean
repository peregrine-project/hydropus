import Asm.Nat.EvalD

/-!
# Conditions on the λ□ environment for the `Nat` operations

`BoolDecEnv lenv`: the λ□ environment `lenv` declares `Bool` and `Decidable` as the eraser registers
them. The `Nat` comparisons return constructor values of these types.
`IsAx lenv n`: the constant `n` is declared in `lenv` without a body, that is, as an axiom. The file
contains definitions only.
-/

open Lean EraseProof LcnfProof.Sim

namespace AsmNat

/-- Simple types over `Nat`, `Bool` and decisions. -/
inductive STy
  | nat
  | bool
  /-- A decision (`Decidable p`), represented by its `decide`. -/
  | dec
  | arr (A B : STy)

/-- The Lean meaning of a simple type. -/
def STy.den : STy → Type
  | .nat => Nat
  | .bool => Bool
  | .dec => Bool
  | .arr A B => A.den → B.den

section

variable (R : Realizer) (fl : WcbvFlags) (lenv : GlobalDeclarations)

/-- A final value: it evaluates to itself (by determinism, to nothing else). -/
def FinalD (v : LBTerm) : Prop := LBEvalD R fl lenv v v

/-- **Realizability** of simple types. -/
def Realises : (A : STy) → A.den → LBTerm → Prop
  | .nat, n, v => v = enc n
  | .bool, b, v => v = boolT b
  | .dec, b, v => v = decT b
  | .arr A B, f, v => FinalD R fl lenv v ∧ closedn 0 v = true ∧
      ∀ x vx, Realises A x vx → ∃ w, LBEvalD R fl lenv (.app v vx) w ∧ Realises B (f x) w

end

variable {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- Every result of applying a realiser of a function to a realiser of an argument realises the
value. -/
theorem Realises.app_unique {A B : STy} {f : (STy.arr A B).den} {v : LBTerm}
    (hf : Realises R fl lenv (.arr A B) f v) {x : A.den} {vx : LBTerm} (hx : Realises R fl lenv A x vx)
    {w : LBTerm} (hw : LBEvalD R fl lenv (.app v vx) w) : Realises R fl lenv B (f x) w := by
  obtain ⟨w', hw', hr⟩ := hf.2.2 x vx hx
  rw [LBEvalD.deterministic hw hw']
  exact hr

/-- The `Bool` and `Decidable` declarations of the environment, as the eraser registers them:
both constructors of `Bool` exist, `Decidable` has one parameter and its constructor
`Decidable.intro` two fields (Lean v4.36). -/
structure BoolDecEnv (lenv : GlobalDeclarations) : Prop where
  bool : ∀ b : Bool, (lookupCtor lenv boolInd (if b then 1 else 0)).isSome
  dec : ∃ mdecl idecl cdecl, lookupCtor lenv decInd 0 = some (mdecl, idecl, cdecl) ∧
    mdecl.npars = 1 ∧ cdecl.nargs = 2

theorem boolT_final (hb : fl.with_constructor_as_block = false) (henv : BoolDecEnv lenv)
    (b : Bool) : FinalD R fl lenv (boolT b) :=
  .atom (by simp [boolT, lbAtom, hb, henv.bool b])

theorem decT_final (hb : fl.with_constructor_as_block = false) (henv : BoolDecEnv lenv)
    (b : Bool) : FinalD R fl lenv (decT b) := by
  obtain ⟨mdecl, idecl, cdecl, hl, hp, hn⟩ := henv.dec
  have h0 : LBEvalD R fl lenv (.construct decInd 0 []) (mkApps (.construct decInd 0 []) []) :=
    .atom (by simp [lbAtom, hb, hl])
  have h1 := LBEvalD.construct hb hl h0 (by simp [hp, hn]) (.atom (t := .box) rfl)
  have h2 := LBEvalD.construct (args := [.box]) hb hl h1 (by simp [hp, hn])
    (boolT_final hb henv b)
  have h3 := LBEvalD.construct (args := [.box, boolT b]) hb hl h2 (by simp [hp, hn])
    (.atom (t := .box) rfl)
  exact h3

theorem enc_final (n : Nat) : FinalD R fl lenv (enc n) := enc_evalD n

/-- The realisers of the first-order types are final and closed. -/
theorem Realises.final_closed (hb : fl.with_constructor_as_block = false) (henv : BoolDecEnv lenv)
    {A : STy} {x : A.den} {v : LBTerm} (h : Realises R fl lenv A x v) :
    FinalD R fl lenv v ∧ closedn 0 v = true := by
  cases A with
  | nat => cases h; exact ⟨enc_final x, enc_closed0 x⟩
  | bool => cases h; exact ⟨boolT_final hb henv x, by simp [boolT, closedn, closednL]⟩
  | dec => cases h; exact ⟨decT_final hb henv x, by simp [decT, boolT, mkApps, closedn, closednL]⟩
  | arr A B => exact ⟨h.1, h.2.1⟩

/-! ## Axioms of arity one and two -/

/-- A realised axiom of arity `1` realises a unary function on `Nat` if its realizer function
does on encodings. -/
theorem ax1_realises {c : Kername} {g : List LBTerm → Option LBTerm} {B : STy}
    {F : Nat → B.den} (hl : lookupConst lenv c = some ⟨none⟩) (hR : R c = some (1, g))
    (hg : ∀ a, ∃ r, g [enc a] = some r ∧ Realises R fl lenv B (F a) r) :
    Realises R fl lenv (.arr .nat B) F (.const c) := by
  refine ⟨.axConst hl hR (by omega), rfl, fun a va ha => ?_⟩
  cases ha
  obtain ⟨r, hr, hrel⟩ := hg a
  exact ⟨r, .axFull (vs := []) (.axConst hl hR (by omega)) hl hR rfl (enc_evalD a) hr, hrel⟩

/-- A realised axiom of arity `2` realises a binary function on `Nat` if its realizer function
does on encodings. -/
theorem ax2_realises {c : Kername} {g : List LBTerm → Option LBTerm} {B : STy}
    {F : Nat → Nat → B.den} (hl : lookupConst lenv c = some ⟨none⟩) (hR : R c = some (2, g))
    (hg : ∀ a b, ∃ r, g [enc a, enc b] = some r ∧ Realises R fl lenv B (F a b) r) :
    Realises R fl lenv (.arr .nat (.arr .nat B)) F (.const c) := by
  have hc : LBEvalD R fl lenv (.const c) (mkApps (.const c) []) := .axConst hl hR (by omega)
  refine ⟨hc, rfl, fun a va ha => ?_⟩
  cases ha
  have hp : LBEvalD R fl lenv (.app (.const c) (enc a)) (mkApps (.const c) [enc a]) :=
    .axPartial (vs := []) hc hl hR (by simp) (enc_evalD a)
  refine ⟨_, hp, hp, by simp [mkApps, closedn]; exact enc_closed0 a, fun b vb hb => ?_⟩
  cases hb
  obtain ⟨r, hr, hrel⟩ := hg a b
  exact ⟨r, .axFull (vs := [enc a]) hp hl hR rfl (enc_evalD b) hr, hrel⟩

/-! ## The operations -/

section Ops

variable (hb : fl.with_constructor_as_block = false) (henv : BoolDecEnv lenv)

/-- The axiom constant of an operation. -/
def natPrim (n : Name) : LBTerm := .const (toKername n)

/-- The axiom `Nat.<op>` is declared without body in `lenv`. -/
def IsAx (lenv : GlobalDeclarations) (n : Name) : Prop := lookupConst lenv (toKername n) = some ⟨none⟩

theorem natPrim_add_realises (hl : IsAx lenv ``Nat.add) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.add : Nat → Nat → Nat)
      (natPrim ``Nat.add) :=
  ax2_realises hl RNat_add fun a b => ⟨_, opAdd_enc a b, rfl⟩

theorem natPrim_sub_realises (hl : IsAx lenv ``Nat.sub) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.sub : Nat → Nat → Nat)
      (natPrim ``Nat.sub) :=
  ax2_realises hl RNat_sub fun a b => ⟨_, opSub_enc a b, rfl⟩

theorem natPrim_mul_realises (hl : IsAx lenv ``Nat.mul) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.mul : Nat → Nat → Nat)
      (natPrim ``Nat.mul) :=
  ax2_realises hl RNat_mul fun a b => ⟨_, opMul_enc a b, rfl⟩

theorem natPrim_div_realises (hl : IsAx lenv ``Nat.div) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.div : Nat → Nat → Nat)
      (natPrim ``Nat.div) :=
  ax2_realises hl RNat_div fun a b => ⟨_, opDiv_enc a b, rfl⟩

theorem natPrim_mod_realises (hl : IsAx lenv ``Nat.mod) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.mod : Nat → Nat → Nat)
      (natPrim ``Nat.mod) :=
  ax2_realises hl RNat_mod fun a b => ⟨_, opMod_enc a b, rfl⟩

theorem natPrim_pow_realises (hl : IsAx lenv ``Nat.pow) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.pow : Nat → Nat → Nat)
      (natPrim ``Nat.pow) :=
  ax2_realises hl RNat_pow fun a b => ⟨_, opPow_enc a b, rfl⟩

theorem natPrim_gcd_realises (hl : IsAx lenv ``Nat.gcd) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.gcd : Nat → Nat → Nat)
      (natPrim ``Nat.gcd) :=
  ax2_realises hl RNat_gcd fun a b => ⟨_, opGcd_enc a b, rfl⟩

theorem natPrim_land_realises (hl : IsAx lenv ``Nat.land) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.land : Nat → Nat → Nat)
      (natPrim ``Nat.land) :=
  ax2_realises hl RNat_land fun a b => ⟨_, opLand_enc a b, rfl⟩

theorem natPrim_lor_realises (hl : IsAx lenv ``Nat.lor) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.lor : Nat → Nat → Nat)
      (natPrim ``Nat.lor) :=
  ax2_realises hl RNat_lor fun a b => ⟨_, opLor_enc a b, rfl⟩

theorem natPrim_xor_realises (hl : IsAx lenv ``Nat.xor) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.xor : Nat → Nat → Nat)
      (natPrim ``Nat.xor) :=
  ax2_realises hl RNat_xor fun a b => ⟨_, opXor_enc a b, rfl⟩

theorem natPrim_shiftLeft_realises (hl : IsAx lenv ``Nat.shiftLeft) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.shiftLeft : Nat → Nat → Nat)
      (natPrim ``Nat.shiftLeft) :=
  ax2_realises hl RNat_shiftLeft fun a b => ⟨_, opShiftLeft_enc a b, rfl⟩

theorem natPrim_shiftRight_realises (hl : IsAx lenv ``Nat.shiftRight) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .nat)) (Nat.shiftRight : Nat → Nat → Nat)
      (natPrim ``Nat.shiftRight) :=
  ax2_realises hl RNat_shiftRight fun a b => ⟨_, opShiftRight_enc a b, rfl⟩

theorem natPrim_pred_realises (hl : IsAx lenv ``Nat.pred) :
    Realises RNat fl lenv (.arr .nat .nat) (Nat.pred : Nat → Nat) (natPrim ``Nat.pred) :=
  ax1_realises hl RNat_pred fun a => ⟨_, opPred_enc a, by cases a <;> rfl⟩

theorem natPrim_succ_realises (hl : IsAx lenv ``Nat.succ) :
    Realises RNat fl lenv (.arr .nat .nat) (Nat.succ : Nat → Nat) (natPrim ``Nat.succ) :=
  ax1_realises hl RNat_succ fun a => ⟨_, opSucc_enc a, rfl⟩

theorem natPrim_log2_realises (hl : IsAx lenv ``Nat.log2) :
    Realises RNat fl lenv (.arr .nat .nat) (Nat.log2 : Nat → Nat) (natPrim ``Nat.log2) :=
  ax1_realises hl RNat_log2 fun a => ⟨_, opLog2_enc a, rfl⟩

theorem natPrim_beq_realises (hl : IsAx lenv ``Nat.beq) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .bool)) (Nat.beq : Nat → Nat → Bool)
      (natPrim ``Nat.beq) :=
  ax2_realises hl RNat_beq fun a b => ⟨_, opBeq_enc a b, rfl⟩

theorem natPrim_ble_realises (hl : IsAx lenv ``Nat.ble) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .bool)) (Nat.ble : Nat → Nat → Bool)
      (natPrim ``Nat.ble) :=
  ax2_realises hl RNat_ble fun a b => ⟨_, opBle_enc a b, rfl⟩

theorem natPrim_blt_realises (hl : IsAx lenv ``Nat.blt) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .bool)) (Nat.blt : Nat → Nat → Bool)
      (natPrim ``Nat.blt) :=
  ax2_realises hl RNat_blt fun a b => ⟨_, opBlt_enc a b, rfl⟩

/-- `Nat.decEq a b : Decidable (a = b)` is realised by `decT (decide (a = b))`. -/
theorem natPrim_decEq_realises (hl : IsAx lenv ``Nat.decEq) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .dec))
      (fun a b : Nat => @decide (a = b) (Nat.decEq a b)) (natPrim ``Nat.decEq) :=
  ax2_realises hl RNat_decEq fun a b => ⟨_, opDecEq_enc a b, by
    show decT (a == b) = decT (decide (a = b))
    congr 1⟩

/-- `Nat.decLt a b : Decidable (a < b)` is realised by `decT (decide (a < b))`. -/
theorem natPrim_decLt_realises (hl : IsAx lenv ``Nat.decLt) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .dec))
      (fun a b : Nat => @decide (a < b) (Nat.decLt a b)) (natPrim ``Nat.decLt) :=
  ax2_realises hl RNat_decLt fun a b => ⟨_, opDecLt_enc a b, rfl⟩

/-- `Nat.decLe a b : Decidable (a ≤ b)` is realised by `decT (decide (a ≤ b))`. -/
theorem natPrim_decLe_realises (hl : IsAx lenv ``Nat.decLe) :
    Realises RNat fl lenv (.arr .nat (.arr .nat .dec))
      (fun a b : Nat => @decide (a ≤ b) (Nat.decLe a b)) (natPrim ``Nat.decLe) :=
  ax2_realises hl RNat_decLe fun a b => ⟨_, opDecLe_enc a b, rfl⟩

end Ops

end AsmNat
