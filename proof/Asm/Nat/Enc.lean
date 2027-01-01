import LcnfProof.Sim.TargetP
import EraseProof.TargetLift
import Mathlib.Data.Nat.Digits.Defs
import Asm.Nat.ShaNat

/- Not a module, though Mathlib is: the Lake option `allowNonModules` in the lakefile permits this. -/

/-!
# Unbounded `Nat` as λ□ values over `primInt`

## The encoding

`enc n` is the λ□ value of the natural number `n`:

* `n ≤ machineMaxLiteral = 2 ^ 62 - 1`: the 63-bit integer `primInt n`, which is exactly what the
  eraser emits for the literal `n` under `nat := .machine` (`Erasure.visitLiteral`);
* larger `n`: the closed λ-value `λ k. k d₀ d₁ … dₘ` over the base-`2 ^ 63` digits of `n`, least
  significant first (`Nat.digits (2 ^ 63) n`, so the last limb is nonzero: the encoding is
  normalised), each digit a `primInt`.

The decoding `dec` reads a `primInt` as its unsigned value and a limb spine as `Nat.ofDigits
(2 ^ 63)` of its limbs, so the realizer relation of `Nat` is `dec v = some n` (and the canonical
realizer is `enc n`, `dec_enc`); on the limb layer it is `toNat limbs = n` with `toNat =
Nat.ofDigits (2 ^ 63)`, the relation of the mpn kernels' value theorems.

Why a λ over the limbs and not constructor terms of a list inductive: a λ is a λ□ value in every
environment and under every set of flags (`lbAtom`), so `enc n` is a value without a hypothesis that a list type is declared in the
program's environment `lenv`; the eraser registers only the inductives that the program uses, and
a program over `Nat` alone has none. The limbs are still a list of `primInt`s, read off the
application spine (`spine`).

## The realizer

`RNat : Realizer` implements every `Nat` operation that `Erasure.lean` leaves as an axiom under
`extern := .preferAxiom` (the `@[extern]` operations, listed in `natOps`, with `Nat.succ` and
the operations of the fixed-width integer types): each is `NatOp.g op`, which decodes its arguments
with `dec`, applies the Lean function and encodes the result (`enc`, or the λ□ value of a `Bool`
or of a `Decidable` result). `natOp_g_enc` and `RNat_correct` prove that the
function computes the operation on encodings.
-/

open Lean EraseProof LcnfProof.Sim

namespace AsmNat

/-! ## Limbs -/

/-- The limb base `2 ^ 63`. -/
def limbBase : Nat := 2 ^ 63

theorem one_lt_limbBase : 1 < limbBase := by unfold limbBase; decide

/-- The largest number that is its own `primInt`: the bound of the eraser's literals. -/
def smallMax : Nat := Erasure.machineMaxLiteral

theorem smallMax_eq : smallMax = 2 ^ 62 - 1 := rfl

/-- The `primInt` of `n` modulo `2 ^ 63`. -/
def primN (n : Nat) : LBTerm := .prim ⟨.primInt, BitVec.ofNat 63 n⟩

/-- Base-`2 ^ 63` digits with fuel (structural, so that the kernel evaluates it). -/
def limbsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else n % limbBase :: limbsAux fuel (n / limbBase)

/-- The limbs of `n`: base-`2 ^ 63` digits, least significant first, no trailing zero. -/
def limbs (n : Nat) : List Nat := limbsAux n n

theorem limbsAux_eq : ∀ (fuel n : Nat), n ≤ fuel → limbsAux fuel n = Nat.digits limbBase n
  | 0, n, h => by
    obtain rfl : n = 0 := by omega
    simp [limbsAux]
  | fuel + 1, n, h => by
    simp only [limbsAux]
    split
    · rename_i h0; subst h0; simp
    · rename_i h0
      rw [Nat.digits_def' one_lt_limbBase (Nat.pos_of_ne_zero h0)]
      congr 1
      apply limbsAux_eq
      have : n / limbBase < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) one_lt_limbBase
      omega

/-- The limbs are Mathlib's base-`2 ^ 63` digits. -/
theorem limbs_eq_digits (n : Nat) : limbs n = Nat.digits limbBase n :=
  limbsAux_eq n n le_rfl

/-- The number of a list of limbs. -/
def toNat (ds : List Nat) : Nat := Nat.ofDigits limbBase ds

theorem toNat_limbs (n : Nat) : toNat (limbs n) = n := by
  rw [limbs_eq_digits]; exact Nat.ofDigits_digits _ _

theorem limbs_lt {n d : Nat} (h : d ∈ limbs n) : d < limbBase :=
  Nat.digits_lt_base one_lt_limbBase (limbs_eq_digits n ▸ h)

/-- The binder of the limb spine. -/
def limbBinder : BinderName := .named "limbs"

/-- The λ□ value of a list of limbs: `λ k. k d₀ … dₘ`. -/
def limbVal (ds : List Nat) : LBTerm := .lambda limbBinder (mkApps (.bvar 0) (ds.map primN))

/-- **The encoding** of a natural number. -/
def enc (n : Nat) : LBTerm := if n ≤ smallMax then primN n else limbVal (limbs n)

/-! ## Decoding -/

/-- The unsigned value of a `primInt`. -/
def primVal? : LBTerm → Option Nat
  | .prim ⟨.primInt, b⟩ => some b.toNat
  | _ => none

/-- The limbs of an application spine `bvar 0 d₀ … dₘ` of `primInt`s. -/
def spine : LBTerm → Option (List Nat)
  | .bvar 0 => some []
  | .app f a =>
    match spine f, primVal? a with
    | some ds, some d => some (ds ++ [d])
    | _, _ => none
  | _ => none

/-- **The decoding**: a `primInt` is its unsigned value, a limb spine the number of its limbs. -/
def dec : LBTerm → Option Nat
  | .prim ⟨.primInt, b⟩ => some b.toNat
  | .lambda _ body => (spine body).map toNat
  | _ => none

theorem primVal_primN (d : Nat) : primVal? (primN d) = some (d % 2 ^ 63) := by
  simp [primVal?, primN, BitVec.toNat_ofNat]

theorem spine_mkApps (h : LBTerm) (ds : List Nat) (hd : ∀ d ∈ ds, d < limbBase) :
    spine (mkApps h (ds.map primN)) = (spine h).map (· ++ ds) := by
  induction ds generalizing h with
  | nil => cases hs : spine h <;> simp [mkApps, hs]
  | cons d ds ih =>
    simp only [List.map_cons, mkApps]
    rw [ih _ (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    have hd0 : d < 2 ^ 63 := hd d List.mem_cons_self
    cases hs : spine h
    · simp [spine, hs, primVal_primN]
    · simp [spine, hs, primVal_primN]
      simpa using hd0

theorem dec_limbVal (ds : List Nat) (hd : ∀ d ∈ ds, d < limbBase) :
    dec (limbVal ds) = some (toNat ds) := by
  simp [dec, limbVal, spine_mkApps _ _ hd, spine]

/-- `dec` inverts `enc`. -/
theorem dec_enc (n : Nat) : dec (enc n) = some n := by
  unfold enc
  split
  · rename_i h
    have : n < 2 ^ 63 := by rw [smallMax_eq] at h; omega
    simp only [dec, primN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  · rw [dec_limbVal _ (fun _ h => limbs_lt h), toNat_limbs]

theorem enc_injective : Function.Injective enc := fun a b h => by
  have := dec_enc a
  rw [h, dec_enc] at this
  exact (Option.some.inj this).symm

/-- On the numbers that are their own literal, `enc` is the eraser's literal. -/
theorem enc_small {n : Nat} (h : n ≤ Erasure.machineMaxLiteral) : enc n = primN n := by
  simp [enc, smallMax, h]

/-- Above the literal bound, `enc` is the limb spine. -/
theorem enc_large {n : Nat} (h : Erasure.machineMaxLiteral < n) : enc n = limbVal (limbs n) := by
  simp [enc, smallMax, Nat.not_le.mpr h]

/-! ## Closedness and value-ness -/

theorem closedn_mkApps_bvar0 (ds : List Nat) :
    ∀ h : LBTerm, closedn 1 h = true → closedn 1 (mkApps h (ds.map primN)) = true := by
  induction ds with
  | nil => intro h hh; simpa [mkApps] using hh
  | cons d ds ih =>
    intro h hh
    simp only [List.map_cons, mkApps]
    exact ih _ (by simp [closedn, hh, primN])

theorem enc_closed (n : Nat) (k : Nat := 0) : closedn k (enc n) = true := by
  unfold enc
  split
  · simp [primN, closedn]
  · have h1 := closedn_mkApps_bvar0 (limbs n) (.bvar 0) (by simp [closedn])
    simp only [limbVal, closedn]
    exact TargetLift.closedn_mono _ 1 (k + 1) h1 (by omega)

theorem enc_closed0 (n : Nat) : closedn 0 (enc n) = true := enc_closed n 0

theorem enc_hasFVar (x : FVarId) (n : Nat) : hasFVar x (enc n) = false := by
  unfold enc
  split
  · simp [primN, hasFVar]
  · simp only [limbVal, hasFVar]
    suffices ∀ (ds : List Nat) (h : LBTerm), hasFVar x h = false →
        hasFVar x (mkApps h (ds.map primN)) = false from this _ _ (by simp [hasFVar])
    intro ds
    induction ds with
    | nil => intro h hh; simpa [mkApps] using hh
    | cons d ds ih =>
      intro h hh
      exact ih _ (by simp [hasFVar, hh, primN])

section Eval

variable {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- `enc n` evaluates to itself. -/
theorem enc_eval (n : Nat) : LBEvalP R fl lenv (enc n) (enc n) := by
  unfold enc
  split
  · exact .prim
  · exact .atom (by simp [limbVal, lbAtom])

/-- `enc n` evaluates only to itself. -/
theorem enc_eval_inv {n : Nat} {w : LBTerm} (h : LBEvalP R fl lenv (enc n) w) : w = enc n := by
  unfold enc at h ⊢
  by_cases hs : n ≤ smallMax
  · simp only [hs, ↓reduceIte] at h ⊢
    simp only [primN] at h ⊢
    cases h with
    | prim => rfl
    | atom ha => simp [lbAtom] at ha
  · simp only [hs, ↓reduceIte] at h ⊢
    simp only [limbVal] at h ⊢
    cases h with
    | atom _ => rfl

end Eval

/-! ## Booleans and decisions -/

/-- The λ□ inductive of `Bool`, as the eraser registers it. -/
def boolInd : InductiveId := { mutualBlockName := mutualBlockKername [``Bool], idx := 0 }

/-- The λ□ inductive of `Decidable`, as the eraser registers it. -/
def decInd : InductiveId := { mutualBlockName := mutualBlockKername [``Decidable], idx := 0 }

/-- The λ□ value of a `Bool` (`false` is constructor `0`, `true` constructor `1`). -/
def boolT (b : Bool) : LBTerm := .construct boolInd (if b then 1 else 0) []

/-- The λ□ value of a `Decidable` result. In Lean v4.36 `Decidable` is a structure with the
constructor `Decidable.intro` (the parameter `p : Prop`, the field `decide : Bool` and a proof),
which the eraser registers with one parameter and one constructor of two fields: the value is
`Decidable.intro □ b □`. -/
def decT (b : Bool) : LBTerm := mkApps (.construct decInd 0 []) [.box, boolT b, .box]

/-- Results of the `Nat` operations. -/
inductive NatRes
  | nat (n : Nat)
  | bool (b : Bool)
  | dec (b : Bool)

/-- The λ□ value of a result. -/
def NatRes.toLB : NatRes → LBTerm
  | .nat n => enc n
  | .bool b => boolT b
  | .dec b => decT b

/-! ## The operations -/

/-- The kind of a result: a number, a `Bool` or a `Decidable`. -/
inductive ResKind
  | nat
  | bool
  | dec
  deriving DecidableEq

/-- The result is a `Bool`. -/
def ResKind.isBool : ResKind → Bool
  | .bool => true
  | .nat => false
  | .dec => false

/-- The result is a `Decidable`. -/
def ResKind.isDec : ResKind → Bool
  | .dec => true
  | .nat => false
  | .bool => false

/-- The kind of a result. -/
def NatRes.kind : NatRes → ResKind
  | .nat _ => .nat
  | .bool _ => .bool
  | .dec _ => .dec

/-- A `Nat` operation that the eraser emits as an axiom: its name, its arity, the kind of its result
and its meaning. The kind is part of the entry, with the proof (`hk`) that the function returns a
result of that kind on the right number of arguments: the passes read it here. -/
structure NatOp where
  name : Name
  ar : Nat
  k : ResKind
  f : List Nat → NatRes
  hk : ∀ xs : List Nat, xs.length = ar → (f xs).kind = k

/-- **The result of an operation has the kind of the entry**, for every arity. -/
theorem NatOp.kind_cases (op : NatOp) {xs : List Nat} (hl : xs.length = op.ar) :
    (op.k = .nat ∧ ∃ n, op.f xs = .nat n) ∨ (op.k = .bool ∧ ∃ b, op.f xs = .bool b) ∨
      (op.k = .dec ∧ ∃ b, op.f xs = .dec b) := by
  have h := op.hk xs hl
  cases hf : op.f xs with
  | nat n => rw [hf] at h; exact .inl ⟨h.symm, n, rfl⟩
  | bool b => rw [hf] at h; exact .inr (.inl ⟨h.symm, b, rfl⟩)
  | dec b => rw [hf] at h; exact .inr (.inr ⟨h.symm, b, rfl⟩)

/-- The realizer function of an operation: decode the arguments, apply, encode. -/
def NatOp.g (op : NatOp) (vs : List LBTerm) : Option LBTerm :=
  if vs.length = op.ar then (vs.mapM dec).map fun xs => (op.f xs).toLB else none

/-- Binary operations. The kind of the result does not depend on the arguments. -/
def op2 (name : Name) (f : Nat → Nat → NatRes)
    (h : ∀ a b, (f a b).kind = (f 0 0).kind := by intros; first | rfl | (split <;> rfl)) : NatOp :=
  ⟨name, 2, (f 0 0).kind, fun | [a, b] => f a b | _ => .nat 0, fun xs hl =>
    match xs, hl with
    | [a, b], _ => h a b⟩

/-- Unary operations. -/
def op1 (name : Name) (f : Nat → NatRes)
    (h : ∀ a, (f a).kind = (f 0).kind := by intros; first | rfl | (split <;> rfl)) : NatOp :=
  ⟨name, 1, (f 0).kind, fun | [a] => f a | _ => .nat 0, fun xs hl =>
    match xs, hl with
    | [a], _ => h a⟩

/-- Operations of any arity with a number result. -/
def opN (name : Name) (ar : Nat) (f : List Nat → Nat) : NatOp :=
  ⟨name, ar, .nat, fun xs => .nat (f xs), fun _ _ => rfl⟩

def opAdd : NatOp := op2 ``Nat.add fun a b => .nat (a + b)
def opSub : NatOp := op2 ``Nat.sub fun a b => .nat (a - b)
def opMul : NatOp := op2 ``Nat.mul fun a b => .nat (a * b)
def opDiv : NatOp := op2 ``Nat.div fun a b => .nat (a / b)
def opMod : NatOp := op2 ``Nat.mod fun a b => .nat (a % b)
def opPow : NatOp := op2 ``Nat.pow fun a b => .nat (a ^ b)
def opGcd : NatOp := op2 ``Nat.gcd fun a b => .nat (Nat.gcd a b)
def opLand : NatOp := op2 ``Nat.land fun a b => .nat (a &&& b)
def opLor : NatOp := op2 ``Nat.lor fun a b => .nat (a ||| b)
def opXor : NatOp := op2 ``Nat.xor fun a b => .nat (a ^^^ b)
def opShiftLeft : NatOp := op2 ``Nat.shiftLeft fun a b => .nat (a <<< b)
def opShiftRight : NatOp := op2 ``Nat.shiftRight fun a b => .nat (a >>> b)
def opPred : NatOp := op1 ``Nat.pred fun a => .nat (a - 1)
def opSucc : NatOp := op1 ``Nat.succ fun a => .nat (a + 1)
def opLog2 : NatOp := op1 ``Nat.log2 fun a => .nat (Nat.log2 a)
def opBeq : NatOp := op2 ``Nat.beq fun a b => .bool (a == b)
def opBle : NatOp := op2 ``Nat.ble fun a b => .bool (Nat.ble a b)
def opBlt : NatOp := op2 ``Nat.blt fun a b => .bool (Nat.blt a b)
def opDecEq : NatOp := op2 ``Nat.decEq fun a b => .dec (a == b)
def opDecLt : NatOp := op2 ``Nat.decLt fun a b => .dec (decide (a < b))
def opDecLe : NatOp := op2 ``Nat.decLe fun a b => .dec (decide (a ≤ b))

/-- The `Nat` operations. -/
def natOpsN : List NatOp :=
  [opAdd, opSub, opMul, opDiv, opMod, opPow, opGcd, opLand, opLor, opXor, opShiftLeft,
   opShiftRight, opPred, opSucc, opLog2, opBeq, opBle, opBlt, opDecEq, opDecLt, opDecLe]

/-! ## Fixed-width operations

A value of `UInt64` or `USize` is represented in λ□ by the encoding `enc` of its `toNat`, as a
`Nat` is; the width is 64 bits (`USize` at `System.Platform.numBits = 64`, the target). `UInt8`,
`UInt16` and `UInt32` are represented in the same way (`uintOpsAt`). Each
operation reduces its arguments modulo `2 ^ 64` and then computes Lean's operation on the
reduced numbers (`BitVec`'s definitions: wrapping `+ - *`, `x / 0 = 0`, `x % 0 = x`, shift
amounts modulo 64, unsigned comparisons). On encodings of fixed-width values the reduction is the
identity; it makes each operation total. -/

/-- `2 ^ 64`. -/
def w64 : Nat := 2 ^ 64

/-- A binary fixed-width operation with a number result. -/
def opU2 (name : Name) (g : Nat → Nat → Nat) : NatOp :=
  op2 name fun a b => .nat (g (a % w64) (b % w64))

/-- A unary fixed-width operation with a number result. -/
def opU1 (name : Name) (g : Nat → Nat) : NatOp :=
  op1 name fun a => .nat (g (a % w64))

/-- A fixed-width comparison with a `Decidable` result. -/
def opUD (name : Name) (g : Nat → Nat → Bool) : NatOp :=
  op2 name fun a b => .dec (g (a % w64) (b % w64))

/-- The operations of a fixed-width type `ty` (`UInt64`, `USize`), on reduced arguments. -/
def uintOpsOf (ty : Name) : List NatOp :=
  [opU1 (.str ty "ofNat") id,
   opU1 (.str ty "toNat") id,
   opU2 (.str ty "add") fun a b => (a + b) % w64,
   opU2 (.str ty "sub") fun a b => (w64 - b + a) % w64,
   opU2 (.str ty "mul") fun a b => (a * b) % w64,
   opU2 (.str ty "div") fun a b => a / b,
   opU2 (.str ty "mod") fun a b => a % b,
   opU2 (.str ty "land") fun a b => a &&& b,
   opU2 (.str ty "lor") fun a b => a ||| b,
   opU2 (.str ty "xor") fun a b => a ^^^ b,
   opU2 (.str ty "shiftLeft") fun a b => (a <<< (b % 64)) % w64,
   opU2 (.str ty "shiftRight") fun a b => a >>> (b % 64),
   opU1 (.str ty "complement") fun a => w64 - 1 - a,
   opU1 (.str ty "neg") fun a => (w64 - a) % w64,
   opUD (.str ty "decEq") fun a b => a == b,
   opUD (.str ty "decLt") fun a b => decide (a < b),
   opUD (.str ty "decLe") fun a b => decide (a ≤ b)]

/-- The operations of a fixed-width type `ty` of `w ≤ 64` bits (`UInt8`, `UInt16`, `UInt32`),
as operations of the 64-bit forms `opU2`, `opU1`, `opUD`: each reduces its arguments
modulo `2 ^ w` (after their reduction modulo `2 ^ 64`) and computes Lean's operation on the reduced
numbers, shift amounts modulo `w`. On encodings of values of the type the reductions are the
identity. -/
def uintOpsAt (ty : Name) (w : Nat) : List NatOp :=
  [opU1 (.str ty "ofNat") fun a => a % 2 ^ w,
   opU1 (.str ty "toNat") fun a => a % 2 ^ w,
   opU2 (.str ty "add") fun a b => (a % 2 ^ w + b % 2 ^ w) % 2 ^ w,
   opU2 (.str ty "sub") fun a b => (2 ^ w - b % 2 ^ w + a % 2 ^ w) % 2 ^ w,
   opU2 (.str ty "mul") fun a b => a % 2 ^ w * (b % 2 ^ w) % 2 ^ w,
   opU2 (.str ty "div") fun a b => a % 2 ^ w / (b % 2 ^ w),
   opU2 (.str ty "mod") fun a b => a % 2 ^ w % (b % 2 ^ w),
   opU2 (.str ty "land") fun a b => a % 2 ^ w &&& b % 2 ^ w,
   opU2 (.str ty "lor") fun a b => a % 2 ^ w ||| b % 2 ^ w,
   opU2 (.str ty "xor") fun a b => a % 2 ^ w ^^^ b % 2 ^ w,
   opU2 (.str ty "shiftLeft") fun a b => (a % 2 ^ w) <<< (b % 2 ^ w % w) % 2 ^ w,
   opU2 (.str ty "shiftRight") fun a b => (a % 2 ^ w) >>> (b % 2 ^ w % w),
   opU1 (.str ty "complement") fun a => 2 ^ w - 1 - a % 2 ^ w,
   opU1 (.str ty "neg") fun a => (2 ^ w - a % 2 ^ w) % 2 ^ w,
   opUD (.str ty "decEq") fun a b => a % 2 ^ w == b % 2 ^ w,
   opUD (.str ty "decLt") fun a b => decide (a % 2 ^ w < b % 2 ^ w),
   opUD (.str ty "decLe") fun a b => decide (a % 2 ^ w ≤ b % 2 ^ w)]

/-- The operations of `UInt8`, `UInt16` and `UInt32`. -/
def uintOpsS : List NatOp := uintOpsAt `UInt8 8 ++ uintOpsAt `UInt16 16 ++ uintOpsAt `UInt32 32

/-- The fixed-width operations. -/
def uintOps : List NatOp := uintOpsOf `UInt64 ++ uintOpsOf `USize ++ uintOpsS

/-- The fixed-width types, in the order of `uintOps`. -/
def uTys : List Name := [`UInt64, `USize, `UInt8, `UInt16, `UInt32]

/-- The suffixes of the fixed-width operations with a number result. -/
def uNatSfx : List String :=
  ["ofNat", "toNat", "add", "sub", "mul", "div", "mod", "land", "lor", "xor", "shiftLeft",
   "shiftRight", "complement", "neg"]

/-- The suffixes of the fixed-width operations with a `Decidable` result. -/
def uDecSfx : List String := ["decEq", "decLt", "decLe"]

/-- The names of the fixed-width operations with a `Decidable` result. -/
def uDecNames : List Name := uTys.flatMap fun t => uDecSfx.map (Name.str t)

/-- The names of the fixed-width operations with a number result. -/
def uNatNames : List Name := uTys.flatMap fun t => uNatSfx.map (Name.str t)

theorem mem_uNatNames {t : Name} (ht : t ∈ uTys) {s : String} (hs : s ∈ uNatSfx) :
    Name.str t s ∈ uNatNames :=
  List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨s, hs, rfl⟩⟩

theorem mem_uDecNames {t : Name} (ht : t ∈ uTys) {s : String} (hs : s ∈ uDecSfx) :
    Name.str t s ∈ uDecNames :=
  List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨s, hs, rfl⟩⟩

/-- The shape of the fixed-width operations of one type, of `uTys`. -/
def UShape (t : Name) (op : NatOp) : Prop :=
  (∃ s g, op = opU2 (.str t s) g ∧ s ∈ uNatSfx) ∨ (∃ s g, op = opU1 (.str t s) g ∧ s ∈ uNatSfx) ∨
    (∃ s g, op = opUD (.str t s) g ∧ s ∈ uDecSfx)

theorem uintOpsOf_shape (t : Name) {op : NatOp} (h : op ∈ uintOpsOf t) : UShape t op := by
  simp only [uintOpsOf, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
  first
  | exact .inl ⟨_, _, rfl, by simp [uNatSfx]⟩
  | exact .inr (.inl ⟨_, _, rfl, by simp [uNatSfx]⟩)
  | exact .inr (.inr ⟨_, _, rfl, by simp [uDecSfx]⟩)

theorem uintOpsAt_shape (t : Name) (w : Nat) {op : NatOp} (h : op ∈ uintOpsAt t w) :
    UShape t op := by
  simp only [uintOpsAt, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
  first
  | exact .inl ⟨_, _, rfl, by simp [uNatSfx]⟩
  | exact .inr (.inl ⟨_, _, rfl, by simp [uNatSfx]⟩)
  | exact .inr (.inr ⟨_, _, rfl, by simp [uDecSfx]⟩)

/-- The fixed-width operations are those of the five types of `uTys`. -/
theorem uintOps_ty {op : NatOp} (h : op ∈ uintOps) : ∃ t ∈ uTys, UShape t op := by
  simp only [uintOps, uintOpsS, List.mem_append] at h
  rcases h with (h | h) | ((h | h) | h)
  · exact ⟨`UInt64, by simp [uTys], uintOpsOf_shape _ h⟩
  · exact ⟨`USize, by simp [uTys], uintOpsOf_shape _ h⟩
  · exact ⟨`UInt8, by simp [uTys], uintOpsAt_shape _ _ h⟩
  · exact ⟨`UInt16, by simp [uTys], uintOpsAt_shape _ _ h⟩
  · exact ⟨`UInt32, by simp [uTys], uintOpsAt_shape _ _ h⟩

/-- The shapes of the fixed-width operations. -/
theorem uintOps_shape {op : NatOp} (h : op ∈ uintOps) :
    (∃ n g, op = opU2 n g ∧ n ∈ uNatNames) ∨ (∃ n g, op = opU1 n g ∧ n ∈ uNatNames) ∨
      (∃ n g, op = opUD n g ∧ n ∈ uDecNames) := by
  obtain ⟨t, ht, ⟨s, g, rfl, hs⟩ | ⟨s, g, rfl, hs⟩ | ⟨s, g, rfl, hs⟩⟩ := uintOps_ty h
  · exact .inl ⟨_, g, rfl, mem_uNatNames ht hs⟩
  · exact .inr (.inl ⟨_, g, rfl, mem_uNatNames ht hs⟩)
  · exact .inr (.inr ⟨_, g, rfl, mem_uDecNames ht hs⟩)

theorem opU2_ar (n : Name) (g : Nat → Nat → Nat) : (opU2 n g).ar = 2 := rfl
theorem opU1_ar (n : Name) (g : Nat → Nat) : (opU1 n g).ar = 1 := rfl
theorem opUD_ar (n : Name) (g : Nat → Nat → Bool) : (opUD n g).ar = 2 := rfl
theorem opU2_name (n : Name) (g : Nat → Nat → Nat) : (opU2 n g).name = n := rfl
theorem opU1_name (n : Name) (g : Nat → Nat) : (opU1 n g).name = n := rfl
theorem opUD_name (n : Name) (g : Nat → Nat → Bool) : (opUD n g).name = n := rfl

/-- A fixed-width operation with a number result returns a number. -/
theorem opU2_f (n : Name) (g : Nat → Nat → Nat) (xs : List Nat) : ∃ m, (opU2 n g).f xs = .nat m := by
  simp only [opU2, op2]
  split <;> exact ⟨_, rfl⟩

theorem opU1_f (n : Name) (g : Nat → Nat) (xs : List Nat) : ∃ m, (opU1 n g).f xs = .nat m := by
  simp only [opU1, op1]
  split <;> exact ⟨_, rfl⟩

/-- A fixed-width comparison on two arguments returns a `Decidable`. -/
theorem opUD_f (n : Name) (g : Nat → Nat → Bool) {xs : List Nat} (hl : xs.length = 2) :
    ∃ b, (opUD n g).f xs = .dec b := by
  match xs, hl with
  | [_, _], _ => exact ⟨_, rfl⟩

/-! ## Kernels

Functions on numbers whose code is linked, of any arity. An entry is the Lean function (its body is its
meaning; `@[extern]` keeps the eraser from compiling the body) and its `NatOp`. The emitter's entry of the
same name is in `PureVeir.natCalls`. Every argument is borrowed. -/

/-- `(a - b) >>> s`: a kernel with three arguments. -/
@[extern "prim_sub_shift"]
def _root_.Prim.subShift (a b s : Nat) : Nat := (a - b) >>> s

/-- `((a - b) * c + d) >>> s`: a kernel with five arguments. -/
@[extern "prim_sub_mul_add_shift"]
def _root_.Prim.subMulAddShift (a b c d s : Nat) : Nat := ((a - b) * c + d) >>> s

def opSubShift : NatOp :=
  opN ``Prim.subShift 3 fun | [a, b, s] => (a - b) >>> s | _ => 0

def opSubMulAddShift : NatOp :=
  opN ``Prim.subMulAddShift 5 fun | [a, b, c, d, s] => ((a - b) * c + d) >>> s | _ => 0

/-- `Prim.sha256Absorb` of `Asm/Nat/ShaNat.lean`: a kernel on two arrays of words. -/
def opSha256Absorb : NatOp :=
  opN ``Prim.sha256Absorb 2 WordArr.absorbL

/-- The kernels. -/
def natOpsK : List NatOp := [opSubShift, opSubMulAddShift, opSha256Absorb]

/-- A kernel is given by its name, its arity and a function to numbers. -/
theorem natOpsK_shape {op : NatOp} (h : op ∈ natOpsK) : ∃ n ar f, op = opN n ar f := by
  simp only [natOpsK, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨_, _, _, rfl⟩

/-- The operations: those of `Nat`, the fixed-width ones and the kernels. -/
def natOps : List NatOp := natOpsN ++ uintOps ++ natOpsK

theorem natOps_mem {op : NatOp} (h : op ∈ natOps) : op ∈ natOpsN ∨ op ∈ uintOps ∨ op ∈ natOpsK := by
  simpa only [natOps, List.mem_append, or_assoc] using h

/-- Every operation has an argument. -/
theorem natOps_ar_pos : ∀ op ∈ natOps, 0 < op.ar := by decide

/-- The operations of `natOps` have distinct names. -/
theorem natOps_nodup : (natOps.map (·.name)).Nodup := by decide

/-- In a list of operations with distinct names, the search by the name of a member finds it. -/
theorem find?_name_of_nodup : ∀ {l : List NatOp}, (l.map (·.name)).Nodup → ∀ {op : NatOp},
    op ∈ l → l.find? (fun o => o.name == op.name) = some op
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, hl, op, h => by
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : (a.name == op.name) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact hl.1 (e ▸ List.mem_map_of_mem h)
      rw [List.find?_cons, hne]
      exact find?_name_of_nodup hl.2 h

/-- **The realizer of the `Nat` axioms.** -/
def RNat : Realizer := fun c =>
  (natOps.find? fun op => toKername op.name == c).map fun op => (op.ar, op.g)

/-- `mapM dec` inverts `map enc`. -/
theorem mapM_dec_enc (xs : List Nat) : (xs.map enc).mapM dec = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, dec_enc, ih]

/-- **Correctness of the realizer functions**: on encoded arguments of the right number, the
realizer function returns the encoding of the operation's result. -/
theorem natOp_g_enc (op : NatOp) (xs : List Nat) (h : xs.length = op.ar) :
    op.g (xs.map enc) = some ((op.f xs).toLB) := by
  simp only [NatOp.g, List.length_map, h, ↓reduceIte, mapM_dec_enc]
  rfl

/-- **Correctness of the realizer `RNat`**: a constant that it realises is an operation of the table
`natOps`, with the arity of the operation, and its function computes the operation on encodings. -/
theorem RNat_correct {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (h : RNat c = some (ar, g)) :
    ∃ op ∈ natOps, (toKername op.name == c) = true ∧ ar = op.ar ∧ g = op.g ∧
      ∀ xs : List Nat, xs.length = ar → g (xs.map enc) = some ((op.f xs).toLB) := by
  unfold RNat at h
  cases hf : natOps.find? (fun op => toKername op.name == c) with
  | none => rw [hf] at h; cases h
  | some op =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := List.find?_some hf
    exact ⟨op, List.mem_of_find?_eq_some hf, h1, rfl, rfl, fun xs hx => natOp_g_enc op xs hx⟩

/-! ## The realizer at each operation -/

theorem RNat_add : RNat (toKername ``Nat.add) = some (2, opAdd.g) := rfl

theorem opAdd_enc (a b : Nat) : opAdd.g [enc a, enc b] = some (enc (a + b)) :=
  natOp_g_enc opAdd [a, b] rfl

theorem RNat_sub : RNat (toKername ``Nat.sub) = some (2, opSub.g) := rfl

theorem opSub_enc (a b : Nat) : opSub.g [enc a, enc b] = some (enc (a - b)) :=
  natOp_g_enc opSub [a, b] rfl

theorem RNat_mul : RNat (toKername ``Nat.mul) = some (2, opMul.g) := rfl

theorem opMul_enc (a b : Nat) : opMul.g [enc a, enc b] = some (enc (a * b)) :=
  natOp_g_enc opMul [a, b] rfl

theorem RNat_div : RNat (toKername ``Nat.div) = some (2, opDiv.g) := rfl

theorem opDiv_enc (a b : Nat) : opDiv.g [enc a, enc b] = some (enc (a / b)) :=
  natOp_g_enc opDiv [a, b] rfl

theorem RNat_mod : RNat (toKername ``Nat.mod) = some (2, opMod.g) := rfl

theorem opMod_enc (a b : Nat) : opMod.g [enc a, enc b] = some (enc (a % b)) :=
  natOp_g_enc opMod [a, b] rfl

theorem RNat_pow : RNat (toKername ``Nat.pow) = some (2, opPow.g) := rfl

theorem opPow_enc (a b : Nat) : opPow.g [enc a, enc b] = some (enc (a ^ b)) :=
  natOp_g_enc opPow [a, b] rfl

theorem RNat_gcd : RNat (toKername ``Nat.gcd) = some (2, opGcd.g) := rfl

theorem opGcd_enc (a b : Nat) : opGcd.g [enc a, enc b] = some (enc (Nat.gcd a b)) :=
  natOp_g_enc opGcd [a, b] rfl

theorem RNat_land : RNat (toKername ``Nat.land) = some (2, opLand.g) := rfl

theorem opLand_enc (a b : Nat) : opLand.g [enc a, enc b] = some (enc (a &&& b)) :=
  natOp_g_enc opLand [a, b] rfl

theorem RNat_lor : RNat (toKername ``Nat.lor) = some (2, opLor.g) := rfl

theorem opLor_enc (a b : Nat) : opLor.g [enc a, enc b] = some (enc (a ||| b)) :=
  natOp_g_enc opLor [a, b] rfl

theorem RNat_xor : RNat (toKername ``Nat.xor) = some (2, opXor.g) := rfl

theorem opXor_enc (a b : Nat) : opXor.g [enc a, enc b] = some (enc (a ^^^ b)) :=
  natOp_g_enc opXor [a, b] rfl

theorem RNat_shiftLeft : RNat (toKername ``Nat.shiftLeft) = some (2, opShiftLeft.g) := rfl

theorem opShiftLeft_enc (a b : Nat) : opShiftLeft.g [enc a, enc b] = some (enc (a <<< b)) :=
  natOp_g_enc opShiftLeft [a, b] rfl

theorem RNat_shiftRight : RNat (toKername ``Nat.shiftRight) = some (2, opShiftRight.g) := rfl

theorem opShiftRight_enc (a b : Nat) : opShiftRight.g [enc a, enc b] = some (enc (a >>> b)) :=
  natOp_g_enc opShiftRight [a, b] rfl

theorem RNat_pred : RNat (toKername ``Nat.pred) = some (1, opPred.g) := rfl

theorem opPred_enc (a : Nat) : opPred.g [enc a] = some (enc (a - 1)) :=
  natOp_g_enc opPred [a] rfl

theorem RNat_succ : RNat (toKername ``Nat.succ) = some (1, opSucc.g) := rfl

theorem opSucc_enc (a : Nat) : opSucc.g [enc a] = some (enc (a + 1)) :=
  natOp_g_enc opSucc [a] rfl

theorem RNat_log2 : RNat (toKername ``Nat.log2) = some (1, opLog2.g) := rfl

theorem opLog2_enc (a : Nat) : opLog2.g [enc a] = some (enc (Nat.log2 a)) :=
  natOp_g_enc opLog2 [a] rfl

theorem RNat_beq : RNat (toKername ``Nat.beq) = some (2, opBeq.g) := rfl

theorem opBeq_enc (a b : Nat) : opBeq.g [enc a, enc b] = some (boolT (a == b)) :=
  natOp_g_enc opBeq [a, b] rfl

theorem RNat_ble : RNat (toKername ``Nat.ble) = some (2, opBle.g) := rfl

theorem opBle_enc (a b : Nat) : opBle.g [enc a, enc b] = some (boolT (Nat.ble a b)) :=
  natOp_g_enc opBle [a, b] rfl

theorem RNat_blt : RNat (toKername ``Nat.blt) = some (2, opBlt.g) := rfl

theorem opBlt_enc (a b : Nat) : opBlt.g [enc a, enc b] = some (boolT (Nat.blt a b)) :=
  natOp_g_enc opBlt [a, b] rfl

theorem RNat_decEq : RNat (toKername ``Nat.decEq) = some (2, opDecEq.g) := rfl

theorem opDecEq_enc (a b : Nat) : opDecEq.g [enc a, enc b] = some (decT (a == b)) :=
  natOp_g_enc opDecEq [a, b] rfl

theorem RNat_decLt : RNat (toKername ``Nat.decLt) = some (2, opDecLt.g) := rfl

theorem opDecLt_enc (a b : Nat) : opDecLt.g [enc a, enc b] = some (decT (decide (a < b))) :=
  natOp_g_enc opDecLt [a, b] rfl

theorem RNat_decLe : RNat (toKername ``Nat.decLe) = some (2, opDecLe.g) := rfl

theorem opDecLe_enc (a b : Nat) : opDecLe.g [enc a, enc b] = some (decT (decide (a ≤ b))) :=
  natOp_g_enc opDecLe [a, b] rfl

end AsmNat
