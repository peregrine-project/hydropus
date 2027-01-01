import Middle.Feat.Array.LcnfT
import Middle.Feat.UInt.Family

/-!
# The LCNF front for the fixed-width operations

On the LCNF front an operation of `UInt8`, …, `USize` is a constant without LCNF code
(`@[extern]`), which the fragment condition `InFragment` refuses (its builtins are the
twenty `Nat` operations of `builtinNames`). `Middle/Feat/Array/LcnfT.lean` states the LCNF front for
any table of operations on first-order values that satisfies `TableOk` (`checked_correct_T`). This file gives that table for the fixed-width operations, read off the realised
operations `AsmNat.uintOps` of the kernel front, so both fronts use one table:

* `uintTbl`: the operations of `uintOps` (the five types), each as the function `opFV op` on
  first-order values: the arguments are numbers, the result is the `NatRes` of the operation as a
  first-order value (`resFV`, whose λ□ term is the kernel front's `NatRes.toLB`: `resFV_toLB`);
* `tableOk_uintTbl`: `uintTbl` satisfies `TableOk`;
* `checked_correct_uint`: **the LCNF front for programs with fixed-width operations**, with the
  decidable hypotheses of `checkAllT uintTbl`;
* `RealisedL F`, `realisedL`: for a fixed-width family `F` (`Family.lean`), each of its seventeen
  operations is, under its name, an entry of `uintTbl` that computes Lean's operation on the
  numbers `toNat` of the arguments, for every argument; one proof for every width `w ≤ 64`, from
  the family theorems `fam_add`, …; `realisedL_U8`, …, `realisedL_US` are the five types.

Values: a fixed-width value is the first-order number `toNat x`. The realizer's checks (`gFO`,
`gFOVS`) accept numbers up to `AsmNat.smallMax` only (the numbers whose encoding is a primitive
integer), so a run that meets a larger `UInt64` or `USize` value has no typed result and the
theorem says nothing about it (it is stated for the typed run's result).

Reference: CertiRocq's primitive integers (`Uint63`) are one width with operations given by
axioms and specifications; here the operations are the realised table of the kernel front.
-/

set_option linter.unusedSimpArgs false

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF AsmNat LcnfProof.PassB.N
open LcnfProof (Val Prog builtinNames readback)
open LcnfProof.Sim LcnfProof.Sim.Adequacy LcnfProof.Checked
open Middle.MachineFrag Middle.Feat.Array

namespace Middle.Feat.UInt

/-! ## The table -/

/-- The first-order value of a result of a realised operation. -/
def resFV : NatRes → FV
  | .nat n => .nat n
  | .bool b => .ctor boolInd (if b then 1 else 0) List.nil
  | .dec b =>
    FV.ctor decInd 0 (FV.box :: FV.ctor boolInd (if b then 1 else 0) List.nil :: FV.box :: List.nil)

/-- The λ□ term of a result's first-order value is the kernel front's encoding of the result. -/
theorem resFV_toLB : ∀ r : NatRes, (resFV r).toLB = r.toLB
  | .nat _ => rfl
  | .bool _ => rfl
  | .dec _ => rfl

/-- The numbers of a list of first-order values. -/
def natsOf : List FV → Option (List Nat)
  | List.nil => some List.nil
  | .nat n :: xs => (natsOf xs).map (n :: ·)
  | _ :: _ => none

theorem natsOf_map : ∀ xs : List Nat, natsOf (xs.map FV.nat) = some xs
  | List.nil => rfl
  | x :: xs => by simp [natsOf, natsOf_map xs]

/-- The function of a realised operation on first-order values. -/
def opFV (op : NatOp) (xs : List FV) : Option FV :=
  match natsOf xs with
  | some ns => if ns.length = op.ar then some (resFV (op.f ns)) else none
  | none => none

theorem opFV_nats (op : NatOp) (ns : List Nat) (h : ns.length = op.ar) :
    opFV op (ns.map FV.nat) = some (resFV (op.f ns)) := by
  simp [opFV, natsOf_map, h]

/-- **The fixed-width operations as a table of the LCNF front**: the operations of `uintOps`, by
Lean name, arity and `opFV`. -/
def uintTbl : OpTable := uintOps.map fun op => (op.name, op.ar, opFV op)

/-! ## `TableOk` -/

/-- In a list whose keys are distinct, the search by the key of a member finds it. -/
theorem find?_key_of_nodup {α : Type} (k : α → Kername) :
    ∀ {l : List α} {a : α}, (l.map k).Nodup → a ∈ l → l.find? (fun b => k b == k a) = some a
  | List.nil, _, _, h => absurd h List.not_mem_nil
  | b :: l, a, hl, h => by
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : (k b == k a) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact hl.1 (e ▸ List.mem_map_of_mem h)
      rw [List.find?_cons, hne]
      exact find?_key_of_nodup k hl.2 h

/-- The kernel names of the fixed-width operations are distinct. -/
theorem uintOps_kn_nodup : (uintOps.map fun op => toKername op.name).Nodup := by
  have h := natOps_kn_nodup
  rw [natOps, List.map_append, List.map_append] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1

theorem uintTbl_kn_nodup : (uintTbl.map fun e => toKername e.1).Nodup := by
  simpa [uintTbl, List.map_map, Function.comp_def] using uintOps_kn_nodup

/-- No fixed-width operation is a `Nat` builtin of the LCNF front, nor `Nat.succ`. -/
theorem uintTbl_disjoint : (builtinNames.all fun c =>
    (uintTbl.find? fun e => e.1 == c).isNone &&
      (uintTbl.find? fun e => toKername e.1 == toKername c).isNone) = true := by
  decide

/-- **The fixed-width table satisfies `TableOk`.** -/
theorem tableOk_uintTbl : TableOk uintTbl where
  ar_pos := by
    intro e he
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp he
    rcases uintOps_shape hop with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
      exact Nat.succ_pos _
  table := by
    intro e he
    simp only [tblOf]
    rw [find?_key_of_nodup (fun e => toKername e.1) uintTbl_kn_nodup he]
    rfl
  nat := by
    intro c hc
    have h := List.all_eq_true.mp uintTbl_disjoint c hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨h.1, by simp only [tblOf, h.2, Option.map_none]⟩
  succ := by decide

/-- The table finds a fixed-width operation by its kernel name. -/
theorem uintTbl_of_mem {op : NatOp} (h : op ∈ uintOps) :
    tblOf uintTbl (toKername op.name) = some (op.ar, opFV op) :=
  tableOk_uintTbl.table (op.name, op.ar, opFV op) (List.mem_map_of_mem h)

/-! ## The LCNF front -/

/-- **The LCNF front for programs with fixed-width operations, with decidable hypotheses.** If
the checks `checkAllT uintTbl` pass (the checks, with the operations of `uintTbl` admitted
as entries without LCNF code), the run of the typed semantics of `progT … uintTbl` (its builtins:
the fixed-width operations of `uintTbl` and the `Nat` builtins) at clock `fuel` returns the
first-order value `v`, and the translation succeeds, then the λ□ program evaluates to the readback
of `v` under the realizer `RT sig uintTbl` (the functions of `uintTbl`, else `natRealizer`). -/
theorem checked_correct_uint (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat)
    (v : Val) (ns : NSig) (sig : Sig)
    (hchk : checkAllT uintTbl pc comps f ns = true)
    (hTyped : evalDeclT (findConst pc.decls) (progT ns sig uintTbl (findConst pc.decls) comps) fuel f =
      .ok v)
    (hfo : firstOrderB v = true)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalPD (RT sig uintTbl (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) :=
  checked_correct_T pc comps f fuel v ns sig tableOk_uintTbl hchk hTyped hfo hTrans

/-! ## The operations of a family in the table -/

/-- **The table of a type in `uintOps`**: for each operation of `uintOpsAt ty w`, `uintOps` has an
operation of the same name, arity and function (`TableIn` with `uintOps` in place of `natOps`). -/
def TableInU (ty : Name) (w : Nat) : Prop :=
  ∀ op ∈ uintOpsAt ty w, ∃ op' ∈ uintOps, op'.name = op.name ∧ op'.ar = op.ar ∧ op'.f = op.f

theorem tableInU_at {ty : Name} {w : Nat} (h : ∀ op ∈ uintOpsAt ty w, op ∈ uintOps) :
    TableInU ty w := fun op hop => ⟨op, h op hop, rfl, rfl, rfl⟩

theorem tableInU_u8 : TableInU `UInt8 8 :=
  tableInU_at fun _ h => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem tableInU_u16 : TableInU `UInt16 16 :=
  tableInU_at fun _ h => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem tableInU_u32 : TableInU `UInt32 32 :=
  tableInU_at fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

theorem tableInU_of {ty : Name} (h : ∀ op ∈ uintOpsOf ty, op ∈ uintOps) : TableInU ty 64 := by
  intro op hop
  obtain ⟨op', hop', hr⟩ := Forall₂.exists_of_mem (at64_agree ty) hop
  exact ⟨op', h op' hop', hr⟩

theorem tableInU_u64 : TableInU `UInt64 64 :=
  tableInU_of fun _ h => List.mem_append_left _ (List.mem_append_left _ h)

theorem tableInU_us : TableInU `USize 64 :=
  tableInU_of fun _ h => List.mem_append_left _ (List.mem_append_right _ h)

/-- From a family theorem to the LCNF table. -/
theorem lcnf_of {ty : Name} {w : Nat} (hT : TableInU ty w) {s : String} {ar : Nat}
    {xs : List Nat} {r : NatRes}
    (h : ∃ op ∈ uintOpsAt ty w, op.name = .str ty s ∧ op.ar = ar ∧ op.f xs = r)
    (hl : xs.length = ar) :
    ∃ g, tblOf uintTbl (toKername (.str ty s)) = some (ar, g) ∧ g (xs.map FV.nat) = some (resFV r) := by
  obtain ⟨op, hop, hn, ha, hf⟩ := h
  obtain ⟨op', hop', hn', ha', hf'⟩ := hT op hop
  refine ⟨opFV op', ?_, ?_⟩
  · rw [← hn, ← hn', uintTbl_of_mem hop', ha', ha]
  · rw [opFV_nats op' xs (by rw [ha', ha, hl]), hf', hf]

section RealisedL

variable {T : Type} [Add T] [Sub T] [Mul T] [Div T] [Mod T] [AndOp T] [OrOp T] [XorOp T]
  [ShiftLeft T] [ShiftRight T] [Complement T] [Neg T] [LT T] [LE T] [DecidableEq T]
  [∀ x y : T, Decidable (x < y)] [∀ x y : T, Decidable (x ≤ y)]

/-- **The fixed-width operations of a family on the LCNF front**: each of its seventeen operations
is, under its name, an entry of `uintTbl` with its arity, whose function computes Lean's
definition on the numbers `toNat` of the arguments, for all arguments. -/
structure RealisedL (F : UFam T) : Prop where
  ofNat : ∀ n, ∃ g, tblOf uintTbl (toKername (.str F.ty "ofNat")) = some (1, g) ∧
    g (.nat n :: List.nil) = some (.nat (F.toNat (F.ofNat n)))
  toNat : ∀ x, ∃ g, tblOf uintTbl (toKername (.str F.ty "toNat")) = some (1, g) ∧
    g (.nat (F.toNat x) :: List.nil) = some (.nat (F.toNat x))
  add : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "add")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (.nat (F.toNat (x + y)))
  sub : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "sub")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (.nat (F.toNat (x - y)))
  mul : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "mul")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (.nat (F.toNat (x * y)))
  div : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "div")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (.nat (F.toNat (x / y)))
  mod : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "mod")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (.nat (F.toNat (x % y)))
  land : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "land")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (.nat (F.toNat (x &&& y)))
  lor : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "lor")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (.nat (F.toNat (x ||| y)))
  xor : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "xor")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (.nat (F.toNat (x ^^^ y)))
  shiftLeft : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "shiftLeft")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (.nat (F.toNat (x <<< y)))
  shiftRight : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "shiftRight")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (.nat (F.toNat (x >>> y)))
  complement : ∀ x, ∃ g, tblOf uintTbl (toKername (.str F.ty "complement")) = some (1, g) ∧
    g (.nat (F.toNat x) :: List.nil) = some (.nat (F.toNat (~~~x)))
  neg : ∀ x, ∃ g, tblOf uintTbl (toKername (.str F.ty "neg")) = some (1, g) ∧
    g (.nat (F.toNat x) :: List.nil) = some (.nat (F.toNat (-x)))
  decEq : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "decEq")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (resFV (.dec (decide (x = y))))
  decLt : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "decLt")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (resFV (.dec (decide (x < y))))
  decLe : ∀ x y, ∃ g, tblOf uintTbl (toKername (.str F.ty "decLe")) = some (2, g) ∧
    g (.nat (F.toNat x) :: .nat (F.toNat y) :: List.nil) = some (resFV (.dec (decide (x ≤ y))))

/-- **A family's operations are in the LCNF table**, for every width `w ≤ 64` whose table is in
`uintOps`. -/
theorem realisedL (F : UFam T) (hw : F.w ≤ 64) (hT : TableInU F.ty F.w) : RealisedL F :=
  ⟨fun n => lcnf_of hT (fam_ofNat F hw n) rfl, fun x => lcnf_of hT (fam_toNat F hw x) rfl,
   fun x y => lcnf_of hT (fam_add F hw x y) rfl, fun x y => lcnf_of hT (fam_sub F hw x y) rfl,
   fun x y => lcnf_of hT (fam_mul F hw x y) rfl, fun x y => lcnf_of hT (fam_div F hw x y) rfl,
   fun x y => lcnf_of hT (fam_mod F hw x y) rfl, fun x y => lcnf_of hT (fam_land F hw x y) rfl,
   fun x y => lcnf_of hT (fam_lor F hw x y) rfl, fun x y => lcnf_of hT (fam_xor F hw x y) rfl,
   fun x y => lcnf_of hT (fam_shiftLeft F hw x y) rfl,
   fun x y => lcnf_of hT (fam_shiftRight F hw x y) rfl,
   fun x => lcnf_of hT (fam_complement F hw x) rfl, fun x => lcnf_of hT (fam_neg F hw x) rfl,
   fun x y => lcnf_of hT (fam_decEq F hw x y) rfl, fun x y => lcnf_of hT (fam_decLt F hw x y) rfl,
   fun x y => lcnf_of hT (fam_decLe F hw x y) rfl⟩

end RealisedL

/-! ## The five types -/

theorem realisedL_U8 : RealisedL famU8 := realisedL famU8 (by decide) tableInU_u8

theorem realisedL_U16 : RealisedL famU16 := realisedL famU16 (by decide) tableInU_u16

theorem realisedL_U32 : RealisedL famU32 := realisedL famU32 (by decide) tableInU_u32

theorem realisedL_U64 : RealisedL famU64 := realisedL famU64 (by decide) tableInU_u64

/-- `USize` on the target, `System.Platform.numBits = 64`. -/
theorem realisedL_US (hb : System.Platform.numBits = 64) : RealisedL famUS :=
  realisedL famUS famUS_w_le
    (by show TableInU `USize System.Platform.numBits; rw [hb]; exact tableInU_us)

/-! ## The checks per program (census) -/

/-- The named signature of `Bool` and `Decidable`, the results of the fixed-width comparisons. -/
def uNS : NSig :=
  (``Bool.false, boolInd, 0, 0) :: (``Bool.true, boolInd, 1, 0) ::
    (``Decidable.intro, decInd, 0, 3) :: List.nil

/-- The named signature of `Bool` alone. -/
def boolNS : NSig := (``Bool.false, boolInd, 0, 0) :: (``Bool.true, boolInd, 1, 0) :: List.nil

/-- The checks of `checkAllT uintTbl`, by the hypothesis each one establishes. -/
def namedChecksU (ns : NSig) (lbl : String) (pc : PureCtx) (comps : List Component) (f : Name) :
    List (String × Bool) :=
  ("hfrag (InFragmentT uintTbl)", checkFragT uintTbl comps) :: ("hE (EnvWf)", checkEnv pc) ::
    ("hC (CompsOk)", checkComps pc comps) :: ("hNP (NoPure)", checkNoPure comps) ::
    ("hbool", checkBool pc) :: ("hdec", checkDec pc) :: ("hlast", checkLast comps f) ::
    ("hnc", checkNc pc f) :: ("hinj", checkInj pc comps) :: ("hblk", checkBlk pc comps) ::
    ("hBR", checkBR pc comps) :: ("hProp", checkProp pc comps) ::
    (s!"hA (NsAgree, {lbl})", nsAgreeB pc comps ns) :: List.nil

/-- The named checks are `checkAllT uintTbl`. -/
theorem checkAllT_of_named {ns : NSig} {lbl : String} {pc : PureCtx} {comps : List Component}
    {f : Name} (h : (namedChecksU ns lbl pc comps f).all (·.2) = true) :
    checkAllT uintTbl pc comps f ns = true := by
  simpa [namedChecksU, checkAllT, Bool.and_assoc] using h

end Middle.Feat.UInt
