import Middle.Feat.Builtin.Table
import LcnfProof.KlSim.CsimpRep
import Middle.KlSim.Builtin

/-!
# The unary-implementation column

the LCNF comparison simulates an LCNF call of a `Nat` builtin `g` by the kernel front's λ□
constant `kn` of `g`, which computes on unary numerals (`numL`). `primsB_soundR` takes, for every
pair `(kn, g)` its check `pk` admits, `PrimRun` (or `PrimRunV` for a `Bool` or `Decidable`
result): the runs of the program's λ□ body of `kn`. Each body has one of five forms, recognised by
the checks: a closed fixpoint (`Nat.add`, `.sub`, `.mul`, `.pow`, `primRunB`), the bodies of
`Nat.div` and `Nat.mod` (`divModRunB`), of `Nat.beq` (`beqRunB`), `Nat.ble` (`bleRunB`) and
`Nat.decEq` (`decEqRunB`).

The column `BuiltinOp.unary` gives each `Nat` entry its form (`UnaryImpl`), `UnaryImpl.runB` the
check that the program's constant is a body of that form. `primRun_of_tbl` proves `PrimRun` /
`PrimRunV` once per entry from the entry's check; `pkT` is the check of a builtin call read off
the table, and `primsB_soundR_tbl` is `primsB_soundR` under `pkT` with the three run hypotheses
discharged. `pkT_eq`: `pkT` is `pkN`, so the table's check admits exactly the programs
that the admits.

What stays per program is the check that the program's environment contains the body (the λ□
constant is part of the program). Counterpart: none (CertiRocq and MetaRocq have no unary
implementation of their primitives).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace Middle.Feat.Nat

/-- The forms of a builtin's unary λ□ body that the kernel front produces and the LCNF comparison recognises
(the checks): a closed fixpoint (`Nat.add`, `.sub`, `.mul`, `.pow`), the bodies of `Nat.div`
and `Nat.mod`, and the bodies of `Nat.beq`, `Nat.ble`, `Nat.decEq`. -/
inductive UnaryImpl where
  | prim
  | divMod
  | beq
  | ble
  | decEq
  deriving DecidableEq, Repr

/-- **The unary-implementation column.** Counterpart: none. -/
def _root_.Middle.Feat.Builtin.BuiltinOp.unary (op : Middle.Feat.Builtin.BuiltinOp) :
    Option UnaryImpl :=
  if op.name == ``Nat.add || op.name == ``Nat.sub || op.name == ``Nat.mul || op.name == ``Nat.pow then
    some .prim
  else if op.name == ``Nat.div || op.name == ``Nat.mod then some .divMod
  else if op.name == ``Nat.beq then some .beq
  else if op.name == ``Nat.ble then some .ble
  else if op.name == ``Nat.decEq then some .decEq
  else none

/-- The table of the builtin checks for the program's environment `LP` and program `Q`. -/
abbrev tabOf (LP : GlobalDeclarations) (Q : LcnfProof.Prog) : LcnfProof.KlSim.Tab :=
  ⟨LP, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf LP, fun _ => none, fun _ _ => none⟩

/-- The check that the program's λ□ constant `kn` is the unary body of the form `u` for `g`. -/
def UnaryImpl.runB (u : UnaryImpl) (LP : GlobalDeclarations) (Q : LcnfProof.Prog) (kn : Kername)
    (g : Lean.Name) : Bool :=
  match u with
  | .prim => Middle.KlSim.primRunB Middle.KlSim.primFuel LP kn g
  | .divMod => Middle.KlSim.divModRunB Middle.KlSim.primFuel LP kn g
  | .beq => Middle.KlSim.beqRunB Middle.KlSim.primFuel LP kn g && Middle.KlSim.boolValB (tabOf LP Q)
  | .ble => Middle.KlSim.bleRunB LP kn g && Middle.KlSim.boolValB (tabOf LP Q)
  | .decEq => Middle.KlSim.decEqRunB Middle.KlSim.primFuel LP kn g && Middle.KlSim.decValB (tabOf LP Q)

/-- **The table's check of a builtin call's λ□ constant**: `kn` is the unary body of an entry
named `g`, of the entry's form. -/
def pkT (LP : GlobalDeclarations) (Q : LcnfProof.Prog) (kn : Kername) (g : Lean.Name) : Bool :=
  Middle.Feat.Builtin.natTblPart.any fun op => op.name == g && match op.unary with
    | some u => u.runB LP Q kn g
    | none => false

/-- An entry's check is one of the LCNF comparison's. -/
theorem pkN_of_runB {u : UnaryImpl} {LP : GlobalDeclarations} {Q : LcnfProof.Prog} {kn : Kername}
    {g : Lean.Name} (h : u.runB LP Q kn g = true) : Middle.KlSim.pkN LP Q kn g = true := by
  unfold Middle.KlSim.pkN
  cases u <;> simp only [UnaryImpl.runB] at h <;> simp [h]

theorem pkN_of_pkT {LP : GlobalDeclarations} {Q : LcnfProof.Prog} {kn : Kername} {g : Lean.Name}
    (h : pkT LP Q kn g = true) : Middle.KlSim.pkN LP Q kn g = true := by
  unfold pkT at h
  obtain ⟨op, -, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨-, h⟩ := h
  split at h
  · exact pkN_of_runB h
  · cases h

/-- **`PrimRun` per entry**: the program's λ□ constant that is the entry's unary body computes
the entry's kernel meaning on unary numerals; for the entries with a `Bool` or `Decidable`
result, `PrimRunV` with the values related. Counterpart: none. -/
theorem primRun_of_tbl {LP : GlobalDeclarations} {Q : LcnfProof.Prog} {kn : Kername}
    {ty : FVarId → Option LcnfProof.Total.RTy} {tyd : Lean.Name → FVarId → Option LcnfProof.Total.RTy} :
    ∀ op ∈ Middle.Feat.Builtin.natTblPart, ∀ u, op.unary = some u → u.runB LP Q kn op.name = true →
      (∀ f, LcnfProof.KlSim.binOp op.name = some f →
        LcnfProof.KlSim.PrimRun LP Middle.AllProg.natIndP' kn f) ∧
      (∀ f, LcnfProof.KlSim.boolOp op.name = some f →
        LcnfProof.KlSim.PrimRunV ⟨LP, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf LP, ty, tyd⟩
          kn fun a b => LcnfProof.boolV (f a b)) ∧
      (∀ f, LcnfProof.KlSim.decOp op.name = some f →
        LcnfProof.KlSim.PrimRunV ⟨LP, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf LP, ty, tyd⟩
          kn fun a b => LcnfProof.decV (f a b)) := by
  intro op _ u _ h
  have hk := pkN_of_runB h
  exact ⟨fun _ hop => Middle.KlSim.pkN_bin hk hop, fun _ hop => Middle.KlSim.pkN_bool hk hop,
    fun _ hop => Middle.KlSim.pkN_dec hk hop⟩

/-- **`primsB_soundR` with its hypotheses discharged by the table**: the builtin entries
that `primsB` admits under the table's check `pkT` are simulated. Counterpart: none. -/
theorem primsB_soundR_tbl {Q : LcnfProof.Prog} {LP : GlobalDeclarations}
    {ty : FVarId → Option LcnfProof.Total.RTy} {tyd : Lean.Name → FVarId → Option LcnfProof.Total.RTy}
    {bs : List LcnfProof.KlSim.BEntry}
    (h : LcnfProof.KlSim.primsB (LcnfProof.KlSim.auxTabR
      ⟨LP, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf LP, ty, tyd⟩) (pkT LP Q) bs = true) :
    ∀ c ∈ bs.map LcnfProof.KlSim.BEntry.call,
      LcnfProof.KlSim.CallOK (LcnfProof.KlSim.auxTabR
        ⟨LP, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf LP, ty, tyd⟩) c.1 c.2.1 c.2.2.1 c.2.2.2 :=
  LcnfProof.KlSim.primsB_soundR (fun _ _ _ hk hop => Middle.KlSim.pkN_bin (pkN_of_pkT hk) hop)
    (fun _ _ _ hk hop => Middle.KlSim.pkN_bool (pkN_of_pkT hk) hop)
    (fun _ _ _ hk hop => Middle.KlSim.pkN_dec (pkN_of_pkT hk) hop) h

/-- An entry named `g` of the form `u` whose check holds passes `pkT`. -/
theorem pkT_of_entry {LP : GlobalDeclarations} {Q : LcnfProof.Prog} {kn : Kername} {g : Lean.Name}
    {u : UnaryImpl} (o : AsmNat.NatOp) (ho : o ∈ AsmNat.natOpsN) (hn : o.name = g)
    (hu : (Middle.Feat.Builtin.ofNatOp .nat o (Middle.Feat.Builtin.emitOf o.name)).unary = some u)
    (h : u.runB LP Q kn g = true) : pkT LP Q kn g = true := by
  unfold pkT
  refine List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨o, ho, rfl⟩, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨hn, ?_⟩
  rw [hu]
  exact h

/-- **The table's check is the LCNF comparison's**: `pkT` and `pkN` agree on every program and pair. -/
theorem pkT_eq (LP : GlobalDeclarations) (Q : LcnfProof.Prog) (kn : Kername) (g : Lean.Name) :
    pkT LP Q kn g = Middle.KlSim.pkN LP Q kn g := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨pkN_of_pkT, fun h => ?_⟩
  have h' := h
  unfold Middle.KlSim.pkN at h'
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
  rcases h' with (((h1 | h1) | ⟨h1, hb⟩) | ⟨h1, hb⟩) | ⟨h1, hb⟩
  · have hp := h1
    unfold Middle.KlSim.primRunB Middle.KlSim.pairB at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨⟨hp, -⟩, -⟩, -⟩ := hp
    have hr : UnaryImpl.prim.runB LP Q kn g = true := h1
    rcases hp with ((⟨rfl, -⟩ | ⟨rfl, -⟩) | ⟨rfl, -⟩) | ⟨rfl, -⟩
    · exact pkT_of_entry AsmNat.opAdd (by simp [AsmNat.natOpsN]) rfl (by decide) hr
    · exact pkT_of_entry AsmNat.opSub (by simp [AsmNat.natOpsN]) rfl (by decide) hr
    · exact pkT_of_entry AsmNat.opMul (by simp [AsmNat.natOpsN]) rfl (by decide) hr
    · exact pkT_of_entry AsmNat.opPow (by simp [AsmNat.natOpsN]) rfl (by decide) hr
  · have hp := h1
    unfold Middle.KlSim.divModRunB at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    have hr : UnaryImpl.divMod.runB LP Q kn g = true := h1
    rcases hp with ⟨-, ⟨⟨rfl, -⟩, -⟩ | ⟨⟨rfl, -⟩, -⟩⟩
    · exact pkT_of_entry AsmNat.opDiv (by simp [AsmNat.natOpsN]) rfl (by decide) hr
    · exact pkT_of_entry AsmNat.opMod (by simp [AsmNat.natOpsN]) rfl (by decide) hr
  · have hr : UnaryImpl.beq.runB LP Q kn g = true := by simp [UnaryImpl.runB, h1, hb]
    rw [Middle.KlSim.beqRunB_g h1] at hr ⊢
    exact pkT_of_entry AsmNat.opBeq (by simp [AsmNat.natOpsN]) rfl (by decide) hr
  · have hr : UnaryImpl.ble.runB LP Q kn g = true := by simp [UnaryImpl.runB, h1, hb]
    rw [Middle.KlSim.bleRunB_g h1] at hr ⊢
    exact pkT_of_entry AsmNat.opBle (by simp [AsmNat.natOpsN]) rfl (by decide) hr
  · have hr : UnaryImpl.decEq.runB LP Q kn g = true := by simp [UnaryImpl.runB, h1, hb]
    rw [Middle.KlSim.decEqRunB_g h1] at hr ⊢
    exact pkT_of_entry AsmNat.opDecEq (by simp [AsmNat.natOpsN]) rfl (by decide) hr

end Middle.Feat.Nat
