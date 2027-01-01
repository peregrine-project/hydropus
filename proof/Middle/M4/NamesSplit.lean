import Pipeline.Spec.Wf

/-!
# `namesP2` with its program-independent part checked once

`PureVeir.Proof.namesP2 ds` (pure-veir `PureVeir/Proof/KnotPrimClo.lean:396`) checks the symbols
of the translated declarations `ds` against each other, against the 102 builtins of `specPrims`
and against the runtime names, and the builtins against each other. In a `decide +kernel` run of
`WfPure` (through `Pipeline.Spec.wfPure_iff`), `namesP2` takes 16.5 s of the run's 16.6 s, and
the conjuncts on the builtins alone (the `Nodup` of their symbols, 6.3 s, and the pairwise
companion check, 8.4 s) are the same in every run.

* `namesP2C`: the conjuncts that do not mention the declarations; `namesP2C_eq` checks them once;
* `namesP2D ds`: the other conjuncts; `namesP2_eq_D : namesP2 ds = namesP2D ds`;
* `specSyms`: the builtins' symbols as a literal (`specSyms_eq`, checked once); `namesP2E ds`:
  `namesP2D` with the builtins' symbols read from `specSyms` and each declaration's symbol computed
  once; `namesP2D_eq_E`.

Counterpart: none (a restatement of a check for kernel evaluation).
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure E2E.NatW E2E.NatE2E
open Pipeline.Spec

namespace Middle.M4.NamesSplit

/-- The conjuncts of `namesP2` that do not mention the declarations. -/
def namesP2C : Bool :=
  decide ((specPrims.map fun g => mangle (nameStr g)).Nodup) &&
  specPrims.all (fun g => decide (mangle (nameStr g) ≠ "pg_alloc") &&
    decide (mangle (nameStr g) ≠ "pg_apply_1") && decide (mangle (nameStr g) ≠ "pg_unsupported") &&
    decide (mangle (nameStr g) ++ "._clo" ≠ "pg_alloc") &&
    decide (mangle (nameStr g) ++ "._clo" ≠ "pg_apply_1") &&
    specPrims.all (fun g' => decide (mangle (nameStr g') ≠ mangle (nameStr g) ++ "._clo"))) &&
  specPrims.all (fun g => decide (mangle (nameStr g) ∉ rtNames) &&
    decide (mangle (nameStr g) ++ "._clo" ∉ rtNames))

/-- **The program-independent conjuncts hold** (one kernel run). -/
theorem namesP2C_eq : namesP2C = true := by decide +kernel

/-- The conjuncts of `namesP2` that mention the declarations. -/
def namesP2D (ds : List (Decl .impure)) : Bool :=
  namesB2 ds &&
  ds.all (fun d => decide (mangle (nameStr d.name) ≠ "pg_unsupported") &&
    decide (mangle (nameStr d.name) ++ "._clo" ≠ "pg_unsupported")) &&
  specPrims.all (fun g =>
    ds.all fun d => decide (mangle (nameStr d.name) ≠ mangle (nameStr g)) &&
      decide (mangle (nameStr d.name) ++ "._clo" ≠ mangle (nameStr g)) &&
      decide (mangle (nameStr d.name) ≠ mangle (nameStr g) ++ "._clo") &&
      decide (mangle (nameStr d.name) ++ "._clo" ≠ mangle (nameStr g) ++ "._clo")) &&
  ds.all (fun d => decide (mangle (nameStr d.name) ∉ rtNames) &&
    decide (mangle (nameStr d.name) ++ "._clo" ∉ rtNames))

/-- **`namesP2` is its declaration-dependent part**, given `namesP2C_eq`. -/
theorem namesP2_eq_D (ds : List (Decl .impure)) : namesP2 ds = namesP2D ds := by
  have h := namesP2C_eq
  simp only [namesP2C, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  apply Bool.eq_iff_iff.mpr
  simp only [namesP2, namesP2D, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨a, b⟩, -⟩, d⟩, e⟩, -⟩
    exact ⟨⟨⟨a, b⟩, fun g hg => (d g hg).2⟩, e⟩
  · rintro ⟨⟨⟨a, b⟩, d⟩, e⟩
    exact ⟨⟨⟨⟨⟨a, b⟩, h1⟩, fun g hg => ⟨h2 g hg, d g hg⟩⟩, e⟩, h3⟩

/-- `progBN` with `namesP2D` in place of `namesP2`. -/
def progBND (ds : Array (Decl .impure)) (widths : List ((Name × Nat) × Nat)) : Bool :=
  wcheck ds && InFragment (rtOfP (wrapDs ds) widths) (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) &&
    srcProgB (wrapDs ds) && namesP2D (wrapDs ds) && arB (wrapDs ds) && sigBP (wrapDs ds)

theorem progBN_eq_D (ds : Array (Decl .impure)) (widths : List ((Name × Nat) × Nat)) :
    progBN ds widths = progBND ds widths := by
  simp only [progBN, progBND, namesP2_eq_D]

/-- **`wfPure_iff` with the program-independent names check done once.** -/
theorem wfPure_iff_D (ds : Array (Decl .impure)) :
    WfPure ds ↔ progBND ds (EmitRelN.widthsN ds) = true := by
  rw [← progBN_eq_D]
  exact wfPure_iff ds

/-! ## The builtins' symbols as a literal -/

/-- The symbols of the builtins of `specPrims` (`mangle (nameStr g)`), printed by `repr`. -/
def specSyms : List String :=
  ["Nat.decEq", "Nat.beq", "Nat.decLt", "Nat.blt", "Nat.decLe", "Nat.ble", "Nat.add", "Nat.sub", "Nat.mul", "Nat.div",
   "Nat.mod", "Nat.shiftRight", "Nat.land", "Nat.lor", "Nat.xor", "UInt8.add", "UInt8.sub", "UInt8.mul", "UInt8.xor",
   "UInt8.div", "UInt8.ofNat", "UInt8.toNat", "UInt16.add", "UInt16.ofNat", "UInt16.toNat", "UInt32.add", "UInt32.ofNat",
   "UInt32.toNat", "UInt32.decLt", "UInt64.add", "UInt64.mul", "UInt64.mod", "UInt64.shiftLeft", "UInt64.decEq",
   "UInt64.ofNat", "UInt64.toNat", "getObjTagNat", "USize.mul", "USize.sub", "USize.ofNat", "USize.toNat", "UInt64.sub",
   "UInt64.div", "UInt64.land", "UInt64.lor", "UInt64.xor", "UInt64.shiftRight", "UInt64.decLt", "UInt64.decLe",
   "UInt64.complement", "UInt64.neg", "USize.add", "USize.div", "USize.mod", "USize.land", "USize.lor", "USize.xor",
   "USize.shiftLeft", "USize.shiftRight", "USize.decEq", "USize.decLt", "USize.decLe", "USize.complement", "USize.neg",
   "UInt8.mod", "UInt8.land", "UInt8.lor", "UInt8.shiftLeft", "UInt8.shiftRight", "UInt8.complement", "UInt8.neg",
   "UInt8.decEq", "UInt8.decLt", "UInt8.decLe", "UInt16.sub", "UInt16.mul", "UInt16.div", "UInt16.xor", "UInt16.mod",
   "UInt16.land", "UInt16.lor", "UInt16.shiftLeft", "UInt16.shiftRight", "UInt16.complement", "UInt16.neg",
   "UInt16.decEq", "UInt16.decLt", "UInt16.decLe", "UInt32.sub", "UInt32.mul", "UInt32.div", "UInt32.xor", "UInt32.mod",
   "UInt32.land", "UInt32.lor", "UInt32.shiftLeft", "UInt32.shiftRight", "UInt32.complement", "UInt32.neg",
   "UInt32.decEq", "UInt32.decLe",
   "Nat.pow", "Nat.shiftLeft", "Nat.gcd", "Nat.log2", "Prim.subShift", "Prim.subMulAddShift",
   "Prim.sha256Absorb"]

/-- **`specSyms` is the list of the builtins' symbols** (one kernel run). -/
theorem specSyms_eq : specPrims.map (fun g => mangle (nameStr g)) = specSyms := by decide +kernel

/-- `namesP2D` with the builtins' symbols from `specSyms`, each declaration's symbol computed once. -/
def namesP2E (ds : List (Decl .impure)) : Bool :=
  namesB2 ds &&
  ds.all (fun d => decide (mangle (nameStr d.name) ≠ "pg_unsupported") &&
    decide (mangle (nameStr d.name) ++ "._clo" ≠ "pg_unsupported")) &&
  ds.all (fun d => (fun m => specSyms.all fun s => decide (m ≠ s) && decide (m ++ "._clo" ≠ s) &&
      decide (m ≠ s ++ "._clo") && decide (m ++ "._clo" ≠ s ++ "._clo"))
    (mangle (nameStr d.name))) &&
  ds.all (fun d => decide (mangle (nameStr d.name) ∉ rtNames) &&
    decide (mangle (nameStr d.name) ++ "._clo" ∉ rtNames))

theorem namesP2D_eq_E (ds : List (Decl .impure)) : namesP2D ds = namesP2E ds := by
  apply Bool.eq_iff_iff.mpr
  simp only [namesP2D, namesP2E, Bool.and_eq_true, List.all_eq_true, ← specSyms_eq, List.mem_map]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, e⟩
    refine ⟨⟨⟨a, b⟩, fun d hd s hs => ?_⟩, e⟩
    obtain ⟨g, hg, rfl⟩ := hs
    exact c g hg d hd
  · rintro ⟨⟨⟨a, b⟩, c⟩, e⟩
    exact ⟨⟨⟨a, b⟩, fun g hg d hd => c d hd _ ⟨g, hg, rfl⟩⟩, e⟩

/-- `progBN` with `namesP2E` in place of `namesP2`. -/
def progBNE (ds : Array (Decl .impure)) (widths : List ((Name × Nat) × Nat)) : Bool :=
  wcheck ds && InFragment (rtOfP (wrapDs ds) widths) (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) &&
    srcProgB (wrapDs ds) && namesP2E (wrapDs ds) && arB (wrapDs ds) && sigBP (wrapDs ds)

theorem progBN_eq_E (ds : Array (Decl .impure)) (widths : List ((Name × Nat) × Nat)) :
    progBN ds widths = progBNE ds widths := by
  simp only [progBN, progBNE, namesP2_eq_D, namesP2D_eq_E]

/-- **`wfPure_iff` with the builtins' symbols read from a literal.** -/
theorem wfPure_iff_E (ds : Array (Decl .impure)) :
    WfPure ds ↔ progBNE ds (EmitRelN.widthsN ds) = true := by
  rw [← progBN_eq_E]
  exact wfPure_iff ds

end Middle.M4.NamesSplit
