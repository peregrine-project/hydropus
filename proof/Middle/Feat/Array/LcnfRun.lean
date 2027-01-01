import Middle.Feat.Array.LcnfSim
import LcnfProof.Sim.AdequacyNat

/-!
# The LCNF front's simulation for programs with `Array` operations

`LcnfSim.lean` gives `GlobalsOk` for the program `progA` (the operations of the
realiser table as builtins before the `Nat` builtins) and the realizer `RA` (`RAI`'s functions
before `natRealizer`). The generic forward simulation (`simulation_globals`) also needs `NatOk`
for the realizer: the `Nat` builtins that the translation itself emits (`Nat.add`, `Nat.beq`,
`Nat.sub`, `Nat.shiftLeft`) compute on numbers. This file:

* `fragEntryA`, `InFragmentA`, `checkFragA` (with `checkFragA_sound`): the LCNF front's fragment
  condition `InFragment` with the operations of the realiser table admitted as entries without
  LCNF code (a decidable check);
* `natOkA_of`: `NatOk` for `RA`, as `natOk_of` for `natRealizer` (at the `Nat`
  builtins `RA` is `natRealizer`: `RA_nat`);
* `simulation_arr`: **the forward simulation of the LCNF front at every clock for a program with
  operations of the realiser table**, from the facts about the translated environment
  (`HeadOk`, `EnvOk`, `ProgOk`, `GlobalsEnvA`) and the fragment condition `InFragmentA`.

What remains between `simulation_arr` and an end-to-end statement of the LCNF front is the
adequacy of the translation for these programs: that `eraseLcnfPure` produces an environment with
`GlobalsEnvA` (`globalsEnv_rec_of` gives `GlobalsEnv` under `InFragment`, which admits
the `Nat` builtins only).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF
open LcnfProof (Val Prog ctorTab natTerm natPrimsS builtinNames progOfComps readback
  InFragment nat2 natPrims boolV)
open LcnfProof.Sim LcnfProof.Sim.Adequacy

namespace Middle.Feat.Array

open Middle.MachineFrag

/-! ## The fragment condition with the operations of the table -/

/-- The entry condition of the LCNF front's fragment (`InFragment`). -/
def EntryOk (p : Name × Option (Decl .pure)) : Prop :=
  (p.1 ∉ builtinNames ∧ p.1 ≠ ``Nat.succ ∧
      ∃ d c, p.2 = some d ∧ d.value = .code c ∧ LcnfProof.codeOk c = true) ∨
    (p.1 ∈ builtinNames ∧ p.2 = none)

/-- `InFragment` with the operations of the realiser table admitted as entries without LCNF
code (builtins). -/
def InFragmentA (comps : List Component) : Prop :=
  ∀ p ∈ comps.flatten, EntryOk p ∨ ((aiOps.find? fun e => e.1 == p.1).isSome = true ∧ p.2 = none)

/-- `InFragment` implies `InFragmentA`. -/
theorem InFragment.toA {comps : List Component} (h : InFragment comps) : InFragmentA comps :=
  fun p hp => .inl (h p hp)

/-- The check of an entry (`fragEntry`, with the operations of the table). -/
def fragEntryA (p : Name × Option (Decl .pure)) : Bool :=
  (!decide (p.1 ∈ builtinNames) && !decide (p.1 = ``Nat.succ) &&
    match p.2 with
    | some d => match d.value with
      | .code c => LcnfProof.codeOk c
      | _ => false
    | none => false) ||
  (decide (p.1 ∈ builtinNames) && p.2.isNone) ||
  ((aiOps.find? fun e => e.1 == p.1).isSome && p.2.isNone)

def checkFragA (comps : List Component) : Bool := comps.flatten.all fragEntryA

theorem checkFragA_sound {comps : List Component} (h : checkFragA comps = true) :
    InFragmentA comps := by
  intro p hp
  have hp := List.all_eq_true.mp h p hp
  rcases p with ⟨n, _ | d⟩
  · simp only [fragEntryA, Option.isNone_none, Bool.and_true, Bool.and_false, Bool.false_or,
      Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp with hb | ha
    · exact .inl (.inr ⟨hb, rfl⟩)
    · exact .inr ⟨ha, rfl⟩
  · simp only [fragEntryA, Option.isNone_some, Bool.and_false, Bool.or_false, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    refine .inl (.inl ⟨h1, h2, d, ?_⟩)
    revert h3
    cases hv : d.value with
    | code c => intro h3; exact ⟨c, rfl, rfl, h3⟩
    | extern _ => intro h3; cases h3

theorem progOfComps_decl_builtinA {F : Name → Option ConstantInfo} {comps : List Component}
    (hfrag : InFragmentA comps) {c : Name} (hc : c ∈ builtinNames) :
    (progOfComps F comps).decl? c = none := by
  simp only [progOfComps]
  cases h : comps.flatten.find? (·.1 == c) with
  | none => rfl
  | some p =>
    have hp := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    simp only [beq_iff_eq] at hp
    rcases hfrag p hm with (⟨hnb, -⟩ | ⟨-, hnone⟩) | ⟨-, hnone⟩
    · exact absurd (hp ▸ hc) hnb
    · simp [hnone]
    · simp [hnone]

/-! ## `NatOk` for the realizer with the table -/

/-- At a `Nat` builtin, `RA` is `natRealizer`. -/
theorem RA_nat {sig : Sig} {F : Name → Option ConstantInfo} {c : Name} (hc : c ∈ builtinNames) :
    RA sig F (toKername c) = natRealizer F (toKername c) := by
  simp [RA, Middle.LBoxNat.orR, RFO, (builtin_not_ai c hc).2]

/-- **`NatOk` for `RA`**: the `Nat` builtins that the translation emits compute on numbers
under the realizer with the table (`natOk_of` for `natRealizer`). -/
theorem natOkA_of {pc : PureCtx} {Γ : Ctx} {ns : NSig} {sig : Sig} {comps : List Component}
    {lenv : GlobalDeclarations}
    (hF : Γ.F = findConst pc.decls) (hE : EnvWf pc) (hfrag : InFragmentA comps)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (G : GlobalsEnvA Γ ns sig comps lenv) : NatOk Γ (RA sig Γ.F) lenv := by
  refine natOk_ofAx (fun _ hc => RA_nat hc) hF hE hbool fun c h hc hh => ?_
  have hD : Γ.D c = none := by rw [G.decl]; exact progOfComps_decl_builtinA (F := Γ.F) hfrag hc
  have hns : c ≠ ``Nat.succ := by rintro rfl; simp [builtinNames] at hc
  exact (G.prim c h hh hD (fun ci h => hE.builtinNotCtor c hc ci (hF ▸ h)) hns).2

/-- `ProgOk` of `progOfComps` gives `ProgOk` of `progA` (they differ in the builtins of the
table's operations only, and `Nat.succ` is not one). -/
theorem ProgOk.toA {Γ : Ctx} {ns : NSig} {sig : Sig} {comps : List Component}
    (h : ProgOk Γ (progOfComps Γ.F comps)) : ProgOk Γ (progA ns sig Γ.F comps) where
  ctor := h.ctor
  ctorOf := h.ctorOf
  zero := h.zero
  succDecl := h.succDecl
  succPrim := rfl

/-! ## The simulation -/

/-- **The forward simulation of the LCNF front for programs with operations of the realiser
table**, at every clock: the program `progA` (the table's LCNF bodies and the `Nat` builtins), the
realizer `RA` (`RAI`'s functions and `natRealizer`), from the facts about the translated
environment and the fragment condition with the table's operations. -/
theorem simulation_arr {pc : PureCtx} {Γ : Ctx} {ns : NSig} {sig : Sig} {comps : List Component}
    {lenv : GlobalDeclarations}
    (hF : Γ.F = findConst pc.decls) (hE : EnvWf pc) (hfrag : InFragmentA comps)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hH : HeadOk Γ) (henv : EnvOk Γ lenv) (hP : ProgOk Γ (progOfComps Γ.F comps))
    (G : GlobalsEnvA Γ ns sig comps lenv) :
    ∀ n, SimAll Γ (progA ns sig Γ.F comps) (RA sig Γ.F) lenv n :=
  simulation_globals hH henv (natOkA_of hF hE hfrag hbool G) (ProgOk.toA hP) (G.globalsOk henv)

end Middle.Feat.Array
