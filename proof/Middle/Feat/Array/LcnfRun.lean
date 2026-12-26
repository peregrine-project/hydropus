import Middle.Feat.Array.LcnfSim
import LcnfProof.Sim.AdequacyNat

/-!
# The LCNF front's simulation for programs with `Array` operations

`LcnfSim.lean` gives `GlobalsOk` for the program `progA` (the operations of the
realiser table as builtins before the `Nat` builtins) and the realizer `RA` (`RAI`'s functions
before `natRealizer`). The generic forward simulation (`simulation_globals`) also needs `NatOk`
for the realizer: the `Nat` builtins that the translation itself emits (`Nat.add`, `Nat.beq`,
`Nat.sub`, `Nat.shiftLeft`) compute on 63-bit integers. This file:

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
open LcnfProof (Val Prog ctorTab natTerm natBound natPrims63 builtinNames progOfComps readback
  resultBounded InFragment nat2 natPrims boolV)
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

/-- `nat2_eval'` for the realizer `RA`. -/
theorem nat2_evalA {sig : Sig} {F : Name → Option ConstantInfo} {lenv : GlobalDeclarations}
    {c : Name} (hc : c ∈ builtinNames) (hax : lookupConst lenv (toKername c) = some ⟨none⟩)
    {a b : Nat} {A B : LBTerm} (ha : a < natBound) (hb : b < natBound)
    (hA : Ev (RA sig F) lenv A (natTerm a)) (hB : Ev (RA sig F) lenv B (natTerm b))
    {f : Nat → Nat → Val}
    (hp : natPrims false c = some (nat2 f)) (hr : resultBounded (f a b) = true) :
    Ev (RA sig F) lenv (.app (.app (.const (toKername c)) A) B) (readback F (f a b)) := by
  have hns : c ≠ ``Nat.succ := by
    rintro rfl; simp [builtinNames] at hc
  obtain ⟨g, hR, hg⟩ : ∃ g, RA sig F (toKername c) = some (2, g) ∧
      g [natTerm a, natTerm b] = some (readback F (f a b)) := by
    rw [RA_nat hc]
    have h63 : natPrims63 c = some (2, fun vs => ((nat2 f).2 vs).bind fun v =>
        if resultBounded v then some v else none) := by
      simp only [natPrims63, show (c == ``Nat.succ) = false by simpa using hns,
        Bool.false_eq_true, ite_false, hp, Option.map_some]
      rfl
    refine ⟨fun ts => do
      let vs ← ts.mapM decodeArg
      let v ← ((nat2 f).2 vs).bind fun v => if resultBounded v then some v else none
      pure (readback F v), ?_, ?_⟩
    · simp only [natRealizer, builtin_find c hc, h63, Option.map_some]
    · simp only [List.mapM_cons, List.mapM_nil, decodeArg_natTerm ha, decodeArg_natTerm hb]
      simp [nat2, hr]
  have hX : Ev (RA sig F) lenv (.const (toKername c))
      (EraseProof.mkApps (.const (toKername c)) List.nil) :=
    .axConst hax hR (by decide)
  exact ax_full_apps hax hR (As := [A, B]) (ts := [natTerm a, natTerm b])
    (.cons hA (.cons hB .nil)) (by simp) hX rfl hg

/-- **`NatOk` for `RA`**: the `Nat` builtins that the translation emits compute on 63-bit integers
under the realizer with the table (`natOk_of` for `natRealizer`). -/
theorem natOkA_of {pc : PureCtx} {Γ : Ctx} {ns : NSig} {sig : Sig} {comps : List Component}
    {lenv : GlobalDeclarations}
    (hF : Γ.F = findConst pc.decls) (hE : EnvWf pc) (hfrag : InFragmentA comps)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (G : GlobalsEnvA Γ ns sig comps lenv) : NatOk Γ (RA sig Γ.F) lenv := by
  have hax : ∀ c h, c ∈ builtinNames → Γ.H c h →
      h = .const (toKername c) ∧ lookupConst lenv (toKername c) = some ⟨none⟩ := by
    intro c h hc hh
    have hD : Γ.D c = none := by rw [G.decl]; exact progOfComps_decl_builtinA (F := Γ.F) hfrag hc
    have hnc : ∀ ci, Γ.F c = some (.ctorInfo ci) → False := fun ci h =>
      hE.builtinNotCtor c hc ci (hF ▸ h)
    have hns : c ≠ ``Nat.succ := by rintro rfl; simp [builtinNames] at hc
    obtain ⟨-, rfl, hl⟩ := G.prim c h hh hD hnc hns
    exact ⟨rfl, hl⟩
  have hb1 : (1 : Nat) < natBound := by decide
  refine ⟨fun h m hh hm => ?_, fun h m hh hm => ?_, fun h m hh hm => ?_,
    fun ha hs n hha hhs hn => ?_⟩
  · obtain ⟨rfl, hl⟩ := hax ``Nat.add h (by simp [builtinNames]) hh
    have := nat2_evalA (sig := sig) (F := Γ.F) (c := ``Nat.add) (by simp [builtinNames]) hl
      (a := m) (b := 1) (A := natTerm m) (B := natTerm 1) (by omega) hb1 .prim .prim rfl (by simp [resultBounded, hm])
    simpa [readback] using this
  · obtain ⟨rfl, hl⟩ := hax ``Nat.beq h (by simp [builtinNames]) hh
    have := nat2_evalA (sig := sig) (F := Γ.F) (c := ``Nat.beq) (by simp [builtinNames]) hl
      (a := m) (b := 0) (A := natTerm m) (B := natTerm 0) hm (by decide) .prim .prim rfl
      (by simp [resultBounded, LcnfProof.boolV])
    rw [show readback Γ.F _ = _ from hF ▸ readback_bool hE hbool (m == 0)] at this
    simpa using this
  · obtain ⟨rfl, hl⟩ := hax ``Nat.sub h (by simp [builtinNames]) hh
    have := nat2_evalA (sig := sig) (F := Γ.F) (c := ``Nat.sub) (by simp [builtinNames]) hl
      (a := m + 1) (b := 1) (A := natTerm (m + 1)) (B := natTerm 1) hm hb1 .prim .prim rfl (by simp [resultBounded]; omega)
    simpa [readback] using this
  · obtain ⟨rfl, hla⟩ := hax ``Nat.add ha (by simp [builtinNames]) hha
    obtain ⟨rfl, hls⟩ := hax ``Nat.shiftLeft hs (by simp [builtinNames]) hhs
    have hsplit : n >>> natLimbBits <<< natLimbBits + n % 2 ^ natLimbBits = n := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; exact Nat.div_add_mod' n _
    have hhi : n >>> natLimbBits <<< natLimbBits < natBound := by omega
    have hlo : n % 2 ^ natLimbBits < natBound := by
      have := Nat.mod_lt n (Nat.two_pow_pos natLimbBits)
      have h62 : 2 ^ natLimbBits < natBound := by unfold natLimbBits natBound; decide
      omega
    have hhi' : n >>> natLimbBits < natBound := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
    have hinner := nat2_evalA (sig := sig) (F := Γ.F) (c := ``Nat.shiftLeft)
      (by simp [builtinNames]) hls (a := n >>> natLimbBits) (b := natLimbBits)
      (A := natTerm (n >>> natLimbBits)) (B := natTerm natLimbBits) hhi'
      (by unfold natLimbBits natBound; decide) .prim .prim rfl (by simp [resultBounded, hhi])
    simp only [readback] at hinner
    have := nat2_evalA (sig := sig) (F := Γ.F) (c := ``Nat.add) (by simp [builtinNames]) hla
      (a := n >>> natLimbBits <<< natLimbBits) (b := n % 2 ^ natLimbBits)
      (B := natTerm (n % 2 ^ natLimbBits)) hhi hlo hinner .prim rfl
      (by simp [resultBounded, hsplit, hn])
    have e : readback Γ.F (Val.nat (n >>> natLimbBits <<< natLimbBits + n % 2 ^ natLimbBits +
        if false = true then 1 else 0)) = natTerm n := by
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero, readback, hsplit]
    rw [e] at this
    exact this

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
