import Middle.Feat.Array.LcnfChecked
import Middle.Feat.Array.ListOps

/-!
# The LCNF front for a table of operations

`LcnfSim.lean`, `LcnfRun.lean`, `LcnfFront.lean` and `LcnfChecked.lean` state the
LCNF front for the operations of the realiser table `aiOps`, whose `Array` values are
`Array.mk □ l`; under `EnvWf` such a value has no LCNF value (`nsAgree_not_extern`).
This file states the same chain for any table `T` of operations on first-order values that
satisfies `TableOk` (positive arities, every entry the one that the table finds by its kernel
name, no entry for a `Nat` builtin or `Nat.succ`; proved for a concrete table by evaluation), and
instantiates it with `listOps` (`ListOps.lean`), whose arrays are their lists, which an environment
in `EnvWf` can name:

* `progT`, `RT`, `GlobalsEnvT`, `InFragmentT`, `simulation_T`, `globalsEnvT_rec_of`,
  `erase_lcnf_correct_T`, `checkAllT`, `checked_correct_T`: the statements of the four files for a
  table `T` (their proofs, with `TableOk` in place of the facts about `aiOps`);
* `tableOk_listOps`: `listOps` satisfies `TableOk`;
* `checked_correct_list`: **the LCNF front for programs with `Array` operations, arrays encoded by
  their lists**, with decidable hypotheses.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF
open LcnfProof (Val Prog ctorTab natTerm natBound natPrims63 builtinNames progOfComps readback
  resultBounded InFragment nat2 natPrims boolV FirstOrder Env.find? declParams natPrims_isSome_iff)
open LcnfProof.Sim LcnfProof.Sim.Adequacy LcnfProof.Checked

namespace Middle.Feat.Array

open Middle.MachineFrag

/-! ## Tables of operations -/

/-- A table of operations on first-order values: Lean name, arity, function. -/
abbrev OpTable := List (Name × Nat × (List FV → Option FV))

/-- The table as a function of kernel names (as `aiTable`). -/
def tblOf (T : OpTable) : FOTable := fun c =>
  (T.find? fun e => toKername e.1 == c).map fun e => (e.2.1, e.2.2)

/-- What the LCNF front needs of a table. -/
structure TableOk (T : OpTable) : Prop where
  ar_pos : ∀ e ∈ T, 0 < e.2.1
  table : ∀ e ∈ T, tblOf T (toKername e.1) = some e.2
  nat : ∀ c ∈ builtinNames, T.find? (fun e => e.1 == c) = none ∧ tblOf T (toKername c) = none
  succ : (T.find? fun e => e.1 == ``Nat.succ).isSome = false

/-- The LCNF bodies of the operations of a table, with the realizer's checks. -/
def lcnfPrimsT (ns : NSig) (sig : Sig) (T : OpTable) (n : Name) :
    Option (Nat × (List Val → Option Val)) :=
  (T.find? fun e => e.1 == n).map fun e => (e.2.1, gFOVS ns sig e.2.2)

section
variable {T : OpTable} {ic : Bool}

/-- The builtins of a program with operations of the table: their LCNF bodies (`lcnfPrimsAIS`),
else the `Nat` builtins `natPrims63`. -/
def primsT (ns : NSig) (sig : Sig) (T : OpTable) (c : Name) : Option (Nat × (List Val → Option Val)) :=
  match lcnfPrimsT ns sig T c with
  | some r => some r
  | none => natPrims63 c

/-- `progOfComps` with the builtins `primsA`. -/
def progT (ns : NSig) (sig : Sig) (T : OpTable) (find? : Name → Option ConstantInfo) (comps : List Component) :
    Prog :=
  { progOfComps find? comps with prim? := primsT ns sig T }

/-- The realizer of a program with operations of the table: `RAI`'s functions (`RFO sig (tblOf T)`),
else `natRealizer`. -/
def RT (sig : Sig) (T : OpTable) (F : Name → Option ConstantInfo) : Realizer :=
  Middle.LBoxNat.orR (RFO sig (tblOf T)) (natRealizer F)

/-- **The facts about the translated environment for a program with operations of the table**:
`GlobalsEnv`, with the heads of the table's operations as axioms too, and the named signature in
agreement with the program's constructors. -/
structure GlobalsEnvTX (Γ : Ctx) (Xc : Name → Prop) (ns : NSig) (sig : Sig) (T : OpTable)
    (comps : List Component) (lenv : GlobalDeclarations) : Prop where
  decl : ∀ c, Γ.D c = (progT ns sig T Γ.F comps).decl? c
  arity : ∀ c, Γ.Ar c = (primsT ns sig T c).map (·.1)
  code : ∀ c h d body, Γ.H c h → Γ.D c = some d → d.value = .code body →
    DeclHeadX Γ Xc lenv (declParams d) body h
  prim : ∀ c h, Γ.H c h → Γ.D c = none → (∀ ci, Γ.F c = some (.ctorInfo ci) → False) →
    c ≠ ``Nat.succ →
    (c ∈ builtinNames ∨ (T.find? fun e => e.1 == c).isSome) ∧ h = .const (toKername c) ∧
      lookupConst lenv (toKername c) = some ⟨none⟩
  decidable : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2)
  resC : ∀ c h, Γ.H c h → Γ.D c = none → c ∈ boolBuiltins →
    Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro)
  agree : NsAgree Γ ns

/-- `GlobalsOkX` for a realizer `R` that computes every head that is not a constructor as
`RT`. -/
theorem GlobalsEnvTX.globalsOkR (hT : TableOk T) {Γ : Ctx} {Xc : Name → Prop} {ns : NSig}
    {sig : Sig} {comps : List Component} {lenv : GlobalDeclarations} {R : Realizer}
    (hRR : ∀ c h, Γ.H c h → (∀ ci, Γ.F c = some (.ctorInfo ci) → False) →
      R (toKername c) = RT sig T Γ.F (toKername c))
    (henv : EnvOk Γ lenv) (hg : GlobalsEnvTX Γ Xc ns sig T comps lenv) :
    GlobalsOkX Γ Xc (progT ns sig T Γ.F comps) R lenv where
  decl := hg.decl
  arity := hg.arity
  code := hg.code
  prim := by
    intro c h hh hd hnc hns
    obtain ⟨hmem, rfl, hax⟩ := hg.prim c h hh hd hnc hns
    cases hf : T.find? (fun e => e.1 == c) with
    | some e =>
      have hem := List.mem_of_find?_eq_some hf
      have hec : e.1 = c := by simpa using List.find?_some hf
      have hP : primsT ns sig T c = some (e.2.1, gFOVS ns sig e.2.2) := by
        simp [primsT, lcnfPrimsT, hf]
      have hR : R (toKername c) = some (e.2.1, gFO sig e.2.2) := by
        have := hT.table e hem
        rw [hec] at this
        rw [hRR c _ hh hnc]
        simp [RT, Middle.LBoxNat.orR, RFO, this]
      refine ⟨e.2.1, gFOVS ns sig e.2.2, toKername c, gFO sig e.2.2, hP, hT.ar_pos e hem, rfl,
        hax, hR, ?_⟩
      intro vs ts r hvl _ hfr
      exact prim_V hg.agree hvl hfr
    | none =>
      have hb : c ∈ builtinNames := by
        rcases hmem with h | h
        · exact h
        · rw [hf] at h
          cases h
      obtain ⟨⟨ar, f0⟩, hf0⟩ := Option.isSome_iff_exists.1 ((natPrims_isSome_iff c).2 hb)
      obtain ⟨har, hshape⟩ := natPrims_shape hf0
      have hns' : (c == ``Nat.succ) = false := beq_false_of_ne hns
      let f : List Val → Option Val := fun vs =>
        (f0 vs).bind fun v => if resultBounded v then some v else none
      refine ⟨ar, f, toKername c, fun ts => do
          let vs ← ts.mapM decodeArg
          let v ← f vs
          pure (readback Γ.F v), ?_, har, rfl, hax, ?_, ?_⟩
      · show primsT ns sig T c = some (ar, f)
        simp only [primsT, lcnfPrimsT, hf, Option.map_none, natPrims63, hns', hf0,
          Bool.false_eq_true, ite_false, Option.map_some]
        rfl
      · have hnt := (hT.nat c hb).2
        rw [hRR c _ hh hnc]
        simp only [RT, Middle.LBoxNat.orR, RFO, hnt, Option.map_none, natRealizer,
          builtin_find c hb, natPrims63, hns', hf0]
        rfl
      · intro vs ts r hvl _ hfr
        simp only [f, Option.bind_eq_some_iff] at hfr
        obtain ⟨r0, hr0, hb'⟩ := hfr
        split at hb'
        · rename_i hbd
          cases hb'
          obtain ⟨hnats, hres⟩ := hshape vs _ hr0
          refine ⟨readback Γ.F r, ?_,
            V_readback_res henv hg.decidable (hg.resC c _ hh hd) hres hbd⟩
          simp [f, decode_nats hvl hnats, hr0, hbd]
        · cases hb'

/-- `GlobalsEnvTX` without extern constructors. -/
abbrev GlobalsEnvT (Γ : Ctx) := GlobalsEnvTX Γ noX

theorem GlobalsEnvTX.globalsOk (hT : TableOk T) {Γ : Ctx} {Xc : Name → Prop} {ns : NSig} {sig : Sig}
    {comps : List Component} {lenv : GlobalDeclarations} (henv : EnvOk Γ lenv)
    (hg : GlobalsEnvTX Γ Xc ns sig T comps lenv) :
    GlobalsOkX Γ Xc (progT ns sig T Γ.F comps) (RT sig T Γ.F) lenv :=
  GlobalsEnvTX.globalsOkR hT (fun _ _ _ _ => rfl) henv hg

theorem GlobalsEnvT.globalsOk (hT : TableOk T) {Γ : Ctx} {ns : NSig} {sig : Sig} {comps : List Component}
    {lenv : GlobalDeclarations} (henv : EnvOk Γ lenv) (hg : GlobalsEnvT Γ ns sig T comps lenv) :
    GlobalsOk Γ (progT ns sig T Γ.F comps) (RT sig T Γ.F) lenv :=
  GlobalsEnvTX.globalsOk hT henv hg

/-! ## The fragment condition with the operations of the table -/

/-- `InFragment` with the operations of the realiser table admitted as entries without LCNF
code (builtins). -/
def InFragmentT (T : OpTable) (comps : List Component) : Prop :=
  ∀ p ∈ comps.flatten, EntryOk p ∨ ((T.find? fun e => e.1 == p.1).isSome = true ∧ p.2 = none)

/-- `InFragment` implies `InFragmentT`. -/
theorem InFragment.toT {comps : List Component} (h : InFragment comps) : InFragmentT T comps :=
  fun p hp => .inl (h p hp)

/-- The check of an entry (`fragEntry`, with the operations of the table). -/
def fragEntryT (T : OpTable) (p : Name × Option (Decl .pure)) : Bool :=
  (!decide (p.1 ∈ builtinNames) && !decide (p.1 = ``Nat.succ) &&
    match p.2 with
    | some d => match d.value with
      | .code c => LcnfProof.codeOk c
      | _ => false
    | none => false) ||
  (decide (p.1 ∈ builtinNames) && p.2.isNone) ||
  ((T.find? fun e => e.1 == p.1).isSome && p.2.isNone)

def checkFragT (T : OpTable) (comps : List Component) : Bool := comps.flatten.all (fragEntryT T)

theorem checkFragT_sound {comps : List Component} (h : checkFragT T comps = true) :
    InFragmentT T comps := by
  intro p hp
  have hp := List.all_eq_true.mp h p hp
  rcases p with ⟨n, _ | d⟩
  · simp only [fragEntryT, Option.isNone_none, Bool.and_true, Bool.and_false, Bool.false_or,
      Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp with hb | ha
    · exact .inl (.inr ⟨hb, rfl⟩)
    · exact .inr ⟨ha, rfl⟩
  · simp only [fragEntryT, Option.isNone_some, Bool.and_false, Bool.or_false, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    refine .inl (.inl ⟨h1, h2, d, ?_⟩)
    revert h3
    cases hv : d.value with
    | code c => intro h3; exact ⟨c, rfl, rfl, h3⟩
    | extern _ => intro h3; cases h3

theorem progOfComps_decl_builtinT {F : Name → Option ConstantInfo} {comps : List Component}
    (hfrag : InFragmentT T comps) {c : Name} (hc : c ∈ builtinNames) :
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
theorem RT_nat (hT : TableOk T) {sig : Sig} {F : Name → Option ConstantInfo} {c : Name} (hc : c ∈ builtinNames) :
    RT sig T F (toKername c) = natRealizer F (toKername c) := by
  simp [RT, Middle.LBoxNat.orR, RFO, (hT.nat c hc).2]

/-- `nat2_eval'` for the realizer `RA`. -/
theorem nat2_evalT (hT : TableOk T) {sig : Sig} {F : Name → Option ConstantInfo} {lenv : GlobalDeclarations}
    {R : Realizer} {c : Name} (hRn : R (toKername c) = RT sig T F (toKername c))
    (hc : c ∈ builtinNames) (hax : lookupConst lenv (toKername c) = some ⟨none⟩)
    {a b : Nat} {A B : LBTerm} (ha : a < natBound) (hb : b < natBound)
    (hA : Ev R lenv A (natTerm a)) (hB : Ev R lenv B (natTerm b))
    {f : Nat → Nat → Val}
    (hp : natPrims false c = some (nat2 f)) (hr : resultBounded (f a b) = true) :
    Ev R lenv (.app (.app (.const (toKername c)) A) B) (readback F (f a b)) := by
  have hns : c ≠ ``Nat.succ := by
    rintro rfl; simp [builtinNames] at hc
  obtain ⟨g, hR, hg⟩ : ∃ g, R (toKername c) = some (2, g) ∧
      g [natTerm a, natTerm b] = some (readback F (f a b)) := by
    rw [hRn, RT_nat hT hc]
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
  have hX : Ev R lenv (.const (toKername c))
      (EraseProof.mkApps (.const (toKername c)) List.nil) :=
    .axConst hax hR (by decide)
  exact ax_full_apps hax hR (As := [A, B]) (ts := [natTerm a, natTerm b])
    (.cons hA (.cons hB .nil)) (by simp) hX rfl hg

/-- **`NatOk` for `RA`**: the `Nat` builtins that the translation emits compute on 63-bit integers
under the realizer with the table (`natOk_of` for `natRealizer`). -/
theorem natOkT_ofR (hT : TableOk T) {pc : PureCtx} {Γ : Ctx} {Xc : Name → Prop} {ns : NSig}
    {sig : Sig} {comps : List Component} {lenv : GlobalDeclarations} {R : Realizer}
    (hRn : ∀ c ∈ builtinNames, R (toKername c) = RT sig T Γ.F (toKername c))
    (hF : Γ.F = findConst pc.decls) (hE : EnvWfX pc Xc) (hfrag : InFragmentT T comps)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (G : GlobalsEnvTX Γ Xc ns sig T comps lenv) : NatOk Γ R lenv := by
  have hax : ∀ c h, c ∈ builtinNames → Γ.H c h →
      h = .const (toKername c) ∧ lookupConst lenv (toKername c) = some ⟨none⟩ := by
    intro c h hc hh
    have hD : Γ.D c = none := by rw [G.decl]; exact progOfComps_decl_builtinT (F := Γ.F) hfrag hc
    have hnc : ∀ ci, Γ.F c = some (.ctorInfo ci) → False := fun ci h =>
      hE.builtinNotCtor c hc ci (hF ▸ h)
    have hns : c ≠ ``Nat.succ := by rintro rfl; simp [builtinNames] at hc
    obtain ⟨-, rfl, hl⟩ := G.prim c h hh hD hnc hns
    exact ⟨rfl, hl⟩
  have hb1 : (1 : Nat) < natBound := by decide
  refine ⟨fun h m hh hm => ?_, fun h m hh hm => ?_, fun h m hh hm => ?_,
    fun ha hs n hha hhs hn => ?_⟩
  · obtain ⟨rfl, hl⟩ := hax ``Nat.add h (by simp [builtinNames]) hh
    have := nat2_evalT hT (sig := sig) (F := Γ.F) (c := ``Nat.add) (hRn _ (by simp [builtinNames])) (by simp [builtinNames]) hl
      (a := m) (b := 1) (A := natTerm m) (B := natTerm 1) (by omega) hb1 .prim .prim rfl (by simp [resultBounded, hm])
    simpa [readback] using this
  · obtain ⟨rfl, hl⟩ := hax ``Nat.beq h (by simp [builtinNames]) hh
    have := nat2_evalT hT (sig := sig) (F := Γ.F) (c := ``Nat.beq) (hRn _ (by simp [builtinNames])) (by simp [builtinNames]) hl
      (a := m) (b := 0) (A := natTerm m) (B := natTerm 0) hm (by decide) .prim .prim rfl
      (by simp [resultBounded, LcnfProof.boolV])
    rw [show readback Γ.F _ = _ from hF ▸ readback_bool hE hbool (m == 0)] at this
    simpa using this
  · obtain ⟨rfl, hl⟩ := hax ``Nat.sub h (by simp [builtinNames]) hh
    have := nat2_evalT hT (sig := sig) (F := Γ.F) (c := ``Nat.sub) (hRn _ (by simp [builtinNames])) (by simp [builtinNames]) hl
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
    have hinner := nat2_evalT hT (sig := sig) (F := Γ.F) (c := ``Nat.shiftLeft)
      (hRn _ (by simp [builtinNames])) (by simp [builtinNames]) hls (a := n >>> natLimbBits) (b := natLimbBits)
      (A := natTerm (n >>> natLimbBits)) (B := natTerm natLimbBits) hhi'
      (by unfold natLimbBits natBound; decide) .prim .prim rfl (by simp [resultBounded, hhi])
    simp only [readback] at hinner
    have := nat2_evalT hT (sig := sig) (F := Γ.F) (c := ``Nat.add) (hRn _ (by simp [builtinNames])) (by simp [builtinNames]) hla
      (a := n >>> natLimbBits <<< natLimbBits) (b := n % 2 ^ natLimbBits)
      (B := natTerm (n % 2 ^ natLimbBits)) hhi hlo hinner .prim rfl
      (by simp [resultBounded, hsplit, hn])
    have e : readback Γ.F (Val.nat (n >>> natLimbBits <<< natLimbBits + n % 2 ^ natLimbBits +
        if false = true then 1 else 0)) = natTerm n := by
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero, readback, hsplit]
    rw [e] at this
    exact this

/-- **`NatOk` for `RT`**. -/
theorem natOkT_of (hT : TableOk T) {pc : PureCtx} {Γ : Ctx} {ns : NSig} {sig : Sig} {comps : List Component}
    {lenv : GlobalDeclarations}
    (hF : Γ.F = findConst pc.decls) (hE : EnvWf pc) (hfrag : InFragmentT T comps)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (G : GlobalsEnvT Γ ns sig T comps lenv) : NatOk Γ (RT sig T Γ.F) lenv :=
  natOkT_ofR hT (fun _ _ => rfl) hF hE hfrag hbool G

/-- `ProgOk` of `progOfComps` gives `ProgOk` of `progA` (they differ in the builtins of the
table's operations only, and `Nat.succ` is not one). -/
theorem ProgOk.toT (hT : TableOk T) {Γ : Ctx} {ns : NSig} {sig : Sig} {comps : List Component}
    (h : ProgOk Γ (progOfComps Γ.F comps)) : ProgOk Γ (progT ns sig T Γ.F comps) where
  ctor := h.ctor
  ctorOf := h.ctorOf
  zero := h.zero
  succDecl := h.succDecl
  succPrim := by
    show primsT ns sig T ``Nat.succ = natPrims63 ``Nat.succ
    have hn : T.find? (fun e => e.1 == ``Nat.succ) = none := by
      cases h : T.find? (fun e => e.1 == ``Nat.succ) with
      | none => rfl
      | some e => have := hT.succ; rw [h] at this; cases this
    simp [primsT, lcnfPrimsT, hn]

/-! ## The simulation -/

/-- **The forward simulation of the LCNF front for programs with operations of the realiser
table**, at every clock: the program `progA` (the table's LCNF bodies and the `Nat` builtins), the
realizer `RA` (`RAI`'s functions and `natRealizer`), from the facts about the translated
environment and the fragment condition with the table's operations. -/
theorem simulation_T (hT : TableOk T) {pc : PureCtx} {Γ : Ctx} {ns : NSig} {sig : Sig} {comps : List Component}
    {lenv : GlobalDeclarations}
    (hF : Γ.F = findConst pc.decls) (hE : EnvWf pc) (hfrag : InFragmentT T comps)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hH : HeadOk Γ) (henv : EnvOk Γ lenv) (hP : ProgOk Γ (progOfComps Γ.F comps))
    (G : GlobalsEnvT Γ ns sig T comps lenv) :
    ∀ n, SimAll Γ (progT ns sig T Γ.F comps) (RT sig T Γ.F) lenv n :=
  simulation_globals hH henv (natOkT_of hT hF hE hfrag hbool G) (ProgOk.toT hT hP) (G.globalsOk hT henv)

/-- `progOk_of` under `InFragmentT`. -/
theorem progOk_ofT (hT : TableOk T) {pc : PureCtx} {Γ : Ctx} {Xc : Name → Prop}
    (hF : Γ.F = findConst pc.decls) (hE : EnvWfX pc Xc)
    {comps : List Component} (hfrag : InFragmentT T comps) :
    ProgOk Γ (progOfComps Γ.F comps) where
  ctor c np nf h := by
    simp only [progOfComps] at h
    split at h
    · cases h
    · rename_i hs
      refine ⟨by simpa using hs, ?_⟩
      split at h
      · rename_i ci hci
        cases h
        rw [hF] at hci ⊢
        obtain ⟨iv, hiv, -, -⟩ := hE.ctor _ _ hci
        exact ⟨_, _, ctorTab_of hci hiv⟩
      · cases h
  ctorOf c ind cidx np nf h hs := by
    simp only [progOfComps, show (c == ``Nat.succ) = false by simpa using hs]
    simp only [ctorTab] at h
    split at h
    · rename_i ci hci
      split at h
      · cases h; simp
      · cases h
    · cases h
  zero := by
    obtain ⟨ci, hci, -, h1, h2⟩ := hE.natZero
    simp [progOfComps, hF, hci, h1, h2]
  succDecl := by
    simp only [progOfComps]
    cases h : comps.flatten.find? (·.1 == ``Nat.succ) with
    | none => rfl
    | some p =>
      have hp := List.find?_some h
      have hm := List.mem_of_find?_eq_some h
      simp only [beq_iff_eq] at hp
      rcases hfrag p hm with (⟨-, hne, -⟩ | ⟨hb, -⟩) | ⟨ha, -⟩
      · exact absurd hp hne
      · rw [hp] at hb; simp [builtinNames] at hb
      · rw [hp, hT.succ] at ha; cases ha
  succPrim := rfl

/-- **`globals` with the operations of the table**: the λ□ environment of the translation
satisfies `GlobalsEnvT` (`globalsEnv_rec_of` under `InFragmentT`, with the builtin
arities of `primsA` and the named signature in agreement with the program's constructors). -/
theorem globalsEnvT_rec_ofX {pc : PureCtx} {Γ : Ctx} {Xc : Name → Prop} {ns : NSig} {sig : Sig}
    (hE : EnvWfX pc Xc)
    (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component} (hfrag : InFragmentT T comps) (hH : HeadsRecX Γ Xc comps)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = (primsT ns sig T c).map (·.1))
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : CompsOk pc comps ic) (hNP : NoPure comps)
    (hinj : ∀ n m, KAll pc comps n → KAll pc comps m → toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m ∈ comps.flatten.map (·.1), mutualBlockKername iv.all ≠ toKername m)
    (hCC : CompsC (findConst pc.decls) Γ comps)
    (hres : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro))
    (hA : NsAgree Γ ns) (hXn : ∀ c, Xc c → c ∉ comps.flatten.map (·.1))
    {f : Name} {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    GlobalsEnvTX Γ Xc ns sig T comps lenv := by
  obtain ⟨s, rfl, hI⟩ := globals_run_recX hE hΓF hH hD hbool hC hNP hCC hXn htr
  have hGD : ∀ n d, GDrecX Γ Xc (comps.flatten.map (·.1)) n d → ∃ cb, d = .constantDecl cb := by
    intro n d h
    rcases h with (⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl, _⟩ <;> exact ⟨_, rfl⟩
  have hlk : ∀ c, c ∈ comps.flatten.map (·.1) → ∃ cb, lookupConst s.gdecls (toKername c) = some cb ∧
      GDrecX Γ Xc (comps.flatten.map (·.1)) c (.constantDecl cb) :=
    fun c hc => lookup_of_inv hI hc (fun n hn h => hinj n c hn (.inl hc) h)
      (fun n iv hn => hblk n iv hn c hc) hGD
  have hHfix : ∀ c defs j, FixShapeX Γ Xc (comps.flatten.map (·.1)) c defs j → Γ.H c (.fix defs j) := by
    intro c defs j hs
    obtain ⟨names, ids, hj, hFD⟩ := hs
    exact (hH c _).mpr ⟨(hFD.2.2.2.2 j c hj).1, .inr ⟨defs, j, rfl, names, ids, hj, hFD⟩⟩
  have hHc : ∀ c ∈ comps.flatten.map (·.1), Γ.H c (.const (toKername c)) :=
    fun c hc => (hH c _).mpr ⟨hc, .inl rfl⟩
  refine ⟨hD, hAr, fun c h d body hh hDc hd => ?_, fun c h hh hDn hnc hns => ?_, hdec,
    fun c h hh _ hb => hres c ((hH c h).mp hh).1 hb, hA⟩
  · obtain ⟨hc, hh'⟩ := (hH c h).mp hh
    rcases hh' with rfl | ⟨defs, j, rfl, names, ids, hj, hFD⟩
    · obtain ⟨cb, hl, hg⟩ := hlk c hc
      rcases hg with (⟨hn, -⟩ | ⟨dd, body', tb, hdd, hb', htb, hnf, hcb⟩) |
        ⟨defs, i, hcb, names, ids, hi, hFD⟩
      · rw [hDc] at hn; cases hn
      · rw [hDc] at hdd; cases hdd
        rw [hd] at hb'; cases hb'
        cases hcb
        exact .inl ⟨_, tb, _, rfl, hl, htb, lambdas_Lams _ _, hnf⟩
      · cases hcb
        obtain ⟨-, d', body', tb, nm, hd', hb', -, -, -, -, -, -, hne⟩ := hFD.2.2.2.2 i c hi
        rw [hDc] at hd'; cases hd'
        exact .inr ⟨hne, defs, i, fixMember_of hHfix hHc hFD hi hDc hd, .inr ⟨_, rfl, hl⟩⟩
    · obtain ⟨-, d', body', tb, nm, hd', hb', -, -, -, -, -, -, hne⟩ := hFD.2.2.2.2 j c hj
      rw [hDc] at hd'; cases hd'
      exact .inr ⟨hne, defs, j, fixMember_of hHfix hHc hFD hj hDc hd, .inl rfl⟩
  · obtain ⟨hc, hh'⟩ := (hH c h).mp hh
    rcases hh' with rfl | ⟨defs, j, rfl, names, ids, hj, hFD⟩
    · obtain ⟨⟨c', e⟩, hm, hce⟩ := List.mem_map.mp hc
      simp only at hce; subst hce
      have he : e = none := by rw [← decl_of_mem (F := Γ.F) hC.nodup hm, ← hD]; exact hDn
      subst he
      refine ⟨?_, rfl, ?_⟩
      · rcases hfrag _ hm with (⟨-, -, d, -, hd, -⟩ | ⟨hb, -⟩) | ⟨ha, -⟩
        · cases hd
        · exact .inl hb
        · exact .inr ha
      · obtain ⟨cb, hl, hg⟩ := hlk _ hc
        rcases hg with (⟨-, hcb⟩ | ⟨dd, _, _, hdd, _⟩) | ⟨defs, i, hcb, names, ids, hi, hFD⟩
        · cases hcb; exact hl
        · rw [hDn] at hdd; cases hdd
        · obtain ⟨-, d', -, -, -, hd', -⟩ := hFD.2.2.2.2 i c' hi
          rw [hDn] at hd'; cases hd'
    · obtain ⟨-, d', -, -, -, hd', -⟩ := hFD.2.2.2.2 j c hj
      rw [hDn] at hd'; cases hd'

/-- `globalsEnvT_rec_ofX` without extern constructors. -/
theorem globalsEnvT_rec_of {pc : PureCtx} {Γ : Ctx} {ns : NSig} {sig : Sig} (hE : EnvWf pc)
    (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component} (hfrag : InFragmentT T comps) (hH : HeadsRec Γ comps)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = (primsT ns sig T c).map (·.1))
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : CompsOk pc comps ic) (hNP : NoPure comps)
    (hinj : ∀ n m, KAll pc comps n → KAll pc comps m → toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m ∈ comps.flatten.map (·.1), mutualBlockKername iv.all ≠ toKername m)
    (hCC : CompsC (findConst pc.decls) Γ comps)
    (hres : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro))
    (hA : NsAgree Γ ns)
    {f : Name} {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    GlobalsEnvT Γ ns sig T comps lenv :=
  globalsEnvT_rec_ofX hE hΓF hfrag hH hD hAr hbool hdec hC hNP hinj hblk hCC hres hA
    (fun _ h => h.elim) htr

/-- **The LCNF front's correctness for programs with `Array` operations**:
`erase_lcnf_correct_evalDeclTD` for the program `progA` (the operations of the realiser table as
builtins, with their LCNF bodies read off the table, before the `Nat` builtins) and the realizer
`RA` (`RAI`'s functions before `natRealizer`), under the fragment condition `InFragmentT` and a
named signature `ns` in agreement with the program's constructors. A first-order value of the
typed run of the source program is the value of the λ□ run of its translation. -/
theorem erase_lcnf_correct_T (hT : TableOk T) (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat)
    (v : Val) (ns : NSig) (sig : Sig)
    (hfrag : InFragmentT T comps)
    (hfo : FirstOrder v)
    (Γ : Ctx) (hF : Γ.F = findConst pc.decls)
    (hE : EnvWf pc) (hH : HeadsRec Γ comps)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = (primsT ns sig T c).map (·.1))
    (hCs : ∀ c, Γ.C c ↔ CtorMet (findConst pc.decls) comps c)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : CompsOk pc comps ic) (hNP : NoPure comps)
    (hlast : ∃ pre d0, comps = pre ++ [[(f, some d0)]])
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hinj : ∀ n m, KAll pc comps n → KAll pc comps m → toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m, KAll pc comps m → mutualBlockKername iv.all ≠ toKername m)
    (hBR : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      CtorMet (findConst pc.decls) comps ``Bool.false ∧
      CtorMet (findConst pc.decls) comps ``Bool.true ∧
      (c ∈ decBuiltins → CtorMet (findConst pc.decls) comps ``Decidable.intro))
    (hProp : ∀ m n iv, CompMet (findConst pc.decls) comps m n →
      findConst pc.decls n = some (.inductInfo iv) →
      Erasure.Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel List.nil iv.type = .ok false)
    (hA : NsAgree Γ ns)
    (hTyped : evalDeclT Γ.F (progT ns sig T Γ.F comps) fuel f = .ok v)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalPD (RT sig T (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) := by
  obtain ⟨lenv, main, ws, htr⟩ := hTrans
  refine ⟨lenv, main, ws, htr, ?_⟩
  have heads : HeadOk Γ := fun c h hc => hH.closed hc
  have hCC : CompsC (findConst pc.decls) Γ comps :=
    fun m d body hm hb c ci hc hmt => (hCs c).mpr ⟨ci, hc, m, d, body, hm, hb, hmt⟩
  have hres : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro) := by
    intro c hc hb
    obtain ⟨h1, h2, h3⟩ := hBR c hc hb
    exact ⟨(hCs _).mpr h1, (hCs _).mpr h2, fun hd => (hCs _).mpr (h3 hd)⟩
  have henv : EnvOk Γ lenv := envOk_of hF hE hbool
    (envCtor_of hE hF hH hD hbool hC hNP hCC (fun m hm n iv hn => hblk n iv hn m hm)
      (fun c hc => (hCs c).mp hc) hProp htr)
  have hglob := globalsEnvT_rec_of (sig := sig) hE hF hfrag hH hD hAr hbool hdec hC hNP hinj
    (fun n iv hn m hm => hblk n iv hn m (.inl hm)) hCC hres hA htr
  have hsim := simulation_T hT hF hE hfrag hbool heads henv (progOk_ofT hT hF hE hfrag) hglob
  unfold evalDeclT at hTyped
  split at hTyped
  · rename_i d hd
    split at hTyped
    · rename_i body hb
      split at hTyped
      · rename_i hp
        obtain ⟨tb, htb, hmain⟩ := root_of hE hF
          (fun c hc => (hH c _).mpr ⟨hc, .inl rfl⟩) (fun c h hc => hH.closed hc) hbool hC hlast hnc
          hCC htr (RT sig T Γ.F) d body hd hb hp
        have hρ : EnvRel Γ List.nil (fun _ => .box) :=
          ⟨fun x w h => by simp [Env.find?] at h, fun _ => ⟨rfl, fun _ => rfl⟩⟩
        obtain ⟨t, e, hv⟩ := (hsim fuel).1 List.nil _ body tb v hρ htb hTyped
        have := LcnfProof.V.readback hv hfo
        rw [← hF, ← this]
        exact hmain t e
      · cases hTyped; cases hfo
    · cases hTyped
  · cases hTyped

/-- `ctx0` with the builtin arities of `primsA`. -/
def ctx0T (pc : PureCtx) (comps : List Component) (ns : NSig) (sig : Sig) (T : OpTable) : Ctx :=
  { ctx0 pc comps with Ar := fun c => (primsT ns sig T c).map (·.1) }

/-- `ctxOf` with the builtin arities of `primsA`. -/
def ctxOfT (pc : PureCtx) (comps : List Component) (ns : NSig) (sig : Sig) (T : OpTable) : Ctx :=
  { ctx0T pc comps ns sig T with
    H := fun c h => c ∈ names comps ∧ (h = .const (toKername c) ∨
      ∃ defs j, h = .fix defs j ∧ FixShape (ctx0T pc comps ns sig T) (names comps) c defs j) }

theorem ctxOfT_heads (pc : PureCtx) (comps : List Component) (ns : NSig) (sig : Sig) :
    HeadsRec (ctxOfT pc comps ns sig T) comps :=
  fun _ _ => Iff.rfl

theorem nsAgree_of_BT {pc : PureCtx} {comps : List Component} {ns : NSig} {sig : Sig}
    (h : nsAgreeB pc comps ns = true) : NsAgree (ctxOfT pc comps ns sig T) ns := by
  intro e he
  have h := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hz, hs⟩, hmet⟩, htab⟩ := h
  refine ⟨hz, hs, ?_, ?_⟩
  · revert hmet
    split
    · intro hmet
      exact ctorMetB_sound hmet
    · intro hmet
      cases hmet
  · revert htab
    cases ht : ctorTab (findConst pc.decls) e.1 with
    | none => intro h; cases h
    | some x =>
      obtain ⟨i, c, np, nf⟩ := x
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hi, hc⟩, hn⟩ := h
      refine ⟨np, nf, ?_, hn⟩
      show ctorTab (findConst pc.decls) e.1 = _
      rw [ht, indEq_eq hi, hc]

/-- `checkAll` with the operations of the realiser table admitted (`checkFragT`) and the check of
the named signature. -/
def checkAllT (T : OpTable) (pc : PureCtx) (comps : List Component) (f : Name) (ns : NSig)
    (ic : Bool := false) : Bool :=
  checkFragT T comps && checkEnv pc && checkComps pc comps ic && checkNoPure comps && checkBool pc &&
  checkDec pc && checkLast comps f && checkNc pc f && checkInj pc comps && checkBlk pc comps &&
  checkBR pc comps && checkProp pc comps && nsAgreeB pc comps ns

/-- **The LCNF front for programs with `Array` operations, with decidable hypotheses.** If the
checks pass, the run of the typed semantics of `progA` at clock `fuel` returns the first-order
value `v`, and the translation succeeds, the λ□ program evaluates to the readback of `v` under the
realizer `RA` (the operations of the realiser table and the `Nat` builtins). -/
theorem checked_correct_T (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat)
    (v : Val) (ns : NSig) (sig : Sig)
    (hT : TableOk T) (hchk : checkAllT T pc comps f ns ic = true)
    (hTyped : evalDeclT (findConst pc.decls) (progT ns sig T (findConst pc.decls) comps) fuel f =
      .ok v)
    (hfo : firstOrderB v = true)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalPD (RT sig T (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) := by
  simp only [checkAllT, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfr, hE⟩, hC⟩, hNP⟩, hB⟩, hD⟩, hL⟩, hN⟩, hI⟩, hK⟩, hR⟩, hP⟩, hA⟩ := hchk
  exact erase_lcnf_correct_T hT pc comps f fuel v ns sig (checkFragT_sound hfr)
    (firstOrderB_sound hfo) (ctxOfT pc comps ns sig T) rfl (check_env_sound hE)
    (ctxOfT_heads pc comps ns sig) (check_bool_sound (comps := comps) hB) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Iff.rfl) (check_dec_sound hD) (check_comps_sound hC) (check_noPure_sound hNP)
    (check_last_sound hL) (check_nc_sound hN) (check_inj_sound hI) (check_blk_sound hK)
    (check_BR_sound hR) (check_prop_sound hP) (nsAgree_of_BT hA) hTyped hTrans


end

/-! ## The table with arrays as lists -/

/-- **`listOps` satisfies `TableOk`.** -/
theorem tableOk_listOps : TableOk listOps where
  ar_pos := by
    intro e he
    simp only [listOps, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  table := by
    intro e he
    simp only [listOps, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  nat := by
    intro c hc
    simp only [builtinNames, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  succ := rfl

/-- **The LCNF front for programs with `Array` operations, arrays encoded by their lists**, with
decidable hypotheses (`checkAllT listOps`): the typed run of the program whose builtins are the
`Array` operations of `listOps` (on LCNF values, read off the table) and the `Nat` builtins,
returning a first-order value, is related to the λ□ run of its translation under the realizer
`RT sig listOps` (`listOps`'s functions and `natRealizer`). -/
theorem checked_correct_list (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat)
    (v : Val) (ns : NSig) (sig : Sig)
    (hchk : checkAllT listOps pc comps f ns = true)
    (hTyped : evalDeclT (findConst pc.decls) (progT ns sig listOps (findConst pc.decls) comps) fuel f =
      .ok v)
    (hfo : firstOrderB v = true)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalPD (RT sig listOps (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) :=
  checked_correct_T pc comps f fuel v ns sig tableOk_listOps hchk hTyped hfo hTrans

end Middle.Feat.Array
