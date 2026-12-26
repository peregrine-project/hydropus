import LcnfProof.Sim.Builtins
import LcnfProof.Sim.AdequacyRoot

/-!
# The Nat builtins of the translation (`NatOk`)

`natOk_of`: the realized axioms `Nat.add`, `Nat.beq`, `Nat.sub` that the translation emits for
`Nat.succ` and for `cases` on `Nat`, and `Nat.add`, `Nat.shiftLeft` of a split literal, compute on 63-bit integers. Their heads are the axioms
`toKername c` of the λ□ environment (`GlobalsEnv.prim`), and `natRealizer` computes
`natPrims63` on them.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

theorem progOfComps_decl_builtin {F : Name → Option ConstantInfo} {comps : List Component}
    (hfrag : InFragment comps) {c : Name} (hc : c ∈ builtinNames) :
    (progOfComps F comps).decl? c = none := by
  simp only [progOfComps]
  cases h : comps.flatten.find? (·.1 == c) with
  | none => rfl
  | some p =>
    have hp := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    simp only [beq_iff_eq] at hp
    rcases hfrag p hm with ⟨hnb, -⟩ | ⟨-, hnone⟩
    · exact absurd (hp ▸ hc) hnb
    · simp [hnone]

/-- The axiom of a builtin and the realizer's computation, for two number arguments. -/
theorem nat2_eval {F : Name → Option ConstantInfo} {lenv : GlobalDeclarations} {c : Name}
    {R : Realizer} (hRn : R (toKername c) = natRealizer F (toKername c))
    (hc : c ∈ builtinNames) (hax : lookupConst lenv (toKername c) = some ⟨none⟩)
    {a b : Nat} (ha : a < natBound) (hb : b < natBound) {f : Nat → Nat → Val}
    (hp : natPrims false c = some (nat2 f)) (hr : resultBounded (f a b) = true) :
    Ev R lenv (.app (.app (.const (toKername c)) (natTerm a)) (natTerm b))
      (readback F (f a b)) := by
  have hns : c ≠ ``Nat.succ := by
    rintro rfl; simp [builtinNames] at hc
  obtain ⟨g, hR, hg⟩ : ∃ g, R (toKername c) = some (2, g) ∧
      g [natTerm a, natTerm b] = some (readback F (f a b)) := by
    have h63 : natPrims63 c = some (2, fun vs => ((nat2 f).2 vs).bind fun v =>
        if resultBounded v then some v else none) := by
      simp only [natPrims63, show (c == ``Nat.succ) = false by simpa using hns,
        Bool.false_eq_true, ite_false, hp, Option.map_some]
      rfl
    refine ⟨fun ts => do
      let vs ← ts.mapM decodeArg
      let v ← ((nat2 f).2 vs).bind fun v => if resultBounded v then some v else none
      pure (readback F v), ?_, ?_⟩
    · rw [hRn]; simp only [natRealizer, builtin_find c hc, h63, Option.map_some]
    · simp only [List.mapM_cons, List.mapM_nil, decodeArg_natTerm ha, decodeArg_natTerm hb]
      simp [nat2, hr]
  have hX : Ev R lenv (.const (toKername c)) (EraseProof.mkApps (.const (toKername c)) []) :=
    .axConst hax hR (by decide)
  exact ax_full_apps hax hR (As := [natTerm a, natTerm b]) (ts := [natTerm a, natTerm b])
    (.cons .prim (.cons .prim .nil)) (by simp) hX rfl hg

/-- `nat2_eval` with arguments that evaluate to the numbers. -/
theorem nat2_eval' {F : Name → Option ConstantInfo} {lenv : GlobalDeclarations} {c : Name}
    {R : Realizer} (hRn : R (toKername c) = natRealizer F (toKername c))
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
    have h63 : natPrims63 c = some (2, fun vs => ((nat2 f).2 vs).bind fun v =>
        if resultBounded v then some v else none) := by
      simp only [natPrims63, show (c == ``Nat.succ) = false by simpa using hns,
        Bool.false_eq_true, ite_false, hp, Option.map_some]
      rfl
    refine ⟨fun ts => do
      let vs ← ts.mapM decodeArg
      let v ← ((nat2 f).2 vs).bind fun v => if resultBounded v then some v else none
      pure (readback F v), ?_, ?_⟩
    · rw [hRn]; simp only [natRealizer, builtin_find c hc, h63, Option.map_some]
    · simp only [List.mapM_cons, List.mapM_nil, decodeArg_natTerm ha, decodeArg_natTerm hb]
      simp [nat2, hr]
  have hX : Ev R lenv (.const (toKername c)) (EraseProof.mkApps (.const (toKername c)) []) :=
    .axConst hax hR (by decide)
  exact ax_full_apps hax hR (As := [A, B]) (ts := [natTerm a, natTerm b])
    (.cons hA (.cons hB .nil)) (by simp) hX rfl hg

theorem readback_bool {pc : PureCtx} {Xc : Name → Prop} (hE : EnvWfX pc Xc) {bi : InductiveId}
    (hbool : indIdOf (findConst pc.decls) ``Bool = some bi) (b : Bool) :
    readback (findConst pc.decls) (boolV b) = .construct bi (if b then 1 else 0) [] := by
  obtain ⟨cf, ct, hf, hfi, hf0, ht, hti, ht1, -⟩ := hE.boolCtors
  unfold indIdOf at hbool
  split at hbool
  · rename_i iv hiv
    simp only [Option.some.injEq] at hbool
    subst hbool
    cases b
    · simp [boolV, readback, ctorTab_of hf (hfi ▸ hiv), hfi, hf0, readbackL, EraseProof.mkApps]
    · simp [boolV, readback, ctorTab_of ht (hti ▸ hiv), hti, ht1, readbackL, EraseProof.mkApps]
  · cases hbool

/-- **`nat`**: the Nat builtins that the translation emits compute on 63-bit integers. -/
theorem natOk_ofR {pc : PureCtx} {Γ : Ctx} {Xc : Name → Prop} {comps : List Component}
    {lenv : GlobalDeclarations} {R : Realizer}
    (hRn : ∀ c ∈ builtinNames, R (toKername c) = natRealizer Γ.F (toKername c))
    (hF : Γ.F = findConst pc.decls) (hE : EnvWfX pc Xc) (hfrag : InFragment comps)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (G : GlobalsEnvX Γ Xc (progOfComps Γ.F comps) lenv) : NatOk Γ R lenv := by
  have hax : ∀ c h, c ∈ builtinNames → Γ.H c h →
      h = .const (toKername c) ∧ lookupConst lenv (toKername c) = some ⟨none⟩ := by
    intro c h hc hh
    have hD : Γ.D c = none := by rw [G.decl]; exact progOfComps_decl_builtin hfrag hc
    have hnc : ∀ ci, Γ.F c = some (.ctorInfo ci) → False := fun ci h =>
      hE.builtinNotCtor c hc ci (hF ▸ h)
    have hns : c ≠ ``Nat.succ := by rintro rfl; simp [builtinNames] at hc
    obtain ⟨-, rfl, hl⟩ := G.prim c h hh hD hnc hns
    exact ⟨rfl, hl⟩
  have hb1 : (1 : Nat) < natBound := by decide
  refine ⟨fun h m hh hm => ?_, fun h m hh hm => ?_, fun h m hh hm => ?_,
    fun ha hs n hha hhs hn => ?_⟩
  · obtain ⟨rfl, hl⟩ := hax ``Nat.add h (by simp [builtinNames]) hh
    have := nat2_eval (F := Γ.F) (c := ``Nat.add) (hRn _ (by simp [builtinNames])) (by simp [builtinNames]) hl (a := m) (b := 1)
      (by omega) hb1 rfl (by simp [resultBounded, hm])
    simpa [readback] using this
  · obtain ⟨rfl, hl⟩ := hax ``Nat.beq h (by simp [builtinNames]) hh
    have := nat2_eval (F := Γ.F) (c := ``Nat.beq) (hRn _ (by simp [builtinNames])) (by simp [builtinNames]) hl (a := m) (b := 0)
      hm (by decide) rfl (by simp [resultBounded, boolV])
    rw [show readback Γ.F _ = _ from hF ▸ readback_bool hE hbool (m == 0)] at this
    simpa using this
  · obtain ⟨rfl, hl⟩ := hax ``Nat.sub h (by simp [builtinNames]) hh
    have := nat2_eval (F := Γ.F) (c := ``Nat.sub) (hRn _ (by simp [builtinNames])) (by simp [builtinNames]) hl (a := m + 1) (b := 1)
      hm hb1 rfl (by simp [resultBounded]; omega)
    simpa [readback] using this
  · -- the split literal: `Nat.shiftLeft hi 62` below `n`, then `Nat.add` of it and `lo`
    obtain ⟨rfl, hla⟩ := hax ``Nat.add ha (by simp [builtinNames]) hha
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
    have hinner := nat2_eval (F := Γ.F) (c := ``Nat.shiftLeft) (hRn _ (by simp [builtinNames])) (by simp [builtinNames]) hls
      (a := n >>> natLimbBits) (b := natLimbBits) hhi' (by unfold natLimbBits natBound; decide) rfl
      (by simp [resultBounded, hhi])
    simp only [readback] at hinner
    have := nat2_eval' (F := Γ.F) (c := ``Nat.add) (hRn _ (by simp [builtinNames])) (by simp [builtinNames]) hla
      (a := n >>> natLimbBits <<< natLimbBits) (b := n % 2 ^ natLimbBits)
      (B := natTerm (n % 2 ^ natLimbBits)) hhi hlo hinner .prim rfl
      (by simp [resultBounded, hsplit, hn])
    have e : readback Γ.F (Val.nat (n >>> natLimbBits <<< natLimbBits + n % 2 ^ natLimbBits +
        if false = true then 1 else 0)) = natTerm n := by
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero, readback, hsplit]
    rw [e] at this
    exact this

/-- **`nat`** for `natRealizer`. -/
theorem natOk_of {pc : PureCtx} {Γ : Ctx} {Xc : Name → Prop} {comps : List Component}
    {lenv : GlobalDeclarations}
    (hF : Γ.F = findConst pc.decls) (hE : EnvWfX pc Xc) (hfrag : InFragment comps)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (G : GlobalsEnvX Γ Xc (progOfComps Γ.F comps) lenv) : NatOk Γ (natRealizer Γ.F) lenv :=
  natOk_ofR (fun _ _ => rfl) hF hE hfrag hbool G

end LcnfProof.Sim.Adequacy
