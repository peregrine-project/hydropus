import LcnfProof.Sim.Global

/-!
# The builtins under `natRealizer`

`GlobalsEnv`: the facts about the translated environment of `GlobalsOk`, without the realizer.
`GlobalsEnv.globalsOk`: for the program `progOfComps` and the realizer `natRealizer`, they give
`GlobalsOk`. The realizer computes `natPrims63` on the decoded arguments and reads the result
back; a builtin's result is a number below `2 ^ 63`, a `Bool`, or a `Decidable` value
(`natPrims_shape`), and its readback is related to it (`V_readback_res`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure.FromLCNF

namespace LcnfProof.Sim

/-- `natRealizer` finds a builtin by its kername. -/
theorem builtin_find : ∀ c ∈ builtinNames,
    builtinNames.find? (fun n => toKername n == toKername c) = some c := by
  decide

/-- The builtins with a `Bool` or `Decidable` result. -/
def boolBuiltins : List Name :=
  [``Nat.beq, ``Nat.ble, ``Nat.blt, ``Nat.decEq, ``Nat.decLt, ``Nat.decLe]

/-- The builtins with a `Decidable` result. -/
def decBuiltins : List Name := [``Nat.decEq, ``Nat.decLt, ``Nat.decLe]

/-- The results of the builtin `c`: a number, a `Bool` (`c ∈ boolBuiltins`), or a `Decidable`
(`c ∈ decBuiltins`). -/
def ResOk (c : Name) (v : Val) : Prop :=
  (∃ m, v = .nat m) ∨ (∃ b, v = boolV b ∧ c ∈ boolBuiltins) ∨
    (∃ b, v = decV b ∧ c ∈ boolBuiltins ∧ c ∈ decBuiltins)

theorem natPrims_shape {c : Name} {ar : Nat} {f : List Val → Option Val}
    (h : natPrims false c = some (ar, f)) :
    0 < ar ∧ ∀ vs r, f vs = some r → (∀ v ∈ vs, ∃ a, v = .nat a) ∧ ResOk c r := by
  unfold natPrims at h
  split at h <;> (try cases h) <;>
    refine ⟨by decide, fun vs r hf => ?_⟩ <;>
    simp only [nat2, nat1] at hf <;>
    split at hf <;> (try cases hf) <;>
    refine ⟨by simp, ?_⟩ <;>
    first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr (Or.inl ⟨_, rfl, by simp [boolBuiltins]⟩)
      | exact Or.inr (Or.inr ⟨_, rfl, by simp [boolBuiltins], by simp [decBuiltins]⟩)

theorem decodeArg_natTerm {m : Nat} (h : m < natBound) : decodeArg (natTerm m) = some (.nat m) := by
  simp only [decodeArg, natTerm, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by simpa [natBound] using h)]

section
variable {Γ : Ctx} {Xc : Name → Prop}

theorem decode_nats : ∀ {vs : List Val} {ts : List LBTerm}, VLX Γ Xc vs ts →
    (∀ v ∈ vs, ∃ a, v = .nat a) → ts.mapM decodeArg = some vs
  | _, _, .nil, _ => rfl
  | _, _, .cons hv hl, h => by
    obtain ⟨a, rfl⟩ := h _ (.head _)
    obtain ⟨rfl, hb⟩ := hv.nat_inv
    rw [List.mapM_cons, decodeArg_natTerm hb, decode_nats hl (fun v hv => h v (.tail _ hv))]
    rfl

theorem V_readback_bool {lenv : GlobalDeclarations} (henv : EnvOk Γ lenv)
    (hf : Γ.C ``Bool.false) (ht : Γ.C ``Bool.true) (b : Bool) :
    VX Γ Xc (boolV b) (readback Γ.F (boolV b)) := by
  cases b
  · simp only [boolV, Bool.false_eq_true, ite_false, readback, henv.boolFalse, readbackL]
    exact .ctor (by decide) (by decide) henv.boolFalse hf rfl .nil
  · simp only [boolV, ite_true, readback, henv.boolTrue, readbackL]
    exact .ctor (by decide) (by decide) henv.boolTrue ht rfl .nil

theorem V_readback_res {lenv : GlobalDeclarations} (henv : EnvOk Γ lenv)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2)) {c : Name}
    (hC : c ∈ boolBuiltins → Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧
      (c ∈ decBuiltins → Γ.C ``Decidable.intro)) {r : Val}
    (hr : ResOk c r) (hb : resultBounded r = true) : VX Γ Xc r (readback Γ.F r) := by
  rcases hr with ⟨m, rfl⟩ | ⟨b, rfl, hcb⟩ | ⟨b, rfl, hcb, hcd⟩
  · simp only [resultBounded, decide_eq_true_eq] at hb
    exact .nat hb
  · exact V_readback_bool henv (hC hcb).1 (hC hcb).2.1 b
  · obtain ⟨ind, cidx, htab⟩ := hdec
    simp only [decV, readback, htab, readbackL]
    exact .ctor (by decide) (by decide) htab ((hC hcb).2.2 hcd) rfl
      (.cons .erased (.cons (V_readback_bool henv (hC hcb).1 (hC hcb).2.1 b) (.cons .erased .nil)))

end

/-- The facts about the translated environment that global calls need, for the realizer
`natRealizer`:
* `decl`, `arity`: `Γ.D` and `Γ.Ar` are the declarations and builtin arities of the program;
* `code`: the head of a declaration with code is its translation (`DeclHead`: a constant bound to
  the λ-abstraction of a translation of the code, or the member of the fixpoint of its component
  whose unfolding is one);
* `prim`: the head of a global name without code, other than a constructor and `Nat.succ`, is a
  builtin's axiom `toKername c` (an environment entry `⟨none⟩`);
* `decidable`: `Decidable.intro` has one parameter and two fields (the readback of the results of
  `Nat.decEq`, `Nat.decLt`, `Nat.decLe`);
* `resC`: the constructors of `Bool` and `Decidable` are in `Γ.C` when a builtin with such a
  result is reached. -/
structure GlobalsEnvX (Γ : Ctx) (Xc : Name → Prop) (P : Prog) (lenv : GlobalDeclarations) : Prop where
  decl : ∀ c, Γ.D c = P.decl? c
  arity : ∀ c, Γ.Ar c = (P.prim? c).map (·.1)
  code : ∀ c h d body, Γ.H c h → Γ.D c = some d → d.value = .code body →
    DeclHeadX Γ Xc lenv (declParams d) body h
  prim : ∀ c h, Γ.H c h → Γ.D c = none → (∀ ci, Γ.F c = some (.ctorInfo ci) → False) →
    c ≠ ``Nat.succ →
    c ∈ builtinNames ∧ h = .const (toKername c) ∧ lookupConst lenv (toKername c) = some ⟨none⟩
  decidable : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2)
  /-- The constructors of the results of the builtins that the program reaches are in `Γ.C`. -/
  resC : ∀ c h, Γ.H c h → Γ.D c = none → c ∈ boolBuiltins →
    Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro)

/-- `GlobalsOkX` for a realizer `R` that computes the builtins as `natRealizer` does. -/
theorem GlobalsEnvX.globalsOkR {Γ : Ctx} {Xc : Name → Prop} {comps : List Component}
    {lenv : GlobalDeclarations} {R : Realizer}
    (hR : ∀ c ∈ builtinNames, R (toKername c) = natRealizer Γ.F (toKername c))
    (henv : EnvOk Γ lenv) (hg : GlobalsEnvX Γ Xc (progOfComps Γ.F comps) lenv) :
    GlobalsOkX Γ Xc (progOfComps Γ.F comps) R lenv where
  decl := hg.decl
  arity := hg.arity
  code := hg.code
  prim := by
    intro c h hh hd hnc hns
    obtain ⟨hmem, rfl, hax⟩ := hg.prim c h hh hd hnc hns
    obtain ⟨⟨ar, f0⟩, hf0⟩ := Option.isSome_iff_exists.1 ((natPrims_isSome_iff c).2 hmem)
    obtain ⟨har, hshape⟩ := natPrims_shape hf0
    have hns' : (c == ``Nat.succ) = false := beq_false_of_ne hns
    let f : List Val → Option Val := fun vs =>
      (f0 vs).bind fun v => if resultBounded v then some v else none
    refine ⟨ar, f, toKername c, fun ts => do
        let vs ← ts.mapM decodeArg
        let v ← f vs
        pure (readback Γ.F v), ?_, har, rfl, hax, ?_, ?_⟩
    · simp only [progOfComps, natPrims63, hns', hf0, Bool.false_eq_true, ite_false, Option.map_some]
      rfl
    · rw [hR c hmem]
      simp only [natRealizer, builtin_find c hmem, natPrims63, hns', hf0]
      rfl
    · intro vs ts r hvl _ hfr
      simp only [f, Option.bind_eq_some_iff] at hfr
      obtain ⟨r0, hr0, hb⟩ := hfr
      split at hb
      · rename_i hbd
        cases hb
        obtain ⟨hnats, hres⟩ := hshape vs _ hr0
        refine ⟨readback Γ.F r, ?_, V_readback_res henv hg.decidable (hg.resC c _ hh hd) hres hbd⟩
        simp [f, decode_nats hvl hnats, hr0, hbd]
      · cases hb

/-- `GlobalsEnvX` without extern constructors. -/
abbrev GlobalsEnv (Γ : Ctx) := GlobalsEnvX Γ noX

theorem GlobalsEnvX.globalsOk {Γ : Ctx} {Xc : Name → Prop} {comps : List Component}
    {lenv : GlobalDeclarations}
    (henv : EnvOk Γ lenv) (hg : GlobalsEnvX Γ Xc (progOfComps Γ.F comps) lenv) :
    GlobalsOkX Γ Xc (progOfComps Γ.F comps) (natRealizer Γ.F) lenv :=
  GlobalsEnvX.globalsOkR (fun _ _ => rfl) henv hg

theorem GlobalsEnv.globalsOk {Γ : Ctx} {comps : List Component} {lenv : GlobalDeclarations}
    (henv : EnvOk Γ lenv) (hg : GlobalsEnv Γ (progOfComps Γ.F comps) lenv) :
    GlobalsOk Γ (progOfComps Γ.F comps) (natRealizer Γ.F) lenv :=
  GlobalsEnvX.globalsOk henv hg

end LcnfProof.Sim
