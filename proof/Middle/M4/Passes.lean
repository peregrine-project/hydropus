import Middle.M4.KnownSim
import Middle.M4.UncurrySim
import Middle.M4.DeadSim
import Middle.M4.GlobSim
import E2E.CompositeNat

/-!
# The λpure passes over pass B's programs with `Nat` builtins

Each pass is a `Pass PureNL PureNL` (`PureNL`: pass B's λpure declarations run in
`LcnfProof.PassB.N.progOfDecls ds = progP natPrimsB ds`), correct by the simulations of this
directory instantiated at `natPrimsB` (`natPrimsB_num`, `natPrimsB_uprims`):

* `knownPassN`: the known calls (`knownDs`);
* `uncurryPassN spec`: the uncurrying (`spec = false`) and fixpoint lifting (`spec = true`)
  over the program with builtins (`uncurryDsP natPrimsB spec`);
* `deadPassN`: the dead lets (`deadDs`);
* `globPassN`: the constants as shared values over the program with builtins
  (`globDsP natPrimsB`).

`pureM4 = knownPassN ≫ₚ uncurryPassN false ≫ₚ uncurryPassN true ≫ₚ deadPassN ≫ₚ globPassN`,
`m4Ds ds` its output. Every value relation is the identity on numbers (`RelM4.num`).
-/

open Lean Lean.Compiler.LCNF
open Pipeline E2E.NatE2E

namespace Middle.M4

open LcnfProof.Impure

/-- Pass B's `Nat` builtins. -/
abbrev PB : Prims := LcnfProof.PassB.N.natPrimsB

theorem progOfDecls_eq (ds : Array (Decl .impure)) :
    LcnfProof.PassB.N.progOfDecls ds = progP PB ds := rfl

/-- Known calls on programs with `Nat` builtins. -/
def knownPassN : Pass PureNL PureNL where
  Err := Empty
  compile ds := .ok (Middle.Known.knownDs ds)
  check _ := true
  Rel ds w w' := Middle.Known.VR (Middle.Known.arOf ds) w w'
  correct := by
    intro ds q w _ hq hw
    cases hq
    obtain ⟨n, hn⟩ := hw
    obtain ⟨w', e, hr⟩ := Known.knownDs_evalDecl natPrimsB_num (pr := PB) hn
    exact ⟨w', ⟨n, e⟩, hr⟩

/-- Uncurrying (`spec = false`) and fixpoint lifting (`spec = true`) on programs with `Nat`
builtins. -/
def uncurryPassN (spec : Bool) : Pass PureNL PureNL where
  Err := Empty
  compile ds := .ok (Uncurry.uncurryDsP PB spec ds)
  check _ := true
  Rel ds w w' := Middle.Uncurry.VR (progP PB ds) (Uncurry.stabOfP PB spec ds) w w'
  correct := by
    intro ds q w _ hq hw
    cases hq
    obtain ⟨n, hn⟩ := hw
    obtain ⟨w', e, hr⟩ := Uncurry.uncurryDs_evalDecl Uncurry.natPrimsB_uprims (pr := PB)
      (spec := spec) hn
    exact ⟨w', ⟨n, e⟩, hr⟩

/-- Dead lets on programs with `Nat` builtins. -/
def deadPassN : Pass PureNL PureNL where
  Err := Empty
  compile ds := .ok (Middle.Dead.deadDs ds)
  check _ := true
  Rel ds w w' := Dead.VD (Middle.Dead.dropOf ds) (Middle.Dead.maxLets ds) w w'
  correct := by
    intro ds q w _ hq hw
    cases hq
    obtain ⟨n, hn⟩ := hw
    obtain ⟨w', e, hr⟩ := Dead.deadDs_evalDecl natPrimsB_num (pr := PB) hn
    exact ⟨w', ⟨n, e⟩, hr⟩

/-- Constants as shared values on programs with `Nat` builtins. -/
def globPassN : Pass PureNL PureNL where
  Err := Empty
  compile ds := .ok (Glob.globDsP PB ds)
  check _ := true
  Rel ds w w' := Glob.GRel PB ds w w'
  correct := by
    intro ds q w _ hq hw
    cases hq
    obtain ⟨n, hn⟩ := hw
    obtain ⟨m, w', e, hr⟩ := Glob.globDs_evalDecl natPrimsB_num (pr := PB) hn
    exact ⟨w', ⟨m, e⟩, hr⟩

/-- The λpure passes on programs with `Nat` builtins. -/
def pureM4 : Pass PureNL PureNL :=
  knownPassN.comp ((uncurryPassN false).comp ((uncurryPassN true).comp
    (deadPassN.comp globPassN)))

/-- The declarations after the λpure passes. -/
def m4Ds (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  Glob.globDsP PB (Middle.Dead.deadDs (Uncurry.uncurryDsP PB true
    (Uncurry.uncurryDsP PB false (Middle.Known.knownDs ds))))

theorem pureM4_compile (ds : Array (Decl .impure)) : pureM4.compile ds = .ok (m4Ds ds) :=
  Pass.comp_compile_ok.mpr ⟨_, rfl, Pass.comp_compile_ok.mpr ⟨_, rfl,
    Pass.comp_compile_ok.mpr ⟨_, rfl, Pass.comp_compile_ok.mpr ⟨_, rfl, rfl⟩⟩⟩⟩

theorem pureM4_check (ds : Array (Decl .impure)) : pureM4.check ds = true :=
  Pass.comp_check_of (A := knownPassN) rfl rfl
    (Pass.comp_check_of (A := uncurryPassN false) rfl rfl
      (Pass.comp_check_of (A := uncurryPassN true) rfl rfl
        (Pass.comp_check_of (A := deadPassN) (B := globPassN) rfl rfl rfl)))

/-- The relation of the λpure passes at the intermediate programs. -/
def RelM4 (ds : Array (Decl .impure)) (w w₅ : IVal) : Prop :=
  ∃ w₁ w₂ w₃ w₄, Middle.Known.VR (Middle.Known.arOf ds) w w₁ ∧
    Middle.Uncurry.VR (progP PB (Middle.Known.knownDs ds))
      (Uncurry.stabOfP PB false (Middle.Known.knownDs ds)) w₁ w₂ ∧
    Middle.Uncurry.VR (progP PB (Uncurry.uncurryDsP PB false (Middle.Known.knownDs ds)))
      (Uncurry.stabOfP PB true (Uncurry.uncurryDsP PB false (Middle.Known.knownDs ds))) w₂ w₃ ∧
    Dead.VD (Middle.Dead.dropOf (Uncurry.uncurryDsP PB true
      (Uncurry.uncurryDsP PB false (Middle.Known.knownDs ds))))
      (Middle.Dead.maxLets (Uncurry.uncurryDsP PB true
      (Uncurry.uncurryDsP PB false (Middle.Known.knownDs ds)))) w₃ w₄ ∧
    Glob.GRel PB (Middle.Dead.deadDs (Uncurry.uncurryDsP PB true
      (Uncurry.uncurryDsP PB false (Middle.Known.knownDs ds)))) w₄ w₅

theorem pureM4_rel {ds : Array (Decl .impure)} {w w' : IVal} (h : pureM4.Rel ds w w') :
    RelM4 ds w w' := by
  obtain ⟨q₁, w₁, hq₁, h₁, q₂, w₂, hq₂, h₂, q₃, w₃, hq₃, h₃, q₄, w₄, hq₄, h₄, h₅⟩ := h
  cases hq₁; cases hq₂; cases hq₃; cases hq₄
  exact ⟨w₁, w₂, w₃, w₄, h₁, h₂, h₃, h₄, h₅⟩

/-- **The λpure passes keep a number.** -/
theorem RelM4.num {ds : Array (Decl .impure)} {x : Nat} {w : IVal} (h : RelM4 ds (.num x) w) :
    w = .num x := by
  obtain ⟨w₁, w₂, w₃, w₄, h₁, h₂, h₃, h₄, h₅⟩ := h
  cases h₁; cases h₂; cases h₃; cases h₄
  unfold Glob.GRel at h₅
  split at h₅
  · cases h₅; rfl
  · exact h₅

end Middle.M4
