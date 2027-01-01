import Asm.ModelBase

/-!
# The weak form of back-end correctness

A back end is stated over application structures with a program (`RunStr`): an application structure and
the results of the main term. A pass is an applicative morphism that carries every result of the
source program to a related result of the target program (`RunMor`). The target needs no
combinators and no pairing, and no morphism of realizability models is asked for.

* `RunMor.comp`: passes compose, so a chain of passes is one `RunMor`.
* `RunMor.realizes`, `RunMor.realizes_map`: a source program that realises an element, or a map, compiles
  to a target program with a result that realises it in the image assembly.
* `RunMor.realizes_all`, `Asm.Realizes.all`: when the target is deterministic, every result of the
  target has this property. The source has a result by hypothesis, so no reflection condition on the
  morphism is needed for this direction.
* `AppMor.realizes_iff_asm`: with reflection, realizers of maps correspond exactly, for values in the image of the
  morphism; target functions that are no image of a source value are not covered.
* `runAB`: the change of semantics and pass B, as a `RunMor` from λ□ to λpure.
* `backend_weak`, `backend_weak_all`, `realisesVia_app`: for any further pass `m` out of λpure, a λ□ program
  with `Comp ρ c x tb` compiles to a target program whose result realises `x` through the composite, and at
  a `Π`-code this result can be applied to the image of every realizer of an argument.
* `erased_weak`: the same for the output of the eraser. The side conditions of the passes are
  discharged by `erase_side`; `Comp ρ c x tb`, that the emitted term realises the source, remains a
  premise.
-/

universe u v w

/-- An application structure with a program, given by the results of its main term. -/
structure RunStr where
  /-- The application structure. -/
  str : AppStr.{u}
  /-- `Res v`: the main term returns `v`. -/
  Res : str.V → Prop

/-- The main term has at most one result. -/
def RunStr.Det (P : RunStr.{u}) : Prop := ∀ {v v' : P.str.V}, P.Res v → P.Res v' → v = v'

/-- **A pass in the weak form**: an applicative morphism that carries the results of the source
program to results of the target program. -/
structure RunMor (P : RunStr.{u}) (Q : RunStr.{v}) extends AppMor P.str Q.str where
  /-- Every result of the source has a related result of the target. -/
  run : ∀ {f}, P.Res f → ∃ w, Q.Res w ∧ γ f w

/-- When application in the target is deterministic, every result of applying a realizer of a map
realises the value of the map. -/
theorem Asm.Realizes.all {B : AppStr.{v}} (hB : B.Det) {X Y : Asm.{v, w} B} {f : X.X → Y.X} {r : B.V}
    (h : Asm.Realizes X Y f r) {x : X.X} {a b : B.V} (ha : X.R x a) (hb : B.app r a b) :
    Y.R (f x) b := by
  obtain ⟨b', hb', hR⟩ := Asm.realizes_iff.mp h x a ha
  exact hB hb' hb ▸ hR

namespace AppMor

variable {A : AppStr.{u}} {B : AppStr.{v}}

/-- Every result of the target on related values is related to a result of the source. -/
def Reflects (m : AppMor A B) : Prop :=
  ∀ {f f' a a' r'}, m.γ f f' → m.γ a a' → B.app f' a' r' → ∃ r, A.app f a r ∧ m.γ r r'

/-- The realizers of `Y` are closed under having a common image. -/
def Saturated (m : AppMor A B) (Y : Asm.{u, w} A) : Prop :=
  ∀ {y r s r'}, Y.R y r → m.γ r r' → m.γ s r' → Y.R y s

/-- **Exactness on compiled realizers**: when `m` reflects application, a source value realises a map exactly when
its image realises it in the image assemblies. -/
theorem realizes_iff_asm (m : AppMor A B) (hr : m.Reflects) {X Y : Asm.{u, w} A} (hX : m.Covered X)
    (hY : m.Covered Y) (hdom : ∀ x a, X.R x a → m.Dom a) (hs : m.Saturated Y) {f : X.X → Y.X} {t : A.V} {t' : B.V}
    (ht : m.γ t t') : Asm.Realizes X Y f t ↔ Asm.Realizes (m.asm X hX) (m.asm Y hY) f t' := by
  refine ⟨m.asm_realizes hX hY ht, fun h => Asm.realizes_iff.mpr fun x a ha => ?_⟩
  obtain ⟨a', haa⟩ := hdom x a ha
  obtain ⟨b', hb, c, hc, hcb⟩ := Asm.realizes_iff.mp h x a' ⟨a, ha, haa⟩
  obtain ⟨r, hra, hrb⟩ := hr ht haa hb
  exact ⟨r, hra, hs hc hcb hrb⟩

end AppMor

namespace RunMor

variable {P : RunStr.{u}} {Q : RunStr.{v}} {S : RunStr.{w}}

/-- The identity pass. -/
def id (P : RunStr.{u}) : RunMor P P where
  toAppMor := AppMor.id P.str
  run h := ⟨_, h, rfl⟩

/-- Composition of passes. -/
def comp (m : RunMor P Q) (n : RunMor Q S) : RunMor P S where
  toAppMor := m.toAppMor.comp n.toAppMor
  run h :=
    let ⟨_, hw, hγ⟩ := m.run h
    let ⟨z, hz, hγ'⟩ := n.run hw
    ⟨z, hz, _, hγ, hγ'⟩

/-- **Realizers of elements**: a source program with a result that realises `x` compiles to a target
program with a result that realises `x` in the image assembly. -/
theorem realizes (m : RunMor P Q) {X : Asm.{u, w} P.str} (hX : m.toAppMor.Covered X) {x : X.X} {f : P.str.V}
    (hf : P.Res f) (hx : X.R x f) : ∃ r, Q.Res r ∧ (m.toAppMor.asm X hX).R x r := by
  obtain ⟨r, hr, hγ⟩ := m.run hf
  exact ⟨r, hr, f, hx, hγ⟩

/-- **Realizers of maps.** -/
theorem realizes_map (m : RunMor P Q) {X Y : Asm.{u, w} P.str} (hX : m.toAppMor.Covered X)
    (hY : m.toAppMor.Covered Y) {g : X.X → Y.X} {f : P.str.V} (hf : P.Res f) (hg : Asm.Realizes X Y g f) :
    ∃ r, Q.Res r ∧ Asm.Realizes (m.toAppMor.asm X hX) (m.toAppMor.asm Y hY) g r := by
  obtain ⟨r, hr, hγ⟩ := m.run hf
  exact ⟨r, hr, m.toAppMor.asm_realizes hX hY hγ hg⟩

/-- **Every result of a deterministic target is the image of the source result.** -/
theorem run_all (m : RunMor P Q) (hQ : Q.Det) {f : P.str.V} (hf : P.Res f) {r : Q.str.V} (hr : Q.Res r) :
    m.γ f r := by
  obtain ⟨r', hr', hγ⟩ := m.run hf
  exact hQ hr' hr ▸ hγ

/-- Every result of a deterministic target realises `x`. -/
theorem realizes_all (m : RunMor P Q) (hQ : Q.Det) {X : Asm.{u, w} P.str} (hX : m.toAppMor.Covered X) {x : X.X}
    {f : P.str.V} (hf : P.Res f) (hx : X.R x f) {r : Q.str.V} (hr : Q.Res r) :
    (m.toAppMor.asm X hX).R x r :=
  ⟨f, hx, m.run_all hQ hf hr⟩

end RunMor

open Lean Lean.Compiler.LCNF EraseProof Erasure LcnfProof.LBEnv LcnfProof.PassB LcnfProof.Impure
open NaturalModel.Asm NaturalModel.SetModel
open NaturalModel.SetModel.Real (RParams Ev Final)
open Metalean (Defeq)

namespace AsmF

/-! ## The passes down to λpure -/

/-- A λ□ program: the environment `lenv` with the main term `tb`. -/
abbrev lboxRun (lenv : GlobalDeclarations) (tb : LBTerm) : RunStr.{0} where
  str := lboxStr lenv
  Res f := IRSem.LBox.Ref lenv tb f

/-- A λpure program with its main declaration. -/
abbrev pureRun (P : IProg) : RunStr.{0} where
  str := pureStr P
  Res w := ∃ n, LcnfProof.Impure.evalDecl P n LcnfProof.PassB.mainName = .ok w

/-- Application of λpure is deterministic. -/
theorem pureStr_det (P : IProg) : (pureStr P).Det := by
  rintro f a v v' ⟨n, h⟩ ⟨n', h'⟩
  have e := (LcnfProof.Impure.applyVal_mono h (Nat.le_max_left n n')).symm.trans
    (LcnfProof.Impure.applyVal_mono h' (Nat.le_max_right n n'))
  cases e
  rfl

/-- A λpure program has at most one result. -/
theorem pureRun_det (P : IProg) : (pureRun P).Det := IRSem.Pure.ref_det

/-- **The change of semantics and pass B, as one pass in the weak form.** -/
def runAB {lenv : GlobalDeclarations} {tb : LBTerm} {out : PassBOut} (hcl : BodiesClosedL lenv)
    (hwl : G0.LenvWfix lenv) (hc : closedn 0 tb = true) (hw : G0.wfix tb = true)
    (hout : passBOut lenv tb = .ok out) (hin : inputCheck lenv tb = true) :
    RunMor (lboxRun lenv tb) (pureRun (progOfDecls out.decls)) where
  toAppMor := morAB hcl hwl hout hin
  run h :=
    let ⟨n, w, hrun, hγ⟩ := main_image hcl hwl hc hw hout hin h
    ⟨w, ⟨n, hrun⟩, hγ⟩

/-! ## Realizers of the assembly model in a target -/

/-- `w` realises `x` through `m`: it is an `m`-image of a closed final realizer of `x`. -/
def RealisesVia (ρ : RParams) {C : AppStr.{v}} (m : AppMor (lboxStr ρ.lenv) C) {ℓ : Nat} (c : AU.{u} ℓ)
    (x : AEl c) (w : C.V) : Prop :=
  ∃ f, c.rel x f ∧ Final ρ f ∧ closedn 0 f = true ∧ m.γ f w

/-- **Application** (dependent `Π`): a target realizer of `F` applied to a target realizer of `y` returns a
target realizer of `F y`. -/
theorem realisesVia_app {ρ : RParams} (hρ : Std ρ) {C : AppStr.{v}}
    (m : AppMor (lboxStr ρ.lenv) C) {ℓ ℓ' : Nat} {A : AU.{u} ℓ} {B : AEl A → AU.{u} ℓ'}
    {F : AEl (api ρ A B)} {w a : C.V} (hF : RealisesVia ρ m (api ρ A B) F w) {y : AEl A}
    (ha : RealisesVia ρ m A y a) :
    ∃ r, C.app w a r ∧ RealisesVia ρ m (B y) (spiEquiv A.car (fun y => (B y).car) F y) r := by
  obtain ⟨f, hf, -, -, hγ⟩ := hF
  obtain ⟨t, ht, hft, hct, hγ'⟩ := ha
  obtain ⟨⟨z, hz⟩, hall⟩ := hf.2.2 y t hft hct ht
  obtain ⟨h1, h2, h3⟩ := hall z hz
  obtain ⟨r, hr, hγr⟩ := m.compat hγ hγ' (hρ.ref hz)
  exact ⟨r, hr, z, h3, h1, h2, hγr⟩

/-- **The weak form for a pass out of λ□**: a program that computes a realizer of `x` compiles to a program
with a result that realises `x`. -/
theorem comp_run {ρ : RParams} (hρ : Std ρ) {tb : LBTerm} {Q : RunStr.{v}}
    (m : RunMor (lboxRun ρ.lenv tb) Q) {ℓ : Nat} {c : AU.{u} ℓ} {x : AEl c} (hx : Comp ρ c x tb) :
    ∃ w, Q.Res w ∧ RealisesVia ρ m.toAppMor c x w := by
  obtain ⟨⟨f, hf⟩, hall⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hall f hf
  obtain ⟨w, hw, hγ⟩ := m.run (hρ.ref hf)
  exact ⟨w, hw, f, h3, h1, h2, hγ⟩

section Backend

variable {ρ : RParams} {tb : LBTerm} {out : PassBOut} (hcl : BodiesClosedL ρ.lenv)
  (hwl : G0.LenvWfix ρ.lenv) (hc : closedn 0 tb = true) (hw : G0.wfix tb = true)
  (hout : passBOut ρ.lenv tb = .ok out) (hin : inputCheck ρ.lenv tb = true)

/-- **Back-end correctness in the weak form**, for any pass `m` (or chain of passes) out of λpure. -/
theorem backend_weak (hρ : Std ρ) {Q : RunStr.{v}}
    (m : RunMor (pureRun (progOfDecls out.decls)) Q) {ℓ : Nat} {c : AU.{u} ℓ} {x : AEl c}
    (hx : Comp ρ c x tb) :
    ∃ w, Q.Res w ∧ RealisesVia ρ ((runAB hcl hwl hc hw hout hin).comp m).toAppMor c x w :=
  comp_run hρ _ hx

/-- With a deterministic target, every result realises `x`. -/
theorem backend_weak_all (hρ : Std ρ) {Q : RunStr.{v}} (hQ : Q.Det)
    (m : RunMor (pureRun (progOfDecls out.decls)) Q) {ℓ : Nat} {c : AU.{u} ℓ} {x : AEl c}
    (hx : Comp ρ c x tb) {w : Q.str.V} (hr : Q.Res w) :
    RealisesVia ρ ((runAB hcl hwl hc hw hout hin).comp m).toAppMor c x w := by
  obtain ⟨w', hw', h⟩ := backend_weak hcl hwl hc hw hout hin hρ m hx
  exact hQ hw' hr ▸ h

end Backend

/-- **The output of the eraser**: if the emitted term computes a realizer of `x`, then its compilation by
pass B and any further pass `m` has a result that realises `x`. The premise `hx` is the link to the eraser. -/
theorem erased_weak {P decls : List ConstantInfo} {ζ : Metalean.Sigs}
    {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig} {lps : List Name}
    {e : Expr} {t : Metalean.Expr ζ lps.length 0} {ρ : RParams} {tb : LBTerm} {inl : List Kername}
    {out : PassBOut}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P) (he : TrM E B lps .nil List.nil e t)
    (hty : ∃ T, E[.nil] ⊢ t : T) (hfrag : collectDeps view cfg e = .ok decls)
    (hrun : eraseEntry view cfg e = pure (.untyped ρ.lenv (some tb), inl))
    (hout : passBOut ρ.lenv tb = .ok out) (hρ : Std ρ) {ℓ : Nat} {c : AU.{u} ℓ}
    {x : AEl c} (hx : Comp ρ c x tb) {Q : RunStr.{v}}
    (m : RunMor (pureRun (progOfDecls out.decls)) Q) :
    ∃ (hcl : BodiesClosedL ρ.lenv) (hwl : G0.LenvWfix ρ.lenv) (hc : closedn 0 tb = true)
      (hw : G0.wfix tb = true) (hin : inputCheck ρ.lenv tb = true) (w : Q.str.V),
      Q.Res w ∧ RealisesVia ρ ((runAB hcl hwl hc hw hout hin).comp m).toAppMor c x w := by
  obtain ⟨hcl, hwl, hc, hw, hin⟩ := erase_side henv hwf hview hpre he hty hfrag hrun
  exact ⟨hcl, hwl, hc, hw, hin, backend_weak hcl hwl hc hw hout hin hρ m hx⟩

end AsmF
