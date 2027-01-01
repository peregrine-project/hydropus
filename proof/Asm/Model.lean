import Asm.ModelBase

/-!
# The assembly model composed with the morphisms

`asmModel ρ` (`NaturalModel/AsmModel.lean`) interprets a type as a code `c : AU ℓ`: a set-model
carrier and a realizer relation `c.rel` with λ□ terms; `Comp ρ c x t` says that `t` evaluates and
every result is a closed final realizer of `x`; a `Π`-code `api ρ A B` has Kleene realizability.
With `Std ρ` its application is that of `lboxStr ρ.lenv`.

* `codeAsm ρ c : Asm (lboxStr ρ.lenv)`: the realised elements of `c`, realised by the closed final
  realizers of `c`.
* `funOf`: an element of a non-dependent `Π`-code with a realizer, as a map between the
  assemblies of the domain and the codomain; `api_realizes`: a realizer of the element realises
  the map (`Asm.Realizes`).
* `api_transport`: for any applicative morphism `m` out of `lboxStr ρ.lenv` (dependent `Π`): a
  `γ`-image of a realizer of `F`, applied in the target to a `γ`-image of a realizer of `x`,
  returns a `γ`-image of a realizer of `F x`.
* `program_image`: under the side conditions of `morAB`, a λ□ program `tb` with `Comp ρ c x tb`
  compiles to a λpure program whose value realises `x` in the image assembly; at a `Π`-code
  (`program_image_pi`), that value realises `funOf F` between the image assemblies of domain and
  codomain, so it can be applied to the λpure image of every realizer of an argument.
* First-order results: `program_image_fo` reads the conclusion as the relation of pass B with the first-order
  value whose read-back is the realizer.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure LcnfProof.LBEnv LcnfProof.PassB LcnfProof.Impure
open NaturalModel.Asm NaturalModel.SetModel
open NaturalModel.SetModel.Real (RParams Ev Final)

namespace AsmF

universe u

variable (ρ : RParams)

/-- The assembly over λ□ of a code of the assembly model: its realised elements, realised by the
closed final realizers. -/
def codeAsm {ℓ : Nat} (c : AU.{u} ℓ) : Asm.{0, u + 1} (lboxStr ρ.lenv) where
  X := {x : AEl c // ∃ v, c.rel x v ∧ Final ρ v ∧ closedn 0 v = true}
  R x v := c.rel x.1 v ∧ Final ρ v ∧ closedn 0 v = true
  total x := x.2

variable {ρ}

/-- An element of a non-dependent `Π`-code realised by `v`, as a map of realised elements. -/
noncomputable def funOf {ℓ ℓ' : Nat} {A : AU.{u} ℓ} {B : AU.{u} ℓ'} (F : AEl (api ρ A fun _ => B))
    (v : LBTerm) (hF : (api ρ A fun _ => B).rel F v) : (codeAsm ρ A).X → (codeAsm ρ B).X :=
  fun x => ⟨spiEquiv A.car (fun _ => B.car) F x.1, by
    obtain ⟨a, ha, hfa, hca⟩ := x.2
    obtain ⟨⟨w, hw⟩, hall⟩ := hF.2.2 x.1 a hfa hca ha
    obtain ⟨h1, h2, h3⟩ := hall w hw
    exact ⟨w, h3, h1, h2⟩⟩

/-- **A realizer of a `Π`-element realises the map of realised elements.** -/
theorem api_realizes (hρ : Std ρ) {ℓ ℓ' : Nat} {A : AU.{u} ℓ} {B : AU.{u} ℓ'}
    {F : AEl (api ρ A fun _ => B)} {v : LBTerm} (hF : (api ρ A fun _ => B).rel F v) :
    Asm.Realizes (codeAsm ρ A) (codeAsm ρ B) (funOf F v hF) v := by
  rw [Asm.realizes_iff]
  rintro x a ⟨ha, hfa, hca⟩
  obtain ⟨⟨w, hw⟩, hall⟩ := hF.2.2 x.1 a hfa hca ha
  obtain ⟨h1, h2, h3⟩ := hall w hw
  exact ⟨w, hρ.ref hw, h3, h1, h2⟩

/-- **Transport of `Π`-realizers along an applicative morphism** (dependent `Π`). -/
theorem api_transport (hρ : Std ρ) {C : AppStr.{0}} (m : AppMor (lboxStr ρ.lenv) C)
    {ℓ ℓ' : Nat} {A : AU.{u} ℓ} {B : AEl A → AU.{u} ℓ'} {F : AEl (api ρ A B)} {v : LBTerm}
    {v' : C.V} (hF : (api ρ A B).rel F v) (hv : m.γ v v') {x : AEl A} {a : LBTerm} {a' : C.V}
    (ha : A.rel x a) (hfa : Final ρ a) (hca : closedn 0 a = true) (haa : m.γ a a') :
    ∃ r r', C.app v' a' r' ∧ m.γ r r' ∧
      (B x).rel (spiEquiv A.car (fun x => (B x).car) F x) r ∧ Final ρ r ∧ closedn 0 r = true := by
  obtain ⟨⟨w, hw⟩, hall⟩ := hF.2.2 x a hfa hca ha
  obtain ⟨h1, h2, h3⟩ := hall w hw
  obtain ⟨r', hr', hrr⟩ := m.compat hv haa (hρ.ref hw)
  exact ⟨w, r', hr', hrr, h3, h1, h2⟩

/-! ## Programs -/

section Program

variable {tb : LBTerm} {out : PassBOut}
  (hcl : BodiesClosedL ρ.lenv) (hwl : G0.LenvWfix ρ.lenv) (hc : closedn 0 tb = true)
  (hw : G0.wfix tb = true) (hout : passBOut ρ.lenv tb = .ok out) (hin : inputCheck ρ.lenv tb = true)

include hc hw in
/-- **A λ□ program realising `x` at `c` compiles to a λpure program whose value realises `x` in
the image assembly.** -/
theorem program_image (hρ : Std ρ) {ℓ : Nat} {c : AU.{u} ℓ}
    {x : AEl c} (hx : Comp ρ c x tb) :
    ∃ (n : Nat) (w : IVal) (hxr : ∃ v, c.rel x v ∧ Final ρ v ∧ closedn 0 v = true),
      LcnfProof.Impure.evalDecl (progOfDecls out.decls) n LcnfProof.PassB.mainName = .ok w ∧
      ∃ f, Ev ρ tb f ∧ (codeAsm ρ c).R ⟨x, hxr⟩ f ∧ (morAB hcl hwl hout hin).γ f w := by
  obtain ⟨⟨f, hf⟩, hall⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hall f hf
  obtain ⟨n, w, hrun, hγ⟩ := main_image hcl hwl hc hw hout hin (hρ.ref hf)
  exact ⟨n, w, ⟨f, h3, h1, h2⟩, hrun, f, hf, ⟨h3, h1, h2⟩, hγ⟩

include hc hw in
/-- The same in the image assembly, when it is defined (`Covered`): `w` realises `x` there. -/
theorem program_image_asm (hρ : Std ρ) {ℓ : Nat}
    {c : AU.{u} ℓ} (hcov : (morAB hcl hwl hout hin).Covered
      (codeAsm ρ c)) {x : AEl c} (hx : Comp ρ c x tb) :
    ∃ (n : Nat) (w : IVal) (hxr : ∃ v, c.rel x v ∧ Final ρ v ∧ closedn 0 v = true),
      LcnfProof.Impure.evalDecl (progOfDecls out.decls) n LcnfProof.PassB.mainName = .ok w ∧
      ((morAB hcl hwl hout hin).asm (codeAsm ρ c) hcov).R
        ⟨x, hxr⟩ w := by
  obtain ⟨n, w, hxr, hrun, f, -, hR, hγ⟩ := program_image hcl hwl hc hw hout hin hρ hx
  exact ⟨n, w, hxr, hrun, f, hR, hγ⟩

include hc hw in
/-- **Function-typed programs**: at a non-dependent `Π`-code, the λpure value realises the map
`funOf F` between the image assemblies of domain and codomain. -/
theorem program_image_pi (hρ : Std ρ) {ℓ ℓ' : Nat}
    {A : AU.{u} ℓ} {B : AU.{u} ℓ'}
    (hA : (morAB hcl hwl hout hin).Covered (codeAsm ρ A))
    (hB : (morAB hcl hwl hout hin).Covered (codeAsm ρ B))
    {F : AEl (api ρ A fun _ => B)} (hx : Comp ρ (api ρ A fun _ => B) F tb) :
    ∃ (n : Nat) (w : IVal) (f : LBTerm) (hF : (api ρ A fun _ => B).rel F f), Ev ρ tb f ∧
      LcnfProof.Impure.evalDecl (progOfDecls out.decls) n LcnfProof.PassB.mainName = .ok w ∧
      Asm.Realizes ((morAB hcl hwl hout hin).asm (codeAsm ρ A) hA)
        ((morAB hcl hwl hout hin).asm (codeAsm ρ B) hB)
        (funOf F f hF) w := by
  obtain ⟨n, w, _hxr, hrun, f, hf, hR, hγ⟩ := program_image hcl hwl hc hw hout hin hρ hx
  exact ⟨n, w, f, hR.1, hf, hrun,
    (morAB hcl hwl hout hin).asm_realizes hA hB hγ (api_realizes hρ hR.1)⟩

include hcl hwl hc hw hout hin in
/-- **First-order results**: when the realizer of `x` is first order (`FOTerm`), the λpure value is
`PassBRel`-related to the first-order λ□env value whose read-back is that realizer. -/
theorem program_image_fo (hρ : Std ρ) {ℓ : Nat}
    {c : AU.{u} ℓ} {x : AEl c} (hx : Comp ρ c x tb)
    (hfo : ∀ f, Ev ρ tb f → FOTerm f) :
    ∃ n w, LcnfProof.Impure.evalDecl (progOfDecls out.decls) n LcnfProof.PassB.mainName = .ok w ∧
      ∃ f, c.rel x f ∧ ∃ rv, FOVal rv ∧ rbE rv = f ∧ Pipeline.PassBRel ρ.lenv rv w := by
  obtain ⟨n, w, _hxr, hrun, f, hf, hR, hγ⟩ := program_image hcl hwl hc hw hout hin hρ hx
  exact ⟨n, w, hrun, f, hR.1, fo_image (hfo f hf) hγ⟩

end Program

end AsmF
