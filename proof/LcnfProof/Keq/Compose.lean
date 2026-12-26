import LcnfProof.Main
import LcnfProof.Keq.Sound
import LcnfProof.Keq.SimVar

/-!
# The composed statements

* `progImpl_of_check`: `checkImpl` (through `checkOpen`) on every declaration of `P` gives
  `ProgImpl`.
* `VRel.firstOrder`: an LCNF value related to a source value is a first-order LCNF value, so the
  main theorem of the LCNF route applies to it.
* `kernelAgrees_of_check`: `checkImpl` on every declaration and the simulation (`Simulation`)
  give `KernelAgrees`.
* `keq_lambdabox`: with `erase_lcnf_correct`, the λ□ output of `#erase_lcnf` evaluates to the
  reading `srcErase σ v []` of the kernel's first-order value `v`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

open Sim

/-- `checkOpen` on every declaration of `P` (fuel `n g`) establishes `ProgImpl`. -/
theorem progImpl_of_check {σ : EvalEnv} {X : Aux} {P : Prog} {kt : Name → Option Expr}
    (n : Name → Nat)
    (h : ∀ g d, P.decl? g = some d → ∃ e body, kt g = some e ∧ d.value = .code body ∧
      checkOpen σ X (n g) [] (d.params.toList.map (·.fvarId)) e body = true) :
    ProgImpl σ X P kt := by
  intro g d hd
  obtain ⟨e, body, hk, hv, hc⟩ := h g d hd
  exact ⟨e, hk, body, hv, checkOpen_sound hc⟩

mutual
/-- A value related to a source value by `VRel` is first-order. -/
theorem VRel.firstOrder {σ : EvalEnv} : ∀ {e : Expr} {w : Val}, VRel σ e w → FirstOrder w
  | _, _, .lit n => .nat n
  | _, _, .zero => .nat 0
  | _, _, .succ _ => .nat _
  | _, _, .erased _ => .erased
  | _, _, .ctor _ _ _ _ hl _ => .ctor _ _ (VRelL.firstOrder hl)
theorem VRelL.firstOrder {σ : EvalEnv} :
    ∀ {es : List Expr} {ws : List Val}, VRelL σ es ws → ∀ w ∈ ws, FirstOrder w
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons h hl => fun w hw => by
    cases hw with
    | head => exact VRel.firstOrder h
    | tail _ hw => exact VRelL.firstOrder hl w hw
end

/-- **The kernel side.** If `checkOpen` accepts every declaration of `P` against its kernel term,
the kernel terms are those that the source evaluation unfolds, the `@[csimp]` table is justified
and the simulation holds, then the `init`-stage code computes the kernel's value of `f`. -/
theorem kernelAgrees_of_check {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {X : Aux}
    {kt : Name → Option Expr} (n : Name → Nat) (hwf : CtorsWF σ)
    (hchk : ∀ g d, P.decl? g = some d → ∃ e body, kt g = some e ∧ d.value = .code body ∧
      checkOpen σ X (n g) [] (d.params.toList.map (·.fvarId)) e body = true)
    (hcs : CsimpOK σ X) (hkt : ∀ g ci e, σ.unfold? g = some (ci, e) → kt g = some e)
    (hsim : Simulation σ C P X kt) (f : Name) : KernelAgrees σ C P f :=
  kernelAgrees_of_simulation hwf hsim (progImpl_of_check n hchk) hcs hkt f

/-- **To λ□, for one declaration.** As `keq_lambdabox`, with the simulation
for `f` alone (`hsimf`) in place of `Simulation` and the checker's hypotheses. -/
theorem keq_lambdabox_of {σ : EvalEnv} {C : Expr → Expr → Prop} (pc : PureCtx)
    (comps : List Component) (f : Name)
    (Γ : Ctx) (hF : Γ.F = findConst pc.decls)
    (hdecls : ∀ c, findDecl σ.decls c = findConst pc.decls c)
    (hwf : CtorsWF σ)
    (hsimf : ∀ v, SrcEval σ C (.const f []) v → FirstOrderValue σ v →
      ∃ fuel w, evalDecl (progOfComps Γ.F comps) fuel f = .ok w ∧ VRel σ v w)
    (hfrag : InFragment comps)
    (hE : Adequacy.EnvWf pc) (hH : Adequacy.HeadsRec Γ comps)
    (hbool : Adequacy.indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = ((progOfComps Γ.F comps).prim? c).map (·.1))
    (hCs : ∀ c, Γ.C c ↔ Adequacy.CtorMet (findConst pc.decls) comps c)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : Adequacy.CompsOk pc comps) (hNP : Adequacy.NoPure comps)
    (hlast : ∃ pre d0, comps = pre ++ [[(f, some d0)]])
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hinj : ∀ n m, Adequacy.KAll pc comps n → Adequacy.KAll pc comps m →
      toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m, Adequacy.KAll pc comps m → mutualBlockKername iv.all ≠ toKername m)
    (hBR : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Adequacy.CtorMet (findConst pc.decls) comps ``Bool.false ∧
      Adequacy.CtorMet (findConst pc.decls) comps ``Bool.true ∧
      (c ∈ decBuiltins → Adequacy.CtorMet (findConst pc.decls) comps ``Decidable.intro))
    (hProp : ∀ m n iv, Adequacy.CompMet (findConst pc.decls) comps m n →
      findConst pc.decls n = some (.inductInfo iv) →
      Erasure.Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] iv.type = .ok false)
    (hTyped : Typed.typeCheck Γ.F comps = true)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws))
    {v : Expr} (hev : SrcEval σ C (.const f []) v) (hfo : FirstOrderValue σ v) :
    ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalP (natRealizer (findConst pc.decls)) defaultFlags lenv main (srcErase σ v []) := by
  obtain ⟨fuel, w, hrun, hrel⟩ := hsimf v hev hfo
  have hrb : srcErase σ v [] = readback (findConst pc.decls) w := by
    rw [srcErase_readback hwf hrel]
    congr 1
    funext c
    exact hdecls c
  rw [hrb]
  exact erase_lcnf_correct pc comps f fuel w hfrag (VRel.firstOrder hrel) Γ hF hE hH hbool hD hAr
    hCs hdec hC hNP hlast hnc hinj hblk hBR hProp hTyped hrun hTrans


/-- **To λ□.** Under the hypotheses of `kernelAgrees_of_check` for the program
`P = progOfComps Γ.F comps` of the `init`-stage code, and those of `erase_lcnf_correct` on `comps`
(`hTyped`, the fragment, the context `Γ`, the oracle `hProp`), the λ□ output of `#erase_lcnf`
evaluates to the reading `srcErase σ v []` of every first-order kernel value `v` of `f`. The
environment of the kernel evaluation and that of the eraser declare the same constants (`hdecls`). -/
theorem keq_lambdabox {σ : EvalEnv} {C : Expr → Expr → Prop} {X : Aux}
    {kt : Name → Option Expr} (pc : PureCtx) (comps : List Component) (f : Name)
    (Γ : Ctx) (hF : Γ.F = findConst pc.decls)
    (hdecls : ∀ c, findDecl σ.decls c = findConst pc.decls c)
    (n : Name → Nat) (hwf : CtorsWF σ)
    (hchk : ∀ g d, (progOfComps Γ.F comps).decl? g = some d → ∃ e body, kt g = some e ∧
      d.value = .code body ∧
      checkOpen σ X (n g) [] (d.params.toList.map (·.fvarId)) e body = true)
    (hcs : CsimpOK σ X) (hkt : ∀ g ci e, σ.unfold? g = some (ci, e) → kt g = some e)
    (hsim : Simulation σ C (progOfComps Γ.F comps) X kt)
    (hfrag : InFragment comps)
    (hE : Adequacy.EnvWf pc) (hH : Adequacy.HeadsRec Γ comps)
    (hbool : Adequacy.indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = ((progOfComps Γ.F comps).prim? c).map (·.1))
    (hCs : ∀ c, Γ.C c ↔ Adequacy.CtorMet (findConst pc.decls) comps c)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : Adequacy.CompsOk pc comps) (hNP : Adequacy.NoPure comps)
    (hlast : ∃ pre d0, comps = pre ++ [[(f, some d0)]])
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hinj : ∀ n m, Adequacy.KAll pc comps n → Adequacy.KAll pc comps m →
      toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m, Adequacy.KAll pc comps m → mutualBlockKername iv.all ≠ toKername m)
    (hBR : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Adequacy.CtorMet (findConst pc.decls) comps ``Bool.false ∧
      Adequacy.CtorMet (findConst pc.decls) comps ``Bool.true ∧
      (c ∈ decBuiltins → Adequacy.CtorMet (findConst pc.decls) comps ``Decidable.intro))
    (hProp : ∀ m n iv, Adequacy.CompMet (findConst pc.decls) comps m n →
      findConst pc.decls n = some (.inductInfo iv) →
      Erasure.Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] iv.type = .ok false)
    (hTyped : Typed.typeCheck Γ.F comps = true)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws))
    {v : Expr} (hev : SrcEval σ C (.const f []) v) (hfo : FirstOrderValue σ v) :
    ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalP (natRealizer (findConst pc.decls)) defaultFlags lenv main (srcErase σ v []) := by
  obtain ⟨fuel, w, hrun, hrel⟩ :=
    hsim (progImpl_of_check n hchk) hcs hkt f v hev hfo
  have hrb : srcErase σ v [] = readback (findConst pc.decls) w := by
    rw [srcErase_readback hwf hrel]
    congr 1
    funext c
    exact hdecls c
  rw [hrb]
  exact erase_lcnf_correct pc comps f fuel w hfrag (VRel.firstOrder hrel) Γ hF hE hH hbool hD hAr
    hCs hdec hC hNP hlast hnc hinj hblk hBR hProp hTyped hrun hTrans

/-- **The data fragment, to λ□.** For a parameterless declaration `f` of the `init`-stage program
whose code is data code for its δ-unfolding (`DataCodeT`: constructors, `Nat` literals, erased
arguments, projections, calls to parameterless constants, `cases` on constructors without fields),
the λ□ output of `#erase_lcnf` evaluates to the reading of every first-order kernel value of `f`;
the simulation hypothesis of `keq_lambdabox` is discharged by `dataDecl_simT`. -/
theorem keq_lambdabox_data {σ : EvalEnv} {C : Expr → Expr → Prop} (pc : PureCtx)
    (comps : List Component) (f : Name) (Γ : Ctx) (hF : Γ.F = findConst pc.decls)
    (hdecls : ∀ c, findDecl σ.decls c = findConst pc.decls c) (hwf : CtorsWF σ)
    (hN : NatOK σ (progOfComps Γ.F comps)) {d : Lean.Compiler.LCNF.Decl .pure}
    {body : Code .pure} {ci : ConstantInfo} {e : Expr}
    (hd : (progOfComps Γ.F comps).decl? f = some d) (hp : d.params.isEmpty = true)
    (hb : d.value = .code body) (hu : σ.unfold? f = some (ci, e))
    (hc : DataCodeT σ C (progOfComps Γ.F comps) [] (Pure.instLevels ci.levelParams [] e) body)
    (hfr : LetFresh [] body)
    (hfrag : InFragment comps)
    (hE : Adequacy.EnvWf pc) (hH : Adequacy.HeadsRec Γ comps)
    (hbool : Adequacy.indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = ((progOfComps Γ.F comps).prim? c).map (·.1))
    (hCs : ∀ c, Γ.C c ↔ Adequacy.CtorMet (findConst pc.decls) comps c)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : Adequacy.CompsOk pc comps) (hNP : Adequacy.NoPure comps)
    (hlast : ∃ pre d0, comps = pre ++ [[(f, some d0)]])
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hinj : ∀ n m, Adequacy.KAll pc comps n → Adequacy.KAll pc comps m →
      toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m, Adequacy.KAll pc comps m → mutualBlockKername iv.all ≠ toKername m)
    (hBR : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Adequacy.CtorMet (findConst pc.decls) comps ``Bool.false ∧
      Adequacy.CtorMet (findConst pc.decls) comps ``Bool.true ∧
      (c ∈ decBuiltins → Adequacy.CtorMet (findConst pc.decls) comps ``Decidable.intro))
    (hProp : ∀ m n iv, Adequacy.CompMet (findConst pc.decls) comps m n →
      findConst pc.decls n = some (.inductInfo iv) →
      Erasure.Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] iv.type = .ok false)
    (hTyped : Typed.typeCheck Γ.F comps = true)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws))
    {v : Expr} (hev : SrcEval σ C (.const f []) v) (hfo : FirstOrderValue σ v) :
    ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalP (natRealizer (findConst pc.decls)) defaultFlags lenv main (srcErase σ v []) :=
  keq_lambdabox_of pc comps f Γ hF hdecls hwf
    (fun _ hev _ => dataDecl_simT hwf hN hd hp hb hu hc hfr hev)
    hfrag hE hH hbool hD hAr hCs hdec hC hNP hlast hnc hinj hblk hBR hProp hTyped hTrans hev hfo

/-- **The fragment with variables, to λ□.** As `keq_lambdabox_data`, for code in `VCode`
(variables, `cases` with fields, applications of declarations with parameters), by `vdecl_sim`. -/
theorem keq_lambdabox_vdata {σ : EvalEnv} {C : Expr → Expr → Prop} (pc : PureCtx)
    (comps : List Component) (f : Name) (Γ : Ctx) (hF : Γ.F = findConst pc.decls)
    (hdecls : ∀ c, findDecl σ.decls c = findConst pc.decls c) (hwf : CtorsWF σ)
    (hN : NatOK σ (progOfComps Γ.F comps)) {d : Lean.Compiler.LCNF.Decl .pure}
    {body : Code .pure} {ci : ConstantInfo} {e : Expr}
    (hd : (progOfComps Γ.F comps).decl? f = some d) (hp : d.params.isEmpty = true)
    (hb : d.value = .code body) (hu : σ.unfold? f = some (ci, e))
    (hc : VCode σ C (progOfComps Γ.F comps) [] RCtx.none [] []
      (Pure.instLevels ci.levelParams [] e) body)
    (hfr : LetFresh [] body)
    (hfrag : InFragment comps)
    (hE : Adequacy.EnvWf pc) (hH : Adequacy.HeadsRec Γ comps)
    (hbool : Adequacy.indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = ((progOfComps Γ.F comps).prim? c).map (·.1))
    (hCs : ∀ c, Γ.C c ↔ Adequacy.CtorMet (findConst pc.decls) comps c)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : Adequacy.CompsOk pc comps) (hNP : Adequacy.NoPure comps)
    (hlast : ∃ pre d0, comps = pre ++ [[(f, some d0)]])
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hinj : ∀ n m, Adequacy.KAll pc comps n → Adequacy.KAll pc comps m →
      toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m, Adequacy.KAll pc comps m → mutualBlockKername iv.all ≠ toKername m)
    (hBR : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Adequacy.CtorMet (findConst pc.decls) comps ``Bool.false ∧
      Adequacy.CtorMet (findConst pc.decls) comps ``Bool.true ∧
      (c ∈ decBuiltins → Adequacy.CtorMet (findConst pc.decls) comps ``Decidable.intro))
    (hProp : ∀ m n iv, Adequacy.CompMet (findConst pc.decls) comps m n →
      findConst pc.decls n = some (.inductInfo iv) →
      Erasure.Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] iv.type = .ok false)
    (hTyped : Typed.typeCheck Γ.F comps = true)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws))
    {v : Expr} (hev : SrcEval σ C (.const f []) v) (hfo : FirstOrderValue σ v) :
    ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalP (natRealizer (findConst pc.decls)) defaultFlags lenv main (srcErase σ v []) :=
  keq_lambdabox_of pc comps f Γ hF hdecls hwf
    (fun _ hev _ => vdecl_sim hwf hN hd hp hb hu hc hfr hev)
    hfrag hE hH hbool hD hAr hCs hdec hC hNP hlast hnc hinj hblk hBR hProp hTyped hTrans hev hfo

end LcnfProof.Keq
