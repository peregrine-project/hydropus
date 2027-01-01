import LcnfProof.Sim.Builtins
import LcnfProof.Sim.AdequacyEnv
import LcnfProof.Sim.AdequacyCtor
import LcnfProof.Typed.Program

/-!
# Correctness of `#erase_lcnf` (main theorem, with named hypotheses)

`erase_lcnf_correct`: for components `comps` in the fragment, a root declaration `f` whose run
returns a first-order value `v`, the pure translation `eraseLcnfPure` succeeds and the λ□ program
(with the builtin axioms realized by `natRealizer`) evaluates to the readback of `v`.

What is proved: the simulation of `let`, `fun`, join points, `jmp`, `return`, literals, erased
values, projections, constructors, `Nat.zero`/`Nat.succ`, application of closures (partial, full
and over-application) and of erased values (`Sim/Simulation.lean`); the `cases` step
(`Sim.casesSim`); global calls, partial and over-application of declarations and builtins, and
recursion through the component fixpoints (`Sim.globalSim`); the realizer `natRealizer`
computes the builtins (`Sim.GlobalsEnv.globalsOk`); the readback of first-order values
(`V.readback`), and the composition below.

What is assumed beyond the input and the context:
* `hTyped`: the program type-checks (`Typed.typeCheck`, `LcnfProof/Typed/`); with `hrun` (the run
  of `evalDecl` returns `v`) it gives the run of the semantics with type checks (`evalDeclT`)
  by type soundness (`Typed.evalDeclT_of_typeCheck`);
* `hProp`: the oracle `Pure.isPropFormerType` calls the inductives that the code meets not
  propositional;
* `hTrans`: the translation succeeds (it is also the first part of the conclusion).

Derived from the success of the translation and the hypotheses on the input (`Sim/Adequacy*.lean`):
* `root`: `main` is the constant of the root declaration, bound to a translation (`TrCode`) of
  its code without free variables (`Adequacy.root_of`);
* `heads`: the heads of global names are closed and without free variables (`HeadsRec.closed`);
* `prog`: the source program agrees with the constructor table (`Adequacy.progOk_of`);
* `globals`: the constant of a declaration is bound to the λ-abstraction of a translation of its
  code, or, for a member of a recursive component, to `fix defs i` whose unfolding is one
  (`Adequacy.globalsEnv_rec_of`, `Adequacy.fixMember_of`); the constant of a builtin is an axiom;
* `nat`: the realized axioms `Nat.add`, `Nat.beq`, `Nat.sub` compute on the λ□ values `natTerm`
  of all numbers (`Adequacy.natOk_of`);
* `env`: the constructors of `Γ.C` (those of the inductives that the code meets: constructor
  applications, `Bool` for a `cases` on `Nat`) are in the λ□ environment, with the numbers of
  parameters and fields, in a non-propositional inductive (`Adequacy.envCtor_of`); the other
  clauses of `EnvOk` follow from `EnvWf` (`Adequacy.envOk_of`).

The hypotheses on the input: `EnvWf pc` (the environment is well formed, mutual blocks with
distinct kernames), `CompsOk pc comps` (distinct names, code in the fragment, `codeWf`, well
scoped, builtins emitted as axioms), `NoPure comps` (no variable of the code is a fresh variable
of `addFix`), the root is the last component and not a constructor, `Decidable.intro` has one
parameter and two fields, the kernames of the constants and constructors are distinct and differ
from those of the mutual blocks (`hinj`, `hblk`), a builtin with a `Bool` or `Decidable` result is
used only by code that meets `Bool` (and `Decidable`) (`hBR`); on the context: `hH` (`HeadsRec`:
the heads are the constants of the components and the fixpoint members), `hbool`, `hD`, `hAr`,
`hCs` (`Γ.C` is `CtorMet`).

-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof

open Sim

section
variable {Γ : Ctx} {Xc : Name → Prop}

mutual
/-- A first-order value related to a λ□ term is its readback. -/
theorem V.readback : ∀ {v : Val} {t : LBTerm}, VX Γ Xc v t → FirstOrder v → t = readback Γ.F v
  | _, _, .erased, _ => rfl
  | _, _, .nat, _ => rfl
  | _, _, .str, h => by cases h
  | _, _, .ctor _ _ htab _ _ hl, h => by
    simp only [readback, htab]
    rw [VL.readback hl (by cases h; assumption)]
  | _, _, .clo .., h => by cases h
  | _, _, .clo0 .., h => by cases h
  | _, _, .fnDecl .., h => by cases h
  | _, _, .fnFix .., h => by cases h
  | _, _, .fnPrim .., h => by cases h
theorem VL.readback : ∀ {vs : List Val} {ts : List LBTerm}, VLX Γ Xc vs ts →
    (∀ a ∈ vs, FirstOrder a) → ts = readbackL Γ.F vs
  | _, _, .nil, _ => rfl
  | _, _, .cons hv hl, h => by
    simp only [readbackL]
    rw [V.readback hv (h _ (.head _)), VL.readback hl (fun a ha => h a (.tail _ ha))]
end

end

/-- `erase_lcnf_correct` with the hypothesis `hTyped` that the run of the typed semantics
`evalDeclT` succeeds, with a deterministic λ□ run (`LBEvalPD`, in which `appCong` does not apply
to a realised axiom; the simulation builds runs of this kind). -/
theorem erase_lcnf_correct_evalDeclTD (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat)
    (v : Val)
    (hfrag : InFragment comps)
    (hfo : FirstOrder v)
    (Γ : Ctx) (hF : Γ.F = findConst pc.decls)
    (hE : Adequacy.EnvWf pc) (hH : Adequacy.HeadsRec Γ comps)
    (hbool : Adequacy.indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = ((progOfComps Γ.F comps).prim? c).map (·.1))
    (hCs : ∀ c, Γ.C c ↔ Adequacy.CtorMet (findConst pc.decls) comps c)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    {ic : Bool} (hC : Adequacy.CompsOk pc comps ic) (hNP : Adequacy.NoPure comps)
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
    (hTyped : evalDeclT Γ.F (progOfComps Γ.F comps) fuel f = .ok v)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalPD (natRealizer (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) := by
  obtain ⟨lenv, main, ws, htr⟩ := hTrans
  refine ⟨lenv, main, ws, htr, ?_⟩
  have heads : HeadOk Γ := fun c h hc => hH.closed hc
  have hCC : Adequacy.CompsC (findConst pc.decls) Γ comps :=
    fun m d body hm hb c ci hc hmt => (hCs c).mpr ⟨ci, hc, m, d, body, hm, hb, hmt⟩
  have hres : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro) := by
    intro c hc hb
    obtain ⟨h1, h2, h3⟩ := hBR c hc hb
    exact ⟨(hCs _).mpr h1, (hCs _).mpr h2, fun hd => (hCs _).mpr (h3 hd)⟩
  have henv : EnvOk Γ lenv := Adequacy.envOk_of hF hE hbool
    (Adequacy.envCtor_of hE hF hH hD hbool hC hNP hCC (fun m hm n iv hn => hblk n iv hn m hm)
      (fun c hc => (hCs c).mp hc) hProp htr)
  have hglob := Adequacy.globalsEnv_rec_of hE hF hfrag hH hD hAr hbool hdec hC hNP hinj
    (fun n iv hn m hm => hblk n iv hn m (.inl hm)) hCC hres htr
  have hsim := simulation_globals heads henv (Adequacy.natOk_of hF hE hfrag hbool hglob)
    (Adequacy.progOk_of hF hE hfrag) (hglob.globalsOk henv)
  unfold evalDeclT at hTyped
  split at hTyped
  · rename_i d hd
    split at hTyped
    · rename_i body hb
      split at hTyped
      · rename_i hp
        obtain ⟨tb, htb, hmain⟩ := Adequacy.root_of hE hF
          (fun c hc => (hH c _).mpr ⟨hc, .inl rfl⟩) (fun c h hc => hH.closed hc) hbool hC hlast hnc
          hCC htr (natRealizer Γ.F) d body hd hb hp
        have hρ : EnvRel Γ [] (fun _ => .box) :=
          ⟨fun x w h => by simp [Env.find?] at h, fun _ => ⟨rfl, fun _ => rfl⟩⟩
        obtain ⟨t, e, hv⟩ := (hsim fuel).1 [] _ body tb v hρ htb hTyped
        have := LcnfProof.V.readback hv hfo
        rw [← hF, ← this]
        exact hmain t e
      · cases hTyped; cases hfo
    · cases hTyped
  · cases hTyped


/-- `erase_lcnf_correct` with the hypothesis `hTyped` that the run of the typed semantics
`evalDeclT` succeeds (the form of the LCNF simulation). -/
theorem erase_lcnf_correct_evalDeclT (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat)
    (v : Val)
    (hfrag : InFragment comps)
    (hfo : FirstOrder v)
    (Γ : Ctx) (hF : Γ.F = findConst pc.decls)
    (hE : Adequacy.EnvWf pc) (hH : Adequacy.HeadsRec Γ comps)
    (hbool : Adequacy.indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = ((progOfComps Γ.F comps).prim? c).map (·.1))
    (hCs : ∀ c, Γ.C c ↔ Adequacy.CtorMet (findConst pc.decls) comps c)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    {ic : Bool} (hC : Adequacy.CompsOk pc comps ic) (hNP : Adequacy.NoPure comps)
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
    (hTyped : evalDeclT Γ.F (progOfComps Γ.F comps) fuel f = .ok v)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalP (natRealizer (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) := by
  obtain ⟨lenv, main, ws, htr, e⟩ := erase_lcnf_correct_evalDeclTD pc comps f fuel v hfrag hfo Γ hF hE hH hbool hD hAr hCs hdec hC hNP hlast hnc hinj hblk hBR
      hProp hTyped hTrans
  exact ⟨lenv, main, ws, htr, e.toP⟩

/-- **Correctness of `#erase_lcnf`** (base phase, default configuration but for `intCtors`, which may
be set; `ic := false` is the default), relative to the named
hypotheses on the input, on the context `Γ`, and `hProp` (the oracle `isPropFormerType`). The
program type-checks (`hTyped`, decidable: `LcnfProof.Typed.typeCheck`) and its root returns `v`
(`hrun`, the untyped semantics `evalDecl`). -/
theorem erase_lcnf_correct (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat)
    (v : Val)
    (hfrag : InFragment comps)
    (hfo : FirstOrder v)
    (Γ : Ctx) (hF : Γ.F = findConst pc.decls)
    (hE : Adequacy.EnvWf pc) (hH : Adequacy.HeadsRec Γ comps)
    (hbool : Adequacy.indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = ((progOfComps Γ.F comps).prim? c).map (·.1))
    (hCs : ∀ c, Γ.C c ↔ Adequacy.CtorMet (findConst pc.decls) comps c)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    {ic : Bool} (hC : Adequacy.CompsOk pc comps ic) (hNP : Adequacy.NoPure comps)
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
    (hrun : evalDecl (progOfComps Γ.F comps) fuel f = .ok v)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalP (natRealizer (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) :=
  erase_lcnf_correct_evalDeclT pc comps f fuel v hfrag hfo Γ hF hE hH hbool hD hAr hCs hdec hC hNP hlast hnc hinj hblk hBR hProp
    (Typed.evalDeclT_of_typeCheck hTyped hrun) hTrans

end LcnfProof
