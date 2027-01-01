import Middle.E2E.FoldValue
import Middle.E2E.EnvSteps

/-!
# The theorem of a fold from checks on literals

`code_of_runs_fold` has two premises that the kernel evaluates in one run each, `checksB` and `inClassFold`. For a program with some 200 declarations each needs
more memory than there is. `code_of_parts` has their parts as premises, each a theorem of its own, at the literals of the two environments (`EnvSteps.lean`).

* `ClassAt P L`: the checks of `acceptFoldM` after the environment. `FrontAt u L`: the checks of `sourceEnvB` after the environment, for a program without a
  new value, where the program of the user is the program that is compiled.
* The environment of the program is a premise `LitAt`, and not that `buildEnvQ` computes it.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit Middle.Prim
open Middle.ComposeK.Iface9 (frontEndB)
open Middle.ComposeK.Iface15 (frontChecksCB)
open Middle.ComposeK.Iface18 (MainAt EnvAt kernelOpsB_of_opsAt)
open NaturalModel.E4 NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach

namespace Hydropus.IO.Fold

universe u

/-- The checks of the class at the literal `L` of the program `P`, for the main term `e` with the state type `S`. `run` follows from an accepting `acceptRunM`,
and from the parts of its run (`runM_of_parts`). -/
structure ClassAt (k : ℕ) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e S : Lean.Expr) (L : CLit) (h : LitAt P L) : Prop where
  ax : (pre? L.E).isSome = true
  eq : eqB L.E L.B = true
  nat : Mach.natCtorsB P = true
  add : (L.B ``Nat.add).isSome = true
  ops : opsChk (opsKB k) (L.genv h.props) = true
  main : (foldTermAt (L.genv h.props) k e S).isSome = true
  run : ∃ o : GlobalDeclarations × LBTerm, RunM P (youngB L.B) view cfg e o.1 o.2

/-- The checks of the front at the literal `L` of the program that is compiled. -/
structure FrontAt (s : FrontSrc) (L : CLit) (h : LitAt s.P L) : Prop where
  main : MainAt s L h.props.2
  env : EnvAt s L h.props.2

/-- **The front program and its machine** from the checks at a literal: the conclusion of `prepared_front`. -/
theorem front_of_lit {s : FrontSrc} {L : CLit} {h : LitAt s.P L} (hf : FrontAt s L h) : FrontOf s := by
  obtain ⟨r, hF⟩ := frontOK_of_lit h hf.main
  have he := hf.env
  have hM := machineSrc_of_checks (k := 300) r <| by
    obtain ⟨hP, hv, hc, -⟩ := r.2
    unfold k1EnvB
    rw [hP, hv, hc]
    refine (hF fun _ E hE B => machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B && boolNPB E B && kernelOpsB 300 E hE B &&
      foChecksB 300 E hE B).trans ?_
    simp only [he.sigma, kernelOpsB_of_opsAt he.ops, he.fo, Bool.and_self]
  have hO := EraseProof.Machine.Iface2.opTypes_of_B ((hF fun _ E hE B => EraseProof.Machine.Iface2.opTypesB 300 E hE B).trans he.types)
  exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2, hM, hO⟩

/-- **The main term is a function of lists of words**, from the checks at a literal. -/
theorem class_of_lit {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {k : ℕ} {P : List ConstantInfo} {view : EnvView}
    {cfg : ErasureConfig} {e S : Lean.Expr} {L : CLit} {h : LitAt P L} (hc : ClassAt k P view cfg e S L h) : ClassOf P view cfg e := by
  obtain ⟨p, -⟩ := Option.isSome_iff_exists.1 hc.ax
  obtain ⟨q, -⟩ := Option.isSome_iff_exists.1 hc.main
  obtain ⟨o, ho⟩ := hc.run
  exact ⟨o, fold_of_genv hm hi (fun g hg => opsChk_snd (fun h => opsK_of_B g h) hg) (L.genv h.props) p hc.eq hc.nat hc.add hc.ops q ⟨o, ho⟩⟩

/-- **The emitted code of a fold at an input of any length, from checks on literals.** The conclusion is that of `code_of_runs_fold`. -/
theorem code_of_parts {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hcfg : s.cfg = cfgK) {Lf : CLit} {hf : LitAt s.P Lf} (h1 : FrontAt s Lf hf)
    (h2 : frontEndB s = true) (h3 : frontChecksCB s = true) {k : ℕ} {P : List ConstantInfo} {S : Lean.Expr} {Lc : CLit} {hc : LitAt P Lc}
    (h4 : ClassAt k P s.view s.cfg s.e S Lc hc) (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    {g : List ℕ → ℕ} (hr : RunsAtFold P s.e g) (ws : List ℕ) (hws : ∀ w ∈ ws, w < 2 ^ 63) :
    o.Runs c (fun call => runObs call (foldObs ws)) fun m₀ res => NumFreed (g ws) m₀ res ∧ (g ws < 2 ^ 63 → res.2 = box (g ws)) :=
  code_of_props hcfg (front_of_lit h1) h2 h3 (class_of_lit hm hi h4) hp ho hb hr ws hws

end Hydropus.IO.Fold
