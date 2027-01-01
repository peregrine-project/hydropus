import EraseProof.MachineEnv.Assembly
import Hydropus.Correct
import NaturalModel.Er.Gen.MachAll

/-!
# The theorem of the command without the assumption that the program has a value

`compile_correct` (`Hydropus/Correct.lean`) speaks about the numbers `n` with `LeanMN.Eval p n`. `compile_correct_total` has the class
`inClass` in place of this assumption: a program of the class has a value, and the module returns it.

* `opsK_of_B`: the check of the operations on `Nat` by the table `opTable` gives the premise `OpsK` of the class.
* `pure_of_front_value`: `Middle.RouteRR.Rc0.pure_of_front` from a value of the λ□ program.
* `compile_correct_total_box`: the same with a check of the emitted λ□ program in place of the checks of the source.
* `compile_correct_total_std`, `compile_correct_total_box_std`: the number is that of every standard environment of the declarations
  (`KernelNatStd`), not of one. A well-typed environment is standard if its axioms are justified and its operations on `Nat` compute
  (`stdEnv_of`, `NaturalModel/Er/Gen/StdOf.lean`). That each well-typed environment of the declarations is standard is not proved.
* `Hydropus/CorrectTotalNum.lean` has the theorem to cite: there the source term is equal to the number.

`Hydropus/CorrectTotalRn.lean` has the form for operations that keep their Lean body.
-/

open Lean Lean.Compiler.LCNF EraseProof
open PureVeir.Compiler PureVeir.Proof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Hydropus

universe u

/-! ## The operations on `Nat` -/

section ops
open EraseProof.Machine EraseProof.MachineEnv
open NaturalModel.E4.Gen.Mach (OpsK DecK AddEqns decOps')
open Metalean (Head ConstKind EnvWF)

variable {ζ : Metalean.Sigs}

/-- The two equations of `Nat.add`, from the check `addEqB`. -/
theorem addEqns_of_B {k : Nat} {E : Metalean.Env ζ} {hE : EnvWF E} {B : Binds ζ} (h : addEqB k E hE B = true)
    {ηN : Head ζ (.inductive natSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hne : B ``Nat.add ≠ none) :
    ∃ (kind : ConstKind) (η : Head ζ (.const kind 0)), B ``Nat.add = some (.const η) ∧ AddEqns E ηN η := by
  unfold addEqB at h
  split at h
  · rename_i _ _ hb
    exact absurd hb hne
  · rename_i kind nl ηOp ι ηN' s hb hN
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i h1 _
        subst h1
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hs, hc⟩ := h
        have e : s = 0 := Fin.ext hs
        subst e
        rw [hNat] at hN
        cases hN
        have hA := addSchemas_of_G hc
        exact ⟨kind, ηOp, hb, ⟨hA.base, hA.step⟩⟩
      · cases h
    · cases h
  · cases h

/-- The parameters of the check of the operations for the fuel `k` of the class: for a budget first the checker of the driver (`SlowC.recC`) at this
budget, since the others do not decide the equations of `Nat.land`, and then `k`. -/
def opsFuels (k : Nat) : List Nat :=
  if EraseProof.ProgModel.SlowW.wOff ≤ k then
    (EraseProof.ProgModel.SlowC.cOff + (k - EraseProof.ProgModel.SlowW.wOff)) :: k :: .nil
  else k :: .nil

/-- **The check of the operations on `Nat`** in an environment: the table `opTable`, as in the check of `compile_correct` (`machAny`). -/
def opsKB (k : Nat) {P : List ConstantInfo} (g : EraseProof.ProgModel.Gen.GEnv P) : Bool :=
  natBindsB g.B && boolBindsB g.B && Middle.Word.opsTabB Middle.Word.opTable (opsFuels k) g.E g.hwf g.B

/-- An environment that passes `kernelOpsB` passes this check. -/
theorem opsKB_of_kernelOpsB {k j : Nat} (hj : j ∈ opsFuels k) {P : List ConstantInfo} {g : EraseProof.ProgModel.Gen.GEnv P}
    (hN : natBindsB g.B = true) (hB : boolBindsB g.B = true) (h : kernelOpsB j g.E g.hwf g.B = true) : opsKB k g = true := by
  simp only [opsKB, hN, hB, Middle.Word.opTable_of_B hj h, Bool.and_self]

theorem opsK_of_B {k : Nat} {P : List ConstantInfo} (g : EraseProof.ProgModel.Gen.GEnv P) (h : opsKB k g = true) :
    OpsK g.E g.B := by
  simp only [opsKB, Bool.and_eq_true] at h
  obtain ⟨⟨hN, hB⟩, hk⟩ := h
  have hK : KernelOpsDefeq g.E g.B List.nil :=
    kernelOpsDefeq_of_natOpEq g.hwf (natBinds_of_B hN) (boolBinds_of_B hB) (Middle.Word.opEqAt_of_tab hk)
  obtain ⟨_, hd⟩ := Middle.Word.decOpB_of_tab hk
  refine ⟨hK, fun c hc kind nl η hb => ?_, fun ηN hNat hne => ?_⟩
  · obtain ⟨o, ho⟩ : ∃ o, decOp? c = some o := by
      simp only [decOps', List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    have hns : ¬ SpecialHead g.B (.const c List.nil) := by
      rintro ⟨c', us', b, h1, h2, h3⟩
      cases h1
      rw [hb] at h2
      cases h2
      cases h3
    obtain ⟨-, ηN, hNat, F⟩ := decFacts_of_B hd ho (by rw [hb]; exact fun h => by cases h)
    exact ⟨fun hop hf htr hty => dec_defeq g.hwf g.henv.metaOrderOK (natBinds_of_B hN) hNat F (decName_cases ho).2 hns hK hop hf htr hty,
      dec_prop g.hwf g.henv.metaOrderOK (natBinds_of_B hN) hNat F (decName_cases ho).2,
      dec_pf g.hwf g.henv.metaOrderOK (natBinds_of_B hN) hNat F (decName_cases ho).2 hns⟩
  · obtain ⟨_, ha⟩ := Middle.Word.addEqB_of_tab hk hne
    exact addEqns_of_B ha hNat hne

end ops

/-! ## From a value of λ□ to λpure -/

section front
open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EtaOps
open Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface15

/-- `pure_of_front` for a value of the λ□ program, at every stage `st`: its proof uses the evaluation of the source only to obtain this value. -/
theorem pure_of_front_value {p : FrontProg} {st : Middle.Word.Stage} {n₀ n : Nat} {b : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (hF : ∀ L, frontM p = .ok L → WfLBN L ∧ OpsDeclP L ∧ LBoxN.Eval L n)
    (hc : Middle.Word.compileKS st n₀ p b = .ok ds) : PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨L, hL, hds⟩ := Middle.Word.compileKS_ok hc
  obtain ⟨hwn, hod, hev⟩ := hF L hL
  have hwq : WfLB (etaOps L) := etaOps_wfLB_decl hwn hod
  have hw' := st.sound.1 _ _ hwq rfl
  obtain ⟨w, hw, e⟩ := st.sound.2 _ _ (enc n) hwq rfl (etaOps_firstOrder hwn hev)
  cases e n rfl
  obtain ⟨m, hm, hR⟩ := (tailK4 n₀ b).correct hw' hds hw
  have e : m = n := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  exact ⟨e ▸ hm, (tailK4 n₀ b).wf hw' hds⟩

/-! ## The prepared program in its typed environment -/

section prep
open Middle.Inline.Hyd Middle.Inline.Hyd.Prep Middle.Inline.Hyd.LazyArgs
open Middle.ComposeK.Iface13

/-- The step to a program `s` with other values, with the operations of the machine: the first part of `Prep.step_pure`. -/
theorem step_src {p : FrontProg} (hF : FrontHyp p) (hM : EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B)
    {F : DefinitionVal → Lean.Expr} {s : FrontSrc} (hS : StepOK p F s.e) (hP : s.P = p.P.map (setVal F))
    (hview : ViewAgrees s.view s.P) (hx : s.view.isExtern = p.view.isExtern) (hpre : PreDefsB p.E p.B s.view p.cfg p.P)
    (hK : keptB p.σ (evalEnvOf s.view p.cfg s.P) = true) :
    ∃ (E' : Metalean.Env p.ζ) (t': Metalean.Expr p.ζ p.lps.length 0), FrontHyp (stepProg p F s.view s.e E' t') ∧
      EraseProof.Machine.MachineSrc E' p.B p.lps (evalEnvOf s.view p.cfg (p.P.map (setVal F))) ∧ OpTypes E' p.B := by
  obtain ⟨hc, hd⟩ := kept_of_B (hP ▸ hK)
  obtain ⟨E', t', hF', hR, hL, -⟩ := frontHyp_step hF hS (hP ▸ hview) hpre (.inr hc)
  exact ⟨E', t', hF', machineSrc_prep hR hL hx hc hd hM, opTypes_envRepl hR hOp⟩

/-- **What the check `sourceEnvB` gives for the prepared program**, the one that the compiler reads: it has a typed environment, in which the
operations of the machine are those of Lean. The proofs of `Prep.step_pure` and `Prep.prep_pure_at` make this environment too, and state only what
follows for an evaluation. -/
theorem prepared_front {fuel : Option Nat} {u : UserSource} (hcfg : u.user.cfg = cfgK) (h : sourceEnvB fuel u = true) :
    ∃ p : FrontProg, p.P = u.src.P ∧ p.view = u.src.view ∧ p.cfg = u.src.cfg ∧ p.e = u.src.e ∧ FrontHyp p ∧
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧ OpTypes p.E p.B := by
  have h := sourceEnvB_prep h
  unfold prepCheckD at h
  split at h
  · rename_i r₀ _
    obtain ⟨r₀, ⟨hS, hpre, -⟩, hsrc, ⟨k', hk'⟩, -, hK⟩ := r₀
    have hOp := EraseProof.Machine.Iface2.opTypes_of_B hk'
    obtain ⟨user, new, main, axs, changed, repl⟩ := u
    obtain ⟨⟨P, ζ, E, B, view, cfg, lps, e, t⟩, hP, hv, hc, hl, he, hF⟩ := r₀
    dsimp only at hP hv hc hl he hS hpre hK hcfg
    subst hP hv hc hl he
    obtain ⟨E', t', hF', hsrc', hOp'⟩ := step_src (s := prepSrc user new main) hF hsrc hOp hS (prepSrc_P user new main)
      (by rw [prepSrc_P]; exact viewAgrees_prep hF.hview new) rfl hpre hK
    exact ⟨stepProg _ _ _ main E' t', (prepSrc_P user new main).symm, rfl, rfl, rfl, hF', hsrc', hOp'⟩
  · cases h

end prep

/-! ## The theorem -/

open NaturalModel.E4.Gen.Mach (classP acceptK runs_of_acceptAllM_std opsChk_snd runM_ok KernelNat KernelNatStd EvM)

/-- **The class of `compile_correct_total`**: the check `acceptK` with the check `opsKB` of the operations. `k`: the fuel. `ns`: the names of
the declarations of the model, the newest first; they may be more than `s.names`, since the model needs the unfolding equations. `v`: the
view from which the declarations of the model are taken. The compiler reads `s.view`, in which every declaration outside the program is an
axiom, also `Quot` and the inductive types that occur only in proofs; the model needs the declarations of Lean (`classView`). The check compares
the program that the front emits from `s.view` with the declarations of `v`. With `v = s.view` this is `inClassK` (`inClass_self`). -/
def inClass (k : Nat) (ns : List Name) (v : EnvView) (s : FrontSrc) : Bool :=
  match acceptK (opsKB k) k (classP v ns) s.view s.cfg s.e with
  | .ok _ => true
  | .error _ => false

/-- The class at the view of the compiler. -/
theorem inClass_self (k : Nat) (ns : List Name) (s : FrontSrc) :
    inClass k ns s.view s = NaturalModel.E4.Gen.Mach.inClassK (opsKB k) k ns s.view s.cfg s.e := rfl

/-- `runs_of_inClassK_std` for `inClass`. -/
theorem runs_of_inClass {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {k : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : inClass k ns v s = true) :
    ∃ (lenv : GlobalDeclarations) (tb : LBTerm),
      (∃ decls inl, collectDepsMachine s.view s.cfg s.e = .ok decls ∧
        erasePureD s.view s.cfg decls s.e = .ok (.untyped lenv (some tb), inl)) ∧
      ∃ n : ℕ, EvM lenv tb (enc n) ∧ KernelNatStd.{u} (classP v ns) s.e n := by
  unfold inClass at h
  split at h
  · rename_i q hq
    obtain ⟨⟨decls, hr⟩, h2⟩ := runs_of_acceptAllM_std hm hi (fun g hg => opsChk_snd (fun h => opsK_of_B g h) hg) hq
    obtain ⟨h8, inl, h9⟩ := runM_ok hr
    exact ⟨q.1, q.2, ⟨decls, inl, h8, h9⟩, h2⟩
  · cases h

/-- **The declarations of the model for the source `s` of the command.** `base`: the view of Lean's environment. What the program of the
command keeps is as the compiler reads it, with the prepared values; what is an axiom there is the declaration of Lean, except the
scripts (`hideScripts`), and so is a theorem whose proof is an axiom that Lean does not have (`Prep.hideThm`). The theorems hold for every view; this is the one with which the
class accepts the programs of the command. -/
def classView (base : EnvView) (s : FrontSrc) : EnvView :=
  let lean (n : Name) (ci : ConstantInfo) : ConstantInfo := ((Middle.Inline.Hyd.Prep.hideScripts base).find? n).getD ci
  { s.view with find? := fun n => match s.view.find? n with
      | some (.axiomInfo a) => lean n (.axiomInfo a)
      | some (.thmInfo t) => match Middle.Inline.Hyd.Prep.statedBy? s.view n with
        | some a => if (base.find? a).isNone then lean n (.thmInfo t) else some (.thmInfo t)
        | none => some (.thmInfo t)
      | r => r }

/-- The output is correct for the value `n` of the λ□ program `L`, for a source with the checks of the command. -/
theorem correct_of_checks {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} {L : LProg} {n : Nat}
    (hcfg : u.user.cfg = cfgK) (h : checksB fuel u = true) (hfr : frontMDOf u.src.view u.src.cfg u.src.e = .ok L) (hev : EvM L.1 L.2 (enc n))
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) : o.Correct c n := by
  simp only [checksB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h3⟩, h4⟩ := h
  obtain ⟨p, hP, hv, hcf, he, hF, hM, hO⟩ := prepared_front hcfg h1
  have hfront : frontM p = .ok L := by rw [frontM_eq, hv, hcf, he]; exact hfr
  have hc := Middle.Word.compileKS_of_run hv hcf he (kernelPure_ok hp)
  obtain ⟨hpure, hw⟩ := pure_of_front_value (n := n) (fun L' hL => by
    obtain ⟨h5, h6⟩ := Middle.Inline.Hyd.frontWf_at (s := u.src) hcfg hP hv hcf he hF hM hO h3 h4 hL
    rw [hfront] at hL
    cases hL
    exact ⟨h5, h6, hev⟩) hc
  exact emit_correct hpure hw.wcheck ho

/-- `compile_correct_total` with the number of **every** standard environment of the declarations (`KernelNatStd`), not of one. -/
theorem compile_correct_total_std {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClass k ns v u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNatStd.{u} (classP v ns) u.src.e n := by
  obtain ⟨lenv, tb, ⟨decls, inl, hcd, hep⟩, n, hev, hn⟩ := runs_of_inClass hm hi hcl
  exact ⟨n, correct_of_checks (L := (lenv, tb)) hcfg h (by simp only [frontMDOf, hcd, hep]) hev hp ho, hn⟩

/-- **The theorem of the command without an assumption that the program has a value.** Premises:

* `hm`, `hi`: a tower of inaccessible cardinals;
* `h`: the checks of the source, those of `compile_correct` (`#hydropus validate`);
* `hcl`: the class, of the prepared program `u.src`, which the command compiles. The table of the recursive definitions is computed in it
  (`eqnsOf`), from the unfolding equations in the view;
* `hp`, `ho`: the run of the compiler, and its output.

Conclusion: there is a number `n` such that the text is that of a module that is correct for `n` (`Output.Correct`), and `n` is the number of
the main term of the prepared program (`KernelNat`): the term has the type `Nat` in a well-typed environment of the declarations
`classP v ns`, and every numeral that is equal to it there is `n`. The view `v` is free, so the reader chooses the declarations that the number
is about: at `classView` they are those of Lean's environment, with the values of the prepared program. The theorem does not say that `n` is the
number of the user's term `u.user.e`; `compile_correct` relates the two programs, for a prepared program that evaluates.

`classP` is not the list `u.src.P`: `Quot` has another universe level in the model (`NaturalModel.E4.Gen.premises_false`). -/
theorem compile_correct_total {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClass k ns v u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNat (classP v ns) u.src.e n := by
  obtain ⟨n, h1, h2⟩ := compile_correct_total_std hm hi hcfg h hcl hp ho
  exact ⟨n, h1, h2.toKernelNat⟩

/-! ## The theorem without the checks of the source -/

/-- The fields of `WfLBN` as a computation on a λ□ program. -/
def wfLBNB (L : LProg) : Bool :=
  closedn 0 L.2 && NaturalModel.LBEvalFuel.bodiesClosedB L.1 && LcnfProof.LBEnv.G0.wfix L.2 && LcnfProof.LBEnv.G0.lenvWfixB L.1 &&
    LcnfProof.PassB.N.axNoBodyB L.1 && LcnfProof.PassB.N.axResOKB L.1 && Middle.LBoxNat.rgoodB L.1 &&
    Middle.LBoxNat.noLimbsProg L && LcnfProof.PassB.N.inputCheck L.1 L.2

theorem wfLBN_of_B {L : LProg} (h : wfLBNB L = true) : WfLBN L := by
  simp only [wfLBNB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, NaturalModel.LBEvalFuel.bodiesClosed_of_B h2, h3, LcnfProof.LBEnv.G0.lenvWfix_of_B h4,
    LcnfProof.PassB.N.axNoBody_of_B h5, LcnfProof.PassB.N.axResOK_of_B h6, Middle.LBoxNat.rgoodS_of_B h7, h8, h9⟩

/-- **The check of the λ□ program that the front emits** for the source `s`: it is well formed, and the types of the operations that
it does not apply to all their arguments are declared. -/
def boxB (s : FrontSrc) : Bool :=
  match frontMDOf s.view s.cfg s.e with
  | .ok L => wfLBNB L && opsDeclPB L
  | .error _ => false

/-- The output is correct for the value `n` of the λ□ program `L`, if this program passes `boxB`. -/
theorem correct_of_box {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} {L : LProg} {n : Nat}
    (hL : frontMDOf s.view s.cfg s.e = .ok L) (hev : EvM L.1 L.2 (enc n)) (hbox : boxB s = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) : o.Correct c n := by
  unfold boxB at hbox
  rw [hL] at hbox
  simp only [Bool.and_eq_true] at hbox
  -- the front reads the view, the settings and the term only
  let p : FrontProg := ⟨s.P, .nil, .nil, fun _ => none, s.view, s.cfg, List.nil, s.e, .sort .zero⟩
  have hc := Middle.Word.compileKS_of_run (p := p) (s := s) rfl rfl rfl (kernelPure_ok hp)
  obtain ⟨hpure, hw⟩ := pure_of_front_value (n := n) (fun L' hL' => by
    rw [frontM_eq] at hL'
    have := hL.symm.trans hL'
    cases this
    exact ⟨wfLBN_of_B hbox.1, opsDeclP_of_B hbox.2, hev⟩) hc
  exact emit_correct hpure hw.wcheck ho

/-- `compile_correct_total_box` with the number of **every** standard environment of the declarations (`KernelNatStd`). -/
theorem compile_correct_total_box_std {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true)
    {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClass k ns v s = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNatStd.{u} (classP v ns) s.e n := by
  obtain ⟨lenv, tb, ⟨decls, inl, hcd, hep⟩, n, hev, hn⟩ := runs_of_inClass hm hi hcl
  exact ⟨n, correct_of_box (L := (lenv, tb)) (by simp only [frontMDOf, hcd, hep]) hev hbox hp ho, hn⟩

/-- **`compile_correct_total` without `checksB`**: the class, and the check `boxB` of the emitted λ□ program, in place of the checks of
the source. In `compile_correct_total` these serve only to prove what `boxB` computes. So there is no premise on the environment that
the generator of the command makes; the model of the program is the one that the class builds. The other premises and the conclusion are
those of `compile_correct_total`. -/
theorem compile_correct_total_box {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true)
    {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClass k ns v s = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNat (classP v ns) s.e n := by
  obtain ⟨n, h1, h2⟩ := compile_correct_total_box_std hm hi hbox hcl hp ho
  exact ⟨n, h1, h2.toKernelNat⟩

end front

end Hydropus
