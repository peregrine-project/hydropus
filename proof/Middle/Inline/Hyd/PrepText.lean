import Middle.ComposeK.Word.EnvAny
import Middle.ComposeK.Word.Stage
import Middle.Inline.Hyd.PrepCheck
import Middle.Inline.Hyd.PrepOwn

/-!
# One theorem for the preparation of the source

`u` is the source of the user's program. The command changes the values of definitions (panics, default proofs, `@[macro_inline]` functions)
and the main term, and compiles the result, `prepSrc u new e'`: the same names, the new values `new` and the main term `e'`.

* `prepCheckD`: the check, one run of `frontGenC` over the user's program, with the checks of the kernel operations and of the
  declarations that the step must keep.
* `prep_value`: if the check holds, the compiler writes a text for the prepared source and the prepared program evaluates to `m`, then the
  user's main term is `m` by definition and the text is that of a module that is correct for `m`.
* `prep_text`: if the check holds and the compiler writes a text for the prepared source, the text is that of a module that is correct for
  the value of the user's program.
* `stepOK_of_conv`: the older premises `ValsConv` and `Conv` give the same step, so the steps of `lazy_text` and those of `PrepOwn.lean` are
  instances (`step_own`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof
open Metalean (Sigs Env EnvWF Defeq CtxWF)
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open EraseProof.Machine EraseProof.MachineEnv
open Middle.ComposeK.Iface13 Middle.FrontProg.Closed
open Middle.Inline.Hyd.LazyArgs

namespace Middle.Inline.Hyd.Prep

/-! ## The prepared source -/

/-- The view with the new values. -/
def prepView (view : EnvView) (new : Name → Option Lean.Expr) : EnvView :=
  { view with find? := fun n => (view.find? n).map (setVal (valOf new)) }

/-- **The source after the step**: the new values and the new main term, over the same names. -/
def prepSrc (u : FrontSrc) (new : Name → Option Lean.Expr) (e' : Lean.Expr) : FrontSrc :=
  { u with view := prepView u.view new, e := e' }

theorem prepSrc_P (u : FrontSrc) (new : Name → Option Lean.Expr) (e' : Lean.Expr) :
    (prepSrc u new e').P = u.P.map (setVal (valOf new)) := by
  simp only [FrontSrc.P, prepSrc, prepView, List.map_filterMap]

theorem viewAgrees_prep {view : EnvView} {P : List ConstantInfo} (h : ViewAgrees view P) (new : Name → Option Lean.Expr) :
    ViewAgrees (prepView view new) (P.map (setVal (valOf new))) := by
  intro ci hci
  obtain ⟨ci₀, h₀, rfl⟩ := List.mem_map.mp hci
  rw [setVal_name]
  simp only [prepView, h ci₀ h₀, Option.map_some]

/-! ## The declarations that the step must keep -/

/-- The recognized `casesOn` functions are those of the user's program, and the declarations for the comparisons are kept. -/
def keptB (σ σ' : EvalEnv) : Bool :=
  σ'.decls.all (fun ci => decide ((casesInfo? σ'.decls ci.name).map (·.indName) = (casesInfo? σ.decls ci.name).map (·.indName))) &&
    decOps.all fun o => !decDeclB σ' o || decDeclB σ o

theorem casesInfo?_none {P : List ConstantInfo} {c : Name} (h : findDecl P c = none) : casesInfo? P c = none := by
  have h' : findConst P c = none := h
  unfold casesInfo?
  split
  · rw [h']
  · rfl

theorem kept_of_B {P : List ConstantInfo} {F : DefinitionVal → Lean.Expr} {view view' : EnvView} {cfg : ErasureConfig}
    (h : keptB (evalEnvOf view cfg P) (evalEnvOf view' cfg (P.map (setVal F))) = true) :
    (∀ c, (evalEnvOf view' cfg (P.map (setVal F))).casesOn? c = (evalEnvOf view cfg P).casesOn? c) ∧
      ∀ c o, decOp? c = some o → decDeclB (evalEnvOf view' cfg (P.map (setVal F))) o = true → decDeclB (evalEnvOf view cfg P) o = true := by
  simp only [keptB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun c => ?_, fun c o ho hd => ?_⟩
  · have key : (casesInfo? (P.map (setVal F)) c).map (·.indName) = (casesInfo? P c).map (·.indName) := by
      cases hc : findDecl P c with
      | none => rw [casesInfo?_none hc, casesInfo?_none (findDecl_setVal_none F hc)]
      | some ci =>
        obtain ⟨hm, rfl⟩ := findDecl_eq_some hc
        have := h₁ (setVal F ci) (List.mem_map_of_mem hm)
        rw [setVal_name] at this
        exact of_decide_eq_true this
    unfold EvalEnv.casesOn?
    simp only [evalEnvOf]
    revert key
    cases casesInfo? (P.map (setVal F)) c <;> cases casesInfo? P c <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
      reduceCtorEq, false_implies, true_implies]
    rintro key
    rw [key, findDecl_setVal]
    rename_i ci
    cases findDecl P ci.indName with
    | none => rfl
    | some d => cases d <;> rfl
  · have := h₂ o (List.mem_of_find?_eq_some ho)
    rw [hd] at this
    simpa using this

/-- `LazyArgs.machineSrc_step`, where the declarations for the comparisons are asked only for the operations that there are. -/
theorem machineSrc_prep {ζ : Sigs} {E E' : Env ζ} {B : Binds ζ} {lps : List Name} {P : List ConstantInfo} {view view' : EnvView}
    {cfg : ErasureConfig} {F : DefinitionVal → Lean.Expr} (hR : EnvRepl E E') (hL : EnvRepl E' E) (hx : view'.isExtern = view.isExtern)
    (hc : ∀ c, (evalEnvOf view' cfg (P.map (setVal F))).casesOn? c = (evalEnvOf view cfg P).casesOn? c)
    (hd : ∀ c o, decOp? c = some o → decDeclB (evalEnvOf view' cfg (P.map (setVal F))) o = true → decDeclB (evalEnvOf view cfg P) o = true)
    (h : MachineSrc E B lps (evalEnvOf view cfg P)) : MachineSrc E' B lps (evalEnvOf view' cfg (P.map (setVal F))) where
  table c op hk := by
    obtain ⟨har, hz, hs, hax⟩ := h.table c op hk
    refine ⟨?_, hz, hs, fun ci hci => ?_⟩
    · have hcs := hc c
      simp only [specialArity, evalEnvOf] at har ⊢ hcs
      rw [findDecl_setVal, hcs]
      revert har
      cases findDecl P c with
      | none => exact id
      | some ci => cases ci <;> exact id
    · change findDecl (P.map (setVal F)) c = some ci at hci
      rw [findDecl_setVal, Option.map_eq_some_iff] at hci
      obtain ⟨ci₀, h₀, rfl⟩ := hci
      have := hax ci₀ h₀
      simp only [evalEnvOf, axiomatized, setVal_name, hx] at this ⊢
      cases ci₀ <;> exact this
  natNE e he hr := h.natNE e he (erasableS_envRepl hL hr)
  spineNE c us as op hk hl hr := h.spineNE c us as op hk hl (erasableS_envRepl hL hr)
  tableNS := h.tableNS
  natDecl := by
    obtain ⟨⟨c₀, h₀, r₀⟩, ⟨c₁, h₁, r₁⟩⟩ := h.natDecl
    exact ⟨⟨c₀, ctor_of_setVal h₀, r₀⟩, ⟨c₁, ctor_of_setVal h₁, r₁⟩⟩
  tableKn := h.tableKn
  tableLvl c op ci hk hci := by
    change findDecl (P.map (setVal F)) c = some ci at hci
    rw [findDecl_setVal, Option.map_eq_some_iff] at hci
    obtain ⟨ci₀, h₀, rfl⟩ := hci
    rw [setVal_levelParams]; exact h.tableLvl c op ci₀ hk h₀
  natRecKn c ci hci hk := by
    change findDecl (P.map (setVal F)) c = some ci at hci
    rw [findDecl_setVal, Option.map_eq_some_iff] at hci
    obtain ⟨ci₀, h₀, rfl⟩ := hci
    obtain ⟨rv, rfl⟩ := h.natRecKn c ci₀ h₀ hk
    exact ⟨rv, rfl⟩
  natCases c iv hk := h.natCases c iv (by rw [← hc]; exact hk)
  boolNP hp := h.boolNP (propInductive_envRepl hL hp)
  defeq hk hl hv ht := srcConv_envRepl hR hL (h.defeq hk hl hv (trM_envRepl hL ht))
  dec :=
    { np := fun c o hk ho hp => h.dec.np c o hk (hd c o hk ho) (propInductive_envRepl hL hp)
      defeq := fun hk ho hk' hf ht => srcConv_envRepl hR hL (h.dec.defeq hk (hd _ _ hk ho) hk' hf (trM_envRepl hL ht))
      prop := fun x y hk ho => erasableS_envRepl hR (h.dec.prop x y hk (hd _ _ hk ho))
      pf := fun x y hk ho => erasableS_envRepl hR (h.dec.pf x y hk (hd _ _ hk ho)) }
  boolDecl := by
    obtain ⟨hi, ⟨c₀, h₀, r₀⟩, ⟨c₁, h₁, r₁⟩⟩ := h.boolDecl
    refine ⟨?_, ⟨c₀, ctor_of_setVal h₀, r₀⟩, ⟨c₁, ctor_of_setVal h₁, r₁⟩⟩
    simp only [IndIdOf, evalEnvOf] at hi ⊢
    rw [findDecl_setVal]
    revert hi
    cases findDecl P ``Bool with
    | none => exact id
    | some ci => cases ci <;> exact id
  natBinds := h.natBinds

/-! ## The step without a check -/

/-- **`ValsConv` and `Conv` give the step.** -/
theorem stepOK_of_conv {p : FrontProg} (hF : FrontHyp p) {F : DefinitionVal → Lean.Expr} (hV : ValsConv F p.P) {e' : Lean.Expr}
    (he : Conv p.E p.B p.lps p.e e') : StepOK p F e' := by
  obtain ⟨T, hT⟩ := hF.hty
  obtain ⟨t', ht', hq⟩ := he p.t T hF.he hT
  exact ⟨progEnv_setVal F hF.henv hF.hwf hV, t', T, ht', hq.symm⟩

/-- **Unfolding definitions of the program is a step, without a check**: panics and default proofs (`PrepOwn.lean`). -/
theorem step_own {p : FrontProg} (hF : FrontHyp p) {tab : Table} (h : OwnTable tab p.P) :
    StepOK p (fun v => lazyArgs tab v.value) (lazyArgs tab p.e) :=
  stepOK_of_conv hF (valsConv_own hF.henv h) (conv_own hF.henv hF.hwf h p.lps p.e)

/-! ## The text -/

/-- The new program satisfies the premise of the main theorem, in an environment that agrees with the user's. -/
theorem frontHyp_step {p : FrontProg} (hF : FrontHyp p) {F : DefinitionVal → Lean.Expr} {e' : Lean.Expr} (hS : StepOK p F e')
    {view' : EnvView} (hview : ViewAgrees view' (p.P.map (setVal F))) (hpre : PreDefsB p.E p.B view' p.cfg p.P)
    (hc : SingleBlocks p.P ∨ CasesKept F view' p.cfg p.P) :
    ∃ (E' : Env p.ζ) (t' : Metalean.Expr p.ζ p.lps.length 0), FrontHyp (stepProg p F view' e' E' t') ∧ EnvRepl p.E E' ∧
      EnvRepl E' p.E ∧ ∀ T, Defeq p.E .nil p.t p.t T → Defeq E' .nil t' p.t T := by
  obtain ⟨⟨E', hP', hE', hR, hL⟩, t', T, ht', hq⟩ := hS
  refine ⟨E', t', ⟨hP', hE', hview, preDefsB_setVal F hR hc hpre, trM_envRepl hR ht', T, defeq_envRepl hR hq.right⟩, hR, hL, fun T' hT' => ?_⟩
  exact defeq_envRepl hR (Metalean.Defeq.retype hF.hwf .nil hq hT').symm

/-- **The main term of `p` is the number `n` by definition**, in the typed environment of `p`. This does not ask for an evaluation: the
rules of `LeanMN.Eval` evaluate both branches of an `if`, and stop at an axiom. -/
def EqNum (p : FrontProg) (n : Nat) : Prop :=
  ∃ ηN : Metalean.Head p.ζ (.inductive natSig), p.B ``Nat = some (.ind ηN 0) ∧ ∃ T, Defeq p.E .nil p.t (natLitM ηN n) T

/-- A program that evaluates to `n` is `n` by definition. -/
theorem eqNum_of_eval {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) {n : Nat} (hn : LeanMN.Eval p n) : EqNum p n := by
  obtain ⟨ηN, _, _, hN, -, -⟩ := id hM.src.natBinds
  obtain ⟨T, hT⟩ := hF.hty
  exact ⟨ηN, hN, T, defeq_of_eval hF hM hN hn hT⟩

/-- There is at most one such number. -/
theorem eqNum_unique {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) {n m : Nat} (hn : EqNum p n) (hm : EqNum p m) : m = n := by
  obtain ⟨ηN, hN, T, h⟩ := hn
  obtain ⟨ηN', hN', T', h'⟩ := hm
  cases hN.symm.trans hN'
  have h'' := Metalean.Defeq.retype hF.hwf .nil h' h.left
  exact Middle.Typed.natLitM_inj hF.hwf (Iface8.natLev_of_src hM.src (lps' := p.lps) ηN hN) (h''.symm.trans h)

/-- **The λpure program that the command makes from `s` evaluates to `m`**, for every choice of the optional λ□ passes `o` and of the stage `st` before
them (`Middle.Word.Stage`: `.id` for `compileK4E`, `unbStage` for a program with machine words), if `s` passes the two cheap checks. What follows for a text depends on the module: `PureVal.text` for the module of `Route.text`, `Middle/Inline/Big` for the one with
its own number functions. -/
def PureVal (s : FrontSrc) (m : Nat) : Prop :=
  Middle.ComposeK.Iface9.frontEndB s = true → Middle.ComposeK.Iface15.frontChecksCB s = true →
    ∀ (st : Middle.Word.Stage) (o : Middle.Red.BoxOpts) (ds : Array (Decl .impure)), Middle.Word.runKS st 3 s o = some ds →
      PureN.Eval ds m ∧ wcheck ds = true

theorem PureVal.text {s : FrontSrc} {m : Nat} (h : PureVal s m) (r : Route) (ds : Array (Decl .impure)) (txt : String)
    (ht : r.frontText s = .ok (ds, txt)) : ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q m := by
  unfold Route.frontText at ht
  split at ht
  · rename_i hf
    split at ht
    · rename_i hc
      split at ht
      · rename_i ds' hrun
        split at ht
        · rename_i txt' htxt
          cases ht
          obtain ⟨h1, h2⟩ := h hf hc .id r.box ds ((Middle.Word.runKS_id ..).trans hrun)
          exact Route.text_correct h1 h2 htxt
        · cases ht
      · cases ht
    · cases ht
  · cases ht

/-- `step_pure` at a given environment `E'` and main term `t'` of the new program, as `frontHyp_step` gives them. -/
theorem step_pure_at {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) (hOp : OpTypes p.E p.B) {F : DefinitionVal → Lean.Expr}
    {s : FrontSrc} (hP : s.P = p.P.map (setVal F)) (hcfg : s.cfg = Middle.FrontProg.Inst.cfgK) (hpc : p.cfg = s.cfg)
    {E' : Env p.ζ} {t' : Metalean.Expr p.ζ p.lps.length 0} (hF' : FrontHyp (stepProg p F s.view s.e E' t'))
    (hM' : Checked (stepProg p F s.view s.e E' t')) (hR : EnvRepl p.E E') (hL : EnvRepl E' p.E)
    (hq : ∀ T, Defeq p.E .nil p.t p.t T → Defeq E' .nil t' p.t T) :
    ∀ m, LeanMN.Eval (stepProg p F s.view s.e E' t') m → EqNum p m ∧ PureVal s m := by
  refine fun m hm => ⟨?_, ?_⟩
  · obtain ⟨ηN, _, _, hN, -, -⟩ := id hM.src.natBinds
    obtain ⟨T, hT⟩ := hF.hty
    have h := hq T hT
    exact ⟨ηN, hN, T, (defeq_envRepl hL h).symm.trans (defeq_envRepl hL (defeq_of_eval hF' hM' hN hm h.left))⟩
  intro hf hc st o ds hrun
  have hcp := Middle.Word.compileKS_of_run (p := stepProg p F s.view s.e E' t') rfl hpc rfl hrun
  have H := Middle.Word.leanPureS_at st (p := stepProg p F s.view s.e E' t') hcfg hP.symm rfl hpc rfl hF' hM'.src
    (opTypes_envRepl hR hOp) hf hc hcp hm
  exact ⟨H.1, H.2.wcheck⟩

/-- **The λpure program for a source after a step has the number that the user's program is by definition.** The user's program need not
evaluate. -/
theorem step_pure {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) (hOp : OpTypes p.E p.B) {F : DefinitionVal → Lean.Expr}
    {s : FrontSrc} (hS : StepOK p F s.e) (hP : s.P = p.P.map (setVal F)) (hcfg : s.cfg = Middle.FrontProg.Inst.cfgK)
    (hpc : p.cfg = s.cfg) (hview : ViewAgrees s.view s.P) (hx : s.view.isExtern = p.view.isExtern)
    (hpre : PreDefsB p.E p.B s.view p.cfg p.P) (hK : keptB p.σ (evalEnvOf s.view p.cfg s.P) = true) :
    ∃ (E' : Env p.ζ) (t' : Metalean.Expr p.ζ p.lps.length 0), FrontHyp (stepProg p F s.view s.e E' t') ∧
      ∀ m, LeanMN.Eval (stepProg p F s.view s.e E' t') m → EqNum p m ∧ PureVal s m := by
  obtain ⟨hc, hd⟩ := kept_of_B (hP ▸ hK)
  obtain ⟨E', t', hF', hR, hL, hq⟩ := frontHyp_step hF hS (hP ▸ hview) hpre (.inr hc)
  have hsrc : MachineSrc E' p.B p.lps (evalEnvOf s.view p.cfg (p.P.map (setVal F))) := machineSrc_prep hR hL hx hc hd hM.src
  have hM' : Checked (stepProg p F s.view s.e E' t') := ⟨hsrc, by
    show Iface2.boolIndB (p.P.map (setVal F)) _ = true
    rw [boolIndB_setVal]; exact hM.bool⟩
  exact ⟨E', t', hF', step_pure_at hF hM hOp hP hcfg hpc hF' hM' hR hL hq⟩

/-- **The text for a source after a step is correct for the number that the user's program is by definition.** The user's program need not
evaluate. -/
theorem step_value {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) (hOp : OpTypes p.E p.B) {F : DefinitionVal → Lean.Expr}
    {s : FrontSrc} (hS : StepOK p F s.e) (hP : s.P = p.P.map (setVal F)) (hcfg : s.cfg = Middle.FrontProg.Inst.cfgK)
    (hpc : p.cfg = s.cfg) (hview : ViewAgrees s.view s.P) (hx : s.view.isExtern = p.view.isExtern)
    (hpre : PreDefsB p.E p.B s.view p.cfg p.P) (hK : keptB p.σ (evalEnvOf s.view p.cfg s.P) = true) :
    ∃ (E' : Env p.ζ) (t' : Metalean.Expr p.ζ p.lps.length 0), FrontHyp (stepProg p F s.view s.e E' t') ∧
      ∀ m, LeanMN.Eval (stepProg p F s.view s.e E' t') m → EqNum p m ∧
        ∀ (r : Route) (ds : Array (Decl .impure)) (txt : String), r.frontText s = .ok (ds, txt) →
          ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q m := by
  obtain ⟨E', t', hF', H⟩ := step_pure hF hM hOp hS hP hcfg hpc hview hx hpre hK
  exact ⟨E', t', hF', fun m hm => ⟨(H m hm).1, (H m hm).2.text⟩⟩

/-- **The text for a source after a step is correct for the user's value** (`lazy_text` with `StepOK` in place of `ValsConv` and `Conv`). -/
theorem step_text {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) (hOp : OpTypes p.E p.B) {F : DefinitionVal → Lean.Expr}
    {s : FrontSrc} (hS : StepOK p F s.e) (hP : s.P = p.P.map (setVal F)) (hcfg : s.cfg = Middle.FrontProg.Inst.cfgK)
    (hpc : p.cfg = s.cfg) (hview : ViewAgrees s.view s.P) (hx : s.view.isExtern = p.view.isExtern)
    (hpre : PreDefsB p.E p.B s.view p.cfg p.P) (hK : keptB p.σ (evalEnvOf s.view p.cfg s.P) = true)
    {r : Route} {ds : Array (Decl .impure)} {txt : String} (ht : r.frontText s = .ok (ds, txt))
    {n : Nat} (hn : LeanMN.Eval p n) :
    ∃ (E' : Env p.ζ) (t' : Metalean.Expr p.ζ p.lps.length 0), FrontHyp (stepProg p F s.view s.e E' t') ∧
      ∀ m, LeanMN.Eval (stepProg p F s.view s.e E' t') m → m = n ∧
        ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q n := by
  obtain ⟨E', t', hF', H⟩ := step_value hF hM hOp hS hP hcfg hpc hview hx hpre hK
  refine ⟨E', t', hF', fun m hm => ?_⟩
  obtain ⟨he, hq⟩ := H m hm
  obtain rfl := eqNum_unique hF hM (eqNum_of_eval hF hM hn) he
  exact ⟨rfl, hq r ds txt ht⟩

/-! ## The check and the end theorem -/

/-- What the check gives: the front of the user's program, the step, and the premise on the operations of `Nat` (`MachineSrc`), from any of the
checks of `Middle.Word.machAny`. -/
abbrev Prepared (u : FrontSrc) (new : Name → Option Lean.Expr) (e' : Lean.Expr) : Type _ :=
  {r : FrontOK u // (StepOK r.1 (valOf new) e' ∧ PreDefsB r.1.E r.1.B (prepView u.view new) r.1.cfg r.1.P ∧
      SlotsOK r.1.E r.1.B r.1.view (prepView u.view new) r.1.cfg r.1.P) ∧
    MachineSrc r.1.E r.1.B r.1.lps r.1.σ ∧ (∃ k, Iface2.opTypesR k r = true) ∧ Iface2.boolIndB u.P Middle.Typed.lenvS = true ∧
      keptB (evalEnvOf u.view u.cfg u.P) (evalEnvOf (prepView u.view new) u.cfg (prepSrc u new e').P) = true}

/-- **The check of the preparation**, or what is rejected. `fs` are the fuels of the generator and `ks` the parameters of the checks of the
operations, as in `Lazy.envD`. -/
def prepD (fs ks : List Nat) (u : FrontSrc) (new : Name → Option Lean.Expr) (e' : Lean.Expr) : Except String (Prepared u new e') :=
  if hb : Iface2.boolIndB u.P Middle.Typed.lenvS = true then
  if hk : keptB (evalEnvOf u.view u.cfg u.P) (evalEnvOf (prepView u.view new) u.cfg (prepSrc u new e').P) = true then
    match frontGenC fs u new (prepView u.view new) e' with
    | .error e => .error e
    | .ok ⟨r, hr⟩ =>
      if h : Middle.Word.machAny ks r = true then
        if ho : ks.any (Iface2.opTypesR · r) = true then
          .ok ⟨r, hr, Middle.Word.machineSrc_of_any r h, (List.any_eq_true.1 ho).imp fun _ h => h.2, hb, hk⟩
        else .error "the types of Nat.beq and Nat.sub (opTypesR)"
      else .error "the checks of the kernel operations (machAny)"
  else .error "the step changes a `casesOn` or a declaration of the comparisons (keptB)"
  else .error "the declaration of `Bool` (boolIndB)"

/-- **The computed premise of `prep_text`.** -/
def prepCheckD (fs ks : List Nat) (u : FrontSrc) (new : Name → Option Lean.Expr) (e' : Lean.Expr) : Bool :=
  match prepD fs ks u new e' with
  | .ok _ => true
  | .error _ => false

/-- **The value at a result `r₀` of the check**: the user's program is that of `r₀`. -/
theorem prep_pure_at {u : FrontSrc} {new : Name → Option Lean.Expr} {e' : Lean.Expr}
    (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (r₀ : Prepared u new e') :
    ∃ p' : FrontProg,
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK r₀.1.1.E r₀.1.1.B r₀.1.1.view p'.view r₀.1.1.cfg r₀.1.1.P ∧ (∀ n, LeanMN.Eval r₀.1.1 n → EqNum r₀.1.1 n) ∧
          ∀ m, LeanMN.Eval p' m → (EqNum r₀.1.1 m ∧ ∀ n, EqNum r₀.1.1 n → n = m) ∧ PureVal (prepSrc u new e') m := by
  obtain ⟨r₀, ⟨hS, hpre, hslot⟩, hsrc, ⟨k', hk'⟩, hb, hK⟩ := r₀
  have hOp := Iface2.opTypes_of_B hk'
  obtain ⟨⟨P, ζ, E, B, view, cfg, lps, e, t⟩, hP, hv, hc, hl, he, hF⟩ := r₀
  dsimp only at hP hv hc hl he
  subst hP hv hc hl he
  obtain ⟨E', t', hF', H⟩ := step_pure (s := prepSrc u new e') hF ⟨hsrc, hb⟩ hOp hS (prepSrc_P u new e') hcfg rfl
    (by rw [prepSrc_P]; exact viewAgrees_prep hF.hview new) rfl hpre hK
  exact ⟨_, ⟨(prepSrc_P u new e').symm, rfl, rfl, rfl, hF'⟩, hslot,
    fun n hn => eqNum_of_eval hF ⟨hsrc, hb⟩ hn,
    fun m hm => ⟨⟨(H m hm).1, fun n hn => eqNum_unique hF ⟨hsrc, hb⟩ (H m hm).1 hn⟩, (H m hm).2⟩⟩

/-- **`prep_value` without the module**: the number `m` is the value of the λpure program (`PureVal`). -/
theorem prep_pure_all {u : FrontSrc} {new : Name → Option Lean.Expr} {e' : Lean.Expr} {fs ks : List Nat}
    (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (h : prepCheckD fs ks u new e' = true) :
    ∃ p p' : FrontProg, (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p) ∧
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → EqNum p n) ∧
          ∀ m, LeanMN.Eval p' m → (EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧ PureVal (prepSrc u new e') m := by
  unfold prepCheckD at h
  split at h
  · rename_i r₀ _
    obtain ⟨p', hp'⟩ := prep_pure_at hcfg r₀
    exact ⟨r₀.1.1, p', r₀.1.2, hp'⟩
  · cases h

/-- **`prep_value` for all texts together**: the user's program `p` and the prepared program `p'` are the same for every text that the command
writes. -/
theorem prep_value_all {u : FrontSrc} {new : Name → Option Lean.Expr} {e' : Lean.Expr} {fs ks : List Nat}
    (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (h : prepCheckD fs ks u new e' = true) :
    ∃ p p' : FrontProg, (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p) ∧
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → EqNum p n) ∧
          ∀ m, LeanMN.Eval p' m → (EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
            ∀ (r : Route) (ds : Array (Decl .impure)) (txt : String), r.frontText (prepSrc u new e') = .ok (ds, txt) →
              ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q m := by
  obtain ⟨p, p', hp, hp', hS, hE, H⟩ := prep_pure_all hcfg h
  exact ⟨p, p', hp, hp', hS, hE, fun m hm => ⟨(H m hm).1, (H m hm).2.text⟩⟩

/-- **The theorem for the preparation of the source, by definitional equality.** `u` is the source of the user's program, `new` the new values
of its definitions and `e'` the new main term. If the check holds, `p` is the user's program: it has the declarations, the view and the main
term of `u`. If the command writes the text `txt` for the prepared source, and the prepared program evaluates to the number `m`, then the
user's main term is `m` by definition, in the user's environment, it is no other number, and `txt` is the text of a module that is correct
for `m`.

`SlotsOK`: the compiler reads the bodies of recursive functions from the slots `f._unsafe_rec`, which are no part of the typed environment. Each
of them in the prepared program is equal by definition to the one in the user's program, where a recursive call is the function itself.

Not computed: that the prepared program evaluates to a number. -/
theorem prep_value {u : FrontSrc} {new : Name → Option Lean.Expr} {e' : Lean.Expr} {fs ks : List Nat}
    (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (h : prepCheckD fs ks u new e' = true) {r : Route} {ds : Array (Decl .impure)} {txt : String}
    (ht : r.frontText (prepSrc u new e') = .ok (ds, txt)) :
    ∃ p p' : FrontProg, (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p) ∧
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → EqNum p n) ∧
          ∀ m, LeanMN.Eval p' m → (EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
            ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q m := by
  obtain ⟨p, p', hp, hp', hS, hE, H⟩ := prep_value_all hcfg h
  exact ⟨p, p', hp, hp', hS, hE, fun m hm => ⟨(H m hm).1, (H m hm).2 r ds txt ht⟩⟩

/-- **The theorem for the preparation of the source, by evaluation** (`prep_value` where the user's program has a value). If the check
holds, `p` is the user's program. If `p` has the value `n` and the command writes the text `txt` for the prepared source, the prepared
program evaluates to no other number than `n`, and if it evaluates to a number, `txt` is the text of a module that is correct for `n`.

Not computed: the values of the two programs. -/
theorem prep_text {u : FrontSrc} {new : Name → Option Lean.Expr} {e' : Lean.Expr} {fs ks : List Nat}
    (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (h : prepCheckD fs ks u new e' = true) {r : Route} {ds : Array (Decl .impure)} {txt : String}
    (ht : r.frontText (prepSrc u new e') = .ok (ds, txt)) :
    ∃ p : FrontProg, p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p ∧
      ∀ n, LeanMN.Eval p n →
        ∃ p' : FrontProg, p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p' ∧
          ∀ m, LeanMN.Eval p' m → m = n ∧ ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q n := by
  obtain ⟨p, p', ⟨hP, hv, hc, hl, he, hF⟩, ⟨hP', hv', hc', he', hF'⟩, -, hE, H⟩ := prep_value hcfg h ht
  refine ⟨p, hP, hv, hc, hl, he, hF, fun n hn => ⟨p', hP', hv', hc', he', hF', fun m hm => ?_⟩⟩
  obtain ⟨⟨_, hu⟩, hq⟩ := H m hm
  obtain rfl := hu n (hE n hn)
  exact ⟨rfl, hq⟩

end Middle.Inline.Hyd.Prep
