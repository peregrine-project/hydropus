import Hydropus.IO.FrontErase
import Middle.ComposeK.Iface15.EvalRunMN
import EraseProof.MachineEnv.EnvBuildD

/-!
# From Lean to λpure, for observations: the preparation of the source

The command compiles the prepared program `p'`, whose main term `e'` is by definition the main term `e` of the user's program `p`. A typed application of
`e'` has a typed application of `e` that is equal to it by definition (`obs_back`). So a number of an observation of `p'` is a number of the same
observation of `p`, and the only one (`onlyNum_of_step`). `front_num` puts all stages together. `numsB` computes numbers of `p'`; `Programs` says that they are.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof
open Metalean (Sigs Env EnvWF Defeq)
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv
open Middle.ComposeK.Iface13 Middle.FrontProg.Closed Middle.FrontProg.Inst
open Middle.Inline.Hyd.LazyArgs Middle.Inline.Hyd.Prep
open Middle.ComposeK.Iface15 (evalMA noOrc runsTo leanMN_eval_of_run)

namespace Hydropus.IO

/-- The observation `a` of the prepared main term has a type in the environment `r` of the check. -/
def typedB (fs : List Nat) (u : UserSource) (r : FrontOK u.user) (a : Obs) : Bool :=
  (Lazy.firstOk (fun f => EraseProof.ProgModel.Gen.orErr "" (Lazy.termAt r.2.2.2.2.2.2.henv r.2.2.2.2.2.2.hwf f (a.expr u.main))) fs).toBool

/-- **The numbers of observations of the prepared program, computed**: for each pair in `l` the observation has a type in the environment that the check of
the preparation generates (`frontGenC`, as in `prepD`), and the evaluator of the source, with the bound `k`, gives the number. -/
def numsB (fuel : Option Nat) (k : Nat) (u : UserSource) (l : List (Obs × Nat)) : Bool :=
  l.all (fun a => runsTo (evalMA (evalEnvOf u.src.view u.src.cfg u.src.P) noOrc k (a.1.expr u.main)) a.2) &&
    match frontGenC (Middle.Inline.Hyd.envFuels fuel) u.user u.new (prepView u.user.view u.new) u.main with
    | .ok r => l.all fun a => typedB (Middle.Inline.Hyd.envFuels fuel) u r.1 a.1
    | .error _ => false

/-- The check of the preparation keeps the generated environment. -/
theorem prepD_gen {fs ks : List Nat} {u : FrontSrc} {new : Name → Option Lean.Expr} {e' : Lean.Expr} {r : Prepared u new e'}
    (h : prepD fs ks u new e' = .ok r) : frontGenC fs u new (prepView u.view new) e' = .ok ⟨r.1, r.2.1⟩ := by
  unfold prepD at h
  repeat' split at h
  all_goals cases h
  assumption

/-- For a program in which functions are replaced by equal ones (`u.repl`): the term `e₀` as it was written is equal to the main term of `p`, with a proof in
the typed environment of `p`, as in `compile_correct_replaced`. -/
def Replaced (u : UserSource) (p : FrontProg) : Prop :=
  ∀ e₀ pf, u.repl = some (e₀, pf) → ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀

/-- The user's program `p` and the prepared program `p'` of a source, as in `compile_correct`. The fourth part links `p'` to the check: a number that
`numsB` computes is a number of `p'`. So the premise `SrcNum p'` of the theorems can be computed.

**Replaced functions** (`@[csimp]`). `p` has the main term after the replacements, `u.user.e`. If `u.repl` is empty, this is the term as it was written.
Otherwise `Replaced` has the equation with the written term, which `checksB` checks. That equation is one of two numbers (`ReplOK`), so for a function or a
kit `checksB` refuses every program with replacements, and the theorems then speak of written terms only. -/
def Programs (fuel : Option Nat) (u : UserSource) (p p' : FrontProg) : Prop :=
  (p.P = u.user.P ∧ p.view = u.user.view ∧ p.cfg = u.user.cfg ∧ p.lps = List.nil ∧ p.e = u.user.e ∧ FrontHyp p) ∧
    (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.src.cfg ∧ p'.e = u.src.e ∧ FrontHyp p') ∧
      SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ k l, numsB fuel k u l = true → ∀ a ∈ l, SrcNum p' a.1 a.2) ∧ Replaced u p

/-- The user's program is at the observation `a` the number `n` by definition, and no other number. -/
def OnlyNum (p : FrontProg) (a : Obs) (n : Nat) : Prop := SrcEq p a n ∧ ∀ m, SrcEq p a m → m = n

/-- **An observation of the new main term has one of the old main term that is equal to it by definition.** -/
theorem obs_back {ζ : Sigs} {E E' : Env ζ} {B : Binds ζ} {lps : List Name} (hE : EnvWF E) (hE' : EnvWF E') (hL : EnvRepl E' E) {e e' : Lean.Expr}
    {t t' T : Metalean.Expr ζ lps.length 0} (hns : ¬ SpecialHead B e') (he : TrM E B lps .nil List.nil e t)
    (he' : TrM E' B lps .nil List.nil e' t') (hq : Defeq E' .nil t' t T) :
    ∀ (a : Obs) (s S : Metalean.Expr ζ lps.length 0), TrM E' B lps .nil List.nil (a.expr e') s → Defeq E' .nil s s S →
      ∃ u, TrM E B lps .nil List.nil (a.expr e) u ∧ ∃ U, Defeq E .nil u s U
  | .main, s, S, hs, hS => by
    have h := SimCases.trM_defeq hE' he' hs hq.left hS
    exact ⟨t, he, T, defeq_envRepl hL (hq.symm.trans h)⟩
  | .num n, s, S, hs, hS => ⟨s, trM_envRepl hL hs, S, defeq_envRepl hL hS⟩
  | .app f x, s, S, hs, hS => by
    have hnf : ¬ SpecialHead B (f.expr e') := by
      clear hs hS
      induction f with
      | main => exact hns
      | num _ => rintro ⟨_, _, _, h, -⟩; cases h
      | app g y ih _ => exact fun ⟨c, us, b, hc, hb⟩ => ih ⟨c, us, b, hc, hb⟩
    obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ : ∃ s₁ s₂, s = .app s₁ s₂ ∧ TrM E' B lps .nil List.nil (f.expr e') s₁ ∧
        TrM E' B lps .nil List.nil (x.expr e') s₂ := by
      obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hnf (List.cons (x.expr e') List.nil) hs
      cases has with
      | cons h1 h2 => cases h2; exact ⟨_, _, rfl, hh, h1⟩
    obtain ⟨A, C, t₁, t₂, -⟩ := hS.app_inv
    obtain ⟨u₁, hu₁, U₁, hq₁⟩ := obs_back hE hE' hL hns he he' hq f s₁ _ h₁ t₁
    obtain ⟨u₂, hu₂, U₂, hq₂⟩ := obs_back hE hE' hL hns he he' hq x s₂ _ h₂ t₂
    have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
    have hd := DCong.defeq hE not_false (.app (.leaf hq₁.symm) (.leaf hq₂.symm)) hok (DCong.CtxConv.refl hok) (defeq_envRepl hL hS)
    obtain ⟨u, hu, hr⟩ := TrM.apps hu₁ (.cons hu₂ .nil)
    have hr' := Metalean.WHRedS.defeq hE hok hr hd.right
    exact ⟨u, hu, S, (hd.trans hr').symm⟩

/-- The premise of the main theorem for an observation. -/
theorem frontHyp_term {p : FrontProg} (hF : FrontHyp p) {e : Lean.Expr} {t T : Metalean.Expr p.ζ p.lps.length 0}
    (he : TrM p.E p.B p.lps .nil List.nil e t) (ht : Defeq p.E .nil t t T) : FrontHyp (withTerm p e t) :=
  ⟨hF.henv, hF.hwf, hF.hview, hF.hpre, he, T, ht⟩

/-- **The number of an observation of the prepared program is the number of this observation of the user's program, and the only one.** -/
theorem onlyNum_of_step {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) {F : DefinitionVal → Lean.Expr} {view' : EnvView} {e' : Lean.Expr}
    {E' : Env p.ζ} {t' T : Metalean.Expr p.ζ p.lps.length 0} (hF' : FrontHyp (stepProg p F view' e' E' t'))
    (hM' : Checked (stepProg p F view' e' E' t')) (hL : EnvRepl E' p.E) (hq : Defeq E' .nil t' p.t T) (hns : ¬ SpecialHead p.B e') {a : Obs} {n : Nat}
    (h : SrcNum (stepProg p F view' e' E' t') a n) : OnlyNum p a n := by
  obtain ⟨s, hFs, hev⟩ := h
  obtain ⟨S, hS⟩ := hFs.hty
  obtain ⟨u, hu, U, hus⟩ := obs_back hF.hwf hF'.hwf hL hns hF.he hF'.he hq a s S hFs.he hS
  obtain ⟨ηN, _, _, hN, -, -⟩ := id hM.src.natBinds
  have hn : Defeq E' .nil s (natLitM ηN n) S := defeq_of_eval hFs ⟨hM'.src, hM'.bool⟩ hN hev hS
  have hFu := frontHyp_term hF hu hus.left
  have hnu : EqNum (withTerm p (a.expr p.e) u) n :=
    ⟨ηN, hN, U, hus.trans (Metalean.Defeq.retype hF.hwf .nil (defeq_envRepl hL hn) hus.right)⟩
  refine ⟨⟨u, hFu, hnu⟩, fun m ⟨w, hFw, ηN', hN', W, hw⟩ => ?_⟩
  have hwu := SimCases.trM_defeq hF.hwf hFw.he hu hw.left hus.left
  exact eqNum_unique hFu ⟨hM.src, hM.bool⟩ hnu ⟨ηN', hN', W, hwu.symm.trans hw⟩

/-- **The step to a program `s` with other values**: the general part of `front_at`. One program `p'` serves for the value of the main term and, if this term passes
`plainB`, for observations. -/
theorem front_step {b : Middle.Red.BoxOpts} {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) (hOp : OpTypes p.E p.B) (hcfg : p.cfg = cfgK)
    {F : DefinitionVal → Lean.Expr} {s : FrontSrc} (hS : StepOK p F s.e) (hP : s.P = p.P.map (setVal F)) (hcf : s.cfg = p.cfg)
    (hview : ViewAgrees s.view s.P) (hx : s.view.isExtern = p.view.isExtern) (hpre : PreDefsB p.E p.B s.view p.cfg p.P)
    (hK : keptB p.σ (evalEnvOf s.view p.cfg s.P) = true) {ds : Array (Decl .impure)}
    (h3 : Middle.ComposeK.Iface9.frontEndB s = true) (h4 : Middle.ComposeK.Iface15.frontChecksCB s = true) (hp : kernelPure b s = .ok ds) :
    ∃ p', (p'.P = s.P ∧ p'.view = s.view ∧ p'.cfg = s.cfg ∧ p'.e = s.e ∧ FrontHyp p') ∧
      (∀ m, LeanMN.Eval p' m → EqNum p m ∧ PureVal s m) ∧
      (plainB s = true → E2E.NatW.wcheck ds = true ∧ ∀ a n, SrcNum p' a n → OnlyNum p a n ∧ PureNum ds a n) ∧
        (∀ (k : Nat) (a : Obs) (n : Nat) (t S : Metalean.Expr p.ζ p.lps.length 0), TrM p.E p.B p.lps .nil List.nil (a.expr s.e) t → Defeq p.E .nil t t S →
          runsTo (evalMA (evalEnvOf s.view s.cfg s.P) noOrc k (a.expr s.e)) n = true → SrcNum p' a n) ∧
        ∀ orc, EraseProof.ProgModel.Gen.CRecC (evalEnvOf s.view s.cfg s.P) orc (SrcConv p.E p.B p.lps) → ∀ (k n : Nat),
          (evalMA (evalEnvOf s.view s.cfg s.P) orc k s.e).bind Middle.ComposeK.Iface15.litOf = some n → LeanMN.Eval p' n := by
  obtain ⟨hcs, hds⟩ := kept_of_B (hP ▸ hK)
  obtain ⟨E', t', hF', hR, hL, hq⟩ := frontHyp_step hF hS (hP ▸ hview) hpre (.inr hcs)
  have hsrc' := machineSrc_prep hR hL hx hcs hds hM.src
  obtain ⟨T, hT⟩ := hF.hty
  have hM' : Checked (stepProg p F s.view s.e E' t') := ⟨hsrc', by
    show EraseProof.Machine.Iface2.boolIndB (p.P.map (setVal F)) _ = true
    rw [boolIndB_setVal]; exact hM.bool⟩
  have hcp := Middle.Word.compileKS_of_run (s := s) (p := stepProg p F s.view s.e E' t') rfl hcf.symm rfl (kernelPure_ok hp)
  refine ⟨stepProg p F s.view s.e E' t', ⟨hP.symm, rfl, hcf.symm, rfl, hF'⟩,
    step_pure_at hF hM hOp hP (hcf.trans hcfg) hcf.symm hF' hM' hR hL hq, fun hpl => ?_, fun k a n t S ht hS h => ?_, fun orc hC k n h => ?_⟩
  · obtain ⟨hw, H⟩ := leanPure_obs (s := s) (p := stepProg p F s.view s.e E' t') (hcf.trans hcfg) hP.symm rfl hcf.symm rfl hF' hsrc' (Middle.Inline.Hyd.LazyArgs.opTypes_envRepl hR hOp) h3 h4 hpl hcp
    have hns : ¬ SpecialHead p.B s.e := by
      refine plainAt_head (σ := evalEnvOf s.view s.cfg s.P) (E := E') ?_ hpl
      show ProgEnv s.P p.ζ E' p.B
      rw [hP]
      exact hF'.henv
    exact ⟨hw, fun a n h => ⟨onlyNum_of_step hF hM hF' hM' hL (hq T hT) hns h, H a n h⟩⟩
  · rw [hP, hcf] at h
    exact ⟨t, frontHyp_term hF' (trM_envRepl hR ht) (defeq_envRepl hR hS), leanMN_eval_of_run h⟩
  · -- a call that is convertible to its body in the environment of `p` is so in that of the new program
    obtain ⟨v, hv, hn⟩ := Option.bind_eq_some_iff.1 h
    cases Middle.ComposeK.Iface15.litOf_some hn
    have hC' : EraseProof.ProgModel.Gen.CRecC (evalEnvOf s.view s.cfg s.P) orc (SrcConv E' p.B p.lps) := fun c us ci pre vs h1 h2 _ _ htr =>
      srcConv_envRepl hR hL (hC c us ci pre vs h1 h2 (trM_envRepl hL htr))
    have := Middle.ComposeK.Iface15.evalMA_sound _ orc _ hC' k _ _ hv
    rw [hP, hcf] at this
    exact ⟨_, this, rfl⟩

/-- `front_all` at a result of the check of the preparation; `p` is the user's program that the check generates. -/
theorem front_at {b : Middle.Red.BoxOpts} {u : UserSource} {ds : Array (Decl .impure)} (hcfg : u.user.cfg = cfgK) (r₀ : Prepared u.user u.new u.main)
    (h3 : Middle.ComposeK.Iface9.frontEndB u.src = true) (h4 : Middle.ComposeK.Iface15.frontChecksCB u.src = true) (hp : kernelPure b u.src = .ok ds) :
    ∃ p', (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.src.cfg ∧ p'.e = u.src.e ∧ FrontHyp p') ∧
      ((∀ n, LeanMN.Eval r₀.1.1 n → EqNum r₀.1.1 n) ∧
        ∀ m, LeanMN.Eval p' m → (EqNum r₀.1.1 m ∧ ∀ n, EqNum r₀.1.1 n → n = m) ∧ PureVal u.src m) ∧
      (plainB u.src = true → E2E.NatW.wcheck ds = true ∧ ∀ a n, SrcNum p' a n → OnlyNum r₀.1.1 a n ∧ PureNum ds a n) ∧
        (∀ fs k a n, typedB fs u r₀.1 a = true → runsTo (evalMA (evalEnvOf u.src.view u.src.cfg u.src.P) noOrc k (a.expr u.main)) n = true →
          SrcNum p' a n) ∧ ∀ k n, Middle.Inline.Hyd.preparedValue r₀ k = some n → LeanMN.Eval p' n := by
  obtain ⟨r₀, ⟨hS, hpre, hslot⟩, hsrc, ⟨k', hk'⟩, hb, hK⟩ := r₀
  have hOp := EraseProof.Machine.Iface2.opTypes_of_B hk'
  obtain ⟨user, new, main, axs, changed, repl⟩ := u
  obtain ⟨⟨P, ζ, E, B, view, cfg, lps, e, t⟩, hP, hv, hc, hl, he, hF⟩ := r₀
  dsimp only at hP hv hc hl he hS hpre hK hcfg
  subst hP hv hc hl he
  obtain ⟨p', hp', V, H, H', Hv⟩ := front_step (s := prepSrc user new main) hF ⟨hsrc, hb⟩ hOp hcfg hS (prepSrc_P user new main) rfl
    (by rw [prepSrc_P]; exact viewAgrees_prep hF.hview new) rfl hpre hK h3 h4 hp
  refine ⟨p', hp', ⟨fun n hn => eqNum_of_eval hF ⟨hsrc, hb⟩ hn, fun m hm => ⟨⟨(V m hm).1, fun n hn => eqNum_unique hF ⟨hsrc, hb⟩ (V m hm).1 hn⟩, (V m hm).2⟩⟩,
    H, fun fs k a n h1 h2 => ?_, fun k n h => Hv _ (Middle.Inline.Hyd.convOracle_sound E B hF.hwf _) k n h⟩
  obtain ⟨⟨s, hs, S, hS⟩, -⟩ := EraseProof.ProgModel.Gen.holds_of_ok h1
  exact H' k a n s S hs hS h2

/-- **From Lean to λpure**, for the value of the main term and for observations, with the same two programs. `ds` is compiled from the closure alone, before any input is
known. The part on observations holds for every one that has a number in the source; a driver uses `Obs.Asked`. By the last part `p'` has the value that `sourceValue` computes.

`plainB` is a computed check of the prepared main term: it is a term with another head than an inductive type, a constructor, a `casesOn`, a recursor or a
quotient constant. A definition for the term passes. -/
theorem front_all {b : Middle.Red.BoxOpts} {fuel : Option Nat} {u : UserSource} {ds : Array (Decl .impure)} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) (hp : kernelPure b u.src = .ok ds) :
    ∃ p p', Programs fuel u p p' ∧ (∀ n, LeanMN.Eval p n → EqNum p n) ∧
      (∀ m, LeanMN.Eval p' m → (EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧ PureVal u.src m) ∧
      (plainB u.src = true → E2E.NatW.wcheck ds = true ∧ ∀ a n, SrcNum p' a n → OnlyNum p a n ∧ PureNum ds a n) ∧
      ∀ k n, Middle.Inline.Hyd.sourceValue fuel u k = some n → LeanMN.Eval p' n := by
  simp only [checksB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h3⟩, h4⟩ := h
  have h := Middle.Inline.Hyd.sourceEnvB_prep h1
  unfold prepCheckD at h
  split at h
  · rename_i r₀ hr
    obtain ⟨p', hp', V, H, H', Hv⟩ := front_at hcfg r₀ h3 h4 hp
    refine ⟨r₀.1.1, p', ⟨r₀.1.2, hp', by rw [hp'.2.1]; exact r₀.2.1.2.2, fun k l hl a ha => ?_, fun e₀ pf he => ?_⟩, V.1, V.2, H, fun k n h => ?_⟩
    · unfold numsB at hl
      rw [prepD_gen hr, Bool.and_eq_true] at hl
      exact H' _ k a.1 a.2 (List.all_eq_true.1 hl.2 a ha) (List.all_eq_true.1 hl.1 a ha)
    · have h := Middle.Inline.Hyd.sourceEnvB_repl he h1
      unfold replCheckD replD at h
      rw [hr] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i t _
        exact ⟨t.1, t.2⟩
    · unfold Middle.Inline.Hyd.sourceValue at h
      split at h
      · rename_i r hr'
        cases hr.symm.trans (Middle.Inline.Hyd.prepD_of_sourceEnv hr')
        exact Hv k n h
      · cases h
  · cases h

/-- `front_all` for observations. -/
theorem front_num {b : Middle.Red.BoxOpts} {fuel : Option Nat} {u : UserSource} {ds : Array (Decl .impure)} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) (hpl : plainB u.src = true) (hp : kernelPure b u.src = .ok ds) :
    ∃ p p', Programs fuel u p p' ∧ E2E.NatW.wcheck ds = true ∧ ∀ a n, SrcNum p' a n → OnlyNum p a n ∧ PureNum ds a n := by
  obtain ⟨p, p', hP, -, -, H, -⟩ := front_all hcfg h hp
  exact ⟨p, p', hP, H hpl⟩

end Hydropus.IO
