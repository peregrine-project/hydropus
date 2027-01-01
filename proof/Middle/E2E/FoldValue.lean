import Middle.E2E.FoldFun

/-!
# The emitted code of a fold at an input of any length

`code_of_runs_fold` proves the statement `FoldCode` of `FoldWord.lean`.

* `pure_fold`: the λpure program has a value at every list of words.
* `kernelFold_eq`: the function of the kernel is the one that the runs of the source give.
-/

set_option autoImplicit false

/-! ## The end theorem -/

section theEnd
open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Metalean (EnvWF Env Sigs)
open NaturalModel.E4.Gen.Mach (opsChk opsChk_snd runM_ok classP)
open Middle.ComposeK.Iface9 (frontEndB)
open Middle.ComposeK.Iface15 (frontChecksCB)

namespace Hydropus.IO.Fold

universe u

/-- The program `s` has a typed environment, in which the operations of the machine are those of Lean. -/
def FrontOf (s : FrontSrc) : Prop :=
  ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ ∧ OpTypes p.E p.B

/-- The erased program of `e` computes a function of lists of words, and this function is that of `e` in the kernel. -/
def ClassOf (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Prop :=
  ∃ q : GlobalDeclarations × LBTerm, (∃ decls, NaturalModel.E4.Gen.Mach.runM view cfg e = some (decls, q.1, q.2)) ∧
    ∃ f : List ℕ → ℕ, (∀ ws, NaturalModel.E4.Gen.Mach.EvM q.1 (foldE enc q.2 ws) (enc (f ws))) ∧ KernelFold P e f

theorem classOf_of_B {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {k : ℕ} {ns : List Name} {v : EnvView}
    {s : FrontSrc} {S : Lean.Expr} (h : inClassFold k ns v s S = true) : ClassOf (classP v ns) s.view s.cfg s.e := by
  unfold inClassFold at h
  split at h
  case h_2 => cases h
  rename_i q hq
  exact ⟨q, fold_of_acceptFoldM hm hi (fun g hg => opsChk_snd (fun h => opsK_of_B g h) hg) hq⟩

/-- **The λpure program has a value at every list of words.** -/
theorem pure_fold {s : FrontSrc} {P : List ConstantInfo} {b : Middle.Red.BoxOpts} {ds : Array (Decl .impure)} (hcfg : s.cfg = cfgK)
    (h1 : FrontOf s) (h3 : frontEndB s = true) (h4 : frontChecksCB s = true) (hcl : ClassOf P s.view s.cfg s.e) (hp : kernelPure b s = .ok ds) :
    ∃ f : List ℕ → ℕ, KernelFold P s.e f ∧ E2E.NatW.wcheck ds = true ∧ ∀ ws, PureNum ds (foldObs ws) (f ws) := by
  obtain ⟨p, hP, hv, hcf, he, hF, hM, hO⟩ := h1
  obtain ⟨q, ⟨decls, hr⟩, f, hev, hf⟩ := hcl
  obtain ⟨h8, inl, h9⟩ := runM_ok hr
  have hfront : frontM p = .ok q := by
    rw [frontM_eq, hv, hcf, he]
    simp only [frontMDOf, h8, h9]
  obtain ⟨L, hL, hds⟩ := Middle.Word.compileKS_ok (Middle.Word.compileKS_of_run hv hcf he (kernelPure_ok hp))
  obtain ⟨h5, h6⟩ := Middle.Inline.Hyd.frontWf_at (s := s) hcfg hP hv hcf he hF hM hO h3 h4 hL
  rw [hfront] at hL
  cases hL
  refine ⟨f, hf, ((Middle.ComposeK.tailK4 _ _).wf ((Middle.Word.stageFor s).sound.1 _ _ (Middle.EtaOps.etaOps_wfLB_decl h5 h6) rfl) hds).wcheck,
    fun ws => tail_num h5 h6 hds ?_⟩
  -- the term of the observation is the one of `fold_fun`
  have e : ∀ (ws : List ℕ) (o : Obs) (s : LBTerm), Obs.box q.2 o = s →
      Obs.box q.2 (ws.foldl stepO o) = ws.foldl (fun s w => .app (.app (.app q.2 (enc 1)) s) (enc w)) s := by
    intro ws
    induction ws with
    | nil => exact fun _ _ h => h
    | cons w ws ih => exact fun o s h => ih _ _ (by subst h; rfl)
  have h : Obs.box q.2 (foldObs ws) = foldE enc q.2 ws := congrArg (LBTerm.app (.app q.2 (enc 2))) (e ws startO _ rfl)
  unfold BoxNum
  rw [h]
  exact hev ws

/-- **The function of the kernel is the one that the runs of the source give**, on words below `2^63`. -/
theorem kernelFold_eq {P : List ConstantInfo} {e : Lean.Expr} {f g : List ℕ → ℕ} (h : KernelFold P e f) (hr : RunsAtFold P e g) :
    ∀ ws : List ℕ, (∀ w ∈ ws, w < 2 ^ 63) → g ws = f ws := by
  obtain ⟨ζ, E, B, η, t, henv, hE, hNat, hn, ht, hty, hu⟩ := h
  have hc := hr.check
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨cz, z1, z2, z3⟩ := KleeneReal.natCtorB_ok hc.1.1
  obtain ⟨cs, s1, s2, s3⟩ := KleeneReal.natCtorB_ok hc.1.2
  obtain ⟨b0, b1⟩ := KleeneReal.nat_names henv hNat z1 s1 z2 s2 z3 s3
  have hns : ¬ SpecialHead B e := by
    rintro ⟨c', us, b, h1, h2, h3⟩
    have hh := hc.2
    unfold headB at hh
    split at hh
    · cases h1
      obtain ⟨d, hd⟩ := KleeneReal.defnB_ok hh
      obtain ⟨ηc, hB, -⟩ := henv.lookup_def hd
      rw [hB] at h2; cases h2; cases h3
    · cases h1
    · cases hh
  have hns' : ∀ {f a : Lean.Expr}, ¬ SpecialHead B f → ¬ SpecialHead B (.app f a) := fun hf h => hf h
  have lit : ∀ k, TrM E B .nil .nil .nil (.lit (.natVal k)) (natLitM η k) := fun k => (KleeneReal.IsNum.lit k).tr (E := E) hNat b0 b1 rfl rfl
  have st : ∀ (ws : List ℕ) (o : Obs) (s : Metalean.Expr ζ 0 0), TrM E B .nil .nil .nil (o.expr e) s → TrM E B .nil .nil .nil ((ws.foldl stepO o).expr e)
      (ws.foldl (fun s w => .app (.app (.app t (natLitM η 1)) s) (natLitM η w)) s) := by
    intro ws
    induction ws with
    | nil => exact fun _ _ h => h
    | cons w ws ih =>
      exact fun o s h => ih _ _ (.app (hns' (hns' hns)) (.app (hns' hns) (.app hns ht (lit 1)) h) (lit w))
  intro ws hws
  obtain ⟨v, hv, hv'⟩ := hr.run ws hws
  have hP := KleeneReal.subEnv_self henv
  have ha : TrM E B .nil .nil .nil ((foldObs ws).expr e) (foldM η t ws) :=
    .app (hns' hns) (.app hns ht (lit 2)) (st ws _ _ (.app hns ht (lit 0)))
  obtain ⟨t', h1, h2⟩ := (SrcDefeq.sound_of henv hE hP (SrcProof.proofSound henv hE hP) (hv (SrcConv E B .nil))).1 ha (hty ws)
  rw [Middle.Feat.WF.TrM.det hv'.noProj h1 (hv'.tr hNat b0 b1 rfl rfl)] at h2
  exact hu ws _ h2

/-- The observation has small numbers if the words are small. -/
theorem foldObs_small {ws : List ℕ} (h : ∀ w ∈ ws, w < 2 ^ 63) : (foldObs ws).Small := by
  have st : ∀ (ws : List ℕ) (o : Obs), o.Small → (∀ w ∈ ws, w < 2 ^ 63) → (ws.foldl stepO o).Small := by
    intro ws
    induction ws with
    | nil => exact fun _ h _ => h
    | cons w ws ih =>
      exact fun o h hw => ih _ ⟨⟨⟨trivial, show 1 < 2 ^ 63 by decide⟩, h⟩, hw w List.mem_cons_self⟩ fun x hx => hw x (List.mem_cons_of_mem _ hx)
  exact ⟨⟨trivial, show 2 < 2 ^ 63 by decide⟩, st ws _ ⟨trivial, show 0 < 2 ^ 63 by decide⟩ h⟩

/-- **The emitted code of a fold at an input of any length**, from the propositions that the checks give. -/
theorem code_of_props {c : Config} {s : FrontSrc} {P : List ConstantInfo} {ds : Array (Decl .impure)} {o : Output} (hcfg : s.cfg = cfgK)
    (h1 : FrontOf s) (h3 : frontEndB s = true) (h4 : frontChecksCB s = true) (hcl : ClassOf P s.view s.cfg s.e)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    {g : List ℕ → ℕ} (hr : RunsAtFold P s.e g) (ws : List ℕ) (hws : ∀ w ∈ ws, w < 2 ^ 63) :
    o.Runs c (fun call => runObs call (foldObs ws)) fun m₀ res => NumFreed (g ws) m₀ res ∧ (g ws < 2 ^ 63 → res.2 = box (g ws)) := by
  obtain ⟨f, hf, hw, hn⟩ := pure_fold hcfg h1 h3 h4 hcl hp
  rw [kernelFold_eq hf hr ws hws]
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  refine ⟨C, q, hq, ht, fun L μ hμ => ?_⟩
  rcases back_num (route_direct c) hk hq hl hg (foldObs_small hws) (dsBig_wcheck hw) (passes_num (hn ws)) L μ hμ with ⟨res, h4, h5⟩ | h4
  · exact .inl ⟨res, h4, h5, box_of_freed h5⟩
  · exact .inr h4

/-- **The emitted code of a fold at an input of any length** (`FoldCode`). -/
theorem code_of_runs_fold : FoldCode.{u} := by
  intro κ hm hi c fuel u ds o hcfg h k ns v S hcl hp ho hb g hr ws hws
  simp only [checksB, Bool.and_eq_true] at h
  exact code_of_props (s := u.src) hcfg (prepared_front hcfg h.1.1) h.1.2 h.2 (classOf_of_B hm hi hcl) hp ho hb hr ws hws

end Hydropus.IO.Fold
end theEnd
