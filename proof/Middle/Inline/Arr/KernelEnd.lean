import Middle.Inline.Arr.FastText
import Middle.Inline.Arr.Source
import Middle.Inline.Hyd.PrepEq

/-!
# From the kernel term to the text, for programs with primitive types

The step from the user's program to the prepared one, and the run of the front, are those of the command (`Inline/Hyd/Prep*.lean`). There the conclusion
is about λpure (`Prep.PureVal`); here it stops at λ□ (`BoxVal`), because the arrays need another way from λ□ to λpure (`arrOfBoxK`).

* `prep_src_at`: `Prep.prep_pure_at` with what the front needs of the prepared program (`Ready`) in place of `PureVal`.
* **`kernel_correct`**, **`kernel_correct_replaced`**: if the checks hold and the prepared program evaluates to `m`, then the user's term is `m`, and the text is
  that of a module that is correct for `m`. The second is for a program in which functions are replaced by theorems `@f = @g`.
* `kernel_correct_words`, `kernel_correct_words_replaced`: the same about the user's own program, in which the operations on words have their names.

A program with arrays or byte arrays always has replacements, so the theorem to cite is `kernel_correct_words_replaced` or `kernel_correct_replaced`.
-/

open Lean Erasure EraseProof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open LcnfProof.PassB.N (LBEvalS RNatS)
open AsmNat (enc)
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface13 Middle.ComposeK.Iface15
open Middle.Inline.Hyd Middle.Inline.Hyd.LazyArgs Middle.Inline.Hyd.Prep
open Middle.EtaOps

namespace Middle.Inline.Arr

/-! ## The prepared program -/

/-- What the front needs of a program: its typed environment, and the operations of `Nat` in it. -/
structure Ready (p : FrontProg) : Prop where
  hyp : FrontHyp p
  src : MachineSrc p.E p.B p.lps p.σ
  ops : OpTypes p.E p.B

/-- **The program after a step** (`Prep.step_pure` with `Ready`). -/
theorem step_ready {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) (hOp : OpTypes p.E p.B) {F : DefinitionVal → Lean.Expr}
    {s : FrontSrc} (hS : StepOK p F s.e) (hP : s.P = p.P.map (setVal F)) (hview : ViewAgrees s.view s.P)
    (hx : s.view.isExtern = p.view.isExtern) (hpre : PreDefsB p.E p.B s.view p.cfg p.P) (hK : keptB p.σ (evalEnvOf s.view p.cfg s.P) = true) :
    ∃ (E' : Metalean.Env p.ζ) (t' : Metalean.Expr p.ζ p.lps.length 0), Ready (stepProg p F s.view s.e E' t') ∧
      ∀ m, LeanMN.Eval (stepProg p F s.view s.e E' t') m → EqNum p m := by
  obtain ⟨hc, hd⟩ := kept_of_B (hP ▸ hK)
  obtain ⟨E', t', hF', hR, hL, hq⟩ := frontHyp_step hF hS (hP ▸ hview) hpre (.inr hc)
  have hsrc : MachineSrc E' p.B p.lps (evalEnvOf s.view p.cfg (p.P.map (setVal F))) := machineSrc_prep hR hL hx hc hd hM.src
  have hM' : Checked (stepProg p F s.view s.e E' t') := ⟨hsrc, by
    show Iface2.boolIndB (p.P.map (setVal F)) _ = true
    rw [boolIndB_setVal]; exact hM.bool⟩
  refine ⟨E', t', ⟨hF', hsrc, opTypes_envRepl hR hOp⟩, fun m hm => ?_⟩
  obtain ⟨ηN, _, _, hN, -, -⟩ := id hM.src.natBinds
  obtain ⟨T, hT⟩ := hF.hty
  have h := hq T hT
  exact ⟨ηN, hN, T, (defeq_envRepl hL h).symm.trans (defeq_envRepl hL (defeq_of_eval hF' hM' hN hm h.left))⟩

/-- **The prepared program at a result `r₀` of the check** (`Prep.prep_pure_at` with `Ready`). -/
theorem prep_src_at {u : FrontSrc} {new : Name → Option Lean.Expr} {e' : Lean.Expr} (r₀ : Prepared u new e') :
    ∃ p' : FrontProg,
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ Ready p') ∧
        SlotsOK r₀.1.1.E r₀.1.1.B r₀.1.1.view p'.view r₀.1.1.cfg r₀.1.1.P ∧ (∀ n, LeanMN.Eval r₀.1.1 n → EqNum r₀.1.1 n) ∧
          ∀ m, LeanMN.Eval p' m → EqNum r₀.1.1 m ∧ ∀ n, EqNum r₀.1.1 n → n = m := by
  obtain ⟨r₀, ⟨hS, hpre, hslot⟩, hsrc, ⟨k', hk'⟩, hb, hK⟩ := r₀
  have hOp := Iface2.opTypes_of_B hk'
  obtain ⟨⟨P, ζ, E, B, view, cfg, lps, e, t⟩, hP, hv, hc, hl, he, hF⟩ := r₀
  dsimp only at hP hv hc hl he
  subst hP hv hc hl he
  obtain ⟨E', t', hF', H⟩ := step_ready (s := prepSrc u new e') hF ⟨hsrc, hb⟩ hOp hS (prepSrc_P u new e')
    (by rw [prepSrc_P]; exact viewAgrees_prep hF.hview new) rfl hpre hK
  exact ⟨_, ⟨(prepSrc_P u new e').symm, rfl, rfl, rfl, hF'⟩, hslot, fun n hn => eqNum_of_eval hF ⟨hsrc, hb⟩ hn,
    fun m hm => ⟨H m hm, fun n hn => eqNum_unique hF ⟨hsrc, hb⟩ (H m hm) hn⟩⟩

/-! ## The run of the front -/

/-- **The λ□ program of a source has the number of the source**, and the shape that `arrOfBoxK` checks is a premise of the next step. -/
theorem boxP_eval {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P) (hv : p.view = s.view) (hc : p.cfg = s.cfg)
    (he : p.e = s.e) (hR : Ready p) (hf : frontEndB s = true) (hfc : frontChecksCB s = true) {q : LProg} (hq : boxP s = .ok q) {m : Nat}
    (hm : LeanMN.Eval p m) : LBEvalS RNatS defaultFlags q.1 q.2 (enc m) := by
  unfold boxP at hq
  rcases hL : frontMDOf s.view s.cfg s.e with e | L
  · rw [hL] at hq; cases hq
  · rw [hL] at hq
    cases hq
    have hL : frontM p = .ok L := by rw [frontM_eq, hv, hc, he, hL]
    obtain ⟨hwn, hod⟩ := Middle.Inline.Hyd.frontWf_at hcfg hP hv hc he hR.hyp hR.src hR.ops hf hfc hL
    have hLv : LBoxN.Eval L m := Middle.Typed.frontEval_at hcfg hP hv hc he hR.hyp hR.src hR.ops hf hfc hL m hm
    obtain ⟨w, hw, e⟩ := stageP.sound.2 _ _ (enc m) (etaOps_wfLB_decl hwn hod) rfl (etaOps_firstOrder hwn hLv)
    cases e m rfl
    exact hw

/-! ## The theorems -/

/-- The check of the typed environment at the fuels `fs`, with the reason of a refusal (`Hyd.sourceEnv` at any list of fuels). -/
def envOf (fs : List Nat) (u : UserSource) : Except String Unit :=
  match u.repl with
  | none => (prepD fs EraseProof.MachineEnv.Lazy.driverParams u.user u.new u.main).map fun _ => ()
  | some (e₀, pf) => (replD fs EraseProof.MachineEnv.Lazy.driverParams u.user u.new u.main e₀ pf).map fun _ => ()

/-- `envOf` as a Boolean. -/
def envB' (fs : List Nat) (u : UserSource) : Bool := (envOf fs u).toBool

theorem envB'_repl {fs : List Nat} {u : UserSource} {e₀ pf : Lean.Expr} (hr : u.repl = some (e₀, pf)) (h : envB' fs u = true) :
    replCheckD fs EraseProof.MachineEnv.Lazy.driverParams u.user u.new u.main e₀ pf = true := by
  unfold envB' envOf at h
  rw [hr] at h
  dsimp only at h
  unfold replCheckD
  revert h
  cases replD fs EraseProof.MachineEnv.Lazy.driverParams u.user u.new u.main e₀ pf <;> exact id

theorem envB'_prep {fs : List Nat} {u : UserSource} (h : envB' fs u = true) :
    prepCheckD fs EraseProof.MachineEnv.Lazy.driverParams u.user u.new u.main = true := by
  rcases hr : u.repl with _ | ⟨e₀, pf⟩
  · unfold envB' envOf at h
    rw [hr] at h
    dsimp only at h
    unfold prepCheckD
    revert h
    cases prepD fs EraseProof.MachineEnv.Lazy.driverParams u.user u.new u.main <;> exact id
  · exact replCheckD_prep (envB'_repl hr h)

/-- **The computed premises** on a source with primitive types: the check of the typed environment, the two checks of the front, and the shape of the λ□
program. They are those of the command (`checksB`), with `boxChecksK` for the arrays. `fs` are the fuels of the first check; the theorems hold for any. -/
def srcChecksB (fs : List Nat) (u : UserSource) : Bool :=
  envB' fs u && frontEndB u.src && frontChecksCB u.src && match boxP u.src with
    | .ok q => boxChecksK q
    | .error _ => false

/-- **What the command writes** for a source with primitive types: the λpure program and the text. `o` is the list of passes on λpure (`ArrProg.opt`); the
theorems hold for every one. -/
def textP (o : List Passes.Pass) (a : ArrI) (s : FrontSrc) : Except String (ArrProg × String) :=
  match boxP s with
  | .error e => .error e.describe
  | .ok q => match arrOfBoxK q with
    | .error e => .error e
    | .ok p => match textArr a (p.opt o).ds with
      | .error e => .error e
      | .ok txt => .ok (p.opt o, txt)

/-- The text is that of a module that is correct for `m`. -/
def TextOK (a : ArrI) (p : ArrProg) (txt : String) (m : Nat) : Prop :=
  ∃ b b', Middle.RouteRR.RcM.buildModule (a.mod p.ds) = some b ∧ Middle.RouteRR.RcM.buildModule (a.part p.ds) = some b' ∧
    txt = (a.part p.ds).print ∧ CorrectArr a p.ds b b' m

/-- The text for a source with a program `p'` that meets the premises. -/
theorem textP_correct {u : UserSource} {fs : List Nat} {p' : FrontProg} (hcfg : u.user.cfg = cfgK) (h : srcChecksB fs u = true)
    (hs : p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.user.cfg ∧ p'.e = u.main ∧ Ready p') {o : List Passes.Pass} {a : ArrI} {p : ArrProg} {txt : String}
    (ht : textP o a u.src = .ok (p, txt)) {m : Nat} (hm : LeanMN.Eval p' m) : TextOK a p txt m := by
  simp only [srcChecksB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hf⟩, hfc⟩, hb⟩ := h
  obtain ⟨hP, hv, hc, he, hR⟩ := hs
  unfold textP at ht
  split at ht
  · cases ht
  · rename_i q hq
    rw [hq] at hb
    split at ht
    · cases ht
    · rename_i r hr
      split at ht
      · cases ht
      · rename_i t htx
        cases ht
        exact arrK_box_correct hr hb (boxP_eval (s := u.src) hcfg hP hv hc he hR hf hfc hq hm) htx

/-- **From the kernel term to the text, for a program with primitive types.** `p` is the user's program and `p'` the prepared one, which is compiled. If `p'`
evaluates to `m`, then the user's term is `m` by definition and no other number, and the text is that of a module that is correct for `m`. -/
theorem kernel_correct {u : UserSource} {fs : List Nat} (hcfg : u.user.cfg = cfgK) (h : srcChecksB fs u = true) {o : List Passes.Pass} {a : ArrI} {r : ArrProg}
    {txt : String} (ht : textP o a u.src = .ok (r, txt)) :
    ∃ p p' : FrontProg, (p.P = u.user.P ∧ p.view = u.user.view ∧ p.cfg = u.user.cfg ∧ p.lps = List.nil ∧ p.e = u.user.e ∧ FrontHyp p) ∧
      (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.user.cfg ∧ p'.e = u.main ∧ Ready p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → EqNum p n) ∧
          ∀ m, LeanMN.Eval p' m → (EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧ TextOK a r txt m := by
  have h1 : prepCheckD _ _ _ _ _ = true := envB'_prep (by simp only [srcChecksB, Bool.and_eq_true] at h; exact h.1.1.1)
  unfold prepCheckD at h1
  split at h1
  · rename_i r₀ _
    obtain ⟨p', hp', hS, hE, H⟩ := prep_src_at r₀
    exact ⟨r₀.1.1, p', r₀.1.2, hp', hS, hE, fun m hm => ⟨H m hm, textP_correct hcfg h hp' ht hm⟩⟩
  · cases h1

/-- **The same for a program with replacements** (`hr`): in place of functions `f` with a theorem `@f = @g` the functions `g` are compiled. `e₀` is the
user's term. The equation `e₀ = m` has a proof in the typed environment of `u.user`; if `e₀` is by definition a number `n`, then the equation `n = m` of the
literals has a proof there, so `n = m` or the axioms of `u.user` contradict each other. The other clauses are those of `kernel_correct`. -/
theorem kernel_correct_replaced {u : UserSource} {fs : List Nat} {e₀ pf : Lean.Expr} (hr : u.repl = some (e₀, pf)) (hcfg : u.user.cfg = cfgK)
    (h : srcChecksB fs u = true) {o : List Passes.Pass} {a : ArrI} {r : ArrProg} {txt : String} (ht : textP o a u.src = .ok (r, txt)) :
    ∃ p p' : FrontProg, (p.P = u.user.P ∧ p.view = u.user.view ∧ p.cfg = u.user.cfg ∧ p.lps = List.nil ∧ p.e = u.user.e ∧ FrontHyp p) ∧
      (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.user.cfg ∧ p'.e = u.main ∧ Ready p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀ ∧
          ∀ m, LeanMN.Eval p' m →
            (EqProvable p t₀ m ∧ (∀ n, IsNum p t₀ n → LitsProvable p n m) ∧ EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧ TextOK a r txt m := by
  have h1 : replCheckD _ _ _ _ _ _ _ = true := envB'_repl hr (by simp only [srcChecksB, Bool.and_eq_true] at h; exact h.1.1.1)
  unfold replCheckD replD at h1
  split at h1
  · cases h1
  · rename_i r₀ _
    split at h1
    · cases h1
    · rename_i t _
      obtain ⟨p', hp', hS, -, H⟩ := prep_src_at r₀
      obtain ⟨t₀, ht₀, hR⟩ := t
      exact ⟨r₀.1.1, p', r₀.1.2, hp', hS, t₀, ht₀, hR, fun m hm =>
        have hm' := H m hm
        have hwf := r₀.1.2.2.2.2.2.2.hwf
        ⟨⟨hR.provable hwf hm'.1, fun _ hn => hR.unique hwf hn hm'.1, hm'⟩, textP_correct hcfg h hp' ht hm⟩⟩

/-! ## Programs with operations on words -/

/-- The two ways to say that the main term is the number `n` agree (`Hydropus.isNumeral_iff`; that module does not build with this version of pure-veir). -/
theorem isNumeral_iff {ρ : Name → Name} (hρ : Middle.Word.RenOK ρ) {p : FrontProg} (hF : FrontHyp p) {n : Nat} :
    Middle.Word.IsNumeral p (fun c => p.B (ρ c)) n ↔ EqNum p n := by
  constructor
  · rintro ⟨ηN, hN, h⟩
    obtain ⟨T, hT⟩ := hF.hty
    exact ⟨ηN, by simpa only [hρ.nat] using hN, T, h T hT⟩
  · rintro ⟨ηN, hN, T, h⟩
    exact ⟨ηN, by simpa only [hρ.nat] using hN, fun T' hT' => Metalean.Defeq.retype hF.hwf .nil h hT'⟩

/-- **`kernel_correct` about the user's own program `s`**, in which the operations `ops` on words have their names. -/
theorem kernel_correct_words {u : UserSource} {s : FrontSrc} {ops : List Name} {fs : List Nat}
    (hu : u.user = Middle.Word.renSrc (Middle.Word.swapOf ops) s) (hcfg : s.cfg = cfgK) (hw : Middle.Word.wordB ops s = true)
    (h : srcChecksB fs u = true) {o : List Passes.Pass} {a : ArrI} {r : ArrProg} {txt : String} (ht : textP o a u.src = .ok (r, txt)) :
    ∃ (p p' : FrontProg) (B : Binds p.ζ), Middle.Word.TypesUser s p B ∧ FrontHyp p ∧
      (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.user.cfg ∧ p'.e = u.main ∧ Ready p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → Middle.Word.IsNumeral p B n) ∧
          ∀ m, LeanMN.Eval p' m →
            (Middle.Word.IsNumeral p B m ∧ ∀ n, Middle.Word.IsNumeral p B n → n = m) ∧ TextOK a r txt m := by
  obtain ⟨hρ, hc, -⟩ := Middle.Word.renOK_of_B hw
  obtain ⟨p, p', ⟨hP, -, -, -, he, hF⟩, hs, hS, hE, H⟩ := kernel_correct (u := u) (by rw [hu]; exact hcfg) h ht
  rw [hu] at hP he
  refine ⟨p, p', _, Middle.Word.typesUser_of_ren hρ hc hP he hF, hF, hs, hS, fun n hn => (isNumeral_iff hρ hF).2 (hE n hn), fun m hm => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := H m hm
  exact ⟨⟨(isNumeral_iff hρ hF).2 h1, fun n hn => h2 n ((isNumeral_iff hρ hF).1 hn)⟩, h3⟩

/-- **`kernel_correct_replaced` about the user's own program**: `s` has the term after the replacements, and `e₀` is the user's, over the same
declarations. -/
theorem kernel_correct_words_replaced {u : UserSource} {s : FrontSrc} {ops : List Name} {fs : List Nat} {e₀ pf : Lean.Expr}
    (hu : u.user = Middle.Word.renSrc (Middle.Word.swapOf ops) s) (hr : u.repl = some (Middle.Word.renE (Middle.Word.swapOf ops) e₀, pf))
    (hcfg : s.cfg = cfgK) (hw : Middle.Word.wordB ops s = true) (h : srcChecksB fs u = true) {o : List Passes.Pass} {a : ArrI} {r : ArrProg} {txt : String}
    (ht : textP o a u.src = .ok (r, txt)) :
    ∃ (p p' : FrontProg) (B : Binds p.ζ), Middle.Word.TypesUser s p B ∧ FrontHyp p ∧
      (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.user.cfg ∧ p'.e = u.main ∧ Ready p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀ ∧
          ∀ m, LeanMN.Eval p' m →
            (EqProvable p t₀ m ∧ (∀ n, IsNum p t₀ n → LitsProvable p n m) ∧
              Middle.Word.IsNumeral p B m ∧ ∀ n, Middle.Word.IsNumeral p B n → n = m) ∧ TextOK a r txt m := by
  obtain ⟨hρ, hc, -⟩ := Middle.Word.renOK_of_B hw
  obtain ⟨p, p', ⟨hP, -, -, -, he, hF⟩, hs, hS, t₀, ht₀, hR, H⟩ := kernel_correct_replaced hr (by rw [hu]; exact hcfg) h ht
  rw [hu] at hP he
  have ht' := Middle.Word.trM_ren (B' := fun n => p.B (Middle.Word.swapOf ops n)) hρ (fun c => by simp only [hρ.inv]) ht₀
  rw [Middle.Word.renE_inv hρ.inv] at ht'
  refine ⟨p, p', _, Middle.Word.typesUser_of_ren hρ hc hP he hF, hF, hs, hS, t₀, ht', hR, fun m hm => ?_⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := H m hm
  exact ⟨⟨h1, h2, (isNumeral_iff hρ hF).2 h3, fun n hn => h4 n ((isNumeral_iff hρ hF).1 hn)⟩, h5⟩

end Middle.Inline.Arr
