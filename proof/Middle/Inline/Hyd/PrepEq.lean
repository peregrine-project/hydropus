import Middle.Inline.Hyd.PrepText

/-!
# Replacements with a proof

A theorem `@f = @g` lets the compiler use `g` where the program says `f` (`@[csimp]`, or `@[implemented_by g]` with a theorem). The two
functions are different programs, so the new main term is not equal by definition to the user's. It is equal by a proof: the source of the
new program holds a theorem `e₀ = e` for the user's main term `e₀` and the new one `e`, and this file is about that theorem.

* `EqProvable p t₀ n`: the equation `t₀ = n` has a proof in the typed environment of `p`.
* `ReplOK p e₀`: the equation of `e₀` and the main term of `p` has a proof in the typed environment of `p`.
* `replD`: the check of `ReplOK`, at a proof term.
* `repl_value`: if both checks hold and the prepared program evaluates to `m`, then `e₀ = m` has a proof, and the text is that of a module
  that is correct for `m`.

A program without a replacement does not use this file: `prep_value` says that its main term is `m` by definition.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof
open Metalean (Sigs Env EnvWF Defeq)
open Pipeline Pipeline.Spec
open EraseProof.MachineEnv.Lit EraseProof.MachineEnv.Lazy EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open EraseProof.ProgModel.QEnv
open Middle.FrontProg.Closed

namespace Middle.Inline.Hyd.Prep

/-- The equation `a = b` of two numbers, in the typed environment. -/
abbrev eqNatM {ζ : Sigs} (ηE : Metalean.Head ζ (.inductive Metalean.Eq.sig)) (ηN : Metalean.Head ζ (.inductive natSig)) {ℓ n : Nat}
    (a b : Metalean.Expr ζ ℓ n) : Metalean.Expr ζ ℓ n :=
  Metalean.Quot.eqApp ηE (.succ .zero) (natTyM ηN) a b

/-- **The equation `t₀ = n` has a proof in the typed environment of `p`**, in which `Eq` and `Nat` are Lean's. The proof may use the
theorems and the axioms that `p` declares. -/
def EqProvable (p : FrontProg) (t₀ : Metalean.Expr p.ζ p.lps.length 0) (n : Nat) : Prop :=
  ∃ (ηE : Metalean.Head p.ζ (.inductive Metalean.Eq.sig)) (ηN : Metalean.Head p.ζ (.inductive natSig))
    (pr : Metalean.Expr p.ζ p.lps.length 0), p.B ``Eq = some (.ind ηE 0) ∧ (p.E.get ηE).block = Metalean.Eq.block ∧
      p.B ``Nat = some (.ind ηN 0) ∧ Defeq p.E .nil pr pr (eqNatM ηE ηN t₀ (natLitM ηN n))

/-- **The equation of `t₀` and the main term of `p` has a proof in the typed environment of `p`.** -/
def ReplOK (p : FrontProg) (t₀ : Metalean.Expr p.ζ p.lps.length 0) : Prop :=
  ∃ (ηE : Metalean.Head p.ζ (.inductive Metalean.Eq.sig)) (ηN : Metalean.Head p.ζ (.inductive natSig))
    (pr : Metalean.Expr p.ζ p.lps.length 0), p.B ``Eq = some (.ind ηE 0) ∧ (p.E.get ηE).block = Metalean.Eq.block ∧
      p.B ``Nat = some (.ind ηN 0) ∧ Defeq p.E (ℓ := p.lps.length) .nil (natTyM ηN) (natTyM ηN) (.sort (.succ .zero)) ∧
        Defeq p.E .nil t₀ t₀ (natTyM ηN) ∧ Defeq p.E .nil p.t p.t (natTyM ηN) ∧ Defeq p.E .nil pr pr (eqNatM ηE ηN t₀ p.t)

/-- If the main term of `p` is `n` by definition, then `t₀ = n` has a proof. -/
theorem ReplOK.provable {p : FrontProg} (hwf : EnvWF p.E) {t₀ : Metalean.Expr p.ζ p.lps.length 0} (h : ReplOK p t₀) {n : Nat}
    (hn : EqNum p n) : EqProvable p t₀ n := by
  obtain ⟨ηE, ηN, pr, hE, hb, hN, hs, h₀, h₁, hpr⟩ := h
  obtain ⟨ηN', hN', T, hq⟩ := hn
  cases hN.symm.trans hN'
  have hq := Metalean.Defeq.retype hwf .nil hq h₁
  exact ⟨ηE, ηN, pr, hE, hb, hN, Metalean.Defeq.defeqDF (Metalean.Quot.eqApp_congr hb hs h₀ hq) hpr⟩

/-- `t₀` is the number `n` by definition, in the typed environment of `p`. For the main term of `p` this is `EqNum`. -/
def IsNum (p : FrontProg) (t₀ : Metalean.Expr p.ζ p.lps.length 0) (n : Nat) : Prop :=
  ∃ ηN : Metalean.Head p.ζ (.inductive natSig), p.B ``Nat = some (.ind ηN 0) ∧ ∃ T, Defeq p.E .nil t₀ (natLitM ηN n) T

/-- The equation `n = m` of two literals has a proof in the typed environment of `p`. If `n` and `m` are different numbers, then this is a proof of
a false equation, so the axioms of `p` contradict each other. -/
def LitsProvable (p : FrontProg) (n m : Nat) : Prop :=
  ∃ (ηE : Metalean.Head p.ζ (.inductive Metalean.Eq.sig)) (ηN : Metalean.Head p.ζ (.inductive natSig))
    (pr : Metalean.Expr p.ζ p.lps.length 0), p.B ``Eq = some (.ind ηE 0) ∧ (p.E.get ηE).block = Metalean.Eq.block ∧
      p.B ``Nat = some (.ind ηN 0) ∧ Defeq p.E .nil pr pr (eqNatM ηE ηN (natLitM ηN n) (natLitM ηN m))

/-- **`t₀` is no other number, if the axioms of `p` are consistent.** -/
theorem ReplOK.unique {p : FrontProg} (hwf : EnvWF p.E) {t₀ : Metalean.Expr p.ζ p.lps.length 0} (h : ReplOK p t₀) {n m : Nat}
    (hn : IsNum p t₀ n) (hm : EqNum p m) : LitsProvable p n m := by
  obtain ⟨ηE, ηN, pr, hE, hb, hN, hs, h₀, h₁, hpr⟩ := h
  obtain ⟨ηN', hN', T, hn⟩ := hn
  obtain ⟨ηN'', hN'', T', hm⟩ := hm
  cases hN.symm.trans hN'
  cases hN.symm.trans hN''
  have hn := Metalean.Defeq.retype hwf .nil hn h₀
  have hm := Metalean.Defeq.retype hwf .nil hm h₁
  exact ⟨ηE, ηN, pr, hE, hb, hN, Metalean.Defeq.defeqDF (Metalean.Quot.eqApp_congr hb hs hn hm) hpr⟩

/-- The check of `ReplOK` for the term `e₀` and the proof term `pf`, at one fuel. -/
def replAt (p : FrontProg) (hwf : EnvWF p.E) (e₀ pf : Lean.Expr) (f : Nat) :
    Except String {t₀ : Metalean.Expr p.ζ p.lps.length 0 // TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀} :=
  match eqHead? p.E p.B, natHead? p.B with
  | some ⟨ηE, hE, hb⟩, some ⟨ηN, hN⟩ =>
    match trR (B := p.B) (chkD f) hwf f .nil ctxWF_nil List.nil e₀, trR (B := p.B) (chkD f) hwf f .nil ctxWF_nil List.nil pf with
    | some ⟨t₀, ht₀⟩, some ⟨pr, _⟩ =>
      match (chkD f).checkAgainst hwf ctxWF_nil (natTyM ηN) (.sort (.succ .zero)) ⟨_, .sortDF⟩ with
      | .ok ⟨hs⟩ =>
        match (chkD f).checkAgainst hwf ctxWF_nil t₀ (natTyM ηN) ⟨_, hs⟩, (chkD f).checkAgainst hwf ctxWF_nil p.t (natTyM ηN) ⟨_, hs⟩ with
        | .ok ⟨h₀⟩, .ok ⟨h₁⟩ =>
          match (chkD f).checkAgainst hwf ctxWF_nil pr (eqNatM ηE ηN t₀ p.t) ⟨_, Metalean.Quot.eqApp_congr hb hs h₀ h₁⟩ with
          | .ok ⟨hpr⟩ => .ok ⟨t₀, ht₀, ηE, ηN, pr, hE, hb, hN.1, hs, h₀, h₁, hpr⟩
          | .error _ => .error "the proof of the replacements does not prove the equation of the two main terms"
        | _, _ => .error "the replacements: a main term is not a number"
      | .error _ => .error "the replacements: the type of numbers"
    | none, _ => .error "the replacements: the user's main term is not translated"
    | some _, none => .error "the replacements: the proof is not translated"
  | none, _ => .error "the replacements: `Eq` is not in the environment"
  | some _, none => .error "the replacements: `Nat` is not in the environment"

/-! ## The theorem -/

/-- What the check of a program with replacements gives. -/
abbrev Replaced (u : FrontSrc) (new : Name → Option Lean.Expr) (e' e₀ : Lean.Expr) : Type _ :=
  (r : Prepared u new e') × {t₀ : Metalean.Expr r.1.1.ζ r.1.1.lps.length 0 // TrM r.1.1.E r.1.1.B r.1.1.lps .nil List.nil e₀ t₀ ∧ ReplOK r.1.1 t₀}

/-- **The check of the preparation and of the proof of the replacements.** `u` is the program after the replacements, `e₀` the user's main
term, and `pf` the proof that it is equal to the main term of `u`. -/
def replD (fs ks : List Nat) (u : FrontSrc) (new : Name → Option Lean.Expr) (e' e₀ pf : Lean.Expr) : Except String (Replaced u new e' e₀) :=
  match prepD fs ks u new e' with
  | .error e => .error e
  | .ok r => match firstOk (replAt r.1.1 r.1.2.2.2.2.2.2.hwf e₀ pf) fs with
    | .error e => .error e
    | .ok t => .ok ⟨r, t⟩

/-- The premise of `repl_value`, as a Boolean. -/
def replCheckD (fs ks : List Nat) (u : FrontSrc) (new : Name → Option Lean.Expr) (e' e₀ pf : Lean.Expr) : Bool :=
  (replD fs ks u new e' e₀ pf).toBool

/-- The check has that of the preparation. -/
theorem replCheckD_prep {fs ks : List Nat} {u : FrontSrc} {new : Name → Option Lean.Expr} {e' e₀ pf : Lean.Expr}
    (h : replCheckD fs ks u new e' e₀ pf = true) : prepCheckD fs ks u new e' = true := by
  unfold replCheckD replD at h
  split at h
  · cases h
  · rename_i r hr
    unfold prepCheckD
    rw [hr]

/-- **`repl_value` without the module**: the number `m` is the value of the λpure program (`PureVal`). -/
theorem repl_pure_all {u : FrontSrc} {new : Name → Option Lean.Expr} {e' e₀ pf : Lean.Expr} {fs ks : List Nat}
    (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (h : replCheckD fs ks u new e' e₀ pf = true) :
    ∃ p p' : FrontProg, (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p) ∧
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀ ∧
          ∀ m, LeanMN.Eval p' m →
            (EqProvable p t₀ m ∧ (∀ n, IsNum p t₀ n → LitsProvable p n m) ∧ EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
            PureVal (prepSrc u new e') m := by
  unfold replCheckD replD at h
  split at h
  · cases h
  · rename_i r₀ _
    split at h
    · cases h
    · rename_i t _
      obtain ⟨p', hp', hS, -, H⟩ := prep_pure_at hcfg r₀
      obtain ⟨t₀, ht₀, hR⟩ := t
      exact ⟨r₀.1.1, p', r₀.1.2, hp', hS, t₀, ht₀, hR, fun m hm =>
        have hm := H m hm
        have hwf := r₀.1.2.2.2.2.2.2.hwf
        ⟨⟨hR.provable hwf hm.1.1, fun _ hn => hR.unique hwf hn hm.1.1, hm.1⟩, hm.2⟩⟩

/-- **`repl_value` for all texts together**: the programs `p` and `p'` are the same for every text that the command writes. -/
theorem repl_value_all {u : FrontSrc} {new : Name → Option Lean.Expr} {e' e₀ pf : Lean.Expr} {fs ks : List Nat}
    (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (h : replCheckD fs ks u new e' e₀ pf = true) :
    ∃ p p' : FrontProg, (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p) ∧
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀ ∧
          ∀ m, LeanMN.Eval p' m →
            (EqProvable p t₀ m ∧ (∀ n, IsNum p t₀ n → LitsProvable p n m) ∧ EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
            ∀ (r : Route) (ds : Array (Decl .impure)) (txt : String), r.frontText (prepSrc u new e') = .ok (ds, txt) →
              ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q m := by
  obtain ⟨p, p', hp, hp', hS, t₀, ht₀, hR, H⟩ := repl_pure_all hcfg h
  exact ⟨p, p', hp, hp', hS, t₀, ht₀, hR, fun m hm => ⟨(H m hm).1, (H m hm).2.text⟩⟩

/-- **The theorem for a program with replacements.** `u` is the program after the replacements: it has the declarations of the user's
program, the functions that replace some of them, and the theorems of the equations. `e₀` is the user's main term over these declarations,
and `t₀` its form in the typed environment.

If the check holds, the command writes the text `txt` for the prepared source, and the prepared program evaluates to the number `m`, then
the equation `e₀ = m` has a proof in the typed environment, and `txt` is the text of a module that is correct for `m`. The main term of `u`
is `m` by definition, as in `prep_value`.

Two clauses say that there is no other number. The main term of `u` is by definition no number but `m`. If the user's term `e₀` is `n` by
definition, then `u` proves the equation `n = m` of the literals (`LitsProvable`): so `n` is `m`, or the axioms of `u` contradict each other.

The proof of `e₀ = m` may use the axioms that `u` declares, and says nothing if they contradict each other. If `u` declares `funext` as an axiom, this is Lean's theorem without its
proof, which needs quotient types. -/
theorem repl_value {u : FrontSrc} {new : Name → Option Lean.Expr} {e' e₀ pf : Lean.Expr} {fs ks : List Nat}
    (hcfg : u.cfg = Middle.FrontProg.Inst.cfgK) (h : replCheckD fs ks u new e' e₀ pf = true) {r : Route} {ds : Array (Decl .impure)}
    {txt : String} (ht : r.frontText (prepSrc u new e') = .ok (ds, txt)) :
    ∃ p p' : FrontProg, (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ FrontHyp p) ∧
      (p'.P = (prepSrc u new e').P ∧ p'.view = (prepSrc u new e').view ∧ p'.cfg = u.cfg ∧ p'.e = e' ∧ FrontHyp p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀ ∧
          ∀ m, LeanMN.Eval p' m →
            (EqProvable p t₀ m ∧ (∀ n, IsNum p t₀ n → LitsProvable p n m) ∧ EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
            ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q m := by
  obtain ⟨p, p', hp, hp', hS, t₀, ht₀, hR, H⟩ := repl_value_all hcfg h
  exact ⟨p, p', hp, hp', hS, t₀, ht₀, hR, fun m hm => ⟨(H m hm).1, (H m hm).2 r ds txt ht⟩⟩

end Middle.Inline.Hyd.Prep
