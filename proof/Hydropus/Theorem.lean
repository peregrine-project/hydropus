import Hydropus.Correct
import Hydropus.Steps
import Middle.Inline.Hyd.OpsSplit

/-!
# The correctness theorem at one program

`hydropus_theorem name : t` proves the conclusion of `Middle.Inline.Hyd.Prep.prep_value_all` at the term `t : Nat`, under the name
`name`. All computed premises are evaluated by the kernel of Lean. The declarations that `t` uses become data, in the
constant `name.source`, with the new values of the preparation, in `name.new`, and the new main term, in `name.main`.
In a program with replacements (`CorrectReplAt`) the proof of the equation is data too, and is checked there.

The premises are not evaluated in one run, which needs more than 12 GB for the smallest programs. Each declaration, each equation of an operation
and each remaining check is a theorem (`Hydropus/Steps.lean`), so the time grows with the size of the declarations of the program. The memory is that
of the largest single step, and the mapped files of the library. A conversion is one step, so a program with a hard conversion needs more.

This module imports the proofs, and with them notations that change how Lean reads some terms (`insert 3 [2]` is a syntax
error). So a program and its theorem belong in two files. The evaluation by the kernel takes much more time and memory than
`#hydropus validate`. A program that compares numbers with `≤` or `=` uses proofs of Lean's library and needs minutes.
-/

open Lean Elab Command Erasure Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV Middle.ComposeK.Iface15
open Middle.Inline.Hyd (Route)
open Middle.Inline.Hyd.Prep (prepSrc prepCheckD SlotsOK EqNum replCheckD ReplOK EqProvable IsNum LitsProvable)

namespace Hydropus

/-- **What the command writes for the source `s`** at the options `c`: `kernelPure` and `emit`, the functions of `Compiled.linkedK`, after the two
checks of the theorem that need no typed environment. The command uses the stage `stageFor s` (`kernelPure`); the theorems hold for every `st`. -/
def checkedOutput (c : Config) (s : FrontSrc) (st : Middle.Word.Stage := Middle.Word.stageFor s) : Except Refusal Output :=
  if Middle.ComposeK.Iface9.frontEndB s && frontChecksCB s then kernelPure c.route.box s st >>= emit c
  else .error ⟨"theorem", "a check of the source is false"⟩

theorem checkedOutput_ok {c : Config} {s : FrontSrc} {st : Middle.Word.Stage} {o : Output} (h : checkedOutput c s st = .ok o) :
    Middle.ComposeK.Iface9.frontEndB s = true ∧ frontChecksCB s = true ∧ ∃ ds, kernelPure c.route.box s st = .ok ds ∧ emit c ds = .ok o := by
  unfold checkedOutput at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
    rcases hk : kernelPure c.route.box s st with r | ds
    · rw [hk] at h
      cases h
    · rw [hk] at h
      exact ⟨h1, h2, ds, rfl, h⟩
  · cases h

/-- What the theorem says about the user's program `u`, whose definitions get the values `new` and whose main term becomes `main` before the
compilation: `p` is the program `u` and `p'` the one after this step. If `p'` evaluates to the number `m`, then the main term of `p` is `m` by
definition and no other number, and each output of the command, at any options, is correct for `m` (`Output.Correct`: which of its forms, those
for numbers of any size or that for numbers below `2^63`, is read off `o.whole` and `o.big`). -/
def CorrectAt (u : FrontSrc) (new : Name → Option Lean.Expr) (main : Lean.Expr) : Prop :=
  ∃ p p' : Pipeline.FrontProg,
    (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ Pipeline.FrontHyp p) ∧
    (p'.P = (prepSrc u new main).P ∧ p'.view = (prepSrc u new main).view ∧ p'.cfg = u.cfg ∧ p'.e = main ∧ Pipeline.FrontHyp p') ∧
      SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, Pipeline.Spec.LeanMN.Eval p n → EqNum p n) ∧
        ∀ m, Pipeline.Spec.LeanMN.Eval p' m → (EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
          ∀ (c : Config) (o : Output) {st : Middle.Word.Stage}, checkedOutput c (prepSrc u new main) st = .ok o → o.Correct c m

/-- What the theorem says about the user's main term `e₀` in a program in which functions are replaced by others that are equal by a theorem
(`compile_correct_replaced`). `u` has the definitions of `e₀`, the copies with the replacements, and the theorems of the equations; `new` and `main`
are as in `CorrectAt`. If the prepared program evaluates to the number `m`, then the equation `e₀ = m` has a proof in the typed environment of `u`,
and each output of the command, at any options, is correct for `m`. If `e₀` is `n` by definition, then
`n = m` has a proof there (`LitsProvable`). -/
def CorrectReplAt (u : FrontSrc) (new : Name → Option Lean.Expr) (main e₀ : Lean.Expr) : Prop :=
  ∃ p p' : Pipeline.FrontProg,
    (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ Pipeline.FrontHyp p) ∧
    (p'.P = (prepSrc u new main).P ∧ p'.view = (prepSrc u new main).view ∧ p'.cfg = u.cfg ∧ p'.e = main ∧ Pipeline.FrontHyp p') ∧
      SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀ ∧
        ∀ m, Pipeline.Spec.LeanMN.Eval p' m →
          (EqProvable p t₀ m ∧ (∀ n, IsNum p t₀ n → LitsProvable p n m) ∧ EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
          ∀ (c : Config) (o : Output) {st : Middle.Word.Stage}, checkedOutput c (prepSrc u new main) st = .ok o → o.Correct c m

/-- The source with the declarations `names` of the view and the main term `e`. -/
def source (names : List Name) (view : EnvView) (e : Lean.Expr) : FrontSrc := ⟨names, view, cfgK, e⟩

/-- The new values as a function. -/
def newOf (l : List (Name × Lean.Expr)) (n : Name) : Option Lean.Expr := (l.find? (·.1 == n)).map (·.2)

/-- The check of the user's program and of the step, at the lists of the driver. -/
def prepB (u : FrontSrc) (l : List (Name × Lean.Expr)) (main : Lean.Expr) : Bool :=
  prepCheckD Lazy.driverFuels Lazy.driverParams u (newOf l) main

/-- The two checks that need no typed environment, of the program that is compiled. -/
def frontB (u : FrontSrc) (l : List (Name × Lean.Expr)) (main : Lean.Expr) : Bool :=
  let s := prepSrc u (newOf l) main
  Middle.ComposeK.Iface9.frontEndB s && Middle.ComposeK.Iface15.frontChecksCB s

/-- An output is correct for the value of the λpure program. -/
theorem checkedOutput_correct {c : Config} {s : FrontSrc} {st : Middle.Word.Stage} {o : Output} {m : Nat}
    (hv : Middle.Inline.Hyd.Prep.PureVal s m) (h : checkedOutput c s st = .ok o) : o.Correct c m := by
  obtain ⟨h1, h2, ds, hk, ho⟩ := checkedOutput_ok h
  exact pureVal_correct hv h1 h2 hk ho

/-- The theorem at a program, from the evaluation of `prepB`. The checks `frontB` say that `checkedOutput` does not refuse the program for
one of them (`checkedOutput_of_checks`). -/
theorem correctAt_of_checks {names : List Name} {view : EnvView} {e : Lean.Expr} {l : List (Name × Lean.Expr)} {main : Lean.Expr}
    (h : prepB (source names view e) l main = true) : CorrectAt (source names view e) (newOf l) main := by
  obtain ⟨p, p', hp, hp', hS, hE, H⟩ := Middle.Inline.Hyd.Prep.prep_pure_all (u := source names view e) rfl h
  exact ⟨p, p', hp, hp', hS, hE, fun m hm => ⟨(H m hm).1, fun _ _ => checkedOutput_correct (H m hm).2⟩⟩

/-- The check of a program with replacements, at the lists of the driver: `prepB`, and the proof `pf` that the user's main term `e₀` is equal to
that of `u`. -/
def replB (u : FrontSrc) (l : List (Name × Lean.Expr)) (main e₀ pf : Lean.Expr) : Bool :=
  replCheckD Lazy.driverFuels Lazy.driverParams u (newOf l) main e₀ pf

/-- The theorem at a program with replacements, from the evaluation of `replB`. -/
theorem correctReplAt_of_checks {names : List Name} {view : EnvView} {e : Lean.Expr} {l : List (Name × Lean.Expr)} {main e₀ pf : Lean.Expr}
    (h : replB (source names view e) l main e₀ pf = true) : CorrectReplAt (source names view e) (newOf l) main e₀ := by
  obtain ⟨p, p', hp, hp', hS, t₀, ht, hR, H⟩ := Middle.Inline.Hyd.Prep.repl_pure_all (u := source names view e) rfl h
  exact ⟨p, p', hp, hp', hS, t₀, ht, hR, fun m hm => ⟨(H m hm).1, fun _ _ => checkedOutput_correct (H m hm).2⟩⟩

/-! ## The theorems from the parts of the checks

Lean's kernel needs more than 12 GB to evaluate `prepB` in one run, for the smallest programs. `Middle/Inline/Hyd/PrepSplit.lean` has the same
checks in parts. Here `P` is the list of the declarations of the user's program as data, `E` its typed environment and `B` the name table. -/

section
open EraseProof.ProgModel.Gen EraseProof.MachineEnv
open Metalean (EnvWF Env Sigs)
open Middle.Inline.Hyd.Prep

variable {names : List Name} {view : EnvView} {e : Lean.Expr} {l : List (Name × Lean.Expr)} {main : Lean.Expr} {P : List ConstantInfo}
  {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- **The check of the operations** at the parameter `k`, by the table of the class and of `validate` (`opTable`). -/
abbrev opsAtB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool := Middle.Word.opsTabB Middle.Word.opTable (k :: List.nil) E hE B

/-- The checks of the program and of the name table that type no term. -/
def dataB (names : List Name) (view : EnvView) (l : List (Name × Lean.Expr)) (P : List ConstantInfo) (E : Env ζ) (B : Binds ζ) : Bool :=
  viewNamesB view names && Iface2.boolIndB P Middle.Typed.lenvS &&
    keptB (evalEnvOf view cfgK P) (evalEnvOf (prepView view (newOf l)) cfgK (names.filterMap (prepView view (newOf l)).find?)) &&
    machineSigmaB view cfgK P && natBindsB B && boolBindsB B && boolNPB E B && singleBlocksC P

theorem prepParts_of {k k' : Nat} (hP : (source names view e).P = P) (env : EnvAt (valOf (newOf l)) P E B) (hE : EnvWF E)
    (slots : SlotsAt E B view (prepView view (newOf l)) cfgK P) (data : dataB names view l P E B = true)
    (ops : opsAtB k E hE B = true) (fo : foChecksB k E hE B = true) (types : Iface2.opTypesB k' E hE B = true) :
    PrepParts (source names view e) (newOf l) main E B k k' := by
  subst hP
  exact ⟨env, slots, data, ops, fo, types⟩

/-- **The theorem at a program, from the parts.** -/
theorem correctAt_of_parts {k k' f : Nat} (hP : (source names view e).P = P) (env : EnvAt (valOf (newOf l)) P E B) (hB : ProgEnv P ζ E B)
    (hE : EnvWF E) (slots : SlotsAt E B view (prepView view (newOf l)) cfgK P) (data : dataB names view l P E B = true)
    (ops : opsAtB k E hE B = true) (fo : foChecksB k E hE B = true) (types : Iface2.opTypesB k' E hE B = true)
    (terms : termsB hB hE f e main = true) : CorrectAt (source names view e) (newOf l) main := by
  have H : PrepParts (source names view e) (newOf l) main E B k k' := prepParts_of hP env hE slots data ops fo types
  subst hP
  obtain ⟨p, p', hp, hp', hS, hEv, H⟩ := prep_pure_parts rfl H terms
  exact ⟨p, p', hp, hp', hS, hEv, fun m hm => ⟨(H m hm).1, fun _ _ => checkedOutput_correct (H m hm).2⟩⟩

/-- The program as data, for `replPartB`: `P` in place of the declarations of the source. -/
def replPartsB (names : List Name) (view : EnvView) (e main : Lean.Expr) (hP : (source names view e).P = P) (hB : ProgEnv P ζ E B) (hE : EnvWF E)
    (f : Nat) (e₀ pf : Lean.Expr) : Bool :=
  replPartB (u := source names view e) (hP ▸ hB) hE f main e₀ pf

/-- **The theorem at a program with replacements, from the parts.** -/
theorem correctReplAt_of_parts {k k' f : Nat} {e₀ pf : Lean.Expr} (hP : (source names view e).P = P)
    (env : EnvAt (valOf (newOf l)) P E B) (hB : ProgEnv P ζ E B) (hE : EnvWF E)
    (slots : SlotsAt E B view (prepView view (newOf l)) cfgK P) (data : dataB names view l P E B = true)
    (ops : opsAtB k E hE B = true) (fo : foChecksB k E hE B = true) (types : Iface2.opTypesB k' E hE B = true)
    (terms : replPartsB names view e main hP hB hE f e₀ pf = true) : CorrectReplAt (source names view e) (newOf l) main e₀ := by
  have H : PrepParts (source names view e) (newOf l) main E B k k' := prepParts_of hP env hE slots data ops fo types
  subst hP
  obtain ⟨p, p', hp, hp', hS, t₀, ht, hR, H⟩ := repl_pure_parts rfl H terms
  exact ⟨p, p', hp, hp', hS, t₀, ht, hR, fun m hm => ⟨(H m hm).1, fun _ _ => checkedOutput_correct (H m hm).2⟩⟩

end

/-- What the checks `frontB` give: the outputs of the theorem are those of the command (`Compiled.linkedK`). -/
theorem checkedOutput_of_checks {c : Config} {u : FrontSrc} {l : List (Name × Lean.Expr)} {main : Lean.Expr} (h : frontB u l main = true) :
    checkedOutput c (prepSrc u (newOf l) main) = (kernelPure c.route.box (prepSrc u (newOf l) main) >>= emit c) := by
  unfold frontB at h
  unfold checkedOutput
  exact ite_eq_left h

/-- `kernelPure` with the stage that does nothing is `runKE`. -/
theorem kernelPure_id {b : Middle.Red.BoxOpts} {s : FrontSrc} {ds : Array (Lean.Compiler.LCNF.Decl .impure)} (h : runKE rounds s b = some ds) :
    kernelPure b s .id = .ok ds := by
  unfold kernelPure
  rw [Middle.Word.runKS_id, h]

/-- **The theorem gives the one for `Route.frontText`**: a text of the module for numbers below `2^63` is that of a module with the conclusion
`Route.Correct`. The premise is what `CorrectAt` and `CorrectReplAt` say about the outputs. -/
theorem frontText_correct {c : Config} {s : FrontSrc} {m : Nat}
    (hv : ∀ (c : Config) (o : Output) {st : Middle.Word.Stage}, checkedOutput c s st = .ok o → o.Correct c m)
    {ds : Array (Lean.Compiler.LCNF.Decl .impure)} {txt : String} (ht : c.route.frontText s = .ok (ds, txt)) :
    ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ c.route.Correct ds q m := by
  obtain ⟨h1, h2, h3, h4⟩ : Middle.ComposeK.Iface9.frontEndB s = true ∧ frontChecksCB s = true ∧ runKE 3 s c.route.box = some ds ∧
      c.route.text ds = .ok txt := by
    unfold Route.frontText at ht
    repeat' split at ht
    all_goals first | cases ht | skip
    all_goals simp_all
  obtain ⟨-, q, hq, -, ht'⟩ := Route.text_ok h4
  have he : emit { c with numbers := .small } ds = .ok { pure := ds, text := c.route.partOr ds txt } := by
    have h4 : (Config.route { c with numbers := .small }).text ds = .ok txt := h4
    simp only [emit, emitWith, emitSmall, Middle.Inline.Hyd.Fast.textC_eq, Middle.Inline.Hyd.Fast.partOrC_eq, h4, reduceCtorEq, ite_false]
    rfl
  have ho : checkedOutput { c with numbers := .small } s .id = .ok { pure := ds, text := c.route.partOr ds txt } := by
    unfold checkedOutput
    rw [ite_eq_left (by rw [h1, h2]; rfl)]
    have : kernelPure (Config.route { c with numbers := .small }).box s .id = .ok ds := kernelPure_id h3
    rw [this]
    exact he
  obtain ⟨q₁, h1, h2, -⟩ := (Output.correct_small rfl he).1 (hv _ _ ho)
  have h1 : c.route.emit ds = some q₁ := h1
  cases hq.symm.trans h1
  exact ⟨q, ht', h2⟩

/-- What the checks `frontB` give: the texts of `Route.frontText` are those of the compiler `runKE 3`, with the optional λ□ passes, and
`Route.text`. -/
theorem frontText_of_checks {u : FrontSrc} {l : List (Name × Lean.Expr)} {main : Lean.Expr} (h : frontB u l main = true)
    {ds : Array (Lean.Compiler.LCNF.Decl .impure)} {txt : String} (hr : runKE 3 (prepSrc u (newOf l) main) {} = some ds)
    (ht : Route.text {} ds = .ok txt) : Route.frontText {} (prepSrc u (newOf l) main) = .ok (ds, txt) := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
  simp only [Route.frontText, h₁, h₂, hr, ht, ite_true]

/-- The declarations that the view of a source needs: those of the program, those of the two tests of the fragment, the
compiled forms of recursive functions, and the definitions that these inline. -/
def viewNames (s : FrontSrc) : List Name :=
  let view := s.view
  let dM := match collectDepsMachine view s.cfg s.e with | .ok d => d | .error _ => List.nil
  let dP := match collectDeps view { s.cfg with nat := .peano } s.e with | .ok d => d | .error _ => List.nil
  let names := (s.names ++ (dM ++ dP).map (·.name)).eraseDups
  let extra := names.filterMap fun m => let u := m ++ `_unsafe_rec; if (view.find? u).isSome then some u else none
  let comps := extra.filterMap fun u => match view.find? u with
    | some (.defnInfo d) => some d.value
    | _ => none
  names ++ extra ++ (macroInlineClosure view 10000 comps List.nil).filter fun m => !names.contains m

/-! ## The command -/

/-- **Adds the theorem `name` for the user's program `u`.** The constants below `name` are its data and the steps of its proof:
`name.source`, `name.new` and `name.main` are the program, the new values and the new main term; `name.env.n1`, … are the declarations, each with
its typed environment and the theorem `checked`; `name.slots.n1`, … the theorems for the bodies of recursive functions; `name.ops` and `name.check` the
checks of the last environment; and `name.front` is the evaluation of `frontB`. -/
def addCorrect (name : Name) (u : Middle.Inline.Hyd.Prep.UserSource) : MetaM Unit := do
  let env ← getEnv
  let s := u.user
  -- the table accepts `Nat.log2`, but Lean's kernel took more than 24 GB for the steps of such a program
  if s.names.contains ``Nat.log2 then
    throwError "The program has `Nat.log2`, and Lean's kernel needs too much memory for its theorem. `validate` checks the program without a theorem"
  let values := u.changed.filterMap fun n => (u.new n).map (n, ·)
  let add (suffix type : Name) (value : Lean.Expr) := Steps.addData (name ++ suffix) (mkConst type) value
  let addList {α : Type} [ToExpr α] (suffix : Name) (l : List α) := Steps.addData (name ++ suffix) (toTypeExpr (List α)) (toExpr l)
  let new ← addList `new values
  let newE := mkApp (mkConst ``newOf) new
  let ctx : Steps.Ctx := { name, new := newOf values, newE }
  let fs := Lazy.driverFuels
  let r ← Steps.addChain ctx fs s.P
  let g := r.built.2
  -- the source over the same declarations
  let all := (viewNames s ++ viewNames u.src).eraseDups
  let names ← addList `names s.names
  let decls ← Steps.addData (name ++ `decls) Steps.declsTy <| Steps.declsE <| all.filterMap fun n =>
    (r.decls.get? n).orElse fun _ => (s.view.find? n).map toExpr
  let ext ← addList `ext (all.filter s.view.isExtern)
  let inl ← addList `inl (all.filterMap fun m => (Compiler.getInlineAttribute? env m).map (m, ·))
  let term ← add `term ``Lean.Expr (toExpr s.e)
  let main ← add `main ``Lean.Expr (toExpr u.main)
  let view ← add `view ``EnvView (mkApp3 (mkConst ``viewOf) decls ext inl)
  let source ← add `source ``FrontSrc (mkApp3 (mkConst ``Hydropus.source) names view term)
  -- the parts
  let t := r.last
  let have' (suffix : Name) (type value : Lean.Expr) := Steps.addTheorem (name ++ suffix) type value
  let hP ← have' `names_eq (mkApp3 (mkConst ``Eq Steps.us1) Steps.declsTy (mkApp (mkConst ``FrontSrc.P) source) t.P)
    (mkApp2 (mkConst ``Eq.refl Steps.us1) Steps.declsTy t.P)
  let field (c suffix : Name) : MetaM Lean.Expr := do
    let v := mkAppN (mkConst c) #[ctx.F, t.P, t.ζ, t.E, t.B, t.thm]
    have' suffix (← withCurrHeartbeats (Meta.inferType v)) v
  let args := t.args ++ [(`hB, ← field ``Middle.Inline.Hyd.Prep.EnvAt.env `progEnv), (`hE, ← field ``Middle.Inline.Hyd.Prep.EnvAt.wf `envWF),
    (`cfg, mkConst ``cfgK)]
  let some hB := args.lookup `hB | unreachable!
  let slots ← Steps.addSlots ctx fs r (List.cons (`h, hB) args) view (mkApp2 (mkConst ``Middle.Inline.Hyd.Prep.prepView) view newE)
    s.view u.src.view s.cfg
  -- the last parameter first: Lean's kernel evaluates these checks
  let some k := Lazy.driverParams.reverse.find? fun k => opsAtB k g.E g.hwf g.B && foChecksB k g.E g.hwf g.B
    | throwError "The checks of the kernel operations do not hold"
  let some k' := Lazy.driverParams.reverse.find? fun k => Iface2.opTypesB k g.E g.hwf g.B | throwError "The types of `Nat.beq` and `Nat.sub` are not those of Lean"
  let args := args ++ [(`k, Steps.natE k), (`k', Steps.natE k'), (`names, names), (`view, view), (`e, term), (`l, new), (`main, main), (`hP, hP),
    (`env, t.thm), (`slots, slots)]
  -- an operation that the program has gives a theorem for each of its equations
  let eqs ← [(``Nat.ble, `hble, ``OpsSplit.bleEqB_of), (``Nat.add, `hadd, ``OpsSplit.addEqB_of), (``Nat.beq, `hbeq, ``OpsSplit.beqEqB_of),
      (``Nat.sub, `hsub, ``OpsSplit.subEqB_of), (``Nat.mul, `hmul, ``OpsSplit.mulEqB_of), (``Nat.shiftLeft, `hshl, ``OpsSplit.shlEqB_of),
      (``Nat.pow, `hpow, ``OpsSplit.powEqB_of), (``Nat.shiftRight, `hshr, ``OpsSplit.shrEqB_of)].filterMapM fun (c, h, thm) => do
    if (g.B c).isNone then return none
    if k < ProgModel.SlowW.wOff then return some (h, ← Steps.applyArgs thm args (name ++ `ops ++ h)) else return none
  let ops ← Steps.applyArgs ``Middle.Inline.Hyd.Prep.opsTab_of_parts (args ++ eqs) (name ++ `ops)
  let args := List.cons (`ops, ops) args
  let front := mkApp3 (mkConst ``frontB) source new main
  discard <| have' `front (mkApp3 (mkConst ``Eq Steps.us1) (mkConst ``Bool) front (mkConst ``Bool.true)) (Steps.evalTrue front)
  match u.repl with
  | none =>
    let some f := fs.find? fun f => Middle.Inline.Hyd.Prep.termsB g.henv g.hwf f s.e u.main | throwError "The main term is not typed"
    let pf ← Steps.applyArgs ``correctAt_of_parts (List.cons (`f, Steps.natE f) args) (name ++ `check)
    discard <| Steps.addTheorem name (mkApp3 (mkConst ``CorrectAt) source newE main) pf
  | some (e₀, proof) =>
    let e₀E ← add `userTerm ``Lean.Expr (toExpr e₀)
    let proofE ← add `equation ``Lean.Expr (toExpr proof)
    let holds (f : Nat) : Bool := match Middle.Inline.Hyd.Prep.termsAt g.henv g.hwf f List.nil s.e u.main with
      | some x => (Middle.Inline.Hyd.Prep.replAt ⟨r.built.1, _, g.E, g.B, s.view, s.cfg, List.nil, s.e, x.1.1⟩ g.hwf e₀ proof f).toBool
      | none => false
    let some f := fs.find? holds | throwError "The proof of the replacements is not typed"
    let pf ← Steps.applyArgs ``correctReplAt_of_parts (args ++ [(`f, Steps.natE f), (`e₀, e₀E), (`pf, proofE)]) (name ++ `check)
    discard <| Steps.addTheorem name (mkApp4 (mkConst ``CorrectReplAt) source newE main e₀E) pf

/-- **`addCorrect`, or an error and no new constant.** The theorem may use the three axioms of Lean only: an axiom in place of a check is an error. -/
def addCorrectOrFail (name : Name) (u : Middle.Inline.Hyd.Prep.UserSource) : MetaM Unit := do
  let env ← getEnv
  let done ← IO.mkRef false
  try
    addCorrect name u
    let other := (← collectAxioms name).filter fun a => !Middle.Inline.Hyd.Repl.standardAxioms.contains a
    unless other.isEmpty do throwError "The theorem would depend on the axioms {other}, so it is not added"
    done.set true
  finally
    unless ← done.get do setEnv env

/-- `hydropus_theorem name : t` proves that the compiler is correct at the term `t : Nat`: `CorrectAt`, or `CorrectReplAt` if functions of `t` are
replaced by others. `addCorrect` lists the constants below `name`. If Lean's kernel refuses a step, the command fails and adds nothing. -/
elab "hydropus_theorem " x:ident " : " t:term : command => withScope (fun s => { s with opts := Steps.kernelNow s.opts }) do
  let name := (← getCurrNamespace) ++ x.getId
  let e ← liftTermElabM do
    let e ← Term.elabTermEnsuringType t (mkConst ``Nat)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar then throwErrorAt t "a closed term of type `Nat` is needed"
    return e
  let (o, cs) ← liftTermElabM <| sourceChecked {} e
  for k in cs do unless k.holds do throwErrorAt t "The correctness theorem does not apply. {k.name}: {k.detail}"
  unless o.panics.isEmpty do
    logInfoAt t s!"The program that is compiled has `default` for a panic in {showDefs o.panics}. The theorem speaks about both programs."
  unless o.words.isEmpty do
    logInfoAt t s!"The program that is compiled has the Lean definitions of the operations on machine words, under other names: {showDefs o.words}. \
      The theorem speaks about the program with these names; `Hydropus.compile_correct_words` speaks about your names."
  if o.unreplaced then
    logInfoAt t "The theorem is about the program without replacements, which is compiled with the option `checked` or `replace := false`."
  if o.repl.isSome then
    let l := ", ".intercalate (o.replaced.map fun (f, g) => s!"`{f}` by `{g}`")
    let axioms := (o.assumptions ++ (o.axioms.filter (· == ``funext) ++ o.userAxioms).map (·, none)).eraseDups
    logInfoAt t s!"In the program that is compiled functions are replaced: {l}. The theorem is `Hydropus.CorrectReplAt`. \
      The proof of the equation uses these axioms of its program: [{", ".intercalate (axioms.map (·.show toString))}]."
  else if !o.assumed.isEmpty then
    logInfoAt t s!"In the program of the theorem these are {assumedText}: {", ".intercalate (o.assumptions.map (·.show))}."
  match kernelPure ({} : Config).route.box o.src >>= emit {} with
  | .ok out => logInfoAt t <| if out.big then "At the default options the conclusion is `Route.CorrectPart`: numbers of any size." else
      s!"At the default options the conclusion is `Route.Correct`: numbers below 2^63 ({out.why.getD ""})."
  | .error r => logWarningAt t s!"At the default options the command writes no module: {r}"
  liftTermElabM <| addCorrectOrFail name o.toUserSource
  liftTermElabM <| Term.addTermInfo' x (mkConst name) (isBinder := true)

end Hydropus
