import Hydropus.Compile
import Middle.Inline.Checks.Returns
import Middle.Inline.Hyd.Front
import Middle.LPure.Link.Correct

/-!
# The theorems of the command `#hydropus`

When the checks that `#hydropus validate` evaluates hold and the compiler writes a text, the text is that of a module that is correct, at
every choice of the optional passes:

* `Output.Correct`: the conclusion of all of them. For a module with its own functions for large numbers it speaks about numbers of any size;
* `compile_correct` for the kernel front: `Middle.Inline.Hyd.Prep.prep_pure_all`, stated for the functions of `Hydropus/Compile.lean`. It speaks
  about the user's program, before the preparation;
* `compile_correct_compiler` for the front `.compiler`. It uses the axiom `Cardinal.exists_inaccessibles`;
* `compile_correct_compiler_assumed`: the same for a program whose proofs the typed environment refuses or the command does not try. Its theorems enter by their statement then;
* `compile_correct_compiler_nested`: the front `.compiler` for programs with nested inductive types;
* `compile_correct_replaced` and `compile_correct_compiler_replaced`: the two for programs in which functions are replaced by equal ones. The first covers
  also a recursion that Lean's kernel does not compute, such as one on a pair (option `unfold`): its `N` unfoldings are a replacement with a proof;
* `compile_correct_words` and `compile_correct_words_replaced`: those of the kernel front for programs with machine words, about the user's own names;
* `compile_correct_nested` for programs with nested inductive types, by a comparison with a translation that has none;
* `pure_file_correct` for λpure files, and `lbox_file_correct` for λ□ files.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.ComposeK.Iface15 Middle.Inline.Hyd
open Middle.RouteRR.RcM (VBuilt buildC)
open Middle.Inline.Big (partC)
open Middle.Inline.Checks (textT textWholeT)

namespace Hydropus

theorem kernelPure_ok {b : Middle.Red.BoxOpts} {s : FrontSrc} {st : Middle.Word.Stage} {ds : Array (Decl .impure)}
    (h : kernelPure b s st = .ok ds) : Middle.Word.runKS st rounds s b = some ds := by
  unfold kernelPure at h
  split at h
  · rename_i ds' hr
    cases h
    exact hr
  · split at h <;> cases h

/-- **The conclusion of the theorems**: the text of the output `o` is that of a built module that is correct for the number `n`, at the options `c`.
**`o.whole` and `o.big` select one of three conclusions** (`Output.correct_whole`, `Output.correct_big`, `Output.correct_small`); `#hydropus validate` says
which one applies.

* If the module has its own functions for large numbers (`o.big`), this is `Route.CorrectPart`: the text is that of the part `q'` of the module `q` that a run
  can reach (`Middle.Inline.Big.partC`), and for every heap limit and every linked side (`Middle.Inline.Big.PartLink`: the two allocators, and the kernels
  with `KernelRuns`, each only if the part names it) the run returns the number `n`, of any size, and leaves only its objects, or an operation of the model
  fails at every fuel and level.
* If not, it is `Route.Correct` for the module `q` of `Route.emit`: the run returns the box of `n` and leaves nothing, or the model fails, and it fails at
  each number of `2^63` or more. The text is that of the part `q'` that a run can reach, with the same conclusion for its own run (`Route.CorrectSmall`), or
  that of `q` if there is no part that passes `partB`.

With the option `io` the text is that of the whole module `q` with its own number functions (`o.whole`), and the conclusion is `Route.CorrectBig`.

**Primitives on arrays of words** (`PureVeir.arrCalls`, now the block step of SHA-256): the model of the first and the third conclusion runs their stubs
(`Middle.Inline.Big.numRtA`). A call fails there if the linked kernel does not meet its contract, so nothing is assumed about it here. With the contract of
each primitive that the text names the model runs over the linked kernels as they are: `Output.CorrectArr` (`Hydropus/ArrContract.lean`). -/
def Output.Correct(c : Config) (o : Output) (n : Nat) : Prop :=
  if o.whole then ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ c.route.CorrectBig o.pure C q n
  else if o.big then ∃ C q q', c.route.emitBig o.pure = some (C, q) ∧ buildC (partC q.C) = some q' ∧ o.text = q'.C.module.print ∧
    c.route.CorrectPart o.pure C q q' n
  else ∃ q : VBuilt, c.route.emit o.pure = some q ∧ c.route.Correct o.pure q n ∧ (o.text = q.C.module.print ∨
    ∃ q', Middle.Inline.Big.partOf q = some q' ∧ o.text = q'.C.module.print ∧ c.route.CorrectSmall o.pure q q' n)

theorem emitSmall_ok {c : Config} {ds : Array (Decl .impure)} {why : Option String} {o : Output}
    (h : emitSmall c ds (Fast.coresOf c.route ds) why = .ok o) :
    o.pure = ds ∧ o.whole = false ∧ o.big = false ∧ ∃ t, c.route.text ds = .ok t ∧ o.text = c.route.partOr ds t := by
  rw [emitSmall, Fast.textC_eq] at h
  split at h
  · rename_i t ht
    cases h
    exact ⟨rfl, rfl, rfl, t, ht, Fast.partOrC_eq _ _ _⟩
  · cases h

/-- What a written output is. -/
theorem emit_ok {c : Config} {ds : Array (Decl .impure)} {o : Output} (h : emit c ds = .ok o) :
    o.pure = ds ∧ (c.numbers = .any ∧ o.whole = false ∧ o.big = true ∧ textT c.route ds = .ok o.text ∨
      c.numbers = .any ∧ o.whole = true ∧ o.big = true ∧ textWholeT c.route ds = .ok o.text ∨
      o.whole = false ∧ o.big = false ∧ ∃ t, c.route.text ds = .ok t ∧ o.text = c.route.partOr ds t) := by
  unfold emit at h
  dsimp only at h
  split at h
  · rename_i o' h'
    cases h
    unfold emitWith at h'
    split at h'
    · rename_i hc
      split at h' <;> split at h'
      · rename_i t ht
        cases h'
        exact ⟨rfl, .inl ⟨hc, rfl, rfl, (Middle.Inline.Checks.textTC_ok ht).1⟩⟩
      · have := emitSmall_ok h'
        exact ⟨this.1, .inr (.inr this.2)⟩
      · have := emitSmall_ok h'
        exact ⟨this.1, .inr (.inr this.2)⟩
      · rename_i t ht
        cases h'
        exact ⟨rfl, .inr (.inl ⟨hc, rfl, rfl, (Middle.Inline.Checks.textWholeTC_ok ht).1⟩)⟩
      · have := emitSmall_ok h'
        exact ⟨this.1, .inr (.inr this.2)⟩
      · have := emitSmall_ok h'
        exact ⟨this.1, .inr (.inr this.2)⟩
    · have := emitSmall_ok h'
      exact ⟨this.1, .inr (.inr this.2)⟩
  · cases h

/-- **VeIR's own parser gives the module of the theorem back from each text of a module with its own number functions.** This is computed (`veirReads`), and
`emit` takes the module without these functions where it is false. For the text of `Route.text` it is a condition of the text itself. -/
theorem emit_reads {c : Config} {ds : Array (Decl .impure)} {o : Output} (h : emit c ds = .ok o) (hb : o.big = true) :
    ∃ C q, c.route.emitBig ds = some (C, q) ∧ if o.whole then Middle.Inline.Checks.veirReads q.C = true else
      ∃ q', buildC (partC q.C) = some q' ∧ Middle.Inline.Checks.veirReads q'.C = true := by
  unfold emit at h
  dsimp only at h
  split at h
  · rename_i o' h'
    cases h
    unfold emitWith at h'
    split at h'
    · split at h' <;> split at h'
      · rename_i t ht
        cases h'
        obtain ⟨-, C, q, q', h1, h2, h3⟩ := Middle.Inline.Checks.textTC_ok ht
        exact ⟨C, q, h1, q', h2, h3.symm⟩
      · rw [(emitSmall_ok h').2.2.1] at hb; cases hb
      · rw [(emitSmall_ok h').2.2.1] at hb; cases hb
      · rename_i t ht
        cases h'
        obtain ⟨-, C, q, h1, h2⟩ := Middle.Inline.Checks.textWholeTC_ok ht
        exact ⟨C, q, h1, h2.symm⟩
      · rw [(emitSmall_ok h').2.2.1] at hb; cases hb
      · rw [(emitSmall_ok h').2.2.1] at hb; cases hb
    · rw [(emitSmall_ok h').2.2.1] at hb; cases hb
  · cases h

/-- **With the option `io` a module with its own number functions is written whole.** So the premise `o.whole` of the theorems for programs with input
(`Hydropus/IO/Open.lean`) holds whenever `o.big` does. -/
theorem emit_whole {c : Config} (hio : c.io ≠ .none) {ds : Array (Decl .impure)} {o : Output} (h : emit c ds = .ok o) (hb : o.big = true) :
    o.whole = true := by
  unfold emit at h
  dsimp only at h
  split at h
  · rename_i o' h'
    cases h
    unfold emitWith at h'
    rw [ite_eq_right hio] at h'
    split at h'
    · split at h'
      · cases h'
        rfl
      · rw [(emitSmall_ok h').2.2.1] at hb
        cases hb
      · rw [(emitSmall_ok h').2.2.1] at hb
        cases hb
    · rw [(emitSmall_ok h').2.2.1] at hb
      cases hb
  · cases h

/-- **The model of the theorem answers each name that a run of a module with its own number functions can call**, for each route of `emit` (`o.whole` or not). So
where the conclusion says that an operation of the model fails, it is never because the model lacks a function that the program calls. -/
theorem emit_answers {c : Config} {ds : Array (Decl .impure)} {o : Output} (h : emit c ds = .ok o) (hb : o.big = true) :
    ∃ C q, c.route.emitBig ds = some (C, q) ∧ Middle.Inline.Big.unansweredOn c.route (c.route.dsBig ds) C = List.nil := by
  obtain ⟨-, ⟨-, -, -, ht⟩ | ⟨-, -, -, ht⟩ | ⟨-, hb', -⟩⟩ := emit_ok h
  · obtain ⟨-, C, q, hq, -⟩ := Middle.Inline.Checks.bigTextT_ok ht
    exact ⟨C, q, hq, Middle.Inline.Checks.bigTextT_answered ht hq⟩
  · obtain ⟨-, C, q, hq, -⟩ := Middle.Inline.Checks.bigTextT_ok ht
    exact ⟨C, q, hq, Middle.Inline.Checks.bigTextT_answered ht hq⟩
  · rw [hb'] at hb; cases hb

theorem emit_pure {c : Config} {ds : Array (Decl .impure)} {o : Output} (h : emit c ds = .ok o) : o.pure = ds := (emit_ok h).1

/-- **An output is correct for the number of its λpure program.** -/
theorem emit_correct {c : Config} {ds : Array (Decl .impure)} {o : Output} {n : Nat} (hm : PureN.Eval ds n) (hw : E2E.NatW.wcheck ds = true)
    (h : emit c ds = .ok o) : o.Correct c n := by
  obtain ⟨rfl, ⟨-, hu, hb, ht⟩ | ⟨-, hu, -, ht⟩ | ⟨hu, hb, t, ht, e⟩⟩ := emit_ok h
  · rw [Output.Correct, ite_eq_right (by simp [hu]), ite_eq_left hb]
    obtain ⟨C, q, q', h1, h2, h3, -, h4⟩ := Middle.Inline.Checks.textT_correct hm hw ht
    exact ⟨C, q, q', h1, h2, h3, h4⟩
  · rw [Output.Correct, ite_eq_left hu]
    obtain ⟨C, q, h1, h2, -, h3⟩ := Middle.Inline.Checks.textWholeT_correct hm hw ht
    exact ⟨C, q, h1, h2, h3⟩
  · rw [Output.Correct, ite_eq_right (by simp [hu]), ite_eq_right (by simp [hb]), e]
    exact Route.partOr_correct hm hw ht

/-- The conclusion for the module for numbers of any size. -/
theorem Output.correct_big {c : Config} {o : Output} (hu : o.whole = false) (hb : o.big = true) {n : Nat} :
    o.Correct c n ↔ ∃ C q q', c.route.emitBig o.pure = some (C, q) ∧ buildC (partC q.C) = some q' ∧ o.text = q'.C.module.print ∧
      c.route.CorrectPart o.pure C q q' n := by
  rw [Output.Correct, ite_eq_right (by simp [hu]), ite_eq_left hb]

/-- The conclusion for the whole module for numbers of any size (option `io`). -/
theorem Output.correct_whole {c : Config} {o : Output} (hu : o.whole = true) {n : Nat} :
    o.Correct c n ↔ ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ c.route.CorrectBig o.pure C q n := by
  rw [Output.Correct, ite_eq_left hu]

/-- What `emit_returns` says about an output with its own number functions: `Route.ReturnsPart` for the part that a run can reach, `Route.ReturnsBig` for the
whole module (`o.whole`). -/
def Output.Returns (c : Config) (o : Output) (n : Nat) : Prop :=
  if o.whole then ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ c.route.ReturnsBig o.pure q n
  else ∃ C q q', c.route.emitBig o.pure = some (C, q) ∧ buildC (partC q.C) = some q' ∧ o.text = q'.C.module.print ∧
    c.route.ReturnsPart o.pure q q' n

/-- **An output for numbers of any size returns its number, or it has a named cause** (`Output.Returns`), if the kernels return below an address. One of the
causes is that the run makes or applies a closure: for such a run `Output.Correct` is all that is proved. -/
theorem emit_returns {c : Config} {ds : Array (Decl .impure)} {o : Output} {n : Nat} (hm : PureN.Eval ds n) (hw : E2E.NatW.wcheck ds = true)
    (h : emit c ds = .ok o) (hb : o.big = true) : o.Returns c n := by
  have hd : c.route.direct = false := by unfold Config.route; split <;> rfl
  obtain ⟨rfl, ⟨-, hu, -, ht⟩ | ⟨-, hu, -, ht⟩ | ⟨-, hb', -⟩⟩ := emit_ok h
  · rw [Output.Returns, ite_eq_right (by simp [hu])]
    exact Middle.Inline.Checks.textT_returns hd hm hw ht
  · rw [Output.Returns, ite_eq_left hu]
    exact Middle.Inline.Checks.textWholeT_returns hd hm hw ht
  · rw [hb'] at hb
    cases hb

/-- **With the option `numbers := .small` the conclusion is `Route.Correct`**, and `Route.CorrectSmall` for the part that is written. -/
theorem Output.correct_small {c : Config} (hc : c.numbers = .small) {ds : Array (Decl .impure)} {o : Output} (h : emit c ds = .ok o) {n : Nat} :
    o.Correct c n ↔ ∃ q : VBuilt, c.route.emit ds = some q ∧ c.route.Correct ds q n ∧ (o.text = q.C.module.print ∨
      ∃ q', Middle.Inline.Big.partOf q = some q' ∧ o.text = q'.C.module.print ∧ c.route.CorrectSmall ds q q' n) := by
  obtain ⟨rfl, ⟨hc', -⟩ | ⟨hc', -⟩ | ⟨hu, hb, -⟩⟩ := emit_ok h
  · rw [hc] at hc'
    cases hc'
  · rw [hc] at hc'
    cases hc'
  · rw [Output.Correct, ite_eq_right (by simp [hu]), ite_eq_right (by simp [hb])]

/-- The option `reuse` changes only the kind of the counted programs. -/
theorem coresOf_reuse (c : Config) (b : Bool) (ds : Array (Decl .impure)) :
    (Fast.coresOf c.route ds).withKind { c with reuse := b }.route.kind = Fast.coresOf { c with reuse := b }.route ds := by
  unfold Config.route
  dsimp only
  split <;> rfl

/-- **What `emitFile` gives is what `emit` gives** at the options that it names, so the theorems about files apply at these options. -/
theorem emitFile_ok {c c' : Config} {ds : Array (Decl .impure)} {o : Output} (h : emitFile c ds = .ok (c', o)) : emit c' ds = .ok o := by
  unfold emitFile at h
  dsimp only at h
  have copies : ∀ {r : Refusal}, (match emitWith c.onlyCopies ds (Fast.coresOf c.onlyCopies.route ds) with
      | .ok o => (.ok (c.onlyCopies, o) : Except Refusal (Config × Output))
      | .error _ => .error r) = .ok (c', o) → emit c' ds = .ok o := by
    intro r h
    split at h
    · rename_i o' ho
      cases h
      simp only [emit, ho]
    · cases h
  have last : ∀ {r : Refusal}, (if c.needsKernels ds = true then
      match emitWith c.onlyKernels ds (Fast.coresOf c.onlyKernels.route ds) with
      | .ok o => (.ok (c.onlyKernels, o) : Except Refusal (Config × Output))
      | .error _ => match emitWith c.onlyCopies ds (Fast.coresOf c.onlyCopies.route ds) with
        | .ok o => .ok (c.onlyCopies, o)
        | .error _ => .error r
      else match emitWith c.onlyCopies ds (Fast.coresOf c.onlyCopies.route ds) with
        | .ok o => .ok (c.onlyCopies, o)
        | .error _ => .error r) = .ok (c', o) → emit c' ds = .ok o := by
    intro r h
    split at h
    · split at h
      · rename_i o' ho
        cases h
        simp only [emit, ho]
      · exact copies h
    · exact copies h
  split at h
  · rename_i o' ho
    cases h
    simp only [emit, ho]
  · split at h
    · split at h
      · rename_i o' ho
        cases h
        rw [coresOf_reuse] at ho
        simp only [emit, ho]
      · exact last h
    · exact last h

theorem envCheck_eq (fuel : Option Nat) (u : Prep.UserSource) : (envCheck fuel u).holds = sourceEnvB fuel u := by
  unfold envCheck envCheckOf
  rw [sourceEnvB_eq]
  cases sourceEnv fuel u <;> rfl

/-- **The lines of `#hydropus validate` are the premises**: all checks hold if and only if `checksB` is true. -/
theorem checks_eq (fuel : Option Nat) (u : Prep.UserSource) : (checks fuel u).all (·.holds) = checksB fuel u := by
  unfold checks frontChecks checksB
  simp [envCheck_eq, Bool.and_assoc]

/-- The output for a source whose λpure program has the number `m`. -/
theorem pureVal_correct {c : Config} {s : FrontSrc} {st : Middle.Word.Stage} {ds : Array (Decl .impure)} {o : Output} {m : Nat}
    (h : Prep.PureVal s m) (h3 : Middle.ComposeK.Iface9.frontEndB s = true) (h4 : frontChecksCB s = true)
    (hp : kernelPure c.route.box s st = .ok ds) (ho : emit c ds = .ok o) : o.Correct c m := by
  obtain ⟨h1, h2⟩ := h h3 h4 st c.route.box ds (kernelPure_ok hp)
  exact emit_correct h1 h2 ho

/-- `emit_returns` for such a source. The premise `h` is what `Prep.prep_pure_all` and `Prep.repl_pure_all` give for the prepared program. -/
theorem pureVal_returns {c : Config} {s : FrontSrc} {st : Middle.Word.Stage} {ds : Array (Decl .impure)} {o : Output} {m : Nat}
    (h : Prep.PureVal s m) (h3 : Middle.ComposeK.Iface9.frontEndB s = true) (h4 : frontChecksCB s = true)
    (hp : kernelPure c.route.box s st = .ok ds) (ho : emit c ds = .ok o) (hb : o.big = true) : o.Returns c m := by
  obtain ⟨h1, h2⟩ := h h3 h4 st c.route.box ds (kernelPure_ok hp)
  exact emit_returns h1 h2 ho hb

/-- `compile_correct_of_gen` at any environment `r₀` of the source that meets the premises on the kernel's operations (`MachineSrc`), whatever check
gave them, and at every stage `st`. -/
theorem compile_correct_of_src {c : Config} {s : FrontSrc} {st : Middle.Word.Stage} (r₀ : FrontOK s) {k' : Nat} {ds : Array (Decl .impure)}
    {o : Output} (hcfg : s.cfg = cfgK) (h1 : EraseProof.Machine.MachineSrc r₀.1.E r₀.1.B r₀.1.lps r₀.1.σ)
    (h2 : EraseProof.Machine.Iface2.opTypesR k' r₀ = true) (h3 : Middle.ComposeK.Iface9.frontEndB s = true)
    (h4 : frontChecksCB s = true) (hp : kernelPure c.route.box s st = .ok ds) (ho : emit c ds = .ok o) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = List.nil ∧ p.e = s.e ∧ FrontHyp p ∧
      ∀ n, LeanMN.Eval p n → o.Correct c n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r₀
  refine ⟨p, hP, hv, hcf, hl, he, hH, fun n hn => ?_⟩
  obtain ⟨hm, hw⟩ := Middle.Word.leanPureS_at st hcfg hP hv hcf he hH h1 (EraseProof.Machine.Iface2.opTypes_of_B h2) h3 h4
    (Middle.Word.compileKS_of_run hv hcf he (kernelPure_ok hp)) hn
  exact emit_correct hm hw.wcheck ho

/-- The correctness of a text for a source `s` that is the whole program, without a step before it: at any generated environment `r₀` of `s`
that passes the two checks, whatever generator and fuel gave it. -/
theorem compile_correct_of_gen {c : Config} {s : FrontSrc} (r₀ : FrontOK s) {k k' : Nat} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : s.cfg = cfgK) (h1 : EraseProof.MachineEnv.k1EnvB k r₀ = true)
    (h2 : EraseProof.Machine.Iface2.opTypesR k' r₀ = true) (h3 : Middle.ComposeK.Iface9.frontEndB s = true)
    (h4 : frontChecksCB s = true) (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = List.nil ∧ p.e = s.e ∧ FrontHyp p ∧
      ∀ n, LeanMN.Eval p n → o.Correct c n :=
  compile_correct_of_src r₀ hcfg (EraseProof.MachineEnv.machineSrc_of_checks r₀ h1) h2 h3 h4 hp ho

/-- **The theorem of the command**, for the kernel front, every choice of the optional passes (those on λ□ are `c.route.box`), and every
value `fuel` of the option `envFuel`. It speaks about two programs:

* `p` is the user's program `u.user`;
* `p'` is the prepared program `u.src`, which the command compiles: panics, default proofs and `@[macro_inline]` functions are unfolded.

If `p'` evaluates to the number `m`, then the user's main term is `m` by definition, it is no other number, and the text is that of a module
that is correct for `m` (`Output.Correct`: `o.big` selects the conclusion, for numbers of any size or for numbers below `2^63`). If `p` evaluates to
`n`, then `n = m`. The bodies of recursive functions that the compiler reads are equal by definition in both programs (`Prep.SlotsOK`).

`checksB` is what `#hydropus validate` computes (`checks_eq`). A premise here: that `p'` evaluates to a number. `kernel_correct_run` (`EndTheorems.lean`) computes it. The run may handle any number of
references: where an object gets its `2^32`-th reference the model fails, which `Output.Correct` allows. That `u.user` is the user's program
in Lean's environment is read off `Prep.userOf`: it is, up to the axioms `u.axioms`.

**Theorems enter by their statement.** A theorem is erased, so the text never needs its proof. A proof in `u.user` is checked again by `checksB`. Where
the command does not try the proof of a theorem `T : S` (it has a bound on the declarations that proofs bring), or the typed environment refuses the proof, or an inductive proposition
such as `Acc`, `u.user` has an axiom with Lean's statement, by one rule for all programs (`Middle/Inline/Hyd/Statement.lean`), and `validate` lists it. The axiom is `T` itself if `S` is an
evident proposition. Else `T` stays a theorem of `u.user`, and its proof is an axiom `T._stated : S`: a declaration that Lean's environment does not have, under a name that is new there
(`Prep.hideThm`). So the theorem assumes this about such a theorem: `p` has a constant
of its statement, and equality by definition (`EqNum`, `IsNum`) is that of an environment with these axioms. That the statement is true is not
a premise. It rests on the check of the proof by Lean's kernel, and a reader who wants the conclusion about Lean's environment, which has the proofs, uses that an
equality by definition stays when an axiom gets a proof. This is no part of the theorem. -/
theorem compile_correct {c : Config} {fuel : Option Nat} {u : Prep.UserSource} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : u.user.cfg = cfgK) (h : checksB fuel u = true) (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) :
    ∃ p p' : FrontProg, (p.P = u.user.P ∧ p.view = u.user.view ∧ p.cfg = u.user.cfg ∧ p.lps = List.nil ∧ p.e = u.user.e ∧ FrontHyp p) ∧
      (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.src.cfg ∧ p'.e = u.src.e ∧ FrontHyp p') ∧
        Prep.SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → Prep.EqNum p n) ∧
          ∀ m, LeanMN.Eval p' m → (Prep.EqNum p m ∧ ∀ n, Prep.EqNum p n → n = m) ∧ o.Correct c m := by
  simp only [checksB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h3⟩, h4⟩ := h
  obtain ⟨p, p', hu, hs, hS, hE, H⟩ := Prep.prep_pure_all hcfg (sourceEnvB_prep h1)
  exact ⟨p, p', hu, hs, hS, hE, fun m hm => ⟨(H m hm).1, pureVal_correct (H m hm).2 h3 h4 hp ho⟩⟩

/-- **The theorem of the command for a program with replacements** (`hr`): functions `f` for which a theorem `@f = @g` holds, and in whose
place the command compiles `g`. `e₀` is the user's main term, over the user's definitions. The program `u.user` has these definitions, the copies of
them with `g` for `f`, and the theorems of the equations; its main term is the one after the replacements. `compile_correct` holds for `u` too, and
says nothing about `e₀`. This theorem says:

* the equation of `e₀` and the main term of `u.user` has a proof in the typed environment of `u.user` (`Prep.ReplOK`);
* if the prepared program evaluates to the number `m`, then the equation `e₀ = m` has a proof there (`Prep.EqProvable`), and the text is that of a
  module that is correct for `m`;
* no other number: the main term of `u.user` is by definition no number but `m`, and if `e₀` is `n` by definition, then the equation `n = m` of the
  literals has a proof there (`Prep.LitsProvable`), so `n = m` or the axioms of `u.user` contradict each other.

The first two points say nothing if these axioms contradict each other. For a program without replacements `compile_correct` says more: `e₀` is `m` by definition. The proof of `e₀ = m` may use the axioms of `u.user`.
Those that are no axioms in Lean are `u.axioms`; `funext` is one of them if a proof uses it, since its proof in Lean needs quotient types. The
theorems `@f = @g` and other theorems are among them only if the typed environment refuses their proofs (`Middle/Inline/Hyd/Statement.lean`): then their
proofs are checked by Lean's kernel and not by `checksB`. Here the truth of these statements matters: the proof of `e₀ = m` uses the theorems `@f = @g`. -/
theorem compile_correct_replaced {c : Config} {fuel : Option Nat} {u : Prep.UserSource} {e₀ pf : Lean.Expr} (hr : u.repl = some (e₀, pf))
    {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = cfgK) (h : checksB fuel u = true) (hp : kernelPure c.route.box u.src = .ok ds)
    (ho : emit c ds = .ok o) :
    ∃ p p' : FrontProg, (p.P = u.user.P ∧ p.view = u.user.view ∧ p.cfg = u.user.cfg ∧ p.lps = List.nil ∧ p.e = u.user.e ∧ FrontHyp p) ∧
      (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.src.cfg ∧ p'.e = u.src.e ∧ FrontHyp p') ∧
        Prep.SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ Prep.ReplOK p t₀ ∧
          ∀ m, LeanMN.Eval p' m →
            (Prep.EqProvable p t₀ m ∧ (∀ n, Prep.IsNum p t₀ n → Prep.LitsProvable p n m) ∧ Prep.EqNum p m ∧ ∀ n, Prep.EqNum p n → n = m) ∧
            o.Correct c m := by
  simp only [checksB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h3⟩, h4⟩ := h
  obtain ⟨p, p', hu, hs, hS, t₀, ht₀, hR, H⟩ := Prep.repl_pure_all hcfg (sourceEnvB_repl hr h1)
  exact ⟨p, p', hu, hs, hS, t₀, ht₀, hR, fun m hm => ⟨(H m hm).1, pureVal_correct (H m hm).2 h3 h4 hp ho⟩⟩

/-- For a program with the user's names (`TypesUser`) the two ways to say that its main term is the number `n` agree. -/
theorem isNumeral_iff {ρ : Name → Name} (hρ : Middle.Word.RenOK ρ) {p : FrontProg} (hF : FrontHyp p) {n : Nat} :
    Middle.Word.IsNumeral p (fun c => p.B (ρ c)) n ↔ Prep.EqNum p n := by
  constructor
  · rintro ⟨ηN, hN, h⟩
    obtain ⟨T, hT⟩ := hF.hty
    exact ⟨ηN, by simpa only [hρ.nat] using hN, T, h T hT⟩
  · rintro ⟨ηN, hN, T, h⟩
    exact ⟨ηN, by simpa only [hρ.nat] using hN, fun T' hT' => Metalean.Defeq.retype hF.hwf .nil h hT'⟩

/-- **The theorem of the command for a program with machine words**, about the user's own program `s`. The command works on `u`, in which
the operations `ops` on words have new names (`hu`, `Middle.Word.renSrc`), and `compile_correct` speaks about `u`. Here: the environment `p` that the
checks built is one of the user's declarations and has the user's term (`TypesUser`), and if the prepared program `p'` has the value `m`, then the
user's term is equal to `m` by definition (`IsNumeral`) and to no other number, and the text is that of a module that is correct for `m`
(`Output.Correct`). `wordB` is a computed premise on the names; `RCBDriver.wordStep` makes a source only where it holds. In `s` a literal above
`2 ^ 62 - 1` is written as its digits; Lean's kernel has checked that the two are equal by definition.

A module with its own functions for large numbers (`o.big`) is correct for runs with numbers of any size, such as the `2 ^ 64` in the reduction of a
result of `UInt64`. For the other module (`Route.Correct`) the theorem says nothing about such a run.

**A limit.** The check of the environment refuses proofs of theorems of Lean's library that the definitions of the operations use
(`Middle/ComposeK/Word/Big.lean`, head). These theorems enter by their statement, as in `compile_correct`: they are axioms of `s`. -/
theorem compile_correct_words {c : Config} {fuel : Option Nat} {u : Prep.UserSource} {s : FrontSrc} {ops : List Name}
    (hu : u.user = Middle.Word.renSrc (Middle.Word.swapOf ops) s) {ds : Array (Decl .impure)} {o : Output} (hcfg : s.cfg = cfgK)
    (hw : Middle.Word.wordB ops s = true) (h : checksB fuel u = true) (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) :
    ∃ (p p' : FrontProg) (B : EraseProof.Binds p.ζ), Middle.Word.TypesUser s p B ∧ FrontHyp p ∧
      (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.src.cfg ∧ p'.e = u.src.e ∧ FrontHyp p') ∧
        Prep.SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → Middle.Word.IsNumeral p B n) ∧
          ∀ m, LeanMN.Eval p' m →
            (Middle.Word.IsNumeral p B m ∧ ∀ n, Middle.Word.IsNumeral p B n → n = m) ∧ o.Correct c m := by
  obtain ⟨hρ, hc, -⟩ := Middle.Word.renOK_of_B hw
  obtain ⟨p, p', ⟨hP, -, -, -, he, hF⟩, hs, hS, hE, H⟩ := compile_correct (u := u) (by rw [hu]; exact hcfg) h hp ho
  rw [hu] at hP he
  refine ⟨p, p', _, Middle.Word.typesUser_of_ren hρ hc hP he hF, hF, hs, hS, fun n hn => (isNumeral_iff hρ hF).2 (hE n hn), fun m hm => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := H m hm
  exact ⟨⟨(isNumeral_iff hρ hF).2 h1, fun n hn => h2 n ((isNumeral_iff hρ hF).1 hn)⟩, h3⟩

/-- **`compile_correct_words` for a program with replacements** (`hr`), as `compile_correct_replaced` for `compile_correct`: `s` has the main term after
the replacements, and `e₀` is the user's, over the same declarations. -/
theorem compile_correct_words_replaced {c : Config} {fuel : Option Nat} {u : Prep.UserSource} {s : FrontSrc} {ops : List Name} {e₀ pf : Lean.Expr}
    (hu : u.user = Middle.Word.renSrc (Middle.Word.swapOf ops) s) (hr : u.repl = some (Middle.Word.renE (Middle.Word.swapOf ops) e₀, pf))
    {ds : Array (Decl .impure)} {o : Output} (hcfg : s.cfg = cfgK) (hw : Middle.Word.wordB ops s = true) (h : checksB fuel u = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) :
    ∃ (p p' : FrontProg) (B : EraseProof.Binds p.ζ), Middle.Word.TypesUser s p B ∧ FrontHyp p ∧
      (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.src.cfg ∧ p'.e = u.src.e ∧ FrontHyp p') ∧
        Prep.SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E B p.lps .nil List.nil e₀ t₀ ∧ Prep.ReplOK p t₀ ∧
          ∀ m, LeanMN.Eval p' m →
            (Prep.EqProvable p t₀ m ∧ (∀ n, Prep.IsNum p t₀ n → Prep.LitsProvable p n m) ∧
              Middle.Word.IsNumeral p B m ∧ ∀ n, Middle.Word.IsNumeral p B n → n = m) ∧ o.Correct c m := by
  obtain ⟨hρ, hc, -⟩ := Middle.Word.renOK_of_B hw
  obtain ⟨p, p', ⟨hP, -, -, -, he, hF⟩, hs, hS, t₀, ht, hR, H⟩ := compile_correct_replaced hr (by rw [hu]; exact hcfg) h hp ho
  rw [hu] at hP he
  have ht' := Middle.Word.trM_ren (B' := fun n => p.B (Middle.Word.swapOf ops n)) hρ (fun c => by simp only [hρ.inv]) ht
  rw [Middle.Word.renE_inv hρ.inv] at ht'
  refine ⟨p, p', _, Middle.Word.typesUser_of_ren hρ hc hP he hF, hF, hs, hS, t₀, ht', hR, fun m hm => ?_⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := H m hm
  exact ⟨⟨h1, h2, (isNumeral_iff hρ hF).2 h3, fun n hn => h4 n ((isNumeral_iff hρ hF).1 hn)⟩, h5⟩

/-- **`compile_correct` for the output of the command**: `p` is what the kernel front gives for a term (`compileKernel`), and `s` its
source, with the user's program `s.user` and the prepared one `s.src`. -/
theorem Compiled.correct {c : Config} {p : Compiled c} {s : RCBDriver.Source} (hs : p.source? = some s) (hcfg : s.user.cfg = cfgK)
    (h : checksB c.envFuel s.toUserSource = true) {o : Output} (ho : p.out.get = .ok o) :
    ∃ q q' : FrontProg, (q.P = s.user.P ∧ q.view = s.user.view ∧ q.cfg = s.user.cfg ∧ q.lps = List.nil ∧ q.e = s.user.e ∧ FrontHyp q) ∧
      (q'.P = s.src.P ∧ q'.view = s.src.view ∧ q'.cfg = s.src.cfg ∧ q'.e = s.src.e ∧ FrontHyp q') ∧
        Prep.SlotsOK q.E q.B q.view q'.view q.cfg q.P ∧ (∀ n, LeanMN.Eval q n → Prep.EqNum q n) ∧
          ∀ m, LeanMN.Eval q' m → (Prep.EqNum q m ∧ ∀ n, Prep.EqNum q n → n = m) ∧ o.Correct c m := by
  have ho' := (p.linkedK s hs).symm.trans ho
  rcases hk : kernelPure c.route.box s.src with r | ds
  · rw [hk] at ho'
    cases ho'
  · rw [hk] at ho'
    exact compile_correct hcfg h hk ho'

/-! ## Programs with nested inductive types -/

/-- **The lines of `#hydropus validate` at a program with nested types are the premises.** -/
theorem nestedChecks_eq (fuel : Option Nat) (s : FrontSrc) (t : Translation) :
    (nestedChecks fuel s t).all (·.holds) = nestedChecksB fuel s t := by
  unfold nestedChecks nestedChecksB frontChecks
  simp [envCheck_eq, Bool.and_assoc]

theorem nestedPure_ok {b : Middle.Red.BoxOpts} {s : FrontSrc} {ds : Array (Decl .impure)} (h : nestedPure b s = .ok ds) :
    ∃ q, Middle.NestFront.boxN s = .ok q ∧ (Middle.ComposeK.tailK4 rounds b).compile (Middle.EtaOps.etaOps q) = .ok ds := by
  unfold nestedPure at h
  split at h
  · cases h
  · rename_i q hq
    refine ⟨q, hq, ?_⟩
    unfold lboxToPure at h
    split at h
    · rename_i ds' ht
      cases h
      unfold RCBDriver.tailChecked at ht
      split at ht
      · rename_i ds' hc
        cases ht
        exact hc
      · cases ht
    · cases h

/-- **Each compiled body is the right side of the equation of its function.** The evaluation replaces a call of a recursive function `f` by a compiled body, and does not read
the kernel value of `f`. For each such body the view of `s` has the theorem `f.eq_def : ∀ xs, f xs = rhs`, and the body is convertible to `fun xs => rhs`
(`Middle.NestFront.EqnOK`): by β, ζ, η, the values of definitions, and the exchange of proofs. Convertible terms have a common reduct without types and proofs
(`Middle.NestFront.Conv.common`), so `0` and `1` are not convertible.

Not part of the statement: that Lean's kernel has typed `rhs` and checked the proof of `f.eq_def`, which `validate` asks for; and that the body and the kernel value of `f` give the
same value, which follows from these by the metatheory of Lean and is not proved. -/
def BodiesOK (s : FrontSrc) : Prop :=
  ∀ (c : Name) (ci : ConstantInfo) (pre : Lean.Expr), Middle.NestFront.recBody? (Middle.NestFront.envOf s) c = some (ci, pre) → Middle.NestFront.EqnOK s.view ci pre

/-- **The theorem of the command for a program with nested inductive types** (a tree with a list of children), for the kernel front, every choice
of the optional passes, and every value `fuel` of the option `envFuel`. The typed environment has no nested types, so the program is compared with
a translation `t` in which each container at a nested occurrence is a further type of a mutual block. `t` comes from an untrusted generator;
`nestedChecksB` is what `#hydropus validate` computes (`nestedChecks_eq`).

The conclusion is about the source `s`, with its nested types and its library functions, and about the text made from it: `ds` is the
λpure program of `s` (`nestedPure`), and `Middle.NestFront.envOf s` has the declarations of `s`. The translation occurs only in the check. `s` is the
prepared source (`compileNested`): panics are `default` in it and `@[macro_inline]` functions are unfolded, and Lean's kernel alone has checked that these
values are equal by definition to the user's.

`SrcEvalMA` is the evaluation of Lean terms of `compile_correct`. It replaces a call `f vs` of a recursive function by the compiled body of `f` at
`vs` where an oracle allows it. In `compile_correct` the oracle is conversion in the typed environment, which has no nested types. Here it is
`Takes`: the arguments among `vs` that the recursion of `f` takes apart, given by `t.trees`, are constructors with all their arguments, or literals.
For a function by well-founded recursion the tree comes from the calls of the program's own run, and other calls do not fit it; there `validate`
also computes the value (`nestedValue`), and `compile_correct_nested_run` needs no premise on it.

**Theorems enter by their statement**: a theorem of the translated program `t.src` whose proof the typed environment refuses is an axiom there with its
statement (`translationOf`, by the rule of `Middle/Inline/Hyd/Statement.lean`). The conclusion speaks about `s` and does not mention `t.src`, so nothing is
assumed about it: the axioms only have to be typed.

Not computed: that the term has a value. -/
theorem compile_correct_nested {c : Config} {fuel : Option Nat} {s : FrontSrc} {t : Translation} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : t.src.cfg = cfgK) (h : nestedChecksB fuel s t = true) (hp : nestedPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ViewAgrees s.view s.P ∧ BodiesOK s ∧
    ∀ n, EraseProof.Machine.SrcEvalMA (Middle.NestFront.envOf s)
        (Middle.NestFront.Takes (Middle.NestFront.envOf s).decls (Middle.NestFront.treesFn t.trees)) s.e (.lit (.natVal n)) → o.Correct c n := by
  simp only [nestedChecksB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, ⟨-, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨viewAgrees_of_B h0, fun _ _ _ hb => Middle.NestFront.eqnsB_sound h8 hb, fun n hn => ?_⟩
  unfold recsCheckB at h7
  split at h7
  swap
  · cases h7
  rename_i r _
  obtain ⟨r₀, _, hM, ⟨_, h2⟩, _⟩ := r
  obtain ⟨q, hq, hds⟩ := nestedPure_ok hp
  obtain ⟨hm, hw⟩ := Middle.NestFront.nestPure_of_src r₀ hcfg hM h2 h3 h4 h5 h6 h7 hq hds hn
  exact emit_correct hm hw.wcheck ho

/-- **`compile_correct_nested` where the program has a computed value**: the evaluator gives `n` with the trees of the translation (`runValue`). Every
premise is computed. The conclusion has the three parts of `compile_correct_nested`, with the value of the program in place of a premise. -/
theorem compile_correct_nested_run {c : Config} {fuel : Option Nat} {s : FrontSrc} {t : Translation} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : t.src.cfg = cfgK) (h : nestedChecksB fuel s t = true) (hp : nestedPure c.route.box s = .ok ds) (ho : emit c ds = .ok o)
    {k n : Nat} (hn : Middle.NestFront.runValue s t.trees k = some n) :
    ViewAgrees s.view s.P ∧ BodiesOK s ∧
      EraseProof.Machine.SrcEvalMA (Middle.NestFront.envOf s)
        (Middle.NestFront.Takes (Middle.NestFront.envOf s).decls (Middle.NestFront.treesFn t.trees)) s.e (.lit (.natVal n)) ∧ o.Correct c n :=
  have hv := Middle.NestFront.takes_of_value hn
  let ⟨h1, h2, h3⟩ := compile_correct_nested hcfg h hp ho
  ⟨h1, h2, hv, h3 n hv⟩

/-- **`compile_correct_nested` for the output of the command**: `p` is what the kernel front gives for a term, and `s` its source with nested types. -/
theorem Compiled.correct_nested {c : Config} {p : Compiled c} {s : FrontSrc} (hs : p.nested? = some s) {t : Translation} (hcfg : t.src.cfg = cfgK)
    (h : nestedChecksB c.envFuel s t = true) {o : Output} (ho : p.out.get = .ok o) :
    ∀ n, EraseProof.Machine.SrcEvalMA (Middle.NestFront.envOf s)
        (Middle.NestFront.Takes (Middle.NestFront.envOf s).decls (Middle.NestFront.treesFn t.trees)) s.e (.lit (.natVal n)) → o.Correct c n := by
  have ho' := (p.linkedN s hs).symm.trans ho
  rcases hk : nestedPure c.route.box s with r | ds
  · rw [hk] at ho'
    cases ho'
  · rw [hk] at ho'
    exact (compile_correct_nested hcfg h hk ho').2.2

/-- The correctness of a text for a source `s` that is the whole program, without a step before it, with the two older checks of the
environment, `k1EnvCheck` and `k1EnvRun` at the fuel 300. -/
theorem compile_correct_k1 {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} (hcfg : s.cfg = cfgK)
    (h : checksK1B s = true) (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = List.nil ∧ p.e = s.e ∧ FrontHyp p ∧
      ∀ n, LeanMN.Eval p n → o.Correct c n := by
  simp only [checksK1B, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨r₀, _, h1, h2⟩ := Middle.RouteRR.RcB.gen_of_front h1 h2
  exact compile_correct_of_gen r₀ hcfg h1 h2 h3 h4 hp ho

/-! ## The front `.compiler` -/

section
open Metalean EraseProof.ProgModel
open Middle.AllProg Middle.LcnfSim Middle.HeadlineL
open NaturalModel.AdeqUni.Eval (IsNatVal)

/-- `Middle.Inline.Hyd.lcnfVeirHyd_related` for the output of `emit`, with the value of the term: `n` is the number of the main term by definition in the typed
environment (`LcnfGen.NumOf`), as the last part of `erase_correct` says. -/
theorem lcnf_correct {c : Config} {x : AllInL} {bo : Middle.Red.BoxOpts} (r : LcnfRelated x bo) {ds : Array (Decl .impure)} (hr : r.ds = ds)
    (hN : NaturalModel.AdeqUni.Eval.natDeclB x.s.P = true) (hw : E2E.NatW.wcheck r.ds = true) {o : Output} (ho : emit c ds = .ok o) :
    ∀ v n, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv r.a.1.E r.a.1.B List.nil) x.s.e v → IsNatVal v n →
      LcnfGen.NumOf r.a.1 r.a.1.t n ∧ o.Correct c n := by
  subst hr
  refine fun v n hev hv => ⟨?_, emit_correct (r.run.pure r.cmp.sound hN v n hev hv) hw ho⟩
  obtain ⟨hP, hvw, hcf, hee, H⟩ := r.a.2
  exact LcnfGen.numOf_eval H H.he H.hty (by rw [hP, hvw, hcf, hee]; exact hev) hv

/-- **The theorem of the command for the front `.compiler`**, for every choice of the optional passes, and for each sound comparison of the two
programs (`lcnf_correct`). `P` is the run of the compiler that gives the
program of the command (`hP`), and `r` is a result of `LcnfPure.hyps`, the computed hypotheses (`#hydropus validate`, or the option
`checked`). The output `o` of the command is made from `P` alone (`Compiled.linked`), so its text is that of the theorem also when the
hypotheses are not computed.

If the kernel term `x.s.e` has a value `v` that is the number `n`, then

* the term is `n` by definition in the typed environment of the declarations (`LcnfGen.NumOf`), and
* the text is that of a module that is correct for `n` (`Output.Correct`), as in `compile_correct`.

The front has no bound on the numbers of the program: its LCNF semantics has none. The module can have one. With its own functions for large numbers (`o.big`, the
default) numbers of `2^63` or more are no exception; without them (`o.big = false`: `numbers := .small`, or a program that the check of these functions refuses)
`Output.Correct` allows that the model fails at such a number.

A premise here: that the term has a value. `compiler_correct_run` (`EndTheorems.lean`) computes it.

**Axiom**: besides the three of Lean, the theorem uses `Cardinal.exists_inaccessibles`, that there are inaccessible cardinals; the
relation of the erased kernel term to its source rests on it. `compile_correct` does not use it. -/
theorem compile_correct_compiler {c : Config} {p : Compiled c} {P : LcnfProgram} (hP : p.lcnf = .ok P) (r : P.run.Hyps)
    {o : Output} (ho : p.out.get = .ok o) :
    ∀ v n, SrcEval (evalEnvOf P.x.s.view P.x.s.cfg P.x.s.P) (SrcConv r.1.a.1.E r.1.a.1.B List.nil) P.x.s.e v → IsNatVal v n →
      LcnfGen.NumOf r.1.a.1 r.1.a.1.t n ∧ o.Correct c n := by
  obtain ⟨r, hr, hN, hw⟩ := r
  exact lcnf_correct r hr hN hw ((p.linked P hP).symm.trans ho)

/-- **The theorem of the command for the front `.compiler` and a program with theorems that enter by their statement**, since the typed environment does not accept their
proofs or the command does not try them. It is `compile_correct_compiler` for the kernel term `P.x.s.e` in `withoutProofs P.x.s l plain`: the same main term and definitions, without the
proofs of the theorems `l`, and with the inductive propositions in `l`, the scripts of default proofs and the texts of messages as axioms. A theorem `T : S` of `l` is an axiom if `S` is
an evident proposition or `T` is in `plain`. Else `T` stays a theorem, and its proof is an axiom `T._stated : S`, a declaration that Lean's environment does not have, under a name that is
new there (`Prep.hideThm`). The theorem holds for all lists `l` and `plain`; the command takes those of `Compiled.assumed`, by the rule of `Middle/Inline/Hyd/Statement.lean`, and `r` are
the computed hypotheses for this source.

**What it assumes about them**: the typed environment `r.1.a.1.E` has each of these axioms (`newAxioms P.x.s l plain`, which `validate` lists) with Lean's
statement and without its proof, so for their proofs only the check by Lean's kernel is left. A value of the term in the semantics of the theorem is one
in this program. -/
theorem compile_correct_compiler_assumed {c : Config} {p : Compiled c} {P : LcnfProgram} (hP : p.lcnf = .ok P) (l : List Name) (plain : List Name)
    (r : (P.withSource (withoutProofs P.x.s l plain)).run.Hyps) {o : Output} (ho : p.out.get = .ok o) :
    ∀ v n, SrcEval (evalEnvOf (withoutProofs P.x.s l plain).view (withoutProofs P.x.s l plain).cfg (withoutProofs P.x.s l plain).P)
        (SrcConv r.1.a.1.E r.1.a.1.B List.nil) (withoutProofs P.x.s l plain).e v → IsNatVal v n →
      LcnfGen.NumOf r.1.a.1 r.1.a.1.t n ∧ o.Correct c n := by
  obtain ⟨r, hr, hN, hw⟩ := r
  exact lcnf_correct r hr hN hw ((p.linked P hP).symm.trans ho)

/-- **The theorem of the command for the front `.compiler` and a program with nested types**, by a comparison with a translation that has none
(`Middle/Inline/Hyd/LcnfNested.lean`). `r` is a result of `LcnfPure.nested`: all its fields are computed. As in `compile_correct_nested`, the semantics replaces
a call `f vs` of a recursive function by its body under the condition `Takes`: the arguments that the recursion of `f` takes apart, given by the trees `r.ts`,
are constructors with all their arguments, or literals. What is proved about the bodies is `BodiesOK`. The program itself has no typed environment, but its translation `r.s'`
has one (`r.t.a.1`), and there the translated term is `n` by definition (`LcnfGen.NumOf`). The axioms are those of `compile_correct_compiler`.

Not computed: that the term has a value in this semantics. If a tree of `r.trees` comes from the program's own run, perhaps no value fits it; `validate` then computes
the value, for `compile_correct_compiler_nested_run`. -/
theorem compile_correct_compiler_nested {c : Config} {p : Compiled c} {P : LcnfProgram} (hP : p.lcnf = .ok P) (r : NestedRun P.run)
    {o : Output} (ho : p.out.get = .ok o) :
    ViewAgrees P.x.s.view P.x.s.P ∧ BodiesOK P.x.s ∧
    ∀ v n, SrcEval (Middle.NestFront.envOf P.x.s) (Middle.NestFront.Takes (Middle.NestFront.envOf P.x.s).decls r.ts) P.x.s.e v → IsNatVal v n →
      LcnfGen.NumOf r.t.a.1 r.t.a.1.t n ∧ o.Correct c n :=
  ⟨viewAgrees_of_B r.names, fun _ _ _ hb => Middle.NestFront.eqnsB_sound r.eqns hb,
    fun _ _ hev hv => ⟨r.numOf hev hv, emit_correct (r.pure hev hv) r.wcheck ((p.linked P hP).symm.trans ho)⟩⟩

/-- **`compile_correct_compiler_nested` where the program has a computed value**: the evaluator in unary arithmetic gives `n` with the trees of `r`. No premise is left
open. The conclusion has the parts of `compile_correct_compiler_nested`, with the value of the program in place of a premise. The evaluation is unary, so this is of no use for large
numbers. -/
theorem compile_correct_compiler_nested_run {c : Config} {p : Compiled c} {P : LcnfProgram} (hP : p.lcnf = .ok P) (r : NestedRun P.run)
    {o : Output} (ho : p.out.get = .ok o) {k n : Nat} (hn : Middle.NestFront.unaryValue P.x.s r.trees k = some n) :
    ViewAgrees P.x.s.view P.x.s.P ∧ BodiesOK P.x.s ∧
      (∃ v, SrcEval (Middle.NestFront.envOf P.x.s) (Middle.NestFront.Takes (Middle.NestFront.envOf P.x.s).decls r.ts) P.x.s.e v ∧ IsNatVal v n) ∧
      LcnfGen.NumOf r.t.a.1 r.t.a.1.t n ∧ o.Correct c n :=
  let ⟨v, hev, hv⟩ := Middle.NestFront.takes_of_unary hn
  let ⟨h1, h2, h3⟩ := compile_correct_compiler_nested hP r ho
  ⟨h1, h2, ⟨v, hev, hv⟩, h3 v n hev hv⟩

/-- **The theorem of the command for the front `.compiler` and a program with replacements.** Lean's compiler has replaced functions `f` by
others `g`, so the program `P` need not match the user's kernel term `e₀`. `u` is the source with the term after the replacements and the proof
`pf` that it is equal to `e₀`, checked in the typed environment (`h`). `replacedSource u` is this term with the declarations of `u.user`, and `r` are
the computed hypotheses of `compile_correct_compiler` for it. Then:

* the equation of `e₀` and the term `u.user.e` has a proof in the typed environment of `u.user` (`Prep.ReplOK`), so if `u.user.e` is `n` there by
  definition, then `e₀ = n` has a proof;
* if this term, with the same declarations, has a value that is the number `n`, then the text is that of a module that is correct for
  `n`.

**Open**: the two parts use two typed environments of these declarations, `q.E` and `r.1.a.1.E`. To conclude `e₀ = n` from a value of the term one
needs that this value is the number of the term in `q` (`Prep.EqNum q n`). This is not proved, and no check computes it. The axioms are those of
`compile_correct_compiler`. -/
theorem compile_correct_compiler_replaced {c : Config} {p : Compiled c} {P : LcnfProgram} (hP : p.lcnf = .ok P)
    {fuel : Option Nat} {u : Prep.UserSource} {e₀ pf : Lean.Expr} (r : (P.withSource (replacedSource u)).run.Hyps)
    (hr : u.repl = some (e₀, pf)) (hcfg : u.user.cfg = cfgK) (h : Middle.Inline.Hyd.sourceEnvB fuel u = true)
    {o : Output} (ho : p.out.get = .ok o) :
    (∃ q : FrontProg, (q.P = u.user.P ∧ q.view = u.user.view ∧ q.cfg = u.user.cfg ∧ q.lps = List.nil ∧ q.e = u.user.e ∧ FrontHyp q) ∧
      ∃ t₀, TrM q.E q.B q.lps .nil List.nil e₀ t₀ ∧ Prep.ReplOK q t₀ ∧ ∀ n, Prep.EqNum q n → Prep.EqProvable q t₀ n) ∧
    ∀ v n, SrcEval (evalEnvOf (replacedSource u).view (replacedSource u).cfg (replacedSource u).P) (SrcConv r.1.a.1.E r.1.a.1.B List.nil)
        (replacedSource u).e v → IsNatVal v n →
      LcnfGen.NumOf r.1.a.1 r.1.a.1.t n ∧ o.Correct c n := by
  constructor
  · obtain ⟨q, _, ⟨h1, h2, h3, h4, h5, hF⟩, -, -, t₀, ht, hR, -⟩ := Prep.repl_value_all hcfg (sourceEnvB_repl hr h)
    exact ⟨q, ⟨h1, h2, h3, h4, h5, hF⟩, t₀, ht, hR, fun n hn => hR.provable hF.hwf hn⟩
  · obtain ⟨r, hr', hN, hw⟩ := r
    exact lcnf_correct r hr' hN hw ((p.linked P hP).symm.trans ho)

end

/-- What `pureFile` has read and checked, for the result `r`. -/
theorem pureFile_ok {r : PureResult} {text : String} {ds : Array (Decl .impure)} (hp : pureFile r text = .ok ds) :
    ∃ p, Middle.LPure.Link.readProg text = .ok p ∧ Middle.LPure.Link.toHyd p r.res = .ok ds ∧ E2E.NatW.wcheck ds = true := by
  unfold pureFile at hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  · rename_i p h1
    split at hp
    · cases hp
    · rename_i ds' h2
      split at hp
      · rename_i hw
        cases hp
        exact ⟨p, h1, h2, hw⟩
      · cases hp

/-- **The theorem for λpure files** of Peregrine, for every choice of the optional passes: if the command accepts the text and the program
that it reads computes `n` (`Middle.LPure.Link.Computes`), then the text that it writes is that of a module that is correct for `n`
(`Output.Correct`). The premise that is not computed is that the program computes a number. -/
theorem pure_file_correct {c : Config} {text : String} {ds : Array (Decl .impure)} {o : Output}
    (hp : pureFile c.result text = .ok ds) (ho : emit c ds = .ok o) :
    ∃ p, Middle.LPure.Link.readProg text = .ok p ∧ ∀ n, Middle.LPure.Link.Computes p c.result.res n → o.Correct c n := by
  obtain ⟨p, h1, h2, hw⟩ := pureFile_ok hp
  exact ⟨p, h1, fun n hn => emit_correct (Middle.LPure.Link.toHyd_correct h2 hn) hw ho⟩

/-- **The theorem for λ□ files**, from Rocq through Peregrine, for every choice of the optional passes, those on λ□ (`b`) and the later
ones (`c`): if the command accepts the text for the result `r` and the program `p` that the verified reader reads computes `n` (`LBoxEntry.LBComputes`: its value in MetaRocq's evaluation is
the machine integer `n`, the unary number `n`, or a Boolean, or it is a function with the unary number `n` as its value), then the text that the
command writes is that of a module that is correct for `n` (`Output.Correct`). The premise that is not computed is that the program computes
a number. -/
theorem lbox_file_correct {c : Config} {r : PureResult} {text : String} {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)}
    {b : Middle.Red.BoxOpts} {o : Output} (hp : lboxFile r text b = .ok (p, ds)) (ho : emit c ds = .ok o) :
    LBBoundary.Parse.parse text = .ok (.untyped p.1 (some p.2)) ∧ ∀ n, LBoxEntry.LBComputes p r.lres n → o.Correct c n := by
  unfold lboxFile at hp
  split at hp
  · cases hp
  · rename_i p' h1
    split at hp
    · cases hp
    · rename_i ds' h2
      split at hp
      · rename_i hw
        cases hp
        exact ⟨LBoxEntry.readLB_ok h1, fun n hn => emit_correct (LBoxEntry.numLB_correct h2 hn) hw ho⟩
      · cases hp

end Hydropus
