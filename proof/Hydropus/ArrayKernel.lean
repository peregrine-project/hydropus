import Hydropus.Array
import Middle.Inline.Arr.Checked

/-!
# Programs with primitive types, for the front `.kernel`

A program has primitive types if its λ□ program makes or opens a value of a type of the list `prims` (`Middle/Inline/Arr/Find.lean`). `primRoute` compiles
the closed term `e` of such a program, and gives `none` for the other programs, which keep their route and their text.

* `PrimText s`: the text for the source `s`, with the proof that it comes from this route;
* `primHolds`: the computed premises, and **`compile_correct_prims`**, **`compile_correct_prims_replaced`**, `compile_correct_prims_words`,
  **`compile_correct_prims_words_replaced`**: from the kernel term to the text. Which one applies, is seen from the source (`primTheorem`);
* `validatePrims`: the lines of `validate`.

The first calls the front only; the last also asks the typed environment, which takes longer.

This file imports none of the other modules of the command.
-/

open Lean Erasure EraseProof
open Middle.Inline.Arr Middle.Inline.Hyd.Prep
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface13 Middle.ComposeK.Iface15
open Pipeline Pipeline.Spec

namespace Hydropus

/-- **A text for the source `s`.** -/
structure PrimText (s : RCBDriver.Source) where
  /-- The list of the passes on λpure. -/
  passes : List Middle.Inline.Passes.Pass
  /-- The program of the front. -/
  front : ArrProg
  /-- The program of the text, after the passes. -/
  prog : ArrProg
  link : ArrI
  /-- The text of the smaller module. -/
  text : String
  emitted : textP passes link s.src = .ok (prog, text)
  /-- `Linked.trace` -/
  trace : String

/-- The module of the text. -/
def PrimText.module {s : RCBDriver.Source} (o : PrimText s) : PureVeir.Compiler.MModule := o.link.part o.prog.ds

theorem textP_of {s : FrontSrc} {q : LProg} {p : ArrProg} {o : List Middle.Inline.Passes.Pass} {a : ArrI} {t : String} (hq : boxP s = .ok q) (hp : arrOfBoxK q = .ok p)
    (ht : textArr a (p.opt o).ds = .ok t) : textP o a s = .ok (p.opt o, t) := by
  simp only [textP, hq, hp, ht]

/-- Why functions of the source stay as they are, for a message. -/
def staysWhy (s : RCBDriver.Source) : String :=
  String.join ((s.stays.map fun (n, w, _) => s!"\nnot replaced in {n}: {w}") ++ s.refused.map fun (f, g, w) => s!"\n{f} is not replaced by {g}: {w}")

/-- The functions of the source that keep Lean's definition and can take more steps for it, with the reason. A function that is not recursive is not
slower. `more` are further ones that a theorem allows to replace: the function, the target and the reason. -/
def slower (env : Environment) (s : RCBDriver.Source) (more : List (Name × Name × String) := List.nil) : List String :=
  let isExtern := (RCBDriver.natExternView (EnvView.ofEnvironment env)).isExtern
  ((s.stays.filter (·.2.2)).map fun (d, w, _) => s!"in `{d}`: {w}") ++
    ((s.refused ++ more).filter fun (f, _) => Middle.Inline.Hyd.Repl.recurses env isExtern f).map fun (f, g, w) => s!"`{f}` is not replaced by `{g}`: {w}"

/-- **The text for a source**, or the step that refuses it. -/
def primText (c : Config) (s : RCBDriver.Source) : Except String (PrimText s) :=
  match hq : boxP s.src with
  | .error e => .error (e.describe ++ staysWhy s)
  | .ok q => match hp : arrOfBoxK q with
    | .error e => .error (e ++ staysWhy s)
    | .ok p => (linkFirst c p).map fun r => ⟨r.passes, p, p.opt r.passes, r.link, r.text, textP_of hq hp r.emitted, r.trace⟩

/-- The function has an equation of this route, from a module of `Middle/Inline/Arr`. The other route must leave these functions as they are, or its programs
get another text: it calls `sourceOf` with `stay := isPrimEq env`. `Nat.log2` is one of them: the other route calls the function of the run-time system. -/
def isPrimEq (env : Environment) (f : Name) : Bool := match env.getModuleIdxFor? (Middle.Inline.Hyd.Repl.implEqName f) with
  | some i => (env.header.moduleNames[i.toNat]?.map (`Middle.Inline.Arr).isPrefixOf).getD false
  | none => false

/-- The constants of a term. A string is a structure with a byte array, so a string literal counts as one. -/
def namesOf (e : Lean.Expr) : List Name :=
  let l := e.getUsedConstants.toList
  if (e.find? (·.isStringLit)).isSome then List.cons ``ByteArray.mk l else l

/-- The constants that the values of definitions name, from a list. Theorems are not entered, and neither are types of constants. -/
partial def valueNames (find? : Name → Option ConstantInfo) (seen : NameSet) : List Name → NameSet
  | [] => seen
  | n :: l => if seen.contains n then valueNames find? seen l else
    valueNames find? (seen.insert n) (match find? n with
      | some (.defnInfo d) => namesOf d.value ++ l
      | _ => l)

/-- **Does the program have a primitive type?** A type that only a proof uses does not count: the proofs that a recursion ends, which Lean makes, use arrays.
So the λ□ program is asked (`usesPrims`). If the front gives none, for example for a string literal, the values of the definitions are asked. -/
def hasPrims (s : RCBDriver.Source) : Bool :=
  -- the names come first: nearly every program ends here
  primTypes.any (liveNames s).contains && match EraseProof.Machine.NV.frontMDOf s.src.view s.src.cfg s.src.e with
    | .ok q => usesPrims q
    | .error _ => (prims.map (·.ctor)).any (valueNames s.src.view.find? {} (namesOf s.main)).contains

/-- **The route for programs with primitive types**: `none` if the program has none. `o` is the source of the other route. -/
def primRoute (c : Config) (e : Lean.Expr) (o : RCBDriver.Source) : MetaM (Option (Except String ((s : RCBDriver.Source) × PrimText s))) := do
  unless hasPrims o do return none
  let s ← withCurrHeartbeats <| sourceP e
  return some ((primText c s).map fun t => ⟨s, t⟩)

/-! ## The theorems -/

/-- The operations on words have other names in the source that the typed environment checks: this renaming is allowed. -/
def wordsB (s : RCBDriver.Source) : Bool := match s.own? with
  | some o => Middle.Word.wordB s.words o
  | none => true

/-- **The computed premises**, at the fuels `fs` of the typed environment. -/
def primHolds (fs : List Nat) (s : RCBDriver.Source) : Bool := wordsB s && srcChecksB fs s.toUserSource

section
variable {s : RCBDriver.Source} {fs : List Nat}

/-- **From the kernel term to the text**, for a program without replacements and without words. `p` is the user's program and `p'` the prepared one, which
is compiled. If `p'` evaluates to `m`, then the user's term is `m` by definition and no other number, and the text is that of a module that is correct for
`m`. -/
theorem compile_correct_prims (o : PrimText s) (hcfg : s.user.cfg = cfgK) (h : primHolds fs s = true) :
    ∃ p p' : FrontProg, (p.P = s.user.P ∧ p.view = s.user.view ∧ p.cfg = s.user.cfg ∧ p.lps = List.nil ∧ p.e = s.user.e ∧ FrontHyp p) ∧
      (p'.P = s.src.P ∧ p'.view = s.src.view ∧ p'.cfg = s.user.cfg ∧ p'.e = s.main ∧ Ready p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → EqNum p n) ∧
          ∀ m, LeanMN.Eval p' m → (EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧ TextOK o.link o.prog o.text m := by
  simp only [primHolds, Bool.and_eq_true] at h
  exact kernel_correct (u := s.toUserSource) hcfg h.2 o.emitted

/-- **The same with replacements.** `e₀` is the user's term, and functions `f` in it are replaced by `g` where a theorem says `@f = @g`: the functions on
the primitive types are. The equation `e₀ = m` has a proof in the typed environment of the user's program; if `e₀` is by definition a number `n`, then
`n = m` has a proof there, so `n = m` or the axioms of the program contradict each other. -/
theorem compile_correct_prims_replaced (o : PrimText s) {e₀ pf : Lean.Expr} (hr : s.repl = some (e₀, pf)) (hcfg : s.user.cfg = cfgK)
    (h : primHolds fs s = true) :
    ∃ p p' : FrontProg, (p.P = s.user.P ∧ p.view = s.user.view ∧ p.cfg = s.user.cfg ∧ p.lps = List.nil ∧ p.e = s.user.e ∧ FrontHyp p) ∧
      (p'.P = s.src.P ∧ p'.view = s.src.view ∧ p'.cfg = s.user.cfg ∧ p'.e = s.main ∧ Ready p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ ReplOK p t₀ ∧
          ∀ m, LeanMN.Eval p' m →
            (EqProvable p t₀ m ∧ (∀ n, IsNum p t₀ n → LitsProvable p n m) ∧ EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
              TextOK o.link o.prog o.text m := by
  simp only [primHolds, Bool.and_eq_true] at h
  exact kernel_correct_replaced (u := s.toUserSource) hr hcfg h.2 o.emitted

/-- `compile_correct_prims` for a program with words, about the user's own program `w`, in which the operations on words have their names. -/
theorem compile_correct_prims_words (o : PrimText s) {w : FrontSrc} (hw : s.own? = some w) (ho : OwnOK s) (hcfg : w.cfg = cfgK)
    (h : primHolds fs s = true) :
    ∃ (p p' : FrontProg) (B : Binds p.ζ), Middle.Word.TypesUser w p B ∧ FrontHyp p ∧
      (p'.P = s.src.P ∧ p'.view = s.src.view ∧ p'.cfg = s.user.cfg ∧ p'.e = s.main ∧ Ready p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → Middle.Word.IsNumeral p B n) ∧
          ∀ m, LeanMN.Eval p' m →
            (Middle.Word.IsNumeral p B m ∧ ∀ n, Middle.Word.IsNumeral p B n → n = m) ∧ TextOK o.link o.prog o.text m := by
  simp only [primHolds, wordsB, hw, Bool.and_eq_true] at h
  exact kernel_correct_words (u := s.toUserSource) (ho w hw) hcfg h.1 h.2 o.emitted

/-- **`compile_correct_prims_replaced` for a program with words**, about the user's own program `w` and the user's term, `renE … e₀` (the renaming is its
own inverse). -/
theorem compile_correct_prims_words_replaced (o : PrimText s) {w : FrontSrc} {e₀ pf : Lean.Expr} (hw : s.own? = some w) (ho : OwnOK s)
    (hr : s.repl = some (e₀, pf)) (hcfg : w.cfg = cfgK) (h : primHolds fs s = true) :
    ∃ (p p' : FrontProg) (B : Binds p.ζ), Middle.Word.TypesUser w p B ∧ FrontHyp p ∧
      (p'.P = s.src.P ∧ p'.view = s.src.view ∧ p'.cfg = s.user.cfg ∧ p'.e = s.main ∧ Ready p') ∧
        SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧
          ∃ t₀, TrM p.E B p.lps .nil List.nil (Middle.Word.renE (Middle.Word.swapOf s.words) e₀) t₀ ∧ ReplOK p t₀ ∧
            ∀ m, LeanMN.Eval p' m →
              (EqProvable p t₀ m ∧ (∀ n, IsNum p t₀ n → LitsProvable p n m) ∧
                Middle.Word.IsNumeral p B m ∧ ∀ n, Middle.Word.IsNumeral p B n → n = m) ∧ TextOK o.link o.prog o.text m := by
  simp only [primHolds, wordsB, hw, Bool.and_eq_true] at h
  have hρ := (Middle.Word.renOK_of_B h.1).1
  exact kernel_correct_words_replaced (u := s.toUserSource) (pf := pf) (ho w hw) (by rw [Middle.Word.renE_inv hρ.inv]; exact hr) hcfg h.1 h.2 o.emitted

end

/-- The theorem that applies to a source. -/
def primTheorem (s : RCBDriver.Source) : Name := match s.own?, s.repl with
  | none, none => ``compile_correct_prims
  | none, some _ => ``compile_correct_prims_replaced
  | some _, none => ``compile_correct_prims_words
  | some _, some _ => ``compile_correct_prims_words_replaced

/-! ## `validate` -/

/-- The computed premises one by one, with the detail of one that fails. -/
def checksP (s : CheckedSource) : List (String × Option String) :=
  let env : Option String := match s.env with
    | .ok _ => none
    | .error m => some m
  let box : Option String := match boxP s.src.src with
    | .ok q => bif boxChecksK q then none else some "false"
    | .error e => some e.describe
  let one (n : String) (b : Bool) : String × Option String := (n, bif b then none else some "false")
  List.cons ("envB'", env) <| List.cons (one "wordsB" (wordsB s.src)) <| List.cons (one "frontEndB" (frontEndB s.src.src)) <|
    List.cons (one "frontChecksCB" (frontChecksCB s.src.src)) <| List.cons ("boxChecksK", box) List.nil

/-- **If no check fails, the premises of the theorems hold.** -/
theorem checksP_holds {s : CheckedSource} (h : (checksP s).all (·.2.isNone) = true) : ∃ fs, primHolds fs s.src = true := by
  obtain ⟨s, hs, r⟩ := s
  simp only [checksP, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have aux : ∀ b : Bool, (bif b then none else some "false" : Option String).isNone = true → b = true := by intro b; cases b <;> simp
  rcases r with m | ⟨fs, hf⟩
  · cases h1
  · refine ⟨fs, ?_⟩
    simp only [primHolds, srcChecksB, Bool.and_eq_true]
    refine ⟨aux _ h2, ⟨⟨hf, aux _ h3⟩, aux _ h4⟩, ?_⟩
    split at h5
    · rename_i q hq
      rw [show s.toUserSource.src = s.src from rfl, hq]
      exact aux _ h5
    · cases h5

/-- **The lines of `validate`** for the closed term `e` with primitive types. The Boolean says whether the theorem applies. The typed environment, which can
take minutes, is asked only if the other checks hold for the source without axioms. `written?` is the text that the command writes: the theorem is about the
source with the axioms, so its text has to be the same. `s?` is `sourceP e`, if the caller has it. -/
def validatePrims (c : Config) (e : Lean.Expr) (written? : Option String := none) (s? : Option RCBDriver.Source := none) : MetaM (Bool × List String) := do
  let s₀ ← match s? with
    | some s => pure s
    | none => withCurrHeartbeats <| sourceP e
  let bad := failsP s₀
  unless bad.isEmpty do
    return (false, List.cons s!"The correctness theorem ({primTheorem s₀}) does not apply." (bad.map ("FAILS  " ++ ·) ++
      List.cons "not computed  envB', the check of the typed environment" List.nil))
  let s ← sourceCheckedP e c.envFuel (s? := some s₀)
  let text := primText c s.src
  let why : Option String := match text with
    | .ok _ => none
    | .error m => some m
  let same : Option String := match written?, text with
    | some t, .ok o => if o.text == t then none else some "the source with the axioms gives another text"
    | _, _ => none
  let checks := checksP s ++ List.cons ("textP gives a text", why) (if written?.isSome then List.cons ("it is the text that the command writes", same) .nil else .nil)
  let line (q : String × Option String) : String := match q.2 with
    | none => s!"holds  {q.1}"
    | some m => s!"FAILS  {q.1}: {m}"
  let good := checks.all (·.2.isNone)
  let slow := slower (← getEnv) s.src
  let axs := s.src.axioms.filter fun n => !isMessage n
  let last := if good then [
      "not computed  Eval: the prepared program has a value, a number",
      "Conclusion (TextOK): the program returns its number, of any size, and frees every other object, or an operation of the model fails: the allocator \
        refuses a request, a kernel fails, or a count reaches its bound. It assumes the contracts of the allocators and the kernels that the module names."]
    else List.nil
  return (good, List.cons (if good then s!"The correctness theorem applies ({primTheorem s.src})." else s!"The correctness theorem ({primTheorem s.src}) does not apply.")
    (checks.map line ++ (if axs.isEmpty then List.nil else
        [s!"axioms  in the program of the theorem these are axioms, which Lean's kernel alone has checked: {", ".intercalate (axs.map fun n => (RCBDriver.assumptionOf s.src.user.view n).show toString)}"]) ++
      (if s.src.replaced.isEmpty then List.nil else [s!"replaced  {", ".intercalate (s.src.replaced.map fun (f, g) => s!"{f} by {g}")}"]) ++
      -- such a program is correct, but it can be much slower: `Nat.log2` by its definition takes `n` steps
      (if slow.isEmpty then List.nil else [s!"slower  functions that keep Lean's definition, which can take many more steps:\n{"\n".intercalate slow}"]) ++
      last))

end Hydropus
