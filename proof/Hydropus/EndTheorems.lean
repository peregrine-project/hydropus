import Hydropus.Entry.Proved
import Hydropus.IO.AlgebraCorrect
import Hydropus.NumProof

/-!
# The end theorems

A user reads four theorems. Each is about the output `o` that the command returns, and says that the text of `o` is that of a module that is correct.

1. **`kernel_correct`**: the kernel front, for a program with a number as its value, a function, and a program with input and output.
2. **`compiler_correct`**: the front `.compiler`, from the code of Lean's compiler.
3. **`file_correct`**: λpure and λ□ files.
4. **`class_correct`**: for a program of the class no premise says that it has a value. A program with a number has one, and a program with input and output has one run
   for each list of responses.

In 1 to 3 one premise is open: that the program has the value in question. **`kernel_correct_run`** and **`compiler_correct_run`** have no such premise: an evaluator gives the value.
It lacks some rules and has a bound, so it does not give one for every program that has a value (`validate` says for which it does). The other theorems of `Hydropus` with these conclusions are instances:
`EndInstances.lean` has each of them as an `example`, with its statement and a proof from the four.

What a module that is correct does is in `Output.Correct` (`Correct.lean`, a number) and `Output.Runs` (`IO/Run.lean`, a driver); `ArrContract.lean` has both for linked kernels.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof
open Pipeline Pipeline.Spec
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.Inline.Hyd
open Hydropus.IO

namespace Hydropus

universe u

/-! ## 1. The kernel front -/

/-- **What is right about the output `o` for the source `u`.** `p` is the user's program, and `p'` the prepared one, which is compiled: panics, default proofs and
`@[macro_inline]` functions are unfolded. `ds` is its λpure program. -/
structure KernelRight (c : Config) (fuel : Option Nat) (u : Prep.UserSource) (ds : Array (Decl .impure)) (o : Output) (p p' : FrontProg) : Prop where
  /-- The two programs have the declarations and the terms of `u`, and the bodies that the compiler reads are equal by definition in both. -/
  programs : Programs fuel u p p'
  /-- A value of the user's program is its number by definition. -/
  own : ∀ n, LeanMN.Eval p n → Prep.EqNum p n
  /-- **A number.** If the prepared program has the value `m`, then the user's main term is `m` by definition and no other number, and the module returns `m`. -/
  value : ∀ m, LeanMN.Eval p' m → (Prep.EqNum p m ∧ ∀ n, Prep.EqNum p n → n = m) ∧ o.Correct c m
  /-- **The value can be computed**, by an evaluator with a soundness theorem in the typed environment of the check. It gives none where it lacks a rule, or at its bound `k`. -/
  computed : ∀ k m, sourceValue fuel u k = some m → LeanMN.Eval p' m
  /-- **Replaced functions** (`@[csimp]`, and unfoldings). `e₀` is the term as it was written. The environment of `p` proves that it is equal to the main term, and so to the
  value. If `e₀` is `n` by definition, then `n` is the value, or the axioms of `p` contradict each other. -/
  replaced : ∀ e₀ pf, u.repl = some (e₀, pf) → ∃ t₀, TrM p.E p.B p.lps .nil List.nil e₀ t₀ ∧ Prep.ReplOK p t₀ ∧
    ∀ m, LeanMN.Eval p' m → Prep.EqProvable p t₀ m ∧ ∀ n, Prep.IsNum p t₀ n → Prep.LitsProvable p n m
  /-- **Machine words.** If `u` is the source `s` with new names for the operations `ops`, then all this is about `s`: with the old names the environment of `p` is one of the
  declarations of `s`, and its terms are those of `s`. -/
  names : ∀ (ops : List Name) (s : FrontSrc), u.user = Middle.Word.renSrc (Middle.Word.swapOf ops) s → Middle.Word.wordB ops s = true →
    Middle.Word.TypesUser s p (fun n => p.B (Middle.Word.swapOf ops n)) ∧
      (∀ n, Middle.Word.IsNumeral p (fun n => p.B (Middle.Word.swapOf ops n)) n ↔ Prep.EqNum p n) ∧
        ∀ e t, TrM p.E p.B p.lps .nil List.nil (Middle.Word.renE (Middle.Word.swapOf ops) e) t →
          TrM p.E (fun n => p.B (Middle.Word.swapOf ops n)) p.lps .nil List.nil e t
  /-- No declaration has a reserved name. -/
  reserved : plainB u.src = true → E2E.NatW.wcheck ds = true
  /-- **A use of the compiled closure**, such as a function at a number. If the prepared program has the number `n` there, then the user's program has it by definition and no
  other, and the driver gets `n` from the module. -/
  uses : plainB u.src = true → o.whole = true → ∀ a : Obs, a.Small → ∀ n, SrcNum p' a n →
    OnlyNum p a n ∧ o.Runs c (fun call => runObs call a) (NumFreed n)
  /-- **Input and output**, also for a function with arguments of first-order types (`Entry/Correct.lean`). If the prepared program performs the operations `ops` at the responses
  `rs` and ends with `res`, then the user's program does so by definition and in no other way, and the driver gets the same from the module. The last part says which operations a
  run has performed that fails on the model. -/
  driver : plainB u.src = true → o.whole = true → ∀ rs ops res, Trace (SrcNum p') .start rs ops res → SmallTrace rs ops res →
    Trace (OnlyNum p) .start rs ops res ∧ o.Runs c (fun call => drive call rs) (KitFreed ops res) ∧
      ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ LogRuns c.route o.pure C q rs ops res

/-- What the kernel front compiles. -/
inductive KernelSource where
  /-- The user's program with its preparation. -/
  | user (u : Prep.UserSource)
  /-- A prepared program with nested inductive types, and a translation without them, with which the check compares it. -/
  | nested (s : FrontSrc) (t : Translation)

/-- The settings of the front for the program that the check reads. -/
def KernelSource.cfg : KernelSource → ErasureConfig
  | .user u => u.user.cfg
  | .nested _ t => t.src.cfg

/-- **The computed premise**: what `validate` checks (`checks_eq`, `nestedChecks_eq`). -/
def KernelSource.checksB (fuel : Option Nat) : KernelSource → Bool
  | .user u => Hydropus.checksB fuel u
  | .nested s t => nestedChecksB fuel s t

/-- The λpure program that the command makes. -/
def KernelSource.pure (b : Middle.Red.BoxOpts) : KernelSource → Except Refusal (Array (Decl .impure))
  | .user u => kernelPure b u.src
  | .nested s _ => nestedPure b s

/-- **What is right about the output.** For a program with nested types the value is that of the evaluation with the declarations of `s`; the typed environment has no such
types, so nothing is said about equality by definition. The evaluation uses the compiled bodies of recursive functions, and each is convertible to the right side of the function's
equation theorem (`BodiesOK`, which says what this leaves out). -/
def KernelSource.Right (c : Config) (fuel : Option Nat) (ds : Array (Decl .impure)) (o : Output) : KernelSource → Prop
  | .user u => ∃ p p', KernelRight c fuel u ds o p p'
  | .nested s t => ViewAgrees s.view s.P ∧ BodiesOK s ∧ ∀ n, EraseProof.Machine.SrcEvalMA (Middle.NestFront.envOf s)
      (Middle.NestFront.Takes (Middle.NestFront.envOf s).decls (Middle.NestFront.treesFn t.trees)) s.e (.lit (.natVal n)) → o.Correct c n

/-- **The theorem of the kernel front.** If the checks hold and the command writes the output `o`, then `o` is right (`KernelRight`): if the program has a value, or a run with
certain operations, then the module has it, or an operation of the model fails. -/
theorem kernel_correct {c : Config} {fuel : Option Nat} {k : KernelSource} {ds : Array (Decl .impure)} {o : Output} (hcfg : k.cfg = cfgK)
    (h : k.checksB fuel = true) (hp : k.pure c.route.box = .ok ds) (ho : emit c ds = .ok o) : k.Right c fuel ds o := by
  cases k with
  | nested s t => exact compile_correct_nested hcfg h hp ho
  | user u =>
    have h' := h
    simp only [KernelSource.checksB, Hydropus.checksB, Bool.and_eq_true] at h'
    obtain ⟨⟨-, h3⟩, h4⟩ := h'
    obtain ⟨p, p', hP, hE, V, H, Hv⟩ := front_all hcfg h hp
    have hF := hP.1.2.2.2.2.2
    refine ⟨p, p', hP, hE, fun m hm => ⟨(V m hm).1, pureVal_correct (V m hm).2 h3 h4 hp ho⟩, Hv, fun e₀ pf he => ?_, fun ops s hu hw => ?_, fun hpl => (H hpl).1,
      fun hpl hb a ha n hn => ?_, fun hpl hb rs ops res hT hs => ?_⟩
    · obtain ⟨t₀, ht, hR⟩ := hP.2.2.2.2 e₀ pf he
      exact ⟨t₀, ht, hR, fun m hm => ⟨hR.provable hF.hwf (V m hm).1.1, fun n hn => hR.unique hF.hwf hn (V m hm).1.1⟩⟩
    · obtain ⟨hρ, hc, -⟩ := Middle.Word.renOK_of_B hw
      refine ⟨Middle.Word.typesUser_of_ren hρ hc (hP.1.1.trans (by rw [hu])) (hP.1.2.2.2.2.1.trans (by rw [hu])) hF, fun n => isNumeral_iff hρ hF, fun e t ht => ?_⟩
      have := Middle.Word.trM_ren (B' := fun n => p.B (Middle.Word.swapOf ops n)) hρ (fun c => by simp only [hρ.inv]) ht
      rwa [Middle.Word.renE_inv hρ.inv] at this
    · obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
      obtain ⟨hw, H⟩ := H hpl
      obtain ⟨h1, h2⟩ := H _ _ hn
      exact ⟨h1, C, q, hq, ht, back_num (route_direct c) hk hq hl hg ha (dsBig_wcheck hw) (passes_num h2)⟩
    · obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
      obtain ⟨hw, H⟩ := H hpl
      have hz : Trace (PureNum (c.route.dsBig o.pure)) .start rs ops res := hT.mono (fun a n _ hn => passes_num (H a n hn).2) .start
      exact ⟨hT.mono (fun a n _ hn => (H a n hn).1) .start, ⟨C, q, hq, ht, back_drive (route_direct c) hk hq hl hg hs (dsBig_wcheck hw) hz⟩, C, q, hq, ht,
        log_of_trace (route_direct c) hk hq hl hg hs (dsBig_wcheck hw) hz⟩

/-- **`kernel_correct` where the program has a computed value**: no premise is left open. The user's main term is `m` by definition and no other number, and the module returns `m`.
For a program with replaced functions the main term is the one after the replacements, and `KernelRight.replaced` links it to the term as it was written. -/
theorem kernel_correct_run {c : Config} {fuel : Option Nat} {u : Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = cfgK)
    (h : Hydropus.checksB fuel u = true) (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) {k m : Nat} (hm : sourceValue fuel u k = some m) :
    ∃ p p', KernelRight c fuel u ds o p p' ∧ LeanMN.Eval p' m ∧ (Prep.EqNum p m ∧ ∀ n, Prep.EqNum p n → n = m) ∧ o.Correct c m := by
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) hcfg h hp ho
  exact ⟨p, p', H, H.computed k m hm, H.value m (H.computed k m hm)⟩

/-! ## 2. The front `.compiler` -/

section
open Metalean EraseProof.ProgModel
open Middle.LcnfSim Middle.HeadlineL
open NaturalModel.AdeqUni.Eval (IsNatVal)

/-- **What the run `P` of Lean's compiler is compared with**, with the computed hypotheses. -/
inductive CompilerSource (P : LcnfProgram) where
  /-- A source `s'` with a typed environment: the kernel term (`P.x.s`), this term with some theorems as axioms (`withoutProofs`), or with functions replaced
  (`replacedSource`). -/
  | term (s' : FrontSrc) (r : (P.withSource s').run.Hyps)
  /-- The kernel term of a program with nested inductive types, which is compared with a translation without them. -/
  | nested (r : NestedRun P.run)

/-- **What is right about the output.** If the term of the source has a value that is the number `n`, then the module is correct for `n`. For an output with its own functions
for large numbers (`o.big`) this holds for numbers of any size; else the model can fail at a number of `2^63` or more (`Output.Correct`).

For a source with a typed environment the term is also `n` by definition there (`LcnfGen.NumOf`). A program with nested types has no typed environment. There the term of its
translation is `n` by definition, in the typed environment of the translation, and each compiled body of the program is convertible to the right side of the function's equation theorem
(`BodiesOK`, which says what this leaves out).

For a source with a typed environment the second part is for replaced functions: the typed environment proves that the user's term `e₀` is equal to the term of `s'`. It uses
another typed environment of the same declarations than the first part; that a value of the term is its number there too is not proved. -/
def CompilerSource.Right (c : Config) {P : LcnfProgram} (o : Output) : CompilerSource P → Prop
  | .term s' r =>
    (∀ v n, SrcEval (evalEnvOf s'.view s'.cfg s'.P) (SrcConv r.1.a.1.E r.1.a.1.B List.nil) s'.e v → IsNatVal v n →
      LcnfGen.NumOf r.1.a.1 r.1.a.1.t n ∧ o.Correct c n) ∧
    ∀ (fuel : Option Nat) (u : Prep.UserSource) (e₀ pf : Lean.Expr), s' = replacedSource u → u.repl = some (e₀, pf) → u.user.cfg = cfgK → sourceEnvB fuel u = true →
      ∃ q : FrontProg, (q.P = u.user.P ∧ q.view = u.user.view ∧ q.cfg = u.user.cfg ∧ q.lps = List.nil ∧ q.e = u.user.e ∧ FrontHyp q) ∧
        ∃ t₀, TrM q.E q.B q.lps .nil List.nil e₀ t₀ ∧ Prep.ReplOK q t₀ ∧ ∀ n, Prep.EqNum q n → Prep.EqProvable q t₀ n
  | .nested r =>
    ViewAgrees P.x.s.view P.x.s.P ∧ BodiesOK P.x.s ∧ ∀ v n, SrcEval (Middle.NestFront.envOf P.x.s) (Middle.NestFront.Takes (Middle.NestFront.envOf P.x.s).decls r.ts) P.x.s.e v → IsNatVal v n →
      LcnfGen.NumOf r.t.a.1 r.t.a.1.t n ∧ o.Correct c n

/-- **The theorem of the front `.compiler`.** `P` is the run of Lean's compiler from which the output `o` is made, and `k` the source with which it is compared, with its
computed hypotheses. Then `o` is right (`CompilerSource.Right`).

The theorem uses the axiom `Cardinal.exists_inaccessibles`. -/
theorem compiler_correct {c : Config} {p : Compiled c} {P : LcnfProgram} (hP : p.lcnf = .ok P) (k : CompilerSource P) {o : Output}
    (ho : p.out.get = .ok o) : k.Right c o := by
  cases k with
  | nested r => exact compile_correct_compiler_nested hP r ho
  | term s' r =>
    refine ⟨?_, fun fuel u e₀ pf _ hr hcfg h => ?_⟩
    · obtain ⟨r, hr, hN, hw⟩ := r
      exact lcnf_correct r hr hN hw ((p.linked P hP).symm.trans ho)
    · obtain ⟨q, _, hq, -, -, t₀, ht, hR, -⟩ := Prep.repl_value_all hcfg (sourceEnvB_repl hr h)
      exact ⟨q, hq, t₀, ht, hR, fun n hn => hR.provable hq.2.2.2.2.2.hwf hn⟩

/-- **`compiler_correct` where the program has a computed value** (`termValue`): no premise is left open. The term of the source is `n` by definition in its typed environment, and the
module returns `n`. -/
theorem compiler_correct_run {c : Config} {p : Compiled c} {P : LcnfProgram} (hP : p.lcnf = .ok P) (s' : FrontSrc) (r : (P.withSource s').run.Hyps) {o : Output}
    (ho : p.out.get = .ok o) {k n : Nat} (hn : termValue r.1.a k = some n) :
    (∃ v, SrcEval (evalEnvOf s'.view s'.cfg s'.P) (SrcConv r.1.a.1.E r.1.a.1.B List.nil) s'.e v ∧ IsNatVal v n) ∧
      LcnfGen.NumOf r.1.a.1 r.1.a.1.t n ∧ o.Correct c n :=
  let ⟨v, hev, hv⟩ := srcEval_of_termValue hn
  ⟨⟨v, hev, hv⟩, (compiler_correct hP (.term s' r) ho).1 v n hev hv⟩

end

/-! ## 3. Files -/

/-- A program from a file: λpure, or λ□ with the options of the passes on λ□. -/
inductive ProgFile where
  | lpure (text : String)
  | lbox (text : String) (b : Middle.Red.BoxOpts := {})

/-- The λpure program that the command makes for the result `r`. -/
def ProgFile.compile (r : PureResult) : ProgFile → Except Refusal (Array (Decl .impure))
  | .lpure text => pureFile r text
  | .lbox text b => (lboxFile r text b).map (·.2)

/-- The verified reader reads the file, and `ds` is made from what it reads. -/
def ProgFile.Reads (r : PureResult) (ds : Array (Decl .impure)) : ProgFile → Prop
  | .lpure text => ∃ p, Middle.LPure.Link.readProg text = .ok p
  | .lbox text b => ∃ p, lboxFile r text b = .ok (p, ds) ∧ LBBoundary.Parse.parse text = .ok (.untyped p.1 (some p.2))

/-- **The program of the file computes the number `n`**, in the semantics of its language: `Link.Computes` for λpure, and for λ□ `LBComputes`, by the evaluation of MetaRocq. -/
def ProgFile.Computes (r : PureResult) (n : Nat) : ProgFile → Prop
  | .lpure text => ∃ p, Middle.LPure.Link.readProg text = .ok p ∧ Middle.LPure.Link.Computes p r.res n
  | .lbox text _ => ∃ p : GlobalDeclarations × LBTerm, LBBoundary.Parse.parse text = .ok (.untyped p.1 (some p.2)) ∧ LBoxEntry.LBComputes p r.lres n

/-- **The theorem for files.** If the command accepts the file and writes the output `o`, then the module returns the number that the program of the file computes. -/
theorem file_correct {c : Config} {r : PureResult} {f : ProgFile} {ds : Array (Decl .impure)} {o : Output}
    (hp : f.compile r = .ok ds) (ho : emit c ds = .ok o) : f.Reads r ds ∧ ∀ n, f.Computes r n → o.Correct c n := by
  cases f with
  | lpure text =>
    obtain ⟨p, h1, h2, hw⟩ := pureFile_ok hp
    refine ⟨⟨p, h1⟩, fun n ⟨p', h, hn⟩ => ?_⟩
    cases h1.symm.trans h
    exact emit_correct (Middle.LPure.Link.toHyd_correct h2 hn) hw ho
  | lbox text b =>
    simp only [ProgFile.compile] at hp
    rcases h : lboxFile r text b with e | ⟨p, ds'⟩
    · rw [h] at hp; cases hp
    · rw [h] at hp
      cases hp
      obtain ⟨h1, h2⟩ := lbox_file_correct h ho
      refine ⟨⟨p, h, h1⟩, fun n ⟨p', h', hn⟩ => ?_⟩
      have e := h1.symm.trans h'
      simp only [Except.ok.injEq, ASTType.untyped.injEq, Option.some.injEq] at e
      exact h2 n (by rwa [show p = p' from Prod.ext e.1 e.2])

/-! ## 4. The class -/

section
open Metalean (Sigs Env Head)
open NaturalModel.E4 NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach
open EraseProof.Machine.NV
open EraseProof.Test.NVL (nSig)
open EraseProof.ProgModel.Gen (GEnv)

/-- **The class for a program with a number**: some typed environment of the declarations `P` passes the checks. How it was found does not matter. The second form is the older
check, in one computation. -/
def InValue (P : List ConstantInfo) (s : FrontSrc) : Prop :=
  (∃ (g : GEnv P) (m k : Nat) (q : GlobalDeclarations × LBTerm), accept m k g s.view s.cfg s.e = .ok q) ∨
    ∃ (k : Nat) (q : GlobalDeclarations × LBTerm), acceptK (opsKB k) k P s.view s.cfg s.e = .ok q

theorem inValue_of_inClass {k : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : inClass k ns v s = true) : InValue (classP v ns) s := by
  unfold inClass at h
  split at h
  · rename_i q hq
    exact .inr ⟨k, q, hq⟩
  · cases h

/-- `ds` is the λpure program of `s`, with one of three checks: `boxB`; `boxRB`, where the operations that keep their Lean body have new names; or those of the kernel front. -/
inductive Compiles (c : Config) (s : FrontSrc) (ds : Array (Decl .impure)) : Prop where
  | box (hbox : boxB s = true) (hp : kernelPure c.route.box s = .ok ds)
  | renamed (hbox : boxRB s = true) (hp : kernelPureR c.route.box s = .ok ds)
  | checked (fuel : Option Nat) (u : Prep.UserSource) (hu : s = u.src) (hcfg : u.user.cfg = cfgK) (h : checksB fuel u = true)
      (hp : kernelPure c.route.box s = .ok ds)

/-- **The theorem of the class: a program of the class has a value, and the module returns it.** Every premise on the program is computed. `P` are the declarations of the theorem,
and a standard environment (`StdEnv`) is a typed environment of them whose axioms are justified and whose operations on `Nat` compute.

* **A number**: there is a number `n` that is the value of the main term in every standard environment (`KernelNatStd`), and the module is correct for `n`.
* **Input and output, and functions**: for each list of responses there is one run, with the operations `ops` and the result `res`. Every run that a standard environment knows is
  this one, by computation or by proofs of equations, also of a term `e₀` that the environment proves equal to the compiled one (`EqObs`). The driver gets it from the module. One
  equation for each run is enough to know it (`Known.trace`), and in Lean this equation follows from the law of the program (`run_kit`).

`hm` and `hi` are a tower of inaccessible cardinals. The axiom `Cardinal.exists_inaccessibles` gives one. -/
theorem class_correct {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {P : List ConstantInfo} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (ho : emit c ds = .ok o) :
    (InValue P s → Compiles c s ds → ∃ n : Nat, o.Correct c n ∧ KernelNatStd.{u} P s.e n) ∧
    (InKit P s → boxB s = true → kernelPure c.route.box s = .ok ds → o.whole = true →
      ∀ rs, ∃ ops res, Trace (KitNumStd.{u} P s.e) .start rs ops res ∧
        (∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
          ∀ e₀ ops' res', Trace (EqObs E B ηN e₀ s.e) .start rs ops' res' → ops' = ops ∧ res' = res) ∧
        (SmallTrace rs ops res → o.Runs c (fun call => drive call rs) (KitFreed ops res))) := by
  refine ⟨fun hcl hc => ?_, fun hcl hbox hp hb => kit_total hm hi hbox hcl hp ho hb⟩
  obtain ⟨q, ⟨decls, hr⟩, n, hev, hn⟩ : ∃ q : GlobalDeclarations × LBTerm, (∃ decls, runM s.view s.cfg s.e = some (decls, q.1, q.2)) ∧
      ∃ n : ℕ, EvM q.1 q.2 (AsmNat.enc n) ∧ KernelNatStd.{u} P s.e n := by
    rcases hcl with ⟨g, m, k, q, h⟩ | ⟨k, q, h⟩
    · exact ⟨q, runs_of_accept hm hi h⟩
    · exact ⟨q, runs_of_acceptAllM_std hm hi (fun g hg => opsChk_snd (fun h => opsK_of_B g h) hg) h⟩
  obtain ⟨h8, inl, h9⟩ := runM_ok hr
  have hL : frontMDOf s.view s.cfg s.e = .ok q := by simp only [frontMDOf, h8, h9]
  refine ⟨n, ?_, hn⟩
  cases hc with
  | box hbox hp => exact correct_of_box hL hev hbox hp ho
  | renamed hbox hp => exact correct_of_value hL hev hbox hp ho
  | checked fuel u hu hcfg h hp =>
    subst hu
    exact correct_of_checks hcfg h hL hev hp ho

end

end Hydropus
