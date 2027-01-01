import Hydropus.IO.OneEq
import Hydropus.IO.TotalRepl
import Hydropus.IO.TotalEnv
import Hydropus.Entry.Total

/-!
# The theorem for calls with one proposition for each call

`entry_correct_total` asks that a standard environment has the number of each question of the driver (`Computes (EqObs …)`). Here it has one proof for the call:

* `runCall`: in Lean, `run F (F 0) rs = o` for the kit `F` of the program follows from the law of the program, for all arguments.
* `Known`: the environment proves this proposition for the **written** term `e₀`, and `e₀` is the compiled term or is equal to it by a proof (`ReplKit`, for `@[csimp]`).
* **`entry_correct_one`**, `tree_correct_env_one`: the end theorems with this premise.
* `callB`, **`entry_correct_checked`**, `tree_correct_env_checked`: the premise as a computation on a proof term `prf`. Then no premise speaks about an environment.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof
open Hydropus.IO
open Metalean (Sigs Env Head Defeq)
open NaturalModel.E4 NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3
open EraseProof.Test.NVL (nSig nBlock mN)
open EraseProof.ProgModel (trGen trGen_sound largeOf largeOf_ok)
open EraseProof.ProgModel.Gen (GEnv trAny)
open EraseProof.ProgModel.SlowW (recSel)
open EraseProof.ProgModel.SlowF (checkTypedP ctxWF_nil)
open NaturalModel.Tower.Cmp (axOK_classical)
open Middle.FrontProg.Closed (FrontSrc)
open Middle.ComposeK Middle.ComposeK.Iface5

namespace Hydropus.Entry

universe u

/-! ## In Lean -/

/-- **The proposition of a call holds in Lean** for the program `entry g`: at the responses for the arguments `vs`, the kit finds the operations and the result of `g`. -/
theorem runCall (g : List Val → Option Val) (vs : List Val) :
    Hydropus.IO.run (kit (entry g)) (kit (entry g) 0) (responses (some vs) (g vs.reverse)) = outOf (operations (some vs) (g vs.reverse)) (result (g vs.reverse)).2 := by
  rw [run_kit, call_trace]

/-- The trace of a tree has the shape of a trace. -/
theorem shape_tree : ∀ (rs : List Nat) (T : Tree) (t : Obs), Trace (fun _ _ => True) t rs (T.trace rs).1 (T.trace rs).2
  | _, .ret _, _ => by unfold Tree.trace; exact .done trivial trivial
  | .nil, .op _ _ _, _ => .wait trivial trivial
  | .cons r rs, .op _ _ k, t => .step trivial trivial (shape_tree rs (k r) (t.next r))

/-- The operations of a call have the shape of a trace. -/
theorem shape_call (a : Call) (r : Option Val) : Trace (fun _ _ => True) .start (responses a r) (operations a r) (result r).2 := by
  cases a with
  | none =>
    have h := shape_tree (acks r) (finish r) .start
    rwa [finish_trace] at h
  | some vs =>
    have h := shape_tree (responses (some vs) r) (entry fun _ => r) .start
    rwa [call_trace (fun _ => r) vs] at h

/-! ## In an environment -/

/-- **The environment proves the proposition of the run for the written term `e₀`**, and `e₀` is the compiled term `e`, or a proof in the environment says that they are equal. -/
def Known {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (e₀ e : Lean.Expr) (rs : List Nat) (ops : List (Nat × Nat)) (res : Option Nat) : Prop :=
  ProvesRun E B ηN e₀ rs ops res ∧ (e₀ = e ∨ ∃ f₀, ReplKit E B ηN e₀ e f₀)

/-- What is known about the written term is known about the compiled term. -/
theorem EqObs.repl {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} (hE : Metalean.EnvWF E) {e₀ e : Lean.Expr} {f₀ : Metalean.Expr ζ 0 0} {a : Obs}
    {j : Nat} (h : EqObs E B ηN e₀ e₀ a j) (R : ReplKit E B ηN e₀ e f₀) : EqObs E B ηN e₀ e a j := by
  obtain ⟨f, _, _, h1, -, -, hc, h2⟩ := h
  have R' : ReplKit E B ηN e₀ e f := by
    obtain ⟨h₀, f', Tr, α, p, ηQ, hf, K, hQ, hα, h3, h4, hp⟩ := R
    -- two translations of one term
    have h3' : E[.nil] ⊢ f₀ ≡ f : α := DCong.defeq₂ hE (h₀.dcong h1 (LocCong.refl _)) .nil .nil (DCong.CtxConv.refl .nil) hc.typed.1 h3
    exact ⟨h1, f', Tr, α, p, ηQ, hf, K, hQ, hα, h3'.symm.left, h4, Metalean.Defeq.defeqDF (Metalean.Quot.eqApp_congr hQ hα h3' h4) hp⟩
  exact R'.eqObs h2

theorem Known.trace {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} (S : StdEnv P E B ηN) (hP : runEqB P = true)
    {e₀ e : Lean.Expr} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} (T : Trace (fun _ _ => True) .start rs ops res) (h : Known E B ηN e₀ e rs ops res) :
    Trace (EqObs E B ηN e₀ e) .start rs ops res := by
  obtain ⟨h, h'⟩ := h
  have H := h.trace S hP T
  rcases h' with rfl | ⟨f₀, R⟩
  · exact H
  · exact H.mono (fun _ _ _ h => EqObs.repl S.wf h R) .start

/-! ## The end theorems -/

/-- **The compiled function computes what Lean proves, with one proposition for each call.** The premises on the program are computed once: `InKit`, `boxB`, the run of the
compiler, and `runEqB` (the declarations have the lemmas about `run`). For a call `a` with the result `r`: if a standard environment proves the proposition
`run F (F 0) (responses a r) = (operations a r, …)` for the kit `F` as it was written (`Known`), then the driver that passes the words of `a` gets the words of `r` from the
module and leaves no object, or an operation of the model fails. In Lean this proposition is `runCall`, by the law of the program. -/
theorem entry_correct_one {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true) {P : List ConstantInfo} (hcl : InKit P s) (hP : runEqB P = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)    {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} (S : StdEnv P E B ηN) {e₀ : Lean.Expr} {a : Call} {r : Option Val}
    (hs : SmallCall a r) (h : Known E B ηN e₀ s.e (responses a r) (operations a r) (result r).2) :
    o.Runs c (fun call => drive call (responses a r)) (KitFreed (operations a r) (result r).2) :=
  entry_correct_total.{u} hm hi hbox hcl hp ho hb S hs (h.trace S hP (shape_call a r))

/-- **The same for a program with input and output against an environment** (`tree_correct_env`). `hT`: the standard environment proves one proposition for the run of `T` against
`e`, namely `run F (F 0) rs = (ops, result)` for the kit `F` as it was written. Nothing is asked about other lists of responses. -/
theorem tree_correct_env_one {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {src : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB src = true) {P : List ConstantInfo} (hcl : InKit P src)
    (hP : runEqB P = true)
    (hp : kernelPure c.route.box src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)    {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} (S : StdEnv P E B ηN) (T : Tree) {e₀ : Lean.Expr}
    (σ : Type) (e : Hydropus.IO.Env σ) (st : σ) (hT : Known E B ηN e₀ src.e (T.play e st).responses (T.play e st).ops (some (T.play e st).result))
    (hs : SmallTrace (T.play e st).responses (T.play e st).ops (some (T.play e st).result)) :
    o.Runs c (fun call => drive call (T.play e st).responses) (KitFreed (T.play e st).ops (some (T.play e st).result)) := by
  have shape := shape_tree (T.play e st).responses T .start
  rw [T.trace_play e st] at shape
  obtain ⟨ops, res, -, H, R⟩ := kit_total.{u} hm hi hbox hcl hp ho hb (T.play e st).responses
  obtain ⟨rfl, rfl⟩ := H S e₀ _ _ (hT.trace S hP shape)
  exact R hs

/-! ## The premise as a computation -/

/-- The check of `ProvesRun` for the proof term `prf` (`k`: the fuel of the type checker). -/
def provesAt {P : List ConstantInfo} (g : GEnv P) (k : Nat) (e₀ prf : Lean.Expr) (rs : List Nat) (ops : List (Nat × Nat)) (res : Option Nat) :
    Option {η : Head g.ζ (.inductive nSig) // g.B ``Nat = some (.ind η 0) ∧ (g.E.get η).block = nBlock ∧ ProvesRun g.E g.B η e₀ rs ops res} :=
  match natHeadE? g.E g.B, trAny g.E g.B g.hwf k k .nil e₀, trAny g.E g.B g.hwf k k .nil (.const ``Hydropus.IO.Tree .nil), trAny g.E g.B g.hwf k k .nil (.const ``KitFn .nil),
    trAny g.E g.B g.hwf k k .nil prf with
  | some ⟨η, h1, h2⟩, some ⟨f, hf⟩, some ⟨T, hT⟩, some ⟨K, hK⟩, some ⟨p, _⟩ =>
    match hV : trGen g.E g.B .nil (largeOf g.E g.B) (n := 0) (lets [f]) (runProp rs ops res) with
    | none => none
    | some V =>
      match checkTypedP (recSel k) g.hwf ctxWF_nil T (.sort (.succ .zero)),
        checkTypedP (recSel k) g.hwf ctxWF_nil (.app f (natLitM η 0)) T,
        checkTypedP (recSel k) g.hwf ctxWF_nil (.app f (natLitM η 1)) (.forallE T (.forallE (mN η) (mN η))),
        checkTypedP (recSel k) g.hwf ctxWF_nil (.app f (natLitM η 2)) (.forallE T (.forallE (mN η) (.forallE (mN η) (cl T)))),
        checkTypedP (recSel k) g.hwf ctxWF_nil f K, checkTypedP (recSel k) g.hwf ctxWF_nil p V with
      | .ok ⟨t0⟩, .ok ⟨t1⟩, .ok ⟨t2⟩, .ok ⟨t3⟩, .ok ⟨t4⟩, .ok ⟨t5⟩ =>
        some ⟨η, h1, h2, f, T, K, V, p, hf, ⟨t0, t1, t2, t3⟩, hT, hK, t4, trGen_sound g.E g.B .nil (largeOf g.E g.B) (largeOf_ok g.E g.B) hV, t5⟩
      | _, _, _, _, _, _ => none
  | _, _, _, _, _ => none

/-- The check of `Known`: `pf` is the proof of `e₀ = e`, if functions are replaced. -/
def knownB {P : List ConstantInfo} (g : GEnv P) (k : Nat) (e₀ e : Lean.Expr) (pf : Option Lean.Expr) (prf : Lean.Expr) (rs : List Nat) (ops : List (Nat × Nat))
    (res : Option Nat) : Bool :=
  (provesAt g k e₀ prf rs ops res).isSome && match pf with
    | none => decide (e₀ = e)
    | some pf => (replKitAt g k e₀ e pf (.const ``Hydropus.IO.Tree .nil)).isSome

/-- **A standard environment of the declarations knows the call**, as a computation: `prf` is a proof term for `run F (F 0) rs = o`, where `F` is the written term `e₀`. -/
def callB (k : Nat) (ns : List Name) (v : EnvView) (s : FrontSrc) (e₀ : Lean.Expr) (pf : Option Lean.Expr) (prf : Lean.Expr) (rs : List Nat) (ops : List (Nat × Nat))
    (res : Option Nat) : Bool :=
  match buildEnvL k (classP v ns).length (classP v ns) with
  | .error _ => false
  | .ok g => (pre? g.E).isSome && eqB g.E g.B && opsChk (opsKB k) g && knownB g k e₀ s.e pf prf rs ops res

theorem callB_snd {k : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} {e₀ : Lean.Expr} {pf : Option Lean.Expr} {prf : Lean.Expr} {rs : List Nat}
    {ops : List (Nat × Nat)} {res : Option Nat} (h : callB k ns v s e₀ pf prf rs ops res = true) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)), StdEnv (classP v ns) E B ηN ∧ Known E B ηN e₀ s.e rs ops res := by
  unfold callB at h
  split at h
  · cases h
  rename_i g _
  simp only [Bool.and_eq_true, knownB] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨p, -⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨⟨η, q1, q2, q3⟩, -⟩ := Option.isSome_iff_exists.1 h4
  refine ⟨g.ζ, g.E, g.B, η, ⟨g.henv, g.hwf, eqOK_of_B h2, axOK_classical.of_forall p.1 p.2, q1, q2, opsChk_snd (fun h => opsK_of_B g h) h3⟩, q3, ?_⟩
  split at h5
  · exact .inl (of_decide_eq_true h5)
  · obtain ⟨⟨⟨η', f₀⟩, r1, -, r3⟩, -⟩ := Option.isSome_iff_exists.1 h5
    have e := q1.symm.trans r1
    simp only [Option.some.injEq, MBinding.ind.injEq, heq_eq_eq, true_and, and_true] at e
    exact .inr ⟨f₀, e ▸ r3⟩

/-- **All premises on the program and on the call are computed.** `e₀` is the term as it was written, `pf` the proof that the compiler made for the replaced functions, and `prf`
a proof term of Lean for the proposition of the call. The proof term has to pass the checker of the model, and numerals above `litMax` are refused there; `entry_correct_one` has
no such bound. -/
theorem entry_correct_checked {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inKit k ns v s = true) (hP : runEqB (classP v ns) = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)    {e₀ prf : Lean.Expr} {pf : Option Lean.Expr} {a : Call} {r : Option Val} (hs : SmallCall a r)
    (h : callB k ns v s e₀ pf prf (responses a r) (operations a r) (result r).2 = true) :
    o.Runs c (fun call => drive call (responses a r)) (KitFreed (operations a r) (result r).2) := by
  obtain ⟨ζ, E, B, ηN, S, h⟩ := callB_snd h
  exact entry_correct_one.{u} hm hi hbox (inKit_in hcl) hP hp ho hb S hs h

/-- **The same for the run of a program with input and output against an environment.** -/
theorem tree_correct_env_checked {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {src : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB src = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inKit k ns v src = true)
    (hP : runEqB (classP v ns) = true)
    (hp : kernelPure c.route.box src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)    (T : Tree) {e₀ prf : Lean.Expr} {pf : Option Lean.Expr} (σ : Type) (e : Hydropus.IO.Env σ) (st : σ)
    (hT : callB k ns v src e₀ pf prf (T.play e st).responses (T.play e st).ops (some (T.play e st).result) = true)
    (hs : SmallTrace (T.play e st).responses (T.play e st).ops (some (T.play e st).result)) :
    o.Runs c (fun call => drive call (T.play e st).responses) (KitFreed (T.play e st).ops (some (T.play e st).result)) := by
  obtain ⟨ζ, E, B, ηN, S, h⟩ := callB_snd hT
  exact tree_correct_env_one.{u} hm hi hbox (inKit_in hcl) hP hp ho hb S T σ e st h hs

end Hydropus.Entry
