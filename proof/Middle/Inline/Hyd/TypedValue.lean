import Middle.Inline.Hyd.HasValue
import Middle.Inline.Hyd.PrepSource
import Middle.ComposeK.Iface15.EvalRunMN
import LcnfProof.ProgModel.SrcEvalConv

/-!
# The value of a program in the typed environment of the theorem

The theorems of both fronts have the premise that the source has a value. The semantics unfolds a function with a compiled body where the call is convertible to the body in the typed
environment (`SrcConv`). The check of the program makes this environment, so the premise can be computed after it: the evaluators `evalMA` and `evalRC` are sound for every oracle
that is sound for `SrcConv`.

* `convOracle`: such an oracle, a decision of the conversion of two terms by the checker that makes the typed environment, with a bound on the work.
* `termValue`: the value for the front `.compiler`, with `srcEval_of_termValue`.
* `preparedValue`: the value for the kernel front. `Hydropus/IO/FrontPrep.lean` proves that the prepared program has it.

`hasValue?` asks the same oracle (`Calls.typed`). It runs first, for the evaluators take exponential time where a rule is missing.
-/

open Lean Erasure EraseProof EraseProof.ProgModel EraseProof.ProgModel.Gen
open Middle.FrontProg.Closed (FrontSrc)
open Middle.ComposeK.Iface15 (evalMA litOf)
open NaturalModel.AdeqUni.Eval (IsNatVal)

namespace Middle.Inline.Hyd

section
open Metalean EraseProof.ProgModel EraseProof.ProgModel.SlowF EraseProof.MachineEnv.Lazy
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (hE : Metalean.EnvWF E)

/-- The translation of a closed term by the checker `R`, with its constants looked up once, and with the heads of `tab`, the table of `R`. -/
def closedTerm (tab : SlowC.Look E) (R : SlowF.Rec E 0) (f : Nat) (e : Lean.Expr) :
    Option {t : Metalean.Expr ζ 0 0 // TrM E B List.nil .nil List.nil e t} :=
  match tabled B tab.canon e.getUsedConstants with
  | ⟨_, h⟩ => h ▸ trR (lps := List.nil) R hE f .nil ctxWF_nil List.nil e

/-- **`SrcConv` for two closed terms, decided** by the checker `R`. The statement and its proof are those of `EraseProof.ProgModel.Gen.convCheck`, with another checker. -/
def convAt (tab : SlowC.Look E) (R : SlowF.Rec E 0) (f : Nat) (a b : Lean.Expr) : Option (PLift (SrcConv E B List.nil a b)) :=
  match closedTerm E B hE tab R f a, closedTerm E B hE tab R f b with
  | some ⟨t₀, h₀⟩, some ⟨t₁, h₁⟩ =>
    match R.infer hE ctxWF_nil t₀, R.infer hE ctxWF_nil t₁ with
    | .ok ⟨T₀, ht₀⟩, .ok ⟨_, ht₁⟩ =>
      match R.isDefEqTyped hE ctxWF_nil T₀ t₀ t₁ ht₀ ⟨_, ht₁⟩ with
      | .ok ⟨hd⟩ => some ⟨fun {t T} htr ht =>
          have d₁ : E[.nil] ⊢ t ≡ t₀ : T := SimCases.trM_defeq hE htr h₀ ht ht₀
          have d₂ : E[.nil] ⊢ t₀ ≡ t₁ : T := Defeq.retype hE ctxWF_nil hd d₁.right
          ⟨t₁, h₁, d₁.trans d₂⟩⟩
      | .error _ => none
    | _, _ => none
  | _, _ => none

/-- The largest literal in a call: the typed terms have unary numerals, and the translation checks each of their parts. -/
def convLits : Nat := 50

/-- The checkers for a call, one after the other, each with a bound on its work. The first one, that of the driver with a small bound, accepts most calls, with a third of the work of the
second. The second one types the arguments. At a function that computes by many unfoldings of its equation it accepts a call in less than a second, where that of the driver with the large
bound needs more than half a minute to say no. It is asked only if the literals of the body are `small`: at a large one it overflows the stack, with any bound on its work. -/
def convCheckers (tab : SlowC.Look E) (small : Bool) : List (SlowF.Rec E 0 × Nat) :=
  let driver (f : Nat) : SlowF.Rec E 0 × Nat := (chkA { SlowC.Fast.none with look := tab } f, f)
  List.cons (driver 30) ((if small then [(SlowW.recKL 300, 300)] else []) ++ [driver 300])

/-- **The oracle for calls of recursive functions**: the call is convertible to the body in the environment `E`. The table `tab` of the declarations is an argument, so that it is
made once for all the calls. -/
def convOracle (tab : SlowC.Look E) (σ : EvalEnv) : Name → List Level → List Lean.Expr → Bool := fun c us vs =>
  match LcnfProof.Keq.recHead? σ c with
  | some (ci, pre) => vs.all (litBoundE · ≤ convLits) && (convCheckers E tab (litBoundE pre ≤ convLits)).any fun (R, f) =>
      (convAt E B hE tab R f (mkAppN (.const c us) vs.toArray) (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray)).isSome
  | none => false

theorem convOracle_sound {tab : SlowC.Look E} (σ : EvalEnv) : CRecC σ (convOracle E B hE tab σ) (SrcConv E B List.nil) := by
  intro c us ci pre vs hh h
  unfold convOracle at h
  rw [hh] at h
  obtain ⟨-, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨⟨R, f⟩, -, h⟩ := List.any_eq_true.1 h
  obtain ⟨⟨h⟩, -⟩ := Option.isSome_iff_exists.1 h
  exact h

end

/-- The oracle for a source with the typed environment `a`. -/
def termOracle {s : FrontSrc} (a : Middle.AllProg.AdeqOKB s) (tab : SlowC.Look a.1.E := .ofEnv a.1.E) : Name → List Level → List Lean.Expr → Bool :=
  convOracle a.1.E a.1.B a.2.2.2.2.2.hwf tab (evalEnvOf s.view s.cfg s.P)

/-- **The value of the main term in unary arithmetic**, if each call of a recursive function is convertible to its body in the typed environment `a`. -/
def termValue {s : FrontSrc} (a : Middle.AllProg.AdeqOKB s) (fuel : Nat) : Option Nat :=
  (evalRC (evalEnvOf s.view s.cfg s.P) (termOracle a) fuel s.e).bind NestFront.natOf?

/-- **Whatever number `termValue` gives, the premise of the theorems of the front `.compiler` holds for it.** -/
theorem srcEval_of_termValue {s : FrontSrc} {a : Middle.AllProg.AdeqOKB s} {fuel n : Nat} (h : termValue a fuel = some n) :
    ∃ v, SrcEval (evalEnvOf s.view s.cfg s.P) (SrcConv a.1.E a.1.B List.nil) s.e v ∧ IsNatVal v n := by
  obtain ⟨v, hv, hn⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨v, evalRC_sound _ _ _ (convOracle_sound _ _ _ _) fuel _ _ hv, NestFront.natOf?_sound hn⟩

/-- The oracle for the prepared program of `u`, in the typed environment `r` of the user's program. The two programs have the same functions, and the environment of the prepared one
agrees with `r`. -/
def preparedOracle {u : Prep.UserSource} (r : Prep.Prepared u.user u.new u.main) (tab : SlowC.Look r.1.1.E := .ofEnv r.1.1.E) :
    Name → List Level → List Lean.Expr → Bool :=
  convOracle r.1.1.E r.1.1.B r.1.2.2.2.2.2.2.hwf tab (evalEnvOf u.src.view u.src.cfg u.src.P)

/-- **The value of the prepared program**, if each call of a recursive function is convertible to its body in the typed environment `r`. -/
def preparedValue {u : Prep.UserSource} (r : Prep.Prepared u.user u.new u.main) (fuel : Nat) : Option Nat :=
  (evalMA (evalEnvOf u.src.view u.src.cfg u.src.P) (preparedOracle r) fuel u.main).bind litOf

/-- `preparedValue` in the typed environment that the check makes. -/
def sourceValue (envFuel : Option Nat) (u : Prep.UserSource) (fuel : Nat) : Option Nat := match sourceEnv envFuel u with
  | .ok r => preparedValue r fuel
  | .error _ => none

/-- The environment of the check is that of `Prep.prepD`, also for a program with replacements. -/
theorem prepD_of_sourceEnv {envFuel : Option Nat} {u : Prep.UserSource} {r : Prep.Prepared u.user u.new u.main} (h : sourceEnv envFuel u = .ok r) :
    Prep.prepD (envFuels envFuel) EraseProof.MachineEnv.Lazy.driverParams u.user u.new u.main = .ok r := by
  unfold sourceEnv at h
  split at h
  · exact h
  · unfold Prep.replD at h
    repeat' split at h
    all_goals cases h
    assumption

end Middle.Inline.Hyd
