import Hydropus.Entry.LawAll
import Hydropus.Entry.RunLaw
import Hydropus.Entry.SumProg

/-!
# Instances of the theorem for a law: the sum of the input, and SHA-256

* **`sum_all`**: `Proved.law_resp` for the program of `SumProg.lean`. Its premises on the declarations can be computed.
* `Sha.law`: SHA-256 as one equation in Lean. `Sha.O` is the specification: at the responses for a message the reads and the writes of the digest.
* **`sha_all`**: `Proved.law_resp` for SHA-256 and all messages. Its premise `shaB` says that the declarations contain `Sha.law`; no such environment has been built.
* **`sha_link`**: if the environment proves the run at a message with the digest that Lean computes, then the driver gets this digest. `sha_correct` stays as it was.

In both instances the driver part has the premise `SmallTrace rs (ops rs) (res rs)`, that the numbers of the run are below `2 ^ 63`. For SHA-256 it follows from `sha_link` and
`Sha.small`, so there the premise `ProvesRun` for the message returns.
-/

set_option autoImplicit false

open Lean Erasure EraseProof
open Hydropus.IO hiding askTrace
open Metalean (Sigs Env Head Expr)
open EraseProof.Test.NVL (nSig)
open NaturalModel.E4.Gen.Mach
open NaturalModel.Tower.Cmp (SetModelOf)

namespace Hydropus.Entry

universe u

/-! ## The small program -/

/-- The specification of the sum, with the responses as the bound variable. -/
def sumO : Lean.Expr := .app (.const ``Sum.O .nil) (.bvar 0)

/-- The declarations contain `Sum.law` for the term `e₀`, and `Sum.O` with all that it mentions is the definition of `SumProg.lean`. -/
def sumB (P : List ConstantInfo) (e₀ : Lean.Expr) : Bool :=
  lawB P e₀ ``Sum.law `x (.const ``Resp .nil) (.bvar 0) sumO .default && sameB P (declsOf% [Sum.O])

/-- **For all responses `rs`: what the driver gets from the module of the sum is the one outcome with the value of the specification `Sum.O` at `rs`.** `runEqnsB` and `sumB` are
computed. -/
theorem sum_all {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} (p : Proved c) (hR : runEqnsB p.P = true)
    (hL : sumB p.P p.e₀ = true) :
    ∃ (ηN : Head p.g.ζ (.inductive nSig)) (ops : List Nat → List (Nat × Nat)) (res : List Nat → Option Nat), StdEnv p.P p.g.E p.g.B ηN ∧
      (∀ rs, SmallTrace rs (ops rs) (res rs) → p.o.Runs c (fun call => drive call rs) (KitFreed (ops rs) (res rs))) ∧
      (∀ rs ops' res', Trace (fun _ _ => True) .start rs ops' res' → ProvesRun p.g.E p.g.B ηN p.e₀ rs ops' res' → ops' = ops rs ∧ res' = res rs) ∧
      (∀ rs, Trace (fun _ _ => True) .start rs (ops rs) (res rs)) ∧
      ∃ N : SetModelOf.{u} p.g.E, ∀ rs, ∃ a o, TrM p.g.E p.g.B .nil .nil .nil (respE rs) a ∧ TrM p.g.E p.g.B .nil .nil (lets (a :: .nil)) sumO o ∧
        ∀ ops' res', Trace (fun _ _ => True) .start rs ops' res' → (HasOutcome p.g.B N o ops' res' ↔ ops' = ops rs ∧ res' = res rs) := by
  obtain ⟨η, ops, res, S, h1, h2, h3, h4⟩ := p.law_resp hm hi hR ((Bool.and_eq_true _ _).mp hL).1
  exact ⟨η, ops, res, S, fun rs h => (h1 rs h).1, h2, h3, h4⟩

/-! ## SHA-256 -/

namespace Sha

/-- The message in the responses `x`: as many bytes as the first response says. -/
def bytes : List Nat → List UInt8
  | .nil => .nil
  | .cons n x => (x.take n).map UInt8.ofNat

/-- The responses after the message. -/
def rest : List Nat → List Nat
  | .nil => .nil
  | .cons n x => x.drop n

/-- `x` are the responses for a message, with one for each of the eight writes. -/
def Whole (x : List Nat) : Prop := x = responses (bytes x) (rest x) ∧ (rest x).length = 8

instance instDecidableWhole (x : List Nat) : Decidable (Whole x) :=
  @instDecidableAnd _ _ (instDecidableEqList x (responses (bytes x) (rest x))) (Nat.decEq (rest x).length 8)

/-- **The specification for all messages**: at the responses for a message the reads and the writes of its digest (`O_responses`). At other lists there is no message, and this
says nothing: there it is the run itself. -/
def O (x : List Nat) : Out :=
  if Whole x then outOf (operations (bytes x)) (some (bytes x).length) else Hydropus.IO.run Hydropus.IO.Sha.progKit (Hydropus.IO.Sha.progKit (nat_lit 0)) x

/-- The run at the responses for a message. -/
theorem run_responses (m : List UInt8) (ps : List Nat) (h : ps.length = 8) :
    Hydropus.IO.run Hydropus.IO.Sha.progKit (Hydropus.IO.Sha.progKit (nat_lit 0)) (responses m ps) = outOf (operations m) (some m.length) :=
  (run_askTrace Hydropus.IO.Sha.progKit _ _).trans (congrArg (fun p => outOf p.1 p.2) (Hydropus.IO.Sha.progKit_trace m ps h))

theorem run_eq (x : List Nat) : Hydropus.IO.run Hydropus.IO.Sha.progKit (Hydropus.IO.Sha.progKit (nat_lit 0)) x = O x := by
  unfold O
  by_cases h : Whole x
  · rw [ite_eq_left h]
    exact (congrArg (Hydropus.IO.run Hydropus.IO.Sha.progKit (Hydropus.IO.Sha.progKit (nat_lit 0))) h.1).trans (run_responses _ _ h.2)
  · rw [ite_eq_right h]

/-- **SHA-256 as one equation for all messages.** -/
theorem law (x : Resp) : Hydropus.IO.run (kit (Prog.tree Hydropus.IO.Sha.prog)) (kit (Prog.tree Hydropus.IO.Sha.prog) (nat_lit 0)) x = O x :=
  run_eq x

theorem bytes_responses (m : List UInt8) (ps : List Nat) : bytes (responses m ps) = m := by
  simp [bytes, responses, List.take_left', List.map_map, Function.comp_def]

theorem rest_responses (m : List UInt8) (ps : List Nat) : rest (responses m ps) = ps := by
  simp [rest, responses, List.drop_left']

/-- At the responses for a message the specification is the digest. -/
theorem O_responses (m : List UInt8) (ps : List Nat) (h : ps.length = 8) : O (responses m ps) = outOf (operations m) (some m.length) := by
  unfold O
  have w : Whole (responses m ps) := by simp only [Whole, bytes_responses, rest_responses, h, and_self]
  rw [ite_eq_left w, bytes_responses]

/-- The specification with the responses as the bound variable. -/
def specO : Lean.Expr := .app (.const ``O .nil) (.bvar 0)

end Sha

/-- `Sha.O` itself, and the definitions of this project that it mentions for a message, such as the digest. Not here: the program, which `Sha.O` mentions for lists that hold no
message, since `Entry.prove` declares its functions as they are prepared (`if` as a case on `decide`); and the definitions of Lean's library. -/
def shaRefs : List DeclRef :=
  (ownDeclsOf% [Sha.O]).filter (fun d => d.1 == ``Sha.O) ++ ownDeclsOf% [Sha.Whole, Sha.instDecidableWhole, outOf, Sha.operations, Sha.responses, Sha.bytes, Sha.rest]

/-- The declarations contain `Sha.law`, and `Sha.O` has the meaning for messages that it has above (`shaRefs`). -/
def shaB (P : List ConstantInfo) : Bool :=
  lawB P Sha.term ``Sha.law `x (.const ``Resp .nil) (.bvar 0) Sha.specO .default && sameB P shaRefs

/-- **SHA-256 for all messages**, with one premise in place of one for each message: the declarations contain the theorem `Sha.law` (`shaB`, to be computed). What the driver gets
from the module is the one outcome with the value of `Sha.O` in a set model of the environment. -/
theorem sha_all {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} (p : Proved c) (he : p.e₀ = Sha.term) (hR : runEqnsB p.P = true)
    (hL : shaB p.P = true) :
    ∃ (ηN : Head p.g.ζ (.inductive nSig)) (ops : List Nat → List (Nat × Nat)) (res : List Nat → Option Nat), StdEnv p.P p.g.E p.g.B ηN ∧
      (∀ rs, SmallTrace rs (ops rs) (res rs) →
        ∃ C q, c.route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
          RunsArr c.route p.o.pure C q (fun call => drive call rs) (KitFreed (ops rs) (res rs))) ∧
      (∀ rs ops' res', Trace (fun _ _ => True) .start rs ops' res' → ProvesRun p.g.E p.g.B ηN Sha.term rs ops' res' → ops' = ops rs ∧ res' = res rs) ∧
      (∀ rs, Trace (fun _ _ => True) .start rs (ops rs) (res rs)) ∧
      ∃ N : SetModelOf.{u} p.g.E, ∀ rs, ∃ a o, TrM p.g.E p.g.B .nil .nil .nil (respE rs) a ∧ TrM p.g.E p.g.B .nil .nil (lets (a :: .nil)) Sha.specO o ∧
        ∀ ops' res', Trace (fun _ _ => True) .start rs ops' res' → (HasOutcome p.g.B N o ops' res' ↔ ops' = ops rs ∧ res' = res rs) := by
  obtain ⟨η, ops, res, S, h1, h2, h3, h4⟩ := p.law_resp hm hi hR (he ▸ ((Bool.and_eq_true _ _).mp hL).1)
  exact ⟨η, ops, res, S, fun rs h => (h1 rs h).2, he ▸ h2, h3, h4⟩

/-- **The link to Lean's digest.** `ops` and `res` are what the driver gets (the second part of `sha_all`). If the environment proves the run at the responses for `m` with the
digest that Lean computes, then they are the reads and the writes of this digest. The premise is that of `sha_correct` for this message. -/
theorem sha_link {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} {ops : List Nat → List (Nat × Nat)} {res : List Nat → Option Nat}
    (H : ∀ rs ops' res', Trace (fun _ _ => True) .start rs ops' res' → ProvesRun E B ηN Sha.term rs ops' res' → ops' = ops rs ∧ res' = res rs)
    {m : List UInt8} {ps : List Nat} (h8 : ps.length = 8) (hr : ProvesRun E B ηN Sha.term (Sha.responses m ps) (Sha.operations m) (some m.length)) :
    ops (Sha.responses m ps) = Sha.operations m ∧ res (Sha.responses m ps) = some m.length := by
  have shape := shape_ask (Hydropus.IO.Sha.progKit 1) (Hydropus.IO.Sha.progKit 2) (Sha.responses m ps) (Hydropus.IO.Sha.progKit 0) .start
  have e : Hydropus.IO.askTrace (Hydropus.IO.Sha.progKit 1) (Hydropus.IO.Sha.progKit 2) (Hydropus.IO.Sha.progKit 0) (Sha.responses m ps) = (Sha.operations m, some m.length) :=
    Hydropus.IO.Sha.progKit_trace m ps h8
  rw [e] at shape
  obtain ⟨h1, h2⟩ := H _ _ _ shape hr
  exact ⟨h1.symm, h2.symm⟩

end Hydropus.Entry
