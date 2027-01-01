import Hydropus.Entry.Proved
import Hydropus.IO.ArrContract
import Hydropus.IO.ShaCorrect

/-!
# A program with a law about its runs

A **law** says in Lean what a driver finds that asks the kit `F` of a program, for every input `x`: at the responses `R x` the operations `ops x` and the result `res x`,

    ∀ x, askTrace (F 1) (F 2) (F 0) (R x) = (ops x, res x).

* `run_askTrace`: the law is, for each `x`, the equation `run F (F 0) (R x) = …` about which the theorem of the class asks the typed environment (`ProvesRun`).
* **`Proved.law_correct`**: so if the environment proves this equation at `x`, then the driver gets `ops x` and `res x` from the module that the command wrote, or an operation
  of the model fails, also with the contracts of the linked kernels.
* **`sha_correct`**: the instance for SHA-256 of a message that is read (`Hydropus/IO/ShaProg.lean`).

**What is left to believe** is one premise for each input: that the typed environment proves an equation which Lean's kernel has checked. No theorem takes a proof of Lean's kernel
to a proof in the environment. The check `callB` (`TotalOne.lean`) computes the premise for one input with small numbers, and `provesTwo` (`RunTwo.lean`) with compact numerals.
For SHA-256 the second one computes it for the empty message and for `abc`, if the declarations contain the two lemmas of its proof (22 s and 26 s in the
interpreter), and for a message of 64 bytes, two blocks (about 5 minutes). For all messages it stays a premise. The premises on the program of SHA-256
(`Proved`) are computed in about 7 s.
-/

set_option autoImplicit false

open Lean Erasure EraseProof
open Hydropus.IO hiding askTrace
open Metalean (Sigs Env Head)
open EraseProof.Test.NVL (nSig)
open NaturalModel.E4.Gen.Mach

local notation "askTrace" => Hydropus.IO.askTrace

namespace Hydropus.Entry

universe u v

/-- **The run of a kit is what a driver finds**, for every kit. `run_kit` is the case of the kit of a tree. -/
theorem run_askTrace (F : KitFn) : ∀ (rs : List Nat) (t : Tree),
    Hydropus.IO.run F t rs = outOf (askTrace (F 1) (F 2) t rs).1 (askTrace (F 1) (F 2) t rs).2
  | .nil, t => by
    have e : askTrace (F 1) (F 2) t .nil = if F 1 t 0 = 0 then (.nil, some (F 1 t 1)) else (.cons (F 1 t 0 - 1, F 1 t 1) .nil, none) := rfl
    show pick (F 1 t 0) (F 1 t 1) (outWait (F 1 t 0) (F 1 t 1)) = _
    rw [e]
    rcases F 1 t 0 with _ | k <;> rfl
  | .cons r rs, t => by
    have e : askTrace (F 1) (F 2) t (.cons r rs) = if F 1 t 0 = 0 then (.nil, some (F 1 t 1)) else
        (.cons (F 1 t 0 - 1, F 1 t 1) (askTrace (F 1) (F 2) (F 2 t r 0) rs).1, (askTrace (F 1) (F 2) (F 2 t r 0) rs).2) := rfl
    show pick (F 1 t 0) (F 1 t 1) (outStep (F 1 t 0) (F 1 t 1) (Hydropus.IO.run F (F 2 t r 0) rs)) = _
    rw [run_askTrace F rs (F 2 t r 0), e]
    rcases F 1 t 0 with _ | k <;> rfl

/-- What a driver finds has the shape of a trace. -/
theorem shape_ask (ask : Tree → Nat → Nat) (next : Tree → Nat → Nat → Tree) : ∀ (rs : List Nat) (t : Tree) (a : Obs),
    Trace (fun _ _ => True) a rs (askTrace ask next t rs).1 (askTrace ask next t rs).2
  | .nil, t, a => by
    unfold Hydropus.IO.askTrace
    split
    · exact .done trivial trivial
    · exact .wait trivial trivial
  | .cons r rs, t, a => by
    unfold Hydropus.IO.askTrace
    split
    · exact .done trivial trivial
    · exact .step trivial trivial (shape_ask ask next rs (next t r 0) (a.next r))

/-- **The theorem for a program with a law.** `p` has the computed premises on the program, for the term `p.e₀` as it was written; `F` is its value in Lean. The first part is the
equation in Lean, at every input. The second part: there is a standard environment of the declarations `p.P` such that at every input `x` at which it proves this equation, the driver
gets the operations `ops x` and the result `res x` from the module and leaves no object, or an operation of the model fails. The last conjunct is the same with the contracts of the
primitives on arrays that are linked (`ArrExt`): then a kernel that does not meet its contract is no cause of a failure. -/
theorem Proved.law_correct {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} (p : Proved c) {α : Sort v} {F : KitFn}
    {R : α → List Nat} {ops : α → List (Nat × Nat)} {res : α → Option Nat} (law : ∀ x, askTrace (F 1) (F 2) (F 0) (R x) = (ops x, res x)) :
    (∀ x, Hydropus.IO.run F (F 0) (R x) = outOf (ops x) (res x)) ∧
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)), StdEnv p.P E B ηN ∧ ∀ x, SmallTrace (R x) (ops x) (res x) →
      ProvesRun E B ηN p.e₀ (R x) (ops x) (res x) →
        p.o.Runs c (fun call => drive call (R x)) (KitFreed (ops x) (res x)) ∧
        ∃ C q, c.route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
          RunsArr c.route p.o.pure C q (fun call => drive call (R x)) (KitFreed (ops x) (res x)) := by
  refine ⟨fun x => (run_askTrace F (R x) (F 0)).trans (by rw [law x]), ?_⟩
  obtain ⟨η, S, hw⟩ := p.std
  refine ⟨_, _, _, η, S, fun x hs hr => ?_⟩
  have shape := shape_ask (F 1) (F 2) (R x) (F 0) .start
  rw [law x] at shape
  obtain ⟨ops', res', -, H, D⟩ := kit_total.{u} hm hi p.box ⟨p.g, p.j, p.k, p.q, p.cls⟩ p.lpure p.emits p.whole (R x)
  obtain ⟨h1, h2⟩ := H S p.e₀ _ _ (Known.trace S p.run shape ⟨hr, hw⟩)
  subst h1 h2
  exact ⟨D hs, (D hs).arr p.emits p.whole⟩

/-! ## SHA-256 of a message -/

namespace Sha

open AsmNat.Sha (digest)

/-- The term that the command compiles for the program `Hydropus.IO.Sha.prog`: `Hydropus.IO.Sha.progKit`, unfolded. -/
def term : Lean.Expr := .app (.const ``kit .nil) (.app (.const ``Prog.tree .nil) (.const ``Hydropus.IO.Sha.prog .nil))

/-- The responses for the message `m`: its length, its bytes, and one for each write, which is not used. -/
def responses (m : List UInt8) (ps : List Nat) : List Nat := m.length :: (m.map (·.toNat) ++ ps)

/-- The operations: the reads, and the writes of the eight words of the digest. -/
def operations (m : List UInt8) : List (Nat × Nat) := List.replicate (m.length + 1) (opGet, 0) ++ (digest m).map fun w => (opPut, w.toNat)

theorem small (m : List UInt8) (ps : List Nat) (h : m.length < 2 ^ 63) (hp : ∀ r ∈ ps, r < 2 ^ 63) : SmallTrace (responses m ps) (operations m) (some m.length) := by
  refine ⟨fun r hr => ?_, fun o ho => ?_, ?_⟩
  · simp only [responses, List.mem_cons, List.mem_append, List.mem_map] at hr
    rcases hr with rfl | ⟨b, -, rfl⟩ | hr
    · exact h
    · exact Nat.lt_trans b.toNat_lt (by decide)
    · exact hp r hr
  · simp only [operations, List.mem_append, List.mem_replicate, List.mem_map] at ho
    rcases ho with ⟨-, rfl⟩ | ⟨w, hw, rfl⟩
    · decide
    · exact ⟨show opPut + 1 < 2 ^ 63 by decide, Hydropus.IO.Sha.digest_small m w hw⟩
  · intro n hn
    cases hn
    exact h

end Sha

open AsmNat.Sha (digest) in
/-- **The module writes the SHA-256 digest of the message that it reads**, for every message `m` of fewer than `2^63` bytes, or an operation of the model fails. `p` has the computed
premises for the program. The premise that is left, for each message: the environment proves the equation of the run, which holds in Lean for every message
(`Hydropus.IO.Sha.progKit_trace`). The contract of the linked block step is in `RunsArr`. -/
theorem sha_correct {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} (p : Proved c) (he : p.e₀ = Sha.term) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)), StdEnv p.P E B ηN ∧
      ∀ (m : List UInt8) (ps : List Nat), m.length < 2 ^ 63 → ps.length = 8 → (∀ r ∈ ps, r < 2 ^ 63) →
        ProvesRun E B ηN Sha.term (Sha.responses m ps) (Sha.operations m) (some m.length) →
          ∃ C q, c.route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
            RunsArr c.route p.o.pure C q (fun call => drive call (Sha.responses m ps)) (KitFreed (Sha.operations m) (some m.length)) := by
  obtain ⟨-, ζ, E, B, η, S, H⟩ := p.law_correct hm hi (α := { x : List UInt8 × List Nat // x.2.length = 8 }) (F := Hydropus.IO.Sha.progKit)
    (R := fun x => Sha.responses x.1.1 x.1.2) (ops := fun x => Sha.operations x.1.1) (res := fun x => some x.1.1.length)
    fun x => Hydropus.IO.Sha.progKit_trace x.1.1 x.1.2 x.2
  exact ⟨ζ, E, B, η, S, fun m ps h h8 hp hr => (H ⟨(m, ps), h8⟩ (Sha.small m ps h hp) (he ▸ hr)).2⟩

end Hydropus.Entry
