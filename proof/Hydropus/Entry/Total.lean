import Hydropus.IO.Total
import Hydropus.Entry.Correct

/-!
# Programs with arguments and results of first-order types, from one check of the program

`entry_correct` (`Correct.lean`) has the premise `Computes (SrcNum p') a r`: a derivation in the evaluator of the source, for each call. Here the premise is what Lean says:

* **`entry_correct_total`**: if a standard environment of the declarations knows that the program at the arguments `a` ends with `r`, by computation or by a **proof**, then the
  module does this, or an operation of the model fails. The class is checked once, for the program, and not for each call.
* `entry_result_unique`: no two standard environments know two results for one call.

The declarations `P` are chosen by the reader: with the theorem `f a₁ … aₙ = b` among them, its proof is in the environment.
-/

open Lean Lean.Compiler.LCNF
open Hydropus.IO
open Metalean (Sigs Env Head)
open EraseProof (Binds)
open EraseProof.Test.NVL (nSig)
open Middle.FrontProg.Closed (FrontSrc)
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach

namespace Hydropus.Entry

universe u

/-- The words of a tree determine it. -/
theorem words_inj {v v' : Val} (h : v.words = v'.words) : v = v' := by
  have h1 := parse_words [v]
  have h2 := parse_words [v']
  simp only [wordsOf] at h1 h2
  rw [show v.onto [] = v'.onto [] from h, h2] at h1
  simpa using h1.symm

/-- **The operations and the end of a call determine its result.** -/
theorem result_inj {r r' : Option Val} (h : result r = result r') : r = r' := by
  cases r with
  | none => cases r' with
    | none => rfl
    | some v => simp [result] at h
  | some v => cases r' with
    | none => simp [result] at h
    | some v' =>
      simp only [result, Prod.mk.injEq, and_true] at h
      refine congrArg some (words_inj (List.map_injective_iff.2 (fun a b hab => ?_) h))
      exact (Prod.mk.inj hab).2

/-- **The compiled function computes what Lean says.** Premises on the program, all computed and checked once: the class for a kit (`InKit`), the check `boxB` of the emitted
λ□ program, and the run of the compiler. Premise on the logic: a tower of inaccessible cardinals.

For every call `a` and result `r` with fewer than `2^62` words of arguments: if some standard environment of the declarations knows that the program at `a` ends with `r`, by
computation or by a proof, then, for each heap limit and all linked allocators and kernels that meet their contracts, the driver that passes the words of the arguments gets
the words of `r` from the module and leaves no object; or an operation of the model fails at every bound. -/
theorem entry_correct_total {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true) {P : List ConstantInfo} (hcl : InKit P s)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)    {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} (S : StdEnv P E B ηN) {e₀ : Lean.Expr} {a : Call} {r : Option Val}
    (hs : SmallCall a r) (h : Computes (EqObs E B ηN e₀ s.e) a r) :
    o.Runs c (fun call => drive call (responses a r)) (KitFreed (operations a r) (result r).2) := by
  obtain ⟨ops, res, -, H, R⟩ := kit_total.{u} hm hi hbox hcl hp ho hb (responses a r)
  obtain ⟨rfl, rfl⟩ := H S e₀ _ _ h
  exact R (small_trace hs)

/-- After the result, further responses are not used. -/
theorem trace_append {N : Obs → Nat → Prop} {t : Obs} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} (h : Trace N t rs ops res) (hr : res.isSome)
    (rs' : List Nat) : Trace N t (rs ++ rs') ops res := by
  induction h with
  | done h0 h1 => exact .done h0 h1
  | wait _ _ => cases hr
  | step h0 h1 _ ih => exact .step h0 h1 (ih hr)

theorem acks_eq (r : Option Val) : ∃ n, acks r = List.replicate n 0 := by
  cases r with
  | none => exact ⟨0, rfl⟩
  | some v => exact ⟨v.words.length, by simp [acks]⟩

/-- **No two results are known for one call**, also in two environments and for two written terms. -/
theorem entry_result_unique {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true) {P : List ConstantInfo} (hcl : InKit P s)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    {ζ ζ' : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} (S : StdEnv P E B ηN) {E' : Env ζ'} {B' : Binds ζ'}
    {ηN' : Head ζ' (.inductive nSig)} (S' : StdEnv P E' B' ηN') {e₀ e₀' : Lean.Expr} {a : Call} {r r' : Option Val}
    (h : Computes (EqObs E B ηN e₀ s.e) a r) (h' : Computes (EqObs E' B' ηN' e₀' s.e) a r') : r = r' := by
  obtain ⟨n, hn⟩ := acks_eq r
  obtain ⟨n', hn'⟩ := acks_eq r'
  -- the two lists of responses have a common continuation
  have e : responses a r ++ List.replicate n' 0 = responses a r' ++ List.replicate n 0 := by
    cases a <;> simp [responses, hn, hn', Nat.add_comm]
  have hs : ∀ q : Option Val, (result q).2.isSome := fun q => by cases q <;> rfl
  obtain ⟨ops, res, -, H, -⟩ := kit_total.{u} hm hi hbox hcl hp ho hb (responses a r ++ List.replicate n' 0)
  obtain ⟨h1, h2⟩ := H S e₀ _ _ (trace_append h (hs r) _)
  obtain ⟨h3, h4⟩ := H S' e₀' _ _ (e ▸ trace_append h' (hs r') _)
  have h5 := h1.trans h3.symm
  refine result_inj (Prod.ext ?_ (h2.trans h4.symm))
  cases a with
  | none => exact h5
  | some vs => simpa [operations] using h5

/-- **The run of a call does not depend on what is known about it.** For every list of responses, also one that no known result fits, there is exactly one trace, and the
module has it (`kit_total`). -/
theorem entry_total {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true) {P : List ConstantInfo} (hcl : InKit P s)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) (vs : List Val) (rs : List Nat) :
    ∃ ops res, Trace (KitNumStd.{u} P s.e) .start ((wordsOf vs).length :: wordsOf vs ++ rs) ops res ∧
      (SmallTrace ((wordsOf vs).length :: wordsOf vs ++ rs) ops res →
        o.Runs c (fun call => drive call ((wordsOf vs).length :: wordsOf vs ++ rs)) (KitFreed ops res)) := by
  obtain ⟨ops, res, h, -, R⟩ := kit_total.{u} hm hi hbox hcl hp ho hb ((wordsOf vs).length :: wordsOf vs ++ rs)
  exact ⟨ops, res, h, R⟩

end Hydropus.Entry
