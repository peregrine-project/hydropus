import Hydropus.Entry.TotalOne
import Hydropus.Guaranteed

/-!
# The premises of the theorem for functions, computed for a program

`entry_correct_one` and `tree_correct_env_one` (`TotalOne.lean`) have premises on the program and one on each call. Here the command computes those on the program:

* `Proved c`: a program with its output and the proofs of these premises.
* **`Proved.entry_correct`**, **`Proved.tree_correct`**: what is left is the premise on the call: the environment proves what Lean proves about the **written** term.
* `prove`: the search, with a time limit. It is not trusted: the environment that it finds is a value of the type `GEnv P`, which has its proofs.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof
open Hydropus.IO
open Metalean (Sigs Env Head)
open NaturalModel.E4 NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3
open EraseProof.Test.NVL (nSig nBlock mN)
open EraseProof.ProgModel.Gen (GEnv)
open EraseProof.ProgModel.SlowC (cOff)
open NaturalModel.Tower.Cmp (axOK_classical)
open Middle.FrontProg.Closed (FrontSrc)

namespace Hydropus.Entry

universe u

/-- An environment that passes the checks of the class is standard. -/
theorem std_of_kitAt {P : List ConstantInfo} {j k : Nat} {g : GEnv P} {s : FrontSrc} {q : GlobalDeclarations × LBTerm} (h : kitAt j k g s = .ok q) :
    ∃ η : Head g.ζ (.inductive nSig), StdEnv P g.E g.B η := by
  unfold kitAt acceptKit at h
  split at h
  · cases h
  rename_i p _
  split at h
  case isFalse => cases h
  rename_i hQ
  split at h
  case isFalse => cases h
  split at h
  case isFalse => cases h
  split at h
  case isFalse => cases h
  rename_i hck
  split at h
  · cases h
  rename_i q' _
  exact ⟨q'.1.1, g.henv, g.hwf, eqOK_of_B hQ, axOK_classical.of_forall p.1 p.2, q'.2.1, q'.2.2.1, opsChk_snd (fun h => opsK_of_B g h) hck⟩

/-- **A program with all premises of `entry_correct_one` that are about the program.** `s` is the source that is compiled, and `e₀` the term as it was written. -/
structure Proved (c : Config) where
  /-- The declarations of the theorem. -/
  P : List ConstantInfo
  s : FrontSrc
  e₀ : Lean.Expr
  ds : Array (Decl .impure)
  o : Output
  /-- The typed environment that was found, and the parameters of the checks. -/
  g : GEnv P
  j : Nat
  k : Nat
  q : GlobalDeclarations × LBTerm
  box : boxB s = true
  cls : kitAt j k g s = .ok q
  run : runEqB P = true
  lpure : kernelPure c.route.box s = .ok ds
  emits : emit c ds = .ok o
  whole : o.whole = true
  /-- The compiled term is the written one, or the environment has a proof that they are equal (`@[csimp]`). -/
  written : e₀ = s.e ∨ ∃ (η : Head g.ζ (.inductive nSig)) (f₀ : Metalean.Expr g.ζ 0 0), g.B ``Nat = some (.ind η 0) ∧ ReplKit g.E g.B η e₀ s.e f₀

/-- The standard environment of the program. -/
theorem Proved.std {c : Config} (p : Proved c) :
    ∃ η : Head p.g.ζ (.inductive nSig), StdEnv p.P p.g.E p.g.B η ∧ (p.e₀ = p.s.e ∨ ∃ f₀, ReplKit p.g.E p.g.B η p.e₀ p.s.e f₀) := by
  obtain ⟨η, S⟩ := std_of_kitAt p.cls
  refine ⟨η, S, p.written.imp_right fun ⟨η', f₀, h, R⟩ => ?_⟩
  have e := S.nat.symm.trans h
  simp only [Option.some.injEq, MBinding.ind.injEq, heq_eq_eq, true_and, and_true] at e
  exact ⟨f₀, e ▸ R⟩

/-- **The compiled function computes what Lean proves about the written one.** Premise on the logic: a tower of inaccessible cardinals. There is a standard environment
of the declarations `p.P` such that for every call `a` with the result `r`: if it proves `run F (F 0) (responses a r) = (operations a r, …)` for the kit `F` as it was
written (`ProvesRun`), then the driver that passes the words of `a` gets the words of `r` from the module and leaves no object, or an operation of the model fails.
In Lean this proposition holds for all arguments, by the law of the program (`runCall`). -/
theorem Proved.entry_correct {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} (p : Proved c) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)), StdEnv p.P E B ηN ∧ ∀ (a : Call) (r : Option Val), SmallCall a r →
      ProvesRun E B ηN p.e₀ (responses a r) (operations a r) (result r).2 →
        p.o.Runs c (fun call => drive call (responses a r)) (KitFreed (operations a r) (result r).2) := by
  obtain ⟨η, S, h⟩ := p.std
  exact ⟨_, _, _, η, S, fun a r hs hr => entry_correct_one.{u} hm hi p.box ⟨p.g, p.j, p.k, p.q, p.cls⟩ p.run p.lpure p.emits p.whole S hs ⟨hr, h⟩⟩

/-- **The same for a program with input and output**: the run of the tree `T` against the environment `e` from the state `st`. -/
theorem Proved.tree_correct {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} (p : Proved c) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)), StdEnv p.P E B ηN ∧ ∀ (T : Tree) (σ : Type) (e : Hydropus.IO.Env σ) (st : σ),
      SmallTrace (T.play e st).responses (T.play e st).ops (some (T.play e st).result) →
      ProvesRun E B ηN p.e₀ (T.play e st).responses (T.play e st).ops (some (T.play e st).result) →
        p.o.Runs c (fun call => drive call (T.play e st).responses) (KitFreed (T.play e st).ops (some (T.play e st).result)) := by
  obtain ⟨η, S, h⟩ := p.std
  exact ⟨_, _, _, η, S, fun T σ e st hs hr => tree_correct_env_one.{u} hm hi p.box ⟨p.g, p.j, p.k, p.q, p.cls⟩ p.run p.lpure p.emits p.whole S T σ e st
    ⟨hr, h⟩ hs⟩

/-! ## The search -/

/-- The parameters of the checks at the environment: the operations of the kernel, and the main term. The first is a budget from `wOff`, for which `opsFuels` tries the checker
from `cOff` first. With `cOff + 3000` it would add the offset again, and the check of the block step of SHA-256, which builds each level, would get a depth of millions. -/
def kitParams : List (Nat × Nat) := .cons (EraseProof.ProgModel.SlowW.wOff + 3000, 300) (.cons (EraseProof.ProgModel.SlowW.wOff + 30000, 3000) .nil)

/-- The parameters of `stepParams` with lazy unfolding first. The proofs of a law compare sums such as `i + (i + (n + 1))` and `i + (i + succ n)`; the checker with shared
comparisons spends its whole budget on them (24 s and not 0.2 s). -/
def lawParams : List Nat := (dOff + 300) :: (cOff + 3000) :: (EraseProof.ProgModel.SlowW.wOff + 30000) :: (cOff + 30000) :: (dOff + 3000) :: .nil

/-- The names of the declarations of the theorem, in the view `v`, for the source `s` and the written term `e₀` with the proof `pf` of the replacements: what the
class reads (`namesL`), the declarations of `RunEq.lean`, and what the terms mention. `laws`: further theorems, such as the law of the program, with all that their proofs need;
they are the newest declarations. -/
def namesOf (v : EnvView) (e₀ : Lean.Expr) (pf : Option Lean.Expr) (s : FrontSrc) (laws : List Name := .nil) : List Name :=
  let more := e₀.getUsedConstants.toList ++ (pf.map (·.getUsedConstants.toList)).getD .nil ++ runDefs.map (·.1) ++ runThms.map (·.1) ++ (``Kit :: .nil) ++ laws
  let ((), (_, order)) := (((namesL 20000 v s.cfg s.e).reverse ++ more).forM (GenWalkBuildTest.visit v)).run ({}, #[])
  order.toList.reverse

/-- **The search for the premises**, the cheap ones first. `base` is the view of Lean's environment with `modelDecls`, and `pf` the proof of `e₀ = s.e`, if
functions were replaced. The declarations are those of the prepared program in the view of the model (`Reading.prepared`); the second part of the result are those that
differ from Lean's (`accReading`). An error is the first premise that fails. `laws`: theorems that the declarations have to contain beside those of the program (`namesOf`);
with a law in them the environment has a proof of it. `ks`: the parameters of the checker for the environment, in the order in which they are tried (`lawParams`). -/
def prove (c : Config) (seconds : Nat) (base : EnvView) (e₀ : Lean.Expr) (pf : Option Lean.Expr) (s : FrontSrc) (laws : List Name := .nil) (ks : List Nat := stepParams) :
    IO (Except String (Proved c × List Name)) := do
  let d ← Deadline.after seconds
  match lpure : kernelPure c.route.box s with
  | .error r => return .error (toString r)
  | .ok ds =>
  match emits : emit c ds with
  | .error r => return .error (toString r)
  | .ok o =>
  if whole : o.whole = true then
  if box : boxB s = true then
    let v := Reading.prepared.view base s
    let names := namesOf v e₀ pf s laws
    let P := classP v names
    let changed := Reading.prepared.changed base s names
    if let some m := earlyAt { names, view := v } s then return .error s!"the class: {m}"
    if run : runEqB P = true then
      match ← envUntil d P ks with
      | .error m => return .error s!"the class: environment: {m}"
      | .ok g =>
      match ← firstUntil d (fun r : Nat × Nat => kitAt r.1 r.2 g s) kitParams with
      | .error m => return .error s!"the class: {m}"
      | .ok ⟨((j, k), q), cls⟩ =>
      if same : e₀ = s.e then return .ok ({ P, s, e₀, ds, o, g, j, k, q, box, cls, run, lpure, emits, whole, written := .inl same }, changed) else
      match pf with
      | none => return .error "the preparation changed the main term"
      | some pf =>
        if (← IO.monoMsNow) > d.ms then return .error d.message
        match replKitAt g k e₀ s.e pf (.const ``Hydropus.IO.Tree .nil) with
        | some ⟨(η, f₀), h1, _, h2⟩ =>
          return .ok ({ P, s, e₀, ds, o, g, j, k, q, box, cls, run, lpure, emits, whole, written := .inr ⟨η, f₀, h1, h2⟩ }, changed)
        | none => return .error "the class: the environment does not accept the proof that the replaced functions are equal"
    else return .error "runEqB: the declarations of `Hydropus/IO/RunEq.lean` are missing (`import Hydropus.IO.RunEq`)"
  else return .error "boxB: the λ□ program is not well formed"
  else return .error s!"the module has no number functions of its own{(o.why.map (s!": {·}")).getD " (option `numbers`)"}"

end Hydropus.Entry
