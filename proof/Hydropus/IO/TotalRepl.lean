import Hydropus.IO.RunEq
import Hydropus.IO.Total

/-!
# Programs with replaced functions (`@[csimp]`), from one check of the program

A theorem `@f = @g` lets the command compile the term `e` with `g` in place of the written term `e₀` with `f`, and it makes a proof `pf` of `e₀ = e`. For programs of the type
`Nat`, `ReplOK` is about this proof. Here it is checked at the type of a kit.

* `replB`: a standard environment of the declarations has the proof `pf` of `e₀ = e`, at the type `(i : Nat) → Kit i`. This is computed.
* **`kit_total_repl`**: what this environment knows about the **written** term `e₀`, the module does, or it fails on the model.
-/

set_option autoImplicit false

namespace Hydropus.IO

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Closed
open Metalean (EnvWF Env Sigs Head Defeq)
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3 NaturalModel.E4
open EraseProof.Test.NVL (nSig nBlock mN)
open EraseProof.ProgModel.Gen (GEnv trAny eqHead?)
open EraseProof.ProgModel.SlowW (recSel)
open EraseProof.ProgModel.SlowF (checkTypedP ctxWF_nil)
open NaturalModel.Tower.Cmp (axOK_classical)
open Middle.ComposeK Middle.ComposeK.Iface5

universe u v

/-! ## The check

A proof of `@f = @g` uses `funext`, whose proof in Lean is not typed in the model. The view of the model has another proof of it (`Hydropus/AccView.lean`). -/

/-- The type of a kit, `(i : Nat) → Kit i`. -/
def kitTypeE : Lean.Expr := .forallE `i (.const ``Nat .nil) (.app (.const ``Kit .nil) (.bvar 0)) .default

/-- **The environment has the kit `e`, the written term `e₀`, and a proof of `e₀ = e`.** -/
def ReplKit {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (e₀ e : Lean.Expr) (f₀ : Metalean.Expr ζ 0 0) : Prop :=
  TrM E B .nil .nil .nil e₀ f₀ ∧ ∃ (f Tr α p : Metalean.Expr ζ 0 0) (ηQ : Head ζ (.inductive Metalean.Eq.sig)), TrM E B .nil .nil .nil e f ∧ KitTy E ηN f Tr ∧
    (E.get ηQ).block = Metalean.Eq.block ∧ E[.nil] ⊢ α : .sort (.succ .zero) ∧ E[.nil] ⊢ f₀ : α ∧ E[.nil] ⊢ f : α ∧
      E[.nil] ⊢ p : Metalean.Quot.eqApp ηQ (.succ .zero) α f₀ f

/-- The number of an observation of the written term gives that of the compiled term. -/
theorem ReplKit.eqObs {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} {e₀ e : Lean.Expr} {f₀ : Metalean.Expr ζ 0 0}
    (R : ReplKit E B ηN e₀ e f₀) {a : Obs} {j : Nat} (h : CvG E .nil List.nil (a.tm ηN f₀) (natLitM ηN j)) : EqObs E B ηN e₀ e a j := by
  obtain ⟨h₀, f, Tr, α, p, ηQ, hf, K, hQ, hα, h1, h2, hp⟩ := R
  exact .of_repl hQ h₀ hf K hα h1 h2 hp h

/-- The check of `ReplKit`, with the proof term `pf` (`k`: the fuel of the type checker). -/
def replKitAt {P : List ConstantInfo} (g : GEnv P) (k : Nat) (e₀ e pf tree : Lean.Expr) :
    Option {q : Head g.ζ (.inductive nSig) × Metalean.Expr g.ζ 0 0 // g.B ``Nat = some (.ind q.1 0) ∧ (g.E.get q.1).block = nBlock ∧
      ReplKit g.E g.B q.1 e₀ e q.2} :=
  match kitTyAt g k e tree, eqHead? g.E g.B, trAny g.E g.B g.hwf k k .nil e₀, trAny g.E g.B g.hwf k k .nil pf, trAny g.E g.B g.hwf k k .nil kitTypeE with
  | some ⟨(η, f, T), h1, h2, hf, K⟩, some ⟨ηQ, _, hQ⟩, some ⟨f₀, hf₀⟩, some ⟨p, _⟩, some ⟨α, _⟩ =>
    match checkTypedP (recSel k) g.hwf ctxWF_nil α (.sort (.succ .zero)), checkTypedP (recSel k) g.hwf ctxWF_nil f₀ α,
      checkTypedP (recSel k) g.hwf ctxWF_nil f α, checkTypedP (recSel k) g.hwf ctxWF_nil p (Metalean.Quot.eqApp ηQ (.succ .zero) α f₀ f) with
    | .ok ⟨t0⟩, .ok ⟨t1⟩, .ok ⟨t2⟩, .ok ⟨t3⟩ => some ⟨(η, f₀), h1, h2, hf₀, f, T, α, p, ηQ, hf, K, hQ, t0, t1, t2, t3⟩
    | _, _, _, _ => none
  | _, _, _, _, _ => none

/-- **A standard environment of the declarations has a proof of `e₀ = s.e`**, as a computation. -/
def replB (k : Nat) (ns : List Name) (v : EnvView) (s : FrontSrc) (e₀ pf : Lean.Expr) : Bool :=
  match buildEnvL k (classP v ns).length (classP v ns) with
  | .error _ => false
  | .ok g => (pre? g.E).isSome && eqB g.E g.B && opsChk (opsKB k) g && (replKitAt g k e₀ s.e pf (.const ``Tree .nil)).isSome

theorem replB_snd {k : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} {e₀ pf : Lean.Expr} (h : replB k ns v s e₀ pf = true) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (f₀ : Metalean.Expr ζ 0 0), StdEnv (classP v ns) E B ηN ∧ ReplKit E B ηN e₀ s.e f₀ := by
  unfold replB at h
  split at h
  · cases h
  rename_i g _
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨p, -⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨q, -⟩ := Option.isSome_iff_exists.1 h4
  exact ⟨g.ζ, g.E, g.B, q.1.1, q.1.2, ⟨g.henv, g.hwf, eqOK_of_B h2, axOK_classical.of_forall p.1 p.2, q.2.1, q.2.2.1,
    opsChk_snd (fun h => opsK_of_B g h) h3⟩, q.2.2.2⟩

/-- **A program with replaced functions does what is known about the written program.** Premises as in `kit_total`, and the check `replB` of the proof of `e₀ = s.e`.

There is a standard environment of the declarations with the written term `f₀` and a proof that the compiled term is equal to it (`ReplKit`), such that for all responses: if the
environment knows the operations and the result of `f₀`, by computation or by proofs of equations, then the driver gets them from the module, or an operation of the model fails. -/
theorem kit_total_repl {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : InKit (classP v ns) s)
    {e₀ pf : Lean.Expr} (hr : replB k ns v s e₀ pf = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (f₀ : Metalean.Expr ζ 0 0), StdEnv (classP v ns) E B ηN ∧ ReplKit E B ηN e₀ s.e f₀ ∧
      ∀ rs ops res, Trace (fun a j => CvG E .nil List.nil (a.tm ηN f₀) (natLitM ηN j)) .start rs ops res → SmallTrace rs ops res →
        o.Runs c (fun call => drive call rs) (KitFreed ops res) := by
  obtain ⟨ζ, E, B, ηN, f₀, S, R⟩ := replB_snd hr
  refine ⟨ζ, E, B, ηN, f₀, S, R, fun rs ops res h hs => ?_⟩
  obtain ⟨ops', res', -, H, H'⟩ := kit_total.{u} hm hi hbox hcl hp ho hb rs
  obtain ⟨rfl, rfl⟩ := H S e₀ _ _ (h.mono (fun _ _ _ hn => R.eqObs hn) .start)
  exact H' hs

end Hydropus.IO
