import Hydropus.IO.CodeWordParts
import NaturalModel.Er.Gen.MachProgPair

/-!
# An input of any length, one call for each word: the statement

The main term is a typed selector: `main 0 : S` is a state, `main 1 : S → Nat → S` takes a word, and `main 2 : S → Nat` reads the result. The driver is
`runObs` at the observation `foldObs ws`: it applies `main 1` to the state and to each word in turn, and does not look into a state. The state is an object of the
program, so the input has any length and each word is below `2^63`.

* `inClassFold`: the computed premise on the source, made once and not for each input.
* `RunsAtFold`: the source computes the function `g` on lists of words.
* `FoldCode`: **the statement**, `code_of_runs_word` for this interface. It is a definition and not a theorem: this file does not prove it.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Metalean (EnvWF Env Sigs Defeq Head)
open EraseProof.ProgModel.Gen
open EraseProof.Test.NVL (nSig nBlock mN mN_typed)
open NaturalModel.E4 NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach

namespace Hydropus.IO.Fold

universe u

/-! ## The observations -/

def startO : Obs := .app .main (.num 0)
def stepO (s : Obs) (w : ℕ) : Obs := .app (.app (.app .main (.num 1)) s) (.num w)
def readO (s : Obs) : Obs := .app (.app .main (.num 2)) s

/-- `main 2` at the state after the words `ws`. -/
def foldObs (ws : List ℕ) : Obs := readO (ws.foldl stepO startO)

/-! ## The computed premises -/

/-- `A → C` for closed types. -/
abbrev arrM {ζ : Sigs} (A C : Metalean.Expr ζ 0 0) : Metalean.Expr ζ 0 0 := .forallE A C.wk
/-- `S → Nat → S`. -/
abbrev stepTy {ζ : Sigs} (ηN : Head ζ (.inductive nSig)) (S : Metalean.Expr ζ 0 0) : Metalean.Expr ζ 0 0 := arrM S (arrM (mN ηN) S)
/-- `S → Nat`. -/
abbrev readTy {ζ : Sigs} (ηN : Head ζ (.inductive nSig)) (S : Metalean.Expr ζ 0 0) : Metalean.Expr ζ 0 0 := arrM S (mN ηN)

/-- The types of the three parts of the selector `t`, for a state type `S : Type`. -/
def FoldTyped {ζ : Sigs} (E : Env ζ) (ηN : Head ζ (.inductive nSig)) (t S : Metalean.Expr ζ 0 0) : Prop :=
  Defeq E .nil S S (.sort (.succ .zero)) ∧ Defeq E .nil (.app t (natLitM ηN 0)) (.app t (natLitM ηN 0)) S ∧
    Defeq E .nil (.app t (natLitM ηN 1)) (.app t (natLitM ηN 1)) (stepTy ηN S) ∧
    Defeq E .nil (.app t (natLitM ηN 2)) (.app t (natLitM ηN 2)) (readTy ηN S)

/-- The main term `e` and the state type `s`, translated and typed. -/
def foldTermAt {P : List ConstantInfo} (g : GEnv P) (k : ℕ) (e s : Lean.Expr) :
    Option {p : Head g.ζ (.inductive nSig) × Metalean.Expr g.ζ 0 0 × Metalean.Expr g.ζ 0 0 // g.B ``Nat = some (.ind p.1 0) ∧
      (g.E.get p.1).block = nBlock ∧ TrM g.E g.B .nil .nil .nil e p.2.1 ∧ FoldTyped g.E p.1 p.2.1 p.2.2} :=
  match natHeadE? g.E g.B, trAny g.E g.B g.hwf k k .nil e, trAny g.E g.B g.hwf k k .nil s with
  | some ⟨η, h1, h2⟩, some ⟨t, ht⟩, some ⟨S, _⟩ =>
    let chk := EraseProof.ProgModel.SlowF.checkTypedP (EraseProof.ProgModel.SlowW.recSel k) g.hwf EraseProof.ProgModel.SlowF.ctxWF_nil
    match chk S (.sort (.succ .zero)), chk (.app t (natLitM η 0)) S, chk (.app t (natLitM η 1)) (stepTy η S),
        chk (.app t (natLitM η 2)) (readTy η S) with
    | .ok ⟨a⟩, .ok ⟨b⟩, .ok ⟨c⟩, .ok ⟨d⟩ => some ⟨(η, t, S), h1, h2, ht, a, b, c, d⟩
    | _, _, _, _ => none
  | _, _, _ => none

/-- `acceptPairM` for a fold: only the check of the main term is another one. -/
def acceptFoldM (chk : ∀ {P : List ConstantInfo}, GEnv P → Bool) (k : ℕ) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig)
    (e s : Lean.Expr) : Except String (GlobalDeclarations × LBTerm) :=
  match buildEnvQ k P.length P with
  | .error m => .error s!"environment: {m}"
  | .ok g => match pre? g.E with
    | none => .error "axioms"
    | some _ => if eqB g.E g.B then if Mach.natCtorsB P then if (g.B ``Nat.add).isSome then if chk g then
        match foldTermAt g k e s with
        | none => .error "main term"
        | some _ => match acceptRunM (youngB g.B) P view cfg e with
          | .error m => .error s!"erased program: {m}"
          | .ok o => .ok o.1
      else .error "kernel operations" else .error "Nat.add" else .error "constructors of Nat" else .error "Eq"

/-- `inClassFun` for a fold with the state type `S`. -/
def inClassFold (k : ℕ) (ns : List Name) (v : EnvView) (s : FrontSrc) (S : Lean.Expr) : Bool :=
  match acceptFoldM (opsChk (opsKB k)) k (classP v ns) s.view s.cfg s.e S with
  | .ok _ => true
  | .error _ => false

/-! ## The source, and the statement -/

/-- **The main term `e` computes the function `g` on lists of words below `2^63`**, one word at a time. -/
structure RunsAtFold (P : List ConstantInfo) (e : Lean.Expr) (g : List ℕ → ℕ) : Prop where
  check : (KleeneReal.natCtorB P ``Nat.zero 0 && KleeneReal.natCtorB P ``Nat.succ 1 && headB P e) = true
  run : ∀ ws : List ℕ, (∀ w ∈ ws, w < 2 ^ 63) → ∃ v, KleeneReal.Runs P ((foldObs ws).expr e) v ∧ KleeneReal.IsNum v (g ws)

/-- **The emitted code of a fold at an input of any length.** For every list of words the driver gets the number `g ws`: a word if it is below `2^63`, and
else a number object; and only the objects of this number are left. Or on the model an operation fails at every bound. The assumptions are those of
`code_of_runs_word`. -/
def FoldCode : Prop :=
  ∀ {κ : ℕ → Cardinal.{u}}, StrictMono κ → (∀ n, (κ n).IsInaccessible) → ∀ {c : Config} {fuel : Option Nat}
    {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output}, u.user.cfg = cfgK → checksB fuel u = true →
    ∀ {k : ℕ} {ns : List Name} {v : EnvView} {S : Lean.Expr}, inClassFold k ns v u.src S = true → kernelPure c.route.box u.src = .ok ds →
    emit c ds = .ok o → o.whole = true → ∀ {g : List ℕ → ℕ}, RunsAtFold (classP v ns) u.src.e g →
    ∀ ws : List ℕ, (∀ w ∈ ws, w < 2 ^ 63) → o.Runs c (fun call => runObs call (foldObs ws))
      fun m₀ res => NumFreed (g ws) m₀ res ∧ (g ws < 2 ^ 63 → res.2 = box (g ws))

end Hydropus.IO.Fold
