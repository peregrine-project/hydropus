import LcnfProof.KlSim.Decl
import LcnfProof.Init.CloRel

/-!
# Function values (partial)

The relation `LRel` (`LcnfProof/Init/CloRel.lean`) relates a kernel `Expr` under the source
evaluation to an LCNF value at a run-time type with functions (`FTy`). The source side here is the λ□ evaluation
`LBEval`, so `LRel` does not apply to its values; `LRelE` is its counterpart on λ□ terms, by
recursion on the same `FTy`: at a data type `VRelE` (and the run-time type when one is given), at
`a ⇒ b` a closed λ□ term whose application to a value related at `a` evaluates, when it does, to a
value related at `b` to the result of LCNF's `applyVal`. As `LRel`, it is not step-indexed: `FTy`
is not recursive through a function space. The constructor types of `FTy` (functions stored in
data) are not related here (`False`).

`lrelE_fn`: the function value `.fn g []` of a declaration `g` is related at `data ⇒ data` to the
λ□ head of its calls when the calls are simulated (`CallOK`). This is the value of a top-level
function passed as an argument. A closure created by `fun`, and the code that applies a
function-typed variable, are not related.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof
open LcnfProof.Init.CloRel (FTy)
open LcnfProof.Total (RTy HasTy)

variable {T : Tab}

/-- λ□ values and LCNF values at a run-time type with functions. -/
def LRelE (T : Tab) : FTy → LBTerm → Val → Prop
  | .data none, v, w => VRelE T v w
  | .data (some t), v, w => VRelE T v w ∧ HasTy t w
  | .arr a b, f, w => closedn 0 f = true ∧ ∀ x u, LRelE T a x u →
      ∀ r, LBEval defaultFlags T.lenv (.app f x) r →
        ∃ n r', applyVal T.P n w (List.cons u List.nil) = .ok r' ∧ LRelE T b r r'
  | .ctor _ _, _, _ => False

/-- The LCNF call of a declaration with parameters is the application of its function value. -/
theorem evalLet_fn {g : Name} {d : Decl .pure} {body : Code .pure} {ρ : Env} {us : List Level}
    {args : Array (Arg .pure)} {ws : List Val} {n : Nat} {w : Val} (hc : T.P.ctor? g = none)
    (hd : T.P.decl? g = some d) (hv : d.value = .code body) (hne : d.params.isEmpty = false)
    (ha : argVals ρ args = .ok ws) (h : evalLet T.P (n + 1) ρ (.const g us args) = .ok w) :
    applyVal T.P n (.fn g List.nil) ws = .ok w := by
  simp only [evalLet, ha, hc, hd, hv, hne] at h
  exact h

/-- **The function value of a declaration.** If the calls of `g` are simulated with the λ□ head
`hd` (one argument, not a number, no typed parameter), the value `.fn g []` is related to `hd` at
`data ⇒ data`. -/
theorem lrelE_fn {hd : LBTerm} {g : Name} {b : Bool} {d : Decl .pure} {body : Code .pure}
    (hc : T.P.ctor? g = none) (hdg : T.P.decl? g = some d) (hv : d.value = .code body)
    (hne : d.params.isEmpty = false) (hcl : closedn 0 hd = true)
    (hC : CallOK T hd g b (List.cons false List.nil)) (hsa : ∀ ws, SigArgs T g ws) :
    LRelE T (.arr (.data none) (.data none)) hd (.fn g List.nil) := by
  refine ⟨hcl, fun x u hx r hr => ?_⟩
  let y : FVarId := ⟨`_klsim_arg⟩
  have hy : Env.find? (List.cons (y, u) List.nil) y = some u := by
    rw [find?_eq, afind_cons_self]
  obtain ⟨n, w, h1, h2, -, -⟩ := hC (List.cons (y, u) List.nil) List.nil #[.fvar y]
    (List.cons x List.nil) (List.cons u List.nil) r (argVals_one hy) (.cons hx .nil) rfl
    (fun i hi => by cases i <;> simp at hi) hr (hsa _)
  cases n with
  | zero => simp [evalLet] at h1
  | succ n => exact ⟨n, w, evalLet_fn hc hdg hv hne (argVals_one hy) h1, h2⟩

end LcnfProof.KlSim
