import Hydropus.AccModel
import Hydropus.IO.TotalRepl
import NaturalModel.Er.Gen.KernelData

/-!
# The view of the model in which `Acc` is a definition

The theorems of the class (`compile_correct_total_box_std`, `compile_correct_total_rn`, `kit_total`) hold for every view `v` from which the
declarations of the model are taken. `accView v` is `v` with the definitions of `AccModel.lean` for `Acc`, `Acc.intro` and `Acc.rec`, at the
names and with the types of Lean. So a program that mentions `Acc` can have a typed environment, and no theorem changes.

It also replaces the proof of `funext`: Lean's proof is not typed in the model, where `Quot` is in `Sort (max 1 u)`; `funextM` is another
proof of the same statement. A declaration is replaced only if its name, its level parameters and its type are those of Lean.

**What a reader has to believe (`AccReading`).** The conclusion of an end theorem at `accView v` speaks of the environments of the declarations of
`accView v`, in which `Acc r x` is the definition `AccM r x`. That the number of the source term in these environments is its number in
Lean's own environment, with the inductive `Acc`, is not a theorem here. `accM_iff : AccM r x ↔ Acc r x` and the types of `introM` and `recM` are
theorems of Lean, about Lean's `Acc`; they are the reason to believe it, not a proof that connects the two environments. What is known: a
declaration that needs the reduction rule of `Acc.rec` is not typed with `AccM`, and then the class refuses the program.
-/

set_option autoImplicit false

namespace Hydropus

open Lean Erasure NaturalModel.E4.Gen.KernelRun

/-- The names of `AccModel.lean`, as those of Lean. -/
def accNames : Name → Name
  | ``AccM => ``Acc
  | ``AccM.introM => ``Acc.intro
  | ``AccM.recM => ``Acc.rec
  | ``funextM => ``funext
  | n => n

/-- The term with the names of Lean. -/
def accRename (e : Lean.Expr) : Lean.Expr := e.replace fun
  | .const c us => some (.const (accNames c) us)
  | _ => none

/-- The term with the lemmas unfolded that Lean made for the proofs in a definition of `AccModel.lean` (`recM._proof_1`). -/
partial def accInline (env : Environment) (e : Lean.Expr) : Lean.Expr := e.replace fun
  | .const c us =>
    if (`Hydropus).isPrefixOf c && accNames c == c then
      (env.find? c).bind fun ci => (ci.value? (allowOpaque := true)).map fun b =>
        accInline env (b.instantiateLevelParams ci.levelParams us)
    else none
  | _ => none

/-- The declarations of `AccModel.lean` as a literal, with the names of Lean. The type of each is checked to be that of Lean's constant,
and no constant of `AccModel.lean` is left. -/
elab "acc_decls%" : term => do
  let mut out : List ConstantInfo := .nil
  for n in [``AccM, ``AccM.introM, ``AccM.recM, ``funextM] do
    let ci ← getConstInfo n
    let c₀ ← getConstInfo (accNames n)
    let ps := c₀.levelParams
    let us := ps.map Level.param
    let ty := accRename (ci.type.instantiateLevelParams ci.levelParams us)
    unless ← Meta.isDefEq ty c₀.type do throwError "{n}: another type than {c₀.name}"
    let val := accRename (accInline (← getEnv) ((ci.value! (allowOpaque := true)).instantiateLevelParams ci.levelParams us)).headBeta
    if let some c := val.getUsedConstants.find? (`Hydropus).isPrefixOf then throwError "{n}: the constant {c} is left"
    out := (if ci matches .thmInfo _ then
        .thmInfo { name := c₀.name, levelParams := ps, type := c₀.type, value := val, all := [c₀.name] }
      else
        .defnInfo { name := c₀.name, levelParams := ps, type := c₀.type, value := val, hints := .abbrev, safety := .safe, all := [c₀.name] }) :: out
  return toExpr out

/-- `Acc`, `Acc.intro` and `Acc.rec` as definitions, and `funext` with the proof `funextM`. -/
def accDecls : List ConstantInfo := acc_decls%

/-- The declaration for `ci`: that of `accDecls` with the same name, level parameters and type, or `ci`. -/
def accDecl (ci : ConstantInfo) : ConstantInfo :=
  (accDecls.find? fun d => d.name == ci.name && d.levelParams == ci.levelParams && d.type == ci.type).getD ci

/-- **The view in which `Acc` is a definition.** A view without `Acc` and `funext` stays as it is. -/
def accView (v : EnvView) : EnvView := { v with find? := fun n => (v.find? n).map accDecl }

/-- Every declaration with another name stays. -/
theorem accDecl_eq {ci : ConstantInfo} (h : ci.name ∉ accDecls.map (·.name)) : accDecl ci = ci := by
  have : accDecls.find? (fun d => d.name == ci.name && d.levelParams == ci.levelParams && d.type == ci.type) = none := by
    rw [List.find?_eq_none]
    intro d hd he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact h (List.mem_map.2 ⟨d, hd, he.1.1⟩)
  rw [accDecl, this, Option.getD_none]

end Hydropus
