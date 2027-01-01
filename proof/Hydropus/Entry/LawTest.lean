import Hydropus.Entry.CodecTest
import Hydropus.Entry.Law

/-!
# Tests of the generated proofs

`#law f` makes the theorem of `lawOf` for the program `f`, which Lean's kernel checks. One program for each way to build the type of an argument
(`TypesTest.lean`). The axioms are the ones of Lean.
-/

open Lean Meta Elab Command Hydropus.Entry

namespace Hydropus.Entry.Test

elab "#law " t:term : command => liftTermElabM <| withoutModifyingEnv do
  let f ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let f ← instantiateMVars f
  match ← programOf f with
  | .error m => throwError m
  | .ok c => match ← lawOf f c with
    | .error m => throwError "no proof: {m}"
    | .ok ns => for n in ns do
      let axs ← collectAxioms n
      unless axs.all (#[``propext, ``Quot.sound, ``Classical.choice].contains ·) do throwError "axioms: {axs}"
      logInfo m!"{(← getConstInfo n).type}"

#law (fun (n m : Nat) => n + m)
#law (fun (c : Colour) => c)
#law (fun (p : Point) => p.x)
#law (fun (p : Pos) => p)
#law (fun (t : Bin Bool) => t)
#law (fun (r : Rose) => r)
#law (fun (e : Even) => Odd.succ e)
#law (fun (a : Alias) (b : Bool) => (a, b))
#law (fun (b : Big (Fin 7) 4) => b)
#law (fun (s : (n : Nat) × Fin n) => s.1)
#law (fun (o : Option (Option Nat)) => o)
#law (List.reverse (α := List Nat))
#law (fun (s : (Nat × Unit) ⊕ Bool) => s)
#law (fun (x y : UInt8) => x + y)
#law (fun (l : List (UInt64 × Char)) => l.length)
#law (fun (b : BitVec 9) => b)
#law (fun (i : Int) => i)
#law (fun (a : Array Nat) => a.size)
#law (fun (s : String) => s)
#law (fun (e : Except String (List Int)) => e)
#law (fun (o : Option None_) => o)

/-! A library: the number of the function is on the top of the stack. -/

run_cmd liftTermElabM <| withoutModifyingEnv do
  let fs : List Lean.Expr := List.cons (mkConst ``Nat.add) (List.cons (.app (mkConst ``List.length (List.cons .zero .nil)) (mkConst ``Nat)) (List.cons (mkConst ``Nat.zero) .nil))
  match ← libraryOf fs with
  | .error m => throwError m
  | .ok (c, sigs) => match ← libraryLaws c (fs.zip sigs) with
    | .error m => throwError m
    | .ok ns => for n in ns do logInfo m!"{(← getConstInfo n).type}"

end Hydropus.Entry.Test
