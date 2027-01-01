import Middle.Known.Defs

/-!
# The number of paths of a λpure function

`pathsC J c` counts the paths through the code `c`, where a jump continues in the body of its join point (`J`: the paths of the join points in
scope). It doubles with each `match` whose scrutinee is a `match`, since a scrutinee with several results becomes a join point.

The time of the code generator with reference counts (`emitR` of pure-veir) grows with this number and not with the size. The optional λ□
passes can raise it: a direct call of an operation gives a first-order function with more nested matches. For `Kinds.unionFindArray`
(`tests/usage/Kinds.lean`) the number goes from 82 to 4354, and the time of one run of `emitR` from 1.5 s to 35 s, although the program has half the
size. So the guard `boxOK` bounds it. This is a measure for a heuristic: no theorem reads it.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Red

mutual
/-- The number of paths of a code. -/
def pathsC (J : List (FVarId × Nat)) : Code .impure → Nat
  | .let _ k => pathsC J k
  | .jp (.mk j _ _ _ v) k => pathsC (List.cons (j, pathsC J v) J) k
  | .cases (.mk _ _ _ alts) => pathsAs J alts
  | .jmp j _ => ((J.find? fun q => q.1 == j).map (·.2)).getD 1
  | .uset _ _ _ k _ => pathsC J k
  | .sset _ _ _ _ _ k _ => pathsC J k
  | _ => 1

def pathsAs (J : List (FVarId × Nat)) : Array (Alt .impure) → Nat
  | ⟨l⟩ => pathsAl J l

def pathsAl (J : List (FVarId × Nat)) : List (Alt .impure) → Nat
  | [] => 0
  | a :: l => pathsA J a + pathsAl J l

def pathsA (J : List (FVarId × Nat)) : Alt .impure → Nat
  | .alt _ _ c _ => pathsC J c
  | .ctorAlt _ c _ => pathsC J c
  | .default c => pathsC J c
end

/-- The largest number of paths of a function of the program. -/
def maxPaths (ds : Array (Decl .impure)) : Nat := ds.foldl (fun n d => match d.value with
  | .code c => max n (pathsC List.nil c)
  | .extern _ => n) 0

end Middle.Red
