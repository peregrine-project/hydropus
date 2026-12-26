import LcnfProof.PassB.FuelMono
import LcnfProof.PassB.Compile

/-!
# Known-function calls on λpure

Pass B applies every closure with `fvar y [a]` (one argument at a time). When `y` is bound in the
same body by `let y := pap f zs` and `|zs| + |args| = arity f`, the application is a saturated
call of `f`, and `knownC` replaces `let r := fvar y args` by `let r := fap f (zs ++ args)`: no
closure is entered (the emitted function `pg_apply_1` is not called) and no argument
array is copied. A closure that captures nothing is `pap f []`; its saturated
application becomes `fap f args` in the same way.

The translation carries the known partial applications `K` (`(y, f, zs)`): a `let y := pap f zs`
adds one (unless `y` occurs in `zs`), and a binding of `x` (by `let`, a join point, a join-point
parameter, `uset`, `sset`) removes every entry that mentions `x` (`kill`). The arity is that of
the source program (`IProg.arity?`), which the translation does not change.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Known

open LcnfProof.Impure

/-- Known partial applications: `(y, f, zs)` for `let y := pap f zs`. -/
abbrev KEnv := List (FVarId × Name × Array (Arg .impure))

/-- The variable `x` occurs among the arguments. -/
def argsMention (x : FVarId) (zs : Array (Arg .impure)) : Bool :=
  zs.toList.any fun a => match a with
    | .fvar y => y == x
    | _ => false

/-- The entries that do not mention `x`. -/
def kill (x : FVarId) (K : KEnv) : KEnv :=
  K.filter fun e => e.1 != x && !argsMention x e.2.2

/-- `kill` for each variable of `ps`. -/
def killAll : List FVarId → KEnv → KEnv
  | [], K => K
  | p :: ps, K => killAll ps (kill p K)

/-- The entries after the binding `let x := v`. -/
def extendK (K : KEnv) (x : FVarId) : LetValue .impure → KEnv
  | .pap f zs _ => if argsMention x zs then kill x K else (x, f, zs) :: kill x K
  | _ => kill x K

/-- The known partial application of `y`. -/
def lookupK (K : KEnv) (y : FVarId) : Option (Name × Array (Arg .impure)) :=
  (K.find? (·.1 == y)).map (·.2)

/-- A `let` value: a saturated application of a known partial application becomes a call. -/
def knownLV (ar : Name → Option Nat) (K : KEnv) : LetValue .impure → LetValue .impure
  | .fvar y args =>
    match lookupK K y with
    | some (f, zs) =>
      if 0 < args.size && ar f == some (zs.size + args.size) then .fap f (zs ++ args)
      else .fvar y args
    | none => .fvar y args
  | v => v

mutual
/-- The translation of code. -/
def knownC (ar : Name → Option Nat) (K : KEnv) : Code .impure → Code .impure
  | .let d k => .let { d with value := knownLV ar K d.value } (knownC ar (extendK K d.fvarId d.value) k)
  | .jp (.mk x n ps t v) k =>
    .jp (.mk x n ps t (knownC ar (killAll (ps.toList.map (·.fvarId)) K) v)) (knownC ar (kill x K) k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (knownAs ar K alts))
  | .uset x i y k h => .uset x i y (knownC ar (kill x K) k) h
  | .sset x i off y ty k h => .sset x i off y ty (knownC ar (kill x K) k) h
  | c => c

def knownAs (ar : Name → Option Nat) (K : KEnv) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨knownAl ar K l⟩

def knownAl (ar : Name → Option Nat) (K : KEnv) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => knownA ar K a :: knownAl ar K l

def knownA (ar : Name → Option Nat) (K : KEnv) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (knownC ar K c) h
  | .ctorAlt i c h => .ctorAlt i (knownC ar K c) h
  | .default c => .default (knownC ar K c)
end

/-- A declaration with its body translated (no known partial application at entry). -/
def knownDecl (ar : Name → Option Nat) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (knownC ar [] b)
    | e => e }

/-- The arity of a name in the declarations (`IProg.arity?` of `progOfDecls`). -/
def arOf (ds : Array (Decl .impure)) (f : Name) : Option Nat :=
  (LcnfProof.PassB.progOfDecls ds).arity? f

/-- **The pass**: every declaration translated, with the arities of the source. -/
def knownDs (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  ds.map (knownDecl (arOf ds))

end Middle.Known
