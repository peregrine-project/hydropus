import LcnfProof.PassBN.Compile
import PureVeir.Proof.KnotPrim
import PureVeir.Theory.Mono
import E2E.Bridge

/-!
# λpure with `Nat` builtins: from pass B's programs to the emitter's programs

Pass B with `Nat` primitives (`LcnfProof.PassB.N`) compiles a saturated
application of a realised axiom `c` to the direct call `fap c xs` of the builtin `c`, and any other
occurrence to the partial application `pap c []`; its programs (`PassB.N.progOfDecls`) have the
builtins `natPrimsB`, with λpure's meaning (a `Bool` result is the scalar `0`/`1`; pass B converts
it behind the call). PureVeir's emitter accepts a `pap` only of a declaration (`InFragment`:
`objSigB`), calls a builtin by `fap`, and its programs (`IProg.ofDeclsP`) have the builtins
`primsP` (those of `specPrims` with their λpure meaning `impurePrims`).

The translation `wrapDs` keeps the declarations and the direct calls `fap g xs`, replaces in their
code a `pap` of one of the operations `goodW` by the same partial application of a wrapper
declaration (`wrapper g`, named `wname g`), and adds the wrappers. On these operations
(`good6`, with a `Nat` result, and `boolOps`) the two builtin tables agree on numbers. The other operations of
`natOps` are excluded by the check `codeOK`: `Nat.pred`, `Nat.succ` and the fixed-width ones.
The wrapper of an operation has as many parameters as its entry in `natOps` has arguments (`war`).

Values are translated by `tv`, which renames `pap g` to `pap (rn g)`, wraps the bodies of join points
and changes nothing else. The wrapper costs fuel, so the correspondence is a refinement with existential fuel
(`wrap_sim`, from PureVeir's fuel monotonicity).
-/

namespace E2E.NatW

open Lean Lean.Compiler.LCNF

/-! ## The translation of programs -/

/-- The operations of `natOps` with a `Nat` result whose builtin the runtime
specification covers. The kernels are read from the emitter's table (`PureVeir.natKernels`). -/
def good6 : List Name :=
  [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.shiftRight, ``Nat.pow,
   ``Nat.shiftLeft, ``Nat.gcd, ``Nat.log2, ``Nat.land, ``Nat.lor, ``Nat.xor] ++
  PureVeir.natKernels.map (·.name)

/-- The number of arguments of an operation with a wrapper: the arity of its entry in `natOps`. -/
def war (g : Name) : Nat := ((AsmNat.natOps.find? fun op => op.name == g).map (·.ar)).getD 0

/-- The operations of `natOps` with a `Bool` or `Decidable` result whose builtin the runtime
specification covers: the builtin returns the scalar `0`/`1`. The three comparisons with a `Decidable`
result are those that Lean's `==`, `<` and `≤` on `Nat` use. -/
def boolOps : List Name :=
  [``Nat.beq, ``Nat.ble, ``Nat.blt, ``Nat.decEq, ``Nat.decLt, ``Nat.decLe]

/-- The operations with a wrapper. -/
def goodW : List Name := good6 ++ boolOps

/-- The wrapper declaration of a builtin. -/
def wname (g : Name) : Name := Name.append `passB.natw g

/-- The name a `pap`/`fap` refers to after the translation. -/
def rn (f : Name) : Name := if goodW.contains f then wname f else f

/-- The operations of `natOps` outside `goodW`: excluded. -/
def bad (f : Name) : Bool := (AsmNat.natOps.any fun op => op.name == f) && !goodW.contains f

/-- A `let` value with its `pap` of an operation of `goodW` redirected to the wrapper (a direct
call `fap` stays). -/
def wrapLV : LetValue .impure → LetValue .impure
  | .fap f args _ => .fap f args
  | .pap f args _ => .pap (rn f) args
  | v => v

mutual
/-- The translation of code: `wrapLV` at every `let`. -/
def wrapC : Code .impure → Code .impure
  | .let d k => .let { d with value := wrapLV d.value } (wrapC k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (wrapC v)) (wrapC k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (wrapAs alts))
  | .uset x i y k h => .uset x i y (wrapC k) h
  | .sset x i off y ty k h => .sset x i off y ty (wrapC k) h
  | c => c

def wrapAs : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨wrapAl l⟩

def wrapAl : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => wrapA a :: wrapAl l

def wrapA : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (wrapC c) h
  | .ctorAlt i c h => .ctorAlt i (wrapC c) h
  | .default c => .default (wrapC c)
end

/-- No `pap`/`fap` of an excluded operation. -/
def letOK : LetValue .impure → Bool
  | .fap f _ _ => !bad f
  | .pap f _ _ => !bad f
  | _ => true

mutual
/-- No `pap`/`fap` of an excluded operation in the code. -/
def codeOK : Code .impure → Bool
  | .let d k => letOK d.value && codeOK k
  | .jp (.mk _ _ _ _ v) k => codeOK v && codeOK k
  | .cases (.mk _ _ _ alts) => altsOK alts
  | .uset _ _ _ k _ => codeOK k
  | .sset _ _ _ _ _ k _ => codeOK k
  | _ => true

def altsOK : Array (Alt .impure) → Bool
  | ⟨l⟩ => altlOK l

def altlOK : List (Alt .impure) → Bool
  | [] => true
  | a :: l => altOK a && altlOK l

def altOK : Alt .impure → Bool
  | .alt _ _ c _ => codeOK c
  | .ctorAlt _ c _ => codeOK c
  | .default c => codeOK c
end

/-- A declaration with its code translated. -/
def wrapDecl (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (wrapC b)
    | e => e }

def wx0 : FVarId := ⟨`passB.natw.x0⟩
def wx1 : FVarId := ⟨`passB.natw.x1⟩
def wx2 : FVarId := ⟨`passB.natw.x2⟩

/-- The `i`-th parameter of a wrapper: `x0`, `x1`, `a.2`, `a.3`, … (`x2` is the result). -/
def wpar : Nat → FVarId
  | 0 => wx0
  | 1 => wx1
  | i + 2 => ⟨.num `passB.natw.a (i + 2)⟩

/-- The parameters of the wrapper of `g`: `war g` of them. -/
def wparams (g : Name) : List FVarId := (List.range (war g)).map wpar

/-- The body of the wrapper of `g`: the call of `g` on all the parameters. -/
def wrapBody (g : Name) : Code .impure :=
  .let { fvarId := wx2, binderName := `x, type := LcnfProof.PassB.tobjTy,
         value := .fap g (LcnfProof.PassB.args (wparams g)) }
    (.return wx2)

def wx3 : FVarId := ⟨`passB.natw.x3⟩
def wx4 : FVarId := ⟨`passB.natw.x4⟩

/-- The constructor information of the scalar alternatives of `Bool` (as `toImpure` emits them). -/
def boolAltInfo (b : Bool) : CtorInfo :=
  { name := if b then ``Bool.true else ``Bool.false, cidx := if b then 1 else 0, size := 0,
    usize := 0, ssize := 0 }

/-- The alternative of `b`: the number `0`/`1` as an object (λpure's value of the builtin). -/
def boolAlt (b : Bool) (x : FVarId) : Alt .impure :=
  .ctorAlt (boolAltInfo b)
    (.let { fvarId := x, binderName := `x, type := LcnfProof.PassB.tobjTy,
            value := .lit (.nat (if b then 1 else 0)) }
      (.return x))

/-- The body of the wrapper of a `Bool` operation `g`: the builtin's `UInt8` result `0`/`1`
returned as an object: `let x2 : UInt8 := fap g [x0, x1, …]; cases x2 [false → 0, true → 1]`. -/
def wrapBodyB (g : Name) : Code .impure :=
  .let { fvarId := wx2, binderName := `x, type := .const `UInt8 [],
         value := .fap g (LcnfProof.PassB.args (wparams g)) }
    (.cases ⟨`UInt8, LcnfProof.PassB.tobjTy, wx2, #[boolAlt false wx3, boolAlt true wx4]⟩)

/-- The wrapper declaration `w` of `g` (`w` is `wname g`): `w x0 x1 … := let x2 := fap g [x0, x1, …]; return x2`
for an operation with a `Nat` result, `wrapBodyB g` for one with a `Bool` result. Pass B applies a
wrapper only for a partial application; a saturated application is a direct call of `g`. -/
def wrapper (g : Name) : Decl .impure :=
  LcnfProof.PassB.mkDecl (wname g) (wparams g) (if boolOps.contains g then wrapBodyB g else wrapBody g)

/-- The translated declarations: pass B's, translated, and the wrappers. -/
def wrapDs (ds : Array (Decl .impure)) : List (Decl .impure) :=
  ds.toList.map wrapDecl ++ goodW.map wrapper

/-- The check on pass B's declarations: no excluded operation is referenced, and no declaration
is named as an operation of `natOps` or as a wrapper. -/
def wcheck (ds : Array (Decl .impure)) : Bool :=
  ds.toList.all (fun d => match d.value with | .code b => codeOK b | .extern _ => true) &&
  ds.toList.all (fun d => !(AsmNat.natOps.any fun op => op.name == d.name) &&
    !(goodW.any fun g => wname g == d.name))

/-! ## The translation of values -/

abbrev LV := LcnfProof.Impure.IVal
abbrev PV := PureVeir.Impure.IVal

mutual
/-- The translation of values from the one copy of the λpure semantics to the other: `pap g` is
renamed by `rn`, the bodies of join points are translated by `wrapC`, and the rest is unchanged. -/
def tv : LV → PV
  | .erased => .erased
  | .num n => .num n
  | .str s => .str s
  | .ctor i objs sc => .ctor i (tvs objs) sc
  | .pap f args => .pap (rn f) (tvs args)
  | .jp env ps body => .jp (tve env) ps (wrapC body)

def tvs : List LV → List PV
  | [] => []
  | v :: vs => tv v :: tvs vs

def tve : List (FVarId × LV) → List (FVarId × PV)
  | [] => []
  | (x, v) :: ρ => (x, tv v) :: tve ρ
end

/-- The values that the translation preserves: no `pap` of an excluded operation, join-point
bodies without excluded operations. -/
inductive GoodV : LV → Prop
  | erased : GoodV .erased
  | num (n : Nat) : GoodV (.num n)
  | str (s : String) : GoodV (.str s)
  | ctor {i : CtorInfo} {objs : List LV} {sc : List (Nat × Nat)} :
      (∀ v ∈ objs, GoodV v) → GoodV (.ctor i objs sc)
  | pap {f : Name} {args : List LV} : bad f = false → (∀ v ∈ args, GoodV v) → GoodV (.pap f args)
  | jp {env : List (FVarId × LV)} {ps : List FVarId} {body : Code .impure} :
      (∀ p ∈ env, GoodV p.2) → codeOK body = true → GoodV (.jp env ps body)

/-- The program of pass B (`PassB.N.progOfDecls`, builtins `natPrimsB`). -/
abbrev QB (ds : Array (Decl .impure)) : LcnfProof.Impure.IProg := LcnfProof.PassB.N.progOfDecls ds

/-- Pure-veir's program of the translated declarations (builtins `primsP`). -/
abbrev QW (ds : Array (Decl .impure)) : PureVeir.Impure.IProg :=
  PureVeir.Proof.IProg.ofDeclsP (wrapDs ds)

end E2E.NatW
