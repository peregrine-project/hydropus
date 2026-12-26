import NaturalModel.Struct3.TyArgRun.Data

/-!
# The type-argument program through the entry point of `#erase`

The run of the eraser on the program `e` of `TyArgRun/Data.lean`, evaluated by the kernel
(`krfl`, `EraseProof/Test/Run.lean`): the applied λs are visited; the type variable `α` in argument position and the
type argument `B` are erasable (`□`); `B.t` registers `B`.
-/

open Lean Erasure EraseProof.Test

namespace NaturalModel.Struct3.TyArgRun

/-- The traversal's `k`-th fresh local. -/
def xf (k : Nat) : FVarId := ⟨.num `_pure k⟩
def xv (k : Nat) : Expr := .fvar (xf k)
def loc (k : Nat) (x : Name) (t : Expr) : Local := ⟨xf k, x, t, none⟩


variable {st : ErasureState} {ps : PureState} {dc : Name}

def iidB : InductiveId := ⟨mutualBlockKername [`B], 0⟩
def masksB : InductiveArgMasks := [#[], #[]]
def bodyB : OneInductiveBody :=
  { name := nameToString `B, propositional := false,
    ctors := [⟨nameToString `B.f, 0⟩, ⟨nameToString `B.t, 0⟩], projs := [] }
/-- The hygienic binder names of the elaborated term. -/
def xh (k : Nat) : Name :=
  Name.mkNum (Name.mkStr (Name.mkStr (Name.mkNum `x.«_@»._stdin 1887437317) "_hygCtx") "_hyg") k

def tB : Expr := .const `B []
def ty : Expr := .sort (.succ .zero)
def cT : Expr := .const `B.t []

/-- The locals under `α`. -/
def lα : List Local := [loc 0 `α ty]

/-- `fun (_ : Type) (y : B) => y`. -/
def innerE : Expr := .lam (xh 17) ty (.lam `y tB (.bvar 0) .default) .default

def innerL : LBTerm :=
  .lambda (binderNameOf (xh 17)) (_root_.abstract (xf 1)
    (.lambda (binderNameOf `y) (_root_.abstract (xf 2) (.fvar (xf 2)))))

/-- The body under `α`: `(fun _ y => y) α B.t`. -/
def bodyI : Expr := .app (.app innerE (xv 0)) cT

def bodyL : LBTerm := .app (.app innerL .box) (.construct iidB 1 [])

/-! ## The run -/

/-- The body as elaborated, with `α` as a loose bound variable. -/
def bodyRaw : Expr := .app (.app innerE (.bvar 0)) cT

def lamE : Expr := .lam `α ty bodyRaw .default

def eL : LBTerm := .app (.lambda (binderNameOf `α) (_root_.abstract (xf 0) bodyL)) .box

/-- The program `#erase` emits for the program. -/
def p0 : Program :=
  .untyped [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩)] (some eL)

theorem hpure : erasePure view cfg D e = .ok (p0, []) := by krfl

/-- `#erase`'s entry point on the program returns `p0` and no constant to inline. -/
theorem hrun : eraseEntry view cfg e = pure (p0, []) := by
  simp only [eraseEntry, route, hcollect, hpure]

end NaturalModel.Struct3.TyArgRun
