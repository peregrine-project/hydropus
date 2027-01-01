import NaturalModel.Er.Gen.SrcWalk

/-!
# A model of the eraser: the emitted term as a function of the source

`srcM` gives the term that the traversal emits for a source term, with de Bruijn indices and without names of binders. It is a
structural recursion on a fuel, it has no state, and it does not run the eraser. `srcOK` (`SrcWalk.lean`) says for which terms the
model speaks of the eraser: `visit_ok` (`AccVisit.lean`) proves that a successful run on an accepted term gives the model's term.

A definition with a compiled pre-definition (`preDef?`, the default setting) is erased through it, as one fixpoint for its block:
`valOf` is the term that the eraser reads, `blockOf` the members of the fixpoint, `srcBody` the declared body. Below a fixpoint its
members `mem` are the outermost variables, after those of the scope `zs`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open NaturalModel.Struct3.Anon (an)

namespace Mod

/-- The model for a node: `chk` as in `Src.T`, the scope (the innermost variable first), the locals, a counter. -/
abbrev T : Type := Bool → List (Option FVarId) → List Local → Nat → Expr → LBTerm

/-- The position of a variable in the scope. -/
def posZ : List (Option FVarId) → FVarId → Nat
  | .nil, _ => 0
  | none :: zs, x => posZ zs x + 1
  | some y :: zs, x => if y == x then 0 else posZ zs x + 1

/-- The unary numeral `n`. -/
def num (nat : InductiveId) : Nat → LBTerm
  | 0 => .construct nat 0 .nil
  | n + 1 => .app (.construct nat 1 .nil) (num nat n)

section step

variable (decls : List ConstantInfo) (mem : List Name) (rec : T)

/-- The walks through a source at no pattern: the heads and the declarations do not depend on it. -/
abbrev w₀ : WCtx := ⟨decls, .nil, .nil, .nil, .nil, none⟩

def altLam : Nat → List (Option FVarId) → List Local → Nat → Expr → LBTerm
  | 0, zs, ls, k, e => rec true zs ls k e
  | n + 1, zs, ls, k, .lam x A b _ => altLam n (some (fv k) :: zs) (⟨fv k, x, A, none⟩ :: ls) (k + 1) (b.instantiate1' (.fvar (fv k)))
  | _, _, _, _, _ => .box

def altEta : Nat → List (Option FVarId) → List Local → Nat → Expr → LBTerm
  | 0, zs, ls, k, e => rec true zs ls k e
  | n + 1, zs, ls, k, e => match Pure.inferType ⟨decls⟩ oracleFuel ls .nil e with
    | .ok T => match Pure.whnf ⟨decls⟩ oracleFuel ls T with
      | .ok (.forallE x A _ _) => altEta n (some (fv k) :: zs) (⟨fv k, x, A, none⟩ :: ls) (k + 1) (.app e (.fvar (fv k)))
      | _ => .box
    | .error _ => .box

/-- An alternative with `n` fields. -/
def alt (n : Nat) (zs : List (Option FVarId)) (ls : List Local) (k : Nat) (e : Expr) : LBTerm :=
  if e.isLambda then altLam rec n zs ls k e else altEta decls rec n zs ls k e

def alts (zs : List (Option FVarId)) (ls : List Local) (k : Nat) : List Expr → List Nat → List (List BinderName × LBTerm)
  | a :: as, n :: ns => (List.replicate n .anon, alt decls rec n zs ls k a) :: alts zs ls k as ns
  | _, _ => .nil

/-- The minor premises of a recursor, bound by `let`s, around `body`. -/
def lets (ls : List Local) (k : Nat) (body : List (Option FVarId) → LBTerm) : List (Option FVarId) → List Expr → LBTerm
  | zs, .nil => body zs
  | zs, m :: ms => .letIn .anon (rec true zs ls k m) (lets ls k body (none :: zs) ms)

/-- A recursor with all its arguments. -/
def recr (r : RecursorVal) (zs : List (Option FVarId)) (ls : List Local) (k : Nat) (as : List Expr) : LBTerm :=
  match Src.recFixD decls r, as.getLast? with
  | some F, some m =>
    lets rec ls k (fun zs' => mkApps (an (F (match Pure.typeLevel ⟨decls⟩ oracleFuel ls m with
        | .ok u => !u.isNeverZero | .error _ => false)))
      ((as.drop (r.numParams + r.numMotives + r.numMinors)).map (rec true zs' ls k))) zs
      ((as.drop (r.numParams + r.numMotives)).take r.numMinors)
  | _, _ => .box

/-- A spine whose head has exactly its arguments. -/
def head (h : HeadW) (zs : List (Option FVarId)) (ls : List Local) (k : Nat) (as : List Expr) : LBTerm :=
  match h with
  | .cst c _ => if c ∈ mem then .bvar (zs.length + mem.reverse.idxOf c) else .const (toKername c)
  | .ctor cv iv => mkApps (.construct (WCtx.iid iv) cv.cidx .nil) (as.map (rec true zs ls k))
  | .cases ci iv => match as[ci.discrPos]? with
    | some m => .case (WCtx.iid iv, iv.numParams) (rec true zs ls k m)
        (alts decls rec zs ls k (as.drop ci.altsRange.lower) (altNs ci))
    | none => .box
  | .recr r => recr decls rec r zs ls k as
  | .quotMk => match as with
    | [_, _, a] => rec true zs ls k a
    | _ => .box
  | .quotLift => match as with
    | [_, _, _, f, _, a] => .app (rec true zs ls k f) (rec true zs ls k a)
    | _ => .box
  | .slf .. | .bad | .other => .box

/-- A term with too few arguments. -/
def eta (zs : List (Option FVarId)) (ls : List Local) (k : Nat) (e : Expr) : LBTerm :=
  match Pure.inferType ⟨decls⟩ oracleFuel ls .nil e with
  | .ok T => match Pure.whnf ⟨decls⟩ oracleFuel ls T with
    | .ok (.forallE x A _ _) =>
      .lambda .anon (rec false (some (fv k) :: zs) (⟨fv k, x, A, none⟩ :: ls) (k + 1) (.app e (.fvar (fv k))))
    | _ => .box
  | .error _ => .box

/-- An application with more arguments than its head needs. -/
def app (zs : List (Option FVarId)) (ls : List Local) (k : Nat) (e : Expr) : LBTerm :=
  match e with
  | .app f a => .app (rec (Src.visitsHead f) zs ls k f) (rec true zs ls k a)
  | _ => .box

def spineS (zs : List (Option FVarId)) (ls : List Local) (k : Nat) (e : Expr) : LBTerm :=
  match headW (w₀ decls) (spine e).1 with
  | .bad => .box
  | .other => app rec zs ls k e
  | hw =>
    if (spine e).2.length < hw.arity then eta decls rec zs ls k e
    else if (spine e).2.length = hw.arity then head decls mem rec hw zs ls k (spine e).2
    else app rec zs ls k e

/-- One node that is not erased. -/
def node (zs : List (Option FVarId)) (ls : List Local) (k : Nat) (e : Expr) : LBTerm :=
  match e with
  | .mdata _ e => rec true zs ls k e
  | .fvar x => .bvar (posZ zs x)
  | .lam x A b _ => .lambda .anon (rec true (some (fv k) :: zs) (⟨fv k, x, A, none⟩ :: ls) (k + 1) (b.instantiate1' (.fvar (fv k))))
  | .letE x T v b _ => .letIn .anon (rec true zs ls k v)
      (rec true (some (fv k) :: zs) (⟨fv k, x, T, some v⟩ :: ls) (k + 1) (b.instantiate1' (.fvar (fv k))))
  | .lit (.natVal n) => match findConst decls ``Nat with
    | some (.inductInfo iv) => num (WCtx.iid iv) n
    | _ => .box
  | .proj S i e => match findConst decls S with
    | some (.inductInfo iv) => .proj ⟨WCtx.iid iv, iv.numParams, i⟩ (rec true zs ls k e)
    | _ => .box
  | .app .. | .const .. => spineS decls mem rec zs ls k e
  | _ => .box

/-- One node. -/
def step : T := fun chk zs ls k e =>
  match chk, Pure.isErasable ⟨decls⟩ oracleFuel ls e with
  | true, .ok true => .box
  | _, _ => node decls mem rec zs ls k e

end step

end Mod

/-- **The model of the eraser.** -/
def srcM (decls : List ConstantInfo) (mem : List Name) : Nat → Mod.T
  | 0 => fun _ _ _ _ _ => .box
  | fuel + 1 => Mod.step decls mem (srcM decls mem fuel)

/-! ## The declared bodies -/

section body

variable (view : EnvView) (cfg : ErasureConfig)

/-- The term through which the eraser reads a definition: its compiled pre-definition or its value. -/
def valOf (d : DefinitionVal) : Expr := (preDef? view cfg (.defnInfo d)).getD d.value

/-- The members of the fixpoint of a definition with a pre-definition. -/
def blockOf (d : DefinitionVal) : List Name := if (preDef? view cfg (.defnInfo d)).isSome then d.all else .nil

/-- The term through which the eraser reads the name `c`. -/
def valN (decls : List ConstantInfo) (c : Name) : Expr :=
  match findConst decls c with
  | some (.defnInfo d) => valOf view cfg d
  | _ => .bvar 0

/-- **The declared body of a definition**, in the model. -/
def srcBody (decls : List ConstantInfo) (d : DefinitionVal) : LBTerm :=
  if (preDef? view cfg (.defnInfo d)).isSome then
    .fix (d.all.map fun m => ⟨.anon, srcM decls d.all travFuel true .nil .nil 0 (valN view cfg decls m), 0⟩) (d.all.idxOf d.name)
  else srcM decls .nil travFuel true .nil .nil 0 d.value

variable {view cfg}

theorem valOf_none {d : DefinitionVal} (h : preDef? view cfg (.defnInfo d) = none) : valOf view cfg d = d.value := by
  unfold valOf; rw [h]; rfl

theorem blockOf_none {d : DefinitionVal} (h : preDef? view cfg (.defnInfo d) = none) : blockOf view cfg d = .nil := by
  unfold blockOf; rw [h]; rfl

theorem blockOf_some {d : DefinitionVal} {e : Expr} (h : preDef? view cfg (.defnInfo d) = some e) : blockOf view cfg d = d.all := by
  unfold blockOf; rw [h]; rfl

end body

end NaturalModel.E4.Gen
