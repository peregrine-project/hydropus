import LcnfProof.KlSim.TEq
import LcnfProof.KlSim.Values
import Middle.LBoxNat.ShrinkSEval

/-!
# What an operation on words computes, read from its erased Lean definition

`UInt64.add a b` is by definition `⟨⟨⟨(a.toNat + b.toNat) % 2 ^ 64, _⟩⟩⟩`, through `BitVec`, `Fin` and their classes. `symE` evaluates
the erased body on words that it does not know, and returns the number that the body computes as an expression over the operations of
`Nat` (`SExp`). An entry of the table of words has this expression and the equation that ties it to the realised operation, so
no proof is about a body.

* `SExp`, `SExp.eval`: the expressions and their value.
* `Tmpl`: a word type: its inductive type and the λ□ value of a word, with the variable `hole` for the number.
* `symE L ks fuel t s`: the value of `t`. Free variables stand for what is not known: `argV i` is the `i`-th argument, a word or a
  number (`ks[i]`); `numV i` is the number whose expression is entry `i` of the state. The state also has the arguments that the
  evaluation has read (`forced`), and the Boolean results that it assumes (`bits`, `conds`).

The evaluator follows `LBEvalS` rule by rule and gives `none` where it does not know the next step.

Counterpart: none.
-/

open Lean EraseProof
open LcnfProof.PassB.N (encLit? natOpOf decS)
open LcnfProof.KlSim (fmap spine iidEq)
open AsmNat (NatOp NatRes enc boolT decT)

namespace Middle.Word

/-! ## Expressions -/

/-- A number computed from the numbers of the arguments by operations of the kernel table. -/
inductive SExp where
  | arg (i : Nat)
  | lit (n : Nat)
  | op1 (o : Kername) (a : SExp)
  | op2 (o : Kername) (a b : SExp)
  deriving Repr, DecidableEq

/-- The result of an operation of the table on numbers. -/
def opRes (o : Kername) (xs : List Nat) : Option NatRes :=
  match natOpOf o with
  | some op => if xs.length = op.ar then some (op.f xs) else none
  | none => none

/-- The number in a result. -/
def resNat? : NatRes → Option Nat
  | .nat n => some n
  | .bool _ => none
  | .dec _ => none

/-- The Boolean in a result. -/
def resBool? : NatRes → Option Bool
  | .nat _ => none
  | .bool b => some b
  | .dec b => some b

/-- The result of the last operation of an expression, on the numbers `xs` of the arguments. -/
def SExp.res (xs : List Nat) : SExp → Option NatRes
  | .arg i => (xs[i]?).map .nat
  | .lit n => some (.nat n)
  | .op1 o a => ((a.res xs).bind resNat?).bind fun x => opRes o (x :: .nil)
  | .op2 o a b => ((a.res xs).bind resNat?).bind fun x => ((b.res xs).bind resNat?).bind fun y => opRes o (x :: y :: .nil)

/-- The number that an expression computes. -/
def SExp.eval (xs : List Nat) (e : SExp) : Option Nat := (e.res xs).bind resNat?

/-- An operation on one or two expressions. -/
def SExp.op (o : Kername) : List SExp → Option SExp
  | [a] => some (.op1 o a)
  | [a, b] => some (.op2 o a b)
  | _ => none

/-! ## What is not known -/

/-- The `i`-th argument. -/
def argV (i : Nat) : FVarId := ⟨.num `Middle.Word.arg i⟩
/-- The number with the index `i`. -/
def numV (i : Nat) : FVarId := ⟨.num `Middle.Word.num i⟩
/-- The place of the number in the value of a word. -/
def hole : FVarId := ⟨`Middle.Word.hole⟩

/-- The index of an argument. -/
def argIx? : FVarId → Option Nat
  | ⟨.num p i⟩ => if p == `Middle.Word.arg then some i else none
  | _ => none

/-- The index of a number. -/
def numIx? : FVarId → Option Nat
  | ⟨.num p i⟩ => if p == `Middle.Word.num then some i else none
  | _ => none

/-- A word type: the inductive type, and the value of a word with `hole` for its number. -/
structure Tmpl where
  ind : InductiveId
  tm : LBTerm

/-- The word with the number `t`. -/
def Tmpl.at (T : Tmpl) (t : LBTerm) : LBTerm := fmap (fun x => if x == hole then t else .fvar x) T.tm

/-- The kind of an argument: a word or a number. -/
inductive AKind where
  | word (T : Tmpl)
  | nat

/-- The state of the evaluation. -/
structure St where
  /-- The numbers: first those of the arguments, then the results of operations. -/
  nums : List SExp
  /-- The arguments that the evaluation has read. -/
  forced : List Nat := []
  /-- The Boolean results to assume. -/
  bits : List Bool := []
  /-- Those assumed so far, with the expressions that they are the results of. -/
  conds : List (SExp × Bool) := []

/-! ## The evaluator -/

/-- A value as an operand of an operation. An argument that is a number is read here. -/
def operand (ks : List AKind) (s : St) (v : LBTerm) : Option (SExp × St) :=
  match v with
  | .fvar x =>
    match numIx? x, argIx? x with
    | some i, _ => (s.nums[i]?).map fun e => (e, s)
    | none, some i =>
      match ks[i]? with
      | some .nat => some (.arg i, { s with forced := i :: s.forced })
      | _ => none
    | none, none => none
  | v => (decS v).map fun n => (.lit n, s)

/-- Values as operands. -/
def operands (ks : List AKind) : St → List LBTerm → Option (List SExp × St)
  | s, [] => some ([], s)
  | s, v :: vs => do
    let (e, s) ← operand ks s v
    let (es, s) ← operands ks s vs
    some (e :: es, s)

/-- The value of an operation: of a closed expression its result, else a new number or an assumed Boolean. -/
def opVal (s : St) (op : NatOp) (e : SExp) : Option (LBTerm × St) :=
  match e.res .nil with
  | some r => some (r.toLB, s)
  | none =>
    match op.k, s.bits with
    | .nat, _ => some (.fvar (numV s.nums.length), { s with nums := s.nums ++ [e] })
    | .bool, b :: bs => some (boolT b, { s with bits := bs, conds := (e, b) :: s.conds })
    | .dec, b :: bs => some (decT b, { s with bits := bs, conds := (e, b) :: s.conds })
    | _, [] => none

/-- A value that is read by a `case` or a projection on the type `i`: an argument that is a word becomes the value of a word. -/
def opened (ks : List AKind) (i : InductiveId) (s : St) (v : LBTerm) : Option (LBTerm × St) :=
  match v with
  | .fvar x =>
    match argIx? x with
    | some j =>
      match ks[j]? with
      | some (.word T) => if iidEq T.ind i then some (T.at (.fvar (numV j)), { s with forced := j :: s.forced }) else none
      | _ => none
    | none => none
  | v => some (v, s)

/-- **The value of a term** in the environment `L`, with `fuel` steps. -/
def symE (L : GlobalDeclarations) (ks : List AKind) : Nat → LBTerm → St → Option (LBTerm × St)
  | 0, _, _ => none
  | fuel + 1, t, s =>
    match t with
    | .box => some (.box, s)
    | .bvar _ => none
    | .fvar x => some (.fvar x, s)
    | .lambda na b => some (.lambda na b, s)
    | .fix ds i => some (.fix ds i, s)
    | .prim p => some (.prim p, s)
    | .const c =>
      match lookupConst L c with
      | some ⟨some b⟩ => symE L ks fuel b s
      | some ⟨none⟩ => (natOpOf c).bind fun op => if 0 < op.ar then some (.const c, s) else none
      | none => none
    | .construct i c .nil => (lookupCtor L i c).map fun _ => (.construct i c .nil, s)
    | .construct _ _ (_ :: _) => none
    | .letIn _ b c => do
      let (v, s) ← symE L ks fuel b s
      symE L ks fuel (csubst v 0 c) s
    | .app f a => do
      let (f, s) ← symE L ks fuel f s
      let (a, s) ← symE L ks fuel a s
      match f with
      | .box => some (.box, s)
      | .lambda na b => if (encLit? (.lambda na b)).isNone then symE L ks fuel (csubst a 0 b) s else none
      | f =>
        match spine f with
        | (.construct i c .nil, as) => do
          let (m, _, cd) ← lookupCtor L i c
          if as.length < m.npars + cd.nargs then some (.app f a, s) else none
        | (.const c, as) => do
          let op ← natOpOf c
          let some ⟨none⟩ := lookupConst L c | none
          if as.length + 1 < op.ar then some (.app f a, s)
          else if as.length + 1 = op.ar then do
            let (es, s) ← operands ks s (as ++ (a :: .nil))
            opVal s op (← SExp.op c es)
          else none
        | (.fix ds i, as) => do
          let (n, fn) ← cunfoldFix ds i
          if as.length < n then some (.app f a, s)
          else if as.length = n then symE L ks fuel (.app (mkApps fn as) a) s
          else none
        | _ => none
    | .case (i, np) d bs => do
      let (v, s) ← symE L ks fuel d s
      let (v, s) ← opened ks i s v
      match spine v with
      | (.construct j c .nil, as) => do
        let (false, np', cd) ← ctorIsPropParsDecl L i c | none
        let br ← bs[c]?
        if iidEq i j && np' == np && as.length == np + cd.nargs && br.1.length == cd.nargs then
          symE L ks fuel (iotaRed np as br) s
        else none
      | _ => none
    | .proj p d => do
      let (v, s) ← symE L ks fuel d s
      let (v, s) ← opened ks p.indType s v
      match spine v with
      | (.construct j 0 .nil, as) => do
        let (false, np', cd) ← ctorIsPropParsDecl L p.indType 0 | none
        if iidEq p.indType j && np' == p.paramCount && as.length == p.paramCount + cd.nargs then
          (as[p.paramCount + p.fieldIdx]?).bind fun a => symE L ks fuel a s
        else none
      | _ => none

/-- The fuel for the body of an operation. -/
def symFuel : Nat := 2000

/-- The constant `c` on arguments of the kinds `ks`, with the assumed Booleans `bits`. -/
def symCall (L : GlobalDeclarations) (c : Kername) (ks : List AKind) (bits : List Bool) : Option (LBTerm × St) :=
  symE L ks symFuel (mkApps (.const c) ((List.range ks.length).map fun i => .fvar (argV i)))
    { nums := (List.range ks.length).map .arg, bits }

end Middle.Word
