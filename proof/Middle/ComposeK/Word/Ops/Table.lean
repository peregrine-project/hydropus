import Middle.ComposeK.Word.Ops.Sym
import Middle.ComposeK.EtaOps.Pass

/-!
# The table of operations on words, and the pass that puts them in

An entry `WEntry` is a Lean function on words, the realised operation of the kernel table that replaces its body, and the expression
`e` that its Lean definition computes (`symCall` reads it from the program). **`WEntry.OK` is the equation**: on numbers below `2 ^ w`
for the arguments that are words, `e` and the realised operation have the same result, and a result that is a word is below `2 ^ w`.
The pass and its theorem are for every table whose entries satisfy it, so a new operation is a new entry.

* `wTable`: the entries of `UInt64`, `UInt32`, `UInt16` and `UInt8`, one form for all widths.
* `wordProg`: the pass. It replaces the body of a function of the table by the call of the realised operation,
  between the projection to the number and the constructors of a word. It does so only if
  * `symCall` reads the expression of the entry from the program, and all arguments are read (`entryB`), and
  * no other declaration builds a value of the type (`noCtor`): so every word is below `2 ^ w`, which the equations need.
  A type for which this fails is left as it is, with its operations.

The functions are found under the names that `cp` gives them: the source names a copy of an operation of the kernel table
(`Hyd.byDef.UInt64.add`), since the front asks that the operation itself has no body.

Counterpart: none.
-/

open Lean EraseProof Pipeline.Spec
open LcnfProof.PassB.N (natOpOf decS)
open LcnfProof.KlSim (fmap spine iidEq teq)
open AsmNat (NatOp NatRes decT)

namespace Middle.Word

/-! ## Entries -/

/-- A type of machine words, with its width. -/
structure WTy where
  name : Name
  w : Nat
  deriving DecidableEq, Repr

/-- What a function takes or returns: a word, a number, or a `Decidable`. -/
inductive WK where
  | word (t : WTy)
  | nat
  | dec
  deriving DecidableEq, Repr

/-- A function on words. -/
structure WEntry where
  /-- The Lean function. -/
  fn : Name
  /-- What it takes: words or numbers. -/
  args : List WK
  /-- What it returns. -/
  res : WK
  /-- The number that its Lean definition computes, or whose `Decidable` it returns. -/
  e : SExp
  /-- The realised operation. -/
  op : NatOp

/-- The numbers of the arguments: those of words are below `2 ^ w`. -/
def ArgsIn : List WK → List Nat → Prop
  | [], [] => True
  | .word t :: ks, x :: xs => x < 2 ^ t.w ∧ ArgsIn ks xs
  | .nat :: ks, _ :: xs => ArgsIn ks xs
  | _, _ => False

/-- The result of the expression and of the operation, as the kind of the entry asks. -/
def ResIn : WK → Option NatRes → NatRes → Prop
  | .word t, some (.nat n), .nat m => n = m ∧ n < 2 ^ t.w
  | .nat, some (.nat n), .nat m => n = m
  | .dec, some r, .dec b => resBool? r = some b
  | _, _, _ => False

/-- **The equation of an entry**, with the realised operation in the kernel table. -/
structure WEntry.OK (E : WEntry) : Prop where
  op : natOpOf (toKername E.op.name) = some E.op
  ar : E.op.ar = E.args.length
  eqn : ∀ xs, ArgsIn E.args xs → ResIn E.res (E.e.res xs) (E.op.f xs)

/-! ## The entries of a width -/

/-- An operation of `Nat` on two expressions. -/
def nat2 (n : Name) (a b : SExp) : SExp := .op2 (toKername n) a b

/-- The functions of the type `t` as entries: the suffix of the name, the arguments, the result and the expression. The expressions
are what the definitions through `BitVec` compute. -/
def wForms (t : WTy) : List (String × List WK × WK × SExp) :=
  let m : SExp := .lit (2 ^ t.w)
  let a : SExp := .arg 0
  let b : SExp := .arg 1
  let w : WK := .word t;
  [("ofNat", [.nat], w, nat2 ``Nat.mod a m),
   ("toNat", [w], .nat, a),
   ("add", [w, w], w, nat2 ``Nat.mod (nat2 ``Nat.add a b) m),
   ("sub", [w, w], w, nat2 ``Nat.mod (nat2 ``Nat.add (nat2 ``Nat.sub m b) a) m),
   ("mul", [w, w], w, nat2 ``Nat.mod (nat2 ``Nat.mul a b) m),
   ("div", [w, w], w, nat2 ``Nat.div a b),
   ("mod", [w, w], w, nat2 ``Nat.mod a b),
   ("land", [w, w], w, nat2 ``Nat.land a b),
   ("lor", [w, w], w, nat2 ``Nat.lor a b),
   ("xor", [w, w], w, nat2 ``Nat.xor a b),
   ("shiftLeft", [w, w], w, nat2 ``Nat.mod (nat2 ``Nat.shiftLeft a (nat2 ``Nat.mod b (.lit t.w))) m),
   ("shiftRight", [w, w], w, nat2 ``Nat.shiftRight a (nat2 ``Nat.mod b (.lit t.w))),
   ("complement", [w], w, nat2 ``Nat.xor (.lit (2 ^ t.w - 1)) a),
   ("neg", [w], w, nat2 ``Nat.mod (nat2 ``Nat.sub m a) m),
   ("decEq", [w, w], .dec, nat2 ``Nat.decEq a b),
   ("decLt", [w, w], .dec, nat2 ``Nat.ble (nat2 ``Nat.add a (.lit 1)) b),
   ("decLe", [w, w], .dec, nat2 ``Nat.ble a b)]

/-- The entries of a type: each form with the operation of the same name in the kernel table. -/
def wEntries (t : WTy) : List WEntry :=
  (wForms t).filterMap fun (s, ks, r, e) =>
    (AsmNat.natOps.find? fun op => op.name == t.name.str s).map fun op => ⟨t.name.str s, ks, r, e, op⟩

/-- The types of the table. `USize` is not one: its width is not known in Lean's logic. -/
def wTys : List WTy := [⟨`UInt64, 64⟩, ⟨`UInt32, 32⟩, ⟨`UInt16, 16⟩, ⟨`UInt8, 8⟩]

/-- The conversion from the type `t` to the type `t'`, such as `UInt64.toUInt32`: its Lean definition takes the remainder by `2 ^ w'` where the
width falls, and keeps the number otherwise. The realised operation is `ofNat` of `t'`. The conversion is not an operation of the kernel
table, so a program has it under its own name (`RCBDriver.sourceW` renames only those of the table); see `cpT`. -/
def wConv (t t' : WTy) : Option WEntry :=
  (AsmNat.natOps.find? fun op => op.name == t'.name.str "ofNat").map fun op =>
    ⟨t.name.str ("to" ++ t'.name.getString!), .word t :: .nil, .word t',
      if t.w ≤ t'.w then .arg 0 else nat2 ``Nat.mod (.arg 0) (.lit (2 ^ t'.w)), op⟩

/-- **The table.** -/
def wTable : List WEntry := wTys.flatMap wEntries ++ wTys.flatMap fun t => (wTys.filter (· != t)).filterMap (wConv t)

/-- The name under which a program has a function of the table: `cp n` for an operation of the kernel table, else `n`. -/
def cpT (cp : Name → Name) (n : Name) : Name := if AsmNat.natOps.any (·.name == n) then cp n else n

/-! ## The shape of a word -/

/-- Where the number of a word is: the projections from outside to inside, for a value with `hole` in it. `fuel` bounds the depth. -/
def pathOf : Nat → LBTerm → Option (List ProjectionInfo)
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .fvar x => if x == hole then some .nil else none
    | t =>
      match spine t with
      | (.construct i 0 .nil, as) =>
        (List.range as.length).findSome? fun k => do
          let p ← pathOf fuel (← as[k]?)
          -- `k` counts the parameters too; the declaration says how many there are (`shapeOf`)
          some (⟨i, 0, k⟩ :: p)
      | _ => none

/-- The path with the numbers of parameters that the environment declares. -/
def pathIn (L : GlobalDeclarations) : List ProjectionInfo → Option (List ProjectionInfo)
  | .nil => some .nil
  | p :: ps => do
    let (false, np, cd) ← ctorIsPropParsDecl L p.indType 0 | none
    let ps ← pathIn L ps
    if np ≤ p.fieldIdx ∧ p.fieldIdx < np + cd.nargs then some (⟨p.indType, np, p.fieldIdx - np⟩ :: ps) else none

/-- A word type in a program: the shape of its values and the way to the number. -/
structure Shape where
  t : WTy
  T : Tmpl
  path : List ProjectionInfo

/-- The number of the word `d`. -/
def Shape.num (S : Shape) (d : LBTerm) : LBTerm := S.path.foldl (fun d p => .proj p d) d

/-- The shape of a word type, read from the value of its `ofNat`. -/
def shapeOf (cp : Name → Name) (L : GlobalDeclarations) (t : WTy) : Option Shape := do
  let (v, s) ← symCall L (toKername (cp (t.name.str "ofNat"))) (.nat :: .nil) .nil
  let h := numV (s.nums.length - 1)
  let tm := fmap (fun x => if x == h then .fvar hole else .fvar x) v
  let ps ← (pathOf 10 tm).bind (pathIn L)
  let i ← ps.head?
  if teq v ((⟨i.indType, tm⟩ : Tmpl).at (.fvar h)) then some ⟨t, ⟨i.indType, tm⟩, ps⟩ else none

/-! ## The check of an entry -/

/-- The kinds of the arguments for `symCall`. -/
def kindsOf (Ss : List Shape) (ks : List WK) : Option (List AKind) :=
  ks.mapM fun k => match k with
    | .word t => (Ss.find? (·.t == t)).map fun S => .word S.T
    | .nat => some .nat
    | .dec => none

/-- **The body of the function computes the expression of the entry**, and reads all its arguments. -/
def entryB (cp : Name → Name) (Ss : List Shape) (L : GlobalDeclarations) (E : WEntry) : Bool :=
  match kindsOf Ss E.args with
  | none => false
  | some ks =>
    let c := toKername (cp E.fn)
    let all (s : St) : Bool := (List.range E.args.length).all s.forced.contains
    let numIs (s : St) (t : LBTerm → LBTerm) (v : LBTerm) : Bool :=
      (List.range s.nums.length).any fun i => s.nums[i]? == some E.e && teq v (t (.fvar (numV i)))
    match E.res with
    | .word t =>
      match Ss.find? (·.t == t), symCall L c ks .nil with
      | some S, some (v, s) => all s && s.conds.isEmpty && numIs s S.T.at v
      | _, _ => false
    | .nat =>
      match symCall L c ks .nil with
      | some (v, s) => all s && s.conds.isEmpty && numIs s id v
      | none => false
    | .dec => (true :: false :: .nil).all fun b =>
      match symCall L c ks (b :: .nil) with
      | some (v, s) => all s && s.bits.isEmpty && s.conds == ((E.e, b) :: .nil) && teq v (decT b)
      | none => false

/-! ## The new body -/

/-- The body of a function of the table: the realised operation on the numbers of the arguments, in the shape of the result. -/
def newBody (Ss : List Shape) (E : WEntry) : Option LBTerm := do
  let n := E.args.length
  let as ← (List.range n).mapM fun i =>
    let x : LBTerm := .bvar (n - 1 - i)
    match E.args[i]? with
    | some (.word t) => (Ss.find? (·.t == t)).map fun S => S.num x
    | some .nat => some x
    | _ => none
  let call := mkApps (.const (toKername E.op.name)) as
  let r ← match E.res with
    | .word t => (Ss.find? (·.t == t)).map fun S => S.T.at call
    | .nat => some call
    | .dec => some call
  some (Nat.rec r (fun _ b => .lambda .anon b) n)

/-! ## The condition on the other declarations -/

mutual
/-- No constructor of the type `i` in the term. -/
def noCtor (i : InductiveId) : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => true
  | .lambda _ b => noCtor i b
  | .letIn _ b c => noCtor i b && noCtor i c
  | .app f a => noCtor i f && noCtor i a
  | .construct j _ as => !iidEq i j && noCtorL i as
  | .case _ d bs => noCtor i d && noCtorB i bs
  | .proj _ d => noCtor i d
  | .fix ds _ => noCtorD i ds
/-- `noCtor` on arguments. -/
def noCtorL (i : InductiveId) : List LBTerm → Bool
  | [] => true
  | a :: as => noCtor i a && noCtorL i as
/-- `noCtor` on branches. -/
def noCtorB (i : InductiveId) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => noCtor i b && noCtorB i bs
/-- `noCtor` on the bodies of a fixpoint. -/
def noCtorD (i : InductiveId) : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => noCtor i b && noCtorD i ds
end

/-! ## The pass -/

/-- The types that an entry mentions. -/
def WEntry.tys (E : WEntry) : List WTy :=
  (E.res :: E.args).filterMap fun k => match k with
    | .word t => some t
    | .nat => none
    | .dec => none

/-- The entries that the program has and that pass the check, for the shapes `Ss`. -/
def usable (cp : Name → Name) (Ss : List Shape) (L : GlobalDeclarations) (Ts : List WEntry) : List WEntry :=
  Ts.filter fun E => ((lookupConst L (toKername (cp E.fn))).any (·.cst_body.isSome)) && entryB cp Ss L E

/-- The name of a declaration is a function of the entries. -/
def isFn (cp : Name → Name) (Es : List WEntry) (k : Kername) : Bool := Es.any fun E => toKername (cp E.fn) == k

/-- No declaration but those of the entries, and not the main term, builds a word of the shape. -/
def onlyFns (cp : Name → Name) (Es : List WEntry) (p : LProg) (S : Shape) : Bool :=
  noCtor S.T.ind p.2 && p.1.all fun (k, d) => match d with
    | .constantDecl ⟨some b⟩ => isFn cp Es k || noCtor S.T.ind b
    | _ => true

/-- The shapes and entries that remain: a type that another declaration builds is dropped, with the entries that mention it. Each round
drops a type, so `n` rounds are enough for `n` types. -/
def settle (cp : Name → Name) (Ts : List WEntry) (p : LProg) : Nat → List Shape → List Shape × List WEntry
  | 0, _ => (.nil, .nil)
  | n + 1, Ss =>
    let Es := usable cp Ss p.1 Ts
    if Ss.all (onlyFns cp Es p) then (Ss, Es) else settle cp Ts p n (Ss.filter (onlyFns cp Es p))

/-- The program with new bodies for the functions of `Es`. -/
def withBodies (cp : Name → Name) (Ss : List Shape) (Es : List WEntry) (L : GlobalDeclarations) : GlobalDeclarations :=
  L.map fun (k, d) =>
    match Es.find? fun E => toKername (cp E.fn) == k with
    | some E => (k, match newBody Ss E with | some b => .constantDecl ⟨some b⟩ | none => d)
    | none => (k, d)

/-- The operations of the entries that the program does not declare yet, as axioms. -/
def newAxioms (Es : List WEntry) (L : GlobalDeclarations) : GlobalDeclarations :=
  ((Es.map fun E => toKername E.op.name).eraseDups.filter fun k => !L.any (·.1 == k)).map fun k => (k, .constantDecl ⟨none⟩)

/-! ## The conditions that the proof uses

`settle` only proposes shapes and entries. `wordOK` checks on the program what the proof needs of them, and `wordProg` changes nothing
where it fails, so there is no theorem about `settle`. -/

/-- The number of arguments that a part of a template still takes: `some 0` for `□`, the number, a numeral (a parameter such as `2 ^ 64`) and
a full application of a constructor. -/
def tmK (L : GlobalDeclarations) : LBTerm → Option Nat
  | .box => some 0
  | .prim _ => some 0
  | .lambda na b => (decS (.lambda na b)).map fun _ => 0
  | .fvar x => if x == hole then some 0 else none
  | .construct i c .nil => (lookupCtor L i c).map fun (m, _, cd) => m.npars + cd.nargs
  | .app f a => match tmK L f, tmK L a with
    | some (k + 1), some _ => some k
    | _, _ => none
  | _ => none

/-- The projections lead to the number. -/
def pathB (L : GlobalDeclarations) : List ProjectionInfo → LBTerm → Bool
  | .nil, t => teq t (.fvar hole)
  | p :: ps, t => match spine t with
    | (.construct i 0 .nil, as) => iidEq p.indType i &&
      (match ctorIsPropParsDecl L p.indType 0 with
        | some (false, np, cd) => np == p.paramCount && as.length == np + cd.nargs
        | _ => false) &&
      (match as[p.paramCount + p.fieldIdx]? with
        | some a => pathB L ps a
        | none => false)
    | _ => false

/-- The shape `S` is that of a full application of the constructor of its type, with the number at the end of its path; no type of `Ss` has a
value inside it. -/
def shapeOKB (L : GlobalDeclarations) (Ss : List Shape) (S : Shape) : Bool :=
  !iidEq S.T.ind AsmNat.boolInd && !iidEq S.T.ind AsmNat.decInd && tmK L S.T.tm == some 0 && pathB L S.path S.T.tm &&
    match spine S.T.tm with
    | (.construct i 0 .nil, as) => iidEq S.T.ind i && Ss.all fun S' => as.all (noCtor S'.T.ind)
    | _ => false

/-- No two shapes have the same inductive type. -/
def oneShape (Ss : List Shape) (S : Shape) : Bool := (Ss.filter fun S' => iidEq S.T.ind S'.T.ind).length == 1

/-- `n` leading `λ`s, none with the binder of a numeral. -/
def lamB : Nat → LBTerm → Bool
  | 0, _ => true
  | n + 1, .lambda na b => !Middle.LBoxNat.isLimbs na && lamB n b
  | _ + 1, _ => false

mutual
/-- No free variable in the term. -/
def noFV : LBTerm → Bool
  | .box | .bvar _ | .const _ | .prim _ => true
  | .fvar _ => false
  | .lambda _ b => noFV b
  | .letIn _ b c => noFV b && noFV c
  | .app f a => noFV f && noFV a
  | .construct _ _ as => noFVL as
  | .case _ d bs => noFV d && noFVB bs
  | .proj _ d => noFV d
  | .fix ds _ => noFVD ds
/-- `noFV` on arguments. -/
def noFVL : List LBTerm → Bool
  | [] => true
  | a :: as => noFV a && noFVL as
/-- `noFV` on branches. -/
def noFVB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => noFV b && noFVB bs
/-- `noFV` on the bodies of a fixpoint. -/
def noFVD : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => noFV b && noFVD ds
end

/-- The program has the operation `k` as an axiom, or it does not declare the name. -/
def axOrNew (L : GlobalDeclarations) (k : Kername) : Bool :=
  match lookupConst L k with
  | some ⟨none⟩ => true
  | some ⟨some _⟩ => false
  | none => !L.any (·.1 == k)

/-- An entry of the pass: it takes an argument, the program has its function with enough `λ`s, and the check holds. -/
def entOK (cp : Name → Name) (Ss : List Shape) (L : GlobalDeclarations) (E : WEntry) : Bool :=
  decide (0 < E.args.length) && entryB cp Ss L E && (newBody Ss E).isSome && axOrNew L (toKername E.op.name) &&
    match lookupConst L (toKername (cp E.fn)) with
    | some ⟨some b⟩ => lamB E.args.length b
    | _ => false

/-- **The conditions on the shapes and the entries for the program.** If two entries have the same name, the first is used. -/
def wordOK (cp : Name → Name) (Ss : List Shape) (Es : List WEntry) (p : LProg) : Bool :=
  Ss.all (shapeOKB p.1 Ss) && Ss.all (oneShape Ss) && Es.all (entOK cp Ss p.1) && Ss.all (onlyFns cp Es p) &&
    p.1.all fun (_, d) => match d with
      | .constantDecl ⟨some b⟩ => noFV b
      | _ => true

/-- The shapes and the entries for a program. Types with the same inductive type are dropped. -/
def choose (cp : Name → Name) (Ts : List WEntry) (p : LProg) : List Shape × List WEntry :=
  let Ss := wTys.filterMap (shapeOf cp p.1)
  let Ss := Ss.filter (oneShape Ss)
  settle cp Ts p (Ss.length + 1) Ss

/-- The word types of the program that the pass leaves with their Lean definitions, for a message to the user. -/
def droppedTys (cp : Name → Name) (Ts : List WEntry) (p : LProg) : List Name :=
  let (Ss, _) := choose cp Ts p
  (wTys.filter fun t => (lookupConst p.1 (toKername (cp (t.name.str "ofNat")))).isSome && !Ss.any (·.t == t)).map (·.name)

/-- **The pass**: the realised operations for the functions of the table. -/
def wordProg (cp : Name → Name) (Ts : List WEntry) (p : LProg) : LProg :=
  let (Ss, Es) := choose cp Ts p
  if wordOK cp Ss Es p then (newAxioms Es p.1 ++ withBodies cp Ss Es p.1, p.2) else p

end Middle.Word
