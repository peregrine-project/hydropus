import Middle.LcnfCert.NatTests

/-!
# The tables of the check

* `builtinEnts`: an entry for every builtin of LCNF's `Nat` that the program does not declare. Its λ□ term is the body
  that the kernel front's environment has for the constant; when the environment has none (Lean's compiler puts
  `Nat.shiftRight` where the source has `/`), a closed λ□ term written here.
* `natLems`: equations of numbers that the constant folding of Lean's compiler uses and evaluation does not give.

`Tables.lean` proves the entries and lemmas with a test (`provedEnts`, `provedLems`); `testTables` runs every entry and
every lemma on small numbers against the LCNF builtins.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure
open LcnfProof LcnfProof.KlSim LcnfProof.Sim

set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

def boolRT : RT := .mu (List.cons (List.cons (``Bool.false, []) (List.cons (``Bool.true, []) [])) []) 0

/-- `Decidable.intro (p) (decide : Bool) (h)`: the parameter is a type. -/
def decRT : RT :=
  .mu (List.cons (List.cons (``Decidable.intro, List.cons .erased (List.cons boolRT (List.cons .top []))) []) []) 0

/-- The body of a constant, through constants that are only another name. -/
def bodyVia (lenv : GlobalDeclarations) : Nat → Kername → Option LBTerm
  | 0, _ => none
  | n + 1, kn => match (lookupConst lenv kn).bind (·.cst_body) with
    | some (.const kn') => bodyVia lenv n kn'
    | r => r

section Terms

def caseN (d z s : LBTerm) : LBTerm :=
  .case (Middle.AllProg.natIndP', 0) d (List.cons ([], z) (List.cons (List.cons .anon [], s) []))
def fix1 (nm : String) (arity rarg : Nat) (b : LBTerm) : LBTerm :=
  let rec lams : Nat → LBTerm
    | 0 => b
    | n + 1 => .lambda .anon (lams n)
  .fix (List.cons ⟨.named nm, lams arity, rarg⟩ []) 0
def ap2 (f a b : LBTerm) : LBTerm := .app (.app f a) b

/-- `x + y`, by recursion on `y`. -/
def addT : LBTerm := fix1 "_add" 2 1 (caseN (.bvar 0) (.bvar 1) (nS (ap2 (.bvar 3) (.bvar 2) (.bvar 0))))
/-- `n / 2`. -/
def halfT : LBTerm := fix1 "_half" 1 0 (caseN (.bvar 0) nZ (caseN (.bvar 0) nZ (nS (.app (.bvar 3) (.bvar 0)))))
def shiftRightT : LBTerm := fix1 "_shr" 2 1 (caseN (.bvar 0) (.bvar 1) (.app halfT (ap2 (.bvar 3) (.bvar 2) (.bvar 0))))
def shiftLeftT : LBTerm := fix1 "_shl" 2 1
  (caseN (.bvar 0) (.bvar 1) (.letIn .anon (ap2 (.bvar 3) (.bvar 2) (.bvar 0)) (ap2 addT (.bvar 0) (.bvar 0))))
def predT : LBTerm := .lambda .anon (caseN (.bvar 0) nZ (.bvar 0))
def subT : LBTerm := fix1 "_sub" 2 1 (caseN (.bvar 0) (.bvar 1) (.app predT (ap2 (.bvar 3) (.bvar 2) (.bvar 0))))
def mulT : LBTerm := fix1 "_mul" 2 1 (caseN (.bvar 0) nZ (ap2 addT (ap2 (.bvar 3) (.bvar 2) (.bvar 0)) (.bvar 2)))

end Terms

def ofBody (g : Name) : Option LBTerm :=
  if g == ``Nat.add then some addT
  else if g == ``Nat.sub then some subT
  else if g == ``Nat.mul then some mulT
  else if g == ``Nat.pred then some predT
  else if g == ``Nat.shiftLeft then some shiftLeftT
  else if g == ``Nat.shiftRight then some shiftRightT
  else none

/-- The λ□ function of a builtin. A body that is an application (`Nat.lor := Nat.bitwise Bool.or`) is evaluated: a
fixpoint on its first arguments. -/
def builtinTerm (lenv : GlobalDeclarations) (g : Name) : Option LBTerm :=
  match bodyVia lenv 8 (toKername g) with
  | some (.app u v) => evalN 200 lenv (.app u v)
  | some b => some b
  | none => ofBody g

def pv (i : Nat) : FVarId := ⟨.num (.str .anonymous "_param") i⟩

def builtinArity (g : Name) : Nat := if g == ``Nat.pred || g == ``Nat.log2 then 1 else 2

def builtinRes (g : Name) : RT :=
  if g == ``Nat.beq || g == ``Nat.ble || g == ``Nat.blt then boolRT
  else if g == ``Nat.decEq || g == ``Nat.decLt || g == ``Nat.decLe then decRT
  else .nat

/-! **The body of a builtin is tested**. The table reads the body of `Nat.add` from the environment that is
checked. Without a test an environment with another body for `Nat.add` is accepted, and the table is not sound
(`Sound.lean`, `table_old_false`). `pkN` is the test of `klSimE`, with its soundness proofs (`pkN_bin`, `pkN_bool`). -/

/-- `λ n m. Decidable.intro □ (ble n m) □`, with a tested `ble`. -/
def decLeB (T : Tab) (kn : Kername) : Bool :=
  match (lookupConst T.lenv kn).bind (·.cst_body) with
  | some (.lambda _ (.lambda _ (.app (.app (.app (.construct i 0 []) .box)
      (.app (.app (.const k) (.bvar 1)) (.bvar 0))) .box))) =>
    iidEq i AsmNat.decInd && Middle.KlSim.bleRunB T.lenv k ``Nat.ble && Middle.KlSim.decValB T
  | _ => false

/-- `λ n m. decLe (S n) m`, with a tested `decLe`. -/
def decLtB (T : Tab) (kn : Kername) : Bool :=
  match (lookupConst T.lenv kn).bind (·.cst_body) with
  | some (.lambda _ (.lambda _ (.app (.app (.const k) (.app (.construct i 1 []) (.bvar 1))) (.bvar 0)))) =>
    iidEq i Middle.AllProg.natIndP' && decLeB T k
  | _ => false

/-- The builtins with a test that has, or can have, a soundness proof from those of `klSimE`. -/
def testedNames : List Name :=
  List.cons ``Nat.add <| List.cons ``Nat.sub <| List.cons ``Nat.mul <| List.cons ``Nat.div <| List.cons ``Nat.mod <|
  List.cons ``Nat.pow <| List.cons ``Nat.beq <| List.cons ``Nat.ble <| List.cons ``Nat.decEq <| List.cons ``Nat.decLe <|
  List.cons ``Nat.decLt []

/-- The test of the body that the environment has for the builtin `g`; without a body the table has its own λ□ term.
`pred`, `log2`, `gcd`, `land`, `lor`, `xor`, `blt` and the shifts have the test `eqTest` (`NatTests.lean`);
`strict = false` lets them pass without it. -/
def bodyOK (strict : Bool) (T : Tab) (g : Name) : Bool :=
  if (bodyVia T.lenv 8 (toKername g)).isNone then (ofBody g).isSome
  else if g == ``Nat.decLe then decLeB T (toKername g)
  else if g == ``Nat.decLt then decLtB T (toKername g)
  else if testedNames.contains g then Middle.KlSim.pkN T.lenv T.P (toKername g) g
  else !strict || (match builtinTerm T.lenv g with
    | some b => eqTest T g (bodyVia T.lenv 8 (toKername g)) b
    | none => false)

/-- The λ□ function of a builtin, after the test. -/
def testedTerm (strict : Bool) (T : Tab) (g : Name) : Option LBTerm :=
  if bodyOK strict T g then builtinTerm T.lenv g else none

/-- The entries of the builtins (`C0`). A builtin that the program declares itself has none. -/
def tableEnts (strict : Bool) (T : Tab) : Array Ent :=
  let s : Array Ent :=
    #[{ g := ``Nat.succ, ps := List.cons (pv 0) [], As := List.cons .nat [], B := .nat, t := nS (.fvar (pv 0)) }]
  builtinNames.foldl (init := s) fun a g =>
    if (T.P.decl? g).isSome || (T.P.ctor? g).isSome || !bodyOK strict T g then a else
    match builtinTerm T.lenv g with
    | some b =>
      let ps := (List.range (builtinArity g)).map pv
      a.push { g, ps, As := ps.map fun _ => .nat, B := builtinRes g, t := mkApps b (ps.map .fvar) }
    | none => a

/-- The entries of the search, and those with a test. -/
def builtinEnts : Tab → Array Ent := tableEnts false
def provedEnts : Tab → Array Ent := tableEnts true

/-- The lemmas for the constant folding: powers of two up to `2 ^ 8`, and the units that λ□ evaluation does not
remove (its recursion is on the second argument). -/
def tableLems (strict : Bool) (T : Tab) : Array Lem := Id.run do
  let num := LM.Init.numL T.iid
  let p : LBTerm := .fvar (pv 0)
  let ps := List.cons (pv 0) []
  let mut a : Array Lem := #[]
  let tm := testedTerm strict T
  for k in List.range 9 do
    let two := num (2 ^ k)
    if k > 0 then
      if let some d := tm ``Nat.div then
        if let some s := tm ``Nat.shiftRight then a := a.push ⟨ps, ap2 d p two, ap2 s p (num k)⟩
      if let some d := tm ``Nat.mul then
        if let some s := tm ``Nat.shiftLeft then
          a := a.push ⟨ps, ap2 d p two, ap2 s p (num k)⟩
          a := a.push ⟨ps, ap2 d two p, ap2 s p (num k)⟩
  if let some b := tm ``Nat.add then
    a := a.push ⟨ps, ap2 b nZ p, p⟩
    a := a.push ⟨ps, ap2 b p nZ, p⟩
    a := a.push ⟨ps, nS p, ap2 b p (num 1)⟩
    a := a.push ⟨ps, ap2 b (num 1) p, nS p⟩
  if let some b := tm ``Nat.mul then
    a := a.push ⟨ps, ap2 b nZ p, nZ⟩
    a := a.push ⟨ps, ap2 b p nZ, nZ⟩
    a := a.push ⟨ps, ap2 b (num 1) p, p⟩
    a := a.push ⟨ps, ap2 b p (num 1), p⟩
  if let some b := tm ``Nat.sub then
    a := a.push ⟨ps, ap2 b nZ p, nZ⟩
    a := a.push ⟨ps, ap2 b p nZ, p⟩
  if let some b := tm ``Nat.div then
    a := a.push ⟨ps, ap2 b p (num 1), p⟩
  return a

def natLems : Tab → Array Lem := tableLems false
def provedLems : Tab → Array Lem := tableLems true

/-! ## Tests of the tables -/

/-- A λ□ value and an LCNF value of a number, `Bool` or `Decidable`. -/
def sameVal (cn : InductiveId → Nat → Option Name) : Nat → LBTerm → Val → Bool
  | 0, _, _ => false
  | _ + 1, v, .nat n => teq v (LM.Init.numL Middle.AllProg.natIndP' n)
  | _ + 1, .box, .erased => true
  | f + 1, v, .ctor c ws => match spine v [] with
    | (.construct ind i [], vs) => cn ind i == some c && vs.length == ws.length &&
        (vs.zip ws).all fun (v, w) => sameVal cn f v w
    | _ => false
  | _, _, _ => false

/-- Every entry and every lemma on numbers up to `m`; the list has the failures. -/
def testTables (T : Tab) (m : Nat) : List String :=
  let num := LM.Init.numL T.iid
  let args : Nat → List (List Nat) := fun
    | 1 => (List.range (m + 1)).map (List.cons · [])
    | _ => (List.range (m + 1)).flatMap fun a => (List.range (m + 1)).map fun b => List.cons a (List.cons b [])
  let e := (builtinEnts T).toList.flatMap fun e => (args e.ps.length).filterMap fun ns =>
    let w := (T.P.prim? e.g).bind fun (_, f) => f (ns.map .nat)
    match evalN 3000 T.lenv (fsub (e.ps.zip (ns.map num)) e.t), w with
    | some v, some w => if sameVal T.cn 5 v w then none else some s!"{e.g} {ns}: another value"
    | none, _ => some s!"{e.g} {ns}: no λ□ value"
    | _, none => some s!"{e.g} {ns}: no LCNF value"
  let l := (natLems T).toList.zipIdx.flatMap fun (l, i) => (List.range (m + 1)).filterMap fun n =>
    let θ := l.ps.map fun p => (p, num n)
    match evalN 3000 T.lenv (fsub θ l.s), evalN 3000 T.lenv (fsub θ l.s') with
    | some v, some v' => if teq v v' then none else some s!"lemma {i} at {n}"
    | none, _ => some s!"lemma {i} at {n}: left side has no value"
    | _, none => some s!"lemma {i} at {n}: right side has no value"
  e ++ l

end LcnfGen
