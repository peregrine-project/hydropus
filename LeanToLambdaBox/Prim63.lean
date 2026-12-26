import LeanToLambdaBox.Basic

/-!
# The builtins as λ□ definitions over primitive 63-bit integers (`realize := .prim63`)

Under `nat := .machine` and `extern := .preferAxiom` the eraser leaves the `@[extern]` operations
on `Nat` and `Int` as λ□ axioms; the C and OCaml backends realise them through remapped constants
(`scripts/diff3/remap-*.sexp`), and the Wasm backend, which takes no remapped constants, cannot run
such a program. With `realize := .prim63`, `#erase` and `#erase_lcnf` replace each of these axioms
by a λ□ definition over Rocq's `PrimInt63` operations (λ□ axioms named
`Corelib.Numbers.Cyclic.Int63.PrimInt63.<op>`, the kernames that CertiRocq implements: C
`prim_int63.c`, Wasm `LambdaANF_to_Wasm_primints.v`; for the OCaml backend the harness gives an
OCaml implementation). Only the unsigned operations `add sub mul div mod land lor lxor lsl lsr eqb
ltb leb` are used, since the Wasm backend implements no signed operation.

## Semantics

A `Nat` is a primitive integer, i.e. a number in `[0, 2^63)`; the operations are those of
`natPrims63` (`proof/LcnfProof/Sim/Fragment.lean`, the builtins of the LCNF correctness theorem):
on arguments below `2^63` whose exact result is below `2^63` the definition below returns that
result (`Nat.sub` truncates at 0, `x / 0 = 0`, `x % 0 = x`, a shift by 63 or more gives 0, as in
Lean); where `natPrims63` is stuck (a result `≥ 2^63`) the definition returns the result modulo
`2^63` (a run that `natPrims63` does not cover). A comparison returns the primitive boolean, which
CertiRocq represents as the nullary constructor of ordinal 0 (false) or 1 (true)
(`true_ord`/`false_ord` in `LambdaANF_to_Wasm_primints.v`, `mk_bool` in `prim_int63.c`), the
representation of Lean's `Bool`; the definitions therefore return it as a `Bool`, and a
`Decidable` is `Decidable.intro □ b □`.

An `Int` is a primitive integer read as a signed (two's complement) 63-bit number, in
`[-2^62, 2^62)`. `Int.ofNat n` is `n`, `Int.negSucc n` is `-(n + 1)`, `Int.add/sub/mul/neg` are
modular, the comparisons are signed (by flipping bit 62, `x <ₛ y ↔ x ⊕ 2^62 <ᵤ y ⊕ 2^62`),
`Int.ediv`/`Int.emod` are Euclidean (`Int.ediv x 0 = 0`, `Int.emod x 0 = x`) and
`Int.div`/`Int.mod` (`Int.tdiv`/`Int.tmod`) round toward zero, computed on absolute values with
the unsigned division. These agree with `Int` when the arguments and the exact result lie in
`[-2^62, 2^62)`, and a `Nat` converted by `Int.ofNat` is below `2^62`. The translation of a
`casesOn` on `Int` under `nat := .machine` tests the sign with `Nat.ble 0 n`, which is always true
for an unsigned comparison; `fixIntCases` rewrites that test to a signed one.
-/

namespace Erasure.Prim63

def primMP : ModPath := .MPfile ["PrimInt63", "Int63", "Cyclic", "Numbers", "Corelib"]

/-- The unsigned operations of `PrimInt63` that the definitions use. -/
def primOps : List String :=
  ["add", "sub", "mul", "div", "mod", "land", "lor", "lxor", "lsl", "lsr", "eqb", "ltb", "leb"]

def boolKn : Kername := rootKername "Bool"
def decKn : Kername := rootKername "Decidable"
def boolId : InductiveId := ⟨boolKn, 0⟩
def decId : InductiveId := ⟨decKn, 0⟩

def op (s : String) : LBTerm := .const ⟨primMP, s⟩
def op2 (s : String) (a b : LBTerm) : LBTerm := .app (.app (op s) a) b
def lit (n : Nat) : LBTerm := .prim ⟨.primInt, BitVec.ofNat 63 n⟩
def v (i : Nat) : LBTerm := .bvar i
def lam (x : String) (b : LBTerm) : LBTerm := .lambda (.named x) b
def lam2 (x y : String) (b : LBTerm) : LBTerm := lam x (lam y b)
def letIn (x : String) (a b : LBTerm) : LBTerm := .letIn (.named x) a b
/-- `if c then t else e`, for `c` a primitive boolean (a `Bool`). -/
def ite (c t e : LBTerm) : LBTerm := .case (boolId, 0) c [([], e), ([], t)]
def decide (b : LBTerm) : LBTerm := .app (.app (.app (.construct decId 0 []) .box) b) .box
/-- A recursive function of the given parameters (`body` sees the function as the variable
after the parameters: `v params.length`). -/
def fix1 (name : String) (params : List String) (body : LBTerm) : LBTerm :=
  .fix [{ name := .named name, body := params.foldr lam body, principalArgIdx := params.length - 1 }] 0

/-- `2 ^ 62`: the sign bit of a signed 63-bit integer, computed as `1 <<< 62` (Peregrine reads a
primitive integer literal as a signed 63-bit number, at most `2 ^ 62 - 1`). -/
def signBit : LBTerm := op2 "lsl" (lit 1) (lit 62)
/-- Signed comparisons by flipping the sign bit. -/
def ltS (a b : LBTerm) : LBTerm := op2 "ltb" (op2 "lxor" a signBit) (op2 "lxor" b signBit)
def leS (a b : LBTerm) : LBTerm := op2 "leb" (op2 "lxor" a signBit) (op2 "lxor" b signBit)
def neg (a : LBTerm) : LBTerm := op2 "sub" (lit 0) a
/-- `|a|`, as an unsigned number (`|-2^62| = 2^62`). `a` must be a variable (used twice). -/
def absS (a : LBTerm) : LBTerm := ite (ltS a (lit 0)) (neg a) a

/-- `Nat` builtins, binary, over the variables `v 1` (first argument) and `v 0`. -/
def natBodies : List (String × LBTerm) :=
  let b2 (f : LBTerm → LBTerm → LBTerm) := lam2 "a" "b" (f (v 1) (v 0))
  [ ("add", b2 (op2 "add")), ("mul", b2 (op2 "mul")), ("div", b2 (op2 "div")),
    ("mod", b2 (op2 "mod")), ("land", b2 (op2 "land")), ("lor", b2 (op2 "lor")),
    ("xor", b2 (op2 "lxor")), ("shiftLeft", b2 (op2 "lsl")), ("shiftRight", b2 (op2 "lsr")),
    ("sub", b2 fun a b => ite (op2 "leb" b a) (op2 "sub" a b) (lit 0)),
    ("beq", b2 (op2 "eqb")), ("blt", b2 (op2 "ltb")), ("ble", b2 (op2 "leb")),
    ("decEq", b2 fun a b => decide (op2 "eqb" a b)),
    ("decLt", b2 fun a b => decide (op2 "ltb" a b)),
    ("decLe", b2 fun a b => decide (op2 "leb" a b)),
    ("pred", lam "a" (ite (op2 "eqb" (v 0) (lit 0)) (lit 0) (op2 "sub" (v 0) (lit 1)))),
    -- pow a b = if b = 0 then 1 else a * pow a (b - 1)
    ("pow", fix1 "pow" ["a", "b"]
      (ite (op2 "eqb" (v 0) (lit 0)) (lit 1)
        (op2 "mul" (v 1) (.app (.app (v 2) (v 1)) (op2 "sub" (v 0) (lit 1)))))),
    -- gcd a b = if b = 0 then a else gcd b (a % b)
    ("gcd", fix1 "gcd" ["a", "b"]
      (ite (op2 "eqb" (v 0) (lit 0)) (v 1)
        (.app (.app (v 2) (v 0)) (op2 "mod" (v 1) (v 0))))),
    -- log2 a = if a < 2 then 0 else 1 + log2 (a >>> 1)
    ("log2", fix1 "log2" ["a"]
      (ite (op2 "ltb" (v 0) (lit 2)) (lit 0)
        (op2 "add" (lit 1) (.app (v 1) (op2 "lsr" (v 0) (lit 1)))))) ]

/-- The Euclidean remainder of `a` (`v 1`) by `b` (`v 0`): `r = |a| mod |b|`, and for `a < 0`,
`|b| - r` unless `r = 0`. With `b = 0`: `|a| mod 0 = |a|`, so `a` (for `a < 0`, `0 - |a| = a`). -/
def emodBody : LBTerm :=
  letIn "r" (op2 "mod" (absS (v 1)) (absS (v 0)))
    -- under r: a = v 2, b = v 1, r = v 0
    (ite (ltS (v 2) (lit 0))
      (ite (op2 "eqb" (v 0) (lit 0)) (lit 0)
        (ite (op2 "eqb" (v 1) (lit 0)) (neg (v 0)) (op2 "sub" (absS (v 1)) (v 0))))
      (v 0))

/-- `if c₁ = c₂ then t else e` for two primitive booleans (not compared with `eqb`, which in
Wasm reads its arguments as boxed integers). -/
def iteSame (c₁ c₂ t e : LBTerm) : LBTerm := ite c₁ (ite c₂ t e) (ite c₂ e t)

/-- `Int` builtins. -/
def intBodies : List (String × LBTerm) :=
  let b2 (f : LBTerm → LBTerm → LBTerm) := lam2 "a" "b" (f (v 1) (v 0))
  [ ("ofNat", lam "n" (v 0)),
    ("negSucc", lam "n" (neg (op2 "add" (v 0) (lit 1)))),
    ("neg", lam "a" (neg (v 0))),
    ("add", b2 (op2 "add")), ("sub", b2 (op2 "sub")), ("mul", b2 (op2 "mul")),
    ("decEq", b2 fun a b => decide (op2 "eqb" a b)),
    ("decLt", b2 fun a b => decide (ltS a b)),
    ("decLe", b2 fun a b => decide (leS a b)),
    ("blt", b2 ltS), ("ble", b2 leS),
    ("natAbs", lam "a" (absS (v 0))),
    ("toNat", lam "a" (ite (ltS (v 0) (lit 0)) (lit 0) (v 0))),
    ("emod", lam2 "a" "b" emodBody),
    -- ediv a b = (a - emod a b) / b, an exact division, signed: |n| / |b| with the sign of n * b
    ("ediv", lam2 "a" "b"
      (letIn "n" (op2 "sub" (v 1) (.app (.app (lam2 "a" "b" emodBody) (v 1)) (v 0)))
        -- under n: a = v 2, b = v 1, n = v 0
        (letIn "q" (op2 "div" (absS (v 0)) (absS (v 1)))
          -- under q: b = v 2, n = v 1, q = v 0
          (iteSame (ltS (v 1) (lit 0)) (ltS (v 2) (lit 0)) (v 0) (neg (v 0)))))),
    -- tdiv/tmod (`Int.div`/`Int.mod`): toward zero
    ("div", lam2 "a" "b"
      (letIn "q" (op2 "div" (absS (v 1)) (absS (v 0)))
        (iteSame (ltS (v 2) (lit 0)) (ltS (v 1) (lit 0)) (v 0) (neg (v 0))))),
    ("mod", lam2 "a" "b"
      (letIn "r" (op2 "mod" (absS (v 1)) (absS (v 0)))
        (ite (ltS (v 2) (lit 0)) (neg (v 0)) (v 0)))) ]
  |>.flatMap fun (s, b) =>
    -- `Int.div`/`Int.mod` round toward zero, as `Int.tdiv`/`Int.tmod`
    if s == "div" then [(s, b), ("tdiv", b)] else if s == "mod" then [(s, b), ("tmod", b)] else [(s, b)]


/-! ## Arrays

CertiRocq does not translate MetaRocq's primitive arrays (`trans_prim_val` of
`LambdaBox_to_LambdaANF/common.v` returns `None` for `primArrayModel`), so an `Array α` is a
persistent Braun tree: `Arr.mk n t`, with `n` the size and `t` a tree of the `n` elements
(`Tree.leaf`, `Tree.node x l r`), where index 0 is the root, an odd index `i` is index `i / 2`
of `l` and an even index `i > 0` is index `i / 2 - 1` of `r`. Reading and writing an index take
O(log n) steps; `push` writes index `n`, which is the next free leaf of a Braun tree of size `n`.
The operations have Lean's functional semantics. An update builds a new path and never modifies
its argument: without information on sharing every update copies (O(log n) nodes), where Lean
updates an unshared array in place. Out of bounds, `get!` returns the `Inhabited` default (Lean
also reports a panic) and `set!` returns the array unchanged; the operations with a proof of
bounds are not called out of bounds. Indices (`Nat`, `USize`) are primitive integers. -/

/-- Terms with named variables, abstracted into de Bruijn indices (`toBvar`). -/
def x (s : String) : LBTerm := .fvar ⟨.mkSimple s⟩
def L (s : String) (b : LBTerm) : LBTerm := .lambda (.named s) (toBvar ⟨.mkSimple s⟩ 0 b)
def Ls (ss : List String) (b : LBTerm) : LBTerm := ss.foldr L b
def Let (s : String) (a b : LBTerm) : LBTerm := .letIn (.named s) a (toBvar ⟨.mkSimple s⟩ 0 b)
/-- A recursive function `f ps := b`, where `b` mentions `f` as `x f`. -/
def Fix (f : String) (ps : List String) (b : LBTerm) : LBTerm :=
  .fix [{ name := .named f, body := toBvar ⟨.mkSimple f⟩ 0 (Ls ps b),
          principalArgIdx := ps.length - 1 }] 0
def ap (f : LBTerm) (as : List LBTerm) : LBTerm := as.foldl .app f
/-- A case with named binders per alternative. -/
def Case (ind : InductiveId) (np : Nat) (d : LBTerm) (alts : List (List String × LBTerm)) : LBTerm :=
  .case (ind, np) d (alts.map fun (bs, b) =>
    (bs.map .named, (bs.reverse.zipIdx.foldl (fun b (s, i) => toBvar ⟨.mkSimple s⟩ i b) b)))

def treeKn : Kername := rootKername "LeanToLambdaBox.Prim63.Tree"
def arrKn : Kername := rootKername "LeanToLambdaBox.Prim63.Arr"
def listKn : Kername := rootKername "List"
def inhKn : Kername := rootKername "Inhabited"
def treeId : InductiveId := ⟨treeKn, 0⟩
def arrId : InductiveId := ⟨arrKn, 0⟩
def listId : InductiveId := ⟨listKn, 0⟩

def leaf : LBTerm := .construct treeId 0 []
def node (y l r : LBTerm) : LBTerm := ap (.construct treeId 1 []) [y, l, r]
def arr (n t : LBTerm) : LBTerm := ap (.construct arrId 0 []) [n, t]
def asize (a : LBTerm) : LBTerm := .proj ⟨arrId, 0, 0⟩ a
def atree (a : LBTerm) : LBTerm := .proj ⟨arrId, 0, 1⟩ a
def cons (h t : LBTerm) : LBTerm := ap (.construct listId 1 []) [.box, h, t]
def nil : LBTerm := ap (.construct listId 0 []) [.box]
def isOdd (i : LBTerm) : LBTerm := op2 "eqb" (op2 "land" i (lit 1)) (lit 1)
def half (i : LBTerm) : LBTerm := op2 "lsr" i (lit 1)

/-- `get t i`: the element at index `i` (□ if absent). -/
def treeGet : LBTerm :=
  Fix "get" ["t", "i"] <| Case treeId 0 (x "t")
    [([], .box),
     (["y", "l", "r"], ite (op2 "eqb" (x "i") (lit 0)) (x "y")
        (ite (isOdd (x "i")) (ap (x "get") [x "l", half (x "i")])
          (ap (x "get") [x "r", op2 "sub" (half (x "i")) (lit 1)])))]

/-- `upd t i v`: the tree with `v` at index `i`; at a leaf, a new node (index `n` of a tree of size
`n` is a leaf). -/
def treeUpd : LBTerm :=
  Fix "upd" ["t", "i", "v"] <| Case treeId 0 (x "t")
    [([], node (x "v") leaf leaf),
     (["y", "l", "r"], ite (op2 "eqb" (x "i") (lit 0)) (node (x "v") (x "l") (x "r"))
        (ite (isOdd (x "i")) (node (x "y") (ap (x "upd") [x "l", half (x "i"), x "v"]) (x "r"))
          (node (x "y") (x "l") (ap (x "upd") [x "r", op2 "sub" (half (x "i")) (lit 1), x "v"]))))]

/-- `tget` and `tupd` are global constants, so that the array operations call them instead of
building their fixpoints at each call. -/
def tgetKn : Kername := rootKername "LeanToLambdaBox.Prim63.tget"
def tupdKn : Kername := rootKername "LeanToLambdaBox.Prim63.tupd"
def tget : LBTerm := .const tgetKn
def tupd : LBTerm := .const tupdKn
def get (a i : LBTerm) : LBTerm := ap tget [atree a, i]
def setA (a i v : LBTerm) : LBTerm := arr (asize a) (ap tupd [atree a, i, v])
def push (a v : LBTerm) : LBTerm := arr (op2 "add" (asize a) (lit 1)) (ap tupd [atree a, asize a, v])
def empty : LBTerm := arr (lit 0) leaf

def arrayBodies : List (String × LBTerm) :=
  [ ("mkEmpty", Ls ["α", "c"] empty), ("emptyWithCapacity", Ls ["α", "c"] empty),
    ("empty", L "α" empty),
    ("size", Ls ["α", "a"] (asize (x "a"))),
    ("push", Ls ["α", "a", "v"] (push (x "a") (x "v"))),
    ("getInternal", Ls ["α", "a", "i", "h"] (get (x "a") (x "i"))),
    ("uget", Ls ["α", "a", "i", "h"] (get (x "a") (x "i"))),
    ("get_u33Internal", Ls ["α", "inst", "a", "i"]
      (ite (op2 "ltb" (x "i") (asize (x "a"))) (get (x "a") (x "i"))
        (.proj ⟨⟨inhKn, 0⟩, 1, 0⟩ (x "inst")))),
    ("set", Ls ["α", "a", "i", "v", "h"] (setA (x "a") (x "i") (x "v"))),
    ("uset", Ls ["α", "a", "i", "v", "h"] (setA (x "a") (x "i") (x "v"))),
    ("set_u33", Ls ["α", "a", "i", "v"]
      (ite (op2 "ltb" (x "i") (asize (x "a"))) (setA (x "a") (x "i") (x "v")) (x "a"))),
    ("setIfInBounds", Ls ["α", "a", "i", "v"]
      (ite (op2 "ltb" (x "i") (asize (x "a"))) (setA (x "a") (x "i") (x "v")) (x "a"))),
    ("swap", Ls ["α", "a", "i", "j", "hi", "hj"]
      (Let "p" (get (x "a") (x "i")) (Let "q" (get (x "a") (x "j"))
        (arr (asize (x "a")) (ap tupd [ap tupd [atree (x "a"), x "i", x "q"], x "j", x "p"]))))),
    -- `Array.mk l`: the elements of the list pushed in order
    ("mk", Ls ["α", "l"] (ap (Fix "go" ["acc", "l"] (Case listId 1 (x "l")
        [([], x "acc"), (["h", "t"], ap (x "go") [push (x "acc") (x "h"), x "t"])])) [empty, x "l"])),
    -- `Array.toList a`: the elements from the last one, consed
    ("toList", Ls ["α", "a"] (ap (Fix "go" ["i", "acc"]
        (ite (op2 "eqb" (x "i") (lit 0)) (x "acc")
          (Let "k" (op2 "sub" (x "i") (lit 1)) (ap (x "go") [x "k", cons (get (x "a") (x "k")) (x "acc")]))))
        [asize (x "a"), nil])),
    ("replicate", Ls ["α", "n", "v"] (ap (Fix "go" ["k", "acc"]
        (ite (op2 "eqb" (x "k") (lit 0)) (x "acc")
          (ap (x "go") [op2 "sub" (x "k") (lit 1), push (x "acc") (x "v")])))
        [x "n", empty])) ]

/-- `USize` as a primitive integer: agrees with `USize` on values and results below `2^63` (no
wraparound modulo `2^64`). -/
def usizeBodies : List (String × LBTerm) :=
  let b2 (f : LBTerm → LBTerm → LBTerm) := Ls ["a", "b"] (f (x "a") (x "b"))
  [ ("ofNat", L "n" (x "n")), ("toNat", L "n" (x "n")), ("ofNatLT", Ls ["n", "h"] (x "n")),
    ("ofNatCore", Ls ["n", "h"] (x "n")),
    ("add", b2 (op2 "add")), ("sub", b2 (op2 "sub")), ("mul", b2 (op2 "mul")),
    ("div", b2 (op2 "div")), ("mod", b2 (op2 "mod")),
    ("decEq", b2 fun a b => decide (op2 "eqb" a b)),
    ("decLt", b2 fun a b => decide (op2 "ltb" a b)),
    ("decLe", b2 fun a b => decide (op2 "leb" a b)) ]

def treeDecl : GlobalDecl :=
  let b : OneInductiveBody :=
    { name := "LeanToLambdaBox.Prim63.Tree", propositional := false,
      ctors := [⟨"Tree.leaf", 0⟩, ⟨"Tree.node", 3⟩], projs := [] }
  .inductiveDecl { npars := 0, bodies := [b] }

def arrDecl : GlobalDecl :=
  let b : OneInductiveBody :=
    { name := "LeanToLambdaBox.Prim63.Arr", propositional := false,
      ctors := [⟨"Arr.mk", 2⟩], projs := [⟨"size"⟩, ⟨"tree"⟩] }
  .inductiveDecl { npars := 0, bodies := [b] }

def listDecl : GlobalDecl :=
  let b : OneInductiveBody :=
    { name := "List", propositional := false, ctors := [⟨"List.nil", 0⟩, ⟨"List.cons", 2⟩], projs := [] }
  .inductiveDecl { npars := 1, bodies := [b] }

def inhDecl : GlobalDecl :=
  let b : OneInductiveBody :=
    { name := "Inhabited", propositional := false, ctors := [⟨"Inhabited.mk", 1⟩], projs := [⟨"0"⟩] }
  .inductiveDecl { npars := 1, bodies := [b] }

/-- The definitions, by kername. -/
def bodies : List (Kername × LBTerm) :=
  natBodies.map (fun (s, b) => (⟨.MPdot (.MPfile []) "Nat", s⟩, b)) ++
  intBodies.map (fun (s, b) => (⟨.MPdot (.MPfile []) "Int", s⟩, b)) ++
  -- `Quot.mk α r a` and `Quot.lcInv α r q`: the identity on the third argument (Lean's runtime
  -- represents a quotient by its representative), as in the route with remapped constants
  ["mk", "lcInv"].map (fun s => (⟨.MPdot (.MPfile []) "Quot", s⟩, lam "α" (lam2 "r" "a" (v 0)))) ++
  arrayBodies.map (fun (s, b) => (⟨.MPdot (.MPfile []) "Array", s⟩, b)) ++
  usizeBodies.map (fun (s, b) => (⟨.MPdot (.MPfile []) "USize", s⟩, b))

def boolDecl : GlobalDecl :=
  let b : OneInductiveBody :=
    { name := "Bool", propositional := false, ctors := [⟨"Bool.false", 0⟩, ⟨"Bool.true", 0⟩], projs := [] }
  .inductiveDecl { npars := 0, bodies := [b] }

def decDecl : GlobalDecl :=
  let b : OneInductiveBody :=
    { name := "Decidable", propositional := false, ctors := [⟨"Decidable.intro", 2⟩], projs := [⟨"0"⟩, ⟨"1"⟩] }
  .inductiveDecl { npars := 1, bodies := [b] }

def natBleKn : Kername := ⟨.MPdot (.MPfile []) "Nat", "ble"⟩
def intNegKn : Kername := ⟨.MPdot (.MPfile []) "Int", "neg"⟩

partial def mentions (k : Kername) : LBTerm → Bool
  | .const k' => k' == k
  | .lambda _ b => mentions k b
  | .letIn _ a b | .app a b => mentions k a || mentions k b
  | .construct _ _ as => as.any (mentions k)
  | .case _ d alts => mentions k d || alts.any (mentions k ·.2)
  | .proj _ e => mentions k e
  | .fix ds _ => ds.any (mentions k ·.body)
  | _ => false

/-- The translation of a `casesOn` on `Int` under `nat := .machine` (`#erase`: `visitCasesOn`,
`#erase_lcnf`: `casesTerm`) is `case (Nat.ble 0 x) of [Int.negSucc branch, which applies `Int.neg`;
Int.ofNat branch]`: the sign test of a representation by unbounded integers. On primitive
integers `Nat.ble` is unsigned, so the test becomes the signed `0 ≤ₛ x`. Only this pattern is
rewritten (a `Bool` case on `Nat.ble 0 x` whose first branch mentions `Int.neg`); for a `Nat`
below `2 ^ 62` both tests are true. -/
partial def fixIntCases : LBTerm → LBTerm
  | .case (ind, np) d alts =>
    let alts := alts.map fun (bs, b) => (bs, fixIntCases b)
    match d, alts with
    | .app (.app (.const k) (.prim ⟨.primInt, z⟩)) x, [neg, nonneg] =>
      if k == natBleKn && z == 0 && ind.mutualBlockName == boolKn && mentions intNegKn neg.2 then
        .case (ind, np) (leS (lit 0) (fixIntCases x)) [neg, nonneg]
      else .case (ind, np) (fixIntCases d) alts
    | _, _ => .case (ind, np) (fixIntCases d) alts
  | .lambda n b => .lambda n (fixIntCases b)
  | .letIn n a b => .letIn n (fixIntCases a) (fixIntCases b)
  | .app a b => .app (fixIntCases a) (fixIntCases b)
  | .construct i c as => .construct i c (as.map fixIntCases)
  | .proj p e => .proj p (fixIntCases e)
  | .fix ds i => .fix (ds.map fun d => { d with body := fixIntCases d.body }) i
  | e => e

/-- Replace the axioms of `bodies` by their definitions, and declare, before every other
declaration, the `PrimInt63` axioms, the inductives of the arrays and the inductives that the
definitions use (`Bool`, `Decidable`, `List`, `Inhabited`): those of the program are moved there
(an inductive declaration depends on no other declaration), the missing ones are added. -/
def realize (decls : GlobalDeclarations) : GlobalDeclarations :=
  let decls := decls.map fun (kn, d) =>
    match d with
    | .constantDecl ⟨none⟩ =>
      match bodies.find? (·.1 == kn) with
      | some (_, b) => (kn, .constantDecl ⟨some b⟩)
      | none => (kn, d)
    | .constantDecl ⟨some b⟩ => (kn, .constantDecl ⟨some (fixIntCases b)⟩)
    | _ => (kn, d)
  let used : List (Kername × GlobalDecl) :=
    [(inhKn, inhDecl), (listKn, listDecl), (decKn, decDecl), (boolKn, boolDecl)]
  let moved := used.map fun (k, d) => (k, ((decls.find? (·.1 == k)).map (·.2)).getD d)
  let decls := decls.filter fun (k, _) => !used.any (·.1 == k)
  let base : GlobalDeclarations :=
    [(tupdKn, .constantDecl ⟨some treeUpd⟩), (tgetKn, .constantDecl ⟨some treeGet⟩),
     (arrKn, arrDecl), (treeKn, treeDecl)] ++ moved ++
    (primOps.reverse.map fun s => ((⟨primMP, s⟩ : Kername), .constantDecl ⟨none⟩))
  decls ++ base

def realizeProgram : ASTType → ASTType
  | .untyped decls t => .untyped (realize decls) (t.map fixIntCases)

end Erasure.Prim63
