import Middle.LcnfCert.Table

/-!
# Hand-written certificates for wrong pairs

Each `#guard` with `refused` is a pair of programs with different results (or an entry that must not be usable) and the
certificate that comes closest to a derivation. Each has a correct neighbour that is `accepted`, so a refusal is not caused by a
mistake in the certificate elsewhere. The checks run with the tables of the end theorem (`provedLems`, `provedEnts`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure
open LcnfProof LcnfProof.KlSim

set_option autoImplicit false

namespace LcnfGen.Tests

local notation "[]" => List.nil

/-! ## Programs by hand -/

def v (s : String) : FVarId := ⟨.str .anonymous s⟩
def ty0 : Lean.Expr := .const `lcAny []
def par (x : FVarId) : Param .pure := { fvarId := x, binderName := `x, type := ty0, borrow := false }
def letE (x : FVarId) (e : LetValue .pure) (k : Code .pure) : Code .pure :=
  .let { fvarId := x, binderName := `x, type := ty0, value := e } k
def lit (n : Nat) : LetValue .pure := .lit (.nat n)
def callE (g : Name) (as : List FVarId) : LetValue .pure := .const g [] (as.map Arg.fvar).toArray
def alt (c : Name) (ps : List FVarId) (k : Code .pure) : Alt .pure := .alt c (ps.map par).toArray k
def casesE (x : FVarId) (as : List (Alt .pure)) : Code .pure := .cases ⟨`T, ty0, x, as.toArray⟩
def decl (g : Name) (ps : List FVarId) (k : Code .pure) : Decl .pure :=
  { name := g, levelParams := [], type := ty0, params := (ps.map par).toArray, value := .code k, inlineAttr? := none }

def boolI : InductiveId := ⟨mutualBlockKername (``Bool :: []), 0⟩
def prodI : InductiveId := ⟨mutualBlockKername (``Prod :: []), 0⟩
def emptyI : InductiveId := ⟨mutualBlockKername (``Empty :: []), 0⟩
def ind1 (i : InductiveId) (s : String) (np : Nat) (cs : List ConstructorBody) : Kername × GlobalDecl :=
  (i.mutualBlockName, .inductiveDecl ⟨.finite, np, ⟨s, false, .IntoAny, cs, []⟩ :: []⟩)

def env : GlobalDeclarations :=
  ind1 Middle.AllProg.natIndP' "Nat" 0 (⟨"Nat.zero", 0⟩ :: ⟨"Nat.succ", 1⟩ :: []) ::
  ind1 boolI "Bool" 0 (⟨"Bool.false", 0⟩ :: ⟨"Bool.true", 0⟩ :: []) ::
  ind1 prodI "Prod" 0 (⟨"Prod.mk", 2⟩ :: []) :: ind1 emptyI "Empty" 0 [] :: []

def prog (ds : List (Decl .pure)) : Prog where
  decl? g := ds.find? (·.name == g)
  ctor? n := if n == ``Nat.zero || n == ``Bool.false || n == ``Bool.true then some (0, 0)
    else if n == ``Prod.mk then some (0, 2) else none
  prim? _ := none

/-- The number of entries of the table; the first entry of a certificate has this number. -/
def n0 : Nat := (provedEnts (tabOf none env (prog []))).size

def run (ds : List (Decl .pure)) (tb : LBTerm) (es : List EntC) (c : CC) : Chk Unit :=
  certRun provedLems provedEnts none env tb (prog ds) `main ⟨es, c⟩
def accepted (r : Chk Unit) : Bool := match r with | .ok _ => true | _ => false
/-- Refused for the reason `m` (a part of the message). -/
def refused (m : String) (r : Chk Unit) : Bool := match r with | .error e => (e.splitOn m).length > 1 | _ => false

def num (n : Nat) : LBTerm := LM.Init.numL Middle.AllProg.natIndP' n
def fv (x : FVarId) : LBTerm := .fvar x
def x := v "x"
def y := v "y"
def z := v "z"
def a := v "a"
def b := v "b"
def c := v "c"
def p := v "p"
def q := v "q"
def r := v "r"
def s := v "s"

/-! ## 1. A precondition -/

/-- `g x := 3`, related to `x` when `x = 3`. -/
def gDecl : Decl .pure := decl `g (x :: []) (letE r (lit 3) (.return r))
def gEnt : Ent := ⟨`g, x :: [], .nat :: [], .nat, fv x, (fv x, num 3) :: []⟩
def gC : EntC := .decl gEnt (z :: []) (.letv .lit (.conv (.trans (.eqR 1) (.trans (.eqL 0) (.eqR 2))) .ret))
def mainCall (n : Nat) : Decl .pure := decl `main [] (letE a (lit n) (letE b (callE `g (a :: [])) (.return b)))
def rootC (pre : List (EC × KC)) : CC :=
  .letv .lit (.letv (.call (.done n0) [] (.fvar :: []) (.vform (fv a)) pre) (.conv (.trans (.eqR 0) (.eqR 1)) .ret))

#guard accepted (run (mainCall 3 :: gDecl :: []) (num 3) (gC :: []) (rootC ((.vform (fv a), .eqL 0) :: [])))
-- a false precondition at the call: `g 4` is 3, the kernel term is 4
#guard refused "let: value" (run (mainCall 4 :: gDecl :: []) (num 4) (gC :: []) (rootC ((.vform (fv a), .eqL 0) :: [])))
#guard refused "let: value" (run (mainCall 4 :: gDecl :: []) (num 4) (gC :: []) (rootC ((.vform (fv a), .refl) :: [])))
-- the precondition left out
#guard refused "let: value" (run (mainCall 4 :: gDecl :: []) (num 4) (gC :: []) (rootC []))
#guard refused "let: value" (run (mainCall 3 :: gDecl :: []) (num 3) (gC :: []) (rootC []))
-- the entry without the precondition: its body has no derivation
#guard refused "g: " (run (mainCall 4 :: gDecl :: []) (num 4)
  (.decl { gEnt with pre := [] } [] (.letv .lit (.conv (.trans (.eqR 1) (.trans (.eqL 0) (.eqR 2))) .ret)) :: []) (rootC []))
-- a precondition on a variable that is no parameter; a name of the precondition that is a parameter
#guard refused "scope" (run (mainCall 3 :: gDecl :: []) (num 3)
  (.decl { gEnt with pre := (fv y, num 3) :: [] } (z :: []) (.letv .lit .ret) :: []) (rootC []))
#guard refused "scope" (run (mainCall 3 :: gDecl :: []) (num 3)
  (.decl gEnt (x :: []) (.letv .lit (.conv (.trans (.eqR 1) (.trans (.eqL 0) (.eqR 2))) .ret)) :: []) (rootC []))
-- a precondition that never holds (`0 = 1`) makes the body easy, and then no call is possible
def absC : EntC := .decl { gEnt with pre := (num 0, num 1) :: [] } (z :: []) (.clash 0 1)
#guard refused "let: value" (run (mainCall 4 :: gDecl :: []) (num 4) (absC :: []) (rootC ((.vform (num 0), .refl) :: [])))
#guard refused "let: value" (run (mainCall 4 :: gDecl :: []) (num 4) (absC :: []) (rootC ((.vform (num 0), .eqL 0) :: [])))

/-! ## 2. Recursion -/

def cs2 (d t0 t1 : LBTerm) : LBTerm := .case (Middle.AllProg.natIndP', 0) d (([], t0) :: (.anon :: [], t1) :: [])
def lam2 (t : LBTerm) : LBTerm := .lambda .anon (.lambda .anon t)
/-- `fix f x y. case x of 0 => y | S p => f p Y` -/
def fixH (Y : LBTerm) : List (@FixDef LBTerm) :=
  ⟨.named "f", lam2 (cs2 (.bvar 1) (.bvar 0) (ap2 (.bvar 3) (.bvar 0) Y)), 0⟩ :: []
def hEnt (Y : LBTerm) : RecEnt :=
  ⟨⟨`h, x :: y :: [], .nat :: .nat :: [], .nat, ap2 (.fix (fixH Y) 0) (fv x) (fv y), (fv y, num 3) :: []⟩, 0, fv x :: fv y :: []⟩
/-- `h x y := match x with | 0 => 3 | p + 1 => …`: the first case uses the precondition `y = 3`. -/
def hDecl (k : Code .pure) : Decl .pure := decl `h (x :: y :: [])
  (casesE x (alt ``Nat.zero [] (letE r (lit 3) (.return r)) :: alt ``Nat.succ (p :: []) k :: []))
def openC : KC → KC := fun k => .trans (.strict (.appL :: []) .beta) (.trans .beta (.trans (.strict (.scrut :: []) (.eqL 2)) (.trans .iota k)))
def zeroC : CC := .conv (openC .refl) (.letv .lit (.conv (.trans (.eqR 1) (.trans (.eqL 0) (.eqR 3))) .ret))
def okPre : List (EC × KC) := (.vform (fv y), .trans (.eqR 1) (.eqL 0)) :: []
def recCall (as : List FVarId) : Code .pure := letE r (callE `h as) (.return r)
def recC (ref : Ref) (pre : List (EC × KC)) : CC := .conv (openC .refl)
  (.letv (.call ref [] (.fvar :: .fvar :: []) (.strict []) pre) (.conv (.eqR 3) .ret))
def hC (Y : LBTerm) (sc : CC) : EntC := .block (fixH Y) (s :: []) ((hEnt Y, z :: [], .casesNat p zeroC sc) :: [])
def mainH (n m : Nat) : Decl .pure :=
  decl `main [] (letE a (lit n) (letE b (lit m) (letE c (callE `h (a :: b :: [])) (.return c))))
def tbH (Y : LBTerm) (n m : Nat) : LBTerm := ap2 (.fix (fixH Y) 0) (num n) (num m)
def rootH (pre : List (EC × KC)) : CC := .letv .lit (.letv .lit
  (.conv (.trans (.strict (.appL :: .appR :: []) (.eqR 0)) (.strict (.appR :: []) (.eqR 1)))
    (.letv (.call (.done n0) [] (.fvar :: .fvar :: []) (.strict []) pre) (.conv (.eqR 2) .ret))))

#guard accepted (run (mainH 2 3 :: hDecl (recCall (p :: y :: [])) :: []) (tbH (.bvar 1) 2 3)
  (hC (.bvar 1) (recC (.loc 0) okPre) :: []) (rootH ((.vform (fv b), .eqL 1) :: [])))
-- the precondition left out, or claimed, at the recursive call `f p (S y)`: the kernel's result is 5, LCNF's is 3
def recS (pre : List (EC × KC)) : CC := .conv (openC .refl)
  (.letv (.call (.done 0) [] (.fvar :: []) (.vform (nS (fv y))) [])
    (.conv (.strict (.appR :: []) (.eqR 3))
      (.letv (.call (.loc 0) [] (.fvar :: .fvar :: []) (.strict []) pre) (.conv (.eqR 4) .ret))))
def succY : Code .pure := letE q (callE ``Nat.succ (y :: [])) (letE r (callE `h (p :: q :: [])) (.return r))
def runS (pre : List (EC × KC)) : Chk Unit := run (mainH 2 3 :: hDecl succY :: []) (tbH (nS (.bvar 1)) 2 3)
  (hC (nS (.bvar 1)) (recS pre) :: []) (rootH ((.vform (fv b), .eqL 1) :: []))
#guard refused "h (block): let: value" (runS [])
#guard refused "h (block): let: value" (runS okPre)
#guard refused "h (block): let: value" (runS ((.vform (fv q), .trans (.eqL 3) (.trans (.strict (.appR :: []) (.eqR 1)) (.eqL 0))) :: []))
/-- The same block without a precondition and with `y` in the first case: accepted, so only the precondition is refused above. -/
def hEnt' (Y : LBTerm) : RecEnt := { hEnt Y with e := { (hEnt Y).e with pre := [] } }
def zeroY : CC := .conv (.trans (.strict (.appL :: []) .beta) (.trans .beta (.trans (.strict (.scrut :: []) (.eqL 0)) .iota))) .ret
def recS' : CC := .conv (.trans (.strict (.appL :: []) .beta) (.trans .beta (.trans (.strict (.scrut :: []) (.eqL 0)) .iota)))
  (.letv (.call (.done 0) [] (.fvar :: []) (.vform (nS (fv y))) [])
    (.conv (.strict (.appR :: []) (.eqR 1))
      (.letv (.call (.loc 0) [] (.fvar :: .fvar :: []) (.strict []) []) (.conv (.eqR 2) .ret))))
def hDeclY (k : Code .pure) : Decl .pure :=
  decl `h (x :: y :: []) (casesE x (alt ``Nat.zero [] (.return y) :: alt ``Nat.succ (p :: []) k :: []))
def runY (k : Code .pure) (n : Nat) : Chk Unit := run (mainH n 3 :: hDeclY k :: []) (tbH (nS (.bvar 1)) 2 3)
  (.block (fixH (nS (.bvar 1))) (s :: []) ((hEnt' (nS (.bvar 1)), [], .casesNat p zeroY recS') :: []) :: []) (rootH [])
#guard accepted (runY succY 2)
-- an argument of the recursive call that is off by one: `h x q` in place of `h p q` (LCNF does not end)
#guard refused "h (block): let: value" (runY (letE q (callE ``Nat.succ (y :: [])) (letE r (callE `h (x :: q :: [])) (.return r))) 2)
-- `h p y` in place of `h p (y + 1)`, and the argument at the root off by one
#guard refused "h (block): let: value" (runY (letE q (callE ``Nat.succ (y :: [])) (letE r (callE `h (p :: y :: [])) (.return r))) 2)
#guard refused "root: conv: step" (runY succY 1)

/-! ## 3. An entry that does not end -/

/-- `d x := d x` -/
def loopDecl : Decl .pure := decl `d (x :: []) (letE r (callE `d (x :: [])) (.return r))
def idFix : List (@FixDef LBTerm) := ⟨.named "f", .lambda .anon (.bvar 0), 0⟩ :: []
def loopFix : List (@FixDef LBTerm) := ⟨.named "f", .lambda .anon (.app (.bvar 1) (.bvar 0)), 0⟩ :: []
def loopEnt (F : List (@FixDef LBTerm)) : RecEnt :=
  ⟨⟨`d, x :: [], .nat :: [], .nat, .app (.fix F 0) (fv x), []⟩, 0, fv x :: []⟩
def mainD : Decl .pure := decl `main [] (letE a (lit 1) (letE b (callE `d (a :: [])) (.return a)))
def loopC (F : List (@FixDef LBTerm)) (e : EC) (k : KC) : EntC :=
  .block F (s :: []) ((loopEnt F, [], .conv .beta (.letv (.call (.loc 0) [] (.fvar :: []) e []) (.conv k .ret))) :: [])
def rootD (e : EC) : CC := .letv .lit (.conv (.eqR 0) (.letv (.call (.done n0) [] (.fvar :: []) e []) .ret))

-- both sides do not end: the entry is accepted, and no call of it can be used
#guard refused "root: let: value" (run (mainD :: loopDecl :: []) (num 1) (loopC loopFix (.strict []) (.eqR 0) :: []) (rootD (.strict [])))
#guard refused "root: let: value"
  (run (mainD :: loopDecl :: []) (num 1) (loopC loopFix (.strict []) (.eqR 0) :: []) (rootD (.vform (.app (.fix loopFix 0) (fv a)))))
#guard refused "root: let: value"
  (run (mainD :: loopDecl :: []) (num 1) (loopC loopFix (.strict []) (.eqR 0) :: []) (rootD (.run 50 (.app (.fix loopFix 0) (num 1)))))
-- `d x := d x` against the identity: the recursive call has no value to rely on
#guard refused "d (block): let: value" (run (mainD :: loopDecl :: []) (num 1) (loopC idFix (.strict []) .refl :: []) (rootD (.strict [])))
#guard refused "d (block): let: value"
  (run (mainD :: loopDecl :: []) (num 1) (loopC idFix (.vform (.app (fv s) (fv x))) .refl :: []) (rootD (.strict [])))
-- the entry used in its own body: as a declaration that is not recursive there is no such entry
#guard refused "d: let: value" (run (mainD :: loopDecl :: []) (num 1)
  (.decl ⟨`d, x :: [], .nat :: [], .nat, fv x, []⟩ [] (.letv (.call (.done n0) [] (.fvar :: []) (.strict []) []) (.conv (.eqR 0) .ret)) :: [])
  (rootD (.strict [])))

/-! ## 4. A block of two functions -/

/-- `f₀ x = case x of 0 => 0 | S p => f₁ p`, `f₁ x = case x of 0 => 1 | S p => f₀ p` -/
def fix2 : List (@FixDef LBTerm) :=
  ⟨.named "f0", .lambda .anon (cs2 (.bvar 0) (num 0) (.app (.bvar 2) (.bvar 0))), 0⟩ ::
  ⟨.named "f1", .lambda .anon (cs2 (.bvar 0) (num 1) (.app (.bvar 3) (.bvar 0))), 0⟩ :: []
def mDecl (g g' : Name) (n : Nat) : Decl .pure := decl g (x :: []) (casesE x
  (alt ``Nat.zero [] (letE r (lit n) (.return r)) :: alt ``Nat.succ (p :: []) (letE r (callE g' (p :: [])) (.return r)) :: []))
def mEnt (g : Name) (i : Nat) (pre : List (LBTerm × LBTerm)) : RecEnt :=
  ⟨⟨g, x :: [], .nat :: [], .nat, .app (.fix fix2 i) (fv x), pre⟩, i, fv x :: []⟩
def mC (e : Nat) (j : Ref) (pre : List (EC × KC)) : CC :=
  let o : KC := .trans .beta (.trans (.strict (.scrut :: []) (.eqL e)) .iota)
  .casesNat p (.conv o (.letv .lit (.conv (.eqR (e + 1)) .ret)))
    (.conv o (.letv (.call j [] (.fvar :: []) (.strict []) pre) (.conv (.eqR (e + 1)) .ret)))
def mainM (n : Nat) : Decl .pure := decl `main [] (letE a (lit n) (letE b (callE `m0 (a :: [])) (.return b)))
def tbM (n : Nat) : LBTerm := .app (.fix fix2 0) (num n)
def rootM (pre : List (EC × KC)) : CC := .letv .lit (.conv (.strict (.appR :: []) (.eqR 0))
  (.letv (.call (.done n0) [] (.fvar :: []) (.strict []) pre) (.conv (.eqR 1) .ret)))
def mProg (n : Nat) (h0 h1 : Name) : List (Decl .pure) := mainM n :: mDecl `m0 h0 0 :: mDecl `m1 h1 1 :: []
def blockM (i0 i1 : Nat) (j0 j1 : Ref) : EntC :=
  .block fix2 (s :: q :: []) ((mEnt `m0 i0 [], [], mC 0 j0 []) :: (mEnt `m1 i1 [], [], mC 0 j1 []) :: [])

#guard accepted (run (mProg 1 `m1 `m0) (tbM 1) (blockM 0 1 (.loc 1) (.loc 0) :: []) (rootM []))
-- the entries of the block exchanged: `m0` against `f₁`
#guard refused "m0 (block)" (run (mProg 1 `m1 `m0) (tbM 1) (blockM 1 0 (.loc 1) (.loc 0) :: []) (rootM []))
#guard refused "m0 (block)" (run (mProg 1 `m1 `m0) (tbM 1) (blockM 0 1 (.loc 0) (.loc 1) :: []) (rootM []))
-- `m0` calls itself where `f₀` calls `f₁`
#guard refused "m0 (block): let: value" (run (mProg 1 `m0 `m0) (tbM 1) (blockM 0 1 (.loc 0) (.loc 0) :: []) (rootM []))
#guard refused "m0 (block): let: value" (run (mProg 1 `m0 `m0) (tbM 1) (blockM 0 1 (.loc 1) (.loc 0) :: []) (rootM []))
-- both members against `f₀`
#guard refused "m0 (block): let: value" (run (mProg 1 `m1 `m0) (tbM 1) (blockM 0 0 (.loc 1) (.loc 0) :: []) (rootM []))
-- a precondition of `m1` that is left out at the call from `m0`
def blockP (pre : List (EC × KC)) : EntC := .block fix2 (s :: q :: [])
  ((mEnt `m0 0 [], [], mC 0 (.loc 1) pre) :: (mEnt `m1 1 ((num 0, num 1) :: []), z :: [], .clash 0 1) :: [])
#guard refused "m0 (block): let: value" (run (mProg 1 `m1 `m0) (tbM 1) (blockP [] :: []) (rootM []))
#guard refused "m0 (block): let: value" (run (mProg 1 `m1 `m0) (tbM 1) (blockP ((.vform (num 0), .refl) :: []) :: []) (rootM []))
#guard refused "m0 (block): let: value" (run (mProg 1 `m1 `m0) (tbM 1) (blockP ((.vform (num 0), .run 9) :: []) :: []) (rootM []))

/-! ## 5. Names -/

/-- `let a := 1; let a' := 2; return a` -/
def twoLets (a' : FVarId) : Decl .pure := decl `main [] (letE a (lit 1) (letE a' (lit 2) (.return a)))
def twoC : CC := .letv .lit (.letv .lit (.conv (.eqR 0) .ret))
#guard accepted (run (twoLets b :: []) (num 1) [] twoC)
-- the second `a` shadows the first: the result is 2
#guard refused "fresh" (run (twoLets a :: []) (num 1) [] twoC)
-- a name of the λ□ side for another term
def twoG : CC := .letv .lit (.letv .lit (.conv (.eqR 1) .ret))
#guard accepted (run (twoLets b :: []) (num 1) [] (.ghost z (.vform (num 5)) twoG))
#guard refused "fresh" (run (twoLets b :: []) (num 1) [] (.ghost a (.vform (num 5)) twoG))
#guard refused "ghost: scope" (run (twoLets b :: []) (num 1) [] (.letv .lit (.ghost a (.vform (num 5)) (.letv .lit (.conv (.eqR 0) .ret)))))

/-- `main := match (1, 2) with | (p, p') => p` -/
def pairT (n m : Nat) : LBTerm := mkApps (.construct prodI 0 []) (num n :: num m :: [])
def pairRT : RT := .mu (((``Prod.mk, .nat :: .nat :: []) :: []) :: []) 0
def mainPair (p' : FVarId) (res : FVarId) : Decl .pure := decl `main []
  (letE a (lit 1) (letE b (lit 2) (letE c (callE ``Prod.mk (a :: b :: [])) (casesE c (alt ``Prod.mk (p :: p' :: []) (.return res) :: [])))))
def tbPair : LBTerm := .case (prodI, 0) (pairT 1 2) ((.anon :: .anon :: [], .bvar 1) :: [])
def pairC (p' : FVarId) : CC := .letv .lit (.letv .lit (.letv (.ctor (((``Prod.mk, .nat :: .nat :: []) :: []) :: []) 0 (.fvar :: .fvar :: []))
  (.cases (.cons [] (p :: p' :: [])
    (.conv (.trans (.strict (.scrut :: []) (.trans (.strict (.appL :: .appR :: []) (.eqR 0))
        (.trans (.strict (.appR :: []) (.eqR 1)) (.trans (.eqR 2) (.eqL 3))))) .iota) .ret) .nil))))
#guard accepted (run (mainPair q p :: []) tbPair [] (pairC q))
#guard refused "root: ret" (run (mainPair q q :: []) tbPair [] (pairC q))
-- one name for both fields; the name of a variable in scope for a field
#guard refused "alternative Prod.mk" (run (mainPair p p :: []) tbPair [] (pairC p))
#guard refused "alternative Prod.mk" (run (mainPair a p :: []) tbPair [] (pairC a))
-- the certificate has other names than the code
#guard refused "alternative Prod.mk" (run (mainPair r p :: []) tbPair [] (pairC q))
-- a declaration with one name for two parameters
#guard refused "no code" (run (decl `main [] (.return a) :: decl `g (x :: x :: []) (.return x) :: []) (num 0)
  (.decl ⟨`g, x :: x :: [], .nat :: .nat :: [], .nat, fv x, []⟩ [] .ret :: []) .ret)

/-! ## 6. Types -/

/-- `g x := match x with .` at the empty type: related to every term. -/
def emptyRT : RT := .mu ([] :: []) 0
def emptyDecl : Decl .pure := decl `g (x :: []) (casesE x [])
def emptyC : EntC := .decl ⟨`g, x :: [], emptyRT :: [], .nat, num 5, []⟩ [] (.cases .nil)
def mainEmpty (e : LetValue .pure) : Decl .pure := decl `main [] (letE a e (letE b (callE `g (a :: [])) (.return b)))
def rootEmpty (l : LC) (ar : AC) : CC := .letv l (.letv (.call (.done n0) [] (ar :: []) (.vform (num 5)) []) (.conv (.eqR 1) .ret))
#guard accepted (run (decl `main [] (letE a (lit 5) (.return a)) :: emptyDecl :: []) (num 5) (emptyC :: []) (.letv .lit (.conv (.eqR 0) .ret)))
-- no value has this type: not a number, not an erased value, not a constructor
#guard refused "let: value" (run (mainEmpty (lit 1) :: emptyDecl :: []) (num 5) (emptyC :: []) (rootEmpty .lit .fvar))
#guard refused "let: value" (run (mainEmpty .erased :: emptyDecl :: []) (num 5) (emptyC :: []) (rootEmpty .erased .fvar))
#guard refused "let: value" (run (mainEmpty .erased :: emptyDecl :: []) (num 5) (emptyC :: []) (rootEmpty .erased .erased))
#guard refused "let: value" (run (mainEmpty .erased :: emptyDecl :: []) (num 5) (emptyC :: []) (rootEmpty .erased (.top .box)))
#guard refused "let: value"
  (run (mainEmpty (callE ``Bool.true []) :: emptyDecl :: []) (num 5) (emptyC :: []) (rootEmpty (.ctor ([] :: []) 0 []) .fvar))
-- a missing alternative: `cases` on `Bool` with one certificate, and a type that lists one constructor only
def boolB : Block := ((``Bool.false, []) :: (``Bool.true, []) :: []) :: []
def tbB (w : Nat) : LBTerm := .case (boolI, 0) (.construct boolI w []) (([], num 1) :: ([], num 2) :: [])
def mainB (g : Name) (n1 n2 : Nat) : Decl .pure := decl `main [] (letE a (callE g []) (casesE a
  (alt ``Bool.false [] (letE b (lit n1) (.return b)) :: alt ``Bool.true [] (letE b (lit n2) (.return b)) :: [])))
def altB : CC := .conv (.trans (.strict (.scrut :: []) (.trans (.eqR 0) (.eqL 1))) .iota) (.letv .lit (.conv (.eqR 2) .ret))
def boolC (bl : Block) (as : CAlts) : CC := .letv (.ctor bl 0 []) (.cases as)
def two : CAlts := .cons [] [] altB (.cons [] [] altB .nil)
#guard accepted (run (mainB ``Bool.true 1 2 :: []) (tbB 1) [] (boolC boolB two))
-- the branches exchanged
#guard refused "conv: step" (run (mainB ``Bool.true 2 1 :: []) (tbB 1) [] (boolC boolB two))
#guard refused "conv" (run (mainB ``Bool.false 1 2 :: []) (tbB 1) [] (boolC boolB two))
#guard refused "alternatives: number" (run (mainB ``Bool.true 1 7 :: []) (tbB 1) [] (boolC boolB (.cons [] [] altB .nil)))
#guard refused "let: value" (run (mainB ``Bool.true 1 7 :: []) (tbB 1) []
  (boolC (((``Bool.false, []) :: []) :: []) (.cons [] [] altB .nil)))
-- `clash` needs different constructors
#guard refused "clash" (run (mainB ``Bool.true 1 7 :: []) (tbB 1) [] (boolC boolB (.cons [] [] altB (.cons [] [] (.clash 0 1) .nil))))

end LcnfGen.Tests
