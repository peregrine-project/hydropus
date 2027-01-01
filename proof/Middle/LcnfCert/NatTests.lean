import Middle.LcnfCert.SymEval

/-!
# Tests of the λ□ bodies of `pred`, `log2`, `gcd`, `blt`, the shifts and the bit operations

A test runs the body of the builtin on `0` and `n + 1` (`symIs`, a run with variables) and compares the result with the recursion
equation of the builtin. The calls in the equation are known calls: the recursive one, and those of `div`, `mod`, `add`, `mul`, whose
bodies `pkN` tests. So a test does not depend on the names or on the form of the body. `NatEqs.lean` has the proofs.
-/

open Lean EraseProof Erasure
open LcnfProof.KlSim (Tab teq evalN noFV)

set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

def nZ : LBTerm := .construct Middle.AllProg.natIndP' 0 []
def nS (t : LBTerm) : LBTerm := .app (.construct Middle.AllProg.natIndP' 1 []) t

/-- The variables of the tests. -/
def sv (i : Nat) : FVarId := ⟨.num (.str .anonymous "_sym") i⟩
def sx (i : Nat) : LBTerm := .fvar (sv i)
def svs : List FVarId := sv 0 :: sv 1 :: sv 2 :: sv 3 :: sv 4 :: sv 5 :: []

/-- `Bool.false` and `Bool.true`. -/
abbrev bC (b : Bool) : LBTerm := AsmNat.boolT b

/-- `0` or `1`. -/
def nB (b : Bool) : LBTerm := if b then nS nZ else nZ
def n2 : LBTerm := nS (nS nZ)

/-- The value of the constant of a builtin that passes the test of `klSimE`. -/
def opVal (T : Tab) (g : Name) : Option LBTerm :=
  if Middle.KlSim.pkN T.lenv T.P (toKername g) g then evalN 200 T.lenv (.const (toKername g)) else none

section
variable (T : Tab)

/-- `0 - 1 = 0`, `(x + 1) - 1 = x`. -/
def predOK (b : LBTerm) : Bool :=
  symIs T.lenv svs [] (.app b nZ) nZ && symIs T.lenv svs [] (.app b (nS (sx 0))) (sx 0)

/-- `x >>> 0 = x`, `x >>> (y + 1) = (x >>> y) / 2`. -/
def shrOK (b : LBTerm) : Bool :=
  match opVal T ``Nat.div with
  | some d => symIs T.lenv svs [] (mkApps b (sx 0 :: nZ :: [])) (sx 0) &&
      symIs T.lenv svs (⟨b, sx 0 :: sx 1 :: [], sx 2⟩ :: ⟨d, sx 2 :: n2 :: [], sx 3⟩ :: []) (mkApps b (sx 0 :: nS (sx 1) :: [])) (sx 3)
  | none => false

/-- `x <<< 0 = x`, `x <<< (y + 1) = (2 * x) <<< y`. -/
def shlOK (b : LBTerm) : Bool :=
  match opVal T ``Nat.mul with
  | some m => symIs T.lenv svs [] (mkApps b (sx 0 :: nZ :: [])) (sx 0) &&
      symIs T.lenv svs (⟨m, n2 :: sx 0 :: [], sx 2⟩ :: ⟨b, sx 2 :: sx 1 :: [], sx 3⟩ :: []) (mkApps b (sx 0 :: nS (sx 1) :: [])) (sx 3)
  | none => false

/-- `gcd 0 y = y`, `gcd (x + 1) y = gcd (y % (x + 1)) (x + 1)`. -/
def gcdOK (b : LBTerm) : Bool :=
  match opVal T ``Nat.mod with
  | some m => symIs T.lenv svs [] (mkApps b (nZ :: sx 1 :: [])) (sx 1) &&
      symIs T.lenv svs (⟨m, sx 1 :: nS (sx 0) :: [], sx 2⟩ :: ⟨b, sx 2 :: nS (sx 0) :: [], sx 3⟩ :: [])
        (mkApps b (nS (sx 0) :: sx 1 :: [])) (sx 3)
  | none => false

/-- `ble 0 y`, `¬ ble (x + 1) 0`, `ble (x + 1) (y + 1) = ble x y`. -/
def bleOK (b : LBTerm) : Bool :=
  symIs T.lenv svs [] (mkApps b (nZ :: sx 1 :: [])) (bC true) &&
  symIs T.lenv svs [] (mkApps b (nS (sx 0) :: nZ :: [])) (bC false) &&
  symIs T.lenv svs (⟨b, sx 0 :: sx 1 :: [], sx 2⟩ :: []) (mkApps b (nS (sx 0) :: nS (sx 1) :: [])) (sx 2)

/-- The value of `Nat.ble`, after `bleOK`. -/
def bleVal : Option LBTerm :=
  (evalN 200 T.lenv (.const (toKername ``Nat.ble))).filter fun l => closedn 0 l && noFV l && bleOK T l

/-- `blt x y = ble (x + 1) y`. -/
def bltOK (b : LBTerm) : Bool :=
  match bleVal T with
  | some l => Middle.KlSim.boolValB T && symIs T.lenv svs (⟨l, nS (sx 0) :: sx 1 :: [], sx 2⟩ :: []) (mkApps b (sx 0 :: sx 1 :: [])) (sx 2)
  | none => false

/-- The recursor inside `Nat.log2`, as a closed term: `log2 n = Nat.rec z s n n`. Not trusted: a wrong term fails `log2OK`. -/
def log2Rec : LBTerm → Option LBTerm
  | .lambda _ (.app (.letIn _ z (.letIn _ s (.app f _))) _) => some (csubst s 0 (csubst z 1 f))
  | _ => none

/-- With `R k` for the function that the recursor `R` gives at the fuel `k`: `R 0 n = 0`, `R (k + 1) n = R k (n / 2) + 1` when
`2 ≤ n`, else `0`; and `log2 n = R n n`. -/
def log2OK (b : LBTerm) : Bool :=
  match log2Rec b, opVal T ``Nat.div, bleVal T with
  | some R, some d, some l =>
    closedn 0 R && noFV R &&
    (match symE T.lenv svs [] 400 (.app R nZ) with
      | some z0 => symIs T.lenv svs [] (.app z0 (sx 2)) nZ
      | none => false) &&
    (match symE T.lenv svs (⟨R, sx 0 :: [], sx 1⟩ :: []) 400 (.app R (nS (sx 0))) with
      | some z1 => (true :: false :: []).all fun c =>
          symIs T.lenv svs (⟨d, sx 2 :: n2 :: [], sx 3⟩ :: ⟨sx 1, sx 3 :: [], sx 4⟩ :: ⟨l, n2 :: sx 2 :: [], bC c⟩ :: [])
            (.app z1 (sx 2)) (if c then nS (sx 4) else nZ)
      | none => false) &&
    symIs T.lenv svs (⟨R, sx 2 :: [], sx 1⟩ :: ⟨sx 1, sx 2 :: [], sx 4⟩ :: []) (.app b (sx 2)) (sx 4)
  | _, _, _ => false

/-- The bit operation of `op`: the function `B` (`Nat.bitwise`) and the value `f` of the operation on `Bool`. The result at two
positive numbers is `2 * r + 1` or `2 * r`, for `r` the result at the halves, for the four pairs of last bits. -/
def bitwiseOK (op : Bool → Bool → Bool) (B f : LBTerm) : Bool :=
  match opVal T ``Nat.div, opVal T ``Nat.mod, opVal T ``Nat.add with
  | some d, some m, some a =>
    symIs T.lenv svs [] (mkApps B (f :: nZ :: sx 1 :: [])) (if op false true then sx 1 else nZ) &&
    symIs T.lenv svs [] (mkApps B (f :: nS (sx 0) :: nZ :: [])) (if op true false then nS (sx 0) else nZ) &&
    (true :: false :: []).all fun b1 => (true :: false :: []).all fun b2 =>
      symIs T.lenv svs (⟨d, nS (sx 0) :: n2 :: [], sx 2⟩ :: ⟨m, nS (sx 0) :: n2 :: [], nB b1⟩ ::
          ⟨d, nS (sx 1) :: n2 :: [], sx 3⟩ :: ⟨m, nS (sx 1) :: n2 :: [], nB b2⟩ ::
          ⟨B, f :: sx 2 :: sx 3 :: [], sx 4⟩ :: ⟨a, sx 4 :: sx 4 :: [], sx 5⟩ :: [])
        (mkApps B (f :: nS (sx 0) :: nS (sx 1) :: [])) (if op b1 b2 then nS (sx 5) else sx 5)
  | _, _, _ => false

/-- `u v` is `Nat.bitwise` applied to the operation `op` on `Bool`. -/
def bitAppOK (op : Bool → Bool → Bool) (u v : LBTerm) : Bool :=
  match evalN 200 T.lenv u, evalN 200 T.lenv v with
  | some B, some f => closedn 0 B && noFV B && closedn 0 f && noFV f && bitwiseOK T op B f
  | _, _ => false

/-- The body of a bit operation is `Nat.bitwise` applied to an operation on `Bool`, or `λ a b.` this application on `a` and `b`. -/
def bitOK (op : Bool → Bool → Bool) (body : Option LBTerm) : Bool :=
  match body with
  | some (.app u v) => bitAppOK T op u v
  | some (.lambda _ (.lambda _ (.app (.app (.app u v) (.bvar 1)) (.bvar 0)))) => closedn 0 u && closedn 0 v && bitAppOK T op u v
  | _ => false

/-- The test of the builtin `g`: `b` is its λ□ function in the table, `body` the body in the environment. -/
def eqTest (g : Name) (body : Option LBTerm) (b : LBTerm) : Bool :=
  if g == ``Nat.pred then predOK T b
  else if g == ``Nat.log2 then log2OK T b
  else if g == ``Nat.gcd then gcdOK T b
  else if g == ``Nat.shiftLeft then shlOK T b
  else if g == ``Nat.shiftRight then shrOK T b
  else if g == ``Nat.blt then bltOK T b
  else if g == ``Nat.land then bitOK T and body
  else if g == ``Nat.lor then bitOK T or body
  else if g == ``Nat.xor then bitOK T bne body
  else false

end

end LcnfGen
