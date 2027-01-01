import Middle.E2E.RealRelTestEval

/-!
# A checker of normal forms as a fold over words: the program

`chkMain` is a selector for `FoldWord.lean`: `chkMain 0` is the first state, `chkMain 1` takes one word, and `chkMain 2` gives 1 if the words are the code of a
term and of its normal form, and else 0. The evaluator is `urun` of `RealRelTestEval.lean`.

* A stuck variable is a level, the number of binders above its own one, and read-back `uquoteL` gets the depth. So no value is weakened below a binder, and
  each function is a recursion on a number or a list.
* The code of a term is in postfix order (`opS`). The normal form is not decoded: `enc` writes the computed one as words, and `eqL` compares the lists.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option linter.dupNamespace false

namespace KleeneReal.Nbe
open KleeneReal.RelTest

inductive UQ | val (v : UVal) | neu (n : UNe)

/-- One step of read-back at the depth `d`, with `q` for the recursive calls and `g` for the evaluator: the level `x` is the index `d - (x + 1)`. -/
def uquoteB (g : UJob → Option UVal) (q : Nat → UQ → Option UTm) (d : Nat) : UQ → Option UTm
  | .val v => match v with
    | .ne n => q d (.neu n)
    | .lit n => some (.lit n)
    | .off j n => (q d (.neu n)).bind fun n => some (.op .add n (.lit (j + 1)))
    | .bool b => some (.bool b)
    | .nil => some .nil
    | .cons h t => (q d (.val h)).bind fun h => (q d (.val t)).bind fun t => some (.cons h t)
    | .clo b E => (g (.ev b (.cons (.ne (.var d)) E))).bind fun b => (q (d + 1) (.val b)).bind fun b => some (.lam b)
  | .neu n => match n with
    | .var x => some (.var (Nat.sub d (x + 1)))
    | .app A f a => (q d (.neu f)).bind fun f => (q d (.val a)).bind fun a => some (.app A f a)
    | .op o a b => (q d (.val a)).bind fun a => (q d (.val b)).bind fun b => some (.op o a b)
    | .cmp o a b => (q d (.val a)).bind fun a => (q d (.val b)).bind fun b => some (.cmp o a b)
    | .natRec z s E n => (g (.ev z E)).bind fun z => (q d (.val z)).bind fun z =>
        (g (.ev s (.cons (.ne (.var (d + 1))) (.cons (.ne (.var d)) E)))).bind fun s =>
          (q (d + 2) (.val s)).bind fun s => (q d (.neu n)).bind fun n => some (.natRec z s n)
    | .cond a b E c => (q d (.neu c)).bind fun c => (g (.ev a E)).bind fun a => (q d (.val a)).bind fun a =>
        (g (.ev b E)).bind fun b => (q d (.val b)).bind fun b => some (.cond c a b)
    | .listRec B z s E l => (g (.ev z E)).bind fun z => (q d (.val z)).bind fun z =>
        (g (.ev s (.cons (.ne (.var (d + 2))) (.cons (.ne (.var (d + 1))) (.cons (.ne (.var d)) E))))).bind fun s =>
          (q (d + 3) (.val s)).bind fun s => (q d (.neu l)).bind fun l => some (.listRec B z s l)

/-- Read-back. The functions that are passed on are written as abstractions: the compiler's preparation makes them so, and here it has nothing to change. -/
def uquoteL : Nat → Nat → UQ → Option UTm
  | 0, _, _ => none
  | k + 1, d, j => uquoteB (fun j => urun k j) (fun d j => uquoteL k d j) d j

/-- The environment of `n` variables. -/
def idL : Nat → UEnv
  | 0 => .nil
  | n + 1 => .cons (.ne (.var n)) (idL n)

/-! ## The normal form as words, the last word first -/

def encTB (g : Ty → List Nat → Option (List Nat)) (A : Ty) (l : List Nat) : Option (List Nat) := match A with
  | .nat => some (3 :: l)
  | .bool => some (4 :: l)
  | .list A => (g A l).bind fun l => some (5 :: l)
  | .arr A B => (g A l).bind fun l => (g B l).bind fun l => some (6 :: l)
def encT : Nat → Ty → List Nat → Option (List Nat)
  | 0, _, _ => none
  | k + 1, A, l => encTB (fun A l => encT k A l) A l

def opW : Op → Nat
  | .add => 7
  | .mul => 8
  | .sub => 9
  | .mod => 10
def cmpW : BOp → Nat
  | .ble => 11
  | .beq => 12
def boolW : Bool → Nat
  | true => 13
  | false => 14

def encB (h : Ty → List Nat → Option (List Nat)) (g : UTm → List Nat → Option (List Nat)) (t : UTm) (l : List Nat) : Option (List Nat) := match t with
  | .var x => some (x :: 1 :: l)
  | .lit n => some (n :: 2 :: l)
  | .op o a b => (g a l).bind fun l => (g b l).bind fun l => some (opW o :: l)
  | .cmp o a b => (g a l).bind fun l => (g b l).bind fun l => some (cmpW o :: l)
  | .bool b => some (boolW b :: l)
  | .lam b => (g b l).bind fun l => some (15 :: l)
  | .app A f a => (h A l).bind fun l => (g f l).bind fun l => (g a l).bind fun l => some (16 :: l)
  | .succ n => (g n l).bind fun l => some (17 :: l)
  | .natRec z s n => (g z l).bind fun l => (g s l).bind fun l => (g n l).bind fun l => some (18 :: l)
  | .cond c a b => (g c l).bind fun l => (g a l).bind fun l => (g b l).bind fun l => some (19 :: l)
  | .nil => some (20 :: l)
  | .cons a t => (g a l).bind fun l => (g t l).bind fun l => some (21 :: l)
  | .listRec B z s n => (h B l).bind fun l => (g z l).bind fun l => (g s l).bind fun l => (g n l).bind fun l => some (22 :: l)
def enc : Nat → UTm → List Nat → Option (List Nat)
  | 0, _, _ => none
  | k + 1, t, l => encB (fun A l => encT k A l) (fun t l => enc k t l) t l

def eqL : List Nat → List Nat → Bool
  | [], l => match l with
    | [] => true
    | _ :: _ => false
  | a :: as, l => match l with
    | [] => false
    | b :: bs => match Nat.beq a b with
      | true => eqL as bs
      | false => false

/-! ## The state -/

/-- The meaning of the next word (0: a constructor, 1: a variable, 2: a number, else a word of the normal form), the types and terms read, and the words of
the normal form. -/
inductive St | mk (m : Nat) (ts : List Ty) (st : List UTm) (raw : List Nat)

/-- A constructor for the terms on the stack. A code that is not the one of a term has some state; nothing is said about it. -/
def pop1 (f : UTm → UTm) (ts : List Ty) (st : List UTm) : St := match st with
  | [] => .mk 0 ts .nil .nil
  | a :: st => .mk 0 ts (f a :: st) .nil
def pop2 (f : UTm → UTm → UTm) (ts : List Ty) (st : List UTm) : St := match st with
  | [] => .mk 0 ts .nil .nil
  | b :: st => pop1 (fun a => f a b) ts st
def pop3 (f : UTm → UTm → UTm → UTm) (ts : List Ty) (st : List UTm) : St := match st with
  | [] => .mk 0 ts .nil .nil
  | c :: st => pop2 (fun a b => f a b c) ts st

/-- The constructors with a type. -/
def listS (ts : List Ty) (st : List UTm) : St := match ts with
  | [] => .mk 0 .nil st .nil
  | A :: ts => .mk 0 (.list A :: ts) st .nil
def arrS (ts : List Ty) (st : List UTm) : St := match ts with
  | [] => .mk 0 .nil st .nil
  | B :: ts => match ts with
    | [] => .mk 0 .nil st .nil
    | A :: ts => .mk 0 (.arr A B :: ts) st .nil
def appS (ts : List Ty) (st : List UTm) : St := match ts with
  | [] => .mk 0 .nil st .nil
  | A :: ts => pop2 (fun f a => .app A f a) ts st
def recS (ts : List Ty) (st : List UTm) : St := match ts with
  | [] => .mk 0 .nil st .nil
  | B :: ts => pop3 (fun z s l => .listRec B z s l) ts st

/-- `a` if `c`, else the rest. -/
local macro "when " c:term " => " a:term "; " r:term : term => `(match $c:term with | true => $a | false => $r)

/-- The constructor with the number `w`. Comparisons in place of a match on literals, which would use `Nat.decEq` and its proofs. -/
def opS (ts : List Ty) (st : List UTm) (w : Nat) : St :=
  when Nat.beq w 0 => .mk 3 ts st .nil;
  when Nat.beq w 1 => .mk 1 ts st .nil;
  when Nat.beq w 2 => .mk 2 ts st .nil;
  when Nat.beq w 3 => .mk 0 (.nat :: ts) st .nil;
  when Nat.beq w 4 => .mk 0 (.bool :: ts) st .nil;
  when Nat.beq w 5 => listS ts st;
  when Nat.beq w 6 => arrS ts st;
  when Nat.beq w 7 => pop2 (fun a b => .op .add a b) ts st;
  when Nat.beq w 8 => pop2 (fun a b => .op .mul a b) ts st;
  when Nat.beq w 9 => pop2 (fun a b => .op .sub a b) ts st;
  when Nat.beq w 10 => pop2 (fun a b => .op .mod a b) ts st;
  when Nat.beq w 11 => pop2 (fun a b => .cmp .ble a b) ts st;
  when Nat.beq w 12 => pop2 (fun a b => .cmp .beq a b) ts st;
  when Nat.beq w 13 => .mk 0 ts (.bool true :: st) .nil;
  when Nat.beq w 14 => .mk 0 ts (.bool false :: st) .nil;
  when Nat.beq w 15 => pop1 (fun b => .lam b) ts st;
  when Nat.beq w 16 => appS ts st;
  when Nat.beq w 17 => pop1 (fun n => .succ n) ts st;
  when Nat.beq w 18 => pop3 (fun z s n => .natRec z s n) ts st;
  when Nat.beq w 19 => pop3 (fun c a b => .cond c a b) ts st;
  when Nat.beq w 20 => .mk 0 ts (.nil :: st) .nil;
  when Nat.beq w 21 => pop2 (fun h t => .cons h t) ts st; recS ts st

def stepS (s : St) (w : Nat) : St := match s with
  | .mk m ts st raw =>
    when Nat.beq m 0 => opS ts st w;
    when Nat.beq m 1 => .mk 0 ts (.var w :: st) .nil;
    when Nat.beq m 2 => .mk 0 ts (.lit w :: st) .nil; .mk 3 ts st (w :: raw)

/-- The words of the normal form of `t`, a term with `n` variables. -/
def nfW (k n : Nat) (t : UTm) : Option (List Nat) :=
  (urun k (.ev t (idL n))).bind fun v => (uquoteL k n (.val v)).bind fun u => enc k u .nil

def chk (k n : Nat) (t : UTm) (raw : List Nat) : Nat := match nfW k n t with
  | none => 0
  | some l => match eqL l raw with
    | true => 1
    | false => 0

def litN : UTm → Nat
  | .lit n => n
  | _ => 0

/-- The stack is the term, the number of variables, and the bound of the depth. -/
def readS (s : St) : Nat := match s with
  | .mk _ _ st raw => match st with
    | [] => 0
    | t :: st => match st with
      | [] => 0
      | n :: st => match st with
        | [] => 0
        | k :: _ => chk (litN k) (litN n) t raw

/-- The type of the selector. -/
@[reducible] def Sel : Nat → Type
  | 0 => St
  | 1 => St → Nat → St
  | _ + 2 => St → Nat

def chkMain : (i : Nat) → Sel i
  | 0 => .mk 0 .nil .nil .nil
  | 1 => stepS
  | _ + 2 => readS

-- `(fun x => x + 1) 41` at the depth 9 with no variables, and 42
#guard readS ([2, 9, 2, 0, 3, 1, 0, 17, 15, 2, 41, 16, 0, 2, 42].foldl stepS (chkMain 0)) == 1
#guard readS ([2, 9, 2, 0, 3, 1, 0, 17, 15, 2, 41, 16, 0, 2, 43].foldl stepS (chkMain 0)) == 0

end KleeneReal.Nbe
