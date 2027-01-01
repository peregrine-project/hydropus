import Middle.Inline.Accept.Main
import Middle.Inline.Hyd.Driver

/-!
# Tests: the bounds are sharp, and programs of the front get a text

* At each bound: the last program below it, and the first one above it.
* Programs of the front with trees, lists, closures, partial applications, records, comparisons and mutual types: the premises of `emitClean_front` hold, and `emitClean` gives
  a text for the default options and for options without passes, so the premise `Reads` holds there too.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.PassB (mkDecl letV mainName)
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.Inline.Arr.Copy
open Pipeline.Spec

namespace Middle.Inline.Accept.Test

/-! ## At the bounds -/

/-- A program that builds the constructor number `i` with `n` fields. -/
def ctorP (i n : Nat) : Array (Decl .impure) :=
  #[mkDecl mainName List.nil (letV (sx 0) (.lit (.nat 7)) (letV (sx 1) (.ctor { name := `C, cidx := i, size := n, usize := 0, ssize := 0 } (Array.replicate n (sa 0))) (.return (sx 1))))]

/-- `ctP`: a constructor has a number below 245. The gate of the emitter refuses 245, so the bound is sharp. -/
theorem ctor_sharp : ctP (ctorP 244 1) = true ∧ classB true (ctorP 244 1) = true ∧ ctP (ctorP 245 1) = false ∧ classB true (ctorP 245 1) = false := by decide +kernel

/-- A constructor has fewer than 256 fields. This is a part of `WfPure`, which the front guarantees: the front itself refuses the program with 256. -/
theorem fields_sharp : classB true (ctorP 1 255) = true ∧ classB true (ctorP 1 256) = false := by decide +kernel

/-- `boundB` holds of a small program. -/
theorem bound_small : boundB (ctorP 1 3) = true := by decide +kernel

/-! ## Programs of the front -/

inductive Tree | leaf | node (l : Tree) (v : Nat) (r : Tree)
def ins (x : Nat) : Tree → Tree
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (ins x l) v r else if v < x then .node l v (ins x r) else .node l v r
def sum : Tree → Nat | .leaf => 0 | .node l v r => sum l + v + sum r
def build : Nat → Tree → Tree | 0, t => t | n + 1, t => build n (ins ((n * 7919) % 101) t)
def tree (n : Nat) : Nat := sum (build n .leaf)

def compose (fs : List (Nat → Nat)) : Nat → Nat := fs.foldr (fun f g x => f (g x)) id
def clos (n : Nat) : Nat := compose [(· + n), fun x => x * n, Nat.succ, fun x => if x == n then 0 else x] n

def curry3 (f : Nat → Nat → Nat → Nat) (a : Nat) : Nat → Nat → Nat := f a
def papT (n : Nat) : Nat := let g := curry3 (fun a b c => a * b + c) n; let h := g 2; h 3 + g 4 5 + [1, 2, 3].foldl (fun a x => a + h x) 0

structure P where (a : Nat) (b : Nat × Nat)
def strT (n : Nat) : Nat := let p : P := ⟨n, n + 1, n + 2⟩; let q := { p with a := p.b.1 }; q.a * q.b.2

mutual
inductive R | mk (n : Nat) (l : RL)
inductive RL | nil | cons (a : R) (l : RL)
end
mutual
def R.s : R → Nat | .mk n l => n + l.s
def RL.s : RL → Nat | .nil => 0 | .cons a l => a.s + l.s
end
def rose : Nat → R | 0 => .mk 1 .nil | n + 1 => .mk n (.cons (rose n) (.cons (rose n) .nil))
def roseT (n : Nat) : Nat := (rose n).s

/-- A short table: the front puts it in the place of its uses. -/
def table : List Nat := [3, 1, 4, 1, 5]
def look (n : Nat) : Nat := table.getD n 0
def tabT (n : Nat) : Nat := look n + table.length + (table.map (· + n)).foldl (· + ·) 0

/-- A long table that several functions read: the last pass of the front shares it, and writes copies. -/
def big : List Nat := [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3, 2, 3, 8, 4, 6, 2, 6, 4, 3, 3]
def len : List Nat → Nat | [] => 0 | _ :: l => len l + 1
def nth : List Nat → Nat → Nat | [], _ => 0 | a :: _, 0 => a | _ :: l, n + 1 => nth l n
def rA : Nat → Nat → Nat | 0, n => n + nth big n | k + 1, n => rA k (nth big n + len big)
def rB : Nat → Nat → Nat | 0, n => n + nth big n | k + 1, n => rB k (nth big n * 2 + len big)
def bigT (n : Nat) : Nat := rA n 5 + rB n 4 + len big

/-- The premises of `emitClean_front` that are computed, the class, and the text of `emitClean` for the options. -/
def accepted (ds : Array (Decl .impure)) : Bool :=
  scP true ds && boundB ds && ctP ds && classB true (cpDs ds) && (emitClean {} ds).toBool && (emitClean { optimize := false } ds).toBool && (emitClean { inline := false } ds).toBool

/-- Compiles `f n` with the front and fails if `accepted` is false. -/
def run (f : Name) (n : Nat) : MetaM Unit := do
  match ← RCBDriver.prog (Lean.mkApp (Lean.mkConst f) (mkRawNatLit n)) "m4" none (natext := true) (noenv := true) (force := true) with
  | .error (_, why) => throwError "{f}: the front refuses: {why}"
  | .ok o => unless accepted o.ds do throwError "{f}: scope {scP true o.ds}, bounds {boundB o.ds} {ctP o.ds}, class {classB true (cpDs o.ds)}, texts \
      {(emitClean {} o.ds).toBool} {(emitClean { optimize := false } o.ds).toBool} {(emitClean { inline := false } o.ds).toBool}"

run_meta run ``tree 3
run_meta run ``clos 3
run_meta run ``papT 3
run_meta run ``strT 3
run_meta run ``roseT 2
run_meta run ``tabT 2

/-- **A source program with copies**, through the functions of the tool: with `inline := false` and without the pass `copyprop` the emitter refuses it, and `emitClean` gives a
text. With `copyprop`, which every route has, `emit` gives a text at the options without the optimiser, with the module for numbers of any size. -/
def runCopies : MetaM Unit := do
  let c : Hydropus.Config := { inline := false, without := ["copyprop"] }
  let s ← Hydropus.sourceOf c (Lean.mkApp (Lean.mkConst ``bigT) (mkRawNatLit 3))
  match Hydropus.kernelPure c.route.box s.src with
  | .error m => throwError "the front refuses: {toString m}"
  | .ok ds =>
    unless scP true ds && !scP false ds do throwError "no copies"
    unless boundB ds && ctP ds do throwError "above a bound"
    if (Hydropus.emit c ds).toBool then throwError "`emit` accepts it without `copyprop`"
    unless (emitClean c ds).toBool do throwError "`emitClean` refuses it"
    for c in ([{}, { inline := false }, { optimize := false }] : List Hydropus.Config) do
      unless (Hydropus.emit c ds).toOption.any (·.big) do throwError "no module for numbers of any size"
    -- the function for files has a last attempt with `copyprop` alone, also if the option leaves the pass out
    match Hydropus.emitFile c ds with
    | .ok (c', o) => unless o.big && !c'.without.contains "copyprop" do throwError "`emitFile`: other options"
    | .error m => throwError "`emitFile` refuses it: {toString m}"

run_meta runCopies

-- the program that `emit` refuses without passes (`emit_shared`)
#guard accepted shared
#guard !(Hydropus.emit plain shared).toBool

end Middle.Inline.Accept.Test
