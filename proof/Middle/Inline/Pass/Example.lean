import Middle.Inline.Spec.ExampleMoves

/-!
# The rules of `inline`, `joins`, `contify` and `shrink`: tests on the real definitions

Each test runs one pass on a program and looks at what it did; the value stays. The tests also have the cases where a rule must not fire: `shrink` copies nothing, `inline` leaves a loop
breaker, and with `joinCall` `joins` does not copy a recursive call that comes back, but it copies one in tail position. Nothing imports this file.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Passes.Example

open LcnfProof.Impure
open Middle.M4 (progP)
open LcnfProof.PassB (mkDecl letV tobjTy mainName)
open Spec.Example (PB v cF addD isNum)
open Spec.ExampleMoves (Cd' jpV jmpV)

/-- The run of one pass, for a program where no function has to stay, and with the functions `K` that stay. -/
def after (p : Pass) (ds : Ds) : Ds := (p.run {} {} ds).1
def afterK (K : List Name) (p : Pass) (ds : Ds) : Ds := (p.run (.ofList K) {} ds).1
def val (ds : Ds) : LcnfProof.Res IVal := evalDecl (progP PB ds) 400 mainName

/-- The number of calls of `f`, and of join points, in the functions that `main` needs. -/
def callsOf (f : Name) (ds : Ds) : Nat := ((Hyd.Opt.prune mainName ds).toList.map fun d => match d.value with
  | .code b => ((Hyd.Opt.callees b).filter (· == f)).length
  | _ => 0).sum
def jpsOf (ds : Ds) : Nat := (Hyd.Opt.prune mainName ds).foldl (fun n d => match d.value with
  | .code b => n + (Hyd.Opt.shapeC (0, 0, 0) b).1
  | _ => n) 0

/-! ## `inline` and `shrink` -/

/-- `main := addc 2 (addc 2 5)` -/
def twoCalls : Ds := #[mkDecl mainName ([]) (letV (v 0) (.lit (.nat 2)) (letV (v 1) (.lit (.nat 5)) (letV (v 2) (.fap `addc #[.fvar (v 0), .fvar (v 1)])
  (letV (v 3) (.fap `addc #[.fvar (v 0), .fvar (v 2)]) (.return (v 3)))))), addD]
/-- `main := addc 2 5` -/
def oneCall : Ds := #[mkDecl mainName ([]) (letV (v 0) (.lit (.nat 2)) (letV (v 1) (.lit (.nat 5)) (letV (v 2) (.fap `addc #[.fvar (v 0), .fvar (v 1)])
  (.return (v 2))))), addD]

#guard callsOf `addc (after (inline {}) twoCalls) == 0 && isNum 9 (val (after (inline {}) twoCalls))
-- a function that stays is not copied, and nothing is copied into it
#guard callsOf `addc (afterK [`addc] (inline {}) twoCalls) == 2 && callsOf `addc (afterK [mainName] (inline {}) twoCalls) == 2
-- a function with one occurrence moves to its call, whatever its size
#guard callsOf `addc (after (inline { small := 0 }) twoCalls) == 2
#guard callsOf `addc (after (inline { small := 0 }) oneCall) == 0 && isNum 7 (val (after (inline { small := 0 }) oneCall))
-- `joins` and `shrink` take none
#guard callsOf `addc (after (joins {}) oneCall) == 1 && callsOf `addc (after (shrink {}) oneCall) == 1

/-- `main := let a := mk 2; let b := mk 2; let c := last 2; 2`, where `mk x` only builds the closure `addc x` and `last x` is a call. -/
def unused (last : Name) : Ds := #[mkDecl mainName ([]) (letV (v 0) (.lit (.nat 2)) (letV (v 1) (.fap `mk #[.fvar (v 0)]) (letV (v 2) (.fap `mk #[.fvar (v 0)])
  (letV (v 3) (.fap last #[.fvar (v 0)]) (letV (v 4) (.fap last #[.fvar (v 0)]) (.return (v 0))))))), addD,
  mkDecl `mk ([v 0]) (letV (v 1) (.pap `addc #[.fvar (v 0)]) (.return (v 1))), mkDecl `two ([v 0]) (letV (v 1) (.fap `mk #[.fvar (v 0)]) (.return (v 1)))]
-- `cse` leaves out an unused call of a function that only builds objects, and keeps one of a function with a call: it could run forever
#guard callsOf `mk (after (cse {}) (unused `mk)) == 0 && isNum 2 (val (after (cse {}) (unused `mk)))
#guard callsOf `two (after (cse {}) (unused `two)) == 2
-- the passes before `cse` keep both: a smaller function could come under the limit of `inline`
#guard callsOf `mk (after (shrink {}) (unused `mk)) == 4

/-! ## `joins` -/

/-- `g n := if n = 0 then n else let m := n - 1; jp j p := body; if m = 0 then j 0 else j m`, by the body of the join point. The variables: `n` is 0, the literal `0` is 1, `m` is 4,
`j` is 6 and `p` is 7. -/
def gD (body : Cd') : Decl .impure :=
  mkDecl `g ([v 0]) (letV (v 1) (.lit (.nat 0)) (letV (v 2) (.fap `Nat.beq #[.fvar (v 0), .fvar (v 1)]) (.cases ⟨`Bool, tobjTy, v 2, #[
    .ctorAlt cF (letV (v 3) (.lit (.nat 1)) (letV (v 4) (.fap `Nat.sub #[.fvar (v 0), .fvar (v 3)]) (letV (v 5) (.fap `Nat.beq #[.fvar (v 4), .fvar (v 1)])
      (jpV 6 #[7] body (.cases ⟨`Bool, tobjTy, v 5, #[.ctorAlt cF (jmpV 6 #[4]), .default (jmpV 6 #[1])]⟩))))),
    .default (.return (v 0))]⟩)))

/-- `g p + n`: the call comes back. -/
def deep : Cd' := letV (v 8) (.fap `g #[.fvar (v 7)]) (letV (v 9) (.fap `Nat.add #[.fvar (v 8), .fvar (v 0)]) (.return (v 9)))
/-- `g (p + 0)`: a call in tail position. -/
def tail : Cd' := letV (v 8) (.fap `Nat.add #[.fvar (v 7), .fvar (v 1)]) (letV (v 9) (.fap `g #[.fvar (v 8)]) (.return (v 9)))

/-- `main := g 3` -/
def progG (body : Cd') : Ds :=
  #[mkDecl mainName ([]) (letV (v 0) (.lit (.nat 3)) (letV (v 1) (.fap `g #[.fvar (v 0)]) (.return (v 1)))), gD body]

/-- The options without `joinCall`. -/
def nj : Hyd.Opt.Opts := { joinCall := false }

#guard isNum 6 (val (progG deep)) && isNum 0 (val (progG tail))
-- a small join point with two jumps is copied by `joins`, and not by `inline` or `shrink`
#guard jpsOf (after (joins nj) (progG deep)) == 0 && callsOf `g (after (joins nj) (progG deep)) == 3
#guard isNum 6 (val (after (joins nj) (progG deep)))
#guard jpsOf (after (shrink {}) (progG deep)) == 1 && jpsOf (after (inline {}) (progG deep)) == 1
-- `joinCall`: the recursive call that comes back stays one place in the code
#guard jpsOf (after (joins { joinCall := true }) (progG deep)) == 1 && callsOf `g (after (joins { joinCall := true }) (progG deep)) == 2
-- a recursive call in tail position is copied with the rule too
#guard jpsOf (after (joins { joinCall := true }) (progG tail)) == 0 && isNum 0 (val (after (joins { joinCall := true }) (progG tail)))
-- `g` calls itself, so no pass puts it in the place of a call
#guard callsOf `g (after (inline { small := 100 }) (progG deep)) == 2 && callsOf `g (after (shrink {}) (progG deep)) == 2

/-- The same with a second function of the cycle: `g` calls `h`, and `h` calls `g`. The rule sees that the call of `h` belongs to the recursion of `g`. -/
def progH : Ds := (progG (letV (v 8) (.fap `h #[.fvar (v 7)]) (letV (v 9) (.fap `Nat.add #[.fvar (v 8), .fvar (v 0)]) (.return (v 9))))).push
  (mkDecl `h ([v 0]) (letV (v 1) (.fap `g #[.fvar (v 0)]) (letV (v 2) (.fap `Nat.add #[.fvar (v 1), .fvar (v 0)]) (.return (v 2)))))
#guard jpsOf (after (joins nj) progH) == 0 && jpsOf (after (joins { joinCall := true }) progH) == 1

/-- `main := jp j p q := addc p q; j ◾ ◾` with erased arguments, or `j 2 ◾`. -/
def erasedJmp (a : Arg .impure) : Ds := #[mkDecl mainName ([]) (letV (v 0) (.lit (.nat 2)) (jpV 6 #[7, 8]
  (letV (v 9) (.fap `addc #[.fvar (v 7), .fvar (v 8)]) (.return (v 9))) (.jmp (v 6) #[a, .erased]))), addD]
def sizeOf (ds : Ds) : Nat := Hyd.Opt.progSize (Hyd.Opt.prune mainName ds)
-- with two erased arguments the join point at one jump is the work of `joins`, since the code can become longer; `shrink` takes the other one
#guard jpsOf (after (shrink {}) (erasedJmp .erased)) == 1 && jpsOf (after (joins {}) (erasedJmp .erased)) == 0
#guard jpsOf (after (shrink {}) (erasedJmp (.fvar (v 0)))) == 0 && sizeOf (after (shrink {}) (erasedJmp (.fvar (v 0)))) ≤ sizeOf (erasedJmp (.fvar (v 0)))

/-- The test of `joinCall` on the body `tail` in the function `g`. `out`: its `return` leaves the function. -/
def inTail (out : Bool) : Bool :=
  let g : Hyd.Opt.G := { o := {}, root := mainName, P := progP PB #[], prog := {}, recs := {}, occ := {}, wt := {}, comp := ({} : Std.HashMap Name Nat).insert `g 0 }
  Hyd.Opt.deepCall g `g out (fun _ => false) tail
-- a recursive call in tail position of an inlined body is not one of the function: the caller goes on after it
#guard !inTail true && inTail false

/-! ## `contify` -/

/-- `g n := if n = 0 then n else let m := n - 1; if m = 0 then w 0 n else w m n`: the program of the compiler front, where the join point is the function `w p n`. `u` is a third
call of `w`, not in tail position, in `main`, and `a` the second argument of the call `w 0 n`. -/
def progW (body : Cd') (u : Bool) (a : FVarId := v 0) : Ds := #[
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat 3)) (letV (v 1) (.fap `g #[.fvar (v 0)]) (if u then
    letV (v 2) (.fap `w #[.fvar (v 0), .fvar (v 0)]) (letV (v 3) (.fap `Nat.add #[.fvar (v 1), .fvar (v 2)]) (.return (v 3))) else .return (v 1)))),
  mkDecl `g ([v 0]) (letV (v 1) (.lit (.nat 0)) (letV (v 2) (.fap `Nat.beq #[.fvar (v 0), .fvar (v 1)]) (.cases ⟨`Bool, tobjTy, v 2, #[
    .ctorAlt cF (letV (v 3) (.lit (.nat 1)) (letV (v 4) (.fap `Nat.sub #[.fvar (v 0), .fvar (v 3)]) (letV (v 5) (.fap `Nat.beq #[.fvar (v 4), .fvar (v 1)])
      (.cases ⟨`Bool, tobjTy, v 5, #[.ctorAlt cF (letV (v 6) (.fap `w #[.fvar (v 4), .fvar (v 0)]) (.return (v 6))),
        .default (letV (v 6) (.fap `w #[.fvar (v 1), .fvar a]) (.return (v 6)))]⟩)))),
    .default (.return (v 0))]⟩))),
  mkDecl `w ([v 7, v 0]) body]
/-- The numbers of parameters of the join points, and of arguments of the jumps. -/
partial def jpArgs : Cd' → List Nat × List Nat
  | .let _ k => jpArgs k
  | .jp d k => let a := jpArgs d.value; let b := jpArgs k; (d.params.size :: (a.1 ++ b.1), a.2 ++ b.2)
  | .jmp _ as => (List.nil, List.cons as.size List.nil)
  | .cases cs => let l := cs.alts.toList.map fun a => jpArgs (Hyd.Opt.altCode a); (l.flatMap (·.1), l.flatMap (·.2))
  | _ => (List.nil, List.nil)
/-- The number of bindings `let x := y`. -/
partial def copies : Cd' → Nat
  | .let d k => copies k + (if d.value matches .fvar _ #[] then 1 else 0)
  | .jp d k => copies d.value + copies k
  | .cases cs => (cs.alts.toList.map fun a => copies (Hyd.Opt.altCode a)).sum
  | _ => 0
def ofG {α : Type} (z : α) (f : Cd' → α) (ds : Ds) : α := match ds.find? (·.name == `g) with
  | some d => match d.value with
    | .code b => f b
    | _ => z
  | none => z
def jpShape (ds : Ds) : List Nat × List Nat := ofG (List.nil, List.nil) jpArgs ds
def copiesOf (ds : Ds) : Nat := ofG 0 copies ds
/-- `g (p + n)`: in tail position, so `w` has no call that comes back. It has no value in the test: the recursion does not end. -/
def tailW : Cd' := letV (v 8) (.fap `Nat.add #[.fvar (v 7), .fvar (v 0)]) (letV (v 9) (.fap `g #[.fvar (v 8)]) (.return (v 9)))
def jc : Hyd.Opt.Opts := { joinCall := true }

#guard isNum 6 (val (progW deep false)) && isNum 15 (val (progW deep true))
-- without the rule `inline` makes two copies of the recursive call
#guard callsOf `w (after (inline nj) (progW deep false)) == 0 && callsOf `g (after (inline nj) (progW deep false)) == 3
-- with it, it leaves the two calls of `w`, and `contify` makes one join point of them
#guard callsOf `w (after (inline jc) (progW deep false)) == 2
#guard callsOf `w (after (contify jc) (progW deep false)) == 0 && callsOf `g (after (contify jc) (progW deep false)) == 2 && jpsOf (after (contify jc) (progW deep false)) == 1
#guard isNum 6 (val (after (contify jc) (progW deep false)))
-- both calls of `w` have `v 0` at the second place, so the join point has one parameter and each jump one argument; with a different variable there it has two
#guard jpShape (after (contify jc) (progW deep false)) == ([1], [1, 1]) && jpShape (after (contify jc) (progW deep false (v 4))) == ([2], [2, 2])
#guard isNum 5 (val (after (contify jc) (progW deep false (v 4)))) && isNum 5 (val (progW deep false (v 4)))
-- `shrink` removes the copies that give the other parameter its value
#guard copiesOf (after (contify jc) (progW deep false)) == 2 && copiesOf (after (shrink jc) (after (contify jc) (progW deep false))) == 0
-- `joins` and `shrink` keep the join point
#guard callsOf `g (after (shrink jc) (after (joins jc) (after (contify jc) (progW deep false)))) == 2
#guard isNum 6 (val (after (shrink jc) (after (joins jc) (after (contify jc) (progW deep false)))))
-- the call of `w` in `main` stays a call for `contify`, and `inline` takes it: it is not in tail position
#guard callsOf `w (after (contify jc) (progW deep true)) == 1 && isNum 15 (val (after (contify jc) (progW deep true)))
#guard callsOf `w (after (inline jc) (progW deep true)) == 2 && isNum 15 (val (after (inline jc) (progW deep true)))
-- a function with a recursive call in tail position only is inlined as before, and `contify` leaves it
#guard callsOf `w (after (inline jc) (progW tailW false)) == 0 && jpsOf (after (contify jc) (progW tailW false)) == 0
-- a small limit: `g` has all calls of `w`, so nothing is copied, whatever the size of `w`; with a call in `main` too, `w` is not taken
#guard jpsOf (after (contify { jc with small := 0 }) (progW deep false)) == 1 && jpsOf (after (contify { jc with small := 0 }) (progW deep true)) == 0
-- the simulation holds for a join point with a name that the program has: the calls behind the binding of `v 5` stay
#guard isNum 6 (val (Hyd.Contify.ctDs (fun f => if f == `g then some `w else none) (v 5) (progW deep false)))
-- the join point stands behind the tests that come before all calls, not at the beginning of the function: there its code can use the memory of an argument that a `cases` has taken apart
#guard ((after (contify jc) (progW deep false)).filter (·.name == `g)).all fun d => match d.value with
  | .code (.let _ (.let _ (.cases cs))) => cs.alts.toList.map (fun a => (Hyd.Opt.shapeC (0, 0, 0) (Hyd.Opt.altCode a)).1) == List.cons 1 (List.cons 0 List.nil)
  | _ => false
-- a function that stays gets no join point, and it does not become one
#guard ([[`g], [`w], [`g, `w]] : List (List Name)).all fun K =>
  let ds := progW deep false
  let ds' := afterK K (contify jc) ds
  callsOf `w ds' == 2 && jpsOf ds' == 0 && K.all fun f => ds'.find? (·.name == f) == ds.find? (·.name == f)
-- the pass is in the list, but not without the switch
#guard (items 4 {}).all fun i => i matches .one _ || i.names.contains "contify"
#guard (items 4 nj).all fun i => !i.names.contains "contify"

/-! ## The list -/

-- the three passes stand together in each group of rounds, and each name leaves out its pass everywhere
#guard (items 4 {}).all fun i => i matches .one _ || (["inline", "joins", "shrink"].all i.names.contains)
#guard ["inline", "joins", "shrink"].all fun n => (without (List.cons n List.nil) (items 4 {})).all fun i => !i.names.contains n
-- the end of the rounds `simplify`: a program where nothing changes has one round
#guard Hyd.Opt.settled mainName (progG deep) (progG deep) && !Hyd.Opt.settled mainName (progG deep) (after (joins nj) (progG deep))

end Middle.Inline.Passes.Example
