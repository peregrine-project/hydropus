import Middle.Inline.Spec.Example

/-!
# Applications at the jumps, and objects instead of copies: tests on the real definitions

Each program is evaluated before and after the pass. The tests also have the cases where the rule must not fire: the function is used twice, or
a call stands before the application. The second is also given to the checker by hand, and the checker refuses it.
Nothing imports this file.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec.ExampleMoves

open LcnfProof.Impure
open Middle.M4 (progP)
open Middle.Inline.Hyd (chkDecl fuelG acceptDs Push.pushDecl Push.pushTab Same.sameDs)
open LcnfProof.PassB (mkDecl letV tobjTy mainName)
open Example (PB v cF addD isNum)

abbrev Cd' := Code .impure

def jpV (j : Nat) (ps : Array Nat) (b k : Cd') : Cd' :=
  .jp (.mk (v j) (v j).name (ps.map fun p => { fvarId := v p, binderName := (v p).name, type := tobjTy, borrow := false }) tobjTy b) k

def jmpV (j : Nat) (as : Array Nat) : Cd' := .jmp (v j) (as.map fun a => .fvar (v a))

/-- `suc1 x := x + 1`: for a call that stands before the application. -/
def sucD : Decl .impure :=
  mkDecl `suc1 ([v 0]) (letV (v 1) (.lit (.nat 1)) (letV (v 2) (.fap `Nat.add #[.fvar (v 0), .fvar (v 1)]) (.return (v 2))))

/-- `sel b x := jp j f y := body; match b with | false => j (addc 2) x | _ => j (addc 3) x`, by the body of the join point. The variables: `b` is 0,
`x` is 1, `j` is 2, `f` is 3, `y` is 4. -/
def sel (body : Cd') : Decl .impure :=
  mkDecl `sel ([v 0, v 1]) (jpV 2 #[3, 4] body (.cases ⟨`Bool, tobjTy, v 0, #[
    .ctorAlt cF (letV (v 10) (.lit (.nat 2)) (letV (v 11) (.pap `addc #[.fvar (v 10)]) (jmpV 2 #[11, 1]))),
    .default (letV (v 12) (.lit (.nat 3)) (letV (v 13) (.pap `addc #[.fvar (v 12)]) (jmpV 2 #[13, 1])))]⟩))

/-- `main := sel (0 == n) 10` -/
def mainD (n : Nat) : Decl .impure :=
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat 0)) (letV (v 1) (.lit (.nat n)) (letV (v 2) (.fap `Nat.beq #[.fvar (v 0), .fvar (v 1)])
    (letV (v 3) (.lit (.nat 10)) (letV (v 4) (.fap `sel #[.fvar (v 2), .fvar (v 3)]) (.return (v 4)))))))

/-- `f y`, then `+ y`. -/
def once : Cd' := letV (v 5) (.fvar (v 3) #[.fvar (v 4)]) (letV (v 6) (.fap `Nat.add #[.fvar (v 5), .fvar (v 4)]) (.return (v 6)))
/-- `f (f y)`: the function is called twice. -/
def twice : Cd' := letV (v 5) (.fvar (v 3) #[.fvar (v 4)]) (letV (v 6) (.fvar (v 3) #[.fvar (v 5)]) (.return (v 6)))
/-- `f (suc1 y)`: a call stands before the application. -/
def late : Cd' := letV (v 7) (.fap `suc1 #[.fvar (v 4)]) (letV (v 5) (.fvar (v 3) #[.fvar (v 7)]) (.return (v 5)))

def prog (body : Cd') (n : Nat) : Array (Decl .impure) := #[mainD n, sel body, addD, sucD]
def val (ds : Array (Decl .impure)) : LcnfProof.Res IVal := evalDecl (progP PB ds) 80 mainName
def pushed (ds : Array (Decl .impure)) : Array (Decl .impure) := let T := Push.pushTab 0 ds; acceptDs PB fuelG (fun f => T[f]?) ds

/-- Partial applications and applications in the code, also in join points (`Example.clos` does not look there). -/
partial def closJ : Cd' → Nat
  | .let d k => (match d.value with
      | .pap .. => 1
      | .fvar _ as => if as.isEmpty then 0 else 1
      | _ => 0) + closJ k
  | .jp d k => closJ d.value + closJ k
  | .cases cs => cs.alts.foldl (fun n a => n + closJ (Middle.Inline.Hyd.Opt.altCode a)) 0
  | _ => 0
/-- The same in the functions that the main term reaches. -/
def closOf (ds : Array (Decl .impure)) : Nat := ((Middle.Inline.Hyd.Opt.prune mainName ds).toList.map fun d => match d.value with
  | .code b => closJ b
  | _ => 0).sum

/-- `once` with thirty more calls, so that the join point is not copied. -/
def big : Cd' := letV (v 5) (.fvar (v 3) #[.fvar (v 4)]) ((List.range 30).foldr
  (fun i k => letV (v (101 + i)) (.fap `Nat.sub #[.fvar (v (if i = 0 then 5 else 100 + i)), .fvar (v 99)]) k)
  (letV (v 6) (.fap `Nat.add #[.fvar (v 130), .fvar (v 4)]) (.return (v 6))))
def progBig (n : Nat) : Array (Decl .impure) :=
  prog (letV (v 99) (.lit (.nat 0)) big) n

/-! ## `push` -/

-- the rule fires, the checker accepts it, and the values stay: 10 + 2 + 10 with `false`, 10 + 3 + 10 with `true`
#guard (Push.pushDecl 0 (sel once)).any fun d => chkDecl (progP PB (prog once 0)) fuelG (sel once) d
#guard isNum 23 (val (prog once 0)) && isNum 23 (val (pushed (prog once 0)))
#guard isNum 22 (val (prog once 1)) && isNum 22 (val (pushed (prog once 1)))
-- the two applications are now at the jumps, where the function is known, and the round makes them direct calls
#guard closOf (prog once 0) == 3 && closOf (pushed (prog once 0)) == 4
-- after the stage no closure is left. (Without the option none is left here either: the optimiser copies a join point this small to its jumps)
#guard closOf (specHydDs 4 {} (prog once 0)) == 0
-- one round makes the application at the jump direct. (The inliner has put `sel` into `main`, where one branch is left: a partial application,
-- which stays for the elimination of dead lets, and without the option also the application)
def step (o : Middle.Inline.Hyd.Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) := (Passes.runList {} (Passes.movesRounds o).body {} ds).1
#guard closOf (step { known := false } (progBig 0)) == 1
#guard closOf (step { push := false } (progBig 0)) == 2
#guard isNum 23 (val (progBig 0)) && isNum 23 (val (step {} (progBig 0)))
#guard isNum 23 (val (Passes.runPasses {} (List.cons (Passes.movesRounds {}).pass List.nil) (prog once 0)))
-- it does not fire if the function is called twice, or if a call comes first
#guard (Push.pushDecl 0 (sel twice)).isNone
#guard (Push.pushDecl 0 (sel late)).isNone

/-- By hand: the program of `late'` below with the application before the call, at the jumps. -/
def lateHand : Decl .impure :=
  mkDecl `sel ([v 0, v 1]) (jpV 2 #[4, 5] (letV (v 7) (.fap `suc1 #[.fvar (v 4)]) (.return (v 5))) (.cases ⟨`Bool, tobjTy, v 0, #[
    .ctorAlt cF (letV (v 10) (.lit (.nat 2)) (letV (v 11) (.pap `addc #[.fvar (v 10)]) (letV (v 20) (.fvar (v 11) #[.fvar (v 1)]) (jmpV 2 #[1, 20])))),
    .default (letV (v 12) (.lit (.nat 3)) (letV (v 13) (.pap `addc #[.fvar (v 12)]) (letV (v 21) (.fvar (v 13) #[.fvar (v 1)]) (jmpV 2 #[1, 21]))))]⟩))
/-- `suc1 y; f y`: the call does not matter for the value, and the checker still refuses to move the application over it. -/
def late' : Cd' := letV (v 7) (.fap `suc1 #[.fvar (v 4)]) (letV (v 5) (.fvar (v 3) #[.fvar (v 4)]) (.return (v 5)))
#guard !chkDecl (progP PB (prog late' 0)) fuelG (sel late') lateHand
#guard isNum 13 (val (prog late' 0)) && isNum 13 (val #[mainD 0, lateHand, addD, sucD])

/-- By hand: a proposal that applies another function at one jump (`addc 2` in both). -/
def wrongHand : Decl .impure :=
  mkDecl `sel ([v 0, v 1]) (jpV 2 #[4, 5] (letV (v 6) (.fap `Nat.add #[.fvar (v 5), .fvar (v 4)]) (.return (v 6))) (.cases ⟨`Bool, tobjTy, v 0, #[
    .ctorAlt cF (letV (v 10) (.lit (.nat 2)) (letV (v 11) (.pap `addc #[.fvar (v 10)]) (letV (v 20) (.fvar (v 11) #[.fvar (v 1)]) (jmpV 2 #[1, 20])))),
    .default (letV (v 12) (.lit (.nat 2)) (letV (v 13) (.pap `addc #[.fvar (v 12)]) (letV (v 21) (.fvar (v 13) #[.fvar (v 1)]) (jmpV 2 #[1, 21]))))]⟩))
#guard !chkDecl (progP PB (prog once 0)) fuelG (sel once) wrongHand

/-! ## `known` -/

def pairI : CtorInfo := { name := `P, cidx := 0, size := 2, usize := 0, ssize := 0 }
def otherI : CtorInfo := { pairI with cidx := 1 }

/-- `sel b x`: a pair, its fields, a new pair of `as` with the constructor `i`, and its first field. -/
def again (i : CtorInfo) (as : List Nat) : Decl .impure :=
  mkDecl `sel ([v 0, v 1]) (letV (v 2) (.ctor pairI #[.fvar (v 1), .fvar (v 0)]) (.cases ⟨`P, tobjTy, v 2, #[
    .ctorAlt pairI (letV (v 3) (.oproj 0 (v 2)) (letV (v 4) (.oproj 1 (v 2)) (letV (v 5) (.ctor i (as.toArray.map fun a => .fvar (v a)))
      (letV (v 6) (.oproj 0 (v 5)) (.return (v 6)))))),
    .default (.return (v 1))]⟩))

partial def ctors : Cd' → Nat
  | .let d k => (match d.value with
      | .ctor .. => 1
      | _ => 0) + ctors k
  | .cases cs => cs.alts.foldl (fun n a => n + ctors (Middle.Inline.Hyd.Opt.altCode a)) 0
  | _ => 0
def ctorsOf (ds : Array (Decl .impure)) : Nat := match ds.find? (·.name == `sel) with
  | some d => (match d.value with
    | .code b => ctors b
    | _ => 0)
  | none => 0
def progK (d : Decl .impure) : Array (Decl .impure) := #[mainD 0, d]

-- the second pair is the first one; the value stays
#guard ctorsOf (progK (again pairI ([3, 4]))) == 2 && ctorsOf (Same.sameDs {} (progK (again pairI ([3, 4])))) == 1
#guard isNum 10 (val (progK (again pairI ([3, 4])))) && isNum 10 (val (Same.sameDs {} (progK (again pairI ([3, 4])))))
-- not with another order of the fields, with a field twice, or with another constructor
#guard ctorsOf (Same.sameDs {} (progK (again pairI ([4, 3])))) == 2
#guard ctorsOf (Same.sameDs {} (progK (again pairI ([3, 3])))) == 2
#guard ctorsOf (Same.sameDs {} (progK (again otherI ([3, 4])))) == 2

/-! ## The functions that stay -/

/-- The whole list, with the functions `K` that stay. -/
def keeping (K : List Name) (ds : Array (Decl .impure)) : Array (Decl .impure) := Passes.runPasses (.ofList K) (Passes.defaultPasses 4 {}) ds
/-- The function `f` is the same before and after the list. -/
def stays (K : List Name) (f : Name) (ds : Array (Decl .impure)) : Bool := (keeping K ds).find? (·.name == f) == ds.find? (·.name == f)

-- each function of the set stays, and without the set the list changes it; the value is the same
#guard stays (List.cons `sel List.nil) `sel (progK (again pairI ([3, 4]))) && !stays List.nil `sel (progK (again pairI ([3, 4])))
#guard stays (List.cons `sel List.nil) `sel (prog twice 0) && !stays List.nil `sel (prog twice 0)
#guard ([List.nil, [`sel], [`addc], [`sel, `addc, `suc1], [mainName]] : List (List Name)).all fun K =>
  isNum 23 (val (keeping K (prog once 0))) && isNum 16 (val (keeping K (prog twice 0))) && isNum 14 (val (keeping K (prog late 0)))

/-! ## The options -/

-- both off: the list does not have these rounds; and a name leaves out a pass in both groups of rounds
#guard ((Passes.items 4 {}).filter (·.pass.name == "moves")).length == 1
#guard (Passes.items 4 { push := false, known := false }).all (·.pass.name != "moves")
#guard (Passes.without (List.cons "push" List.nil) (Passes.items 4 {})).all fun i => !i.names.contains "push"

end Middle.Inline.Spec.ExampleMoves
