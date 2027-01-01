import Middle.Inline.Hyd.Route
import Middle.Inline.Hyd.Search

/-!
# What the result of a program is

The value of a Lean program is a `Nat`, by its type. A λ□ or λpure file has no type, and at run time a constructor without fields and a
small number are the same word. So the kind of the result is computed at compile time, and `main` in `runtime/hydropus_rt.c` is told what
to print (`Kind.flags`).

`kindOf`, for λpure files, and `shapeOf`, for λ□ files, use the table of the flow analysis of the route (`Middle.Inline.Hyd.FlowC`): the
abstract values that the function `passB.main` returns. The table is used only if it passes the check `flowCB`. That each value of the program
is in the table follows from that check in the proof of `FlowC.sizes_of_flowC`; it is not stated as a theorem here.
-/

open Lean Lean.Compiler.LCNF Middle.Inline.Hyd.FlowC

namespace Hydropus

/-- What `main` prints. -/
inductive Kind where
  /-- A number: a small one in a word, or a large one. -/
  | number
  /-- A number in unary: the constructors `O` and `S` of an inductive type `nat`. -/
  | unary
  /-- No number. -/
  | object (what : String)
  /-- The compiler cannot tell whether it is a number. Each run may return one, as that of `if b then 5 else C` at `b = true`; but a constructor without fields and a small number are
  the same word, so `main` cannot tell either. -/
  | unknown (hint : String := "")
  deriving Repr, Inhabited

/-- Why `main` cannot print the result; nothing for a number. -/
def Kind.noNumber : Kind → Option String
  | .number => none
  | .unary => none
  | .object w => some s!"the result is not a number: {w}"
  | .unknown h => some s!"the compiler cannot tell whether the result is a number{h}"

/-- The names of the constructors that a function builds with a tag and a size. -/
def ctorNames (tag size : Nat) : Nat → Code .impure → List Name
  | n + 1, .let d k => (match d.value with
      | .ctor ci _ _ => if ci.cidx == tag && ci.size == size then [ci.name] else []
      | _ => []) ++ ctorNames tag size n k
  | n + 1, .jp d k => ctorNames tag size n d.value ++ ctorNames tag size n k
  | n + 1, .cases cs => cs.alts.toList.flatMap fun a => ctorNames tag size n a.getCode
  | _, _ => []

/-- A constructor of an inductive type `nat`, by the names of pass B (`….nat.c0`). -/
def isNatCtor : Name → Bool
  | .str (.str _ t) _ => t.toLower == "nat"
  | _ => false

/-- The kind that the abstract values `S` of the result have in a table; `none` if they are of several kinds. `isNat` tells the
constructors of numbers in unary by their names. -/
partial def kindIn (isNat : Name → Bool) (ds : List (Decl .impure)) (fuel : Nat) (m : Map Nat) (root : Name × Nat) : Option Kind :=
  let vals (t : Tc Nat) := tabC m t
  let names (g : Name × Nat) (tag size : Nat) : List Name := match ds.find? (·.name == g.1) with
    | some d => match d.value with
      | .code b => ctorNames tag size fuel b
      | .extern _ => []
    | none => []
  let isO (i : Ic Nat) : Bool := match i with
    | .obj g 0 0 _ => (names g 0 0).all isNat
    | _ => false
  let rec unary (todo : List (Ic Nat)) (seen : Std.HashSet (Ic Nat)) : Bool := match todo with
    | [] => true
    | i :: todo =>
      if seen.contains i then unary todo seen else
      if isO i then unary todo (seen.insert i) else match i with
      | .obj g 1 1 (List.cons (some x) List.nil) => (names g 1 1).all isNat && unary (vals (.var g x) ++ todo) (seen.insert i)
      | _ => false
  let S := vals (.res root)
  let shape : Ic Nat → Option String
    | .num => none
    | .obj g t s _ => some s!"an object of {match (names g t s).head? with | some n => s!"the constructor `{n}`" | none => s!"tag {t}"}"
    | .clo .. => some "a function"
    | .jps .. => some "a join point"
  if S.isEmpty then none
  else if S.all (· == .num) then some .number
  else if unary S {} then some .unary
  else if S.contains .num then none
  else (S.filterMap shape).head?.map .object

/-- **The kind of the result** of a λpure program, with the shortest contexts of calls that tell it; `none` if none of them does. -/
def kindOf? (ds : Array (Decl .impure)) (isNat : Name → Bool := isNatCtor) : Option Kind :=
  let l := ds.toList
  let fuel := 100000
  let P := PureVeir.Proof.RcMain.progC l
  let root := LcnfProof.PassB.mainName
  let T := reachC fuel l
  let N := numberC fuel l
  let try1 (k : Nat) : Option Kind :=
    let pk := pickC T N k
    let m := tableW pk 0 fuel 20000 10000000 P root
    if flowCB pk m fuel P (root, 0) then kindIn isNat l fuel m (root, 0) else none
  ([0, 1, 2, 4, 8].findSome? try1)

/-- `kindOf?`, with `.unknown` where the compiler cannot tell. -/
def kindOf (ds : Array (Decl .impure)) (isNat : Name → Bool := isNatCtor) : Kind := (kindOf? ds isNat).getD .unknown

/-! ## The type of the result of a λ□ program

λ□ has no types, but the constructors of a λpure program have the names that pass B gives them, with the name of the block of their inductive
type. So the constructors in the table tell of which type the result is. -/

/-- What the result of a λ□ program is known to be. -/
inductive Shape where
  /-- Each value is built from the constructors 0 and 1 of the type `i`. -/
  | ofType (i : InductiveId)
  /-- A machine integer. -/
  | number
  /-- No value of the types in question, and no machine integer. -/
  | other (what : String)
  /-- The compiler cannot tell. -/
  | unknown
  deriving Repr, Inhabited

/-- The name of a type, as in the names of its constructors. -/
def typeName (i : InductiveId) : Name := (LcnfProof.PassB.ctorInfo i 0 0).name.getPrefix

/-- The names of the constructors of a code, those it builds and those it matches on. -/
partial def ctorsC : Code .impure → List Name → List Name
  | .let d k, l => ctorsC k (match d.value with
      | .ctor ci _ _ => ci.name :: l
      | _ => l)
  | .jp (.mk _ _ _ _ v) k, l => ctorsC k (ctorsC v l)
  | .cases (.mk _ _ _ alts), l => alts.foldl (fun l a => match a with
      | .ctorAlt ci c _ => ctorsC c (ci.name :: l)
      | .default c => ctorsC c l
      | .alt _ _ _ _ => l) l
  | _, l => l

/-- Each constructor gets the tag that `f` gives to its name. -/
partial def retag (f : Name → Nat) : Code .impure → Code .impure
  | .let d k => .let { d with value := match d.value with
      | .ctor ci as h => .ctor { ci with cidx := f ci.name } as h
      | v => v } (retag f k)
  | .jp (.mk x n ps ty v) k => .jp (.mk x n ps ty (retag f v)) (retag f k)
  | .cases (.mk tn rt x alts) => .cases (.mk tn rt x (alts.map fun a => match a with
      | .ctorAlt ci c h => .ctorAlt { ci with cidx := f ci.name } (retag f c) h
      | .default c => .default (retag f c)
      | .alt n ps c h => .alt n ps c h))
  | c => c

/-- The program for the analysis, and the names of its constructors: the tag of a constructor is the place of its name in the list. So the
table tells constructors of different types apart, which at run time may be the same word. The program is only analysed, not compiled. -/
def retagDs (ds : List (Decl .impure)) : List (Decl .impure) × Array Name :=
  let code (d : Decl .impure) : List Name := match d.value with
    | .code b => ctorsC b .nil
    | .extern _ => .nil
  let (ix, ns) := (ds.flatMap code).foldl (fun (ix, ns) n => if ix.contains n then (ix, ns) else (ix.insert n ns.size, ns.push n))
    ((∅ : Std.HashMap Name Nat), (#[] : Array Name))
  (ds.map fun d => match d.value with
    | .code b => { d with value := .code (retag (fun n => ix.getD n 0) b) }
    | .extern _ => d, ns)

/-- The shape of the values of the target `t` in the table `m` of a program of `retagDs` with the constructors `ns`. -/
partial def shapeIn (types : List InductiveId) (ns : Array Name) (m : Map Nat) (t : Tc Nat) : Shape :=
  let vals (t : Tc Nat) := tabC m t
  let isC (i : InductiveId) (tag : Nat) : Bool := match ns[tag]? with
    | some n => n == (LcnfProof.PassB.ctorInfo i 0 0).name || n == (LcnfProof.PassB.ctorInfo i 1 0).name
    | none => false
  let built (i : InductiveId) (v : Ic Nat) : Bool := match v with
    | .obj _ tag _ _ => isC i tag
    | .num | .clo .. | .jps .. => false
  let rec all (i : InductiveId) (todo : List (Ic Nat)) (seen : Std.HashSet (Ic Nat)) : Bool := match todo with
    | .nil => true
    | .cons v todo =>
      if seen.contains v then all i todo seen else
      if !built i v then false else match v with
      | .obj g _ _ as => as.all (·.isSome) && all i (as.flatMap (fun x => match x with
          | some x => vals (.var g x)
          | none => .nil) ++ todo) (seen.insert v)
      | .num | .clo .. | .jps .. => false
  let S := vals t
  let what : Ic Nat → String
    | .num => "a machine number"
    | .obj _ tag _ _ => match ns[tag]? with
      | some n => s!"an object of the constructor `{n}`"
      | none => "an object"
    | .clo .. => "a function"
    | .jps .. => "a join point"
  if S.isEmpty then .unknown
  else if S.all (· == .num) then .number
  else match types.find? fun i => all i S {} with
    | some i => .ofType i
    | none =>
      if S.all fun v => types.all fun i => !built i v then
        match S.find? (· != .num) with
        | some v => .other (what v)
        | none => .unknown
      else .unknown

/-- The cases of a code: the variable, and whether an alternative names a constructor of another type than `T`. -/
def casesNot (T : Name) : Nat → Code .impure → List (FVarId × Bool)
  | n + 1, .let _ k => casesNot T n k
  | n + 1, .jp d k => casesNot T n d.value ++ casesNot T n k
  | n + 1, .cases cs => (cs.discr, cs.alts.any fun a => match a with
      | .ctorAlt info _ => info.name.getPrefix != T
      | .default _ => false) :: cs.alts.toList.flatMap fun a => casesNot T n a.getCode
  | _, _ => .nil

/-- No `match` on another type can get a value of the type `i`: in λ□ such a `match` is stuck, and in λpure it takes the alternative with
the tag of the value. -/
def matchesOK (i : InductiveId) (ds : List (Decl .impure)) (ns : Array Name) (fuel : Nat) (m : Map Nat) : Bool :=
  let T := typeName i
  let ofT (v : Ic Nat) : Bool := match v with
    | .obj _ tag _ _ => match ns[tag]? with
      | some n => n.getPrefix == T
      | none => true
    | .num | .clo .. | .jps .. => false
  (calledC m).all fun q => match ds.find? (·.name == q.1) with
    | some d => match d.value with
      | .code b => (casesNot T fuel b).all fun (x, other) => !other || (tabC m (.var q x)).all (!ofT ·)
      | .extern _ => true
    | none => true

/-- **The type of the result** of the λpure program of a λ□ program, among `types`, with the shortest contexts of calls that tell it. With
`arg? = some i` also each `match` that can get a value of `i` must be one on `i`; else the answer is `unknown`. -/
def shapeOf (ds : Array (Decl .impure)) (types : List InductiveId) (arg? : Option InductiveId := none) : Shape :=
  let (l, ns) := retagDs ds.toList
  let fuel := 100000
  let P := PureVeir.Proof.RcMain.progC l
  let root := LcnfProof.PassB.mainName
  let T := reachC fuel l
  let N := numberC fuel l
  let try1 (k : Nat) : Option Shape :=
    let pk := pickC T N k
    let m := tableW pk 0 fuel 20000 10000000 P root
    if !flowCB pk m fuel P (root, 0) then none else
    match shapeIn types ns m (.res (root, 0)) with
    | .unknown => none
    | .ofType i => match arg? with
      | some a => if matchesOK a l ns fuel m then some (.ofType i) else none
      | none => some (.ofType i)
    | .number => some .number
    | .other w => some (.other w)
  (([0, 1, 2, 4, 8] : List Nat).findSome? try1).getD .unknown

/-- The definitions for the C compiler, which `runtime/hydropus_rt.c` reads. -/
def Kind.flags : Kind → Array String
  | .number => #["-DHYDROPUS_RESULT=0"]
  | .unary => #["-DHYDROPUS_RESULT=1"]
  -- `acceptCode` (`Hydropus/Accept.lean`) refuses the next two before an executable is made
  | .object w => #["-DHYDROPUS_RESULT=2", s!"-DHYDROPUS_WHAT={(repr w).pretty 100000}"]
  | .unknown _ => #["-DHYDROPUS_RESULT=2", "-DHYDROPUS_WHAT=\"the compiler cannot tell whether it is one\""]

end Hydropus
