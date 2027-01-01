import Middle.LcnfCert.ArrayDecl
import Middle.LcnfCert.Search
import Middle.Inline.Hyd.LcnfMode

/-!
# `Array` and `getObjTagNat` in the front's theorem

`LcnfRun.pure` (`Front.lean`) speaks about any LCNF program `x.p` that the check relates to the kernel term. It does not say that `x.p` is
what Lean stored: the program is a step between the kernel term and the λpure program, and the check compares it with the kernel term.
So the functions that LCNF has no code for need no builtin in the semantics (`withArr`, `withTag`), and nothing in the typed run and in the
later passes: they can have code in `x.p` itself. `expand` makes this program from Lean's:

* the functions of `Array` are declarations (`arrDecls'`), over the list of the array;
* a read of the constructor number with `getObjTagNat` becomes a `cases` that goes on with the number;
* the type arguments of constructors and calls and the types of fields get the form in which the typed check compares them (`propArgs`):
  `PUnit` in the state of a loop, the type parameter of a polymorphic loop. The check erases all of these.

`expandInput` is the input of the route for this program. The names with code are not `@[extern]` in it, nor is `Array.mk`, so the route
compiles them as the user's functions and constructors. Nothing here is trusted: `lcnfPure` checks the program and `certB` relates it to
the kernel term. The meaning of the array functions on every array is proved in `ArrayDecl.lean`.

An array is then a list at run time: reading an element takes the time of its index. That is a property of the program, not of the theorem.
-/

open Lean Meta Lean.Compiler.LCNF
open Erasure.FromLCNF (Component)
open Middle.AllProg Middle.LcnfSim Middle.HeadlineL Middle.Inline.Hyd LcnfProof.Init

set_option autoImplicit false

namespace LcnfGen.Expand

local notation "[]" => List.nil

/-! ## 1. The array functions

As `arrDecls` of `ArrayDecl.lean`, with the type arguments that the typed check needs. The kernel's `Array.size` calls `List.length`. If
the program calls `List.length` itself, then its replacement `List.lengthTR` of `@[csimp]` stands in the kernel term also below `Array.size`;
so the length is counted in one of the two ways. -/

section
private def av (i : Nat) : FVarId := ⟨.num (.str .anonymous "_arr") i⟩
private def ty1 : Lean.Expr := .sort (.succ .zero)
private def arrE (a : Lean.Expr) : Lean.Expr := .app (.const ``Array (.zero :: [])) a
private def listE (a : Lean.Expr) : Lean.Expr := .app (.const ``List (.zero :: [])) a
private def natE : Lean.Expr := .const ``Nat []
private def par (i : Nat) (n : Name) (t : Lean.Expr) : Param .pure := ⟨av i, n, t, false⟩
private def lett (i : Nat) (t : Lean.Expr) (v : LetValue .pure) (k : Code .pure) : Code .pure := .let ⟨av i, .num `_x i, t, v⟩ k
private def fv (i : Nat) : Arg .pure := .fvar (av i)
/-- The type argument, as Lean's own code has it: the typed check needs it at a constructor. -/
private def tyA (i : Nat) : Arg .pure := .type (.fvar (av i))
private def pi (n : Name) (d b : Lean.Expr) : Lean.Expr := .forallE n d b .default
private def arrow (n : Name) (t : Lean.Expr) (ps : List (Param .pure)) (c : Code .pure) (r : Bool) : Decl .pure :=
  { name := n, levelParams := [], type := t, params := ps.toArray, value := .code c, recursive := r, inlineAttr? := none }

def lengthN : Name := `List.lengthTRAux._at_.Array.size.spec_1
def lengthN0 : Name := `List.length._at_.Array.size.spec_0
def getN' : Name := `List.get._at_.Array.getInternal.spec_1

/-- `length l`, with the recursion of `List.length`. -/
def lengthC0 : Code .pure :=
  .cases (.mk ``List natE (av 71) (
    Alt.alt ``List.nil #[] (lett 72 natE (.lit (.nat 0)) (.return (av 72))) ::
    Alt.alt ``List.cons #[par 73 `h (.fvar (av 70)), par 74 `t (listE (.fvar (av 70)))]
      (lett 75 natE (.const lengthN0 [] #[tyA 70, fv 74])
      (lett 76 natE (.lit (.nat 1))
      (lett 77 natE (.const ``Nat.add [] #[fv 75, fv 76]) (.return (av 77))))) :: []).toArray)

/-- `length l n`: the length of `l`, and `n`. -/
def lengthC' : Code .pure :=
  .cases (.mk ``List natE (av 31) (
    Alt.alt ``List.nil #[] (.return (av 32)) ::
    Alt.alt ``List.cons #[par 33 `h (.fvar (av 30)), par 34 `t (listE (.fvar (av 30)))]
      (lett 37 natE (.lit (.nat 1))
      (lett 35 natE (.const ``Nat.add [] #[fv 32, fv 37])
      (lett 36 natE (.const lengthN [] #[tyA 30, fv 34, fv 35]) (.return (av 36))))) :: []).toArray)

/-- `let n := length l; k`, with an accumulator (`acc`) or not; `z` is a name for the `0`. -/
private def lenLet (acc : Bool) (z n α l : Nat) (k : Code .pure) : Code .pure :=
  if acc then lett z natE (.lit (.nat 0)) (lett n natE (.const lengthN [] #[tyA α, fv l, fv z]) k)
  else lett n natE (.const lengthN0 [] #[tyA α, fv l]) k

/-- `get l n i`: the element `i` of `l`; `n` is the length of `l`, an argument of `Fin.mk` in the λ□ term. -/
def getC' (acc : Bool) : Code .pure :=
  .cases (.mk ``List (.fvar (av 40)) (av 41) (
    Alt.alt ``List.nil #[] (.unreach (.fvar (av 40))) ::
    Alt.alt ``List.cons #[par 43 `h (.fvar (av 40)), par 44 `t (listE (.fvar (av 40)))]
      (.cases (.mk ``Nat (.fvar (av 40)) (av 42) (
        Alt.alt ``Nat.zero #[] (.return (av 43)) ::
        Alt.alt ``Nat.succ #[par 45 `j natE]
          (lenLet acc 48 49 40 44
          (lett 46 (.fvar (av 40)) (.const getN' [] #[tyA 40, fv 44, fv 49, fv 45]) (.return (av 46))))
        :: []).toArray)) :: []).toArray)

def setN : Name := `List.set._at_.Array.set.spec_0

/-- `set l i v`: `l` with `v` at the index `i`. -/
def setC : Code .pure :=
  .cases (.mk ``List (listE (.fvar (av 80))) (av 81) (
    Alt.alt ``List.nil #[] (lett 90 (listE (.fvar (av 80))) (.const ``List.nil [] #[tyA 80]) (.return (av 90))) ::
    Alt.alt ``List.cons #[par 84 `h (.fvar (av 80)), par 85 `t (listE (.fvar (av 80)))]
      (.cases (.mk ``Nat (listE (.fvar (av 80))) (av 82) (
        Alt.alt ``Nat.zero #[]
          (lett 86 (listE (.fvar (av 80))) (.const ``List.cons [] #[tyA 80, fv 83, fv 85]) (.return (av 86))) ::
        Alt.alt ``Nat.succ #[par 87 `j natE]
          (lett 88 (listE (.fvar (av 80))) (.const setN [] #[tyA 80, fv 85, fv 87, fv 83])
          (lett 89 (listE (.fvar (av 80))) (.const ``List.cons [] #[tyA 80, fv 84, fv 88]) (.return (av 89)))) ::
        []).toArray)) :: []).toArray)

def dropN : Name := `List.dropLast._at_.Array.pop.spec_0

/-- `dropLast l`. Lean's code for it is `l.toArray.pop.toList`, so it cannot come from the compiled definition. -/
def dropC : Code .pure :=
  .cases (.mk ``List (listE (.fvar (av 100))) (av 101) (
    Alt.alt ``List.nil #[] (lett 102 (listE (.fvar (av 100))) (.const ``List.nil [] #[tyA 100]) (.return (av 102))) ::
    Alt.alt ``List.cons #[par 103 `h (.fvar (av 100)), par 104 `t (listE (.fvar (av 100)))]
      (.cases (.mk ``List (listE (.fvar (av 100))) (av 104) (
        Alt.alt ``List.nil #[] (lett 105 (listE (.fvar (av 100))) (.const ``List.nil [] #[tyA 100]) (.return (av 105))) ::
        Alt.alt ``List.cons #[par 106 `h (.fvar (av 100)), par 107 `t (listE (.fvar (av 100)))]
          (lett 108 (listE (.fvar (av 100))) (.const dropN [] #[tyA 100, fv 104])
          (lett 109 (listE (.fvar (av 100))) (.const ``List.cons [] #[tyA 100, fv 103, fv 108]) (.return (av 109)))) ::
        []).toArray)) :: []).toArray)

/-- `concat l v`. -/
def concatC': Code .pure :=
  .cases (.mk ``List (listE (.fvar (av 0))) (av 1) (
    Alt.alt ``List.nil #[] (lett 3 (listE (.fvar (av 0))) (.const ``List.nil [] #[tyA 0])
      (lett 4 (listE (.fvar (av 0))) (.const ``List.cons [] #[tyA 0, fv 2, fv 3]) (.return (av 4)))) ::
    Alt.alt ``List.cons #[par 5 `h (.fvar (av 0)), par 6 `t (listE (.fvar (av 0)))]
      (lett 7 (listE (.fvar (av 0))) (.const concatN [] #[tyA 0, fv 6, fv 2])
      (lett 8 (listE (.fvar (av 0))) (.const ``List.cons [] #[tyA 0, fv 5, fv 7]) (.return (av 8)))) :: []).toArray)

/-- The declarations for arrays, in the order of their calls. `acc`: the length is counted with an accumulator. -/
def arrDecls' (acc : Bool) : List (Decl .pure) :=
  arrow concatN (pi `α ty1 (pi `l (listE (.bvar 0)) (pi `v (.bvar 1) (listE (.bvar 2)))))
    (par 0 `α ty1 :: par 1 `l (listE (.fvar (av 0))) :: par 2 `v (.fvar (av 0)) :: []) concatC' true ::
  arrow ``Array.push (pi `α ty1 (pi `a (arrE (.bvar 0)) (pi `v (.bvar 1) (arrE (.bvar 2)))))
    (par 10 `α ty1 :: par 11 `a (arrE (.fvar (av 10))) :: par 12 `v (.fvar (av 10)) :: [])
    (lett 13 (listE (.fvar (av 10))) (.proj ``Array 0 (av 11))
      (lett 14 (listE (.fvar (av 10))) (.const concatN [] #[tyA 10, fv 13, fv 12])
      (lett 15 (arrE (.fvar (av 10))) (.const ``Array.mk [] #[tyA 10, fv 14]) (.return (av 15))))) false ::
  arrow ``Array.mkEmpty (pi `α ty1 (pi `c natE (arrE (.bvar 1))))
    (par 16 `α ty1 :: par 17 `c natE :: [])
    (lett 18 (listE (.fvar (av 16))) (.const ``List.nil [] #[tyA 16])
      (lett 19 (arrE (.fvar (av 16))) (.const ``Array.mk [] #[tyA 16, fv 18]) (.return (av 19)))) false ::
  arrow ``Array.emptyWithCapacity (pi `α ty1 (pi `c natE (arrE (.bvar 1))))
    (par 26 `α ty1 :: par 27 `c natE :: [])
    (lett 28 (listE (.fvar (av 26))) (.const ``List.nil [] #[tyA 26])
      (lett 29 (arrE (.fvar (av 26))) (.const ``Array.mk [] #[tyA 26, fv 28]) (.return (av 29)))) false ::
  arrow ``Array.toList (pi `α ty1 (pi `a (arrE (.bvar 0)) (listE (.bvar 1))))
    (par 20 `α ty1 :: par 21 `a (arrE (.fvar (av 20))) :: [])
    (lett 22 (listE (.fvar (av 20))) (.proj ``Array 0 (av 21)) (.return (av 22))) false ::
  arrow dropN (pi `α ty1 (pi `l (listE (.bvar 0)) (listE (.bvar 1))))
    (par 100 `α ty1 :: par 101 `l (listE (.fvar (av 100))) :: []) dropC true ::
  arrow ``Array.pop (pi `α ty1 (pi `a (arrE (.bvar 0)) (arrE (.bvar 1))))
    (par 110 `α ty1 :: par 111 `a (arrE (.fvar (av 110))) :: [])
    (lett 112 (listE (.fvar (av 110))) (.proj ``Array 0 (av 111))
      (lett 113 (listE (.fvar (av 110))) (.const dropN [] #[tyA 110, fv 112])
      (lett 114 (arrE (.fvar (av 110))) (.const ``Array.mk [] #[tyA 110, fv 113]) (.return (av 114))))) false ::
  arrow setN (pi `α ty1 (pi `l (listE (.bvar 0)) (pi `i natE (pi `v (.bvar 2) (listE (.bvar 3))))))
    (par 80 `α ty1 :: par 81 `l (listE (.fvar (av 80))) :: par 82 `i natE :: par 83 `v (.fvar (av 80)) :: []) setC true ::
  arrow ``Array.set (pi `α ty1 (pi `a (arrE (.bvar 0)) (pi `i natE (pi `v (.bvar 2) (pi `h (.const `lcErased []) (arrE (.bvar 4)))))))
    (par 91 `α ty1 :: par 92 `a (arrE (.fvar (av 91))) :: par 93 `i natE :: par 94 `v (.fvar (av 91)) :: par 95 `h (.const `lcErased []) :: [])
    (lett 96 (listE (.fvar (av 91))) (.proj ``Array 0 (av 92))
      (lett 97 (listE (.fvar (av 91))) (.const setN [] #[tyA 91, fv 96, fv 93, fv 94])
      (lett 98 (arrE (.fvar (av 91))) (.const ``Array.mk [] #[tyA 91, fv 97]) (.return (av 98))))) false ::
  arrow lengthN0 (pi `α ty1 (pi `l (listE (.bvar 0)) natE))
    (par 70 `α ty1 :: par 71 `l (listE (.fvar (av 70))) :: []) lengthC0 true ::
  arrow lengthN (pi `α ty1 (pi `l (listE (.bvar 0)) (pi `n natE natE)))
    (par 30 `α ty1 :: par 31 `l (listE (.fvar (av 30))) :: par 32 `n natE :: []) lengthC' true ::
  arrow getN' (pi `α ty1 (pi `l (listE (.bvar 0)) (pi `n natE (pi `i natE (.bvar 3)))))
    (par 40 `α ty1 :: par 41 `l (listE (.fvar (av 40))) :: par 47 `n natE :: par 42 `i natE :: []) (getC' acc) true ::
  arrow ``Array.size (pi `α ty1 (pi `a (arrE (.bvar 0)) natE))
    (par 50 `α ty1 :: par 51 `a (arrE (.fvar (av 50))) :: [])
    (lett 52 (listE (.fvar (av 50))) (.proj ``Array 0 (av 51))
      (lenLet acc 54 53 50 52 (.return (av 53)))) false ::
  arrow ``Array.getInternal (pi `α ty1 (pi `a (arrE (.bvar 0)) (pi `i natE (pi `h (.const `lcErased []) (.bvar 3)))))
    (par 60 `α ty1 :: par 61 `a (arrE (.fvar (av 60))) :: par 62 `i natE :: par 63 `h (.const `lcErased []) :: [])
    (lett 64 (listE (.fvar (av 60))) (.proj ``Array 0 (av 61))
      (lenLet acc 66 67 60 64
      (lett 65 (.fvar (av 60)) (.const getN' [] #[tyA 60, fv 64, fv 67, fv 62]) (.return (av 65))))) false :: []
end

/-! ## 2. The number of the constructor

`let t := getObjTagNat _ y; k` becomes `jp j t := k; cases y with | cᵢ _ => let r := i; jmp j r`. The kernel term has `I.ctorIdx y`, that is
the same `case` with the numbers. A function for the number does not work as well: the search then keeps `I.ctorIdx c` for a
constructor `c` as a call and does not see the number. -/

private def tv (i : Nat) : FVarId := ⟨.num (.str .anonymous "_tag") i⟩

structure TagS where
  /-- the types of the variables, collected on the way -/
  ty : Std.HashMap FVarId Lean.Expr := {}
  next : Nat := 0

abbrev TagM := StateT TagS CoreM

def note (x : FVarId) (t : Lean.Expr) : TagM Unit := modify fun s => { s with ty := s.ty.insert x t }

def fresh : TagM FVarId := modifyGet fun s => (tv s.next, { s with next := s.next + 1 })

/-- `cases y with | cᵢ _ => let r := i; jmp j r`, for `y : t`. -/
def tagCases (iv : InductiveVal) (t res : Lean.Expr) (y j : FVarId) : TagM (Code .pure) := do
  let us := t.getAppFn.constLevels!
  let mut alts : Array (Alt .pure) := #[]
  for (c, i) in iv.ctors.zipIdx do
    let some (.ctorInfo cv) := (← getEnv).find? c | throwError "no constructor {c}"
    let mut ct ← getOtherDeclBaseType c us
    for a in t.getAppArgs[0:cv.numParams] do
      if let .forallE _ _ b _ := ct then ct := b.instantiate1 a
    let mut fs : Array (Param .pure) := #[]
    for _ in [0:cv.numFields] do
      let x ← fresh
      match ct with
      | .forallE n d b _ =>
        fs := fs.push ⟨x, n, d, false⟩
        ct := b.instantiate1 (.fvar x)
      | _ => fs := fs.push ⟨x, `f, .const ``lcErased [], false⟩
    let r ← fresh
    alts := alts.push (.alt c fs (.let ⟨r, `r, .const ``Nat [], .lit (.nat i)⟩ (.jmp j #[.fvar r])))
  return .cases ⟨iv.name, res, y, alts⟩

/-- The type of the body of a function of type `t` with the parameters `ps`. -/
def resOf (t : Lean.Expr) : List (Param .pure) → Lean.Expr
  | List.nil => t
  | List.cons p ps => match t with
    | .forallE _ _ b _ => resOf (b.instantiate1 (.fvar p.fvarId)) ps
    | _ => .const ``lcErased []

/-- The calls of `getObjTagNat` at a variable of an inductive type become `cases`; `res` is the type of the code. -/
partial def tagCode (res : Lean.Expr) : Code .pure → TagM (Code .pure)
  | .let d k => do
    note d.fvarId d.type
    match d.value with
      | .const `getObjTagNat _ #[_, .fvar y] =>
        let some t := (← get).ty[y]? | return .let d (← tagCode res k)
        let .const i _ := t.getAppFn | return .let d (← tagCode res k)
        let some (.inductInfo iv) := (← getEnv).find? i | return .let d (← tagCode res k)
        let k ← tagCode res k
        let j ← fresh
        return .jp ⟨j, `_jp, #[⟨d.fvarId, d.binderName, d.type, false⟩], .forallE `t d.type res .default, k⟩ (← tagCases iv t res y j)
      | _ => return .let d (← tagCode res k)
  | .fun d k _ => do
    note d.fvarId d.type
    return .fun (← tagFun d) (← tagCode res k)
  | .jp d k => do return .jp (← tagFun d) (← tagCode res k)
  | .cases c => do
    let alts ← c.alts.mapM fun a => match a with
      | .alt n ps k _ => do
        for p in ps do note p.fvarId p.type
        return .alt n ps (← tagCode c.resultType k)
      | .default k => return .default (← tagCode c.resultType k)
    return .cases ⟨c.typeName, c.resultType, c.discr, alts⟩
  | c => return c
where
  tagFun (d : FunDecl .pure) : TagM (FunDecl .pure) := do
    for p in d.params do note p.fvarId p.type
    return ⟨d.fvarId, d.binderName, d.params, d.type, ← tagCode (resOf d.type d.params.toList) d.value⟩

def tagComp (c : Component) : TagM Component := c.mapM fun (nd : Name × Option (Decl .pure)) => do
  match nd.2 with
  | some d => match d.value with
    | .code b =>
      for p in d.params do note p.fvarId p.type
      return (nd.1, some { d with value := .code (← tagCode (resOf d.type d.params.toList) b) })
    | _ => return nd
  | none => return nd

/-- The array functions with a declaration. -/
def arrNames : List Name := (arrDecls' true).map (·.name)

/-- The array functions, in the order of their calls. -/
def arrComps(acc : Bool) : List Component := (arrDecls' acc).map fun d => (d.name, some d) :: []

/-- **The program with the declarations**, for those of the functions that it calls. `acc`: see `arrDecls'`. -/
def expand (comps : List Component) (acc : Bool := false) : CoreM (List Component) := do
  let act : TagM (List Component) := (comps.map (propComp (← getEnv))).mapM tagComp
  let comps' ← act.run' {}
  -- an array function is declared if the program calls it, or if another one that is declared does
  let called (cs : List Component) (n : Name) : Bool := cs.any fun c => c.any fun (_, d?) => match d? with
    | some { value := .code b, .. } => (Search.callsOf b).contains n
    | _ => false
  let arr := (arrComps acc).foldr (init := ([] : List Component)) fun c r =>
    if c.any fun (n, _) => called (r ++ comps') n then c :: r else r
  let names := arr.flatten.map (·.1)
  let rest := (comps'.map fun c => c.filter fun (n, _) =>
    !names.contains n && (n != `getObjTagNat || called comps' n)).filter (!·.isEmpty)
  -- the builtins that the added code needs come first, as components without code
  let code := (arr ++ rest).flatten.filterMap fun (n, d?) => d?.map fun _ => n
  let env ← getEnv
  let prims := (arr.flatten.flatMap fun (_, d?) => match d? with
    | some { value := .code b, .. } => (Erasure.FromLCNF.codeDeps true env.find? false b {}).toList
    | _ => []).eraseDups.filter fun n => !code.contains n
  let rest := (rest.map fun c => c.filter fun (n, _) => !prims.contains n).filter (!·.isEmpty)
  return prims.map (fun n => (n, none) :: []) ++ arr ++ rest

/-- **The input of the route for the declaration `f`** with the program `comps` (from `expand`). -/
def expandInput (env : Environment) (comps : List Component) (f : Name) (k : Nat := 300) : AllInL :=
  let x := lcnfInput env comps f k
  let own := comps.flatten.filterMap fun (n, d?) => d?.map fun _ => n
  let decls := x.p.pc.decls
  let ext := (LcnfProof.Checked.externsOf env comps decls).filter fun n => !own.contains n && n != ``Array.mk
  { x with p := { x.p with pc := ⟨decls, LcnfProof.Checked.viewOf decls ext⟩ } }

end LcnfGen.Expand
