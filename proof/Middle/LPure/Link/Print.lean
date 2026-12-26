import Middle.LPure.Link.Box

/-!
# The printer of λpure programs in Peregrine's format

`printProg ds expected`: the λpure program `ds` of Hydropus, whose entry is `passB.main`, as a text that `peregrine lambdapure` reads.

* The variables of a declaration get the numbers of their places in `varsD d`, the list of its variables.
* A comparison is bound at `(enum "Bool" u8)`, and the alternatives of a `cases` on it are those of `Bool`.
* Two constructors of a mutual block may have one name; `ctorName` separates them by the tag and the number of fields.
* The section `inductives` is made from the constructors that the program uses; the reader does not use it.

It refuses: a declaration without code or with the name of a builtin, two declarations of one name, a name that does not survive
printing, `Nat.succ` (which the format does not have), scalar fields and stores, a literal of type `USize`, types outside `tyTable`,
code after reference counting, and an expected result that is not an S-expression. It does not check that variables are bound. `Middle/LPure/Link/PrintRead.lean` has the theorem.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.LPure.Link

open LBBoundary.Parse (SX render isAtomChar)
open LcnfProof.PassB.N (natPrimsB)

/-! ## The variables of a declaration -/

def argVars (as : Array (Arg .impure)) : List FVarId :=
  as.toList.filterMap fun
    | .fvar x => some x
    | _ => none

/-- The variables that a value reads. -/
def varsV : LetValue .impure → List FVarId
  | .ctor _ as _ => argVars as
  | .oproj _ x _ => [x]
  | .uproj _ x _ => [x]
  | .sproj _ _ x _ => [x]
  | .fap _ as _ => argVars as
  | .pap _ as _ => argVars as
  | .fvar x as => x :: argVars as
  | _ => []

mutual
/-- The variables of code, bound or read. -/
def varsC : Code .impure → List FVarId
  | .let d k => d.fvarId :: varsV d.value ++ varsC k
  | .jp (.mk j _ ps _ b) k => j :: ps.toList.map (·.fvarId) ++ varsC b ++ varsC k
  | .jmp j as => j :: argVars as
  | .cases (.mk _ _ x alts) => x :: varsAs alts
  | .return x => [x]
  | _ => []

def varsAs : Array (Alt .impure) → List FVarId
  | ⟨l⟩ => varsAl l

def varsAl : List (Alt .impure) → List FVarId
  | [] => []
  | a :: l => varsA a ++ varsAl l

def varsA : Alt .impure → List FVarId
  | .alt _ _ c _ => varsC c
  | .ctorAlt _ c _ => varsC c
  | .default c => varsC c
end

/-- The variables of a declaration, each once. -/
def varsD (d : Decl .impure) (b : Code .impure) : List FVarId := (d.params.toList.map (·.fvarId) ++ varsC b).eraseDups

/-! ## The constructors of a program -/

mutual
def ctorsC : Code .impure → List CtorInfo
  | .let d k => (match d.value with | .ctor i _ _ => [i] | _ => []) ++ ctorsC k
  | .jp (.mk _ _ _ _ b) k => ctorsC b ++ ctorsC k
  | .cases (.mk _ _ _ alts) => ctorsAs alts
  | _ => []

def ctorsAs : Array (Alt .impure) → List CtorInfo
  | ⟨l⟩ => ctorsAl l

def ctorsAl : List (Alt .impure) → List CtorInfo
  | [] => []
  | a :: l => ctorsA a ++ ctorsAl l

def ctorsA : Alt .impure → List CtorInfo
  | .alt _ _ c _ => ctorsC c
  | .ctorAlt i c _ => i :: ctorsC c
  | .default c => ctorsC c
end

/-- The constructors of a program, each once. -/
def ctorsDs (ds : List (Decl .impure)) : List CtorInfo :=
  (ds.flatMap fun d => match d.value with | .code b => ctorsC b | .extern _ => []).foldr
    (fun i l => if l.any fun j => j.name == i.name && j.cidx == i.cidx && j.size == i.size then l else i :: l) []

/-- The printed name of a constructor. -/
def ctorName (cs : List CtorInfo) (i : CtorInfo) : String :=
  if cs.any fun j => j.name == i.name && (j.size != i.size || j.cidx != i.cidx)
  then s!"{i.name}#{i.cidx}#{i.size}" else i.name.toString

/-! ## The parts of code -/

def pNum (n : Nat) : SX := .raw (toString n)

def pVar (L : List FVarId) (x : FVarId) : E SX :=
  if x ∈ L then .ok (pNum (L.idxOf x)) else .error s!"unbound variable {x.name}"

def pTy : Lean.Expr → E SX
  | .const n _ => match tyTable.find? (·.2 == n) with
    | some (s, _) => .ok (.raw s)
    | none => .error s!"the format has no type {n}"
  | _ => .error "the format has no such type"

def pArg (L : List FVarId) : Arg .impure → E SX
  | .fvar x => do return .list [.raw "var", ← pVar L x]
  | _ => .ok (.raw "erased")

def pArgs (L : List FVarId) (as : Array (Arg .impure)) : E SX := do return .list (← as.toList.mapM (pArg L))

def pCI (name : String) (c s : Nat) : SX := .list [.raw "ctor_info", .str name, pNum c, pNum s, pNum 0, pNum 0]

/-- The printed name of a function: one that the reader gives back, and not `Nat.succ`. -/
def pFn (f : Name) : E SX :=
  if f = ``Nat.succ then .error "the format has no builtin Nat.succ"
  else if rdName f.toString = f then .ok (.str f.toString)
  else .error s!"a name that the format does not carry: {f}"

def pValue (L : List FVarId) (cs : List CtorInfo) : LetValue .impure → E SX
  | .lit (.nat n) => .ok (.list [.raw "lit_nat", pNum n])
  | .lit (.str s) => .ok (.list [.raw "lit_str", .str s])
  | .lit (.uint8 n) => .ok (.list [.raw "lit_u8", pNum n.toNat])
  | .lit (.uint16 n) => .ok (.list [.raw "lit_u16", pNum n.toNat])
  | .lit (.uint32 n) => .ok (.list [.raw "lit_u32", pNum n.toNat])
  | .lit (.uint64 n) => .ok (.list [.raw "lit_u64", pNum n.toNat])
  | .lit (.usize _) => .error "a literal of type USize"
  | .erased => .ok (.raw "erased")
  | .ctor i as _ => do
    if i.usize = 0 ∧ i.ssize = 0 then return .list [.raw "ctor", pCI (ctorName cs i) i.cidx i.size, ← pArgs L as]
    else .error s!"a constructor with scalar fields: {i.name}"
  | .oproj i x _ => do return .list [.raw "oproj", pNum i, ← pVar L x]
  | .uproj i x _ => do return .list [.raw "uproj", pNum i, ← pVar L x]
  | .sproj n o x _ => do return .list [.raw "sproj", pNum n, pNum o, ← pVar L x]
  | .fap f as _ => do return .list [.raw "fap", ← pFn f, ← pArgs L as]
  | .pap f as _ => do return .list [.raw "pap", ← pFn f, ← pArgs L as]
  | .fvar x as => do return .list [.raw "ap", ← pVar L x, ← pArgs L as]
  | _ => .error "a value after reference counting"

def pParam (L : List FVarId) (p : Param .impure) : E SX := do return .list [← pVar L p.fvarId, ← pTy p.type]

/-- The type of a `let`: that of a comparison is `Bool`. -/
def pLetTy (d : LetDecl .impure) : E SX :=
  match cmpOf? d.value with
  | some _ => .ok (.list [.raw "enum", .str "Bool", .raw "u8"])
  | none => pTy d.type

/-- The name of an alternative's constructor and its number of fields; `isB`: the `cases` is on a comparison. -/
def pAltCI (cs : List CtorInfo) (isB : Bool) (i : CtorInfo) : SX :=
  if isB then pCI (if i.cidx = 0 then "Bool.false" else "Bool.true") i.cidx 0 else pCI (ctorName cs i) i.cidx i.size

mutual
/-- The code; `B`: the variables that hold the result of a comparison. -/
def pCode (L : List FVarId) (cs : List CtorInfo) (B : List FVarId) : Code .impure → E SX
  | .unreach _ => .ok (.raw "unreach")
  | .let d k => do
    let x ← pVar L d.fvarId
    let t ← pLetTy d
    let v ← pValue L cs d.value
    return .list [.raw "let", x, t, v, ← pCode L cs (if (cmpOf? d.value).isSome then d.fvarId :: B else B.erase d.fvarId) k]
  | .jp (.mk j _ ps _ b) k => do
    let j' ← pVar L j
    let ps' ← ps.toList.mapM (pParam L)
    let b' ← pCode L cs (B.filter fun x => !ps.any (·.fvarId == x)) b
    return .list [.raw "jp", j', .list ps', b', ← pCode L cs (B.erase j) k]
  | .jmp j as => do return .list [.raw "jmp", ← pVar L j, ← pArgs L as]
  | .cases (.mk _ _ x alts) => do
    let x' ← pVar L x
    return .list [.raw "cases", x', .list (← pAs L cs B (B.contains x) alts)]
  | .return x => do return .list [.raw "ret", ← pVar L x]
  | _ => .error "a scalar store, or code after reference counting"

def pAs (L : List FVarId) (cs : List CtorInfo) (B : List FVarId) (isB : Bool) : Array (Alt .impure) → E (List SX)
  | ⟨l⟩ => pAl L cs B isB l

def pAl (L : List FVarId) (cs : List CtorInfo) (B : List FVarId) (isB : Bool) : List (Alt .impure) → E (List SX)
  | [] => .ok []
  | a :: l => do return (← pAlt L cs B isB a) :: (← pAl L cs B isB l)

def pAlt (L : List FVarId) (cs : List CtorInfo) (B : List FVarId) (isB : Bool) : Alt .impure → E SX
  | .ctorAlt i k _ => do return .list [.raw "alt", pAltCI cs isB i, ← pCode L cs B k]
  | .default k => do return .list [.raw "default", ← pCode L cs B k]
  | .alt _ _ _ _ => .error "an alternative of the pure phases"
end

def pDecl (cs : List CtorInfo) (d : Decl .impure) : E SX :=
  match d.value with
  | .extern _ => .error s!"a declaration without code: {d.name}"
  | .code b => do
    let L := varsD d b
    let f ← pFn d.name
    let ps ← d.params.toList.mapM (pParam L)
    let t ← pTy d.type
    return .list [.raw "decl", f, .list ps, t, ← pCode L cs [] b]

/-! ## The program -/

/-- The section `inductives`: the constructors by the prefix of their names, with object fields only. -/
def pInds (cs : List CtorInfo) : SX :=
  let ctor (n : String) (c s : Nat) : SX := .list [.raw "constructor", .str n, pNum c, pNum 0, pNum s, pCI n c s,
    .list ((List.range s).map fun j => .list [.raw "object", pNum j, .raw "tobj"])]
  let ind (i : CtorInfo) : String := i.name.getPrefix.toString
  .list (.raw "inductives" :: .list [.raw "inductive", .str "Bool", pNum 0, .raw "u8",
      .list [ctor "Bool.false" 0 0, ctor "Bool.true" 1 0]] ::
    (cs.map ind).eraseDups.map fun n =>
      -- `Bool` of the format is the enumeration; the objects of `Bool` are another inductive
      .list [.raw "inductive", .str (n ++ ".obj"), pNum 0, .raw "tobj",
        .list ((cs.filter fun i => ind i == n).map fun i => ctor (ctorName cs i) i.cidx i.size)])

mutual
/-- `LBBoundary.Parse.Good`, computed: every bare word is a nonempty word of atom characters. -/
def goodB : SX → Bool
  | .raw s => !s.toList.isEmpty && s.toList.all isAtomChar
  | .str _ => true
  | .list l => goodBL l

def goodBL : List SX → Bool
  | [] => true
  | x :: xs => goodB x && goodBL xs
end

/-- The program as an S-expression. -/
def progSX (ds : Array (Decl .impure)) (expected : SX) : E SX := do
  namesOk' ds
  let cs := ctorsDs ds.toList
  let f ← pFn LcnfProof.PassB.mainName
  let es ← ds.toList.mapM (pDecl cs)
  return .list [.raw "impure_program", f, .list (.raw "decls" :: es), .list [.raw "externs"], pInds cs, .list [.raw "expected", expected]]
where
  /-- No two declarations have one name, and none has the name of a builtin. -/
  namesOk' (ds : Array (Decl .impure)) : E Unit :=
    if (ds.toList.map (·.name)).Nodup then
      match ds.find? fun d => (natPrimsB d.name).isSome with
      | some d => .error s!"a declaration has the name of the builtin {d.name}"
      | none => .ok ()
    else .error "two declarations of one name"

/-- **The printer.** -/
def printProg (ds : Array (Decl .impure)) (expected : SX) : E String := do
  let e ← progSX ds expected
  if goodB e then return render e else .error "a word that the format does not carry"

end Middle.LPure.Link
