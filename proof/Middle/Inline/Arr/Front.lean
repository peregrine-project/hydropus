import Front.Lcnf.Pass
import LcnfProof.Checked
import LcnfProof.PassBN.EndToEnd
import Middle.M4.GlobP
import Middle.M4.UncurryP
import Middle.Uncurry.Dead
import Middle.Known.Defs
import Middle.LBoxNat.ParamsKS
import Middle.Inline.Arr.Find
import Middle.Inline.Arr.Copy
import Middle.Inline.Arr.ImplS
import Middle.Inline.Arr.WordSim
import Middle.Inline.Hyd.Fast.Front

/-!
# Lean's primitive types in the front `.compiler`

Lean's compiler has no code for the functions that its run-time system implements (`@[extern]`). `arrComps` computes the components of a program in which
each of them has code:

* a function with an equation (`Eqs.lean`) or in the table `impls` is replaced by the one with code;
* **any other function with a definition in Lean is compiled as its definition**, under another name (`defName`), also if Lean's compiler has no code for
  it for another reason. So the functions on strings are ordinary code over byte arrays;
* the constructor, the field and a match of a primitive type are the functions of their equations, except in the functions of the interface itself;
* a literal of a machine word is its number, and a string literal is its bytes.

What remains without code is `opaque` in Lean, or recursive by a recursor; `noCode` reports it. The operations on numbers and words of the front stay.

`arrFront` is the front up to λpure for these components. Of the λ□ passes it runs only the removal of the parameters of constructors
(`dpProgK`): then an instance as `instInhabitedNat` is a static constant, which `globDsP` makes once. The other passes inline the array functions, which
must stay.
-/

open Lean Lean.Compiler.LCNF Erasure LcnfProof

namespace Middle.Inline.Arr

/-- The functions on machine words that a function with code replaces: `USize` is its number here (`implT`). -/
def wordSwaps : List (Name × Name) :=
  [(``System.Platform.getNumBits, ``Impl.numBits),
   (``USize.ofNat, ``Impl.uofNat), (``USize.toNat, ``Impl.uofNat), (``USize.add, ``Impl.uadd), (``USize.mul, ``Impl.umul), (``USize.sub, ``Impl.usub),
   (``USize.decLt, ``Nat.decLt), (``USize.decLe, ``Nat.decLe), (``USize.decEq, ``Nat.decEq),
   (``ImplW.ofNat8, ``UInt8.ofNat), (``ImplW.ofNat16, ``UInt16.ofNat), (``ImplW.ofNat32, ``UInt32.ofNat), (``ImplW.ofNat64, ``UInt64.ofNat)]

/-- **The table of the front**: Lean's function, and the one with code. -/
def impls : List (Name × Name) := prims.flatMap (·.swaps) ++ wordSwaps

/-- The names of a function in the program: its own, and that of its copy if the replacement changed its body (`Repl.lean`). -/
def implNames (g : Name) : List Name := [g, .str g "_repl"]

/-- **The functions of the λpure program that may be linked**: the constants of the Lean functions of the interface, for the λ□ program `lenv`. -/
def wantOf (lenv : GlobalDeclarations) : List (Name × Name) :=
  primImpls.flatMap fun g => (implNames g).map fun n => (LcnfProof.PassB.constName lenv (toKername n), g)

/-! ## The code of a constant -/

def isBuiltin (f : Name) : Bool := AsmNat.natOps.any fun op => op.name == f

/-- The name of the definition of `f` as a function with code. -/
def defName (f : Name) : Name := .str f "_hydropus_def"

/-- `T.ctorIdx`, the number of the constructor of a value of the inductive type `T`, which Lean defines by a match. -/
def ctorIdxOf (env : Environment) (t : Name) : Option Name :=
  if (env.find? t matches some (.inductInfo _)) && env.contains (.str t "ctorIdx") then some (.str t "ctorIdx") else none

/-- `T.ctorIdx` for itself and for its fast version `T.ctorIdx._impl`. That one reads the tag of an object, so it has no code here, and the definition is
compiled. -/
def tagFn (env : Environment) (f : Name) : Option Name := match f with
  | .str (.str t "ctorIdx") "_impl" => ctorIdxOf env t
  | .str t "ctorIdx" => ctorIdxOf env t
  | _ => none

/-- The code in which a read of the tag of a variable of an inductive type `T` (`getObjTagNat`, from the body of `T.ctorIdx._impl`) is a call of
`T.ctorIdx`. The state has the types of the variables. -/
partial def tagsC (env : Environment) : Code .pure → StateM (Std.HashMap FVarId Lean.Expr) (Code .pure)
  | .let d k => do
    modify (·.insert d.fvarId d.type)
    let v ← match d.value with
      | .const `getObjTagNat _ as _ => do
        let some (.fvar y) := as.back? | pure d.value
        let some t := (← get)[y]? | pure d.value
        let .const i us := t.getAppFn | pure d.value
        match ctorIdxOf env i with
        | some f => pure (.const f us ((t.getAppArgs.map fun _ => .erased).push (.fvar y)))
        | none => pure d.value
      | v => pure v
    return .let { d with value := v } (← tagsC env k)
  | .fun (.mk x n ps t v) k h => do
    note ps
    return .fun (.mk x n ps t (← tagsC env v)) (← tagsC env k) h
  | .jp (.mk x n ps t v) k => do
    note ps
    return .jp (.mk x n ps t (← tagsC env v)) (← tagsC env k)
  | .cases (.mk tn rt x alts) => do
    let alts : Array (Alt .pure) ← alts.mapM fun a : Alt .pure => match a with
      | .alt n ps c h => do
        note ps
        return .alt n ps (← tagsC env c) h
      | .default c => return .default (← tagsC env c)
    return .cases (.mk tn rt x alts)
  | c => return c
where note (ps : Array (Param .pure)) : StateM (Std.HashMap FVarId Lean.Expr) Unit := modify fun m => ps.foldl (fun m p => m.insert p.fvarId p.type) m

/-- The function with code for `f`: from `impls`, from the theorem `f._hydropus_eq : @f = @g` (`Eqs.lean`) if `f` is external and not a builtin of
the front, or the definition of `f` (`defName`). -/
def implIn (env : Environment) (f : Name) : Option Name := (impls.lookup f) <|> (do
  guard (isExtern env f && !isBuiltin f)
  let some (.thmInfo t) := env.find? (.str f "_hydropus_eq") | none
  let some (_, .const f' _, .const g _) := t.type.eq? | none
  guard (f' == f)
  return g) <|> (do
  let h ← tagFn env f
  guard (env.contains (defName h))
  return defName h) <|> if env.contains (defName f) then some (defName f) else none

/-- Lean's compiler has no code for the function `f`, and `f` has a definition. It has another way for a `@[macro_inline]` function, and for one with a
`@[csimp]` theorem or `@[implemented_by]`. -/
def lacksCode (env : Environment) (f : Name) : Bool :=
  !(Compiler.hasMacroInlineAttribute env f) && !((Compiler.CSimp.ext.getState env).map.contains f) && !isBuiltin f && (implIn env f).isNone && (Compiler.getImplementedBy? env f).isNone && !hasInitAttr env f && !isCasesOnRecursor env f && !isNoConfusion env f &&
  !(Meta.Match.Extension.getMatcherInfo? env f).isSome && (env.getProjectionFnInfo? f).isNone && (match env.find? f with
    | some (.defnInfo _) => match getDeclCore? env baseExt f with
      | some d => (d.value matches .extern _)
      | none => true
    | _ => false)

/-- `e` with each constant `c` replaced by `defName c` if the environment has it. -/
def useDefs (env : Environment) (e : Lean.Expr) : Lean.Expr := e.replace fun
  | .const c us => if env.contains (defName c) then some (.const (defName c) us) else none
  | _ => none

/-- The constants of the code, and the functions that open the primitive types that it opens. -/
partial def constsC : Code .pure → List Name
  | .let d k => (match d.value with
      | .const n _ _ _ => [n]
      | .proj t _ _ _ => opened t
      | .lit (.str _) => [``ByteArray.emptyWithCapacity, ``ByteArray.push]
      | _ => []) ++ constsC k
  | .fun (.mk _ _ _ _ v) k _ => constsC v ++ constsC k
  | .jp (.mk _ _ _ _ v) k => constsC v ++ constsC k
  | .cases (.mk tn _ _ alts) => opened tn ++ alts.toList.flatMap fun
      | .alt _ _ c _ => constsC c
      | .default c => constsC c
  | _ => []
where opened (t : Name) : List Name := (prims.filter (·.type == t)).map (·.contents)

/-- The constants that the code of `n` calls.Lean's compiler puts another function in place of one with `@[csimp]` or `@[implemented_by]`; a function
without code calls those of its definition. -/
def callsOf (env : Environment) (n : Name) : Array Name :=
  match (Compiler.CSimp.ext.getState env).map.find? n with
  | some e => #[e.toDeclName]
  | none => match Compiler.getImplementedBy? env n with
    | some g => #[g]
    | none => match FromLCNF.declCode? (getDeclCore? env baseExt n) with
      | some c => (constsC c).toArray
      | none => match env.find? n with
        | some (.defnInfo d) => if lacksCode env n then d.value.getUsedConstants else #[]
        | _ => #[]

/-- Does a run of `g` call `f`? -/
partial def reaches (env : Environment) (f g : Name) : Bool := (go g {}).2
where go (n : Name) (seen : NameSet) : NameSet × Bool :=
  if n == f then (seen, true) else if seen.contains n then (seen, false) else
  (callsOf env n).foldl (init := (seen.insert n, false)) fun (seen, b) m => if b then (seen, b) else go m seen

/-- **Compile the definition of `f` as the function `defName f`**, if Lean's compiler has no code for `f`. A function that the definition calls may lack
code too, or Lean's compiler may use a fast version of it that calls `f` again; then it is compiled from its definition as well (`fuel` is the depth).
Lean's kernel checks the new definition; it is `f` by definition. If Lean's compiler refuses it, there is none. -/
def addDef (f : Name) (always : Bool := false) : (fuel : Nat) → CoreM Unit
  | 0 => pure ()
  | fuel + 1 => do
    let env₀ ← getEnv
    unless (always || lacksCode env₀ f) && !env₀.contains (defName f) do return
    let some (.defnInfo d) := env₀.find? f | return
    try
      for c in d.value.getUsedConstants do
        if reaches env₀ f c then addDef c true fuel
        else if lacksCode (← getEnv) c && !isExtern env₀ c then addDef c false fuel
      let env ← getEnv
      let decl := .defnDecl { d with name := defName f, value := useDefs env d.value, all := [defName f], safety := d.safety }
      withOptions (fun o => (Compiler.compiler.relaxedMetaCheck.set o true)) do
        addDecl decl
        compileDecl decl
      unless (getDeclCore? (← getEnv) baseExt (defName f)).isSome do setEnv env₀
    catch _ => setEnv env₀

/-- A type, with `Nat` in place of `USize`, and of `NonScalar` and `PNonScalar`, which the loop of `Array.map` uses for elements of any type. -/
def implT (e : Lean.Expr) : Lean.Expr := e.replace fun
  | .const ``USize _ => some (.const ``Nat .nil)
  | .const ``NonScalar _ => some (.const ``Nat .nil)
  | .const ``PNonScalar _ => some (.const ``Nat .nil)
  | _ => none

def implPs (ps : Array (Param .pure)) : Array (Param .pure) := ps.map fun p => { p with type := implT p.type }

/-- A literal of a machine word is a number: the value of a word in the semantics of LCNF is its number. -/
def litNat : LitValue → LitValue
  | .nat n => .nat n
  | .str s => .str s
  | .uint8 n => .nat n.toNat
  | .uint16 n => .nat n.toNat
  | .uint32 n => .nat n.toNat
  | .uint64 n => .nat n.toNat
  | .usize n => .nat n.toNat

/-- The field of the value `x` of the primitive type `p`, as a call of a function with code. -/
def contentsOf (r : Name → Option Name) (p : PrimType) (x : FVarId) : LetValue .pure :=
  .const ((r p.contents).getD p.contents) (List.replicate p.pars .zero) ((Array.replicate p.pars .erased).push (.fvar x))

/-- `let x := s; k` for a string literal `s`: a string is a structure with a byte array and a proof (`ImplS.lits_eq`). -/
def litStr (r : Name → Option Name) (d : LetDecl .pure) (s : String) (k : Code .pure) : CoreM (Code .pure) := do
  let bytes : Lean.Expr := .const ``ByteArray .nil
  let mk (n : Name) (t : Lean.Expr) (v : LetValue .pure) : CoreM (LetDecl .pure) := return ⟨← mkFreshFVarId, n, t, v⟩
  let zero ← mk `n (.const ``Nat .nil) (.lit (.nat 0))
  let first ← mk `b bytes (.const ((r ``ByteArray.emptyWithCapacity).getD ``ByteArray.emptyWithCapacity) .nil #[.fvar zero.fvarId])
  let mut lets := #[zero, first]
  let mut b := first.fvarId
  for (n, l) in ImplS.litNs s do
    let n ← mk `n (.const ``Nat .nil) (.lit (.nat n))
    let l ← mk `l (.const ``Nat .nil) (.lit (.nat l))
    let b' ← mk `b bytes (.const ``ImplS.litB .nil #[.fvar b, .fvar n.fvarId, .fvar l.fvarId])
    lets := lets ++ #[n, l, b']
    b := b'.fvarId
  let str : LetDecl .pure := { d with value := .const ``String.ofByteArray .nil #[.fvar b, .erased] }
  return lets.foldr (init := .let str k) fun d k => .let d k

/-! ### Structures that are numbers

A machine word is its number, but in Lean it is a structure over `BitVec`, that over `Fin`, and that a number with a proof. So the rule is: **a structure
whose only field that is no proof is a number, or such a structure, is that number**. It covers `Char` and the positions in a string, and a user's own. -/

/-- The parameters of the structure `s` and the position of its field that is a number, if `s` is such a structure. `fuel` is the depth. -/
def numField (s : Name) : (fuel : Nat) → MetaM (Option (Nat × Nat))
  | 0 => return none
  | fuel + 1 => do
    let env ← getEnv
    let some (.inductInfo iv) := env.find? s | return none
    if s == ``Nat || iv.isRec || iv.numIndices != 0 || isClass env s then return none
    let [c] := iv.ctors | return none
    let some (.ctorInfo cv) := env.find? c | return none
    Meta.forallTelescope cv.type fun xs _ => do
      let mut found : Option Nat := none
      for i in [0:cv.numFields] do
        let some x := xs[cv.numParams + i]? | return none
        let t ← Meta.inferType x
        if ← Meta.isProp t then continue
        if found.isSome then return none
        let .const h _ := t.getAppFn | return none
        unless h == ``Nat || (← numField h fuel).isSome do return none
        found := some i
      return found.map fun i => (cv.numParams, i)

/-- What the front does with the constants and the structures of a code. -/
structure Opn where
  env : Environment
  /-- the function with code -/
  r : Name → Option Name
  /-- the primitive types are opened by functions -/
  opens : Bool
  /-- the structures that are numbers, with their parameters and the position of the field -/
  nums : List (Name × Nat × Nat)

/-- The value of the field `i` of the variable `x` of the structure `t`. -/
def Opn.proj (o : Opn) (t : Name) (i : Nat) (x : FVarId) : LetValue .pure :=
  match o.nums.lookup t with
  | some (_, j) => if i == j then .fvar x #[] else .erased
  | none => match if o.opens then prims.find? (·.type == t) else none with
    | some p => contentsOf o.r p x
    | none => .proj t i x

/-- The value of an application of the constant `n`. -/
def Opn.const (o : Opn) (n : Name) (us : List Level) (as : Array (Arg .pure)) : LetValue .pure :=
  if primCtors.contains n && !o.opens then .const n us as else
  match o.r n with
  | some g => .const g us as
  | none => match o.env.find? n with
    | some (.ctorInfo c) => match o.nums.lookup c.induct with
      | some (m, j) => match as[m + j]? with
        | some (.fvar x) => .fvar x #[]
        | some _ => .erased
        | none => .const n us as
      | none => .const n us as
    | _ => match o.env.getProjectionFnInfo? n with
      | some p => match o.env.find? p.ctorName, as.back? with
        | some (.ctorInfo c), some (.fvar x) =>
          if !p.fromClass && as.size == p.numParams + 1 then o.proj c.induct p.i x else .const n us as
        | _, _ => .const n us as
      | none => .const n us as

/-- **The code with the functions replaced**, the literals by numbers, and the structures opened as `o` says. The loop of
`Array.map` writes a value of the type `NonScalar` at the place it has read; the program never looks at it, and here it is the number 0. -/
partial def implC (o : Opn) : Code .pure → CoreM (Code .pure)
  | .let d k => do
    let k ← implC o k
    let d := { d with type := implT d.type }
    match d.value with
    | .const ``instInhabitedNonScalar.default _ _ _ => return .let { d with value := .lit (.nat 0) } k
    | .const n us as _ => return .let { d with value := o.const n us as } k
    | .lit (.str s) => litStr o.r d s k
    | .lit l => return .let { d with value := .lit (litNat l) } k
    | .proj t i x _ => return .let { d with value := o.proj t i x } k
    | _ => return .let d k
  | .fun (.mk x n ps t v) k h => return .fun (.mk x n (implPs ps) (implT t) (← implC o v)) (← implC o k) h
  | .jp (.mk x n ps t v) k => return .jp (.mk x n (implPs ps) (implT t) (← implC o v)) (← implC o k)
  | .cases (.mk tn rt x alts) => do
    let alts : Array (Alt .pure) ← alts.mapM fun a : Alt .pure => match a with
      | .alt n ps c h => return .alt n (implPs ps) (← implC o c) h
      | .default c => return .default (← implC o c)
    let opened : Bool := (o.nums.lookup tn).isSome || (o.opens && prims.any (·.type == tn))
    let one : Option (Alt .pure) := alts[0]?
    match opened, one with
    | true, some (.alt _ ps c _) =>
      return (ps.toList.zipIdx).foldr (init := c) fun (q, i) c => .let ⟨q.fvarId, q.binderName, q.type, o.proj tn i x⟩ c
    | true, some (.default c) => return c
    | _, _ => return .cases (.mk tn (implT rt) x alts)
  | c => return c

/-- The code without the variables that nothing uses, and the variables that it uses. A proof or a type may have used them: a word from a number `n` has
the proof `n < 2 ^ 64`, and the code computes `2 ^ 64`. -/
partial def liveC : Code .pure → Code .pure × Std.HashSet FVarId
  | .let d k =>
    let (k, s) := liveC k
    if s.contains d.fvarId then (.let d k, match d.value with
      | .const _ _ as _ => args as s
      | .fvar f as => args as (s.insert f)
      | .proj _ _ x _ => s.insert x
      | _ => s) else (k, s)
  | .fun (.mk x n ps t v) k h =>
    let (k, s) := liveC k
    if s.contains x then let (v, s') := liveC v; (.fun (.mk x n ps t v) k h, join s s') else (k, s)
  | .jp (.mk x n ps t v) k =>
    let (k, s) := liveC k
    if s.contains x then let (v, s') := liveC v; (.jp (.mk x n ps t v) k, join s s') else (k, s)
  | .jmp f as => (.jmp f as, args as (Std.HashSet.emptyWithCapacity.insert f))
  | .cases (.mk tn rt x alts) =>
    let one (a : Alt .pure) : Alt .pure × Std.HashSet FVarId := match a with
      | .alt n ps c h => let (c, s) := liveC c; (.alt n ps c h, s)
      | .default c => let (c, s) := liveC c; (.default c, s)
    let rs := alts.map one
    (.cases (.mk tn rt x (rs.map (·.1))), rs.foldl (fun s r => join s r.2) (Std.HashSet.emptyWithCapacity.insert x))
  | .return x => (.return x, Std.HashSet.emptyWithCapacity.insert x)
  | c => (c, Std.HashSet.emptyWithCapacity)
where
  args (as : Array (Arg .pure)) (s : Std.HashSet FVarId) : Std.HashSet FVarId := as.foldl (fun s a => match a with
    | .fvar x => s.insert x
    | _ => s) s
  join (s t : Std.HashSet FVarId) : Std.HashSet FVarId := if s.size < t.size then s.fold (·.insert ·) t else t.fold (·.insert ·) s

/-- The structures and inductive types that the code opens or builds. -/
partial def typesC (env : Environment) : Code .pure → List Name
  | .let d k => (match d.value with
      | .const n _ _ _ => match env.find? n with
        | some (.ctorInfo c) => [c.induct]
        | _ => match (env.getProjectionFnInfo? n).bind fun p => env.find? p.ctorName with
          | some (.ctorInfo c) => [c.induct]
          | _ => []
      | .proj t _ _ _ => [t]
      | _ => []) ++ typesC env k
  | .fun (.mk _ _ _ _ v) k _ => typesC env v ++ typesC env k
  | .jp (.mk _ _ _ _ v) k => typesC env v ++ typesC env k
  | .cases (.mk tn _ _ alts) => tn :: alts.toList.flatMap fun
      | .alt _ _ c _ => typesC env c
      | .default c => typesC env c
  | _ => []

/-- The functions of the interface open the primitive types: they are the definitions of its operations. -/
def ofInterface (f : Name) : Bool := primImpls.contains f

/-- **The declaration of `n` with code** for all that it calls. -/
def fetchP (n : Name) : CoreM (Option (Decl .pure)) := do
  let some d ← FromLCNF.fetchDecl .base n | return none
  let .code c := d.value | return some d
  let c := (tagsC (← getEnv) c).run' (d.params.foldl (fun m p => m.insert p.fvarId p.type) {}) |>.run
  for f in constsC c do
    match tagFn (← getEnv) f with
    | some h => addDef h true 16
    | none => addDef f false 16
  let env ← getEnv
  let mut nums := []
  for t in (typesC env c).eraseDups do
    if let some q ← (numField t 8).run' then nums := (t, q) :: nums
  return some { d with
    type := implT d.type, params := implPs d.params, 
    value := .code (liveC (← implC { env, r := implIn env, opens := !ofInterface n, nums } c)).1 }

/-- The settings of the translation to λ□: `Int` is an inductive type as any other, so its operations and a match on it are ordinary code. -/
abbrev cfgP : ErasureConfig := { intCtors := true }

/-- **The components of the declaration `f`**, with code for the functions of the run-time system. The new definitions stay in the environment. -/
def arrComps (f : Name) : CoreM (List FromLCNF.Component) := FromLCNF.componentsBy fetchP cfgP f

/-- The constants without code that the front has no builtin for. -/
def noCode (comps : List FromLCNF.Component) : List Name :=
  (comps.flatten.filter fun q => q.2.isNone && !isBuiltin q.1).map (·.1)

/-- The λpure passes of the command (`m4Ds`), and the removal of the copies that the last one makes. -/
def purePasses (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  Copy.cpDs (Middle.M4.Glob.globDsP LcnfProof.PassB.N.natPrimsB (Middle.Dead.deadDs (Middle.M4.Uncurry.uncurryDsP LcnfProof.PassB.N.natPrimsB true
    (Middle.M4.Uncurry.uncurryDsP LcnfProof.PassB.N.natPrimsB false (Middle.Known.knownDs ds)))))

/-- A program after the front: λpure with arrays as lists, and the constants of the functions of the interface with their Lean names. -/
structure ArrProg where
  ds : Array (Decl .impure)
  want : List (Name × Name)

/-- The context of the front for these components. Some constructors (of arrays, byte arrays, strings, `Int`) are externals of Lean's run-time system; here
every constructor is a constructor. -/
def arrCtx (env : Environment) (comps : List FromLCNF.Component) : PureCtx :=
  let decls := LcnfProof.Checked.declsOf env comps
  ⟨decls, LcnfProof.Checked.viewOf decls ((LcnfProof.Checked.externsOf env comps decls).filter fun n => !(env.find? n matches some (.ctorInfo _)))⟩

/-- **From λ□ to λpure**, for a program in which the functions of `Impl.lean` are constants. Both fronts of the command end in λ□. -/
def arrOfBox (p : GlobalDeclarations × LBTerm) : Except String ArrProg :=
  match Middle.LBoxNat.dpProgK Middle.LBoxNat.natKeep p with
  | none => .error "the parameters of a constructor (dpProgK)"
  | some q =>
    if LcnfProof.PassB.N.natChecks q.1 q.2 then
      match LcnfProof.PassB.N.passBOut q.1 q.2 with
      | .error _ => .error "passBOut"
      | .ok out => .ok ⟨Words.wordDs (purePasses out.decls), wantOf q.1⟩
    else .error "natChecks"

/-- The front from given components. -/
def arrFrontOf (env : Environment) (comps : List FromLCNF.Component) (f : Name) : Except String ArrProg := do
  let l := noCode comps
  unless l.isEmpty do throw s!"no code and no builtin for {l}"
  match FromLCNF.eraseLcnfPure (arrCtx env comps) cfgP .base comps f with
  | .ok (.untyped lenv (some main), _) => arrOfBox (lenv, main)
  | .ok _ => throw "no main term"
  | .error e => throw s!"eraseLcnfPure: {LcnfProof.Checked.errStr e}"

/-- **The front for the declaration `f`.** -/
def arrFront (f : Name) : CoreM (Except String ArrProg) := do
  let comps ← arrComps f
  return arrFrontOf (← getEnv) comps f

end Middle.Inline.Arr
