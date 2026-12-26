import LcnfProof.PassBN.Semantics

/-!
# Pass B with `Nat` primitives

`LcnfProof.PassB.compileTerm` and the program compilation, with four changes:

* `prim ⟨primInt, b⟩` is the λpure literal `num b.toNat`;
* a `λ` that is a limb spine (`encLit? (.lambda na b) = some n`, the encoding `enc n` above
  `2 ^ 62 - 1`) is the literal `num n`;
* a saturated application of a constant without body that `RNat` realises (`natDirect?`: the
  constant `kn` applied to `op.ar` arguments, `op.ar ∈ {1, 2}`) is a direct call of the builtin
  `op.name` (`natCall`): `let y := fap op.name xs`. The builtin returns λpure's value (a number,
  or the scalar `0`/`1` of a `Bool`); for a `Bool` result `boolConv` turns the scalar into pass
  B's constructor object, for a `Decidable` result the object is wrapped in `Decidable.intro`;
* any other occurrence of such a constant is `pap op.name []`, the partial application of the
  builtin; the program compilation skips such constants (they have no global).

The programs (`progOfDecls`) have the builtins `natPrimsB`. Every other case is that of
`LcnfProof.PassB`; the helpers (`St`, `M`, `bindV`, `mat`, …) are PassB's.
-/

open Lean Lean.Compiler.LCNF EraseProof LcnfProof.LBEnv LcnfProof.Impure LcnfProof.PassB
open AsmNat

namespace LcnfProof.PassB.N

/-! ## Direct calls of the builtins -/

/-- The operation of a saturated application of the constant `kn` to `n` arguments: `kn` has no
body and `RNat` realises it by an operation of arity `n`. -/
def natDirect? (lenv : GlobalDeclarations) (kn : Kername) (n : Nat) : Option NatOp :=
  match lookupConst lenv kn with
  | some { cst_body := none } =>
    match natOpOf kn with
    | some op => if op.ar = n then some op else none
    | none => none
  | _ => none

/-- The operation of an application `f a` that `compileTerm` compiles to a direct call. -/
def natHead (lenv : GlobalDeclarations) : LBTerm → Option NatOp
  | .const kn => natDirect? lenv kn 1
  | .app (.const kn) _ => natDirect? lenv kn 2
  | _ => none

/-- The operations with a `Bool` result. -/
def boolOpNames : List Name := [``Nat.beq, ``Nat.ble, ``Nat.blt]

/-- The operations with a `Decidable` result. -/
def decOpNames : List Name := [``Nat.decEq, ``Nat.decLt, ``Nat.decLe] ++ uDecNames

theorem uNat_bool {n : Name} (h : n ∈ uNatNames) : boolOpNames.contains n = false := by
  revert n h; decide

theorem uNat_dec {n : Name} (h : n ∈ uNatNames) : decOpNames.contains n = false := by
  revert n h; decide

theorem uDec_bool {n : Name} (h : n ∈ uDecNames) : boolOpNames.contains n = false := by
  revert n h; decide

theorem uDec_dec {n : Name} (h : n ∈ uDecNames) : decOpNames.contains n = true := by
  revert n h; decide

/-- A `let` of a scalar `UInt8` (the result of a builtin with a `Bool` or `Decidable` result). -/
def letU8 (x : FVarId) (v : LetValue .impure) : Ctx :=
  fun k => .let { fvarId := x, binderName := `x, type := .const ``UInt8 [], value := v } k

/-- The scalar `s` (`0` or `1`, λpure's `Bool`) as pass B's constructor object of `Bool`: a
`cases` on `s` whose alternatives allocate the object and jump to the join point of the
continuation. -/
def boolConv (s : FVarId) : M (Ctx × FVarId) := do
  let j ← freshVar
  let r ← freshVar
  let y0 ← freshVar
  let y1 ← freshVar
  let alt (b : Bool) (y : FVarId) : Alt .impure :=
    .ctorAlt (ctorInfo boolInd (if b then 1 else 0) 0)
      (letV y (.ctor (ctorInfo boolInd (if b then 1 else 0) 0) #[]) (.jmp j #[.fvar y]))
  let cases : Code .impure := .cases ⟨``UInt8, tobjTy, s, #[alt false y0, alt true y1]⟩
  return (fun k => .jp (.mk j `jp #[mkParam r] tobjTy k) cases, r)

/-- The direct call of the builtin `op.name` on `xs`, with the result in pass B's representation. -/
def natCall (op : NatOp) (xs : List FVarId) : M (Ctx × FVarId) := do
  if boolOpNames.contains op.name then do
    let s ← freshVar
    let (c2, r) ← boolConv s
    return (letU8 s (.fap op.name (args xs)) ∘ c2, r)
  else if decOpNames.contains op.name then do
    let s ← freshVar
    let (c2, r) ← boolConv s
    let (c3, bx) ← boxV
    let (c4, y) ← bindV (.ctor (ctorInfo decInd 0 3) (args [bx, r, bx]))
    return (letU8 s (.fap op.name (args xs)) ∘ c2 ∘ c3 ∘ c4, y)
  else
    bindV (.fap op.name (args xs))

/-- The generic code of an application `f a`, from the compilations `cf` of `f` and `ca` of `a`:
an application of the value of `f`, or one more argument of a pending constructor. -/
def appGenK (cf ca : M (Ctx × Atom)) : M (Ctx × Atom) := do
  let (cf, af) ← cf
  let (ca, xa) ← mat (← ca)
  match af with
  | .pctor ind c arity xs =>
    if xs.length + 1 == arity then do
      let (cc, y) ← bindV (.ctor (ctorInfo ind c arity) (args (xs ++ [xa])))
      return (cf ∘ ca ∘ cc, .var y)
    else if xs.length + 1 < arity then
      return (cf ∘ ca, .pctor ind c arity (xs ++ [xa]))
    else throw (.malformed "constructor applied to too many arguments")
  | .var xf => do
    let (cr, r) ← bindV (.fvar xf (args [xa]))
    return (cf ∘ ca ∘ cr, .var r)

/-- The application of the constant `kn` to the argument compiled by `ca`: a direct call if `kn`
is a realised unary operation, the generic code otherwise (`cf` compiles `.const kn`). -/
def appConst (kn : Kername) (ca cf : M (Ctx × Atom)) : M (Ctx × Atom) := do
  match natDirect? (← read) kn 1 with
  | some op => do
    let (ca, xa) ← mat (← ca)
    let (cr, r) ← natCall op [xa]
    return (ca ∘ cr, .var r)
  | none => appGenK cf ca

/-- The application of `kn a0` to the argument compiled by `ca`: a direct call if `kn` is a
realised binary operation, the generic code otherwise (`cf` compiles `kn a0`). -/
def appConst2 (kn : Kername) (c0 ca cf : M (Ctx × Atom)) : M (Ctx × Atom) := do
  match natDirect? (← read) kn 2 with
  | some op => do
    let (c0, x0) ← mat (← c0)
    let (ca, xa) ← mat (← ca)
    let (cr, r) ← natCall op [x0, xa]
    return (c0 ∘ ca ∘ cr, .var r)
  | none => appGenK cf ca

mutual
/-- Compile `t` in the environment `Γ`: a context and the atom holding the value of `t`. -/
def compileTerm (Γ : List FVarId) : LBTerm → M (Ctx × Atom)
  | .box => do let (c, x) ← boxV; return (c, .var x)
  | .bvar i => match Γ[i]? with
    | some x => return (id, .var x)
    | none => throw (.malformed s!"unbound index {i}")
  | .fvar _ => throw (.unsupported "fvar")
  | .prim ⟨.primInt, b⟩ => do let (c, x) ← bindV (.lit (.nat b.toNat)); return (c, .var x)
  | .lambda na b => match encLit? (.lambda na b) with
    | some n => do let (c, x) ← bindV (.lit (.nat n)); return (c, .var x)
    | none => do
      let fvs := freeAbove Γ.length 1 b
      let us ← lookupAll Γ fvs
      let f ← freshFun `passB.lam
      recordOrigin f (.lam Γ.length b)
      let ps ← fvs.mapM fun _ => freshVar
      let x ← freshVar
      let (cb, r) ← mat (← compileTerm (x :: liftEnv Γ.length fvs ps) b)
      emitDecl (mkDecl f (ps ++ [x]) (cb (.return r)))
      let (c, y) ← bindV (.pap f (args us))
      return (c, .var y)
  | .letIn _ b0 b1 => do
    let (c0, x) ← mat (← compileTerm Γ b0)
    let (c1, a) ← compileTerm (x :: Γ) b1
    return (c0 ∘ c1, a)
  | .app f a =>
    let cf := compileTerm Γ f
    let ca := compileTerm Γ a
    match (generalizing := false) f with
    | .const kn => appConst kn ca cf
    | .app (.const kn) a0 => appConst2 kn (compileTerm Γ a0) ca cf
    | _ => appGenK cf ca
  | .const kn => do
    match lookupConst (← read) kn with
    | some { cst_body := some _ } => do
      let (c, y) ← bindV (.fap (constName (← read) kn) #[])
      return (c, .var y)
    | some { cst_body := none } =>
      match natOpOf kn with
      | some op => do let (c, y) ← bindV (.pap op.name #[]); return (c, .var y)
      | none => throw (.unsupported s!"constant without body {repr kn}")
    | none => throw (.malformed s!"unknown constant {repr kn}")
  | .construct ind c [] => do
    let arity ← ctorArity ind c
    return (id, .pctor ind c arity [])
  | .construct _ _ (_ :: _) => throw (.unsupported "construct with block arguments")
  | .proj p d => do
    let (cd, x) ← mat (← compileTerm Γ d)
    match indIsPropAndPars (← read) p.indType with
    | some (true, _) => do let (cb, y) ← boxV; return (cd ∘ cb, .var y)
    | some (false, _) => do
      let (cp, y) ← bindV (.oproj (p.paramCount + p.fieldIdx) x)
      return (cd ∘ cp, .var y)
    | none => throw (.malformed s!"projection of an unknown inductive {repr p.indType}")
  | .case (ind, pars) d brs => do
    let (cd, x) ← mat (← compileTerm Γ d)
    match indIsPropAndPars (← read) ind with
    | some (true, pars') =>
      if pars' != pars then throw (.malformed "case: number of parameters") else
      match brs with
      | [(ns, f)] => do
        let (cb, ys) ← boxes ns.length
        let (cf, a) ← compileTerm (ys ++ Γ) f
        return (cd ∘ cb ∘ cf, a)
      | _ =>
        -- `EvalEnv` has no rule: the case is stuck in λ□env, and `unreach` is stuck in λpure.
        return (cd ∘ fun _ => .unreach tobjTy, .var deadVar)
    | some (false, pars') =>
      if pars' != pars then throw (.malformed "case: number of parameters") else do
      let j ← freshVar
      let r ← freshVar
      let alts ← compileAlts Γ ind pars x j 0 brs
      let cases : Code .impure := .cases ⟨`passB, tobjTy, x, alts.toArray⟩
      let c : Ctx := fun k => .jp (.mk j `jp #[mkParam r] tobjTy k) cases
      return (cd ∘ c, .var r)
    | none => throw (.malformed s!"case on an unknown inductive {repr ind}")
  | .fix defs idx => do
    let fvs := freeAboveD Γ.length defs.length defs
    let us ← lookupAll Γ fvs
    let fs ← defs.mapM fun _ => freshFun `passB.fix
    for (f, i) in fs.zip (List.range fs.length) do recordOrigin f (.fix Γ.length defs i)
    compileFix Γ.length fvs fs 0 defs
    match fs[idx]? with
    | some f => do let (c, y) ← bindV (.pap f (args us)); return (c, .var y)
    | none => throw (.malformed "fix: index out of range")

/-- The alternatives of a `case` on the variable `x`, from the constructor `c` on. Each projects
the fields after the `pars` parameters and ends with a jump to the join point `j`, which the caller
binds. -/
def compileAlts (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId) (c : Nat) :
    List (List BinderName × LBTerm) → M (List (Alt .impure))
  | [] => return []
  | (ns, t) :: brs => do
    let ys ← ns.mapM fun _ => freshVar
    let proj : Ctx := ((List.range ns.length).zip ys).foldr
      (fun (i, y) acc => letV y (.oproj (pars + i) x) ∘ acc) id
    let (ct, r) ← mat (← compileTerm (ys.reverse ++ Γ) t)
    let rest ← compileAlts Γ ind pars x j (c + 1) brs
    return .ctorAlt (ctorInfo ind c (pars + ns.length)) (proj (ct (.jmp j #[.fvar r]))) :: rest

/-- The globals of a fixpoint block: definition `i` onwards. `n` is the length of the enclosing
environment, `fvs` the free indices of the block, `fs` the globals of the block. -/
def compileFix (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    List (@FixDef LBTerm) → M Unit
  | [] => return ()
  | ⟨_, .lambda _ b, _⟩ :: ds => do
    let (qs, x, cv, Γ') ← fixPrelude n fvs fs
    let (cb, r) ← mat (← compileTerm (x :: Γ') b)
    emitDecl (mkDecl (fs.getD i .anonymous) (qs ++ [x]) (cv (cb (.return r))))
    compileFix n fvs fs (i + 1) ds
  | d :: ds => do
    let (qs, x, cv, Γ') ← fixPrelude n fvs fs
    let (cb, v) ← mat (← compileTerm Γ' d.body)
    let (ca, r) ← bindV (.fvar v (args [x]))
    emitDecl (mkDecl (fs.getD i .anonymous) (qs ++ [x]) (cv (cb (ca (.return r)))))
    compileFix n fvs fs (i + 1) ds
end

/-! ## The equations of an application -/

/-- The heads `c` and `c a0` that `compileTerm` tests for a direct call. -/
def natShape : LBTerm → Bool
  | .const _ => true
  | .app (.const _) _ => true
  | _ => false

theorem compileTerm_app_const (Γ : List FVarId) (kn : Kername) (a : LBTerm) :
    compileTerm Γ (.app (.const kn) a) =
      appConst kn (compileTerm Γ a) (compileTerm Γ (.const kn)) := rfl

theorem compileTerm_app_app_const (Γ : List FVarId) (kn : Kername) (a0 a : LBTerm) :
    compileTerm Γ (.app (.app (.const kn) a0) a) =
      appConst2 kn (compileTerm Γ a0) (compileTerm Γ a) (compileTerm Γ (.app (.const kn) a0)) :=
  rfl

theorem compileTerm_app_gen (Γ : List FVarId) {f : LBTerm} (a : LBTerm) (h : natShape f = false) :
    compileTerm Γ (.app f a) = appGenK (compileTerm Γ f) (compileTerm Γ a) := by
  cases f with
  | const => simp [natShape] at h
  | app g a0 => cases g <;> first | rfl | simp [natShape] at h
  | _ => rfl

theorem app_shape (f : LBTerm) :
    (∃ kn, f = .const kn) ∨ (∃ kn a0, f = .app (.const kn) a0) ∨ natShape f = false := by
  unfold natShape
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  · exact Or.inr (Or.inr rfl)

/-! ## Programs -/

/-- Compile the program `(lenv, t)`: the reachable constants, the main term as `mainName`,
the global `boxName`, the lifted globals, and the wrapper of every constructor of positive arity of `lenv`
(so that every partial constructor value has its wrapper in the program). -/
def compileProgramM (t : LBTerm) : M Unit := do
  let lenv ← read
  for kn in reachable lenv t do
    match lookupConst lenv kn with
    | some { cst_body := some b } => do
      let (c, x) ← mat (← compileTerm [] b)
      emitDecl (mkDecl (constName lenv kn) [] (c (.return x)))
    | some { cst_body := none } =>
      if (natOpOf kn).isNone then throw (.unsupported s!"constant without body {repr kn}")
    | none => throw (.malformed s!"unknown constant {repr kn}")
  let (c, x) ← mat (← compileTerm [] t)
  emitDecl (mkDecl mainName [] (c (.return x)))
  emitDecl (← boxDecl)
  -- the wrapper of every constructor of positive arity of `lenv`
  let mut done : List Name := []
  for (kn, d) in lenv do
    if let .inductiveDecl mib := d then
      for (oib, j) in mib.bodies.zip (List.range mib.bodies.length) do
        for c in List.range oib.ctors.length do
          let ind : InductiveId := ⟨kn, j⟩
          let n := ctorWrapName lenv ind c
          if !done.contains n && (← ctorArity ind c) != 0 then
            emitDecl (← wrapDecl ind c)
            done := n :: done

/-- Pass B with the sources of the lifted globals. -/
def passBOut (lenv : GlobalDeclarations) (t : LBTerm) : Except PassBError PassBOut :=
  (((compileProgramM t).run {}).run lenv).map fun (_, s) => ⟨s.decls, s.origins⟩

/-- The λpure declarations of a λ□ program. -/
def passBDecls (lenv : GlobalDeclarations) (t : LBTerm) : Except PassBError (Array (Decl .impure)) :=
  (passBOut lenv t).map (·.decls)

/-- The λpure program of a list of declarations (builtins: `natPrimsB`); the first declaration of a name
counts. A linear search: the kernel evaluates it (a `NameMap` orders names by `String.hash`,
which the kernel does not reduce). -/
def progOfDecls (ds : Array (Decl .impure)) : IProg where
  decl? n := ds.find? (·.name == n)
  prim? := natPrimsB

/-- `progOfDecls` with a `NameMap`: the same lookup (the first declaration of a name). -/
def progOfDeclsFast (ds : Array (Decl .impure)) : IProg :=
  let m : NameMap (Decl .impure) := ds.foldr (fun d m => m.insert d.name d) {}
  { decl? := fun n => m.find? n, prim? := natPrimsB }

/-- Pass B: a λ□ program (environment and main term) to a λpure program whose entry is
`mainName`. -/
def passB (p : GlobalDeclarations × LBTerm) : Except PassBError IProg :=
  progOfDecls <$> passBDecls p.1 p.2

end LcnfProof.PassB.N
