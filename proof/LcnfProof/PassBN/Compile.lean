import LcnfProof.PassBN.Semantics

/-!
# Pass B with `Nat` primitives

`LcnfProof.PassB.compileTerm` and the program compilation, with four changes:

* `prim ⟨primInt, b⟩` is the λpure literal `num b.toNat`;
* a `λ` that is a limb spine (`encLit? (.lambda na b) = some n`, the encoding `enc n` above
  `2 ^ 62 - 1`) is the literal `num n`;
* a saturated application of a constant without body that `RNat` realises (`natDirect?`: the
  constant `kn` applied to `op.ar ≥ 1` arguments, `natHead`) is a direct call of the builtin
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

/-- The operation of the spine `t = kn a₁ … aₖ` applied to `n` further arguments, if that is a
saturated application (`op.ar = k + n`). -/
def spineOp (lenv : GlobalDeclarations) : LBTerm → Nat → Option NatOp
  | .const kn, n => natDirect? lenv kn n
  | .app f _, n => spineOp lenv f (n + 1)
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ | .lambda _ _, _ | .letIn _ _ _, _
  | .construct _ _ _, _ | .case _ _ _, _ | .proj _ _, _ | .fix _ _, _ => none

/-- The operation of an application `f a` that `compileTerm` compiles to a direct call. -/
def natHead (lenv : GlobalDeclarations) (f : LBTerm) : Option NatOp := spineOp lenv f 1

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

/-- The direct call of the builtin `op.name` on `xs`, with the result in pass B's representation, by the
kind of the result in the entry (`op.k`). -/
def natCall (op : NatOp) (xs : List FVarId) : M (Ctx × FVarId) := do
  if op.k.isBool then do
    let s ← freshVar
    let (c2, r) ← boolConv s
    return (letU8 s (.fap op.name (args xs)) ∘ c2, r)
  else if op.k.isDec then do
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

/-- One more argument of a spine: `cs` compiles the arguments before it, `ca` the argument. -/
def argSnoc (cs : M (Ctx × List FVarId)) (ca : M (Ctx × Atom)) : M (Ctx × List FVarId) := do
  let (c0, xs) ← cs
  let (ca, xa) ← mat (← ca)
  return (c0 ∘ ca, xs ++ [xa])

/-- The application of `f` to the argument compiled by `ca`: a direct call if `f` is a realised
operation applied to all its arguments but one (`cs` compiles those), the generic code otherwise
(`cf` compiles `f`). -/
def appNat (f : LBTerm) (cs : M (Ctx × List FVarId)) (ca cf : M (Ctx × Atom)) :
    M (Ctx × Atom) := do
  match natHead (← read) f with
  | some op => do
    let (c0, xs) ← argSnoc cs ca
    let (cr, r) ← natCall op xs
    return (c0 ∘ cr, .var r)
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
  | .app f a => appNat f (compileArgs Γ f) (compileTerm Γ a) (compileTerm Γ f)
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

/-- Compile the arguments `a₁ … aₖ` of the spine `h a₁ … aₖ` in the environment `Γ`, from left to
right: a context and the variables that hold their values. -/
def compileArgs (Γ : List FVarId) : LBTerm → M (Ctx × List FVarId)
  | .app f a => argSnoc (compileArgs Γ f) (compileTerm Γ a)
  | .box | .bvar _ | .fvar _ | .prim _ | .lambda _ _ | .letIn _ _ _ | .const _
  | .construct _ _ _ | .case _ _ _ | .proj _ _ | .fix _ _ => return (id, [])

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

/-! ## Spines -/

/-- The number of arguments of the spine `h a₁ … aₖ`. -/
def spineLen : LBTerm → Nat
  | .app f _ => spineLen f + 1
  | .box | .bvar _ | .fvar _ | .prim _ | .lambda _ _ | .letIn _ _ _ | .const _
  | .construct _ _ _ | .case _ _ _ | .proj _ _ | .fix _ _ => 0

/-- A direct call is one of a constant at the head of the spine, with all its arguments. -/
theorem spineOp_direct {lenv : GlobalDeclarations} {op : NatOp} : ∀ {f : LBTerm} {n : Nat},
    spineOp lenv f n = some op →
      ∃ kn, kn ∈ constsOf f ∧ natDirect? lenv kn (spineLen f + n) = some op
  | .const kn, n, h => ⟨kn, by simp [constsOf], by simpa [spineLen, spineOp] using h⟩
  | .app f _, n, h => by
    obtain ⟨kn, hk, hd⟩ := spineOp_direct (f := f) (n := n + 1) (by simpa [spineOp] using h)
    exact ⟨kn, by simp [constsOf, hk], by
      rw [spineLen, Nat.add_assoc, Nat.add_comm 1 n]; exact hd⟩
  | .box, _, h | .bvar _, _, h | .fvar _, _, h | .prim _, _, h | .lambda _ _, _, h
  | .letIn _ _ _, _, h | .construct _ _ _, _, h | .case _ _ _, _, h | .proj _ _, _, h
  | .fix _ _, _, h => by simp [spineOp] at h

theorem natHead_direct {lenv : GlobalDeclarations} {op : NatOp} {f : LBTerm}
    (h : natHead lenv f = some op) :
    ∃ kn, kn ∈ constsOf f ∧ natDirect? lenv kn (spineLen f + 1) = some op := spineOp_direct h

/-! ## The equations of an application -/

theorem compileTerm_app (Γ : List FVarId) (f a : LBTerm) :
    compileTerm Γ (.app f a) =
      appNat f (compileArgs Γ f) (compileTerm Γ a) (compileTerm Γ f) := by
  simp only [compileTerm]

theorem compileArgs_app (Γ : List FVarId) (f a : LBTerm) :
    compileArgs Γ (.app f a) = argSnoc (compileArgs Γ f) (compileTerm Γ a) := by
  simp only [compileArgs]

/-- A term that is not an application has no arguments. -/
theorem compileArgs_nil (Γ : List FVarId) {t : LBTerm} (h : ∀ f a, t ≠ .app f a) :
    compileArgs Γ t = pure (id, []) := by
  cases t <;> first | exact absurd rfl (h _ _) | simp only [compileArgs]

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
