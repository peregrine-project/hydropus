import Middle.ComposeK.NestFront.Corr
import Middle.FrontProg.Closed.FrontCheck

/-!
# The check that a program is the translation of another

`corrSrcB u D k s s'` (`u`: unary arithmetic, for the front `.compiler`): the main terms of the two sources correspond (`corrB`), and so do the declarations of each pair of constants of `D`
(`headOkB`): two definitions have corresponding values, two recursive functions corresponding compiled bodies, two constructors the same position and
number of fields, two recursors (of types without recursive fields, `recOneB`) the same number of minor premises. The data `D` may be wrong; the check then fails.
-/

open Lean Erasure EraseProof EraseProof.Machine
open Pipeline.Spec
open Middle.FrontProg.Closed (FrontSrc)

namespace Middle.NestFront

/-- The operation of the kernel's table that a constant is; in unary arithmetic (`u = true`, the front `.compiler`) no constant is one. -/
def kop (u : Bool) (c : Name) : Option AsmNat.NatOp := if u then none else kernelOp? c

@[simp] theorem kop_false (c : Name) : kop false c = kernelOp? c := rfl
@[simp] theorem kop_true (c : Name) : kop true c = none := rfl

theorem kop_some {u : Bool} {c : Name} {op : AsmNat.NatOp} (h : kop u c = some op) : u = false ∧ kernelOp? c = some op := by
  cases u with
  | false => exact ⟨rfl, h⟩
  | true => cases h

/-- The data of the check: pairs of constants with their kinds, pairs of structures, atoms. -/
structure CorrData where
  heads : List Head := []
  projs : List (Name × Name) := []
  atoms₀ : List Name := []
  atoms₁ : List Name := []
  /-- The constructors of the translation, each with the number of its arguments. -/
  datas : List (Name × Nat) := []
  deriving Inhabited

/-- The inductive type has one constructor, and that has no field. -/
def oneNoField (σ : EvalEnv) (iv : InductiveVal) : Bool := match iv.ctors with
  | [c] => match findDecl σ.decls c with
    | some (.ctorInfo cv) => cv.numFields == 0
    | _ => true
  | _ => false

/-- The condition on levels: an operation of the kernel has none, and `casesOn` of a type like `PUnit` is not used at a proposition. -/
def lvB (σ : EvalEnv) (h : Head) (us us' : List Level) : Bool := match h.k with
  | .op => us.isEmpty && us'.isEmpty
  | .cases => match σ.casesOn? h.c with
    | some iv => !oneNoField σ iv || match casesSortLevel iv us with
      | some l => l.isNeverZero
      | none => true
    | none => false
  | _ => true

/-- The table of the data. -/
def CorrData.tab (D : CorrData) (σ : EvalEnv) : Tab where
  heads := D.heads
  projs := D.projs
  at₀ := D.atoms₀.contains
  at₁ := D.atoms₁.contains
  dat c := (D.datas.find? (·.1 == c)).map (·.2)
  lv := lvB σ

/-- The number of `Π` in front of a type. -/
def piArity : Lean.Expr → Nat
  | .forallE _ _ b _ => piArity b + 1
  | _ => 0

/-- The compiled body with which the evaluation unfolds a recursive function. -/
def recBody? (σ : EvalEnv) (c : Name) : Option (ConstantInfo × Lean.Expr) := match findDecl σ.decls c with
  | some ci => match σ.recPre? ci with
    | some pre => if ci.isDefinition && (σ.casesOn? c).isNone && !σ.isAtom c && !σ.axiomatized ci && decide (0 < lamArity pre) then some (ci, pre) else none
    | none => none
  | none => none

/-- The constant has a type former of an inductive type or of a quotient, a recursor, a constructor or a part of a quotient as declaration. -/
def specialDecl : ConstantInfo → Bool
  | .inductInfo _ | .quotInfo _ | .recInfo _ | .ctorInfo _ => true
  | _ => false

/-- A constructor of `Nat`: it has its own rules. -/
def isNatCtor (c : Name) : Bool := c == ``Nat.zero || c == ``Nat.succ

/-- `rv` is the recursor `c` of a single inductive type other than `Nat`, without indices and without induction hypotheses. The last test is on the
constructors of `Nat`: a literal is no value of the type. -/
def recOneB (σ : EvalEnv) (c : Name) (rv : RecursorVal) : Bool := match rv.all with
  | [T] => c == mkRecName T && T != ``Nat && rv.numIndices == 0 && rv.numMotives == 1 &&
    (match σ.recBlock? rv with
      | some ([_], cvs) => match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
        | some (_, minors) => minors.all fun mi => mi.ihs.isEmpty
        | none => false
      | _ => false) &&
    [``Nat.zero, ``Nat.succ].all fun z => match findDecl σ.decls z with
      | some (.ctorInfo cv) => cv.induct == ``Nat
      | _ => true
  | _ => false

/-- **The declarations of a pair of constants correspond.** -/
def headOkB (u : Bool) (T : Tab) (σ σ' : EvalEnv) (k : Nat) (h : Head) : Bool := match h.k with
  | .con =>
    h.n == 0 && h.n' == 0 && (kop u h.c).isNone && (kop u h.c').isNone && (specialArity σ h.c).isNone && (specialArity σ' h.c').isNone &&
    !isNatCtor h.c &&
    (match findDecl σ'.decls h.c' with
      | some ci' => !specialDecl ci' || σ'.isAtom h.c'
      | none => false) &&
    σ'.isAtom h.c' == σ.isAtom h.c &&
    (σ.isAtom h.c ||
      (match σ.unfold? h.c with
        | some (_, v) => match σ'.unfold? h.c' with
          | some (_, v') => corrB T k v v'
          | none => false
        | none => true) &&
      (match recBody? σ h.c with
        | some (_, v) => match recBody? σ' h.c' with
          | some (_, v') => lamArity v == lamArity v' && corrB T k v v'
          | none => false
        | none => true))
  | .op =>
    h.n == 0 && h.n' == 0 && h.c == h.c' && (kop u h.c).isSome && (specialArity σ h.c).isNone && (specialArity σ' h.c').isNone &&
    !σ.isAtom h.c && !σ'.isAtom h.c' &&
    (match decOp? h.c with
      | some o => !decDeclB σ o || (decDeclB σ' o && T.at₁ ``Nat && T.at₁ o.head && T.heads.contains ⟨``Decidable.intro, ``Decidable.intro, 1, 1, .ctor⟩ &&
          T.projs.contains (``Decidable, ``Decidable))
      | none => true) &&
    T.heads.contains ⟨``Bool.true, ``Bool.true, 0, 0, .ctor⟩ && T.heads.contains ⟨``Bool.false, ``Bool.false, 0, 0, .ctor⟩
  | .ctor => match findDecl σ.decls h.c, findDecl σ'.decls h.c' with
    | some (.ctorInfo cv), some (.ctorInfo cv') =>
      h.n == cv.numParams && h.n' == cv'.numParams && cv.numFields == cv'.numFields && cv.cidx == cv'.cidx && ((cv.induct == ``Nat) == (cv'.induct == ``Nat)) &&
      ((h.c == ``Nat.zero) == (h.c' == ``Nat.zero)) && ((h.c == ``Nat.succ) == (h.c' == ``Nat.succ)) &&
      (kop u h.c).isNone && (kop u h.c').isNone && decide (cv'.numParams + cv'.numFields ≤ piArity cv'.type) &&
      (!isNatCtor h.c || h.n == 0)
    | _, _ => false
  | .cases => match σ.casesOn? h.c, σ'.casesOn? h.c', findDecl σ'.decls h.c' with
    | some iv, some iv', some ci' =>
      h.n == casesMajor iv && h.n' == casesMajor iv' && iv.ctors.length == iv'.ctors.length && ((iv.name == ``Nat) == (iv'.name == ``Nat)) &&
      (kop u h.c).isNone && (kop u h.c').isNone && decide (casesArity iv' ≤ piArity ci'.type) && !isNatCtor h.c
    | _, _, _ => false
  | .recr => match findDecl σ.decls h.c, findDecl σ'.decls h.c' with
    | some (.recInfo rv), some (.recInfo rv') =>
      recOneB σ h.c rv && recOneB σ' h.c' rv' && h.n == rv.numParams + rv.numMotives && h.n' == rv'.numParams + rv'.numMotives &&
      rv.numMinors == rv'.numMinors && (kop u h.c).isNone && (kop u h.c').isNone && decide (h.n' + (rv.numMinors + 1) ≤ piArity rv'.type) &&
      !isNatCtor h.c
    | _, _ => false

/-- `c` is a constructor with `n` arguments, and not of `Nat`. -/
def dataOkB (σ : EvalEnv) (c : Name) (n : Nat) : Bool := match findDecl σ.decls c with
  | some (.ctorInfo cv) => cv.induct != ``Nat && n == cv.numParams + cv.numFields
  | _ => false

/-- The pairs of structures, the atoms and the constructors are what they are said to be. -/
def tabOkB (u : Bool) (D : CorrData) (σ σ' : EvalEnv) : Bool := D.datas.all (fun (c, n) => dataOkB σ' c n) &&
  (u || Pipeline.Spec.kernelOps.all (fun op => (specialArity σ op.name).isNone)) &&D.projs.all (fun (S, S') => !σ.propInd S || σ'.propInd S') &&
  D.atoms₀.all (fun c => σ.isAtom c && (kop u c).isNone && !isNatCtor c) && D.atoms₁.all (fun c => σ'.isAtom c && (kop u c).isNone)

/-- The evaluation environment of a source. -/
abbrev envOf (s : FrontSrc) : EvalEnv := evalEnvOf s.view s.cfg s.P

/-- **The source `s'` is a translation of `s`**, with the data `D`. -/
def corrSrcB (u : Bool) (D : CorrData) (k : Nat) (s s' : FrontSrc) : Bool :=
  let T := D.tab (envOf s)
  corrB T k s.e s'.e && tabOkB u D (envOf s) (envOf s') && D.heads.all (headOkB u T (envOf s) (envOf s') k)

/-! ## The data from pairs of names. Not trusted. -/

/-- The data from the pairs of names `(c, c')` that the generator gives. -/
def dataOf (u : Bool) (σ σ' : EvalEnv) (pairs : List (Name × Name)) : CorrData := Id.run do
  let mut D : CorrData := {}
  for (c, c') in pairs do
    let (some ci, some ci') := (findDecl σ.decls c, findDecl σ'.decls c') | continue
    let h : Option Head := match ci, ci' with
      | .ctorInfo cv, .ctorInfo cv' => some ⟨c, c', cv.numParams, cv'.numParams, .ctor⟩
      | .recInfo rv, .recInfo rv' =>
        if recOneB σ c rv && recOneB σ' c' rv' then some ⟨c, c', rv.numParams + rv.numMotives, rv'.numParams + rv'.numMotives, .recr⟩ else none
      | _, _ => match σ.casesOn? c, σ'.casesOn? c' with
        | some iv, some iv' => some ⟨c, c', casesMajor iv, casesMajor iv', .cases⟩
        | _, _ =>
          if (kop u c).isSome then some ⟨c, c', 0, 0, .op⟩
          else if (specialArity σ c).isSome || (specialArity σ' c').isSome then none
          else some ⟨c, c', 0, 0, .con⟩
    if let some h := h then D := { D with heads := h :: D.heads }
    if (ci matches .inductInfo _) && (ci' matches .inductInfo _) then D := { D with projs := (c, c') :: D.projs }
  return { D with
    datas := σ'.decls.filterMap fun
      | .ctorInfo cv => if cv.induct == ``Nat then none else some (cv.name, cv.numParams + cv.numFields)
      | _ => none
    atoms₀ := σ.decls.filterMap fun ci => if σ.isAtom ci.name && (kop u ci.name).isNone then some ci.name else none
    atoms₁ := σ'.decls.filterMap fun ci => if σ'.isAtom ci.name && (kop u ci.name).isNone then some ci.name else none }

/-! ## Messages -/

/-- The first subterms at which `corrB` fails. -/
partial def corrWhy (T : Tab) (a b : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  if corrB T 10000 a b then none else
    let r := match a, b with
      | .lam _ _ b _, .lam _ _ b' _ => corrWhy T b b'
      | .letE _ _ v b _, .letE _ _ v' b' _ => corrWhy T v v' <|> corrWhy T b b'
      | .mdata _ e, .mdata _ e' => corrWhy T e e'
      | .proj _ _ e, .proj _ _ e' => corrWhy T e e'
      | .app .., .app .. =>
        let as := (Steps.spineArgs a).reverse
        let bs := (Steps.spineArgs b).reverse
        -- the last arguments correspond in each case
        let rest := match a.getAppFn, b.getAppFn with
          | .const c _, .const c' _ => match T.heads.find? fun h => h.c == c && h.c' == c' with
            | some h => as.length - h.n
            | none => 0
          | _, _ => as.length
        (as.zip bs).take rest |>.findSome? fun (x, y) => corrWhy T x y
      | _, _ => none
    r <|> some (a, b)

end Middle.NestFront
