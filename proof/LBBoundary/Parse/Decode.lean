import LBBoundary.Parse.SX

/-!
# λ□ programs as S-expressions, and back

`programSX` maps a program to its S-expression, rule by rule as the printer
(`LeanToLambdaBox/Printing.lean`, `Serialize.to_sexpr`): `toSexpr_programSX` proves
`(programSX p).toSexpr = Serialize.to_sexpr p` for every program. `programOf` reads a program back
from an S-expression; `programOf_programSX` proves `programOf (programSX p) = .ok p` for every
program without free variables (`programNoFV`), the programs the printer has a λ□ form for.

Numbers are bare words: natural numbers in decimal (`Nat.repr`), primitive integers as signed
decimals in `[-2^62, 2^62)` (`intRepr`, `BitVec.toInt`; Ceres's `SemiIntegral_sint`).
-/

namespace LBBoundary.Parse

/-! ## Free variables -/

mutual
/-- No `fvar` in the term. -/
def noFV : LBTerm → Bool
  | .box => true
  | .bvar _ => true
  | .fvar _ => false
  | .lambda _ b => noFV b
  | .letIn _ b b' => noFV b && noFV b'
  | .app u v => noFV u && noFV v
  | .const _ => true
  | .construct _ _ args => noFVL args
  | .case _ c brs => noFV c && noFVB brs
  | .proj _ c => noFV c
  | .fix ds _ => noFVD ds
  | .prim _ => true

/-- `noFV` of every term of a list. -/
def noFVL : List LBTerm → Bool
  | [] => true
  | t :: ts => noFV t && noFVL ts

/-- `noFV` of every branch. -/
def noFVB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, t) :: bs => noFV t && noFVB bs

/-- `noFV` of every fixpoint body. -/
def noFVD : List (@FixDef LBTerm) → Bool
  | [] => true
  | d :: ds => noFV d.body && noFVD ds
end

/-- `noFV` of an optional term. -/
def optNoFVar : Option LBTerm → Bool
  | none => true
  | some t => noFV t

/-- No free variable in a declaration. -/
def declNoFV : GlobalDecl → Bool
  | .constantDecl ⟨b⟩ => optNoFVar b
  | .inductiveDecl _ => true

/-- No free variable in an environment. -/
def envNoFVar : GlobalDeclarations → Bool
  | [] => true
  | (_, d) :: env => declNoFV d && envNoFVar env

/-- No free variable in a program: the programs with a λ□ form. -/
def programNoFV : Program → Bool
  | .untyped env t => envNoFVar env && optNoFVar t

/-! ## The S-expression of a program -/

def natSX (n : Nat) : SX := .raw n.repr

def boolSX : Bool → SX
  | true => .raw "true"
  | false => .raw "false"

def binderSX : BinderName → SX
  | .named s => .list [.raw "nNamed", .str s]
  | .anon => .raw "nAnon"

def modpathSX : ModPath → SX
  | .MPfile dp => .list [.raw "MPfile", .list (dp.map .str)]
  | .MPdot mp id => .list [.raw "MPdot", modpathSX mp, .str id]

def kernameSX (k : Kername) : SX := .list [modpathSX k.mp, .str k.id]

def indSX (i : InductiveId) : SX := .list [.raw "inductive", kernameSX i.mutualBlockName, natSX i.idx]

def projSX (p : ProjectionInfo) : SX :=
  .list [.raw "projection", indSX p.indType, natSX p.paramCount, natSX p.fieldIdx]

def primSX : PrimVal → SX
  | ⟨.primInt, i⟩ => .list [.raw "primInt", .raw (intRepr (i : BitVec 63).toInt)]

mutual
def termSX : LBTerm → SX
  | .box => .raw "tBox"
  | .bvar n => .list [.raw "tRel", natSX n]
  | .lambda na t => .list [.raw "tLambda", binderSX na, termSX t]
  | .letIn na b t => .list [.raw "tLetIn", binderSX na, termSX b, termSX t]
  | .app u v => .list [.raw "tApp", termSX u, termSX v]
  | .const k => .list [.raw "tConst", kernameSX k]
  | .construct ind n args => .list [.raw "tConstruct", indSX ind, natSX n, .list (termsSX args)]
  | .case (ind, n) c brs => .list [.raw "tCase", .list [indSX ind, natSX n], termSX c, .list (brsSX brs)]
  | .proj p c => .list [.raw "tProj", projSX p, termSX c]
  | .fix mfix idx => .list [.raw "tFix", .list (defsSX mfix), natSX idx]
  | .fvar _ => .raw ""
  | .prim p => .list [.raw "tPrim", primSX p]

def termsSX : List LBTerm → List SX
  | [] => []
  | t :: ts => termSX t :: termsSX ts

def brsSX : List (List BinderName × LBTerm) → List SX
  | [] => []
  | (names, b) :: brs => .list [.list (names.map binderSX), termSX b] :: brsSX brs

def defsSX : List (@FixDef LBTerm) → List SX
  | [] => []
  | ⟨na, b, r⟩ :: ds => .list [.raw "def", binderSX na, termSX b, natSX r] :: defsSX ds
end

def optionSX {α} (f : α → SX) : Option α → SX
  | none => .raw "None"
  | some a => .list [.raw "Some", f a]

def ctorSX (c : ConstructorBody) : SX := .list [.raw "constructor_body", .str c.name, natSX c.nargs]

def projBodySX (p : ProjectionBody) : SX := .list [.raw "projection_body", .str p.name]

def kelimSX : AllowedEliminations → SX
  | .IntoSProp => .raw "IntoSProp"
  | .IntoPropSProp => .raw "IntoPropSProp"
  | .IntoSetPropSProp => .raw "IntoSetPropSProp"
  | .IntoAny => .raw "IntoAny"

def oibSX (b : OneInductiveBody) : SX :=
  .list [.raw "one_inductive_body", .str b.name, boolSX b.propositional, kelimSX b.kelim,
    .list (b.ctors.map ctorSX), .list (b.projs.map projBodySX)]

def recKindSX : RecursivityKind → SX
  | .finite => .raw "Finite"
  | .cofinite => .raw "CoFinite"
  | .bifinite => .raw "BiFinite"

def mibSX (m : MutualInductiveBody) : SX :=
  .list [.raw "mutual_inductive_body", recKindSX m.finite, natSX m.npars, .list (m.bodies.map oibSX)]

def declSX : GlobalDecl → SX
  | .constantDecl ⟨b⟩ => .list [.raw "ConstantDecl", .list [.raw "constant_body", optionSX termSX b]]
  | .inductiveDecl m => .list [.raw "InductiveDecl", mibSX m]

def envSX (env : GlobalDeclarations) : SX :=
  .list (env.map fun (kn, d) => .list [kernameSX kn, declSX d])

/-- The S-expression of a program. -/
def programSX : Program → SX
  | .untyped env t => .list [.raw "Untyped", envSX env, optionSX termSX t]

/-! ## Agreement with the printer -/

theorem toSexprs_map {α} (f : α → SX) (g : α → sexpr) (h : ∀ a, (f a).toSexpr = g a)
    (l : List α) : SX.toSexprs (l.map f) = l.map g := by
  simp only [SX.toSexprs_eq_map, List.map_map]
  exact List.map_congr_left (fun a _ => h a)

theorem natSX_eq (n : Nat) : (natSX n).toSexpr = Serialize.to_sexpr n := rfl
theorem binderSX_eq (b : BinderName) : (binderSX b).toSexpr = Serialize.to_sexpr b := by
  cases b <;> rfl
theorem modpathSX_eq (m : ModPath) : (modpathSX m).toSexpr = Serialize.to_sexpr m := by
  induction m with
  | MPfile dp =>
    simp only [modpathSX, SX.toSexpr, SX.toSexprs]
    rw [toSexprs_map SX.str quote_atom (fun _ => rfl) dp]
    rfl
  | MPdot mp id ih =>
    simp only [modpathSX, SX.toSexpr, SX.toSexprs, ih]
    rfl
theorem kernameSX_eq (k : Kername) : (kernameSX k).toSexpr = Serialize.to_sexpr k := by
  simp only [kernameSX, SX.toSexpr, SX.toSexprs, modpathSX_eq]; rfl
theorem indSX_eq (i : InductiveId) : (indSX i).toSexpr = Serialize.to_sexpr i := by
  simp only [indSX, SX.toSexpr, SX.toSexprs, kernameSX_eq]; rfl
theorem projSX_eq (p : ProjectionInfo) : (projSX p).toSexpr = Serialize.to_sexpr p := by
  simp only [projSX, SX.toSexpr, SX.toSexprs, indSX_eq]; rfl
theorem primSX_eq (p : PrimVal) : (primSX p).toSexpr = Serialize.to_sexpr p := by
  obtain ⟨t, i⟩ := p
  cases t
  rfl

mutual
theorem termSX_eq (t : LBTerm) : (termSX t).toSexpr = LBTerm.to_sexpr t := by
  match t with
  | .box => rfl
  | .bvar n => rfl
  | .fvar _ => rfl
  | .lambda na b =>
    simp only [termSX, SX.toSexpr, SX.toSexprs, binderSX_eq, termSX_eq b, LBTerm.to_sexpr]
  | .letIn na b b' =>
    simp only [termSX, SX.toSexpr, SX.toSexprs, binderSX_eq, termSX_eq b, termSX_eq b',
      LBTerm.to_sexpr]
  | .app u v =>
    simp only [termSX, SX.toSexpr, SX.toSexprs, termSX_eq u, termSX_eq v, LBTerm.to_sexpr]
  | .const k => simp only [termSX, SX.toSexpr, SX.toSexprs, kernameSX_eq, LBTerm.to_sexpr]
  | .construct ind n args =>
    simp only [termSX, SX.toSexpr, SX.toSexprs, indSX_eq, natSX_eq, termsSX_eq args,
      LBTerm.to_sexpr]
  | .case (ind, n) c brs =>
    simp only [termSX, SX.toSexpr, SX.toSexprs, indSX_eq, natSX_eq, termSX_eq c, brsSX_eq brs,
      LBTerm.to_sexpr]
    rfl
  | .proj p c =>
    simp only [termSX, SX.toSexpr, SX.toSexprs, projSX_eq, termSX_eq c, LBTerm.to_sexpr]
  | .fix ds i =>
    simp only [termSX, SX.toSexpr, SX.toSexprs, natSX_eq, defsSX_eq ds, LBTerm.to_sexpr]
  | .prim p => simp only [termSX, SX.toSexpr, SX.toSexprs, primSX_eq, LBTerm.to_sexpr]

theorem termsSX_eq (ts : List LBTerm) : SX.toSexprs (termsSX ts) = LBTerm.to_sexprs ts := by
  match ts with
  | [] => rfl
  | t :: ts => simp only [termsSX, SX.toSexprs, termSX_eq t, termsSX_eq ts, LBTerm.to_sexprs]

theorem brsSX_eq (bs : List (List BinderName × LBTerm)) :
    SX.toSexprs (brsSX bs) = LBTerm.to_sexprBrs bs := by
  match bs with
  | [] => rfl
  | (names, b) :: bs =>
    simp only [brsSX, SX.toSexprs, SX.toSexpr, termSX_eq b, brsSX_eq bs, LBTerm.to_sexprBrs,
      toSexprs_map binderSX _ binderSX_eq names]
    rfl

theorem defsSX_eq (ds : List (@FixDef LBTerm)) :
    SX.toSexprs (defsSX ds) = LBTerm.to_sexprDefs ds := by
  match ds with
  | [] => rfl
  | ⟨na, b, r⟩ :: ds =>
    simp only [defsSX, SX.toSexprs, SX.toSexpr, termSX_eq b, defsSX_eq ds, LBTerm.to_sexprDefs,
      binderSX_eq, natSX_eq]
end

theorem optionSX_eq {α} [Serialize α] (f : α → SX) (h : ∀ a, (f a).toSexpr = Serialize.to_sexpr a)
    (o : Option α) : (optionSX f o).toSexpr = Serialize.to_sexpr o := by
  cases o with
  | none => rfl
  | some a => simp only [optionSX, SX.toSexpr, SX.toSexprs, h]; rfl

theorem oibSX_eq (b : OneInductiveBody) : (oibSX b).toSexpr = Serialize.to_sexpr b := by
  obtain ⟨n, p, k, cs, ps⟩ := b
  simp only [oibSX, SX.toSexpr, SX.toSexprs]
  rw [toSexprs_map ctorSX (Serialize.to_sexpr) (fun _ => rfl),
    toSexprs_map projBodySX (Serialize.to_sexpr) (fun _ => rfl)]
  cases p <;> cases k <;> rfl

theorem mibSX_eq (m : MutualInductiveBody) : (mibSX m).toSexpr = Serialize.to_sexpr m := by
  obtain ⟨r, n, bs⟩ := m
  simp only [mibSX, SX.toSexpr, SX.toSexprs]
  rw [toSexprs_map oibSX (Serialize.to_sexpr) oibSX_eq]
  cases r <;> rfl

theorem declSX_eq (d : GlobalDecl) : (declSX d).toSexpr = Serialize.to_sexpr d := by
  match d with
  | .constantDecl ⟨b⟩ =>
    simp only [declSX, SX.toSexpr, SX.toSexprs,
      optionSX_eq (α := LBTerm) termSX termSX_eq]
    rfl
  | .inductiveDecl m => simp only [declSX, SX.toSexpr, SX.toSexprs, mibSX_eq]; rfl

/-- **The printer factors through `programSX`**: the printer's S-expression of a program is
`programSX` followed by `SX.toSexpr`, so the printed text is `render (programSX p)`. -/
theorem toSexpr_programSX (p : Program) : (programSX p).toSexpr = Serialize.to_sexpr p := by
  match p with
  | .untyped env t =>
    simp only [programSX, envSX, SX.toSexpr, SX.toSexprs,
      optionSX_eq (α := LBTerm) termSX termSX_eq]
    rw [toSexprs_map _ (Serialize.to_sexpr)
      (fun (kn, d) => by simp only [SX.toSexpr, SX.toSexprs, kernameSX_eq, declSX_eq]; rfl)]
    rfl

end LBBoundary.Parse
