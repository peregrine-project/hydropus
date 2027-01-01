import Lean
import Mathlib.Data.Fin.VecNotation
import NaturalModel.Struct3.Certified

/-!
# Metalean terms from Lean declarations, for tests

`mval% L c` and `mtype% L c` are the value and the type of the Lean declaration `c` as a term over a
signature with `L` entries. The table `mhead c i` gives the position `i` of a declaration in the
environment, counted from the first entry. A definition that is not in the table, or whose entry is
not below `L`, is unfolded.

The translation is not trusted and nothing is proved about it: every term that it makes is checked
by the verified checker where it is used.

Covered: inductive types with one sort, their constructors and recursors, constants, `λ`, `Π`,
`let`, sorts, applications, the quotients.
-/

open Lean Meta Elab

namespace NaturalModel.Tower.MetaTerm

initialize mheads : SimplePersistentEnvExtension (Name × Nat) (NameMap Nat) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, i) => m.insert n i
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, i) => m.insert n i) m) {} }

/-- `mhead c i`: the declaration `c` is entry `i` of the environment. -/
elab "mhead " c:ident i:num : command => do
  let n ← Command.liftCoreM (realizeGlobalConstNoOverloadWithInfo c)
  modifyEnv fun e => mheads.addEntry e (n, i.getNat)

initialize mabbrs : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, i) => m.insert n i
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, i) => m.insert n i) m) {} }

/-- `mabbr c t`: the closed term `t` of Metalean is the value of the declaration `c`; the translation
uses `t` for `c`, which keeps terms small. -/
elab "mabbr " c:ident t:ident : command => do
  let n ← Command.liftCoreM (realizeGlobalConstNoOverloadWithInfo c)
  let m ← Command.liftCoreM (realizeGlobalConstNoOverloadWithInfo t)
  modifyEnv fun e => mabbrs.addEntry e (n, m)

/-- Application of a global constant. -/
def ap (n : Name) (as : Array Term) : Term := Syntax.mkApp (mkCIdent n) as

/-- The literal `i` of `Fin`. -/
def finStx (i : Nat) : MetaM Term := do
  let p ← `(by decide)
  return ap ``Fin.mk #[quote i, p]

/-- `Head.here.there…` for the entry `i` of `L`. -/
def headStx (L i : Nat) : MetaM Term := do
  unless i < L do throwError "entry {i} is not in a signature with {L} entries"
  let mut t := ap ``Metalean.Head.here #[]
  for _ in [0:L - 1 - i] do t := ap ``Metalean.Head.there #[t]
  return t

def levelStx (us : List Name) : Level → MetaM Term
  | .zero => return ap ``Metalean.Level.zero #[]
  | .succ l => return ap ``Metalean.Level.succ #[← levelStx us l]
  | .max a b => return ap ``Metalean.Level.max #[← levelStx us a, ← levelStx us b]
  | .imax a b => return ap ``Metalean.Level.imax #[← levelStx us a, ← levelStx us b]
  | .param n => do
    let some i := us.idxOf? n | throwError "level parameter {n}"
    return ap ``Metalean.Level.param #[← finStx i]
  | l => throwError "level {l}"

def vecStx (l : List Term) : MetaM Term := do
  if l.isEmpty then return ap ``Fin.elim0 #[]
  let a := l.toArray
  `(![$a,*])

/-- Which fields of a constructor are recursive. -/
def recFields (I : Name) (c : ConstructorVal) : MetaM (List Bool) :=
  forallTelescopeReducing c.type fun xs _ => do
    (xs.toList.drop c.numParams).mapM fun x => do
      let t ← inferType x
      forallTelescopeReducing t fun _ b => return b.getAppFn.constName? == some I

/-- A number as a chain of successors. -/
def natChain : Nat → Expr
  | 0 => .const ``Nat.zero List.nil
  | n + 1 => .app (.const ``Nat.succ List.nil) (natChain n)

/-- The translation. `ctx`: the variables bound so far, oldest first. -/
partial def tr (L : Nat) (us : List Name) (ctx : Array FVarId) (e : Expr) : MetaM Term := do
  let e := e.consumeMData
  let hs := mheads.getState (← getEnv)
  let go := tr L us ctx
  let apps (t : Term) (rest : Array Expr) : MetaM Term :=
    rest.foldlM (fun t a => return ap ``Metalean.Expr.app #[t, ← go a]) t
  let under (x : Expr) (b : Expr) : MetaM Term := tr L us (ctx.push x.fvarId!) (b.instantiate1 x)
  match e with
  | .sort l => return ap ``Metalean.Expr.sort #[← levelStx us l]
  | .fvar x =>
    let some i := ctx.idxOf? x | throwError "free variable {e}"
    return ap ``Metalean.Expr.var #[← finStx i]
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => return ap ``Metalean.Expr.lam #[← go t, ← under x b]
  | .forallE n t b bi =>
    withLocalDecl n bi t fun x => return ap ``Metalean.Expr.forallE #[← go t, ← under x b]
  | .letE n t v b _ =>
    withLetDecl n t v fun x => return ap ``Metalean.Expr.letE #[← go t, ← go v, ← under x b]
  | .lit (.natVal n) => go (natChain n)
  | .app .. | .const .. =>
    let f := e.getAppFn.consumeMData
    let as := e.getAppArgs
    -- numerals and `a + k` for a numeral `k`, which Lean writes for successors
    if f.isConstOf ``OfNat.ofNat && as.size == 3 then
      if let some n := (as.getD 1 default).rawNatLit? then return ← go (natChain n)
    if f.isConstOf ``HAdd.hAdd && as.size == 6 then
      if let some n := ((as.getD 5 default).getAppArgs.getD 1 default).rawNatLit? then
        return ← go (n.repeat (fun a => .app (.const ``Nat.succ List.nil) a) (as.getD 4 default))
    match f with
    | .const c ls =>
      -- Metalean's `Quot` is in `Sort (max 1 u)`, Lean's in `Sort u`: the level of `Eq` at a quotient
      let ls := if (c == ``Eq || c == ``Eq.refl || c == ``Eq.rec) &&
          (as.getD 0 default).getAppFn.isConstOf ``Quot then
        ls.dropLast ++ (ls.getLast?.toList.map fun u => .max (.succ .zero) u) else ls
      let lsS ← vecStx (← ls.mapM (levelStx us))
      match ← getConstInfo c with
      | .inductInfo I =>
        let some i := hs.find? c | throwError "no entry for {c}"
        let n := I.numParams + I.numIndices
        if as.size < n then return ← go (← etaExpand e)
        let ps ← vecStx (← (as.toList.take I.numParams).mapM go)
        let is ← vecStx (← ((as.toList.drop I.numParams).take I.numIndices).mapM go)
        apps (ap ``Metalean.Expr.ind #[← headStx L i, ← finStx 0, lsS, ps, is])
          (as.extract n as.size)
      | .ctorInfo C =>
        let some i := hs.find? C.induct | throwError "no entry for {C.induct}"
        let n := C.numParams + C.numFields
        if as.size < n then return ← go (← etaExpand e)
        let ps ← vecStx (← (as.toList.take C.numParams).mapM go)
        let fs ← ((as.toList.drop C.numParams).take C.numFields).mapM go
        let rs ← recFields C.induct C
        let ord := (fs.zip rs).filterMap fun (f, r) => if r then none else some f
        let rcs := (fs.zip rs).filterMap fun (f, r) => if r then some f else none
        apps (ap ``Metalean.Expr.ctor #[← headStx L i, ← finStx 0, ← finStx C.cidx, lsS, ps,
          ← vecStx ord, ← vecStx rcs]) (as.extract n as.size)
      | .recInfo R =>
        let I := R.getMajorInduct
        let some i := hs.find? I | throwError "no entry for {I}"
        let n := R.getMajorIdx + 1
        if as.size < n then return ← go (← etaExpand e)
        let l := as.toList
        let large := R.levelParams.length > (← getConstInfo I).levelParams.length
        let (lm, ls') := if large then (ls.head!, ls.tail!) else (.zero, ls)
        let ps ← vecStx (← (l.take R.numParams).mapM go)
        let m ← go l[R.numParams]!
        let ms ← vecStx (← ((l.drop (R.numParams + 1)).take R.numMinors).mapM go)
        let is ← vecStx (← ((l.drop R.getFirstIndexIdx).take R.numIndices).mapM go)
        let maj ← go l[R.getMajorIdx]!
        let mF ← `(fun _ => $m)
        let msF ← `(fun _ => $ms)
        apps (ap ``Metalean.Expr.recr #[← headStx L i, ← finStx 0,
          ← vecStx (← ls'.mapM (levelStx us)), ← levelStx us lm, ps, mF, msF, is, maj])
          (as.extract n as.size)
      | .quotInfo Q =>
        let some i := hs.find? ``Quot | throwError "no entry for Quot"
        let (n, k) := match Q.kind with
          | .type => (2, ``Metalean.Expr.quot)
          | .ctor => (3, ``Metalean.Expr.quotMk)
          | .lift => (6, ``Metalean.Expr.quotLift)
          | .ind => (5, ``Metalean.Expr.quotInd)
        if as.size < n then return ← go (← etaExpand e)
        let us' := (← ls.mapM (levelStx us)).toArray
        let args ← (as.extract 0 n).mapM go
        apps (ap k (#[← headStx L i] ++ us' ++ args)) (as.extract n as.size)
      | ci =>
        match (hs.find? c).filter (· < L) with
        | some i => apps (ap ``Metalean.Expr.const #[← headStx L i, lsS]) as
        | none =>
          if let some t := (mabbrs.getState (← getEnv)).find? c then
            let t' := if ls.isEmpty then ap t #[] else ap ``Metalean.InstLevel.inst #[lsS, ap t #[]]
            return ← apps (ap ``Metalean.Expr.wkClosed #[t']) as
          let some v := ci.value? (allowOpaque := true) | throwError "no entry for {c}"
          go ((v.instantiateLevelParams ci.levelParams ls).beta as)
    | .lam .. => go (f.beta as)
    | _ => apps (← go f) as
  | _ => throwError "not covered: {e}"

/-- The value of `c` over a signature with `L` entries. -/
elab "mval% " L:num c:ident : term <= ty => do
  let ci ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo c)
  let some v := ci.value? (allowOpaque := true) | throwError "no value"
  Term.elabTermEnsuringType (← tr L.getNat ci.levelParams #[] v) ty

/-- The type of `c` over a signature with `L` entries. -/
elab "mtype% " L:num c:ident : term <= ty => do
  let ci ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo c)
  Term.elabTermEnsuringType (← tr L.getNat ci.levelParams #[] ci.type) ty

end NaturalModel.Tower.MetaTerm
