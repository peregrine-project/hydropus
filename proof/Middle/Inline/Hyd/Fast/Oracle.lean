import Middle.Inline.Hyd.Fast.Inst
import Middle.Inline.Hyd.Fast.Tab

/-!
# The typing of the eraser with shared terms and a table of the declarations

The functions of `LeanToLambdaBox/Erasure/Pure.lean` that substitute or look a declaration up, compiled again with the substitution of `Inst.lean`,
over a function `fc` that gives the declaration of a name: at `findConst decls` they are the functions of the eraser (`…_eq`), and a table gives
the same function (`DTab.get_eq`). The recursive ones are copies with the same arms, each with a proof by induction on the fuel.

* `whnf_csimp`, `inferType_csimp`, `isErasable_csimp`, …: the oracle.
* `backendT T`: the backend with a table `T` of a list of declarations. An operation uses the table if the declarations in its context are this list,
  by a comparison of addresses; `backendT_eq`: it is the backend of the eraser.
* `erasePure_csimp`, `erasePureD_csimp`: the traversal with this backend.
-/

open Lean Erasure

namespace Middle.Inline.Hyd.Fast

/-! ## A table of declarations -/

/-- The table `T` has the declarations of `acc`. -/
def TabOf (T : Std.HashMap Name ConstantInfo) (acc : List ConstantInfo) : Prop := ∀ n, T[n]? = findConst acc n

theorem TabOf.cons {T : Std.HashMap Name ConstantInfo} {acc : List ConstantInfo} (h : TabOf T acc) (ci : ConstantInfo) :
    TabOf (T.insert ci.name ci) (ci :: acc) := by
  intro n
  rw [Std.HashMap.getElem?_insert, h n, findConst, findConst, List.find?_cons]
  cases ci.name == n <;> rfl

/-- The table of a list of declarations. -/
def constTab (acc : List ConstantInfo) : Std.HashMap Name ConstantInfo := acc.foldr (fun ci T => T.insert ci.name ci) {}

theorem constTab_ok : ∀ acc : List ConstantInfo, TabOf (constTab acc) acc
  | [] => fun n => by simp [constTab, findConst]
  | ci :: acc => (constTab_ok acc).cons ci

namespace Oracle

open Erasure.Pure

/-- How a declaration is found. -/
abbrev Find := Name → Option ConstantInfo

/-! ## The oracle over a function that finds declarations -/

/-- `iotaMinors?` over `fc`. -/
def iotaMinorsG (fc : Find) (rv : RecursorVal) : Option (List RecMinor) := do
  let [T] := rv.all | none
  let some (.inductInfo iv) := fc T | none
  let cvs ← iv.ctors.mapM fun c => match fc c with
    | some (.ctorInfo cv) => some cv
    | _ => none
  guard (rv.name == mkRecName T && rv.numIndices == 0)
  let (_, minors) ← recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields))
  guard (minors.all fun mi => mi.ihs.all fun h => h.binders.isEmpty)
  pure minors

/-- `iotaRhs?` over `fc`. -/
def iotaRhsG (fc : Find) (r : Name) (us : List Level) (rv : RecursorVal)
    (minors : List RecMinor) (args : List Lean.Expr) (t : Lean.Expr) : Option Lean.Expr := do
  let (.const c _, cargs) := spine t | none
  let some (.ctorInfo cv) := fc c | none
  guard (rv.all == [cv.induct] && cargs.length == cv.numParams + cv.numFields)
  let mi ← minors[cv.cidx]?
  let pre := args.take (rv.numParams + rv.numMotives + rv.numMinors)
  let mk ← (pre.drop (rv.numParams + rv.numMotives))[cv.cidx]?
  let fs := cargs.drop cv.numParams
  let ihs ← mi.ihs.mapM fun h => fs[h.field]?.map fun f => mkAppN (.const r us) (pre ++ [f]).toArray
  pure (mkAppN mk (fs ++ ihs).toArray)

/-- `iotaApp?` over `fc`. -/
def iotaAppG (fc : Find) (e : Lean.Expr) :
    Option (Name × List Level × RecursorVal × List RecMinor × List Lean.Expr) :=
  match spine e with
  | (.const r us, args) => match fc r with
    | some (.recInfo rv) => do
      let minors ← iotaMinorsG fc rv
      guard (args.length == rv.numParams + rv.numMotives + rv.numMinors + 1)
      pure (r, us, rv, minors, args)
    | _ => none
  | _ => none

theorem iotaApp_eq (decls : List ConstantInfo) : iotaAppG (findConst decls) = iotaApp? decls := rfl
theorem iotaRhs_eq (decls : List ConstantInfo) : iotaRhsG (findConst decls) = iotaRhs? decls := rfl

/-- `whnf` over `fc`. -/
def whnfG (fc : Find) : Nat → List Local → Lean.Expr → Except EraseError Lean.Expr
  | 0, _, _ => throw (.fuel "whnf")
  | f+1, ls, .app g a => do
    match ← whnfG fc f ls g with
    | .lam _ _ b _ => whnfG fc f ls (b.instantiate1' a)
    | g' => match iotaAppG fc (.app g' a) with
      | some (r, us, rv, minors, args) =>
        match iotaRhsG fc r us rv minors args (← whnfG fc f ls a) with
        | some e => whnfG fc f ls e
        | none => pure (.app g' a)
      | none => pure (.app g' a)
  | f+1, ls, .letE _ _ v b _ => whnfG fc f ls (b.instantiate1' v)
  | f+1, ls, .mdata _ e => whnfG fc f ls e
  | f+1, ls, .fvar x => match findLocal ls x with
    | some ⟨_, _, _, some v⟩ => whnfG fc f ls v
    | _ => pure (.fvar x)
  | f+1, ls, e@(.const c us) => match fc c with
    | some (.defnInfo v) =>
      if us.length != v.levelParams.length then pure e
      else whnfG fc f ls (instLevels v.levelParams us v.value)
    | _ => pure e
  | f+1, ls, e@(.proj _ i s) => do
    match spine (← whnfG fc f ls s) with
    | (.const c _, args) => match fc c with
      | some (.ctorInfo cv) => match args[cv.numParams + i]? with
        | some a => whnfG fc f ls a
        | none => pure e
      | _ => pure e
    | _ => pure e
  | _+1, _, e => pure e

theorem whnf_eq (cx : Ctx) : whnfG (findConst cx.decls) = whnf cx := by
  funext f
  induction f with
  | zero => funext ls e; cases e <;> rfl
  | succ f ih => funext ls e; cases e <;> simp only [whnfG, whnf, ih, iotaApp_eq, iotaRhs_eq] <;> rfl

/-- `instForalls` over `fc`. -/
def instForallsG (fc : Find) (f : Nat) (ls : List Local) : Lean.Expr → List Lean.Expr → Except EraseError Lean.Expr
  | r, [] => pure r
  | r, a :: as => do
    let .forallE _ _ b _ ← whnfG fc f ls r | throw (.failed "not a function")
    instForallsG fc f ls (b.instantiate1' a) as

theorem instForalls_eq (cx : Ctx) : instForallsG (findConst cx.decls) = instForalls cx := by
  funext f ls r as
  induction as generalizing r with
  | nil => rfl
  | cons a as ih => simp only [instForallsG, instForalls, ih, whnf_eq]; rfl

/-- `instProjs` over `fc`. -/
def instProjsG (fc : Find) (f : Nat) (ls : List Local) (S : Name) (s : Lean.Expr) : Nat → Nat → Lean.Expr → Except EraseError Lean.Expr
  | 0, _, r => pure r
  | n+1, j, r => do
    let .forallE _ _ b _ ← whnfG fc f ls r | throw (.failed "not a function")
    instProjsG fc f ls S s n (j + 1) (b.instantiate1' (.proj S j s))

theorem instProjs_eq (cx : Ctx) : instProjsG (findConst cx.decls) = instProjs cx := by
  funext f ls S s n j r
  induction n generalizing j r with
  | zero => rfl
  | succ n ih => simp only [instProjsG, instProjs, ih, whnf_eq]; rfl

/-- One step of `inferType`, with `rec` for the subterms. -/
def step (fc : Find) (rec : List Local → List Lean.Expr → Lean.Expr → Except EraseError Lean.Expr) (f : Nat) (ls : List Local) (Γ : List Lean.Expr) :
    Lean.Expr → Except EraseError Lean.Expr
  | .bvar i => match Γ[i]? with
    | some A => pure (A.liftLooseBVars' 0 (i + 1))
    | none => throw (.outOfFragment "loose bvar")
  | .fvar x => match findLocal ls x with
    | some l => pure l.type
    | none => throw (.outOfFragment "unknown fvar")
  | .sort u => pure (.sort (.succ u))
  | .const c us => match fc c with
    | some ci =>
      if us.length == ci.levelParams.length then pure (instLevels ci.levelParams us ci.type)
      else throw (.failed "universe arity")
    | none => throw (.outOfFragment s!"unknown constant {c}")
  | .app g a => do
    match ← whnfG fc f ls (← rec ls Γ g) with
    | .forallE _ _ B _ => pure (B.instantiate1' a)
    | _ => throw (.failed "not a function")
  | .lam n t b bi => do
    let B ← rec ls (t :: Γ) b
    pure (.forallE n t B bi)
  | .forallE _ t b _ => do
    let .sort u ← whnfG fc f ls (← rec ls Γ t) | throw (.failed "not a type")
    let .sort v ← whnfG fc f ls (← rec ls (t :: Γ) b) | throw (.failed "not a type")
    pure (.sort (.imax u v))
  | .letE _ _ v b _ => rec ls Γ (b.instantiate1' v)
  | .mdata _ e => rec ls Γ e
  | .lit (.natVal _) => pure (.const ``Nat List.nil)
  | .proj S i s => do
    match spine (← whnfG fc f ls (← rec ls Γ s)) with
    | (.const S' us, args) =>
      match S' == S, fc S, fc (mkRecName S) with
      | true, some (.inductInfo I), some (.recInfo R) =>
        if R.levelParams.length == I.levelParams.length then
          throw (.failed "projection of an inductive that is not large-eliminating")
        match I.ctors, args.length == I.numParams + I.numIndices with
        | [c], true => match fc c with
          | some ci@(.ctorInfo _) =>
            unless us.length == ci.levelParams.length do throw (.failed "universe arity")
            let r ← instForallsG fc f ls (instLevels ci.levelParams us ci.type)
              (args.take I.numParams)
            let .forallE _ d _ _ ← whnfG fc f ls (← instProjsG fc f ls S s i 0 r)
              | throw (.failed "invalid projection")
            pure d
          | _ => throw (.failed "invalid projection")
        | _, _ => throw (.failed "invalid projection")
      | _, _, _ => throw (.failed "invalid projection")
    | _ => throw (.failed "invalid projection")
  | _ => throw (.outOfFragment "string literal or metavariable")

theorem step_eq (cx : Ctx) (f : Nat) (ls : List Local) (Γ : List Lean.Expr) (e : Lean.Expr) :
    step (findConst cx.decls) (inferType cx f) f ls Γ e = inferType cx (f + 1) ls Γ e := by
  cases e with
  | lit l => cases l <;> rfl
  | _ => simp only [step, inferType, whnf_eq, instForalls_eq, instProjs_eq] <;> rfl

open Inst in
mutual
/-- `inferType` of `e` with the closed values `σ` of the `let`s above it. -/
def inferTypeS (fc : Find) : Nat → List Local → List Lean.Expr → List Closed → Lean.Expr → Except EraseError Lean.Expr
  | 0, _, _, _, _ => throw (.fuel "inferType")
  | f+1, ls, Γ, σ, e => match e with
    | .letE _ _ v b _ => match closedV σ v with
      | some w => inferTypeS fc f ls Γ (w.1 :: σ) b
      | none => inferTypeO fc f ls Γ (manyF σ v 0 :: σ.map (·.1)) b
    | e => step fc (fun ls Γ e => inferTypeS fc f ls Γ List.nil e) f ls Γ (manyF σ e 0)

/-- `inferType` of `e` with the values `σ` of the `let`s above it, which may have the variables of `Γ`. -/
def inferTypeO (fc : Find) : Nat → List Local → List Lean.Expr → List Lean.Expr → Lean.Expr → Except EraseError Lean.Expr
  | 0, _, _, _, _ => throw (.fuel "inferType")
  | f+1, ls, Γ, σ, e => match e with
    | .letE _ _ v b _ => inferTypeO fc f ls Γ (openF σ v 0 :: σ) b
    | e => step fc (fun ls Γ e => inferTypeS fc f ls Γ List.nil e) f ls Γ (openF σ e 0)
end

open Inst in
theorem inferTypeSO_eq (cx : Ctx) : ∀ (f : Nat),
    (∀ (ls : List Local) (Γ : List Lean.Expr) (σ : List Closed) (e : Lean.Expr),
      inferTypeS (findConst cx.decls) f ls Γ σ e = inferType cx f ls Γ (mapB (gMany σ) e 0)) ∧
    (∀ (ls : List Local) (Γ σ : List Lean.Expr) (e : Lean.Expr),
      inferTypeO (findConst cx.decls) f ls Γ σ e = inferType cx f ls Γ (mapB (gOpen σ) e 0)) := by
  intro f
  induction f with
  | zero => constructor <;> (intro ls Γ σ e; first | unfold inferTypeS inferType | unfold inferTypeO inferType) <;> rfl
  | succ f ih =>
    have hrec : (fun ls Γ e => inferTypeS (findConst cx.decls) f ls Γ List.nil e) = inferType cx f := by
      funext ls Γ e; rw [ih.1, many_nil]
    constructor
    · intro ls Γ σ e
      cases e with
      | letE n t v b nd =>
        simp only [inferTypeS]
        show _ = inferType cx f ls Γ ((mapB (gMany σ) b 1).instantiate1' (mapB (gMany σ) v 0))
        cases closedV σ v with
        | some w =>
          dsimp only
          rw [ih.1, ← many_cons]
          exact congrArg (fun x => inferType cx f ls Γ ((mapB (gMany σ) b 1).instantiate1' x)) w.2
        | none => dsimp only; rw [ih.2, ← open_cons, gOpen_closed, manyF_eq]
      | _ => simp only [inferTypeS]; rw [hrec, step_eq, manyF_eq]
    · intro ls Γ σ e
      cases e with
      | letE n t v b nd =>
        simp only [inferTypeO]
        show _ = inferType cx f ls Γ ((mapB (gOpen σ) b 1).instantiate1' (mapB (gOpen σ) v 0))
        rw [ih.2, ← open_cons, openF_eq]
      | _ => simp only [inferTypeO]; rw [hrec, step_eq, openF_eq]

open Inst in
theorem inferTypeS_eq (cx : Ctx) (f : Nat) (ls : List Local) (Γ : List Lean.Expr) (σ : List Closed) (e : Lean.Expr) :
    inferTypeS (findConst cx.decls) f ls Γ σ e = inferType cx f ls Γ (mapB (gMany σ) e 0) := (inferTypeSO_eq cx f).1 ls Γ σ e

/-- `inferType` over `fc`, with the values of a row of `let`s substituted together. -/
def inferTypeG (fc : Find) (f : Nat) (ls : List Local) (Γ : List Lean.Expr) (e : Lean.Expr) : Except EraseError Lean.Expr :=
  inferTypeS fc f ls Γ List.nil e

theorem inferType_eq (cx : Ctx) : inferTypeG (findConst cx.decls) = inferType cx := by
  funext f ls Γ e; rw [inferTypeG, inferTypeS_eq, Inst.many_nil]

/-- `isArity` over `fc`. -/
def isArityG (fc : Find) : Nat → List Local → Lean.Expr → Except EraseError Bool
  | 0, _, _ => throw (.fuel "isArity")
  | f+1, ls, T => do
    match ← whnfG fc f ls T with
    | .sort _ => pure true
    | .forallE _ _ B _ => isArityG fc f ls B
    | _ => pure false

theorem isArity_eq (cx : Ctx) : isArityG (findConst cx.decls) = isArity cx := by
  funext f
  induction f with
  | zero => rfl
  | succ f ih => funext ls T; simp only [isArityG, isArity, ih, whnf_eq]; rfl

/-- `isPropFormerType` over `fc`. -/
def isPropFormerTypeG (fc : Find) : Nat → List Local → Lean.Expr → Except EraseError Bool
  | 0, _, _ => throw (.fuel "isPropFormerType")
  | f+1, ls, T => do
    match ← whnfG fc f ls T with
    | .sort .zero => pure true
    | .forallE _ _ B _ => isPropFormerTypeG fc f ls B
    | _ => pure false

theorem isPropFormerType_eq (cx : Ctx) : isPropFormerTypeG (findConst cx.decls) = Pure.isPropFormerType cx := by
  funext f
  induction f with
  | zero => rfl
  | succ f ih => funext ls T; simp only [isPropFormerTypeG, Pure.isPropFormerType, ih, whnf_eq]; rfl

/-- `typeLevel` over `fc`. -/
def typeLevelG (fc : Find) (fuel : Nat) (ls : List Local) (e : Lean.Expr) : Except EraseError Level := do
  match ← whnfG fc fuel ls (← inferTypeG fc fuel ls List.nil (← inferTypeG fc fuel ls List.nil e)) with
  | .sort u => pure u
  | _ => throw (.failed "not a type")

theorem typeLevel_eq (cx : Ctx) : typeLevelG (findConst cx.decls) = Pure.typeLevel cx := by
  funext fuel ls e
  simp only [typeLevelG, Pure.typeLevel, whnf_eq, inferType_eq]
  rfl

/-- `isErasable` over `fc`. -/
def isErasableG (fc : Find) (fuel : Nat) (ls : List Local) (e : Lean.Expr) : Except EraseError Bool := do
  if let (.const c _, _) := spine e then
    if let some (.thmInfo _) := fc c then return true
  let T ← inferTypeG fc fuel ls List.nil e
  if ← isArityG fc fuel ls T then return true
  match ← whnfG fc fuel ls (← inferTypeG fc fuel ls List.nil T) with
  | .sort u => return alwaysZero u
  | _ => return false

theorem isErasable_eq (cx : Ctx) : isErasableG (findConst cx.decls) = Pure.isErasable cx := by
  funext fuel ls e
  simp only [isErasableG, Pure.isErasable, whnf_eq, inferType_eq, isArity_eq]
  rfl

/-! ## At the list of declarations -/

def whnfF (cx : Ctx) := whnfG (findConst cx.decls)
@[csimp] theorem whnf_csimp : @whnf = @whnfF := by funext cx; exact (whnf_eq cx).symm

def instForallsF (cx : Ctx) := instForallsG (findConst cx.decls)
@[csimp] theorem instForalls_csimp : @instForalls = @instForallsF := by funext cx; exact (instForalls_eq cx).symm

def instProjsF (cx : Ctx) := instProjsG (findConst cx.decls)
@[csimp] theorem instProjs_csimp : @instProjs = @instProjsF := by funext cx; exact (instProjs_eq cx).symm

def inferTypeF (cx : Ctx) := inferTypeG (findConst cx.decls)
@[csimp] theorem inferType_csimp : @inferType = @inferTypeF := by funext cx; exact (inferType_eq cx).symm

def isArityF (cx : Ctx) := isArityG (findConst cx.decls)
@[csimp] theorem isArity_csimp : @isArity = @isArityF := by funext cx; exact (isArity_eq cx).symm

def isPropFormerTypeF (cx : Ctx) := isPropFormerTypeG (findConst cx.decls)
@[csimp] theorem isPropFormerType_csimp : @Pure.isPropFormerType = @isPropFormerTypeF := by funext cx; exact (isPropFormerType_eq cx).symm

def typeLevelF (cx : Ctx) := typeLevelG (findConst cx.decls)
@[csimp] theorem typeLevel_csimp : @Pure.typeLevel = @typeLevelF := by funext cx; exact (typeLevel_eq cx).symm

def isErasableF (cx : Ctx) := isErasableG (findConst cx.decls)
@[csimp] theorem isErasable_csimp : @Pure.isErasable = @isErasableF := by funext cx; exact (isErasable_eq cx).symm

/-! ## The recognizer of `casesOn` -/

/-- `ctorAlts` over `fc`. -/
def ctorAltsG (fc : Find) : List Name → Option (List Lean.CasesAltInfo)
  | [] => some List.nil
  | c :: cs => match fc c, ctorAltsG fc cs with
    | some (.ctorInfo cv), some as => some (.ctor c cv.numFields :: as)
    | _, _ => none

theorem ctorAlts_eq (decls : List ConstantInfo) : ctorAltsG (findConst decls) = ctorAlts decls := by
  funext l
  induction l with
  | nil => rfl
  | cons c cs ih => rw [ctorAltsG, ctorAlts, ih]; rfl

/-- `blockCtorCount` over `fc`. -/
def blockCtorCountG (fc : Find) : List Name → Option Nat
  | [] => some 0
  | t :: ts => match fc t, blockCtorCountG fc ts with
    | some (.inductInfo it), some m => some (it.ctors.length + m)
    | _, _ => none

theorem blockCtorCount_eq (decls : List ConstantInfo) : blockCtorCountG (findConst decls) = blockCtorCount decls := by
  funext l
  induction l with
  | nil => rfl
  | cons c cs ih => rw [blockCtorCountG, blockCtorCount, ih]; rfl

/-- `casesInfo?` over `fc`: `n` is looked up only if it ends in `casesOn`. -/
def casesInfoG (fc : Find) (n : Name) : Option Lean.CasesInfo :=
  match n with
  | .str T "casesOn" =>
    match fc n, fc T, fc (mkRecName T) with
    | some (.defnInfo d), some (.inductInfo I), some (.recInfo R) =>
      let p := I.numParams
      let k := I.numIndices
      let D := p + 1 + k + 1 + I.ctors.length
      let bv (i : Nat) : Nat := D - 1 - i
      match R.all.idxOf? T, peelLams D d.value, ctorAltsG fc I.ctors,
        blockCtorCountG fc (R.all.take (R.all.idxOf T)) with
      | some j, some body, some alts, some before =>
        let (hd, args) := spine body
        let off := p + R.numMotives + before
        let idx := p + R.numMotives + R.numMinors
        let good := !I.isUnsafe && R.all == I.all && d.levelParams == R.levelParams &&
          D ≤ forallArity d.type &&
          R.numMotives == I.all.length + I.numNested && isConstAt hd R.name R.levelParams &&
          args.length == R.numParams + R.numMotives + R.numMinors + R.numIndices + 1 &&
          (List.range p).all (fun i => isBVarAt args (i) (bv i)) &&
          isBVarAt args (p + j) (bv p) &&
          (List.range alts.length).all (fun i =>
            let L := minorArity R.type (off + i)
            match args[off + i]?, peelLams L ((args[off + i]?).getD (.bvar 0)) with
            | some _, some m => isMinorBody m (L + bv (p + 1 + k + 1 + i)) L (altFields alts i)
            | _, _ => false) &&
          (List.range k).all (fun i => isBVarAt args (idx + i) (bv (p + 1 + i))) &&
          isBVarAt args (idx + k) (bv (p + 1 + k))
        if good then
          some { declName := n, indName := T, arity := D, discrPos := p + 1 + k, motivePos := p,
                 altsRange := { lower := p + 1 + k + 1, upper := D }, altNumParams := alts.toArray }
        else none
      | _, _, _, _ => none
    | _, _, _ => none
  | _ => none

theorem casesInfo_eq (decls : List ConstantInfo) : casesInfoG (findConst decls) = casesInfo? decls := by
  funext n
  unfold casesInfoG casesInfo?
  rw [ctorAlts_eq, blockCtorCount_eq]
  rfl

/-- `ctorArity?` over `fc`. -/
def ctorArityG (fc : Find) (n : Name) : Option Nat :=
  match fc n with
  | some (.ctorInfo cv) => some (cv.numParams + cv.numFields)
  | _ => none

theorem ctorArity_eq (decls : List ConstantInfo) : ctorArityG (findConst decls) = ctorArity? decls := rfl

/-! ## The equality of declarations

It decides whether a table is that of a list. The addresses are equal in every use, so no declaration is compared. -/

instance : DecidableEq Lean.Expr := Inst.decE
deriving instance DecidableEq for ConstantVal
deriving instance DecidableEq for AxiomVal
deriving instance DecidableEq for ReducibilityHints
deriving instance DecidableEq for DefinitionSafety
deriving instance DecidableEq for DefinitionVal
deriving instance DecidableEq for TheoremVal
deriving instance DecidableEq for OpaqueVal
deriving instance DecidableEq for QuotKind
deriving instance DecidableEq for QuotVal
deriving instance DecidableEq for InductiveVal
deriving instance DecidableEq for ConstructorVal
deriving instance DecidableEq for RecursorRule
deriving instance DecidableEq for RecursorVal
deriving instance DecidableEq for ConstantInfo

/-- A list of declarations with its table. -/
structure DTab where
  l : List ConstantInfo
  T : Std.HashMap Name ConstantInfo
  has : TabOf T l

/-- The table of a list. -/
def DTab.of (l : List ConstantInfo) : DTab := ⟨l, constTab l, constTab_ok l⟩

/-- The declaration of a name. -/
def DTab.get (T : DTab) : Find := fun n => T.T[n]?

theorem DTab.get_eq (T : DTab) : T.get = findConst T.l := funext T.has

/-- Whether `decls` is the list of the table. -/
def DTab.is (T : DTab) (decls : List ConstantInfo) : Decidable (decls = T.l) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) decls T.l fun _ => Inst.dec _

/-- The function that finds a declaration in `decls`: the table, if it is that of `decls`. -/
def DTab.find (T : DTab) (decls : List ConstantInfo) : Find :=
  match T.is decls with
  | isTrue _ => T.get
  | isFalse _ => findConst decls

theorem DTab.find_eq (T : DTab) (decls : List ConstantInfo) : T.find decls = findConst decls := by
  unfold DTab.find
  split
  · rename_i h _; rw [T.get_eq, h]
  · rfl

/-! ## The backend -/

/-- An answer of the oracle in the monad of the backend. -/
@[inline] def ans {α : Type} : Except EraseError α → PureM α
  | .ok b => pure b
  | .error err => throw err

/-- The backend with a table. -/
@[instance_reducible] def backendT (T : DTab) : Backend PureM :=
  { Erasure.instBackendPureM with
    findConst? := fun c => return T.find (← read).decls c
    declInfo? := fun cfg c => do
      let pc ← read
      return (T.find pc.decls c).map fun ci => match ci, preDef? pc.view cfg ci with
        | .defnInfo d, some pre => .defnInfo { d with value := pre }
        | ci, _ => ci
    instantiate1 := fun b a => b.instantiate1' a
    isErasable := fun _ ls e => do ans (isErasableG (T.find (← read).decls) oracleFuel ls e)
    inferType := fun _ ls e => do ans (inferTypeG (T.find (← read).decls) oracleFuel ls List.nil e)
    whnf := fun _ ls e => do ans (whnfG (T.find (← read).decls) oracleFuel ls e)
    isPropFormerType := fun e => do ans (isPropFormerTypeG (T.find (← read).decls) oracleFuel List.nil e)
    typeLevel := fun _ ls e => do ans (typeLevelG (T.find (← read).decls) oracleFuel ls e)
    casesInfo? := fun n => return casesInfoG (T.find (← read).decls) n
    ctorArity? := fun n => return ctorArityG (T.find (← read).decls) n }

theorem backendT_eq (T : DTab) : backendT T = Erasure.instBackendPureM := by
  unfold backendT
  simp only [T.find_eq, casesInfo_eq, fun pc : PureCtx => (isErasable_eq ⟨pc.decls⟩ :), fun pc : PureCtx => (inferType_eq ⟨pc.decls⟩ :),
    fun pc : PureCtx => (whnf_eq ⟨pc.decls⟩ :), fun pc : PureCtx => (isPropFormerType_eq ⟨pc.decls⟩ :),
    fun pc : PureCtx => (typeLevel_eq ⟨pc.decls⟩ :)]
  unfold Erasure.instBackendPureM
  congr 1
  · funext _ ls e
    refine congrArg (bind read) (funext fun pc => ?_)
    generalize Pure.isErasable ⟨pc.decls⟩ oracleFuel ls e = r
    cases r <;> rfl
  · funext _ ls e
    refine congrArg (bind read) (funext fun pc => ?_)
    generalize inferType ⟨pc.decls⟩ oracleFuel ls List.nil e = r
    cases r <;> rfl
  · funext _ ls e
    refine congrArg (bind read) (funext fun pc => ?_)
    generalize whnf ⟨pc.decls⟩ oracleFuel ls e = r
    cases r <;> rfl
  · funext e
    refine congrArg (bind read) (funext fun pc => ?_)
    generalize Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel List.nil e = r
    cases r <;> rfl
  · funext _ ls e
    refine congrArg (bind read) (funext fun pc => ?_)
    generalize Pure.typeLevel ⟨pc.decls⟩ oracleFuel ls e = r
    cases r <;> rfl

/-- `erasePure` with a given backend. -/
def erasePureB (B : Backend PureM) (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) :
    Except EraseError (Program × List Kername) := do
  let ((t, s), _) ← (@visitExpr PureM _ B travFuel e).runPure {} { «config» := cfg } ⟨decls, view⟩ {}
  pure (.untyped s.gdecls (some t), s.inlinings)

/-- `erasePure` with a table of the declarations. -/
def erasePureF (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) :
    Except EraseError (Program × List Kername) :=
  let T := DTab.of decls
  erasePureB (backendT T) view cfg T.l e

@[csimp] theorem erasePure_csimp : @erasePure = @erasePureF := by
  funext view cfg decls e
  exact (congrArg (fun B => erasePureB B view cfg decls e) (backendT_eq _)).symm

/-- `erasePureD` with a given backend. -/
def erasePureDB (B : Backend PureM) (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) :
    Except EraseError (Program × List Kername) := do
  let ((t, s), _) ← (@visitTop PureM _ B travFuel e).runPure {} { «config» := cfg } ⟨decls, view⟩ {}
  pure (.untyped s.gdecls (some t), s.inlinings)

/-- `erasePureD` with a table of the declarations. -/
def erasePureDF (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) :
    Except EraseError (Program × List Kername) :=
  let T := DTab.of decls
  erasePureDB (backendT T) view cfg T.l e

@[csimp] theorem erasePureD_csimp : @erasePureD = @erasePureDF := by
  funext view cfg decls e
  exact (congrArg (fun B => erasePureDB B view cfg decls e) (backendT_eq _)).symm

end Middle.Inline.Hyd.Fast.Oracle
