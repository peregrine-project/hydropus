import Middle.Inline.Hyd.Fast.Oracle

/-!
# The traversal of the eraser for a row of `let`s

`visitLet` (`LeanToLambdaBox/Erasure.lean`) puts a free variable for the variable of a `let` into all that comes after it, so each `let` rebuilds the
rest of the row. Here the variables of a row wait in a list `σ`, and only the values and the end of the row are rebuilt (`rowE`, `rowL`). The oracle
already takes the values of a row in such a list (`inferTypeS`).

* `stepOf% f`: the function `f` of the traversal with one unit of fuel, over the functions `R : Rec` for the rest of the fuel. It comes from the equation of
  `f`, so no text of the eraser is copied.
* `knot T n`: the functions with the fuel `n`; `knot_eq`: they are those of the eraser.
* `erasePure_csimp`, `erasePureD_csimp`: the traversal with `knot`.
-/

open Lean Erasure

namespace Middle.Inline.Hyd.Fast.Rows

open Oracle Inst Erasure.Pure

abbrev E := EraseT PureM

/-- The functions of the traversal for one amount of fuel. `rowE σ e` and `rowL σ e` are `expr` and `letE` on `e` with the terms `σ` for its loose
variables. -/
structure Rec where
  expr : Lean.Expr → E LBTerm
  literal : Literal → E LBTerm
  lambda : Lean.Expr → E LBTerm
  letE : Lean.Expr → E LBTerm
  proj : Name → Nat → Lean.Expr → E LBTerm
  app : Lean.Expr → E LBTerm
  const : Lean.Expr → E LBTerm
  constApp : Lean.Expr → E LBTerm
  recu : RecursorVal → Lean.Expr → E LBTerm
  constructor : Name → Array Lean.Expr → E LBTerm
  appArgs : LBTerm → Array Lean.Expr → E LBTerm
  cases : Lean.CasesInfo → Array Lean.Expr → E LBTerm
  branches : InductiveVal → AssocMap Name (Nat × Lean.Expr) → AssocMap Name (List (Option Lean.Expr)) → Option (Nat × Lean.Expr) → LBTerm → E LBTerm
  alt : Nat → ConstructorArgMask → List (Option Lean.Expr) → Lean.Expr → E (List BinderName × LBTerm)
  kername : Name → E Kername
  mutu : Name → E Unit
  rowE : List Closed → Lean.Expr → E LBTerm
  rowL : List Closed → Lean.Expr → E LBTerm

/-- The functions of the eraser with the fuel `n`. -/
def orig (B : Backend PureM) (n : Nat) : Rec where
  expr := visitExpr n
  literal := visitLiteral n
  lambda := visitLambda n
  letE := visitLet n
  proj := visitProj n
  app := visitApp n
  const := visitConst n
  constApp := visitConstApp n
  recu := visitRec n
  constructor := visitConstructor n
  appArgs := visitAppArgs n
  cases := visitCases n
  branches := visitCasesOn n
  alt := visitAlt n
  kername := get_constant_kername n
  mutu := visitMutual n
  rowE := fun σ e => visitExpr n (mapB (gMany σ) e 0)
  rowL := fun σ e => visitLet n (mapB (gMany σ) e 0)

/-- `stepOf% f`: `f` with the fuel `n + 1`, as a function of the backend, of `n` and of the functions with the fuel `n`. -/
elab "stepOf% " f:ident : term => do
  let f ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo f
  let fields : List (Name × Name) := [(``visitExpr, ``Rec.expr), (``visitLiteral, ``Rec.literal), (``visitLambda, ``Rec.lambda), (``visitLet, ``Rec.letE),
    (``visitProj, ``Rec.proj), (``visitApp, ``Rec.app), (``visitConst, ``Rec.const), (``visitConstApp, ``Rec.constApp), (``visitRec, ``Rec.recu),
    (``visitConstructor, ``Rec.constructor), (``visitAppArgs, ``Rec.appArgs), (``visitCases, ``Rec.cases), (``visitCasesOn, ``Rec.branches),
    (``visitAlt, ``Rec.alt), (``get_constant_kername, ``Rec.kername), (``visitMutual, ``Rec.mutu)]
  let some eq ← Meta.getUnfoldEqnFor? f (nonRec := true) | throwError "no equation for {f}"
  let M := mkConst ``PureM
  let mon ← Meta.synthInstance (← Meta.mkAppM ``Monad #[M])
  Meta.withLocalDeclD `B (← Meta.mkAppM ``Backend #[M]) fun B =>
  Meta.withLocalDeclD `n (mkConst ``Nat) fun n =>
  Meta.withLocalDeclD `R (mkConst ``Rec) fun R => do
    let t ← Meta.inferType (← Meta.mkAppOptM eq #[some M, some mon, some B, some (mkNatSucc n)])
    Meta.forallTelescope t fun xs t => do
      let some (_, _, r) := t.eq? | throwError "not an equation: {t}"
      let .reduced r ← Meta.reduceMatcher? r | throwError "no match on the fuel: {r}"
      let r := r.headBeta.replace fun e =>
        if e.getAppNumArgs == 4 && e.appArg! == n then
          match e.getAppFn with
          | .const c _ => (fields.lookup c).map fun p => Lean.mkApp (Lean.mkConst p) R
          | _ => none
        else none
      Meta.mkLambdaFVars (#[B, n, R] ++ xs) r

abbrev Step (α : Type) := Backend PureM → Nat → Rec → α

def sExpr : Step (Lean.Expr → E LBTerm) := stepOf% visitExpr
def sLiteral : Step (Literal → E LBTerm) := stepOf% visitLiteral
def sLambda : Step (Lean.Expr → E LBTerm) := stepOf% visitLambda
def sLet : Step (Lean.Expr → E LBTerm) := stepOf% visitLet
def sProj : Step (Name → Nat → Lean.Expr → E LBTerm) := stepOf% visitProj
def sApp : Step (Lean.Expr → E LBTerm) := stepOf% visitApp
def sConst : Step (Lean.Expr → E LBTerm) := stepOf% visitConst
def sConstApp : Step (Lean.Expr → E LBTerm) := stepOf% visitConstApp
def sRec : Step (RecursorVal → Lean.Expr → E LBTerm) := stepOf% visitRec
def sConstructor : Step (Name → Array Lean.Expr → E LBTerm) := stepOf% visitConstructor
def sAppArgs : Step (LBTerm → Array Lean.Expr → E LBTerm) := stepOf% visitAppArgs
def sCases : Step (Lean.CasesInfo → Array Lean.Expr → E LBTerm) := stepOf% visitCases
def sCasesOn : Step (InductiveVal → AssocMap Name (Nat × Lean.Expr) → AssocMap Name (List (Option Lean.Expr)) → Option (Nat × Lean.Expr) → LBTerm →
    E LBTerm) := stepOf% visitCasesOn
def sAlt : Step (Nat → ConstructorArgMask → List (Option Lean.Expr) → Lean.Expr → E (List BinderName × LBTerm)) := stepOf% visitAlt
def sKername : Step (Name → E Kername) := stepOf% get_constant_kername
def sMutual : Step (Name → E Unit) := stepOf% visitMutual

variable (B : Backend PureM) (n : Nat)

theorem sExpr_eq (e) : sExpr B n (orig B n) e = @visitExpr PureM _ B (n + 1) e := (visitExpr.eq_def (n + 1) e).symm
theorem sLiteral_eq (e) : sLiteral B n (orig B n) e = @visitLiteral PureM _ B (n + 1) e := (visitLiteral.eq_def (n + 1) e).symm
theorem sLambda_eq (e) : sLambda B n (orig B n) e = @visitLambda PureM _ B (n + 1) e := (visitLambda.eq_def (n + 1) e).symm
theorem sLet_eq (e) : sLet B n (orig B n) e = @visitLet PureM _ B (n + 1) e := (visitLet.eq_def (n + 1) e).symm
theorem sProj_eq (s i e) : sProj B n (orig B n) s i e = @visitProj PureM _ B (n + 1) s i e := (visitProj.eq_def (n + 1) s i e).symm
theorem sApp_eq (e) : sApp B n (orig B n) e = @visitApp PureM _ B (n + 1) e := (visitApp.eq_def (n + 1) e).symm
theorem sConst_eq (e) : sConst B n (orig B n) e = @visitConst PureM _ B (n + 1) e := (visitConst.eq_def (n + 1) e).symm
theorem sConstApp_eq (e) : sConstApp B n (orig B n) e = @visitConstApp PureM _ B (n + 1) e := (visitConstApp.eq_def (n + 1) e).symm
theorem sRec_eq (r e) : sRec B n (orig B n) r e = @visitRec PureM _ B (n + 1) r e := (visitRec.eq_def (n + 1) r e).symm
theorem sConstructor_eq (c as) : sConstructor B n (orig B n) c as = @visitConstructor PureM _ B (n + 1) c as :=
  (visitConstructor.eq_def (n + 1) c as).symm
theorem sAppArgs_eq (f as) : sAppArgs B n (orig B n) f as = @visitAppArgs PureM _ B (n + 1) f as := (visitAppArgs.eq_def (n + 1) f as).symm
theorem sCases_eq (i as) : sCases B n (orig B n) i as = @visitCases PureM _ B (n + 1) i as := (visitCases.eq_def (n + 1) i as).symm
theorem sCasesOn_eq (i a x c d) : sCasesOn B n (orig B n) i a x c d = @visitCasesOn PureM _ B (n + 1) i a x c d :=
  (visitCasesOn.eq_def (n + 1) i a x c d).symm
theorem sAlt_eq (k m v e) : sAlt B n (orig B n) k m v e = @visitAlt PureM _ B (n + 1) k m v e := (visitAlt.eq_def (n + 1) k m v e).symm
theorem sKername_eq (c) : sKername B n (orig B n) c = @get_constant_kername PureM _ B (n + 1) c := (get_constant_kername.eq_def (n + 1) c).symm
theorem sMutual_eq (c) : sMutual B n (orig B n) c = @visitMutual PureM _ B (n + 1) c := (visitMutual.eq_def (n + 1) c).symm

/-! ## A row of `let`s -/

/-- `isErasableG` for a row of `let`s `e` with the terms `σ`. -/
def isErasableS (fc : Find) (fuel : Nat) (ls : List Local) (σ : List Closed) (e : Lean.Expr) : Except EraseError Bool := do
  let T ← inferTypeS fc fuel ls List.nil σ e
  if ← isArityG fc fuel ls T then return true
  match ← whnfG fc fuel ls (← inferTypeG fc fuel ls List.nil T) with
  | .sort u => return alwaysZero u
  | _ => return false

theorem isErasableS_eq (decls : List ConstantInfo) (fuel : Nat) (ls : List Local) (σ : List Closed) (x : Name) (t v b : Lean.Expr) (nd : Bool) :
    isErasableS (findConst decls) fuel ls σ (.letE x t v b nd) = isErasableG (findConst decls) fuel ls (mapB (gMany σ) (.letE x t v b nd) 0) := by
  have h : inferTypeS (findConst decls) fuel ls List.nil σ (.letE x t v b nd) =
      inferTypeG (findConst decls) fuel ls List.nil (mapB (gMany σ) (.letE x t v b nd) 0) := by
    rw [inferTypeS_eq ⟨decls⟩, inferType_eq ⟨decls⟩]
  unfold isErasableS isErasableG
  rw [h]
  rfl

/-- The answer of the oracle for a row of `let`s with the terms `σ`. -/
def erasableS (T : DTab) (_ : LocalContext) (ls : List Local) (σ : List Closed) (e : Lean.Expr) : PureM Bool := do
  ans (isErasableS (T.find (← read).decls) oracleFuel ls σ e)

theorem erasableS_eq (T : DTab) (lc : LocalContext) (ls : List Local) (σ : List Closed) (x : Name) (t v b : Lean.Expr) (nd : Bool) :
    erasableS T lc ls σ (.letE x t v b nd) = (backendT T).isErasable lc ls (mapB (gMany σ) (.letE x t v b nd) 0) := by
  have h : ∀ e, (backendT T).isErasable lc ls e = (do ans (isErasableG (T.find (← read).decls) oracleFuel ls e)) := fun _ => rfl
  rw [h]
  unfold erasableS
  simp only [T.find_eq, isErasableS_eq]

/-- `visitExpr` with the fuel `n + 1` on `e` with the terms `σ`. -/
def rowE (T : DTab) (n : Nat) (R : Rec) (σ : List Closed) (e : Lean.Expr) : E LBTerm :=
  match e with
  | .letE .. => do
    if (← erasableS T (← read).lctx (← read).locals σ e) then
      return .box
    R.rowL σ e
  | _ => sExpr (backendT T) n R (manyF σ e 0)

/-- `visitLet` with the fuel `n + 1` on `e` with the terms `σ`: the variable of the `let` is one more term. -/
def rowL (T : DTab) (n : Nat) (R : Rec) (σ : List Closed) (e : Lean.Expr) : E LBTerm :=
  match e with
  | .letE x t v b nd =>
    let v := manyF σ v 0
    @withLocalDef PureM _ (backendT T) _ x (manyF σ t 0) v nd fun y => do
      @mkLetIn PureM _ (backendT T) y (← R.expr v) (← R.rowE (⟨.fvar y, rfl⟩ :: σ) b)
  | _ => sLet (backendT T) n R (manyF σ e 0)

theorem rowE_eq (T : DTab) (σ : List Closed) (e : Lean.Expr) :
    rowE T n (orig (backendT T) n) σ e = @visitExpr PureM _ (backendT T) (n + 1) (mapB (gMany σ) e 0) := by
  rw [← sExpr_eq]
  cases e with
  | letE x t v b nd =>
    simp only [rowE, erasableS_eq]
    rfl
  | _ => simp only [rowE, manyF_eq]

theorem rowL_eq (T : DTab) (σ : List Closed) (e : Lean.Expr) :
    rowL T n (orig (backendT T) n) σ e = @visitLet PureM _ (backendT T) (n + 1) (mapB (gMany σ) e 0) := by
  rw [← sLet_eq]
  cases e with
  | letE x t v b nd =>
    simp only [rowL, manyF_eq, orig, ← many_cons]
    rfl
  | _ => simp only [rowL, manyF_eq]

/-! ## The traversal -/

/-- The functions of the traversal with the fuel `n`. A field takes the functions for the rest of the fuel only when it runs. -/
def knot (T : DTab) : Nat → Rec
  | 0 => orig (backendT T) 0
  | n + 1 =>
    { expr := fun e => rowE T n (knot T n) List.nil e
      literal := fun l => sLiteral (backendT T) n (knot T n) l
      lambda := fun e => sLambda (backendT T) n (knot T n) e
      letE := fun e => rowL T n (knot T n) List.nil e
      proj := fun s i e => sProj (backendT T) n (knot T n) s i e
      app := fun e => sApp (backendT T) n (knot T n) e
      const := fun e => sConst (backendT T) n (knot T n) e
      constApp := fun e => sConstApp (backendT T) n (knot T n) e
      recu := fun r e => sRec (backendT T) n (knot T n) r e
      constructor := fun c as => sConstructor (backendT T) n (knot T n) c as
      appArgs := fun f as => sAppArgs (backendT T) n (knot T n) f as
      cases := fun i as => sCases (backendT T) n (knot T n) i as
      branches := fun i a x c d => sCasesOn (backendT T) n (knot T n) i a x c d
      alt := fun k m v e => sAlt (backendT T) n (knot T n) k m v e
      kername := fun c => sKername (backendT T) n (knot T n) c
      mutu := fun c => sMutual (backendT T) n (knot T n) c
      rowE := fun σ e => rowE T n (knot T n) σ e
      rowL := fun σ e => rowL T n (knot T n) σ e }

/-- **The functions of `knot` are those of the eraser.** -/
theorem knot_eq (T : DTab) : ∀ n, knot T n = orig (backendT T) n
  | 0 => rfl
  | n + 1 => by
    rw [knot, knot_eq T n]
    simp only [rowE_eq, rowL_eq, many_nil, sLiteral_eq, sLambda_eq, sProj_eq, sApp_eq, sConst_eq, sConstApp_eq, sRec_eq, sConstructor_eq, sAppArgs_eq,
      sCases_eq, sCasesOn_eq, sAlt_eq, sKername_eq, sMutual_eq]
    rfl

/-- `erasePure` with `knot`. -/
def erasePureK (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) : Except EraseError (Program × List Kername) := do
  let T := DTab.of decls
  let ((t, s), _) ← ((knot T travFuel).expr e).runPure {} { «config» := cfg } ⟨T.l, view⟩ {}
  pure (.untyped s.gdecls (some t), s.inlinings)

@[csimp] theorem erasePure_csimp : @erasePure = @erasePureK := by
  rw [Oracle.erasePure_csimp]
  funext view cfg decls e
  unfold erasePureK
  simp only [knot_eq]
  rfl

/-- `erasePureD` with `knot`. -/
def erasePureDK (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) : Except EraseError (Program × List Kername) := do
  let T := DTab.of decls
  let run : E LBTerm := do
    @declareNatMachineDeps PureM _ (backendT T)
    (knot T travFuel).expr e
  let ((t, s), _) ← run.runPure {} { «config» := cfg } ⟨T.l, view⟩ {}
  pure (.untyped s.gdecls (some t), s.inlinings)

@[csimp] theorem erasePureD_csimp : @erasePureD = @erasePureDK := by
  rw [Oracle.erasePureD_csimp]
  funext view cfg decls e
  unfold erasePureDK
  simp only [knot_eq]
  rfl

end Middle.Inline.Hyd.Fast.Rows
