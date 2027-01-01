import NaturalModel.Er.Gen.LevelInst
import NaturalModel.Er.Gen.SrcModel

/-!
# The constants in the positions that the eraser keeps

`visit` goes through a term as the traversal of the eraser does (`visitExpr`). It has no list of constructs that it refuses, unlike
`srcOK`. For each node that the eraser keeps it gives a record (`Nd`): the constants that the node names, its form, and the levels of the
types of the node and of all kept nodes around it. These levels are over the parameters of the declaration, so one walk answers the
questions at every pattern of zero levels:

* `keptOccs`: the constants that the emitted body names (the eraser emits one body for all patterns);
* `badAt p`: the nodes that are proofs at the pattern `p` and are no variable, λ, constructor or `let`: rule 2.3 fails there;
* `occsAt p`: the constants of the body that would be emitted at the pattern `p`, where these proofs are `□`.

The walk asks an oracle (`Orc`) for types. `Orc.pure` is the oracle of the eraser. `Orc.kernel` asks the kernel of Lean and is faster;
the survey uses it.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Lvl

open Lean Erasure

/-! ## The oracle -/

structure Orc where
  find : Name → Option ConstantInfo
  cases : Name → Option CasesInfo
  /-- The type of a term. -/
  type : List Local → Expr → Option Expr
  whnf : List Local → Expr → Option Expr
  inst : Expr → Expr → Expr

namespace Orc

variable (o : Orc)

def fv (k : Nat) : FVarId := ⟨.num `_lvl k⟩

/-- The type is an arity; `n` bounds the number of its arguments. -/
def isArity : Nat → List Local → Nat → Expr → Option Bool
  | 0, _, _, _ => none
  | n + 1, ls, k, T => do
    match ← o.whnf ls T with
    | .sort _ => some true
    | .forallE x A B _ => isArity n (⟨fv k, x, A, none⟩ :: ls) (k + 1) (o.inst B (.fvar (fv k)))
    | _ => some false

/-- The level of the type of a term. -/
def level (ls : List Local) (e : Expr) : Option Level := do
  match ← o.whnf ls (← o.type ls (← o.type ls e)) with
  | .sort u => some u
  | _ => none

/-- The eraser erases the term (`Pure.isErasable`). -/
def erased (ls : List Local) (k : Nat) (e : Expr) : Option Bool :=
  match (spine e).1 with
  | .const c _ => match o.find c with
    | some (.thmInfo _) => some true
    | _ => go
  | _ => go
where go : Option Bool := do
  if ← o.isArity 1000 ls k (← o.type ls e) then return true
  return Pure.alwaysZero (← o.level ls e)

/-- The oracle of the eraser. -/
def pure (decls : List ConstantInfo) : Orc where
  find := findConst decls
  cases := casesInfo? decls
  type ls e := (Pure.inferType ⟨decls⟩ oracleFuel ls .nil e).toOption
  whnf ls e := (Pure.whnf ⟨decls⟩ oracleFuel ls e).toOption
  inst b a := b.instantiate1' a

def lctxOf (ls : List Local) : LocalContext := ls.foldr (fun l c => match l.value? with
  | some v => c.mkLetDecl l.fvarId l.userName l.type v
  | none => c.mkLocalDecl l.fvarId l.userName l.type) {}

/-- The kernel of Lean as the oracle, over an environment. -/
def kernel (env : Environment) : Orc where
  find := env.find?
  cases c := match env.find? c with
    | some ci => match recognizeCasesOn (EnvView.ofEnvironment env) ci with
      | some (I, R, ctors) =>
        casesInfo? (ci :: .inductInfo I :: .recInfo R :: ctors ++ R.all.flatMap (viewFind (EnvView.ofEnvironment env))) c
      | none => none
    | none => none
  type ls e := (Kernel.check env (lctxOf ls) e).toOption
  whnf ls e := (Kernel.whnf env (lctxOf ls) e).toOption
  inst b a := b.instantiate1 a

end Orc

/-! ## The walk -/

/-- The form of a kept node. -/
inductive Kind where
  | var | lam | ctor | letE
  /-- A call, a match, a recursor, a projection. -/
  | other
  /-- The oracle has no answer. -/
  | fail
  deriving DecidableEq, Repr, Inhabited

/-- A node that the eraser keeps. -/
structure Nd where
  /-- The levels of the types of the node and of the kept nodes around it, the node first. -/
  lvls : List Level
  kind : Kind
  /-- The constants that the emitted node names, and the inductive types that it declares. -/
  occs : List Occ
  /-- The head, as information. -/
  head : Name
  deriving Inhabited

section walk

variable (o : Orc)

/-- The inductive type of a term with its levels. -/
def indOf (ls : List Local) (e : Expr) : Option Occ := do
  match (spine (← o.whnf ls (← o.type ls e))).1 with
  | .const T us => some (T, us)
  | _ => none

/-- The levels of the inductive type in the levels of its `casesOn` or recursor: these have one more for the motive, if the type
eliminates into data. -/
def indLevels (T : Name) (us : List Level) : List Level := match o.find T with
  | some ci => us.drop (us.length - ci.levelParams.length)
  | none => us

abbrev W : Type := Bool → List Level → List Local → Nat → Expr → List Nd

variable (rec : W)

def failAt (en : List Level) (e : Expr) : List Nd := ⟨en, .fail, .nil, match (spine e).1 with | .const c _ => c | _ => .anonymous⟩ :: .nil

/-- An alternative with `n` fields: the eraser goes to the body below them. -/
def altV : Nat → List Level → List Local → Nat → Expr → List Nd
  | 0, en, ls, k, e => rec true en ls k e
  | n + 1, en, ls, k, .lam x A b _ => altV n en (⟨Orc.fv k, x, A, none⟩ :: ls) (k + 1) (o.inst b (.fvar (Orc.fv k)))
  | n + 1, en, ls, k, .mdata _ e => altV (n + 1) en ls k e
  | n + 1, en, ls, k, e => match (o.type ls e).bind (o.whnf ls) with
    | some (.forallE x A _ _) => altV n en (⟨Orc.fv k, x, A, none⟩ :: ls) (k + 1) (.app e (.fvar (Orc.fv k)))
    | _ => failAt en e

def argsV (en : List Level) (ls : List Local) (k : Nat) (as : List Expr) : List Nd := as.flatMap (rec true en ls k)

/-- A spine with a constant as head and `n` arguments at least; with fewer it is expanded by `η`. -/
def withArity (n : Nat) (en : List Level) (ls : List Local) (k : Nat) (e : Expr) (as : List Expr) (body : Unit → List Nd) : List Nd :=
  if as.length < n then
    match (o.type ls e).bind (o.whnf ls) with
    | some (.forallE x A _ _) =>
      ⟨en, .lam, .nil, .anonymous⟩ :: rec false en (⟨Orc.fv k, x, A, none⟩ :: ls) (k + 1) (.app e (.fvar (Orc.fv k)))
    | _ => failAt en e
  else body ()

/-- A match (`visitCases`). -/
def casesV (ci : CasesInfo) (us : List Level) (en : List Level) (ls : List Local) (k : Nat) (e : Expr) (as : List Expr) : List Nd :=
  match o.find ci.declName, o.find ci.indName, as[ci.discrPos]? with
  | some (.defnInfo cd), some (.inductInfo iv), some m =>
    if cd.levelParams.length == iv.levelParams.length then .nil else
    let alts := (as.drop ci.altsRange.lower).take (ci.altsRange.upper - ci.altsRange.lower)
    let nd : Nd := ⟨en, .other, (iv.name, indLevels o iv.name us) :: .nil, ci.declName⟩
    let extra := argsV rec en ls k (as.drop ci.arity)
    match o.level ls m with
    | some u =>
      if !u.isNeverZero && iv.ctors.length == 1 then nd :: argsV rec en ls k alts ++ extra else
      nd :: rec true en ls k m ++ ((alts.zip (ci.altNumParams.toList)).flatMap fun p =>
        altV o rec (match p.2 with | .ctor _ n => n | .default n => n) en ls k p.1) ++ extra
    | none => failAt en e
  | _, _, _ => failAt en e

/-- A spine with a constant as head (`visitConstApp`). -/
def constV (c : Name) (us : List Level) (en : List Level) (ls : List Local) (k : Nat) (e : Expr) (as : List Expr) : List Nd :=
  match o.cases c with
  | some ci => withArity o rec ci.arity en ls k e as fun _ => casesV o rec ci us en ls k e as
  | none => match o.find c with
    | some (.ctorInfo cv) => withArity o rec (cv.numParams + cv.numFields) en ls k e as fun _ =>
      ⟨en, .ctor, (cv.induct, us) :: .nil, c⟩ :: argsV rec en ls k as
    | some (.quotInfo q) => match q.kind with
      | .ctor => withArity o rec 3 en ls k e as fun _ => argsV rec en ls k (as.drop 2)
      | .lift => withArity o rec 6 en ls k e as fun _ =>
        ⟨en, .other, .nil, c⟩ :: argsV rec en ls k ((as.drop 3).take 1 ++ as.drop 5)
      | _ => failAt en e
    | some (.recInfo r) => withArity o rec (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) en ls k e as fun _ =>
      ⟨en, .other, r.all.map fun T => (T, indLevels o T us), c⟩ :: argsV rec en ls k (as.drop (r.numParams + r.numMotives))
    | some _ => ⟨en, .other, (c, us) :: .nil, c⟩ :: argsV rec en ls k as
    | none => failAt en e

/-- One node. `chk`: the eraser asks whether the term is erased; it does not ask for a spine with the arguments that it adds. -/
def visitStep : W := fun chk en ls k e =>
  match if chk then o.erased ls k e else some false with
  | none => failAt en e
  | some true => .nil
  | some false => match e with
    | .mdata _ e => rec true en ls k e
    | _ => match o.level ls e with
      | none => failAt en e
      | some u =>
        -- the added arguments give no new node
        let en := if chk then u :: en else en
        match e with
        | .fvar _ => ⟨en, .var, .nil, .anonymous⟩ :: .nil
        | .lam x A b _ => ⟨en, .lam, .nil, .anonymous⟩ ::
            rec true en (⟨Orc.fv k, x, A, none⟩ :: ls) (k + 1) (o.inst b (.fvar (Orc.fv k)))
        | .letE x T v b _ => ⟨en, .letE, .nil, .anonymous⟩ :: rec true en ls k v ++
            rec true en (⟨Orc.fv k, x, T, some v⟩ :: ls) (k + 1) (o.inst b (.fvar (Orc.fv k)))
        | .lit l => ⟨en, .ctor, (match l with | .natVal _ => ``Nat | .strVal _ => ``String, .nil) :: .nil, .anonymous⟩ :: .nil
        | .proj S _ s => match indOf o ls s with
          | some T => ⟨en, .other, T :: .nil, S⟩ :: rec true en ls k s
          | none => failAt en e
        | .const c us => constV o rec c us en ls k e .nil
        | .app _ _ => match spine e with
          | (.const c us, as) => constV o rec c us en ls k e as
          | (f, as) => ⟨en, .other, .nil, .anonymous⟩ :: rec true en ls k f ++ argsV rec en ls k as
        | .bvar _ | .mvar _ | .sort _ | .forallE .. | .mdata .. => failAt en e

end walk

/-- **The nodes of a term that the eraser keeps.** The fuel bounds the depth of the term, as in the traversal. -/
def visit (o : Orc) : Nat → W
  | 0 => fun _ en _ _ e => failAt en e
  | fuel + 1 => visitStep o (visit o fuel)

/-- The kept nodes of a closed term. -/
def nodes (o : Orc) (e : Expr) : List Nd := visit o travFuel true .nil .nil 0 e

/-! ## What the nodes say -/

/-- The constants of the emitted body. -/
def keptOccs (ns : List Nd) : List Occ := ns.flatMap (·.occs)

/-- The levels of the types of the kept nodes are zero at the pattern `p`. -/
def Nd.proofAt (lps : List Name) (p : List Bool) (n : Nd) : Bool := match n.lvls with
  | u :: _ => zAt lps p u
  | .nil => false

/-- **The nodes where rule 2.3 fails at the pattern `p`**: a proof that is no variable, λ, constructor or `let`. -/
def badAt (lps : List Name) (p : List Bool) (ns : List Nd) : List Nd :=
  ns.filter fun n => n.kind matches .other && n.proofAt lps p

/-- The constants that remain if the proofs at the pattern `p` are erased. -/
def occsAt (lps : List Name) (p : List Bool) (ns : List Nd) : List Occ :=
  (ns.filter fun n => n.lvls.all fun u => !zAt lps p u).flatMap (·.occs)

/-- The pattern of zero levels of an instance. -/
def patOf (ns : List Nat) : List Bool := ns.map (· == 0)

/-- The level has only the parameters `lps`, and no metavariable. -/
def lvOK (lps : List Name) : Level → Bool
  | .zero => true
  | .succ l => lvOK lps l
  | .max a b | .imax a b => lvOK lps a && lvOK lps b
  | .param n => lps.contains n
  | .mvar _ => false

theorem zAt_param (n : Name) : ∀ {lps : List Name} {ns : List Nat}, ns.length = lps.length → n ∈ lps →
    zAt lps (patOf ns) (.param n) = decide (evalL lps ns (.param n) = 0)
  | p :: ps, k :: ns, hl, hn => by
    have ih := zAt_param n (lps := ps) (ns := ns) (Nat.succ.inj hl)
    simp only [zAt, evalL, patOf, List.finIdxOf?_cons, List.zip_cons_cons, List.find?_cons, List.map_cons] at ih ⊢
    by_cases h : p = n
    · subst h
      simp [beq_eq_decide]
    · have hn : n ∈ ps := (List.mem_cons.1 hn).resolve_left fun h' => h h'.symm
      have ih := ih hn
      have hb : (p == n) = false := beq_eq_false_iff_ne.2 h
      simp only [hb, Bool.false_eq_true, ite_false]
      refine Eq.trans ?_ ih
      cases ps.finIdxOf? n <;> simp

/-- **The value of a level is zero exactly if it is zero at the pattern of the values.** -/
theorem zAt_patOf {lps : List Name} {ns : List Nat} (hl : ns.length = lps.length) (u : Level) (hu : lvOK lps u = true) :
    zAt lps (patOf ns) u = decide (evalL lps ns u = 0) := by
  induction u with
  | zero => simp [zAt, evalL]
  | succ l _ => simp [zAt, evalL]
  | max a b iha ihb =>
    simp only [lvOK, Bool.and_eq_true] at hu
    simp only [zAt, evalL, iha hu.1, ihb hu.2, Nat.max_eq_zero_iff, Bool.decide_and]
  | imax a b _ ihb =>
    simp only [lvOK, Bool.and_eq_true] at hu
    simp only [zAt, evalL, ihb hu.2]
    by_cases h : evalL lps ns b = 0
    · simp [h]
    · simp only [h, ite_false, decide_false]
      exact (decide_eq_false (by omega)).symm
  | param n => exact zAt_param n hl (by simpa [lvOK] using hu)
  | mvar _ => simp [lvOK] at hu

/-! ## The declarations -/

/-- The term through which the eraser reads a declaration at the settings `cfg`, or none if it emits an axiom. A `partial` definition is
read through its companion, as the code generator does. -/
def keptBody (view : EnvView) (cfg : ErasureConfig) (ci : ConstantInfo) : Option Expr :=
  if axiomatized view cfg ci then none else match ci with
  | .defnInfo d => some (valOf view cfg d)
  | .opaqueInfo d => match view.find? (Compiler.mkUnsafeRecName d.name) with
    | some (.defnInfo u) => some (inlineMacros view macroInlineFuel (renameUnsafeRec u.value))
    | _ => some d.value
  | _ => none

/-- What a declaration mentions in its emitted body. -/
def mentionKept (view : EnvView) (cfg : ErasureConfig) (o : Orc) (ci : ConstantInfo) : Mention :=
  ⟨ci.levelParams, match keptBody view cfg ci with
    | some b => keptOccs (nodes o b)
    | none => .nil⟩

def progKept (view : EnvView) (cfg : ErasureConfig) (o : Orc) (Q : List (List ConstantInfo)) : Prog :=
  Q.map (·.map fun ci => (ci.name, mentionKept view cfg o ci))

/-- **The instances in kept positions**: what the eraser compiles for the closed term `e`. -/
def instancesKept (view : EnvView) (cfg : ErasureConfig) (o : Orc) (Q : List (List ConstantInfo)) (e : Expr) : Insts :=
  (progKept view cfg o Q).run ((keptOccs (nodes o e)).map (Occ.at .nil .nil))

/-- **The result is closed**: with a declaration at the levels `us` it has every constant of the emitted body, with the instantiated
levels. -/
theorem instancesKept_closed {view : EnvView} {cfg : ErasureConfig} {o : Orc} {pos : Name → Option Nat} {Q : List (List ConstantInfo)}
    {e : Expr} (h : orderedB pos (progKept view cfg o Q) = true) {b : List ConstantInfo} (hb : b ∈ Q) {ci : ConstantInfo} (hci : ci ∈ b)
    {us : List Level} (hl : us.length = ci.levelParams.length) (hin : In (ci.name, us.map valL) (instancesKept view cfg o Q e))
    {t : Expr} (ht : keptBody view cfg ci = some t) : ∀ x ∈ keptOccs (nodes o t),
      In (Occ.at .nil .nil (x.inst ci.levelParams us)) (instancesKept view cfg o Q e) := by
  intro x hx
  refine (run_closed h (b := b.map fun ci => (ci.name, mentionKept view cfg o ci)) (List.mem_map.2 ⟨b, hb, rfl⟩)
    (c := (ci.name, mentionKept view cfg o ci)) (List.mem_map.2 ⟨ci, hci, rfl⟩) hl hin).2 x ?_
  show x ∈ (mentionKept view cfg o ci).occs
  unfold mentionKept
  rw [ht]
  exact hx

end NaturalModel.E4.Gen.Lvl
