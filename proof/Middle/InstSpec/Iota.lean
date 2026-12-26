import Middle.InstSpec.Spec

/-!
# Generalised iota (Peregrine's `ELboxOpts`, `iota_opts`)

A port of the generalised iota of peregrine-tool `theories/erasure/ELboxOpts.v` (`iota_case` and its
helpers, the bottom-up `optimize iota_opts`, `lbox_opts_program iota_opts`) to `LBTerm`. The names
after `Reference:` are Peregrine's. Three rewrites of a case, by recursion on its scrutinee:

* `case (C a₁ … aₙ) of … | C x₁ … xₙ ⇒ b | …` to `let x₁ := a₁ in … let xₙ := aₙ in b`
  (`iotaConstr`, the parameters dropped);
* `case (let z := v in d) brs` to `let z := v in case d brs`;
* `case (case d of pᵢ ⇒ eᵢ) brs` to `case d of pᵢ ⇒ case eᵢ brs` when every `eᵢ` ends in a
  constructor (`endsInConstr`) and an outer branch reached by more than one leaf has size at most
  `iotaDupLimit` (`dupOk`).

Deviations: the constructor is the application `mkApps (.construct i c []) as` (D1;
a case of a block `construct i c (a :: as)`, which does not evaluate on the route, is left);
the arguments are bound by `bindLets` and the lets of atomic terms are left to the
shrinking, which the route runs after the λ□ passes (`letSubst`; Peregrine's `iota_lets`
substitutes them at once with `let_inline`, whose `atomic` includes constants, which on the
route are calls); the projection of a constructor application, of a let, of a case ending in
constructors gets the same three rewrites (`projCase`, D4: the route keeps `.proj`); the body of a
fixpoint is not treated apart (Peregrine's `optimize_fix_body` keeps the leading λ of a fixpoint
body for `fix_eta`, which `iota_opts` does not run: the rewrite of a λ is the identity here).
-/

open Lean EraseProof

namespace Middle.InstSpec

/-- The terms substituted by `letInline`: variables, `□`, constant constructors. Reference: `atomic`
without `tConst`. -/
def atomicT : LBTerm → Bool
  | .bvar _ | .box => true
  | .construct _ _ [] => true
  | _ => false

/-- `let z := a in b` to `b[a/z]` for atomic `a`. Reference: `let_inline`. -/
def letInline : LBTerm → LBTerm
  | .letIn na v b => if atomicT v then Middle.subst v 0 b else .letIn na v b
  | t => t

mutual
/-- Reference: `ml_size` (the number of applied arguments other than `□`, λs, cases, lets,
projections). -/
def mlSize : LBTerm → Nat
  | .app f .box => mlSize f
  | .app f a => 1 + mlSize f + mlSize a
  | .lambda _ b => 1 + mlSize b
  | .letIn _ v b => 1 + mlSize v + mlSize b
  | .construct _ _ as => mlSizeL as
  | .case _ d brs => 1 + mlSize d + mlSizeB brs
  | .proj _ c => 1 + mlSize c
  | .fix ds _ => mlSizeD ds
  | _ => 0
def mlSizeL : List LBTerm → Nat
  | [] => 0
  | a :: as => mlSize a + mlSizeL as
def mlSizeB : List (List BinderName × LBTerm) → Nat
  | [] => 0
  | (_, b) :: bs => mlSize b + mlSizeB bs
def mlSizeD : List (@FixDef LBTerm) → Nat
  | [] => 0
  | ⟨_, b, _⟩ :: ds => mlSize b + mlSizeD ds
end

/-- Reference: `lift_brs`. -/
def liftBrs (n : Nat) (brs : List (List BinderName × LBTerm)) : List (List BinderName × LBTerm) :=
  brs.map fun br => (br.1, lbLift n br.1.length br.2)

/-- `let x₁ := a₁ in … let xₙ := aₙ in b`, the `aᵢ` in the scope outside the lets, lifted from
`n`. Reference: `bind_lets`. -/
def bindLets : Nat → List BinderName → List LBTerm → LBTerm → LBTerm
  | _, _, [], b => b
  | n, nas, a :: args, b => .letIn (nas.headD .anon) (lbLift n 0 a) (bindLets (n + 1) nas.tail args b)

/-- `bindLets` with the atomic terms substituted. Reference: `iota_lets`. -/
def iotaLets : Nat → List BinderName → List LBTerm → LBTerm → LBTerm
  | _, _, [], b => b
  | n, nas, a :: args, b =>
    letInline (.letIn (nas.headD .anon) (lbLift n 0 a) (iotaLets (n + 1) nas.tail args b))

mutual
/-- A constructor (application), or a let or case all of whose leaves are. Reference:
`ends_in_constr` (D1: applications). -/
def endsInConstr : LBTerm → Bool
  | .construct .. => true
  | .app f _ => endsInConstrApp f
  | .letIn _ _ b => endsInConstr b
  | .case _ _ brs => endsInConstrB brs
  | _ => false
/-- The head of an application is a constructor without block arguments. -/
def endsInConstrApp : LBTerm → Bool
  | .construct _ _ [] => true
  | .app f _ => endsInConstrApp f
  | _ => false
def endsInConstrB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => endsInConstr b && endsInConstrB bs
end

mutual
/-- The constructors at the leaves of a term that `endsInConstr`. Reference: `constr_leaves`. -/
def constrLeaves : LBTerm → List Nat
  | .construct _ c _ => [c]
  | t@(.app ..) => match ctorSpine t with
    | some (_, c, _) => [c]
    | none => []
  | .letIn _ _ b => constrLeaves b
  | .case _ _ brs => constrLeavesB brs
  | _ => []
def constrLeavesB : List (List BinderName × LBTerm) → List Nat
  | [] => []
  | (_, b) :: bs => constrLeaves b ++ constrLeavesB bs
end

/-- Reference: `iota_dup_limit`. -/
def iotaDupLimit : Nat := 12

/-- Reference: `dup_ok`. -/
def dupOk (leaves : List Nat) : Nat → List (List BinderName × LBTerm) → Bool
  | _, [] => true
  | i, br :: brs => (decide (leaves.count i ≤ 1) || decide (mlSize br.2 ≤ iotaDupLimit)) &&
      dupOk leaves (i + 1) brs

/-- The case `t` of constructor `c` applied to `args` (parameters included). Reference:
`iota_constr`. -/
def iotaConstr (ci : InductiveId × Nat) (c : Nat) (args : List LBTerm)
    (brs : List (List BinderName × LBTerm)) (t : LBTerm) : LBTerm :=
  match brs[c]? with
  | some br => if args.length == ci.2 + br.1.length then
      bindLets 0 br.1.reverse (args.drop ci.2) br.2 else t
  | none => t

mutual
/-- Reference: `iota_case`. -/
def iotaCase (ci : InductiveId × Nat) (d : LBTerm) (brs : List (List BinderName × LBTerm)) :
    LBTerm :=
  match d with
  | .construct _ c [] => iotaConstr ci c [] brs (.case ci d brs)
  | .app f a => match ctorSpine (.app f a) with
    | some (_, c, args) => iotaConstr ci c args brs (.case ci d brs)
    | none => .case ci d brs
  | .letIn z v b => .letIn z v (iotaCase ci b (liftBrs 1 brs))
  | .case ci1 d1 brs1 =>
    if endsInConstr (.case ci1 d1 brs1) && dupOk (constrLeaves (.case ci1 d1 brs1)) 0 brs then
      .case ci1 d1 (iotaCaseB ci brs brs1)
    else .case ci d brs
  | _ => .case ci d brs
/-- The outer case pushed into each branch of the inner one. -/
def iotaCaseB (ci : InductiveId × Nat) (brs : List (List BinderName × LBTerm)) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, e) :: bs1 => (ns, iotaCase ci e (liftBrs ns.length brs)) :: iotaCaseB ci brs bs1
end

/-- The outer case moved into each branch of the inner one (one step, no further rewrite). -/
def pushCase (ci : InductiveId × Nat) (brs : List (List BinderName × LBTerm)) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, e) :: bs1 => (ns, .case ci e (liftBrs ns.length brs)) :: pushCase ci brs bs1

/-- The projection moved into each branch of a case. -/
def pushProj (p : ProjectionInfo) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, e) :: bs1 => (ns, .proj p e) :: pushProj p bs1

/-- The names of the fields bound by the projection rewrite. -/
def fieldNames (n : Nat) : List BinderName := List.replicate n .anon

mutual
/-- The three rewrites for a projection (D4): of a constructor application (its fields bound by
lets, the projected one returned), of a let, of a case ending in constructors. -/
def projCase (p : ProjectionInfo) (d : LBTerm) : LBTerm :=
  match d with
  | .app f a => match ctorSpine (.app f a) with
    | some (_, 0, args) =>
      let fs := args.drop p.paramCount
      if p.fieldIdx < fs.length then
        bindLets 0 (fieldNames fs.length) fs (.bvar (fs.length - 1 - p.fieldIdx))
      else .proj p d
    | _ => .proj p d
  | .letIn z v b => .letIn z v (projCase p b)
  | .case ci1 d1 brs1 =>
    if endsInConstr (.case ci1 d1 brs1) then .case ci1 d1 (projCaseB p brs1) else .proj p d
  | _ => .proj p d
def projCaseB (p : ProjectionInfo) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, e) :: bs1 => (ns, projCase p e) :: projCaseB p bs1
end

mutual
/-- Bottom-up: subterms first, then the node. Reference: `optimize iota_opts`. -/
def iotaOpt : LBTerm → LBTerm
  | .case ci d brs => iotaCase ci (iotaOpt d) (iotaOptB brs)
  | .proj p d => projCase p (iotaOpt d)
  | .lambda na b => .lambda na (iotaOpt b)
  | .letIn na v b => .letIn na (iotaOpt v) (iotaOpt b)
  | .app f a => .app (iotaOpt f) (iotaOpt a)
  | .construct i c as => .construct i c (iotaOptL as)
  | .fix ds i => .fix (iotaOptD ds) i
  | t => t
def iotaOptL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => iotaOpt a :: iotaOptL as
def iotaOptB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, iotaOpt b) :: iotaOptB bs
def iotaOptD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, iotaOpt b, r⟩ :: iotaOptD ds
end

/-- **Generalised iota on programs.** Reference: `lbox_opts_program iota_opts`. -/
def iotaProgram (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (p.1.map fun (kn, d) => (kn, match d with
    | .constantDecl cb => .constantDecl ⟨cb.cst_body.map iotaOpt⟩
    | d => d), iotaOpt p.2)

end Middle.InstSpec
