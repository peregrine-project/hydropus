import LcnfProof.Keq.NatAdd
import LcnfProof.Keq.OfNatLit
import Middle.LcnfInit.RootNatOp
import LcnfProof.Total.KDecls
import Front.Lcnf.CheckSweep
import Front.Lcnf.CheckFront

/-!
# `Nat.sub` on numerals in the kernel semantics (`OpSem`)

`Nat.sub` has the shape of `Nat.add` (`LcnfProof/Keq/NatAdd.lean`): `SrcEval`
evaluates it through its compiled pre-definition `Nat.sub._unsafe_rec` (`deltaRec`),
`fun x y => Nat.mul.match_1 (fun _ _ => Nat) x y (fun a => a) (fun a b => Nat.pred (Nat.sub a b))`,
whose matcher is a `Nat.casesOn` on `y`. The successor alternative applies `Nat.pred`, whose
kernel definition is the matcher `Nat.pow.match_1` over `Nat.casesOn` with the zero alternative
`fun _ : Unit => OfNat.ofNat Nat 0 (instOfNatNat 0)` at `Unit.unit` (evaluated by
`srcEval_ofNat`) and the successor alternative `fun a => a` (`natPred_numeral`). On numerals every
value of `Nat.sub a b` is the numeral of `numVal a - numVal b` (`natSub_numeral`), by induction on
`numVal b`; on any arguments whose values are numerals this is `OpSem σ C Nat.sub (· - ·)`
(`opSem_sub_of_env`). The facts about the environment are `NatSubEnv`, decided by `natSubEnvB`
(`natSubEnv_of_B`); the witness `natSubEnvB_wit` evaluates the decision on the census's source
environment of a function that subtracts (`recPreOf`: the pre-definitions are used).

This is `OpSem` in the environments with pre-definitions (the census's `recPreOf`), the semantic
premise that a rule for `-` at the base stage needs, as `addSem_of_env` is for `+`. It does not
discharge the premise `OpSem` of `RootNatOp.lrel_natSub` and `hsub_opSem`: those also take
`σ.unfold? Nat.sub` (δ, no pre-definition; `hOpEnvB` checks it), which fails exactly when
`NatSubEnv.sub` holds (`EvalEnv.unfold?` is `none` for a declaration with a pre-definition). In
an environment without the pre-definition `Nat.sub` unfolds to its `Nat.brecOn` definition, the
case of `natAddK_numeral` for `+`: `RootNatSubB.lean` (`opSem_sub_of_brec`,
`lrel_natSub_of_brec`, `hsub_of_brec`), which uses `natPred_beta` of this file.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace Middle.LcnfInit.RootNatSub

open LcnfProof LcnfProof.Keq LcnfProof.Keq.NatAdd

/-- The pre-definition of `Nat.sub` (`Nat.sub._unsafe_rec`, renamed; Lean v4.36, printed from the
environment). -/
def preNS : Expr :=
Lean.Expr.lam
  (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 462884191) "_hygCtx") "_hyg") 13)
  (Lean.Expr.const `Nat [])
  (Lean.Expr.lam
    (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 462884191) "_hygCtx") "_hyg") 14)
    (Lean.Expr.const `Nat [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.const `Nat.mul.match_1 [Lean.Level.succ (Lean.Level.zero)])
              (Lean.Expr.lam
                (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 462884191) "_hygCtx") 13) "Init") "Prelude") 462884191) "_hygCtx") "_hyg") 32)
                (Lean.Expr.const `Nat [])
                (Lean.Expr.lam
                  (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 462884191) "_hygCtx") 14) "Init") "Prelude") 462884191) "_hygCtx") "_hyg") 35)
                  (Lean.Expr.const `Nat [])
                  (Lean.Expr.const `Nat [])
                  (Lean.BinderInfo.default))
                (Lean.BinderInfo.default)))
            (Lean.Expr.bvar 1))
          (Lean.Expr.bvar 0))
        (Lean.Expr.lam `a (Lean.Expr.const `Nat []) (Lean.Expr.bvar 0) (Lean.BinderInfo.default)))
      (Lean.Expr.lam
        `a
        (Lean.Expr.const `Nat [])
        (Lean.Expr.lam
          `b
          (Lean.Expr.const `Nat [])
          (Lean.Expr.app
            (Lean.Expr.const `Nat.pred [])
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `Nat.sub []) (Lean.Expr.bvar 1))
              (Lean.Expr.bvar 0)))
          (Lean.BinderInfo.default))
        (Lean.BinderInfo.default)))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)


/-- The value of `Nat.mul.match_1` (the matcher of `Nat.sub`; Lean v4.36, printed from the
environment, level parameter `u_1`). -/
def matchMRaw : Expr :=
Lean.Expr.lam
  `motive
  (Lean.Expr.forallE
    (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") 13) "Init") "Prelude") 2075127268) "_hygCtx") "_hyg") 32)
    (Lean.Expr.const `Nat [])
    (Lean.Expr.forallE
      (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") 14) "Init") "Prelude") 2075127268) "_hygCtx") "_hyg") 35)
      (Lean.Expr.const `Nat [])
      (Lean.Expr.sort (Lean.Level.param `u_1))
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default))
  (Lean.Expr.lam
    (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") 13) "Init") "Prelude") 2075127268) "_hygCtx") "_hyg") 32)
    (Lean.Expr.const `Nat [])
    (Lean.Expr.lam
      (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") 14) "Init") "Prelude") 2075127268) "_hygCtx") "_hyg") 35)
      (Lean.Expr.const `Nat [])
      (Lean.Expr.lam
        `h_1
        (Lean.Expr.forallE
          (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 41)
          (Lean.Expr.const `Nat [])
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero])
                  (Lean.Expr.const `Nat []))
                (Lean.Expr.lit (Lean.Literal.natVal 0)))
              (Lean.Expr.app
                (Lean.Expr.const `instOfNatNat [])
                (Lean.Expr.lit (Lean.Literal.natVal 0)))))
          (Lean.BinderInfo.default))
        (Lean.Expr.lam
          `h_2
          (Lean.Expr.forallE
            `a
            (Lean.Expr.const `Nat [])
            (Lean.Expr.forallE
              `b
              (Lean.Expr.const `Nat [])
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.bvar 5) (Lean.Expr.bvar 1))
                (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
              (Lean.BinderInfo.default))
            (Lean.BinderInfo.default))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.const `Nat.casesOn [Lean.Level.param `u_1])
                  (Lean.Expr.lam
                    `x
                    (Lean.Expr.const `Nat [])
                    (Lean.Expr.app
                      (Lean.Expr.app (Lean.Expr.bvar 5) (Lean.Expr.bvar 4))
                      (Lean.Expr.bvar 0))
                    (Lean.BinderInfo.default)))
                (Lean.Expr.bvar 2))
              (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 3)))
            (Lean.Expr.lam
              (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 60)
              (Lean.Expr.const `Nat [])
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 4))
                (Lean.Expr.bvar 0))
              (Lean.BinderInfo.default)))
          (Lean.BinderInfo.default))
        (Lean.BinderInfo.default))
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)


/-- The value of `Nat.pred` (Lean v4.36, printed from the environment). -/
def predRaw : Expr :=
Lean.Expr.lam
  (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 4130297703) "_hygCtx") "_hyg") 8)
  (Lean.Expr.const `Nat [])
  (Lean.Expr.app
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.const `Nat.pow.match_1 [Lean.Level.succ (Lean.Level.zero)])
          (Lean.Expr.lam
            (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 4130297703) "_hygCtx") 8) "Init") "Prelude") 4130297703) "_hygCtx") "_hyg") 19)
            (Lean.Expr.const `Nat [])
            (Lean.Expr.const `Nat [])
            (Lean.BinderInfo.default)))
        (Lean.Expr.bvar 0))
      (Lean.Expr.lam
        `_
        (Lean.Expr.const `Unit [])
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero])
              (Lean.Expr.const `Nat []))
            (Lean.Expr.lit (Lean.Literal.natVal 0)))
          (Lean.Expr.app
            (Lean.Expr.const `instOfNatNat [])
            (Lean.Expr.lit (Lean.Literal.natVal 0))))
        (Lean.BinderInfo.default)))
    (Lean.Expr.lam `a (Lean.Expr.const `Nat []) (Lean.Expr.bvar 0) (Lean.BinderInfo.default)))
  (Lean.BinderInfo.default)


/-- The value of `Nat.pow.match_1` (the matcher of `Nat.pred`; Lean v4.36, printed from the
environment, level parameter `u_1`). -/
def matchPRaw : Expr :=
Lean.Expr.lam
  `motive
  (Lean.Expr.forallE
    (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 427477602) "_hygCtx") 10) "Init") "Prelude") 427477602) "_hygCtx") "_hyg") 21)
    (Lean.Expr.const `Nat [])
    (Lean.Expr.sort (Lean.Level.param `u_1))
    (Lean.BinderInfo.default))
  (Lean.Expr.lam
    (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 427477602) "_hygCtx") 10) "Init") "Prelude") 427477602) "_hygCtx") "_hyg") 21)
    (Lean.Expr.const `Nat [])
    (Lean.Expr.lam
      `h_1
      (Lean.Expr.forallE
        `_
        (Lean.Expr.const `Unit [])
        (Lean.Expr.app
          (Lean.Expr.bvar 2)
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero])
                (Lean.Expr.const `Nat []))
              (Lean.Expr.lit (Lean.Literal.natVal 0)))
            (Lean.Expr.app
              (Lean.Expr.const `instOfNatNat [])
              (Lean.Expr.lit (Lean.Literal.natVal 0)))))
        (Lean.BinderInfo.default))
      (Lean.Expr.lam
        `h_2
        (Lean.Expr.forallE
          `n
          (Lean.Expr.const `Nat [])
          (Lean.Expr.app
            (Lean.Expr.bvar 3)
            (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
          (Lean.BinderInfo.default))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.const `Nat.casesOn [Lean.Level.param `u_1])
                (Lean.Expr.lam
                  `x
                  (Lean.Expr.const `Nat [])
                  (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.bvar 0))
                  (Lean.BinderInfo.default)))
              (Lean.Expr.bvar 2))
            (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Unit.unit [])))
          (Lean.Expr.lam
            (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@».Init.Prelude 427477602) "_hygCtx") "_hyg") 38)
            (Lean.Expr.const `Nat [])
            (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 0))
            (Lean.BinderInfo.default)))
        (Lean.BinderInfo.default))
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)

/-- The matcher's unfolding at level `1`. -/
def matchNM : Expr := Pure.instLevels [`u_1] [l1] matchMRaw

/-- The unfolding of `Nat.pred`'s matcher at level `1`. -/
def matchPN : Expr := Pure.instLevels [`u_1] [l1] matchPRaw

/-! ## The terms at variables -/

def E0 : Expr := betaN preNS [.fvar pA, .fvar pB]
def argsM : List Expr :=
  match E0 with | .app (.app (.app (.app (.app _ a) b) c) d) e => [a, b, c, d, e] | _ => []
theorem E0_eq : E0 = mkAppN (.const `Nat.mul.match_1 [l1]) argsM.toArray := rfl

def E1 : Expr := betaN matchNM argsM
def asN : List Expr :=
  match E1 with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E1_eq : E1 = mkAppN (.const ``Nat.casesOn [l1]) asN.toArray := rfl

def h1 : Expr := match argsM with | [_, _, _, h, _] => h | _ => default
def h2 : Expr := match argsM with | [_, _, _, _, h] => h | _ => default
def minor0 : Expr := .app h1 (.fvar pA)
def minor1 : Expr := match asN with | [_, _, _, m] => m | _ => default
theorem asN_major : asN[1]? = some (.fvar pB) := rfl
theorem asN_zero : asN[1 + 1]? = some minor0 := rfl
theorem asN_succ : asN[1 + 2]? = some minor1 := rfl
theorem minor0_beta : betaN h1 [.fvar pA] = .fvar pA := rfl
theorem minor1_beta : betaN minor1 [.fvar pX] = mkAppN h2 [.fvar pA, .fvar pX].toArray := rfl

/-- The recursive call on the field. -/
def callR : Expr := mkAppN (.const ``Nat.sub []) [.fvar pA, .fvar pX].toArray
theorem E2_eq : betaN h2 [.fvar pA, .fvar pX] = .app (.const ``Nat.pred []) callR := rfl

theorem inst_preNS : Pure.instLevels [] [] preNS = preNS := rfl

theorem term_facts : (lamArity preNS == 2 && lamArity matchNM == 5 && argsM.length == 5 &&
    asN.length == 4 && lamArity minor1 == 1 && lamArity h1 == 1 && lamArity h2 == 2 &&
    argsM.all fixedShapeB) = true := by
  decide +kernel

theorem minor1_noX : fvOcc pX minor1 = false := by decide +kernel

/-- The variable of `Nat.pred`'s argument. -/
def pW : FVarId := ⟨`natSub.w⟩

def P0 : Expr := betaN predRaw [.fvar pW]
def argsP : List Expr :=
  match P0 with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem P0_eq : P0 = mkAppN (.const `Nat.pow.match_1 [l1]) argsP.toArray := rfl

def P1 : Expr := betaN matchPN argsP
def asP : List Expr :=
  match P1 with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem P1_eq : P1 = mkAppN (.const ``Nat.casesOn [l1]) asP.toArray := rfl

/-- The zero alternative of `Nat.pred`: `(fun _ : Unit => 0) Unit.unit`. -/
def zP : Expr := match asP with | [_, _, z, _] => z | _ => default
/-- The successor alternative of `Nat.pred`: `fun n => (fun a => a) n`. -/
def sP : Expr := match asP with | [_, _, _, s] => s | _ => default
theorem asP_major : asP[1]? = some (.fvar pW) := rfl
theorem asP_zero : asP[1 + 1]? = some zP := rfl
theorem asP_succ : asP[1 + 2]? = some sP := rfl
theorem zP_eq : ∃ n bi, zP = .app (.lam n (.const ``Unit []) (ofNatTerm 0) bi) (.const ``Unit.unit []) :=
  ⟨_, _, rfl⟩
theorem sP_eq : ∃ n n' A A' bi bi', sP = .lam n A (.app (.lam n' A' (.bvar 0) bi') (.bvar 0)) bi :=
  ⟨_, _, _, _, _, _, rfl⟩

theorem pred_facts : (lamArity predRaw == 1 && lamArity matchPN == 4 && argsP.length == 4 &&
    asP.length == 4 && argsP.all fixedShapeB) = true := by
  decide +kernel

theorem zP_closed : ∀ q, fvOcc q zP = false := fun _ => rfl
theorem sP_closed : ∀ q, fvOcc q sP = false := fun _ => rfl

/-! ## The environment -/

/-- The facts about the environment. -/
structure NatSubEnv (σ : EvalEnv) : Prop where
  sub : ∃ ci, findDecl σ.decls ``Nat.sub = some ci ∧ ci.isDefinition = true ∧
    ci.levelParams = [] ∧ σ.recPre? ci = some preNS
  subCases : σ.casesOn? ``Nat.sub = none
  subAtom : σ.isAtom ``Nat.sub = false
  mt : ∃ cM bM, σ.unfold? `Nat.mul.match_1 = some (cM, bM) ∧
    Pure.instLevels cM.levelParams [l1] bM = matchNM
  casesD : ∃ dv, findDecl σ.decls ``Nat.casesOn = some (.defnInfo dv)
  casesI : ∃ iv, σ.casesOn? ``Nat.casesOn = some iv ∧ iv.name = ``Nat ∧ casesArity iv = 4 ∧
    casesMajor iv = 1 ∧ (casesSortLevel iv [l1]).all (fun l => !EvidentZero l) = true
  pred : ∃ cP bP, σ.unfold? ``Nat.pred = some (cP, bP) ∧
    Pure.instLevels cP.levelParams [] bP = predRaw
  mtP : ∃ cM bM, σ.unfold? `Nat.pow.match_1 = some (cM, bM) ∧
    Pure.instLevels cM.levelParams [l1] bM = matchPN
  ofNat : OfNatEnv σ

/-- The decision of `NatSubEnv`. -/
def natSubEnvB (σ : EvalEnv) : Bool :=
  (match findDecl σ.decls ``Nat.sub with
    | some ci => ci.isDefinition && ci.levelParams.isEmpty &&
        (match σ.recPre? ci with | some pre => exprEqB pre preNS | none => false)
    | none => false) &&
  (σ.casesOn? ``Nat.sub).isNone && !σ.isAtom ``Nat.sub &&
  (match σ.unfold? `Nat.mul.match_1 with
    | some (cM, bM) => exprEqB (Pure.instLevels cM.levelParams [l1] bM) matchNM
    | none => false) &&
  (match findDecl σ.decls ``Nat.casesOn with | some (.defnInfo _) => true | _ => false) &&
  (match σ.casesOn? ``Nat.casesOn with
    | some iv => iv.name == ``Nat && casesArity iv == 4 && casesMajor iv == 1 &&
        (casesSortLevel iv [l1]).all (fun l => !EvidentZero l)
    | none => false) &&
  (match σ.unfold? ``Nat.pred with
    | some (cP, bP) => exprEqB (Pure.instLevels cP.levelParams [] bP) predRaw
    | none => false) &&
  (match σ.unfold? `Nat.pow.match_1 with
    | some (cM, bM) => exprEqB (Pure.instLevels cM.levelParams [l1] bM) matchPN
    | none => false) &&
  ofNatEnvB σ

/-- The facts about the environment that `Nat.pred` on numerals needs. -/
structure PredEnv (σ : EvalEnv) : Prop where
  casesD : ∃ dv, findDecl σ.decls ``Nat.casesOn = some (.defnInfo dv)
  casesI : ∃ iv, σ.casesOn? ``Nat.casesOn = some iv ∧ iv.name = ``Nat ∧ casesArity iv = 4 ∧
    casesMajor iv = 1 ∧ (casesSortLevel iv [l1]).all (fun l => !EvidentZero l) = true
  pred : ∃ cP bP, σ.unfold? ``Nat.pred = some (cP, bP) ∧
    Pure.instLevels cP.levelParams [] bP = predRaw
  mtP : ∃ cM bM, σ.unfold? `Nat.pow.match_1 = some (cM, bM) ∧
    Pure.instLevels cM.levelParams [l1] bM = matchPN
  ofNat : OfNatEnv σ

theorem NatSubEnv.predEnv {σ : EvalEnv} (h : NatSubEnv σ) : PredEnv σ :=
  ⟨h.casesD, h.casesI, h.pred, h.mtP, h.ofNat⟩

theorem natSubEnv_of_B {σ : EvalEnv} (h : natSubEnvB σ = true) : NatSubEnv σ := by
  unfold natSubEnvB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨?_, h2, h3, ?_, ?_, ?_, ?_, ?_, ofNatEnv_of_B h9⟩
  · split at h1
    · rename_i ci hf
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h1
      obtain ⟨⟨hd, hl⟩, hp⟩ := h1
      split at hp
      · rename_i pre hpre
        exact ⟨ci, hf, hd, hl, by rw [hpre, exprEqB_eq hp]⟩
      · cases hp
    · cases h1
  · split at h4
    · rename_i cM bM hu
      exact ⟨cM, bM, hu, exprEqB_eq h4⟩
    · cases h4
  · split at h5
    · rename_i dv hf; exact ⟨dv, hf⟩
    · cases h5
  · split at h6
    · rename_i iv hc
      simp only [Bool.and_eq_true, beq_iff_eq] at h6
      exact ⟨iv, hc, h6.1.1.1, h6.1.1.2, h6.1.2, h6.2⟩
    · cases h6
  · split at h7
    · rename_i cP bP hu
      exact ⟨cP, bP, hu, exprEqB_eq h7⟩
    · cases h7
  · split at h8
    · rename_i cM bM hu
      exact ⟨cM, bM, hu, exprEqB_eq h8⟩
    · cases h8


/-! ## `Nat.pred` on numerals -/

section
variable {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}

theorem resW (hN : NatOK σ P) {w : Expr} (hw : NatShape w) : ResSubst σ C [(pW, w)] := by
  intro p e h
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  exact numeral_res hN hw

theorem substW (w : Expr) : substF [(pW, w)] 0 (.fvar pW) = w := substF_fvar_some rfl

/-- The successor alternative of `Nat.pred` at a numeral: the numeral. -/
theorem sP_app (hN : NatOK σ P) {x v : Expr} (hx : NatShape x) (h : SrcEval σ C (.app sP x) v) :
    v = x := by
  obtain ⟨n, n', A, A', bi, bi', hs⟩ := sP_eq
  rw [hs] at h
  obtain ⟨x', hx', hb⟩ := srcEval_app_lam_inv h
  rw [numeral_fixed hN hx _ hx'] at hb
  simp only [Expr.instantiate1', Nat.lt_irrefl, ite_false, ite_true, lift_numeral hx] at hb
  obtain ⟨x'', hx'', hb'⟩ := srcEval_app_lam_inv hb
  rw [numeral_fixed hN hx _ hx''] at hb'
  simp [Expr.instantiate1', lift_numeral hx] at hb'
  exact numeral_fixed hN hx _ hb'

/-- The zero alternative of `Nat.pred`: the literal `0`. -/
theorem zP_eval (hσ : PredEnv σ) {v : Expr} (h : SrcEval σ C zP v) : v = .lit (.natVal 0) := by
  obtain ⟨n, bi, hz⟩ := zP_eq
  rw [hz] at h
  obtain ⟨u, -, hb⟩ := srcEval_app_lam_inv h
  have he : (ofNatTerm 0).instantiate1' u = ofNatTerm 0 := by
    simp [ofNatTerm, Expr.instantiate1', mkAppN, mkApp]
  rw [he] at hb
  exact srcEval_ofNat hσ.ofNat hb

/-- **`Nat.pred` at a numeral** (its kernel definition at the argument): the numeral of the
predecessor. -/
theorem natPred_beta (hσ : PredEnv σ) (hN : NatOK σ P) {w v : Expr} (hw : NatShape w)
    (h : SrcEval σ C (betaN predRaw [w]) v) : NatShape v ∧ numVal v = numVal w - 1 := by
  have hf := pred_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨hP1, hM4⟩, hlA⟩, hlP⟩, hfx⟩ := hf
  have hw1 : [w] = [Expr.fvar pW].map (substF [(pW, w)] 0) := by simp [substW]
  rw [hw1, ← substF_closed (M := predRaw) (fun q => rfl) [(pW, w)] 0,
    ← substF_betaN_gen _ _ _ (by rw [hP1]; decide)] at h
  change SrcEval σ C (substF [(pW, w)] 0 P0) v at h
  rw [P0_eq, substF_mkAppN, substF_const] at h
  obtain ⟨cM, bM, hu, hbM⟩ := hσ.mtP
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_delta hu _ (by rw [hbM, hM4]; simp [hlA]) v h
  have hvs : vs = argsP.map (substF [(pW, w)] 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact fixedArg_of_shapeB (List.all_eq_true.mp hfx e0 he0) _ (resW hN hw)) hl hargs
  subst hvs
  rw [hbM, ← substF_closed (M := matchPN) (fun q => rfl) [(pW, w)] 0,
    ← substF_betaN_gen _ _ _ (by rw [hM4, hlA])] at hv
  change SrcEval σ C (substF [(pW, w)] 0 P1) v at hv
  rw [P1_eq, substF_mkAppN, substF_const] at hv
  obtain ⟨dv, hfN⟩ := hσ.casesD
  obtain ⟨iv, hcsN, hnN, hlN', hmN, hsN⟩ := hσ.casesI
  obtain ⟨m, mv, hm, hmv, hcase⟩ := srcEval_natCases_inv hfN hcsN
    (by rw [List.length_map, hlP, hlN']) hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) hv
  rw [hmN, List.getElem?_map, asP_major] at hm
  cases hm
  rw [substW] at hmv
  have hmw := numeral_fixed hN hw _ hmv
  subst hmw
  have hz : ∀ alt, (asP.map (substF [(pW, mv)] 0))[1 + 1]? = some alt → SrcEval σ C alt v →
      numVal mv = 0 → NatShape v ∧ numVal v = numVal mv - 1 := by
    intro alt halt hev h0
    rw [List.getElem?_map, asP_zero] at halt
    cases halt
    rw [substF_closed zP_closed] at hev
    rw [zP_eval hσ hev, h0]
    exact ⟨.lit 0, rfl⟩
  have hs : ∀ x alt, NatShape x → numVal x + 1 = numVal mv →
      (asP.map (substF [(pW, mv)] 0))[1 + 2]? = some alt → SrcEval σ C (.app alt x) v →
      NatShape v ∧ numVal v = numVal mv - 1 := by
    intro x alt hx hxn halt hev
    rw [List.getElem?_map, asP_succ] at halt
    cases halt
    rw [substF_closed sP_closed] at hev
    rw [sP_app hN hx hev]
    exact ⟨hx, by omega⟩
  rw [hmN] at hcase
  rcases hcase with ⟨h0, alt, halt, hev⟩ | ⟨k, hk, alt, halt, hev⟩ |
    ⟨i, fs, alt, hcv, halt, hev⟩
  · exact hz alt halt hev (by rw [h0]; rfl)
  · exact hs _ alt (.lit k) (by rw [hk]; simp [numVal]) halt hev
  · obtain ⟨c, us, cv, ps, hc, -, hi, hps, hfs, hmv'⟩ := hcv
    cases hw with
    | lit k =>
      exact absurd hmv' (mkAppN_const_ne (fun _ _ h => by cases h))
    | zero =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := []) hmv'
      rw [hN.zeroIdx _ hc] at hi; subst hi
      have hf0 : fs = [] := by
        have := congrArg List.length hpf; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hf0
      exact hz alt halt hev rfl
    | @succ _ a' ha' =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := [a']) hmv'
      obtain ⟨cv1, hc1, hp1, -⟩ := hN.succ
      have := hc.symm.trans hc1; cases this
      rw [hN.succIdx _ hc] at hi; subst hi
      have hp0 : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hps, hp1])
      subst hp0
      simp only [List.nil_append] at hpf
      subst hpf
      exact hs a' alt ha' (by simp [numVal]) halt hev

/-- **`Nat.pred` on a numeral evaluates only to the numeral of the predecessor.** -/
theorem natPred_numeral (hσ : PredEnv σ) (hN : NatOK σ P) {w v : Expr} (hw : NatShape w)
    (h : SrcEval σ C (.app (.const ``Nat.pred []) w) v) : NatShape v ∧ numVal v = numVal w - 1 := by
  obtain ⟨cP, bP, hu, hbP⟩ := hσ.pred
  have hf := pred_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  have h' : SrcEval σ C (mkAppN (.const ``Nat.pred []) [w].toArray) v := h
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_delta hu [w] (by rw [hbP, hf.1.1.1.1]; simp) v h'
  match vs, hl with
  | [w'], _ =>
  rw [numeral_fixed hN hw _ (hargs 0 _ _ rfl rfl), hbP] at hv
  exact natPred_beta hσ hN hw hv

end


/-! ## `Nat.sub` on numerals -/

section
variable {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}

theorem fixed3 (hN : NatOK σ P) {x a b : Expr} (hx : NatShape x) (ha : NatShape a)
    (hb : NatShape b) : ∀ e ∈ argsM, SimIota.Fixed σ C (substF (θ3 x a b) 0 e) := by
  have hf := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  intro e he
  exact fixedArg_of_shapeB (List.all_eq_true.mp hf.2 e he) _ (res3 hN hx ha hb)

theorem minor1_ext (x y a b : Expr) :
    substF (θ3 y a b) 0 minor1 = substF (θ3 x a b) 0 minor1 := by
  refine substF_ext _ 0 fun q hq => ?_
  have h3 : q ≠ pX := by
    rintro rfl
    rw [minor1_noX] at hq; cases hq
  have : (pX == q) = false := by simpa using Ne.symm h3
  simp [θ3, sfind, List.find?, this]

theorem minor0_subst (x a b : Expr) : substF (θ3 x a b) 0 minor0 = .app h1 a := by
  show Expr.app (substF (θ3 x a b) 0 h1) (substF (θ3 x a b) 0 (.fvar pA)) = _
  rw [subst3_1, substF_closed (M := h1) (fun q => rfl)]

/-- `Nat.sub` on any arguments: their values, and the pre-definition applied to them. -/
theorem natSub_inv (hσ : NatSubEnv σ) {a b v : Expr}
    (h : SrcEval σ C (mkAppN (.const ``Nat.sub []) [a, b].toArray) v) :
    ∃ va vb, SrcEval σ C a va ∧ SrcEval σ C b vb ∧
      SrcEval σ C (mkAppN preNS [va, vb].toArray) v := by
  obtain ⟨ci, hf, hdef, hlp, hpre⟩ := hσ.sub
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨hA2, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfacts
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv hf hdef hσ.subCases hσ.subAtom hpre
    (by rw [hA2]; rfl) h
  rw [hlp, inst_preNS] at hv
  match vs, hl with
  | [va, vb], _ => exact ⟨va, vb, hargs 0 _ _ rfl rfl, hargs 1 _ _ rfl rfl, hv⟩

/-- The pre-definition of `Nat.sub` at numerals `a`, `b` evaluates as the `Nat.casesOn` of its
matcher. -/
theorem natSub_unfold_pre (hσ : NatSubEnv σ) (hN : NatOK σ P) {a b v : Expr} (ha : NatShape a)
    (hb : NatShape b) (hv : SrcEval σ C (mkAppN preNS [a, b].toArray) v) :
    SrcEval σ C (mkAppN (.const ``Nat.casesOn [l1]) (asN.map (substF (θ3 a a b) 0)).toArray)
      v := by
  obtain ⟨cM, bM, hu, hbM⟩ := hσ.mt
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨hA2, hM5⟩, hlM⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfacts
  have h1 := srcEval_betaN (M := preNS) [a, b] (by rw [hA2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed hN ha
      · exact numeral_fixed hN hb) v hv
  have hab : [a, b] = [Expr.fvar pA, .fvar pB].map (substF (θ3 a a b) 0) := by
    simp [subst3_1, subst3_2]
  rw [hab, ← substF_closed (M := preNS) (fun q => rfl) (θ3 a a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hA2]; decide)] at h1
  change SrcEval σ C (substF (θ3 a a b) 0 E0) v at h1
  rw [E0_eq, substF_mkAppN, substF_const] at h1
  obtain ⟨vs', hl', hargs', hv'⟩ := srcEval_app_delta hu _ (by rw [hbM, hM5]; simp [hlM]) v h1
  have hvs' : vs' = argsM.map (substF (θ3 a a b) 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact fixed3 hN ha ha hb e0 he0) hl' hargs'
  subst hvs'
  rw [hbM, ← substF_closed (M := matchNM) (fun q => rfl) (θ3 a a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hM5, hlM])] at hv'
  change SrcEval σ C (substF (θ3 a a b) 0 E1) v at hv'
  rw [E1_eq, substF_mkAppN, substF_const] at hv'
  exact hv'

/-- `Nat.sub a b` at numerals evaluates as the `Nat.casesOn` of its matcher at `a`, `b`. -/
theorem natSub_unfold (hσ : NatSubEnv σ) (hN : NatOK σ P) {a b v : Expr} (ha : NatShape a)
    (hb : NatShape b) (h : SrcEval σ C (mkAppN (.const ``Nat.sub []) [a, b].toArray) v) :
    SrcEval σ C (mkAppN (.const ``Nat.casesOn [l1]) (asN.map (substF (θ3 a a b) 0)).toArray)
      v := by
  obtain ⟨va, vb, hva, hvb, hv⟩ := natSub_inv hσ h
  rw [numeral_fixed hN ha _ hva, numeral_fixed hN hb _ hvb] at hv
  exact natSub_unfold_pre hσ hN ha hb hv

/-- The `succ` alternative at a numeral field `x`: `Nat.pred` (its unfolding) at a value of
`Nat.sub a x`. -/
theorem natSub_step (hσ : NatSubEnv σ) (hN : NatOK σ P) {x y a b v : Expr} (hx : NatShape x)
    (ha : NatShape a) (h : SrcEval σ C (.app (substF (θ3 y a b) 0 minor1) x) v) :
    ∃ v', SrcEval σ C (mkAppN (.const ``Nat.sub []) [a, x].toArray) v' ∧
      SrcEval σ C (betaN predRaw [v']) v := by
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hl1⟩, -⟩, hlh2⟩, -⟩ := hfacts
  rw [minor1_ext x y a b] at h
  have h' : SrcEval σ C (mkAppN (substF (θ3 x a b) 0 minor1) [x].toArray) v := h
  have h1 := srcEval_betaN (M := substF (θ3 x a b) 0 minor1) [x]
    (le_trans (by rw [hl1]; simp) (lamArity_substF _ minor1 0)) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact numeral_fixed hN hx) v h'
  have hx1 : [x] = [Expr.fvar pX].map (substF (θ3 x a b) 0) := by simp [subst3_3]
  rw [hx1, ← substF_betaN_gen _ _ _ (by rw [hl1]; decide), minor1_beta, substF_mkAppN,
    substF_closed (M := h2) (fun q => rfl)] at h1
  simp only [List.map_cons, List.map_nil, subst3_3, subst3_1] at h1
  have h2' := srcEval_betaN (M := h2) [a, x] (by rw [hlh2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed hN ha
      · exact numeral_fixed hN hx) v h1
  have hax : [a, x] = [Expr.fvar pA, .fvar pX].map (substF (θ3 x a b) 0) := by
    simp [subst3_3, subst3_1]
  rw [hax, ← substF_closed (M := h2) (fun q => rfl) (θ3 x a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hlh2]; decide), E2_eq] at h2'
  change SrcEval σ C (.app (.const ``Nat.pred []) (substF (θ3 x a b) 0 callR)) v at h2'
  simp only [callR, substF_mkAppN, substF_const, List.map_cons, List.map_nil, subst3_3,
    subst3_1] at h2'
  have h3 : SrcEval σ C (mkAppN (.const ``Nat.pred []) [mkAppN (.const ``Nat.sub [])
      [a, x].toArray].toArray) v := h2'
  obtain ⟨cP, bP, hu, hbP⟩ := hσ.pred
  have hpf := pred_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hpf
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_delta hu _ (by rw [hbP, hpf.1.1.1.1]; simp) v h3
  match vs, hl with
  | [v'], _ =>
    rw [hbP] at hv
    exact ⟨v', hargs 0 _ _ rfl rfl, hv⟩

/-- The `Nat.casesOn` of the matcher at numerals, given the result for smaller second
arguments. -/
theorem natSub_cases (hσ : NatSubEnv σ) (hN : NatOK σ P) (n : Nat)
    (ih : ∀ m < n, ∀ (a b : Expr), numVal b = m → NatShape a → NatShape b →
      ∀ v, SrcEval σ C (mkAppN (.const ``Nat.sub []) [a, b].toArray) v →
        NatShape v ∧ numVal v = numVal a - m)
    (a b : Expr) (hn : numVal b = n) (ha : NatShape a) (hb : NatShape b) (v : Expr)
    (hv : SrcEval σ C (mkAppN (.const ``Nat.casesOn [l1])
      (asN.map (substF (θ3 a a b) 0)).toArray) v) :
    NatShape v ∧ numVal v = numVal a - n := by
  obtain ⟨dv, hfN⟩ := hσ.casesD
  obtain ⟨iv, hcsN, hnN, hlN', hmN, hsN⟩ := hσ.casesI
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hlN⟩, -⟩, hlh1⟩, -⟩, -⟩ := hfacts
  obtain ⟨m, mv, hm, hmv, hcase⟩ := srcEval_natCases_inv hfN hcsN
    (by rw [List.length_map, hlN, hlN']) hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) hv
  rw [hmN, List.getElem?_map, asN_major] at hm
  cases hm
  rw [subst3_2] at hmv
  have hmb := numeral_fixed hN hb _ hmv
  subst hmb
  -- the `zero` alternative: `a`
  have hzero : ∀ alt, (asN.map (substF (θ3 a a mv) 0))[1 + 1]? = some alt →
      SrcEval σ C alt v → n = 0 → NatShape v ∧ numVal v = numVal a - n := by
    intro alt halt hev hn0
    rw [List.getElem?_map, asN_zero] at halt
    cases halt
    rw [minor0_subst] at hev
    have hev' : SrcEval σ C (mkAppN h1 [a].toArray) v := hev
    have hb1 := srcEval_betaN (M := h1) [a] (by rw [hlh1]; simp) (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact numeral_fixed hN ha) v hev'
    have ha' : [a] = [Expr.fvar pA].map (substF (θ3 a a mv) 0) := by simp [subst3_1]
    rw [ha', ← substF_closed (M := h1) (fun q => rfl) (θ3 a a mv) 0,
      ← substF_betaN_gen _ _ _ (by rw [hlh1]; decide), minor0_beta, subst3_1] at hb1
    rw [numeral_fixed hN ha _ hb1, hn0]
    exact ⟨ha, rfl⟩
  -- the `succ` alternative at the field `x`
  have hsucc : ∀ x alt, NatShape x → numVal x + 1 = n →
      (asN.map (substF (θ3 a a mv) 0))[1 + 2]? = some alt →
      SrcEval σ C (.app alt x) v → NatShape v ∧ numVal v = numVal a - n := by
    intro x alt hx hxn halt hev
    rw [List.getElem?_map, asN_succ] at halt
    cases halt
    obtain ⟨v', hv', hp⟩ := natSub_step hσ hN hx ha hev
    obtain ⟨hs, hval⟩ := ih (numVal x) (by omega) a x rfl ha hx v' hv'
    obtain ⟨hs', hval'⟩ := natPred_beta hσ.predEnv hN hs hp
    refine ⟨hs', ?_⟩
    rw [hval', hval]
    omega
  rw [hmN] at hcase
  rcases hcase with ⟨rfl, alt, halt, hev⟩ | ⟨k, rfl, alt, halt, hev⟩ |
    ⟨i, fs, alt, hcv, halt, hev⟩
  · exact hzero alt halt hev (by rw [← hn]; rfl)
  · exact hsucc _ alt (.lit k) (by rw [← hn]; simp [numVal]) halt hev
  · obtain ⟨c, us, cv, ps, hc, -, hi, hps, hfs, hmv'⟩ := hcv
    cases hb with
    | lit k =>
      exact absurd hmv' (mkAppN_const_ne (fun _ _ h => by cases h))
    | zero =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := []) hmv'
      rw [hN.zeroIdx _ hc] at hi; subst hi
      have hf0 : fs = [] := by
        have := congrArg List.length hpf; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hf0
      exact hzero alt halt hev (by rw [← hn]; rfl)
    | @succ _ a' ha' =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := [a']) hmv'
      obtain ⟨cv1, hc1, hp1, -⟩ := hN.succ
      have := hc.symm.trans hc1; cases this
      rw [hN.succIdx _ hc] at hi; subst hi
      have hp0 : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hps, hp1])
      subst hp0
      simp only [List.nil_append] at hpf
      subst hpf
      exact hsucc a' alt ha' (by rw [← hn]; simp [numVal]) halt hev

/-- **`Nat.sub` on numerals evaluates only to the numeral of the truncated difference.** -/
theorem natSub_numeral (hσ : NatSubEnv σ) (hN : NatOK σ P) :
    ∀ (n : Nat) (a b : Expr), numVal b = n → NatShape a → NatShape b →
      ∀ v, SrcEval σ C (mkAppN (.const ``Nat.sub []) [a, b].toArray) v →
        NatShape v ∧ numVal v = numVal a - n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn ha hb v h
  exact natSub_cases hσ hN n ih a b hn ha hb v (natSub_unfold hσ hN ha hb h)

/-- **`OpSem` of `Nat.sub`**, the premise of `RootNatOp.lrel_natSub`, from the decided facts
about `σ`. -/
theorem opSem_sub_of_env (hσ : NatSubEnv σ) (hN : NatOK σ P) :
    RootNatOp.OpSem σ C ``Nat.sub (· - ·) := by
  intro a b v h
  obtain ⟨va, vb, hva, hvb, hv⟩ := natSub_inv hσ h
  refine ⟨va, vb, hva, hvb, fun m n hm hn => ?_⟩
  have hsa := natShape_of_vrel va hm
  have hsb := natShape_of_vrel vb hn
  obtain ⟨hs, hval⟩ := natSub_cases hσ hN _ (fun k _ => natSub_numeral hσ hN k) va vb rfl hsa hsb v
    (natSub_unfold_pre hσ hN hsa hsb hv)
  rw [vrel_numVal' hm m rfl, vrel_numVal' hn n rfl] at hval
  show VRel σ v (.nat (m - n))
  rw [← hval]
  exact vrel_of_shape hs

end

/-! ## Witness: the decisions on the environment of a program that subtracts -/

/-- A function that subtracts. -/
def subRoot (a b : Nat) : Nat := a - b

end Middle.LcnfInit.RootNatSub

namespace Middle.LcnfInit.RootNatSub

open Lean Elab Command in
/-- A declaration with the metadata of its type and value removed (`Nat.sub`'s type carries the
`borrowed` annotations of its parameters, which `qCI` cannot quote; `SrcEval` reads metadata as
transparent, `SrcEval.mdata`). -/
def stripAll : ConstantInfo → ConstantInfo
  | .defnInfo v =>
    .defnInfo { v with type := LcnfProof.Keq.Run.stripMData v.type, value := LcnfProof.Keq.Run.stripMData v.value }
  | .thmInfo v => .thmInfo { v with type := LcnfProof.Keq.Run.stripMData v.type }
  | .opaqueInfo v => .opaqueInfo { v with type := LcnfProof.Keq.Run.stripMData v.type }
  | .axiomInfo v => .axiomInfo { v with type := LcnfProof.Keq.Run.stripMData v.type }
  | .inductInfo v => .inductInfo { v with type := LcnfProof.Keq.Run.stripMData v.type }
  | .ctorInfo v => .ctorInfo { v with type := LcnfProof.Keq.Run.stripMData v.type }
  | .recInfo v => .recInfo { v with type := LcnfProof.Keq.Run.stripMData v.type }
  | .quotInfo v => .quotInfo { v with type := LcnfProof.Keq.Run.stripMData v.type }

open Lean Elab Command Meta in
/-- `#total_kdecls` on the declarations with their metadata removed (`stripAll`). -/
elab "#sub_kdecls " k:ident f:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload f
  let ks := (Front.Lcnf.Check.recClosure (← getEnv) #[f]).toList.map stripAll
  let qs ← ks.mapM fun ci => (LcnfProof.Total.qCI ci : MetaM Expr)
  let n := (← getCurrNamespace) ++ k.getId
  LcnfProof.Checked.addDef n (mkApp (mkConst ``List [0]) (mkConst ``ConstantInfo))
    (LcnfProof.Checked.qList (mkConst ``ConstantInfo) qs)
  logInfo m!"{n}: {ks.length} declarations: {ks.map (·.name)}"

#sub_kdecls kdeclsS Middle.LcnfInit.RootNatSub.subRoot

/-- The source environment of `subRoot` as the census builds it (the closure of its constants
with the compiled pre-definitions, `recPreOf`), metadata removed. -/
noncomputable def σS : EvalEnv := ⟨kdeclsS, fun _ => false, Front.Lcnf.Check.recPreOf kdeclsS⟩

theorem natSubEnvB_wit : natSubEnvB σS = true := by decide +kernel

/-- **`OpSem` of `Nat.sub` on the witness environment**, every premise decided (`natSubEnvB_wit`,
`natOKB` for the program of the unbounded successor). -/
theorem opSem_sub_wit (C : Expr → Expr → Prop) : RootNatOp.OpSem σS C ``Nat.sub (· - ·) :=
  opSem_sub_of_env (natSubEnv_of_B natSubEnvB_wit)
    (Front.Lcnf.Check.natOK_of_B
      (P0 := ⟨fun _ => none, fun n => if n == ``Nat.zero then some (0, 0) else none, fun _ => none⟩)
      (by decide +kernel))

end Middle.LcnfInit.RootNatSub
