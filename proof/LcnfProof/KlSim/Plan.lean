import LcnfProof.KlSim.Prog

/-!
# The plan of a program, and the check `klSimB`

`mkPlan` computes the data that `klCheck` checks: the correspondence of constructors (`cnOf`: the
LCNF name of a λ□ constructor is the name stored in the kernel front's environment; `cinvOf`, its
inverse by search), and the declarations of the LCNF components with their λ□ constants
(`toKername`), their `Nat` flags (from the LCNF types), whether the constant is a fixpoint, in an
order in which each declaration's calls are to declarations before it (`planEntries`: rounds of
`entryB`). The declarations that no round accepts are returned (`rejected`); they are those that
the check does not meet. The plan is a search: `klSimB_sound` holds for every
plan.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof Erasure Erasure.FromLCNF LcnfProof.Sim

/-- The result type after `n` parameters is `Nat`. -/
def resNat : Expr → Nat → Bool
  | .forallE _ _ b _, n + 1 => resNat b n
  | .mdata _ e, n => resNat e n
  | .const c List.nil, 0 => c == ``Nat
  | _, _ => false

def isNatTy : Expr → Bool
  | .const c List.nil => c == ``Nat
  | .mdata _ e => isNatTy e
  | _ => false

/-- The LCNF name of a λ□ constructor. -/
def cnOf (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) : Option Name :=
  (lookupCtor lenv ind c).map fun p => p.2.2.name.toName

/-- The λ□ constructor of an LCNF constructor, by search. -/
def cinvOf (lenv : GlobalDeclarations) (n : Name) : Option (InductiveId × Nat) :=
  let s := n.toString
  lenv.findSome? fun (kn, d) => match d with
    | .inductiveDecl mib =>
      (mib.bodies.zipIdx).findSome? fun (oib, i) =>
        (oib.ctors.zipIdx).findSome? fun (cb, c) =>
          if cb.name == s then some (⟨kn, i⟩, c) else none
    | _ => none

/-- The candidate entry of an LCNF declaration with parameters, with the `Nat` flags `nb` of the
parameters and `b` of the result. -/
def entryOf (lenv : GlobalDeclarations) (g : Name) (b : Bool) (nb : List Bool) : Entry :=
  let kn := toKername g
  let isRec := match lookupConst lenv kn with
    | some cb => match cb.cst_body with
      | some (.fix ..) => true
      | _ => false
    | none => false
  ⟨kn, g, b, nb, isRec, ⟨`_klsim_rec⟩⟩

/-- The flags below `tys` (a flag only where the type is `Nat`), by increasing number of flags
set (all subsets up to four parameters; else none and all). -/
def flagsOf (tys : List Bool) : List (List Bool) :=
  if tys.length ≤ 4 then
    let all := tys.foldr (fun t acc => acc.flatMap fun l =>
      if t then List.cons (false :: l) (List.cons (true :: l) List.nil) else List.cons (false :: l) List.nil)
      (List.cons List.nil List.nil)
    (all.toArray.qsort fun a b => (a.filter id).length < (b.filter id).length).toList
  else List.cons (tys.map fun _ => false) (List.cons tys List.nil)

/-- One round: the candidates accepted with the calls `C0` and the entries before them. -/
def planRound (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C0 : List (LBTerm × Name × Bool × List Bool)) :
    List Entry → List Entry → List Entry → List Entry × List Entry
  | acc, rej, List.nil => (acc, rej.reverse)
  | acc, rej, e :: es =>
    if acc.any (·.g == e.g) then planRound T cinv fuel C0 acc rej es
    else if entryB T cinv fuel (C0 ++ acc.map Entry.call) e then
      planRound T cinv fuel C0 (acc ++ List.cons e List.nil) rej es
    else planRound T cinv fuel C0 acc (e :: rej) es

/-- The declarations that LCNF code calls (the constants of its `let`s), for the plan search. -/
partial def codeCalls : Code .pure → List Name
  | .let d k =>
    (match d.value with
      | .const g _ _ _ => List.cons g List.nil
      | _ => List.nil) ++ codeCalls k
  | .fun d k _ => codeCalls d.value ++ codeCalls k
  | .jp d k => codeCalls d.value ++ codeCalls k
  | .cases cs => cs.alts.toList.flatMap fun
    | .alt _ _ c _ => codeCalls c
    | .default c => codeCalls c
    | _ => List.nil
  | _ => List.nil

/-- The declarations that the LCNF declaration `g` calls. -/
def declCalls (P : Prog) (g : Name) : List Name :=
  match P.decl? g with
  | some d => match d.value with
    | .code body => codeCalls body
    | .extern _ => List.nil
  | none => List.nil

/-- Rounds until no candidate is added. After the first round, a rejected candidate is checked
again only when it calls a declaration accepted in the round before (its check depends on the
calls `C` only through the declarations it calls); the others wait. -/
def planEntries (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C0 : List (LBTerm × Name × Bool × List Bool)) :
    Nat → List Entry → List Entry → Option (List Name) → List Entry × List Entry
  | 0, acc, rest, _ => (acc, rest)
  | r + 1, acc, rest, newN =>
    let (cand, wait) := rest.partition fun e => match newN with
      | none => true
      | some ns => (declCalls T.P e.g).any fun g => ns.contains g
    let (acc', rej) := planRound T cinv fuel C0 acc List.nil cand
    if acc'.length == acc.length then (acc', rej ++ wait)
    else planEntries T cinv fuel C0 r acc' (rej ++ wait) (some ((acc'.drop acc.length).map (·.g)))

/-- The plan of a program. -/
structure Plan where
  cn : InductiveId → Nat → Option Name
  cinv : Name → Option (InductiveId × Nat)
  es : List Entry
  rejected : List Name

/-- The candidates: each LCNF declaration with parameters, with the result flag (from the type,
then off) and the parameter flags of `flagsOf`. -/
def candidates (lenv : GlobalDeclarations) (comps : List Component) : List Entry :=
  comps.flatten.flatMap fun (g, od) => match od with
    | some d =>
      if d.params.isEmpty then List.nil
      else
        let tys := d.params.toList.map fun p => isNatTy p.type
        let bs := if resNat d.type d.params.size then List.cons true (List.cons false List.nil)
          else List.cons false List.nil
        bs.flatMap fun b => (flagsOf tys).map fun nb => entryOf lenv g b nb
    | none => List.nil

def mkPlan (lenv : GlobalDeclarations) (Q : Prog) (iid : InductiveId) (comps : List Component)
    (fuel : Nat) : Plan :=
  let cn := cnOf lenv
  let cinv := cinvOf lenv
  let T : Tab := ⟨lenv, Q.withSucc, iid, cn, fun _ => none, fun _ _ => none⟩
  let cands := candidates lenv comps
  let (es, rest) := planEntries T cinv fuel List.nil (cands.length + 1) List.nil cands none
  -- a declaration accepted with one flag is not rejected
  let rejected := (rest.map (·.g)).filter fun g => !(es.any (·.g == g))
  ⟨cn, cinv, es, rejected.eraseDups⟩

/-- The fuel of `chk`. -/
def klFuel : Nat := 100000

/-- **The check of the LCNF comparison**: the plan of the program, checked by `klCheck`. -/
def klSimB (iid : InductiveId) (lenvE : GlobalDeclarations) (tb : LBTerm)
    (p : Front.Lcnf.LcnfProg) : Bool :=
  let Q := progOfComps (findConst p.pc.decls) p.comps
  let pl := mkPlan lenvE Q iid p.comps klFuel
  klCheck lenvE Q iid pl.cn pl.cinv pl.es klFuel tb p.f

/-- **Soundness of `klSimB`.** If the check holds and the kernel front's program evaluates to the
numeral of `n`, the typed run of the LCNF root returns `n`. -/
theorem klSimB_sound {iid : InductiveId} {lenvE : GlobalDeclarations} {tb : LBTerm}
    {p : Front.Lcnf.LcnfProg} (hk : Front.Lcnf.lcnfCheck p = true)
    (h : klSimB iid lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL iid n)) :
    AllProg.rootNat? p = some n :=
  rootNat?_of_klCheck hk h hev

end LcnfProof.KlSim
