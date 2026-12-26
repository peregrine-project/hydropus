import LcnfProof.KlSim.FunProg

/-!
# The plan of a program with function values

`mkPlanF` computes the entries that `klCheckF` checks: the candidates of `Plan.lean` (`Entry`) and,
for each declaration with a function-typed parameter, with a local function in its code, or with a
call of a declaration with a function-typed parameter, the candidates of kind `FEntry` (the
signature from the LCNF parameter types: an arrow type is `data ⇒ data`). Rounds of `mentryB`
accept the candidates in an order in which each entry's calls are to entries before it; every
accepted flag variant of a declaration is kept (`callB` takes the first whose numeric arguments
are numbers: a local function passed as `data ⇒ data` calls `P.modulo` on a parameter that is not
known to be a number). The plan is a search: `klCheckF_sound` holds for every plan.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof Erasure Erasure.FromLCNF LcnfProof.Sim
open LcnfProof.Init.CloRel (FTy)

/-- An arrow type of LCNF. -/
def isArrTy : Expr → Bool
  | .forallE .. => true
  | .mdata _ e => isArrTy e
  | _ => false

/-- The code has a local function. -/
partial def codeHasFun : Code .pure → Bool
  | .let _ k => codeHasFun k
  | .fun _ _ _ => true
  | .jp d k => codeHasFun d.value || codeHasFun k
  | .cases cs => cs.alts.toList.any fun
    | .alt _ _ c _ => codeHasFun c
    | .default c => codeHasFun c
    | _ => false
  | _ => false

/-- The declarations with a function-typed parameter. -/
def fnDeclsOf (comps : List Component) : List Name :=
  comps.flatten.filterMap fun (g, od) => match od with
    | some d => if d.params.toList.any (fun p => isArrTy p.type) then some g else none
    | none => none

/-- The candidates of kind `FEntry`. -/
def fcandidates (lenv : GlobalDeclarations) (P : Prog) (comps : List Component) : List FEntry :=
  let fns := fnDeclsOf comps
  comps.flatten.flatMap fun (g, od) => match od with
    | some d =>
      if d.params.isEmpty then List.nil
      else
        let arr := d.params.toList.map fun p => isArrTy p.type
        let hasFun := match d.value with
          | .code b => codeHasFun b
          | .extern _ => false
        if !(arr.any id || hasFun || (declCalls P g).any fun h => fns.contains h) then List.nil
        else
          let fs : List (Option FTy) :=
            arr.map fun a => if a then some (.arr (.data none) (.data none)) else none
          let tys := (d.params.toList.zip arr).map fun (p, a) => !a && isNatTy p.type
          let bs := if resNat d.type d.params.size then List.cons true (List.cons false List.nil)
            else List.cons false List.nil
          let e0 := entryOf lenv g false List.nil
          bs.flatMap fun b => (flagsOf tys).map fun nb => ⟨e0.kn, g, b, nb, fs, e0.isRec, e0.r⟩
    | none => List.nil

/-- The declaration of an entry. -/
def mname : Entry ⊕ FEntry → Name
  | .inl e => e.g
  | .inr e => e.g

/-- The same candidate (declaration, flags and kind). -/
def msame : Entry ⊕ FEntry → Entry ⊕ FEntry → Bool
  | .inl e, .inl e' => e.g == e'.g && e.b == e'.b && e.nb == e'.nb
  | .inr e, .inr e' => e.g == e'.g && e.b == e'.b && e.nb == e'.nb
  | _, _ => false

/-- One round over the candidates. -/
def mplanRound (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) :
    List (LBTerm × Name × Bool × List Bool) × FCalls → List (Entry ⊕ FEntry) →
      List (Entry ⊕ FEntry) → List (Entry ⊕ FEntry) →
      (List (LBTerm × Name × Bool × List Bool) × FCalls) × List (Entry ⊕ FEntry) ×
        List (Entry ⊕ FEntry)
  | CC, acc, rej, List.nil => (CC, acc, rej.reverse)
  | CC, acc, rej, m :: ms =>
    if acc.any (fun a => msame a m) then mplanRound T cinv fuel CC acc rej ms
    else if mentryB T cinv fuel CC m then
      mplanRound T cinv fuel (mstep CC m) (acc ++ List.cons m List.nil) rej ms
    else mplanRound T cinv fuel CC acc (m :: rej) ms

/-- Rounds until no candidate is added. -/
def mplanEntries (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) :
    Nat → List (LBTerm × Name × Bool × List Bool) × FCalls → List (Entry ⊕ FEntry) →
      List (Entry ⊕ FEntry) → List (Entry ⊕ FEntry)
  | 0, _, acc, _ => acc
  | r + 1, CC, acc, rest =>
    let (CC', acc', rej) := mplanRound T cinv fuel CC acc List.nil rest
    if acc'.length == acc.length then acc' else mplanEntries T cinv fuel r CC' acc' rej

/-- **The plan with function values**: the entries, or `none` when the program has no candidate
of kind `FEntry`. -/
def mkPlanF (lenv : GlobalDeclarations) (Q : Prog) (iid : InductiveId) (comps : List Component)
    (fuel : Nat) : Option (List (Entry ⊕ FEntry)) :=
  let T : Tab := ⟨lenv, Q.withSucc, iid, cnOf lenv, fun _ => none, fun _ _ => none⟩
  let fc := fcandidates lenv T.P comps
  if fc.isEmpty then none
  else
    let cands : List (Entry ⊕ FEntry) :=
      (candidates lenv comps).map .inl ++ fc.map .inr
    some (mplanEntries T (cinvOf lenv) fuel (cands.length + 1) (List.nil, List.nil) List.nil cands)

/-- **The check of the simulation with function values**: the plan `mkPlanF`, checked by
`klCheckF`; false for a program without a candidate of kind `FEntry`. -/
def klSimBF (iid : InductiveId) (lenvE : GlobalDeclarations) (tb : LBTerm)
    (p : Front.Lcnf.LcnfProg) : Bool :=
  match mkPlanF lenvE (progOfComps (findConst p.pc.decls) p.comps) iid p.comps klFuel with
  | some ms => klCheckF lenvE (progOfComps (findConst p.pc.decls) p.comps) iid (cnOf lenvE)
      (cinvOf lenvE) ms klFuel tb p.f
  | none => false

/-- **Soundness of `klSimBF`**, as `klSimB_sound`. -/
theorem klSimBF_sound {iid : InductiveId} {lenvE : GlobalDeclarations} {tb : LBTerm}
    {p : Front.Lcnf.LcnfProg} (hk : Front.Lcnf.lcnfCheck p = true)
    (h : klSimBF iid lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL iid n)) :
    AllProg.rootNat? p = some n := by
  unfold klSimBF at h
  split at h
  · exact rootNat?_of_klCheckF hk h hev
  · cases h

end LcnfProof.KlSim
