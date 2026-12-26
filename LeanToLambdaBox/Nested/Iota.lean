import LeanToLambdaBox.Nested.Term

/-!
# ι-rules of container recursors under σ, at the level of terms

For a nested occurrence `J Ds` of a block (key of the nest map) and a constructor `c` of `J`'s
block, the symbolic source term is

  `@J.rec.{v, us} Ds Ms ms is (@c.{us} Ds fs)`

with the block's parameters, the motives `Ms`, the minors `ms`, the indices `is` and the fields
`fs` as variables (loose indices). `iotaSigmaAt` compares

* `β(ι'(δ(σ src)))`: σ of the source (`Aux.recPad As Ms ms is (Aux.c As fs)`), δ-unfolding of
  `Aux.recPad` (the recursor of `Aux` with padded motives and minors), one ι-step by the
  translated recursor's rule, β-normal form;
* `β(δ(σ(ι src)))`: one ι-step by the container recursor's rule, then σ, δ of `Aux.recPad`,
  β-normal form.

The two agree for every key and constructor of the test blocks (`iotaSigmaCheck`, run in
`TestProg.lean`). Equality up to β is the statement of the design ("the ι-rules then agree up
to β"); the instance at closed terms needs σ to commute with the substitution of the variables,
which `sigma_inst` (`SigmaInst.lean`) gives for variables outside the positions σ inspects.
-/

namespace LeanToLambdaBox.Nested

open Lean (Name)

/-- The padded recursor of the auxiliary type `a` (key `K = J Ds`), before σ:
`Aux.recPad.{v, us} := fun params Ms ms => Aux.rec params Ms' ms'`, of the type of `J.rec` at `Ds`
(`padRec`: the motives of the other types of the translated block are `fun … => PUnit.{v}`, their
minors `fun … => PUnit.unit.{v}`, the own minors ignore the extra induction hypotheses). -/
def recPadRaw (b : BlockInfo) (K : X) (a : Name) : Option XConst := do
  let (J, usK, DsK) ← BlockInfo.keyParts K
  let Jrec ← b.crecs.find? (·.name = Name.str J "rec")
  let aRec ← b.recOf a
  let MJ := (b.containerAll J).length
  let NJ := (b.containerCtors J).length
  let vN : Name := `_nest_v
  let v : XLevel := .param vN
  let us := b.lps.map Metalean.Export.Level.param
  let ty0 ← instPi Jrec.numParams DsK (instL Jrec.levelParams (v :: usK) Jrec.type)
  let (doms, _) ← splitPis (MJ + NJ) ty0
  let As := paramsAt b.np (MJ + NJ)
  let Ms := (List.range MJ).map fun i => (Metalean.Export.Expr.bvar (MJ + NJ - 1 - i) : X)
  let ms := (List.range NJ).map fun i => (Metalean.Export.Expr.bvar (NJ - 1 - i) : X)
  let body ← padRec b J DsK usK aRec v us As Ms ms []
  pure { name := recPadName a, levelParams := vN :: b.lps, type := mkPis b.pdoms ty0,
         value? := some (mkLams b.pdoms (mkLams doms body)), kind := .defn }

/-- The padded recursors of a block, translated by σ. -/
def Spec.recPads (S : Spec) (b : BlockInfo) : List XConst :=
  b.out.rho.aux.filterMap fun (K, a) => (recPadRaw b K a).map S.sigmaConst


/-- One ι-step of the recursor `r` at the levels `lvls`: when the major premise of `args` is an
application of a constructor with a rule, the rule's right-hand side applied to the parameters,
motives, minors and fields, β-reduced, applied to the remaining arguments. -/
def iotaStep (r : XRec) (lvls : List XLevel) (args : List X) : Option X := do
  let nPMM := r.numParams + r.numMotives + r.numMinors
  let major ← args[nPMM + r.numIndices]?
  match getAppFn major with
  | .const c _ =>
    let rule ← r.rules.find? (·.ctor = c)
    let fields := (getAppArgs major).drop r.numParams
    if fields.length ≠ rule.nfields then none
    let rhs := instL r.levelParams lvls rule.rhs
    pure (mkApps (betaApps rhs (args.take nPMM ++ fields)) (args.drop (nPMM + r.numIndices + 1)))
  | _ => none

/-- β-normal form (fuelled). -/
def betaNF : Nat → X → X
  | 0, e => e
  | fuel + 1, e =>
    match getAppFn e, getAppArgs e with
    | .lam t b, a :: as => betaNF fuel (betaApps (.lam t b) (a :: as))
    | _, [] => match e with
      | .lam t b => .lam (betaNF fuel t) (betaNF fuel b)
      | .forallE t b => .forallE (betaNF fuel t) (betaNF fuel b)
      | .letE t v b => .letE (betaNF fuel t) (betaNF fuel v) (betaNF fuel b)
      | .proj s i x => .proj s i (betaNF fuel x)
      | e => e
    | h, args => mkApps (betaNF fuel h) (args.map (betaNF fuel))

/-- The ι-step on a term whose head is the recursor `r`. -/
def iotaTerm (r : XRec) (e : X) : Option X :=
  match getAppFn e with
  | .const n ls => if n = r.name then iotaStep r ls (getAppArgs e) else none
  | _ => none

/-- δ-unfold the padded recursors `Aux.recPad` of the block (their σ-translated definitions) at
every application, β-reducing the arguments into the body. -/
def unfoldRecPads (S : Spec) (b : BlockInfo) : Nat → X → X
  | 0, e => e
  | fuel + 1, e =>
    let hd := getAppFn e
    let args := getAppArgs e
    let pad : Option XConst := match hd with
      | .const n _ => (S.recPads b).find? (·.name = n)
      | _ => none
    match pad, hd with
    | some ci, .const _ ls =>
      match ci.value? with
      | some v => unfoldRecPads S b fuel
          (betaApps (instL ci.levelParams ls v) (args.map (unfoldRecPads S b fuel)))
      | none => e
    | _, _ =>
      if args.isEmpty then match e with
        | .lam t x => .lam (unfoldRecPads S b fuel t) (unfoldRecPads S b fuel x)
        | .forallE t x => .forallE (unfoldRecPads S b fuel t) (unfoldRecPads S b fuel x)
        | .letE t v x => .letE (unfoldRecPads S b fuel t) (unfoldRecPads S b fuel v)
            (unfoldRecPads S b fuel x)
        | .proj s i x => .proj s i (unfoldRecPads S b fuel x)
        | e => e
      else mkApps (unfoldRecPads S b fuel hd) (args.map (unfoldRecPads S b fuel))

/-- The comparison for the key `K = J.{usK} DsK` with auxiliary type `a`, the container recursor
`Jrec` and the constructor `c` of `J`'s block (`nf` fields, `nidx` indices of its type): both
sides, or `none` if a step does not apply. -/
def iotaSigmaAt (S : Spec) (b : BlockInfo) (K : X) (a : Name) (Jrec : XRec) (c : Name)
    (nf nidx : Nat) : Option (X × X) := do
  let (J, usK, DsK) ← BlockInfo.keyParts K
  let MJ := (b.containerAll J).length
  let NJ := (b.containerCtors J).length
  let V := MJ + NJ + nidx + nf
  let var (i : Nat) : X := .bvar (V - 1 - i)
  let Ds := DsK.map (liftB 0 V)
  let Ms := (List.range MJ).map var
  let ms := (List.range NJ).map fun i => var (MJ + i)
  let is := (List.range nidx).map fun i => var (MJ + NJ + i)
  let fs := (List.range nf).map fun i => var (MJ + NJ + nidx + i)
  let v : XLevel := .param `_iota_v
  let major := mkApps (.const c usK) (Ds ++ fs)
  let src := mkApps (.const Jrec.name (v :: usK)) (Ds ++ Ms ++ ms ++ is ++ [major])
  let fuel := 4 * (xsize src + 64)
  -- target side: σ, δ of `Aux.recPad`, then ι by the translated recursor of `a`
  let aRec ← b.recOf a
  let lhs ← iotaTerm aRec (unfoldRecPads S b fuel (tsig S src))
  -- source side: ι by the container recursor, then σ
  let rhs ← iotaTerm Jrec src
  let _ := J
  pure (betaNF (fuel * 8) lhs, betaNF (fuel * 8) (unfoldRecPads S b fuel (tsig S rhs)))

/-- `iotaSigmaAt` for every key of every block and every constructor of the key's container
block: the list of `(key's auxiliary type, constructor, agreement)`; `none` entries record a step
that did not apply. `recs` are the container recursors (from the environment). -/
def iotaSigmaCheck (S : Spec) (recs : List XRec) : List (Name × Name × Option Bool) :=
  S.blocks.flatMap fun b => b.out.rho.aux.flatMap fun (K, a) =>
    match BlockInfo.keyParts K with
    | none => []
    | some (J, _, _) =>
      (b.containerAll J).flatMap fun J' =>
        match recs.find? (·.name = Name.str J "rec"), b.env.findInd J' with
        | some Jrec, some J'v =>
          if J' = J then
            J'v.ctors.map fun c =>
              let nf := ((b.env.findCtor c).map (·.numFields)).getD 0
              (a, c, (iotaSigmaAt S b K a Jrec c nf J'v.numIndices).map fun (l, r) => decide (l = r))
          else []
        | _, _ => [(a, J', none)]

/-- The check of `iotaSigmaCheck` on every block, with the blocks' container recursors: every
entry agrees. -/
def IotaOK (S : Spec) : Prop :=
  ((iotaSigmaCheck S (S.blocks.flatMap (·.crecs))).all fun e => e.2.2 == some true) = true

instance (S : Spec) : Decidable (IotaOK S) := by unfold IotaOK; infer_instance

/-- An entry of `iotaSigmaCheck`: the key `K` of the block `b` with auxiliary type `a`, its
container `J` (in its own block) with recursor `Jrec`, a constructor `c` of `J`. -/
theorem mem_iotaSigmaCheck {S : Spec} {recs : List XRec} {b : BlockInfo} {K : X} {a J : Name}
    {us : List XLevel} {Ds : List X} {Jrec : XRec} {Jv : XInd} {c : Name}
    (hb : b ∈ S.blocks) (hp : (K, a) ∈ b.out.rho.aux)
    (hk : BlockInfo.keyParts K = some (J, us, Ds)) (hJ : J ∈ b.containerAll J)
    (hr : recs.find? (·.name = Name.str J "rec") = some Jrec) (hv : b.env.findInd J = some Jv)
    (hc : c ∈ Jv.ctors) :
    (a, c, (iotaSigmaAt S b K a Jrec c (((b.env.findCtor c).map (·.numFields)).getD 0)
      Jv.numIndices).map fun (l, r) => decide (l = r)) ∈ iotaSigmaCheck S recs := by
  unfold iotaSigmaCheck
  simp only [List.mem_flatMap]
  refine ⟨b, hb, (K, a), hp, ?_⟩
  simp only [hk]
  rw [List.mem_flatMap]
  refine ⟨J, hJ, ?_⟩
  simp only [hr, hv, ↓reduceIte, List.mem_map]
  exact ⟨c, hc, rfl⟩

end LeanToLambdaBox.Nested
