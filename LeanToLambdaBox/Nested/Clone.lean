import LeanToLambdaBox.Nested.Iota
import LeanToLambdaBox.Nested.Checked
import Mathlib.Data.List.Sort

/- Not a module, though Mathlib is: `allowNonModules` in the lakefile (Lean 4.37). -/

/-!
# The clone table and the pass on closures

`nestElimProg view P` maps the closure `P` (oldest declaration first) to `P'`:

* every nested block of `P` is replaced by its translation (`nestElimChecked`);
* every other declaration `ci` becomes `σ ci` (`Spec.sigmaConst`, same name);
* every clone key `σ` asks for gets a declaration: the definition `c` instantiated at the template
  (`cloneRaw`), abstracted over the block's parameters, then translated by σ (`cloneDecls`). The
  table is computed by a worklist (`buildTable`), bounded by a fuel reported as an error; it is
  finite because the template body of a clone of `c` only mentions declarations older than `c`
  (the dependency graph of a Lean environment is acyclic), which is not used by the pass.

Placement: a clone of `c` for the block `b` goes after `c` and after `b`, clones in the order of
their definitions; `PUnit` (padding) is added first if the closure lacks it.

The result is validated (`NElim`, decided): the block correspondence of every block, σ on every
other declaration, the clone equations, distinct names, and `SpecClosed` (no residual nested
occurrence, no missing clone, no type abstraction applied to a block type at run time).
`nestElim_sound` is therefore immediate; the content is in the decided conditions and in
`nestElimChecked_sound` for the blocks.
-/

namespace LeanToLambdaBox.Nested

open Lean (Name ConstantInfo)

/-! ## Conversion of the closure -/

/-- A Lean declaration in export syntax. -/
def ofConst (ci : ConstantInfo) : Except String XConst := do
  let type ← ofExpr ci.type
  let mk (value? : Option X) (kind : XKind) : XConst :=
    { name := ci.name, levelParams := ci.levelParams, type, value?, kind }
  match ci with
  | .defnInfo v => return mk (some (← ofExpr v.value)) .defn
  | .thmInfo v => return mk (some (← ofExpr v.value)) .thm
  | .opaqueInfo v => return mk (some (← ofExpr v.value)) .opaq
  | .axiomInfo _ => return mk none .ax
  | .quotInfo v => return mk none (.quot (match v.kind with
      | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind))
  | .inductInfo v => return mk none (.induct (← ofInd v))
  | .ctorInfo v => return mk none (.ctor (← ofCtor v))
  | .recInfo v => return mk none (.recursor (← ofRec v))

/-- A declaration of the translated closure. -/
inductive XItem where
  | const (c : XConst)
  | block (o : NestOut)
deriving DecidableEq, Repr, Inhabited

def XItem.names : XItem → List Name
  | .const c => [c.name]
  | .block o => o.types.map (·.name) ++ o.ctors.map (·.name) ++ o.recs.map (·.name)

def XItem.const? : XItem → Option XConst
  | .const c => some c
  | .block _ => none

/-! ## Blocks of a closure -/

/-- The names of the declarations of a nested block: types, constructors, recursors. -/
def BlockInfo.memberNames (b : BlockInfo) : List Name :=
  b.env.recs.map (·.name) ++
    (b.typeNames.flatMap fun T => T :: ((b.env.findInd T).map (·.ctors)).getD [])

def Spec.inBlock (S : Spec) (n : Name) : Bool := S.blocks.any fun b => b.memberNames.contains n

/-- The nested blocks of a closure, translated by the validated pass `nestElimChecked`. -/
def blocksOf (view : Erasure.EnvView) (P : List XConst) : Except String (List BlockInfo) := do
  let mains := P.filterMap fun ci => match ci.kind with
    | .induct v => if 0 < v.numNested ∧ v.all.head? = some v.name then some v else none
    | _ => none
  mains.mapM fun v => do
    let (env, out) ← match nestElimChecked view v.name with
      | .ok r => pure r
      | .error e => throw (match e with
        | .failed m => m
        | _ => s!"nestElim on {v.name} failed")
    let some (pdoms, _) := splitPis v.numParams v.type | throw "block parameters"
    let Js := (out.rho.aux.filterMap fun (K, _) => (BlockInfo.keyParts K).map (·.1)).eraseDups
    let crecs ← Js.filterMapM fun J => match view.find? (Name.str J "rec") with
      | some (.recInfo r) => some <$> ofRec r
      | _ => pure none
    pure { main := v.name, env, out, lps := v.levelParams, pdoms, crecs }

/-! ## Clones -/

/-- K-reduction of the `Eq` eliminators whose index is syntactically the base point:
`@Eq.ndrec A a M m a h rest ↦ m rest` and `@Eq.rec A a M m a h rest ↦ m rest` (Lean's kernel
reduces `Eq.rec` by K when the indices agree, so this is a definitional step). Used on clone
bodies, where instantiating `α = α'` at one type makes the transport trivial (`List.noConfusion`).
Fuelled by the size. -/
def kred : Nat → X → X
  | 0, e => e
  | fuel + 1, e =>
    let hd := getAppFn e
    let args := getAppArgs e
    let isEqElim := match hd with
      | .const n _ => n == ``Eq.ndrec || n == ``Eq.rec
      | _ => false
    if isEqElim && 6 ≤ args.length && args[1]? == args[4]? then
      kred fuel (mkApps (args.getD 3 (.bvar 0)) (args.drop 6))
    else if args.isEmpty then
      match e with
      | .lam t b => .lam (kred fuel t) (kred fuel b)
      | .forallE t b => .forallE (kred fuel t) (kred fuel b)
      | .letE t v b => .letE (kred fuel t) (kred fuel v) (kred fuel b)
      | .proj s i x => .proj s i (kred fuel x)
      | e => e
    else mkApps (kred fuel hd) (args.map (kred fuel))

/-- The template instance of a clone key, before σ: level parameters, type, value. -/
def cloneRaw (S : Spec) (key : CloneKey) : Option XConst := do
  let b ← S.blocks[key.blk]?
  let ci ← S.consts.find? (·.name = key.c)
  let value ← ci.value?
  let ty ← instPartial true 0 key.tmpl (instL ci.levelParams key.ws ci.type)
  let val ← instPartial false 0 key.tmpl (instL ci.levelParams key.ws value)
  let extras := (List.range key.nextra).map extraLevelName
  let val := kred (2 * xsize val + 2) val
  -- `Aux.casesOn`: the motive level first, named as the translated recursor's
  match auxCasesOf b key with
  | some a =>
    let m := ((b.recOf a).bind (·.levelParams.head?)).getD (extraLevelName 0)
    let ren := instL [extraLevelName 0] [.param m]
    pure { name := key.c, levelParams := m :: b.lps, type := ren (mkPis b.pdoms ty),
           value? := some (ren (mkLams b.pdoms val)), kind := ci.kind }
  | none =>
    pure { name := key.c, levelParams := b.lps ++ extras, type := mkPis b.pdoms ty,
           value? := some (mkLams b.pdoms val), kind := ci.kind }

/-- The template instance of an inductive clone key under the name `n`, before σ: the family, its
constructors (`I.c ↦ n.c`) and its recursor (`n.rec`; the recursor's own levels renamed
`_nest_m.i`), with the block's parameters and the kept parameters first. -/
def indCloneRaws (S : Spec) (key : CloneKey) (n : Name) : Option (List XConst) := do
  let b ← S.blocks[key.blk]?
  let ci ← S.consts.find? (·.name = key.c)
  let .induct v := ci.kind | none
  let extras := (List.range key.nextra).map extraLevelName
  let lps' := b.lps ++ extras
  let nKept := (key.tmpl.filter Option.isNone).length
  let np' := b.np + nKept + (v.numParams - key.tmpl.length)
  let ren (c : Name) : Name := c.replacePrefix v.name n
  let inst (lpsSrc : List Name) (wsSrc : List XLevel) (isPi : Bool) (e : X) : Option X :=
    instPartial isPi 0 key.tmpl (instL lpsSrc wsSrc e)
  let ty ← inst v.levelParams key.ws true v.type
  let ind : XInd := XInd.mk n lps' (mkPis b.pdoms ty) np' v.numIndices [n] (v.ctors.map ren) 0
  let ctors ← v.ctors.mapM fun c => do
    let cc ← S.consts.find? (·.name = c)
    let .ctor cv := cc.kind | none
    let t ← inst v.levelParams key.ws true cv.type
    let x : XCtor := XCtor.mk (ren c) lps' (mkPis b.pdoms t) n cv.cidx np' cv.numFields
    pure (XConst.mk x.name lps' x.type none (.ctor x))
  let rc ← S.consts.find? (·.name = Name.str v.name "rec")
  let .recursor rv := rc.kind | none
  let d := rv.levelParams.length - v.levelParams.length
  let mNames := (List.range d).map fun i => Name.str `_nest_m (toString i)
  let recLps := mNames ++ lps'
  let recWs := mNames.map Metalean.Export.Level.param ++ key.ws
  let rty ← inst rv.levelParams recWs true rv.type
  let rules ← rv.rules.mapM fun r => do
    let rhs ← inst rv.levelParams recWs false r.rhs
    pure (XRule.mk (ren r.ctor) r.nfields (mkLams b.pdoms rhs))
  let xr : XRec := XRec.mk (Name.str n "rec") recLps (mkPis b.pdoms rty) [n] np' rv.numIndices
    rv.numMotives rv.numMinors rules rv.k
  pure ([XConst.mk n lps' ind.type none (.induct ind)] ++ ctors ++
    [XConst.mk xr.name recLps xr.type none (.recursor xr)])

/-- The template instances of a table entry, before σ: one declaration for a definition or a
theorem, the family with its constructors and recursor for an inductive. -/
def cloneRaws (S : Spec) (key : CloneKey) (n : Name) : Option (List XConst) :=
  match ((S.consts.find? (·.name = key.c)).map (·.kind) : Option XKind) with
  | some (.induct _) => indCloneRaws S key n
  | _ => (cloneRaw S key).map fun raw => [{ raw with name := n }]

/-- `Aux.recPad` δ-unfolded and the result β-normalised: the value of `Aux.casesOn` in the shape
of Lean's `casesOn` (`Aux.rec` with the own minors `fun fs ihs => m fs`). -/
def inlineRecPads (S : Spec) (b : BlockInfo) (e : X) : X :=
  let fuel := 4 * xsize e + 64
  betaNF (8 * fuel) (unfoldRecPads S b fuel e)

/-- The clone declarations of a table entry: σ of the template instances; for `Aux.casesOn`,
`Aux.recPad` inlined. -/
def cloneDecls (S : Spec) (key : CloneKey) (n : Name) : Option (List XConst) :=
  (cloneRaws S key n).map (·.map fun raw =>
    let ci := S.sigmaConst raw
    match S.blocks[key.blk]? with
    | some b => if (auxCasesOf b key).isSome then
        { ci with value? := (inlineRecPads S b ·) <$> ci.value? } else ci
    | none => ci)

/-- The clone declarations of a table entry are in `P'`. -/
def cloneIn (S : Spec) (P' : List XItem) (p : CloneKey × Name) : Bool :=
  match cloneDecls S p.1 p.2 with
  | some cis => cis.all fun ci => P'.contains (.const ci)
  | none => false

/-- The name of a new clone: `Aux.casesOn` for the `casesOn` of a container at a key (its motive
level first, as in Lean's `casesOn`; see `ruleClone`), else `c._nestN`, fresh. -/
def cloneName (S : Spec) (taken : List Name) (key : CloneKey) : Name :=
  let cases : Option Name := do
    let b ← S.blocks[key.blk]?
    let a ← auxCasesOf b key
    let n := Name.str a "casesOn"
    if taken.contains n then none else some n
  match cases with
  | some n => n
  | none =>
    let cand (i : Nat) := Name.str key.c ("_nest" ++ toString i)
    match (List.range 1000).find? (fun i => !taken.contains (cand i)) with
    | some i => cand i
    | none => cand 1000

/-- The clone keys σ asks for on the declarations of `P` (outside the blocks) and on the clones. -/
def Spec.missing (S : Spec) : List CloneKey :=
  let ofConst (ci : XConst) : List CloneKey :=
    tsigMissing S ci.type ++ (ci.value?.map (tsigMissing S)).getD [] ++ match ci.kind with
      | .induct v => tsigMissing S v.type
      | .ctor v => tsigMissing S v.type
      | .recursor v => tsigMissing S v.type ++ v.rules.flatMap fun r => tsigMissing S r.rhs
      | _ => []
  let own := (S.consts.filter fun ci => !S.inBlock ci.name).flatMap ofConst
  let fromClones := S.clones.flatMap fun (k, n) =>
    ((cloneRaws S k n).map (·.flatMap ofConst)).getD []
  (own ++ fromClones).eraseDups

/-- The worklist: add a name for every missing key until none is missing. -/
def buildTable : Nat → Spec → Except String Spec
  | 0, _ => throw "nestElim: clone table fuel"
  | fuel + 1, S =>
    match S.missing.filter fun k => !(S.clones.any (·.1 == k)) with
    | [] => pure S
    | new =>
      let taken0 := S.consts.map (·.name) ++ S.clones.map (·.2) ++
        S.blocks.flatMap (fun b => (XItem.block b.out).names ++
          b.out.rho.aux.map fun p => recPadName p.2)
      let (_, table) := new.foldl (fun (acc : List Name × List (CloneKey × Name)) k =>
        let n := cloneName S acc.1 k
        (n :: acc.1, acc.2 ++ [(k, n)])) (taken0, S.clones)
      buildTable fuel { S with clones := table }

/-! ## `SpecClosed` -/

def isInductKind : XKind → Bool
  | .induct _ => true
  | _ => false

/-- Strip leading `λ` and `∀` binders. -/
def stripBinders : X → X
  | .lam _ b => stripBinders b
  | .forallE _ b => stripBinders b
  | e => e

/-- Equality of terms up to the levels of sorts and constants. -/
def eqUpToLevels : X → X → Bool
  | .sort _, .sort _ => true
  | .const n _, .const n' _ => decide (n = n')
  | .app f a, .app f' a' => eqUpToLevels f f' && eqUpToLevels a a'
  | .lam t b, .lam t' b' => eqUpToLevels t t' && eqUpToLevels b b'
  | .forallE t b, .forallE t' b' => eqUpToLevels t t' && eqUpToLevels b b'
  | .letE t v b, .letE t' v' b' => eqUpToLevels t t' && eqUpToLevels v v' && eqUpToLevels b b'
  | .proj s i x, .proj s' i' x' => decide (s = s') && decide (i = i') && eqUpToLevels x x'
  | e, e' => decide (e = e')

/-- No node of `e` is a nested occurrence, a container constructor or recursor at a key, and no
β-redex or local variable is applied to a type argument that mentions a type of a nested block
(a type abstraction applied at run time to an argument that may create a nested occurrence). A
type argument is one whose head after its binders is a sort or an inductive type of the
closure. A β-redex whose head is the δ-unfolding of a `casesOn` of the table `S.cases` (an
instance of a translated body, `ruleCases`) is exempt. -/
def closedTerm (S : Spec) (e : X) : Bool :=
  S.blocks.all (fun b => !hasKeyHit b (xsize e + 1) e) && go (xsize e + 1) e
where
  isType (a : X) : Bool := match getAppFn (stripBinders a) with
    | .sort _ => true
    | .const n _ => S.consts.any fun c => c.name == n && isInductKind c.kind
    | _ => false
  bad (args : List X) : Bool :=
    S.blocks.any fun b => args.any fun a => mentions b.typeNames a && isType a
  go : Nat → X → Bool
    | 0, _ => true
    | fuel + 1, e =>
      let here := match getAppFn e with
        | .lam .. => !(bad (getAppArgs e)) ||
            S.cases.any fun p => eqUpToLevels p.2.2 (getAppFn e)
        | .bvar _ => !(bad (getAppArgs e))
        | _ => true
      here && match e with
        | .app f a => go fuel f && go fuel a
        | .lam t x | .forallE t x => go fuel t && go fuel x
        | .letE t v x => go fuel t && go fuel v && go fuel x
        | .proj _ _ x => go fuel x
        | _ => true

/-- `SpecClosed`: every translated declaration outside the blocks is closed, and σ asks for no
clone that the table lacks. -/
def SpecClosed (S : Spec) (P' : List XItem) : Prop :=
  (P'.all fun
    | .const ci => closedTerm S ci.type &&
        (ci.kind == .thm || (ci.value?.map (closedTerm S)).getD true)
    | .block _ => true) = true ∧ S.missing = []

instance (S : Spec) (P' : List XItem) : Decidable (SpecClosed S P') := by
  unfold SpecClosed; infer_instance

/-- The keys' arguments are in the block's parameter context (no loose index `≥ np`). -/
def keysInCtx (b : BlockInfo) : Bool :=
  b.out.rho.aux.all fun p => match BlockInfo.keyParts p.1 with
    | some (_, _, Ds) => Ds.all (looseBelow b.np ·)
    | none => true

/-! ## The specification -/

/-- The translated closure's constants. -/
def consts' (P' : List XItem) : List XConst := P'.filterMap XItem.const?

/-- `NElim P P' S`: `P'` is σ of `P` with the clone table of `S`. -/
structure NElim (P : List XConst) (P' : List XItem) (S : Spec) : Prop where
  consts : S.consts = P
  blocks : ∀ b ∈ S.blocks, BlockCorr b.env b.main b.out ∧ XItem.block b.out ∈ P'
  recPads : ∀ b ∈ S.blocks, ∀ ci ∈ S.recPads b, XItem.const ci ∈ P'
  decls : ∀ ci ∈ P, S.inBlock ci.name = false → XItem.const (S.sigmaConst ci) ∈ P'
  clones : ∀ p ∈ S.clones, cloneIn S P' p = true
  names : (P'.flatMap XItem.names).Nodup
  specClosed : SpecClosed S P'
  /-- The ι-rules of the container recursors at the keys agree with the translated ones up to β
  (`iotaSigmaCheck`, `Iota.lean`). -/
  iota : IotaOK S
  /-- The keys are in the parameter context (`MatchSound.lean` reads the rules' hits with it). -/
  keys : ∀ b ∈ S.blocks, keysInCtx b = true

instance (P : List XConst) (P' : List XItem) (S : Spec) : Decidable (NElim P P' S) :=
  decidable_of_iff (S.consts = P ∧
      (∀ b ∈ S.blocks, BlockCorr b.env b.main b.out ∧ XItem.block b.out ∈ P') ∧
      (∀ b ∈ S.blocks, ∀ ci ∈ S.recPads b, XItem.const ci ∈ P') ∧
      (∀ ci ∈ P, S.inBlock ci.name = false → XItem.const (S.sigmaConst ci) ∈ P') ∧
      (∀ p ∈ S.clones, cloneIn S P' p = true) ∧
      (P'.flatMap XItem.names).Nodup ∧ SpecClosed S P' ∧ IotaOK S ∧
      ∀ b ∈ S.blocks, keysInCtx b = true)
    ⟨fun ⟨a, b, c, d, e, f, g, i, j⟩ => ⟨a, b, c, d, e, f, g, i, j⟩,
     fun ⟨a, b, c, d, e, f, g, i, j⟩ => ⟨a, b, c, d, e, f, g, i, j⟩⟩

/-! ## The pass -/

/-- Assemble `P'` (oldest first): the translated declarations at their positions, each block at
its first member, clones after their definition and their block. -/
def assembleItems (S : Spec) (P : List XConst) :
    Except String (List ((Nat × Nat × Nat) × XItem)) := do
  let pos (n : Name) : Nat := (P.findIdx? (·.name = n)).getD 0
  let blockPos (b : BlockInfo) : Nat :=
    (b.memberNames.map pos).foldl min (P.length)
  let consts : List ((Nat × Nat × Nat) × XItem) := P.filterMap fun ci =>
    if S.inBlock ci.name then none else some ((pos ci.name, 0, 0), .const (S.sigmaConst ci))
  let blocks : List ((Nat × Nat × Nat) × XItem) :=
    S.blocks.map fun b => ((blockPos b, 0, 0), .block b.out)
  let pads : List ((Nat × Nat × Nat) × XItem) :=
    S.blocks.flatMap fun b => (S.recPads b).zipIdx.map fun (ci, i) =>
      ((blockPos b, 0, i + 1), .const ci)
  let clones ← S.clones.zipIdx.mapM fun ((k, n), i) => do
    let some cis := cloneDecls S k n | throw s!"nestElim: clone {k.c}"
    let some b := S.blocks[k.blk]? | throw "nestElim: clone block"
    pure (cis.zipIdx.map fun (ci, j) =>
      ((max (pos k.c) (blockPos b), pos k.c + 1, 1000 * i + j), XItem.const ci))
  pure (consts ++ blocks ++ pads ++ clones.flatten)

/-- The order of `P'`: by position, then by the secondary keys. -/
def itemLe (x y : (Nat × Nat × Nat) × XItem) : Bool :=
  x.1.1 < y.1.1 || (x.1.1 = y.1.1 && (x.1.2.1 < y.1.2.1 ||
    (x.1.2.1 = y.1.2.1 && x.1.2.2 ≤ y.1.2.2)))

/-- Assemble `P'` (oldest first): the translated declarations at their positions, each block at
its first member, clones after their definition and their block. The items are sorted by
insertion (`List.insertionSort`, structural recursion, which the kernel evaluates). -/
def assemble (S : Spec) (P : List XConst) : Except String (List XItem) :=
  (fun all => (all.insertionSort (itemLe · ·)).map (·.2)) <$> assembleItems S P

theorem mapM_except_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → ∀ x ∈ l, ∃ y ∈ r, f x = .ok y
  | [], _, _, x, hx => by simp at hx
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases ha : f a with
    | error e => simp [ha] at h
    | «ok» y =>
      simp only [ha] at h
      cases hl : l.mapM f with
      | error e => simp [hl] at h
      | «ok» ys =>
        simp only [hl, Except.ok.injEq] at h
        subst h
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨y, by simp, ha⟩
        · obtain ⟨z, hz, hfz⟩ := mapM_except_ok hl x hx
          exact ⟨z, by simp [hz], hfz⟩

/-- **The membership components of `NElim` hold by construction**: every translated declaration,
block, padded recursor and clone declaration is in the assembled `P'`. -/
theorem assemble_mem {S : Spec} {P : List XConst} {Q : List XItem} (h : assemble S P = .ok Q) :
    (∀ ci ∈ P, S.inBlock ci.name = false → XItem.const (S.sigmaConst ci) ∈ Q) ∧
    (∀ b ∈ S.blocks, XItem.block b.out ∈ Q) ∧
    (∀ b ∈ S.blocks, ∀ ci ∈ S.recPads b, XItem.const ci ∈ Q) ∧
    (∀ p ∈ S.clones, cloneIn S Q p = true) := by
  unfold assemble at h
  cases ha : assembleItems S P with
  | error e => simp [ha, Functor.map, Except.map] at h
  | «ok» all =>
    simp only [ha, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    have mem : ∀ q ∈ all, q.2 ∈ (all.insertionSort (itemLe · ·)).map (·.2) := fun q hq =>
      List.mem_map.mpr ⟨q, (List.perm_insertionSort _ all).mem_iff.mpr hq, rfl⟩
    unfold assembleItems at ha
    simp only [bind, Except.bind, pure, Except.pure] at ha
    split at ha
    · cases ha
    · rename_i cl hcl
      simp only [Except.ok.injEq] at ha
      subst ha
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ci hci hb
        refine mem (((P.findIdx? (·.name = ci.name)).getD 0, 0, 0), .const (S.sigmaConst ci))
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_filterMap.mpr ⟨ci, hci, ?_⟩))))
        simp [hb]
      · intro b hb
        exact mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨b, hb, rfl⟩))))
      · intro b hb ci hci
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hci
        exact mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨b, hb, List.mem_map.mpr ⟨(ci, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, rfl⟩⟩)))
      · intro p hp
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
        obtain ⟨y, hy, hfy⟩ := mapM_except_ok hcl (p, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
        unfold cloneIn
        cases hcd : cloneDecls S p.1 p.2 with
        | none => simp [hcd] at hfy
        | some cis =>
          simp only [hcd] at hfy
          split at hfy
          · rename_i b _
            simp only [Except.ok.injEq] at hfy
            subst hfy
            dsimp only
            simp only [List.all_eq_true, List.contains_iff_mem]
            intro ci hci
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hci
            exact mem _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨_, hy,
              List.mem_map.mpr ⟨(ci, j), List.mk_mem_zipIdx_iff_getElem?.mpr hj, rfl⟩⟩))
          · cases hfy

/-- The components of `NElim` that the pass decides; the others hold by construction
(`assemble_mem`). -/
structure NElimChecked (P' : List XItem) (S : Spec) : Prop where
  blocks : ∀ b ∈ S.blocks, BlockCorr b.env b.main b.out
  names : (P'.flatMap XItem.names).Nodup
  specClosed : SpecClosed S P'
  iota : IotaOK S
  keys : ∀ b ∈ S.blocks, keysInCtx b = true

instance (P' : List XItem) (S : Spec) : Decidable (NElimChecked P' S) :=
  decidable_of_iff ((∀ b ∈ S.blocks, BlockCorr b.env b.main b.out) ∧
      (P'.flatMap XItem.names).Nodup ∧ SpecClosed S P' ∧ IotaOK S ∧
      ∀ b ∈ S.blocks, keysInCtx b = true)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- `NElim` from the decided components and the construction of `P'`. -/
theorem nelim_of {S : Spec} {P : List XConst} {P' : List XItem} (ha : assemble S P = .ok P')
    (hc : S.consts = P) (hd : NElimChecked P' S) : NElim P P' S := by
  obtain ⟨hdecl, hblk, hpad, hcl⟩ := assemble_mem ha
  exact ⟨hc, fun b hb => ⟨hd.blocks b hb, hblk b hb⟩, hpad, hdecl, hcl, hd.names, hd.specClosed,
    hd.iota, hd.keys⟩

theorem buildTable_consts : ∀ (n : Nat) (S S' : Spec), buildTable n S = .ok S' →
    S'.consts = S.consts ∧ S'.blocks = S.blocks
  | 0, S, S', h => by simp [buildTable] at h
  | n + 1, S, S', h => by
    unfold buildTable at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨rfl, rfl⟩
    · have := buildTable_consts n _ S' h
      exact this

/-! ## The `casesOn` table -/

/-- The table of `Spec.cases`: for each type `T` of a nested block whose `T.casesOn` is a
definition of the closure, its name, level parameters and σ of its body (under `S`, before the
table is added). -/
def casesTable (S : Spec) : List (Name × List Name × X) :=
  S.blocks.flatMap fun b => b.typeNames.filterMap fun T =>
    match S.consts.find? (·.name = Name.str T "casesOn") with
    | some ci => match ci.kind, ci.value? with
      | .defn, some body => some (ci.name, ci.levelParams, tsig S body)
      | _, _ => none
    | none => none

/-- `PUnit`, `PUnit.unit`, `PUnit.rec` from the view, if the closure lacks them. -/
def withPUnit (view : Erasure.EnvView) (P : List XConst) : Except String (List XConst) := do
  if P.any (·.name = ``PUnit) then return P
  let names := [``PUnit, ``PUnit.unit, ``PUnit.rec]
  let cs ← names.mapM fun n => match view.find? n with
    | some ci => ofConst ci
    | none => throw s!"nestElim: {n} not in the environment"
  pure (cs ++ P)

/-- The pass σ on a closure (oldest declaration first): the translated closure and the term
pass's environment (blocks and clone table). -/
def nestElimProg (view : Erasure.EnvView) (P0 : List XConst) :
    Except String (List XItem × Spec) := do
  let P ← withPUnit view P0
  let blocks ← blocksOf view P
  let S0 ← buildTable 1000 { blocks, consts := P, clones := [] }
  let S := { S0 with cases := casesTable S0 }
  let P' ← assemble S P
  if decide (NElimChecked P' S) then pure (P', S)
  else
    let why := if !(decide (SpecClosed S P')) then "SpecClosed fails"
      else if !(decide (IotaOK S)) then "the iota-rules of a container recursor disagree"
      else if !(decide ((P'.flatMap XItem.names).Nodup)) then "names not distinct"
      else "the correspondence fails"
    throw s!"nestElim: validation: {why}"

/-- The pass on a Lean closure. -/
def nestElimP (view : Erasure.EnvView) (P : List ConstantInfo) :
    Except Erasure.EraseError (List XItem × Spec) :=
  match P.mapM ofConst >>= fun xs => nestElimProg view xs with
  | .ok r => .ok r
  | .error m => .error (.failed m)

/-- The closure the pass ran on: the input with `PUnit` added if missing. -/
theorem nestElimProg_sound {view : Erasure.EnvView} {P0 : List XConst} {P' : List XItem}
    {S : Spec} (h : nestElimProg view P0 = .ok (P', S)) :
    withPUnit view P0 = .ok S.consts ∧ NElim S.consts P' S := by
  unfold nestElimProg at h
  cases hP : withPUnit view P0 with
  | error e => simp [hP] at h <;> cases h
  | «ok» P =>
    simp only [hP, bind, Except.bind] at h
    cases hb : blocksOf view P with
    | error e => simp [hb] at h <;> cases h
    | «ok» blocks =>
      simp only [hb] at h
      cases ht : buildTable 1000 { blocks, consts := P, clones := [] } with
      | error e => simp [ht] at h <;> cases h
      | «ok» S0 =>
        simp only [ht] at h
        cases ha : assemble { S0 with cases := casesTable S0 } P with
        | error e => simp [ha] at h <;> cases h
        | «ok» Q =>
          simp only [ha] at h
          by_cases hd : NElimChecked Q { S0 with cases := casesTable S0 }
          · simp only [hd, decide_true, ite_true, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hc : ({ S0 with cases := casesTable S0 } : Spec).consts = P :=
              (buildTable_consts _ _ _ ht).1
            have hn := nelim_of (S := { S0 with cases := casesTable S0 }) ha hc hd
            have hc0 : S0.consts = P := hc
            refine ⟨by rw [hc], ?_⟩
            exact (congrArg (fun P => NElim P Q { S0 with cases := casesTable S0 }) hc0).mpr hn
          · exfalso
            revert h
            simp only [hd, decide_false, Bool.false_eq_true, ite_false]
            repeat (first | split | simp [throw, throwThe, MonadExceptOf.throw])

/-- Soundness of the pass on a Lean closure: the result satisfies `NElim` for the converted
closure (with `PUnit` added if missing); every block also satisfies `BlockCorr`. -/
theorem nestElim_sound {view : Erasure.EnvView} {P : List ConstantInfo} {P' : List XItem}
    {S : Spec} (h : nestElimP view P = .ok (P', S)) :
    ∃ xs, P.mapM ofConst = .ok xs ∧ withPUnit view xs = .ok S.consts ∧ NElim S.consts P' S := by
  unfold nestElimP at h
  cases hx : P.mapM ofConst with
  | error e => simp [hx, bind, Except.bind] at h
  | «ok» xs =>
    simp only [hx, bind, Except.bind] at h
    split at h
    · rename_i r hr
      cases h
      exact ⟨xs, rfl, nestElimProg_sound hr⟩
    · cases h

/-- **ι-rules of the container recursors under σ**, at the level of terms, for the result
of the pass: for every key `J Ds` of every block, with auxiliary type `a`, and every constructor
`c` of the container `J`, σ followed by δ of `Aux.recPad` and the translated recursor's ι-rule
agrees up to β with the container recursor's ι-rule followed by σ (on the symbolic source term of
`iotaSigmaAt`). -/
theorem iota_sigma_container {P : List XConst} {P' : List XItem} {S : Spec} (h : NElim P P' S)
    {b : BlockInfo} {K : X} {a J : Name} {us : List XLevel} {Ds : List X} {Jrec : XRec}
    {Jv : XInd} {c : Name}
    (hb : b ∈ S.blocks) (hp : (K, a) ∈ b.out.rho.aux)
    (hk : BlockInfo.keyParts K = some (J, us, Ds)) (hJ : J ∈ b.containerAll J)
    (hr : (S.blocks.flatMap (·.crecs)).find? (·.name = Name.str J "rec") = some Jrec)
    (hv : b.env.findInd J = some Jv) (hc : c ∈ Jv.ctors) :
    ∃ l r, iotaSigmaAt S b K a Jrec c (((b.env.findCtor c).map (·.numFields)).getD 0)
      Jv.numIndices = some (l, r) ∧ l = r := by
  have hall := h.iota
  unfold IotaOK at hall
  have he := List.all_eq_true.mp hall _ (mem_iotaSigmaCheck hb hp hk hJ hr hv hc)
  simp only [beq_iff_eq] at he
  cases hs : iotaSigmaAt S b K a Jrec c (((b.env.findCtor c).map (·.numFields)).getD 0)
      Jv.numIndices with
  | none => simp [hs] at he
  | some p =>
    obtain ⟨l, r⟩ := p
    simp only [hs, Option.map_some, Option.some.injEq, decide_eq_true_eq] at he
    exact ⟨l, r, rfl, he⟩

/-! ## Export to Metalean -/

/-- A Nat literal `n ≤ 4096` written in unary (`Nat.succ (… Nat.zero)`), the kernel's reading of a
literal; larger literals are kept (Metalean declines literals). Used by the tests' export only. -/
def expandLits : X → X
  | .natLit n => if n ≤ 4096 then
      (List.range n).foldl (fun e _ => .app (.const ``Nat.succ []) e) (.const ``Nat.zero [])
    else .natLit n
  | .app f a => .app (expandLits f) (expandLits a)
  | .lam t b => .lam (expandLits t) (expandLits b)
  | .forallE t b => .forallE (expandLits t) (expandLits b)
  | .letE t v b => .letE (expandLits t) (expandLits v) (expandLits b)
  | .proj s i e => .proj s i (expandLits e)
  | e => e

/-- The translated closure as Metalean's export declarations (oldest first). Theorems are loaded
as axioms when `thmAsAxiom` (their values are not part of the program); recursors are omitted
(Metalean generates them from the block); an inductive block is emitted at its first type. -/
def toMetaleanDecls (P' : List XItem) (thmAsAxiom : Bool := true) (lits : Bool := true) :
    List Metalean.Export.Decl :=
  let ex (e : X) : X := if lits then expandLits e else e
  let cs := consts' P'
  let ind (n : Name) : Option XInd := cs.findSome? fun c => match c.kind with
    | .induct v => if v.name = n then some v else none
    | _ => none
  let ctor (n : Name) : Option XCtor := cs.findSome? fun c => match c.kind with
    | .ctor v => if v.name = n then some v else none
    | _ => none
  P'.filterMap fun
    | .block o => some (toMetalean o)
    | .const c =>
      let cd : Metalean.Export.ConstantDecl :=
        { name := c.name, levelParams := c.levelParams, type := ex c.type }
      match c.kind, c.value? with
      | .defn, some v => some (.def cd (ex v) .safe (.regular 0))
      | .thm, some v => some (if thmAsAxiom then .axiom cd false else .theorem cd (ex v))
      | .opaq, some v => some (.opaque cd (ex v) false)
      | .ax, _ => some (.axiom cd false)
      | .quot k, _ => some (.quot cd k)
      | .induct v, _ =>
        if v.all.head? = some v.name then
          let ts := v.all.filterMap ind
          some (.inductive
            (ts.map fun t =>
              ({ name := t.name, levelParams := t.levelParams, type := t.type,
                 numParams := t.numParams, numIndices := t.numIndices, ctors := t.ctors,
                 numNested := t.numNested, isUnsafe := false } : Metalean.Export.InductiveType))
            ((ts.flatMap (·.ctors)).filterMap ctor |>.map fun c =>
              ({ name := c.name, levelParams := c.levelParams, type := c.type } :
                Metalean.Export.Constructor))
            (ts.map fun t => Name.str t.name "rec"))
        else none
      | _, _ => none

/-- Metalean's checker on a list of declarations: `none` if all are accepted, else the name of
the first rejected one and the failure. -/
def metaleanCheckAll (ds : List Metalean.Export.Decl) :
    Option (Name × Metalean.Failure) :=
  let r := ds.foldlM (fun st d => match Metalean.Frontend.Slow.step st d with
    | .ok st => (Except.ok st : Except (Name × Metalean.Failure) _)
    | .error f => Except.error (d.name, f)) Metalean.Frontend.Slow.State.initial
  match r with
  | .ok _ => none
  | .error e => some e

end LeanToLambdaBox.Nested
