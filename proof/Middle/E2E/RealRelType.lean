import Middle.E2E.RealRelGen

/-!
# Types of the user, inside a proof

`addType ns T` makes, for a type `T` without indices whose parameters are types, what the evaluator (`RealRelEval.lean`) needs. Lean proves a theorem in its own
thread, and there no inductive type can be declared. So the relation "this term represents this value" is not an inductive type as with `#real_type`, but a
definition by recursion on `T`, with the same rules as theorems. For the parameters `p` all of these take representations `E : Rep P p`, so they are made once for
`T α` at all `α`, and at the levels of `T`:

* `ns.RepR.T E w x`, its rules `ns.RepR.T.c` for each constructor `c`, and `ns.RepR.T.casesOn`. `ns.Rep.T E`: the representation.
* for a type with recursion, **`ns.RepR.T.recR`**: the recursor of `T` in the source, for a relation `Q` on the results; and `ns.RepB.T`: the values at the smaller
  arguments, which `T.below` has. `T.below` and `T.brecOn` are definitions with `T.rec`, so they need nothing more.

The code of a constructor has levels and type arguments of the source. They may be any values, since no result depends on them.
A field is a number, a value of `T`, of a parameter or of an earlier type, or a list of numbers, of a parameter or of an earlier type.
An imported notation has the token `$(`, so each part of a quotation has a name here.
-/

set_option autoImplicit false

namespace KleeneReal.Gen
open Lean Meta Elab Command

abbrev Var := Lean.Ident

/-- A constructor: its rule, its code, its value; the levels and type arguments of the code, with their types; for each field the names of its source value and its
value, and the relation; the recursive fields. -/
structure Rule where
  rule : Var
  code : Term
  value : Term
  hd : List (Var × Term)
  ws : List Var
  ys : List Var
  rels : List Term
  recs : List Nat

def nm (s : String) (i : Nat) : Var := mkIdent (.mkSimple s!"{s}{i}")
def terms (xs : List Var) : List Term := xs.map (⟨·.raw⟩)
def alls (xs : List Var) (t : Term) (b : Term) : CommandElabM Term := xs.foldrM (fun x b => `(∀ $x:ident : $t, $b)) b
def allsH (xs : List Var) (b : Term) : CommandElabM Term := xs.foldrM (fun x b => `(∀ $x:ident, $b)) b
def arrows (hs : List Term) (b : Term) : CommandElabM Term := hs.foldrM (fun h b => `($h → $b)) b
def funs (xs : List Var) (b : Term) : CommandElabM Term := xs.foldrM (fun x b => `(fun $x:ident => $b)) b
def listQ (xs : List Term) : CommandElabM Term := do xs.foldrM (fun x l => `(List.cons $x $l)) (← `(List.nil))
def appQ (f : Term) (xs : List Term) : CommandElabM Term := xs.foldlM (fun f x => `(Lean.Expr.app $f $x)) f
def anon (xs : List Term) : CommandElabM Term := let xs := xs.toArray; `(⟨$xs,*⟩)

def Rule.hs (r : Rule) : List Var := (List.range r.ws.length).map (nm "h")
/-- The arguments of the rule, after the parameters: the last ones are the proof that the code is a value, and those for the fields. -/
def Rule.args (r : Rule) (hv : Var) : List Term := terms (r.hd.map (·.1) ++ r.ws ++ r.ys ++ hv :: r.hs)
/-- `∀` over the parts of the code. -/
def Rule.all (r : Rule) (b : Term) : CommandElabM Term := do
  r.hd.foldrM (fun (x, t) b => `(∀ $x:ident : $t, $b)) (← alls r.ws (← `(Lean.Expr)) b)

/-- The representation for the type `t` of a field, if there is one. `ps`: the parameters with their representations. -/
partial def fieldRep (ns : Name) (ps : List (Lean.Expr × Term)) (t : Lean.Expr) : MetaM (Option Term) := do
  let t ← whnfR t
  if let some E := ps.lookup t then return E
  let .const c _ := t.getAppFn | return none
  let some as := (← t.getAppArgs.toList.mapM (fieldRep ns ps)).mapM id | return none
  let id := fun (n : Name) => mkIdent (`_root_ ++ ns ++ n)
  let (natD, listD, r, args) := (id `natD, id `listD, id (`Rep ++ c), as.toArray)
  if c == ``Nat then return some (← `(Rep.nat (NatDecls.ctors $natD)))
  if c == ``List then return some (← `(Rep.list (ListDecls.nil $listD) (ListDecls.cons $listD) $args*))
  if (← getEnv).contains (ns ++ `Rep ++ c) then return some (← `($r $args*)) else return none

/-- Whether `addType` is for this type: no indices, and it and its parameters are types. -/
def isDataType (iv : InductiveVal) : Bool := iv.numIndices == 0 && go iv.type where
  go : Lean.Expr → Bool
    | .forallE _ (.sort (.succ _)) b _ => go b
    | .sort l => l.isNeverZero
    | _ => false

def addType (ns T : Name) : CommandElabM Unit := do
  let .inductInfo iv ← liftCoreM (getConstInfo T) | throwError "{T}"
  if iv.all.length != 1 || iv.numNested != 0 then throwError "`{T}` is a mutual or nested type"
  let id := fun (n : Name) => mkIdent (`_root_ ++ n)
  let (P, R, rep, tN) := (id (ns ++ `P), id (ns ++ `RepR ++ T), id (ns ++ `Rep ++ T), id T)
  let (w, t, hv, h, mot) := (mkIdent `w, mkIdent `t, mkIdent `hv, mkIdent `h, mkIdent `motive)
  let (recN, casesN) := (id (mkRecName T), id (mkCasesOnName T))
  let exprT ← `(Lean.Expr)
  let rfl' ← `(rfl)
  -- the parameters `ps` with their representations `Es`, and the names of the levels
  let np := List.range iv.numParams
  let (pv, ev, tv, ls) := (np.map (nm "p"), np.map (nm "E"), np.map (nm "T"), mkIdent `ls)
  let (ps, Es) := ((terms pv).toArray, (terms ev).toArray)
  let sorts ← liftTermElabM <| forallBoundedTelescope iv.type iv.numParams fun xs _ => xs.toList.mapM fun x => do
    let .sort (.succ l) ← inferType x | throwError "`{T}` has a parameter that is not a type"
    return l.quote max_prec true fun _ => none
  let pB ← (pv.zip sorts).mapM fun (p, l) => `(bracketedBinder| {$p : Type $l})
  let eB ← (pv.zip ev).mapM fun (p, E) => `(bracketedBinder| ($E : Rep $P $p))
  let (pB, pE) := (pB.toArray, (pB ++ eB).toArray)
  let declId := fun (n : Var) (us : List Name) => do
    let us := (us.map mkIdent).toArray
    if us.isEmpty then `(Parser.Command.declId| $n:ident) else `(Parser.Command.declId| $n:ident.{$us,*})
  let decl := fun n => declId n iv.levelParams
  let tT ← `(@$tN $ps*)
  let levelsT ← `(List Lean.Level)
  let hd := if iv.levelParams.isEmpty && tv.isEmpty then List.nil else (ls, levelsT) :: tv.map (·, exprT)
  let rules ← iv.ctors.mapM fun c => do
    let .ctorInfo cv ← liftCoreM (getConstInfo c) | throwError "{c}"
    let fields ← liftTermElabM <| forallTelescope cv.type fun xs _ => do
      let known := (xs.toList.take iv.numParams).zip (terms ev)
      (xs.toList.drop iv.numParams).zipIdx.mapM fun (x, i) => do
        let (ty, w, y) := (← whnfR (← inferType x), nm "w" i, nm "y" i)
        if ty.isAppOf T then return (← `($R $Es* $w $y), true)
        let some E ← fieldRep ns known ty | throwError "`{c}` has a field of the type {ty}"
        return (← `(Rep.R $E $w $y), false)
    let is := List.range fields.length
    let (ws, ys) := (is.map (nm "w"), is.map (nm "y"))
    let q : Term := Lean.quote c
    let us : Term ← if hd.isEmpty then `(List.nil) else pure ls
    let code ← appQ (← `(Lean.Expr.const $q $us)) (terms ((hd.drop 1).map (·.1) ++ ws))
    let (cN, as) := (id c, ps ++ (terms ys).toArray)
    return { rule := id (ns ++ `RepR ++ c), code, value := ← `(@$cN $as*), hd, ws, ys, rels := fields.map (·.1),
             recs := (fields.zipIdx.filter (·.1.2)).map (·.2) : Rule }
  let isVal := fun (r : Rule) => do let c := r.code; `(Val $P $c)
  let eq := mkIdent `eq
  let pat := fun (r : Rule) => anon (terms (hv :: r.hd.map (·.1) ++ r.ws ++ r.hs ++ [eq]))
  -- the relation
  let mins ← rules.mapM fun r => do
    let c := r.code
    let b ← (r.rels.zipIdx).foldrM (fun (q, i) b => do
      let (j, wi) := (nm "j" i, nm "w" i)
      if r.recs.contains i then `($j $wi ∧ $b) else `($q ∧ $b)) (← `($w = $c))
    let b ← r.ws.foldrM (fun w b => `(∃ $w:ident : Lean.Expr, $b)) b
    let b ← r.hd.foldrM (fun (x, t) b => `(∃ $x:ident : $t, $b)) b
    funs (r.ys ++ r.recs.map (nm "j")) (← `(fun $w => Val $P $w ∧ $b))
  let mins := mins.toArray
  let n ← decl R
  elabCommand (← `(noncomputable def $n:declId $pE* ($w : Lean.Expr) ($t : $tT) : Prop := @$recN $ps* (fun _ => Lean.Expr → Prop) $mins* $t $w))
  for r in rules do
    let (n, c, x) := (← decl r.rule, r.code, r.value)
    let stmt ← arrows ((← isVal r) :: r.rels) (← `($R $Es* $c $x))
    let stmt ← allsH r.ys stmt
    let stmt ← r.all stmt
    let proof ← funs (r.hd.map (·.1) ++ r.ws ++ r.ys ++ hv :: r.hs) (← anon (terms (hv :: r.hd.map (·.1) ++ r.ws ++ r.hs) ++ [rfl']))
    elabCommand (← `(theorem $n:declId $pE* : $stmt := $proof))
  let is := List.range rules.length
  let cs := is.map (nm "c")
  let binders ← (cs.zip rules).mapM fun (c, r) => do
    let (n, as, v) := (r.rule, Es ++ (r.args hv).toArray, ← isVal r)
    let b ← (r.hs.zip r.rels).foldrM (fun (h, q) b => `(∀ $h:ident : $q, $b)) (← `($mot _ _ ($n $as*)))
    let b ← r.all (← allsH r.ys (← `(∀ $hv:ident : $v, $b)))
    `(bracketedBinder| ($c : $b))
  let binders := binders.toArray
  let alts ← (cs.zip rules).mapM fun (c, r) => do
    let (p, as) := (← pat r, (r.args hv).toArray)
    funs (r.ys ++ [h]) (← `(match $h:ident with | $p => by subst $eq:ident; exact $c $as*))
  let alts := alts.toArray
  let n ← decl (id (ns ++ `RepR ++ T ++ `casesOn))
  elabCommand (← `(theorem $n:declId $pE* {$mot : ∀ ($w:ident : Lean.Expr) ($t:ident : $tT), $R $Es* $w $t → Prop} {$w : Lean.Expr} {$t : $tT}
      ($h : $R $Es* $w $t) $binders* : $mot $w $t $h :=
    @$casesN $ps* (fun $t => ∀ $h : $R $Es* $w $t, $mot $w $t $h) $t $alts* $h))
  let n ← decl rep
  elabCommand (← `(noncomputable def $n:declId $pE* : Rep $P $tT := ⟨$R $Es*, fun {_ x} h => by cases x <;> exact h.1⟩))
  unless iv.isRec do return
  -- the recursor
  let (us, M, Q, m, r0, v, sh) := (mkIdent `us, mkIdent `M, mkIdent `Q, mkIdent `m, mkIdent `r, mkIdent `v, mkIdent `shape)
  let (ms, vs, rs, am, av) := (is.map (nm "m"), is.map (nm "v"), is.map (nm "r"), mkIdent `am, mkIdent `av)
  let (tq, sv) := ((Lean.quote T : Term), np.map (nm "S")) -- `sv`: the type arguments of the recursor
  let result := fun (e y : Term) => `(∃ $v:ident, Runs $P $e $v ∧ $Q $y $v)
  let cTypes ← (vs.zip rules).mapM fun (vi, r) => do
    let ihs := r.recs.map (nm "i")
    let qs ← r.recs.mapM fun j => do let (y, i) := (nm "y" j, nm "i" j); `($Q $y $i)
    let b ← arrows qs (← result (← appQ vi (terms (r.ws ++ ihs))) r.value)
    r.all (← allsH r.ys (← arrows ((← isVal r) :: r.rels) (← alls ihs exprT b)))
  let code ← appQ (← `(Lean.Expr.const (Lean.mkRecName $tq) $us)) (terms (sv ++ M :: ms ++ [m]))
  let runs ← ((ms ++ [m]).zip (vs ++ [w])).mapM fun (m, v) => `(Runs $P $m $v)
  let nats := fun (is : List Nat) => listQ (is.map (Lean.quote ·))
  let ihs ← listQ (← rules.mapM fun r => do
    let (js, last) := (← nats r.recs, mkIdent (if r.recs == List.range' (r.ws.length - r.recs.length) r.recs.length then ``true else ``false))
    `(($js, $last)))
  let atoms := fun (ms : List Var) => do let l ← listQ (terms ms); `(atomsB $ihs $l = true)
  let stmt ← alls (ms ++ [m]) exprT (← arrows ((← atoms ms) :: runs) (← result code t))
  let stmt ← `(∀ $w:ident : Lean.Expr, $R $Es* $w $t → $stmt)
  let tq' ← listQ (terms sv)
  let recAlts ← (is.zip rules).mapM fun (i, r) => do
    let js := r.recs
    let at' := fun (s : String) => js.map (nm s)
    let as := (r.args hv ++ terms (at' "i" ++ at' "q")).toArray
    let runsL := fun (xs : List Var) => do xs.foldrM (fun x b => `(RunsL.cons $x $b)) (← `(RunsL.nil))
    let (c, k, jq, mq, vq, wq, fq, iq) := (nm "c" i, (Lean.quote i : Term), ← nats js, ← listQ (terms ms), ← listQ (terms vs), ← listQ (terms r.ws),
      ← listQ (terms (at' "w")), ← listQ (terms (at' "i")))
    let (mr, ir) := (← runsL rs, ← runsL (at' "a"))
    let mut body ← `(match $c:ident $as* with
      | ⟨$v, run, q⟩ => ⟨$v, Runs.recStep $sh (k := $k) (js := $jq) (ps := $tq') (ms := List.cons $M List.nil) (mins := $mq) (mvs := $vq) (fs := $wq)
          (rfs := $fq) (ihvs := $iq) $am rfl rfl rfl $mr $r0 (by krfl) rfl rfl rfl $ir run, q⟩)
    for j in js.reverse do
      let (ih, w, h, i, a, q) := (nm "j" j, nm "w" j, nm "h" j, nm "i" j, nm "a" j, nm "q" j)
      let as := (terms (vs ++ w :: av :: is.map (nm "s"))).toArray
      body ← `(match $ih:ident $w $h $as* (Rep.val ($rep $Es*) $h).run with | ⟨$i, $a, $q⟩ => $body)
    let p ← pat r
    funs (r.ys ++ at' "j" ++ [w, h] ++ ms ++ [m, am] ++ rs ++ [r0]) (← `(match $h:ident with | $p => by subst $eq:ident; exact $body))
  let recAlts := recAlts.toArray
  let concl ← arrows cTypes (← `(∀ $t:ident : $tT, $stmt))
  let selfs := (← atoms vs) :: (← vs.mapM fun v => `(Runs $P $v $v))
  let concl ← alls (sv ++ M :: vs) exprT (← arrows selfs (← `(∀ $Q:ident : $tT → Lean.Expr → Prop, $concl)))
  let proof ← `(fun $t:ident => @$recN $ps* (fun $t => $stmt) $recAlts* $t)
  let proof ← funs (us :: sv ++ M :: vs ++ av :: is.map (nm "s") ++ [Q] ++ cs) proof
  let (n, k, npq) := (← decl (id (ns ++ `RepR ++ T ++ `recR)), (Lean.quote rules.length : Term), (Lean.quote iv.numParams : Term))
  elabCommand (← `(theorem $n:declId $pE* : ∀ $us:ident : List Lean.Level, $concl :=
    have $sh : recSh $P $tq = some ($npq, 1, $k, $ihs) := by krfl
    $proof))
  -- the values at the smaller arguments
  let l := mkIdent `l_motive
  let (n, below, natD) := (← declId (id (ns ++ `RepB ++ T)) (`l_motive :: iv.levelParams), id (T ++ `below), id (ns ++ `natD))
  let bs ← rules.mapM fun r => do
    let ps ← r.recs.mapM fun j => do let (y, j) := (nm "y" j, nm "j" j); `(Rep.pprod (NatDecls.toPairOK $natD).pair (A $y) $j)
    let b ← match ps.reverse with
      | [] => `(Rep.any PUnit)
      | p :: ps => ps.foldlM (fun b p => `(Rep.pprod (NatDecls.toPairOK $natD).pair $p $b)) p
    funs (r.ys ++ r.recs.map (nm "j")) b
  let bs := bs.toArray
  elabCommand (← `(noncomputable abbrev $n:declId $pB* {C : $tT → Sort $l} (A : ∀ t, Rep $P (C t)) (t : $tT) : Rep $P ($below (motive := C) t) :=
    @$recN $ps* (fun t => Rep $P ($below (motive := C) t)) $bs* t))

end KleeneReal.Gen
