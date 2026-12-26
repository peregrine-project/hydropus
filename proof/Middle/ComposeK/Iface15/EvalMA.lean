import LcnfProof.ProgModel.SrcEvalConv
import LcnfProof.Nest.Stuck
import Pipeline.Spec.Statements
import EraseProof.Core.Route6.Card6K

/-!
# A checked evaluator for `SrcEvalMA`

The compiler theorems ask for an evaluation of the Lean program, `LeanMN.Eval p n`, which is a derivation
of `SrcEvalMA`, the source semantics with the kernel's literal rules. `evalMA` is an evaluator with fuel
for it. Its rules on `Nat` are a saturated table operation at literals (`kernelMA`), `Nat.succ` at a
literal (`succMA`) and `Nat.zero`; it gives no constructor value of `Nat`. It also computes the recursor's
ι (`recIotaMA`, `recProofMA`) and the application of a value that is no λ (`congMA`: a table operation
reached through an instance, as in `a + b`; a type former).

`evalMA_sound`: a result is a derivation of `SrcEvalMA`, for every conversion premise that holds of the
pairs the oracle accepts (`CRecC`); with the oracle `cvOf` (`LcnfProof/ProgModel/SrcEvalConv.lean`)
this is `SrcConv`.

Counterpart: none.
-/

open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq EraseProof.ProgModel.Gen
open EraseProof.Machine Pipeline Pipeline.Spec AsmNat

namespace Middle.ComposeK.Iface15

/-- The number of a literal. -/
def litOf : Lean.Expr → Option Nat
  | .lit (.natVal n) => some n
  | _ => none

theorem litOf_some {e : Lean.Expr} {n : Nat} (h : litOf e = some n) : e = .lit (.natVal n) := by
  unfold litOf at h
  split at h
  · cases h; rfl
  · cases h

/-- A saturated table operation at arguments that evaluate to literals. -/
def kernelMA (σ : EvalEnv) (ev : Lean.Expr → Option Lean.Expr) (c : Name) (us : List Level)
    (as : List Lean.Expr) : Option Lean.Expr :=
  match kernelOp? c with
  | some op =>
    if as.length = op.ar then
      (as.mapM fun a => (ev a).bind litOf).bind fun xs => resExprA σ c us xs (op.f xs)
    else none
  | none => none

/-- `Nat.succ` at an argument that evaluates to a literal. -/
def succMA (ev : Lean.Expr → Option Lean.Expr) (f a : Lean.Expr) : Option Lean.Expr :=
  match f with
  | .const c _ =>
    if c = ``Nat.succ then ((ev a).bind litOf).map fun k => .lit (.natVal (k + 1)) else none
  | _ => none

/-- **A saturated recursor** `T.rec` of a single inductive without indices, whose induction hypotheses
take no arguments and are about the last fields (the rule `SrcEvalMA.recIota`). -/
def recIotaMA (σ : EvalEnv) (ev : Lean.Expr → Option Lean.Expr) (c : Name) (us : List Level)
    (rv : RecursorVal) (as : List Lean.Expr) : Option Lean.Expr :=
  match rv.all with
  | [T] =>
    if c = mkRecName T ∧ rv.numIndices = 0 ∧
        as.length = rv.numParams + rv.numMotives + rv.numMinors + 1 then
      match σ.recBlock? rv with
      | some ([_], cvs) =>
        match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
        | some (_, minors) =>
          if ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
              (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []) then
            match as.drop (rv.numParams + rv.numMotives + rv.numMinors) with
            | [maj] =>
              (((as.drop (rv.numParams + rv.numMotives)).take rv.numMinors).mapM ev).bind fun mvs =>
              (ev maj).bind fun mj =>
              (ctorView σ T (natLitCtor mj)).bind fun kfs =>
              (minors[kfs.1]?).bind fun mi =>
              (mvs[kfs.1]?).bind fun mk =>
              (mi.ihs.mapM fun h => kfs.2[h.field]?).bind fun rfs =>
              (rfs.mapM fun f => ev (mkAppN (.const c us) (as.take rv.numParams ++
                (as.drop rv.numParams).take rv.numMotives ++ mvs ++ [f]).toArray)).bind fun ihvs =>
              ev (mkAppN mk (kfs.2 ++ ihvs).toArray)
            | _ => none
          else none
        | none => none
      | _ => none
    else none
  | _ => none

/-- The test of `AtomSpine`. -/
def atomSpineMA (σ : EvalEnv) : Lean.Expr → Bool
  | .const c _ => σ.isAtom c
  | .app f _ => atomSpineMA σ f
  | _ => false

/-- The levels of a constant. -/
def constLvls : Lean.Expr → List Level
  | .const _ us => us
  | _ => List.nil

/-- The statement `st` is the type of the constructor `cv` at the first arguments and the levels of `st`. -/
def ctorStmtB (cv : ConstructorVal) (st : Lean.Expr) : Bool :=
  decide (((argsOf st).take cv.numParams).length = cv.numParams) &&
    match piInst ((argsOf st).take cv.numParams)
        (Pure.instLevels cv.levelParams (constLvls st.getAppFn) cv.type) with
    | some st' => exprEqE st' st
    | none => false

/-- **A saturated K-recursor at a neutral proof of an equation between literals** (the rule
`SrcEvalMA.recProof`). -/
def recProofMA (σ : EvalEnv) (ev : Lean.Expr → Option Lean.Expr) (c : Name) (us : List Level)
    (rv : RecursorVal) (as : List Lean.Expr) : Option Lean.Expr :=
  match rv.all with
  | [T] =>
    if rv.k = true ∧ T ≠ ``Nat ∧ c = mkRecName T ∧ rv.numIndices ≠ 0 ∧ rv.numMinors = 1 ∧
        as.length = rv.numParams + rv.numMotives + 1 + rv.numIndices + 1 then
      match σ.recBlock? rv with
      | some ([iv], cvs) =>
        match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
        | some (_, minors) =>
          match casesSortLevel iv us with
          | some l =>
            if (∀ mi ∈ minors, mi.ihs.length = 0) ∧ EvidentZero l = true then
              match iv.ctors with
              | [cn] =>
                match findDecl σ.decls cn with
                | some (.ctorInfo cv) =>
                  if cv.numFields = 0 then
                    match (as.drop (rv.numParams + rv.numMotives)).take 1 with
                    | [m] =>
                      match (as.drop (rv.numParams + rv.numMotives + 1)).drop rv.numIndices with
                      | [maj] =>
                        (((as.drop (rv.numParams + rv.numMotives + 1)).take rv.numIndices).mapM ev).bind
                          fun _ =>
                        (ev maj).bind fun mj =>
                        if atomSpineMA σ mj = true then
                          (σ.spineType? mj).bind fun st =>
                          if (litEqB st && ctorStmtB cv st) = true then ev m else none
                        else none
                      | _ => none
                    | _ => none
                  else none
                | _ => none
              | _ => none
            else none
          | none => none
        | none => none
      | _ => none
    else none
  | _ => none

/-- A special spine: its η-expansion when it is short, a saturated constructor spine of an inductive
other than `Nat`, a saturated recursor (`recIotaMA`, with indices `recProofMA`), or a saturated recognized
`casesOn`. -/
def spineMA (σ : EvalEnv) (ev : Lean.Expr → Option Lean.Expr) (c : Name) (us : List Level)
    (as : List Lean.Expr) : Option Lean.Expr :=
  match σ.etaSpine? c us as with
  | some e' => some e'
  | none => match findDecl σ.decls c with
    | some (.ctorInfo cv) =>
      if as.length = cv.numParams + cv.numFields ∧ cv.induct ≠ ``Nat then
        (as.mapM ev).map fun vs => mkAppN (.const c us) vs.toArray
      else none
    | some (.recInfo rv) =>
      if rv.numIndices = 0 then recIotaMA σ ev c us rv as else recProofMA σ ev c us rv as
    | _ => match σ.casesOn? c with
      | some iv =>
        if as.length = casesArity iv then
          match as[casesMajor iv]? with
          | some m => match ev m with
            | some (.lit (.natVal 0)) =>
              if iv.name = ``Nat then (as[casesMajor iv + 1]?).bind ev else none
            | some (.lit (.natVal (k + 1))) =>
              if iv.name = ``Nat then
                (as[casesMajor iv + 2]?).bind fun alt => ev (.app alt (.lit (.natVal k)))
              else none
            | some mv => match ctorView σ iv.name mv with
              | some (i, fs) => (as[casesMajor iv + 1 + i]?).bind fun alt => ev (mkAppN alt fs.toArray)
              | none => none
            | none => none
          | none => none
        else none
      | none => none

/-- The constant heads no constructor, recognized `casesOn` or quotient spine (the heads that
`BlocksCong` excludes). -/
def headFreeB (σ : EvalEnv) (c : Name) : Bool :=
  (σ.casesOn? c).isNone && match findDecl σ.decls c with
    | some (.ctorInfo _) => false
    | some (.quotInfo _) => false
    | _ => true

/-- An application of a value `f'`, a spine of a constant, to a value `a'`: the result of a
table operation that `a'` saturates (`SrcEvalMA.kernelOpApp`, for instance the `Nat.add` that the
instance of `+` evaluates to), else the application itself (`SrcEvalMA.appCong`). -/
def congMA (σ : EvalEnv) (f' a' : Lean.Expr) : Option Lean.Expr :=
  match f'.getAppFn with
  | .const c us =>
    if headFreeB σ c = true then
      match kernelOp? c with
      | none => some (.app f' a')
      | some op =>
        if (argsOf f').length + 1 = op.ar then
          ((argsOf f').mapM litOf).bind fun ys => (litOf a').bind fun x =>
            resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x]))
        else some (.app f' a')
    else none
  | _ => none

/-- An application that is no special spine: β, or `congMA`. -/
def appMA (σ : EvalEnv) (ev : Lean.Expr → Option Lean.Expr) (f a : Lean.Expr) : Option Lean.Expr :=
  (ev f).bind fun f' => (ev a).bind fun a' =>
    match f' with
    | .lam _ _ b _ => ev (b.instantiate1' a')
    | _ => congMA σ f' a'

/-- The evaluator (structural in the fuel, so that the kernel reduces it). -/
def evalMA(σ : EvalEnv) (orc : Name → List Level → List Lean.Expr → Bool) :
    Nat → Lean.Expr → Option Lean.Expr
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .lam .. | .sort _ | .forallE .. => some e
    | .lit (.natVal k) => some (.lit (.natVal k))
    | .mdata _ x => evalMA σ orc n x
    | .letE _ _ v b _ => (evalMA σ orc n v).bind fun v' => evalMA σ orc n (b.instantiate1' v')
    | .const c us =>
      if c = ``Nat.zero then some (.lit (.natVal 0))
      else match kernelOp? c with
        | some _ => some (.const c us)
        | none => match σ.unfold? c with
          | some (ci, body) => evalMA σ orc n (Pure.instLevels ci.levelParams us body)
          | none => if σ.isAtom c then some (.const c us) else spineMA σ (evalMA σ orc n) c us List.nil
    | .app f a =>
      match succMA (evalMA σ orc n) f a with
      | some v => some v
      | none => match e.getAppFn with
        | .const c us => match kernelMA σ (evalMA σ orc n) c us (argsOf e) with
          | some v => some v
          | none =>
            if shortB σ e then spineMA σ (evalMA σ orc n) c us (argsOf e)
            else match kernelOp? c, recHead? σ c with
              | none, some (ci, pre) => recWithC orc (evalMA σ orc n) c ci pre us (argsOf e)
              | _, _ => appMA σ (evalMA σ orc n) f a
        | _ => appMA σ (evalMA σ orc n) f a
    | .proj S i x => (evalMA σ orc n x).bind fun m =>
      match ctorView σ S m with
      | some (0, fs) => fs[i]?
      | _ => none
    | _ => none

section
variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {ev : Lean.Expr → Option Lean.Expr}

theorem kernelMA_sound (ih : ∀ e v, ev e = some v → SrcEvalMA σ C e v) {c : Name} {us : List Level}
    {as : List Lean.Expr} {v : Lean.Expr} (h : kernelMA σ ev c us as = some v) :
    SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v := by
  unfold kernelMA at h
  split at h
  · rename_i op hop
    split at h
    · rename_i hlen
      obtain ⟨xs, hxs, hr⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hl, hp⟩ := mapM_some hxs
      refine .kernelOp hop hlen hl (fun i a x h1 h2 => ?_) hr
      obtain ⟨w, hw, hx⟩ := Option.bind_eq_some_iff.1 (hp i a x h1 h2)
      cases litOf_some hx
      exact ih a _ hw
    · cases h
  · cases h

theorem succMA_sound (ih : ∀ e v, ev e = some v → SrcEvalMA σ C e v) {f a v : Lean.Expr}
    (h : succMA ev f a = some v) : SrcEvalMA σ C (.app f a) v := by
  unfold succMA at h
  split at h
  · split at h
    · rename_i hc
      subst hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨w, hw, hx⟩ := Option.bind_eq_some_iff.1 hk
      cases litOf_some hx
      exact .natSucc (ih a _ hw)
    · cases h
  · cases h

/-- The arguments of a recursor spine, cut into parameters, motives, minors and major. -/
theorem recArgs_split (as : List Lean.Expr) (P M m : Nat) :
    as.take P ++ (as.drop P).take M ++ (as.drop (P + M)).take m ++ as.drop (P + M + m) = as := by
  have e1 : as.drop (P + M) = (as.drop P).drop M := by rw [List.drop_drop]
  have e2 : as.drop (P + M + m) = ((as.drop P).drop M).drop m := by
    rw [List.drop_drop, List.drop_drop, Nat.add_assoc]
  rw [e1, e2, List.append_assoc, List.append_assoc, List.take_append_drop, List.take_append_drop,
    List.take_append_drop]

theorem recIotaMA_sound (ih : ∀ e v, ev e = some v → SrcEvalMA σ C e v) {c : Name}
    {us : List Level} {rv : RecursorVal} {as : List Lean.Expr} {v : Lean.Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (h : recIotaMA σ ev c us rv as = some v) :
    SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v := by
  unfold recIotaMA at h
  split at h
  · rename_i T hall
    split at h
    · rename_i hc
      obtain ⟨hcT, hni, hlen⟩ := hc
      split at h
      · rename_i iv cvs hblk
        split at h
        · rename_i motives minors hshape
          split at h
          · rename_i htr
            split at h
            · rename_i maj hmaj
              obtain ⟨mvs, hmvs, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨mj, hmj, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨⟨k, fs⟩, hcv, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨mi, hmi, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨mk, hmk, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨rfs, hrfs, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨ihvs, hihs, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨hl, hp⟩ := mapM_some hmvs
              obtain ⟨hl', hp'⟩ := mapM_some hihs
              rw [← recArgs_split as rv.numParams rv.numMotives rv.numMinors, hmaj]
              refine .recIota hcr hall hcT hblk hni hshape (fun mi hmi h hh => ?_)
                (by rw [List.length_take]; omega)
                (by rw [List.length_take, List.length_drop]; omega)
                (by rw [List.length_take, List.length_drop]; omega) hl
                (fun i m mv h1 h2 => ih m mv (hp i m mv h1 h2))
                (fun i m mi _ h2 hne => absurd (htr mi (List.mem_of_getElem? h2)) hne)
                (ih maj mj hmj) (ctorView_sound hcv) hmi hmk hrfs hl'
                (fun i f w h1 h2 => ih _ w (hp' i f w h1 h2)) (ih _ v h)
              have h1 : (h.field, h.binders) ∈ mi.ihs.map (fun h => (h.field, h.binders)) :=
                List.mem_map_of_mem hh
              rw [htr mi hmi] at h1
              obtain ⟨f, -, hf⟩ := List.mem_map.1 h1
              injection hf with _ hf
              exact hf.symm
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem atomSpineMA_sound : ∀ {e : Lean.Expr}, atomSpineMA σ e = true → AtomSpine σ e
  | .const _ _, h => .const h
  | .app f _, h => .app (atomSpineMA_sound (e := f) h)
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .lam .., h | .forallE .., h | .letE .., h
  | .lit _, h | .mdata .., h | .proj .., h => by cases h

theorem ctorStmtB_sound {cv : ConstructorVal} {st : Lean.Expr} (h : ctorStmtB cv st = true) :
    ((argsOf st).take cv.numParams).length = cv.numParams ∧
      piInst ((argsOf st).take cv.numParams)
        (Pure.instLevels cv.levelParams (constLvls st.getAppFn) cv.type) = some st := by
  unfold ctorStmtB at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨of_decide_eq_true h1, ?_⟩
  split at h2
  · rename_i st' hst
    rw [hst, Middle.Feat.BrecOn.exprEqE_sound h2]
  · cases h2

/-- **The rule `recProof` in the evaluator is sound.** -/
theorem recProofMA_sound (ih : ∀ e v, ev e = some v → SrcEvalMA σ C e v) {c : Name}
    {us : List Level} {rv : RecursorVal} {as : List Lean.Expr} {v : Lean.Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (h : recProofMA σ ev c us rv as = some v) :
    SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v := by
  unfold recProofMA at h
  split at h
  · rename_i T hall
    split at h
    · rename_i hc
      obtain ⟨hk, hTN, hcT, hni, hmn, hlen⟩ := hc
      split at h
      · rename_i iv cvs hblk
        split at h
        · rename_i motives minors hshape
          split at h
          · rename_i l hl
            split at h
            · rename_i hz
              split at h
              · rename_i cn hcn
                split at h
                · rename_i cv hcv
                  split at h
                  · rename_i hnf
                    split at h
                    · rename_i m hm
                      split at h
                      · rename_i maj hmaj
                        obtain ⟨iws, hiws, h⟩ := Option.bind_eq_some_iff.1 h
                        obtain ⟨mj, hmj, h⟩ := Option.bind_eq_some_iff.1 h
                        split at h
                        · rename_i hat
                          obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.1 h
                          split at h
                          · rename_i hb
                            obtain ⟨hlit, hB⟩ := Bool.and_eq_true_iff.1 hb
                            obtain ⟨hql, hpi⟩ := ctorStmtB_sound hB
                            obtain ⟨hli, hp⟩ := mapM_some hiws
                            rw [← recArgs_split as rv.numParams rv.numMotives 1, hm,
                              ← List.take_append_drop rv.numIndices
                                (as.drop (rv.numParams + rv.numMotives + 1)), hmaj, ← List.append_assoc]
                            exact .recProof hcr hk hall hTN hcT hblk hni hshape
                              (fun mi hmi => List.eq_nil_of_length_eq_zero (hz.1 mi hmi))
                              (by rw [List.length_take]; omega)
                              (by rw [List.length_take, List.length_drop]; omega) hmn
                              (by rw [List.length_take, List.length_drop]; omega) hli
                              (fun i a w h1 h2 => ih a w (hp i a w h1 h2)) (ih maj mj hmj)
                              (atomSpineMA_sound hat) hl hz.2 hcn hcv hnf hst hql hpi hlit (ih m v h)
                          · cases h
                        · cases h
                      · cases h
                    · cases h
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem spineMA_sound (ih : ∀ e v, ev e = some v → SrcEvalMA σ C e v) {c : Name} {us : List Level}
    {as : List Lean.Expr} {v : Lean.Expr} (h : spineMA σ ev c us as = some v) :
    SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v := by
  unfold spineMA at h
  split at h
  · rename_i e' he
    cases h
    exact .eta he
  · split at h
    · rename_i cv hcv
      split at h
      · rename_i hlen
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨hl, hp⟩ := mapM_some hvs
        exact .ctor hcv hlen.2 hlen.1 hl fun i a w h1 h2 => ih a w (hp i a w h1 h2)
      · cases h
    · rename_i rv hcr
      split at h
      · exact recIotaMA_sound ih hcr h
      · exact recProofMA_sound ih hcr h
    · split at h
      · rename_i iv hiv
        split at h
        · rename_i hlen
          split at h
          · rename_i m hm
            split at h
            · rename_i hmv
              split at h
              · rename_i hN
                obtain ⟨alt, halt, hv⟩ := Option.bind_eq_some_iff.1 h
                exact .casesLitZero hiv hN hlen hm (ih m _ hmv) halt (ih _ v hv)
              · cases h
            · rename_i k hmv
              split at h
              · rename_i hN
                obtain ⟨alt, halt, hv⟩ := Option.bind_eq_some_iff.1 h
                exact .casesLitSucc hiv hN hlen hm (ih m _ hmv) halt (ih _ v hv)
              · cases h
            · split at h
              · rename_i i fs hcv
                obtain ⟨alt, halt, hv⟩ := Option.bind_eq_some_iff.1 h
                exact .casesIota hiv hlen hm (ih m _ (by assumption)) (ctorView_sound hcv) halt
                  (ih _ v hv)
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h

theorem not_blocksCong_of_headFree {e : Lean.Expr} {c : Name} {us : List Level}
    (hfn : e.getAppFn = .const c us) (h : headFreeB σ c = true) : ¬ BlocksCong σ e := by
  unfold headFreeB at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hcs, hcq⟩ := h
  have key : ((∃ c us cv, e.getAppFn = .const c us ∧ findDecl σ.decls c = some (.ctorInfo cv)) ∨
      (∃ c us iv, e.getAppFn = .const c us ∧ σ.casesOn? c = some iv) ∨
      (∃ c us qv, e.getAppFn = .const c us ∧ findDecl σ.decls c = some (.quotInfo qv) ∧
        qv.kind = .ctor)) → False := by
    intro h
    rcases h with ⟨c', us', cv, h1, h2⟩ | ⟨c', us', iv, h1, h2⟩ | ⟨c', us', qv, h1, h2, -⟩
    · rw [hfn] at h1; cases h1; rw [h2] at hcq; cases hcq
    · rw [hfn] at h1; cases h1; rw [hcs] at h2; cases h2
    · rw [hfn] at h1; cases h1; rw [h2] at hcq; cases hcq
  intro hb
  cases e with
  | const => exact key hb
  | app => exact key hb
  | _ => simp [Expr.getAppFn] at hfn

/-- A list of literals is the list of the literals of its numbers. -/
theorem mapM_litOf : ∀ {as : List Lean.Expr} {ys : List Nat}, as.mapM litOf = some ys →
    as = ys.map fun y => Lean.Expr.lit (.natVal y)
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | a :: as, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zs, hzs, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [litOf_some hy, mapM_litOf hzs]
    rfl

theorem congMA_sound {f a f' a' v : Lean.Expr} (hs : ¬ ShortSpine σ (.app f a))
    (hf : SrcEvalMA σ C f f') (ha : SrcEvalMA σ C a a') (h : congMA σ f' a' = some v) :
    SrcEvalMA σ C (.app f a) v := by
  unfold congMA at h
  split at h
  · rename_i c us hfn
    split at h
    · rename_i hfree
      have hcong : (∀ op, kernelOp? c = some op → (argsOf f').length + 1 ≠ op.ar) →
          SrcEvalMA σ C (.app f a) (.app f' a') := fun hne => by
        refine .appCong hs ?_ hf (not_blocksCong_of_headFree hfn hfree) ha
        rintro ⟨c', us', as, op, he, hop, hlen⟩
        have h1 : (Expr.app f' a').getAppFn = .const c' us' := by
          rw [he, EraseProof.Nest.getAppFn_mkAppN_const']
        have h2 : argsOf (.app f' a') = as := by rw [he, EraseProof.Nest.argsOf_mkAppN_const]
        rw [show (Expr.app f' a').getAppFn = f'.getAppFn from rfl, hfn] at h1
        cases h1
        refine hne op hop ?_
        rw [← hlen, ← h2, show argsOf (.app f' a') = argsOf f' ++ [a'] from rfl, List.length_append]
        rfl
      split at h
      · rename_i hk
        cases h
        exact hcong fun op hop => by rw [hk] at hop; cases hop
      · rename_i op hop
        split at h
        · rename_i hlen
          obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
          cases litOf_some hx
          have hl := (mapM_some hys).1
          refine .kernelOpApp (us := us) hs hop (by omega) ?_ ha h
          rw [← mapM_litOf hys, ← hfn, mkAppN_argsOf]
          exact hf
        · rename_i hlen
          cases h
          exact hcong fun op' hop' => by rw [hop] at hop'; cases hop'; exact hlen
    · cases h
  · cases h

theorem appMA_sound (ih : ∀ e v, ev e = some v → SrcEvalMA σ C e v) {f a v : Lean.Expr}
    (hs : shortB σ (.app f a) = false) (h : appMA σ ev f a = some v) : SrcEvalMA σ C (.app f a) v := by
  unfold appMA at h
  obtain ⟨f', hf, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · exact .beta (not_short_of hs) (ih f _ hf) (ih a a' ha) (ih _ v h)
  · exact congMA_sound (not_short_of hs) (ih f _ hf) (ih a a' ha) h

theorem recMA_sound (ih : ∀ e v, ev e = some v → SrcEvalMA σ C e v)
    {orc : Name → List Level → List Lean.Expr → Bool} (hC : CRecC σ orc C) {c : Name}
    {us : List Level} {ci : ConstantInfo} {pre : Lean.Expr} {as : List Lean.Expr} {v : Lean.Expr}
    (hk : kernelOp? c = none) (hh : recHead? σ c = some (ci, pre))
    (h : recWithC orc ev c ci pre us as = some v) :
    SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := recHead_sound hh
  unfold recWithC at h
  split at h
  · rename_i hlen
    obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hl, hp⟩ := mapM_some hvs
    split at h
    · rename_i hcv
      exact .deltaRec hk h1 h2 h3 h4 h5 h6 h7 hlen hl (fun i a w h1 h2 => ih a w (hp i a w h1 h2))
        (hC c us ci pre vs hh hcv) (ih _ v h)
    · cases h
  · cases h

end

/-- **The evaluator is sound**: a result is a derivation of `SrcEvalMA`, for every conversion premise
that holds of the pairs the oracle accepts. Counterpart: none. -/
theorem evalMA_sound (σ : EvalEnv) (orc : Name → List Level → List Lean.Expr → Bool)
    (C : Lean.Expr → Lean.Expr → Prop) (hC : CRecC σ orc C) :
    ∀ (n : Nat) (e v : Lean.Expr), evalMA σ orc n e = some v → SrcEvalMA σ C e v := by
  intro n
  induction n with
  | zero => intro e v h; cases h
  | succ n ih =>
    intro e v h
    cases e with
    | lam x A b bi => simp only [evalMA, Option.some.injEq] at h; subst h; exact .atom trivial
    | sort l => simp only [evalMA, Option.some.injEq] at h; subst h; exact .atom trivial
    | forallE x A b bi => simp only [evalMA, Option.some.injEq] at h; subst h; exact .atom trivial
    | lit l =>
      cases l with
      | natVal k => simp only [evalMA, Option.some.injEq] at h; subst h; exact .lit
      | strVal s => simp [evalMA] at h
    | mdata d x => simp only [evalMA] at h; exact .mdata (ih x v h)
    | const c us =>
      simp only [evalMA] at h
      split at h
      · rename_i hc
        cases h
        subst hc
        exact .natZero
      · split at h
        · rename_i op hop
          cases h
          exact .kernelConst hop
        · rename_i hk
          split at h
          · rename_i ci body hu
            exact .delta hk hu (ih _ v h)
          · split at h
            · rename_i ha
              cases h
              exact .constAtom ha
            · exact spineMA_sound (as := List.nil) ih h
    | app f a =>
      simp only [evalMA] at h
      split at h
      · rename_i w hw
        cases h
        exact succMA_sound ih hw
      · split at h
        · rename_i c us hfn
          have hspine : mkAppN (.const c us) (argsOf (.app f a)).toArray = .app f a := by
            rw [← hfn, mkAppN_argsOf]
          split at h
          · rename_i w hw
            cases h
            rw [← hspine]
            exact kernelMA_sound ih hw
          · split at h
            · rw [← hspine]
              exact spineMA_sound ih h
            · rename_i hs
              split at h
              · rename_i ci pre hk hh
                rw [← hspine]
                exact recMA_sound ih hC hk hh h
              · exact appMA_sound ih (by simpa using hs) h
        · rename_i hfn
          have hs : shortB σ (.app f a) = false := by
            unfold shortB
            split
            · rename_i c us h'
              exact absurd h' (hfn c us)
            · rfl
          exact appMA_sound ih hs h
    | bvar _ => simp [evalMA] at h
    | fvar _ => simp [evalMA] at h
    | mvar _ => simp [evalMA] at h
    | letE x T val b nd =>
      simp only [evalMA] at h
      obtain ⟨v', hv, h⟩ := Option.bind_eq_some_iff.1 h
      exact .zeta (ih val v' hv) (ih _ v h)
    | proj S i x =>
      simp only [evalMA] at h
      obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · rename_i fs hcv
        exact .proj (ih x m hm) (ctorView_sound hcv) h
      · cases h

/-- The oracle that accepts nothing: the evaluation uses no compiled pre-definition. -/
def noOrc : Name → List Level → List Lean.Expr → Bool := fun _ _ _ => false

/-- The run ends in the literal `n`. -/
def runsTo (r : Option Lean.Expr) (n : Nat) : Bool :=
  match r with
  | some v => litOf v == some n
  | none => false

theorem runsTo_some {r : Option Lean.Expr} {n : Nat} (h : runsTo r n = true) :
    r = some (.lit (.natVal n)) := by
  unfold runsTo at h
  split at h
  · rw [litOf_some (eq_of_beq h)]
  · cases h

end Middle.ComposeK.Iface15
