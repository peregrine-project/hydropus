import LcnfProof.Nest.Eval

/-!
# A checked evaluator with the recursor ι of nested blocks

`evalN σ n e` extends `evalF` by the rule `recIotaNested` of `SrcEval`: a saturated spine of a
recursor of a block whose first type has auxiliary types (`numNested ≠ 0`) evaluates its minors and
its major, reads the rule of the major's constructor among the recursor's rules, evaluates the
induction hypotheses by the recursors of their motives (`blockRecName`) and continues with the
minor applied to the fields and the hypotheses. `evalN_sound`: a result is a `SrcEval` derivation,
for every conversion premise `C`. The evaluator reduces in the kernel.
-/

open Lean Erasure

namespace EraseProof.Nest

/-! ## The recursor step -/

/-- The rule of the major value `mj` among the rules of `rv`: its index, the rule and the fields. -/
def ruleView (σ : EvalEnv) (rv : RecursorVal) (mj : Expr) :
    Option (Nat × RecursorRule × List Expr) :=
  match mj.getAppFn with
  | .const C _ =>
    match rv.rules.findIdx? (·.ctor == C) with
    | some k => match rv.rules[k]? with
      | some rl => match findDecl σ.decls rl.ctor with
        | some (.ctorInfo cv) =>
          if rl.ctor = C ∧ (argsOf mj).length = cv.numParams + cv.numFields ∧
              cv.numFields = rl.nfields then
            some (k, rl, (argsOf mj).drop cv.numParams)
          else none
        | _ => none
      | none => none
    | none => none
  | _ => none

/-- The index of the motive whose recursor is `c`. -/
def motiveIdx (rv : RecursorVal) (c : Name) : Option Nat :=
  (List.range rv.numMotives).find? fun j => blockRecName rv.all j == c

deriving instance DecidableEq for RecIH
deriving instance DecidableEq for RecMinor

/-- The conditions of `recIotaNested` on the recursors of the block, decided. -/
def blockOK (rv : RecursorVal) (rvs : List RecursorVal) (motives : List (List Name))
    (minors : List RecMinor) : Bool :=
  decide (∀ r ∈ rvs, r.all = rv.all ∧ r.numParams = rv.numParams ∧
      r.numMotives = rv.numMotives ∧ r.numMinors = rv.numMinors ∧ r.numIndices = 0 ∧
      recShape r.numParams r.numMotives r.type ((rvs.flatMap (·.rules)).map (·.nfields)) =
        some (motives, minors)) &&
    decide (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) &&
    decide (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.numMotives)

/-- The parameters, motives and minors of a recursor spine. -/
def recPs (rv : RecursorVal) (as : List Expr) : List Expr := as.take rv.numParams
def recMs (rv : RecursorVal) (as : List Expr) : List Expr :=
  (as.drop rv.numParams).take rv.numMotives
def recMins (rv : RecursorVal) (as : List Expr) : List Expr :=
  (as.drop (rv.numParams + rv.numMotives)).take rv.numMinors

/-- The step after the major: the minor of the rule `k` of the `j`-th recursor applied to the
fields and to the induction hypotheses. -/
def recTail (σ : EvalEnv) (ev : Expr → Option Expr) (us : List Level) (rv : RecursorVal)
    (rvs : List RecursorVal) (j : Nat) (minors : List RecMinor) (as mvs : List Expr) (k : Nat)
    (fs : List Expr) : Option Expr :=
  match minors[((rvs.take j).map (·.rules.length)).sum + k]?,
      mvs[((rvs.take j).map (·.rules.length)).sum + k]? with
  | some mi, some mk =>
    match mi.ihs.mapM (fun h => fs[h.field]?), mi.ihs.mapM (fun h => (fs[h.field]?).bind fun f =>
        ev (mkAppN (.const (blockRecName rv.all h.member) us)
          (recPs rv as ++ recMs rv as ++ mvs ++ [f]).toArray)) with
    | some rfs, some ihvs =>
      if rfs.length = ihvs.length then ev (mkAppN mk (fs ++ ihvs).toArray) else none
    | _, _ => none
  | _, _ => none

/-- A saturated spine `c us as` of a recursor of a nested block, with the evaluator `ev` of the
premises. -/
def recWith (σ : EvalEnv) (ev : Expr → Option Expr) (c : Name) (us : List Level)
    (rv : RecursorVal) (as : List Expr) : Option Expr :=
  match rv.all with
  | [] => none
  | T₀ :: _ =>
    match σ.indOf? T₀ with
    | none => none
    | some iv₀ =>
      if iv₀.numNested ≠ 0 ∧ rv.numMotives = rv.all.length + iv₀.numNested ∧
          rv.numIndices = 0 ∧ as.length = rv.numParams + rv.numMotives + rv.numMinors + 1 then
        match σ.blockRecs? rv, motiveIdx rv c with
        | some rvs, some j =>
          match recShape rv.numParams rv.numMotives rv.type
              ((rvs.flatMap (·.rules)).map (·.nfields)) with
          | some (motives, minors) =>
            if blockOK rv rvs motives minors = true then
              match as.getLast?, (recMins rv as).mapM ev with
              | some maj, some mvs =>
                match ev maj with
                | some mj =>
                  match ruleView σ rv mj with
                  | some (k, _, fs) => recTail σ ev us rv rvs j minors as mvs k fs
                  | none => none
                | none => none
              | _, _ => none
            else none
          | none => none
        | _, _ => none
      else none

/-- A saturated constructor, nested recursor or `casesOn` spine `c us as`, with the evaluator `ev`
of the premises. -/
def spineWithN (σ : EvalEnv) (ev : Expr → Option Expr) (c : Name) (us : List Level)
    (as : List Expr) : Option Expr :=
  match findDecl σ.decls c with
  | some (.recInfo rv) => recWith σ ev c us rv as
  | _ => spineWith σ ev c us as

/-- The evaluator (structural in the fuel, so that the kernel reduces it). -/
def evalN (σ : EvalEnv) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .lam .. | .sort _ | .forallE .. => some e
    | .lit (.natVal k) => some (.lit (.natVal k))
    | .mdata _ x => evalN σ n x
    | .const c us =>
      if σ.isAtom c then some (.const c us)
      else match σ.unfold? c with
        | some (ci, body) => evalN σ n (Pure.instLevels ci.levelParams us body)
        | none => spineWithN σ (evalN σ n) c us []
    | .app f a =>
      match e.getAppFn with
      | .const c us =>
        if shortB σ e then spineWithN σ (evalN σ n) c us (argsOf e)
        else betaWith (evalN σ n) f a
      | _ => betaWith (evalN σ n) f a
    | _ => none

/-! ## Soundness -/

section Sound

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem ruleView_sound {rv : RecursorVal} {mj : Expr} {k : Nat} {rl : RecursorRule}
    {fs : List Expr} (h : ruleView σ rv mj = some (k, rl, fs)) :
    rv.rules[k]? = some rl ∧ RuleValue σ rl mj fs := by
  unfold ruleView at h
  split at h
  · rename_i C us hC
    split at h
    · split at h
      · rename_i rl' hrl
        split at h
        · rename_i cv hcv
          split at h
          · rename_i hc
            obtain ⟨hct, hlen, hnf⟩ := hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨hrl, us, cv, (argsOf mj).take cv.numParams, hcv, ?_, hnf, ?_, ?_⟩
            · simp [List.length_take, hlen]
            · simp [List.length_drop, hlen, hnf]
            · rw [List.take_append_drop, hct, ← hC, mkAppN_argsOf]
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem motiveIdx_sound {rv : RecursorVal} {c : Name} {j : Nat} (h : motiveIdx rv c = some j) :
    j < rv.numMotives ∧ blockRecName rv.all j = c := by
  unfold motiveIdx at h
  have h2 := List.find?_some h
  exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), by simpa using h2⟩

theorem blockRecs_get {rv : RecursorVal} {rvs : List RecursorVal} {j : Nat} {r : RecursorVal}
    (h : σ.blockRecs? rv = some rvs) (hj : j < rv.numMotives)
    (hr : findDecl σ.decls (blockRecName rv.all j) = some (.recInfo r)) : rvs[j]? = some r := by
  unfold EvalEnv.blockRecs? at h
  obtain ⟨hl, hp⟩ := mapM_some h
  rw [List.length_range] at hl
  obtain ⟨y, hy⟩ : ∃ y, rvs[j]? = some y := ⟨rvs[j], List.getElem?_eq_getElem (by omega)⟩
  have := hp j j y (List.getElem?_range hj) hy
  simp only [hr, Option.some.injEq] at this
  rw [hy, this]

theorem blockOK_sound {rv : RecursorVal} {rvs : List RecursorVal} {motives : List (List Name)}
    {minors : List RecMinor} (h : blockOK rv rvs motives minors = true) :
    (∀ r ∈ rvs, r.all = rv.all ∧ r.numParams = rv.numParams ∧ r.numMotives = rv.numMotives ∧
      r.numMinors = rv.numMinors ∧ r.numIndices = 0 ∧
      recShape r.numParams r.numMotives r.type ((rvs.flatMap (·.rules)).map (·.nfields)) =
        some (motives, minors)) ∧
    (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) ∧
    (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.numMotives) := by
  unfold blockOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem split4 {as : List Expr} {P M N : Nat} {maj : Expr} (hl : as.length = P + M + N + 1)
    (hm : as.getLast? = some maj) :
    as = as.take P ++ (as.drop P).take M ++ (as.drop (P + M)).take N ++ [maj] := by
  have h1 : as.dropLast ++ [maj] = as := List.dropLast_append_getLast? maj hm
  rw [List.dropLast_eq_take, hl, Nat.add_sub_cancel, List.take_add, List.take_add] at h1
  exact h1.symm

theorem spineWith_sound {ev : Expr → Option Expr} (hev : ∀ e v, ev e = some v → SrcEval σ C e v)
    {c : Name} {us : List Level} {as : List Expr} {v : Expr}
    (h : spineWith σ ev c us as = some v) : SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
  unfold spineWith at h
  split at h
  · rename_i cv hcv
    split at h
    · rename_i hlen
      cases hm : as.mapM ev with
      | none => rw [hm] at h; cases h
      | some vs =>
        rw [hm] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hl, hp⟩ := mapM_some hm
        exact .ctor hcv hlen hl (fun i a w h1 h2 => hev a w (hp i a w h1 h2))
    · cases h
  · split at h
    · rename_i iv hiv
      split at h
      · rename_i hlen
        split at h
        · rename_i m hm
          split at h
          · rename_i mv hmv
            split at h
            · rename_i i fs hcv
              split at h
              · rename_i alt halt
                exact .casesIota hiv hlen hm (hev m mv hmv) (ctorView_sound hcv) halt (hev _ v h)
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

theorem recWith_sound {ev : Expr → Option Expr} (hev : ∀ e v, ev e = some v → SrcEval σ C e v)
    {c : Name} {us : List Level} {rv : RecursorVal} {as : List Expr} {v : Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (h : recWith σ ev c us rv as = some v) :
    SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
  unfold recWith at h
  split at h
  · cases h
  · rename_i T₀ Ts hall
    split at h
    · cases h
    · rename_i iv₀ hind
      split at h
      · rename_i hcond
        obtain ⟨hnn, hnm, hni, hlen⟩ := hcond
        split at h
        · rename_i rvs j hrvs hj
          split at h
          · rename_i motives minors hshape
            split at h
            · rename_i hok
              obtain ⟨hrs, hihs, hmemb⟩ := blockOK_sound hok
              split at h
              · rename_i maj mvs hmaj hmvs
                split at h
                · rename_i mj hmj
                  split at h
                  · rename_i k rl fs hrv
                    obtain ⟨hrl, hrvv⟩ := ruleView_sound hrv
                    unfold recTail at h
                    split at h
                    · rename_i mi mk hmi hmk
                      split at h
                      · rename_i rfs ihvs hrfs hihvs
                        split at h
                        · rename_i hrlen
                          rw [split4 hlen hmaj]
                          obtain ⟨jlt, hjc⟩ := motiveIdx_sound hj
                          have hrvj : rvs[j]? = some rv := blockRecs_get hrvs jlt (hjc ▸ hcr)
                          obtain ⟨hml, hmp⟩ := mapM_some hmvs
                          obtain ⟨-, hrp⟩ := mapM_some hrfs
                          obtain ⟨-, hip⟩ := mapM_some hihvs
                          refine SrcEval.recIotaNested hcr hall hind hnn hnm hrvs hrvj hjc.symm hni
                            hrs hihs hmemb ?_ ?_ ?_ hml
                            (fun i m mv h1 h2 => hev _ _ (hmp i m mv h1 h2)) (hev _ _ hmj) hrl hrvv
                            hmi hmk hrfs hrlen ?_ (hev _ _ h)
                          · simp only [List.length_take]; omega
                          · simp only [List.length_take, List.length_drop]; omega
                          · simp only [List.length_take, List.length_drop]; omega
                          · intro i hh f w h1 h2 h3
                            have e1 := hrp i hh f h1 h2
                            have e2 := hip i hh w h1 h3
                            rw [e1] at e2
                            exact hev _ _ e2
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

theorem evalN_sound (σ : EvalEnv) (C : Expr → Expr → Prop) :
    ∀ (n : Nat) (e v : Expr), evalN σ n e = some v → SrcEval σ C e v := by
  intro n
  induction n with
  | zero => intro e v h; simp [evalN] at h
  | succ n ih =>
    have hspine : ∀ (c : Name) (us : List Level) (as : List Expr) (v : Expr),
        spineWithN σ (evalN σ n) c us as = some v →
          SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
      intro c us as v h
      unfold spineWithN at h
      split at h
      · rename_i rv hcr
        exact recWith_sound ih hcr h
      · exact spineWith_sound ih h
    have hbeta : ∀ f a v, shortB σ (.app f a) = false → betaWith (evalN σ n) f a = some v →
        SrcEval σ C (.app f a) v := by
      intro f a v hs h
      unfold betaWith at h
      split at h
      · rename_i x A b bi hf
        cases ha : evalN σ n a with
        | none => rw [ha] at h; cases h
        | some a' =>
          rw [ha] at h
          exact .beta (not_short_of hs) (ih f _ hf) (ih a a' ha) (ih _ v h)
      · cases h
    intro e v h
    cases e with
    | lam x A b bi => simp only [evalN, Option.some.injEq] at h; subst h; exact .atom trivial
    | sort l => simp only [evalN, Option.some.injEq] at h; subst h; exact .atom trivial
    | forallE x A b bi => simp only [evalN, Option.some.injEq] at h; subst h; exact .atom trivial
    | lit l =>
      cases l with
      | natVal k => simp only [evalN, Option.some.injEq] at h; subst h; exact .lit
      | strVal s => simp [evalN] at h
    | mdata d x => simp only [evalN] at h; exact .mdata (ih x v h)
    | const c us =>
      simp only [evalN] at h
      split at h
      · rename_i ha
        simp only [Option.some.injEq] at h
        subst h
        exact .constAtom ha
      · split at h
        · rename_i ci body hu
          exact .delta hu (ih _ v h)
        · exact hspine c us [] v h
    | app f a =>
      simp only [evalN] at h
      split at h
      · rename_i c us hfn
        split at h
        · have := hspine c us (argsOf (.app f a)) v h
          rw [← hfn, mkAppN_argsOf] at this
          exact this
        · rename_i hs
          exact hbeta f a v (by simpa using hs) h
      · rename_i hfn
        have hs : shortB σ (.app f a) = false := by
          unfold shortB
          split
          · rename_i c us h'
            exact absurd h' (hfn c us)
          · rfl
        exact hbeta f a v hs h
    | bvar _ => simp [evalN] at h
    | fvar _ => simp [evalN] at h
    | mvar _ => simp [evalN] at h
    | letE _ _ _ _ _ => simp [evalN] at h
    | proj _ _ _ => simp [evalN] at h

end Sound

end EraseProof.Nest
