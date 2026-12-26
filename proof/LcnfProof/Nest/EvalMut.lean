import LcnfProof.Nest.EvalNested

/-!
# A checked evaluator with the block ι of mutual blocks

`evalM σ n e` extends `evalN` by the rule `recIotaMut` of `SrcEval` (the recursor `T.rec` of a
type `T` of a block without indices, the induction hypotheses by the recursors of the members), so
that it evaluates the translated program `P'` of a nested block, whose block is mutual.
`evalM_sound`: a result is a `SrcEval` derivation, for every conversion premise `C`. The evaluator
reduces in the kernel.
-/

open Lean Erasure

namespace EraseProof.Nest

/-- Equality of levels, decided structurally. -/
def levelEqB : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEqB a b
  | .max a b, .max c d => levelEqB a c && levelEqB b d
  | .imax a b, .imax c d => levelEqB a c && levelEqB b d
  | .param n, .param m => n == m
  | .mvar n, .mvar m => n.name == m.name
  | _, _ => false

theorem levelEqB_sound : ∀ a b, levelEqB a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => by rw [levelEqB_sound a b h]
  | .max a b, .max c d, h => by
    simp only [levelEqB, Bool.and_eq_true] at h
    rw [levelEqB_sound a c h.1, levelEqB_sound b d h.2]
  | .imax a b, .imax c d, h => by
    simp only [levelEqB, Bool.and_eq_true] at h
    rw [levelEqB_sound a c h.1, levelEqB_sound b d h.2]
  | .param n, .param m, h => by simp only [levelEqB, beq_iff_eq] at h; rw [h]
  | .mvar ⟨n⟩, .mvar ⟨m⟩, h => by simp only [levelEqB, beq_iff_eq] at h; rw [h]
  | .zero, .succ _, h | .zero, .max .., h | .zero, .imax .., h | .zero, .param _, h
  | .zero, .mvar _, h | .succ _, .zero, h | .succ _, .max .., h | .succ _, .imax .., h
  | .succ _, .param _, h | .succ _, .mvar _, h | .max .., .zero, h | .max .., .succ _, h
  | .max .., .imax .., h | .max .., .param _, h | .max .., .mvar _, h | .imax .., .zero, h
  | .imax .., .succ _, h | .imax .., .max .., h | .imax .., .param _, h | .imax .., .mvar _, h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max .., h | .param _, .imax .., h
  | .param _, .mvar _, h | .mvar _, .zero, h | .mvar _, .succ _, h | .mvar _, .max .., h
  | .mvar _, .imax .., h | .mvar _, .param _, h => by simp [levelEqB] at h

def optLevelEqB : Option Level → Option Level → Bool
  | none, none => true
  | some a, some b => levelEqB a b
  | _, _ => false

theorem optLevelEqB_sound : ∀ a b, optLevelEqB a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => by rw [levelEqB_sound a b h]
  | none, some _, h | some _, none, h => by simp [optLevelEqB] at h

/-- The sibling condition of `recIotaMut`, decided. -/
def sibOK (σ : EvalEnv) (rv : RecursorVal) (cvs : List ConstructorVal)
    (motives : List (List Name)) (minors : List RecMinor) : Bool :=
  rv.all.all fun T' => match findDecl σ.decls (mkRecName T') with
    | some (.recInfo r) => decide (r.all = rv.all) &&
        decide (recShape r.numParams r.numMotives r.type (cvs.map (·.numFields)) =
          some (motives, minors))
    | _ => false

theorem sibOK_sound {σ : EvalEnv} {rv : RecursorVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} (h : sibOK σ rv cvs motives minors = true) :
    ∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
      rv'.all = rv.all ∧
      recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
        some (motives, minors) := by
  intro T' hT'
  unfold sibOK at h
  have h1 := List.all_eq_true.1 h T' hT'
  split at h1
  · rename_i r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨r, hr, h1.1, h1.2⟩
  · cases h1

/-- The sort condition of `recIotaMut`, decided. -/
def sortOK (ivs : List InductiveVal) : Bool :=
  ivs.all fun iv => ivs.all fun iv' =>
    optLevelEqB ((arityShape iv.type).map Prod.snd) ((arityShape iv'.type).map Prod.snd)

theorem sortOK_sound {ivs : List InductiveVal} (h : sortOK ivs = true) :
    ∀ iv ∈ ivs, ∀ iv' ∈ ivs,
      (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd := by
  intro iv hiv iv' hiv'
  unfold sortOK at h
  exact optLevelEqB_sound _ _ (List.all_eq_true.1 (List.all_eq_true.1 h iv hiv) iv' hiv')

/-- The step after the major in a mutual block. -/
def recTailMut (ev : Expr → Option Expr) (us : List Level) (rv : RecursorVal)
    (ivs : List InductiveVal) (j : Nat) (minors : List RecMinor) (as mvs : List Expr) (k : Nat)
    (fs : List Expr) : Option Expr :=
  match minors[((ivs.take j).map (·.ctors.length)).sum + k]?,
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? with
  | some mi, some mk =>
    match mi.ihs.mapM (fun h => fs[h.field]?), mi.ihs.mapM (fun h => (fs[h.field]?).bind fun f =>
        ev (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (recPs rv as ++ recMs rv as ++ mvs ++ [f]).toArray)) with
    | some rfs, some ihvs =>
      if rfs.length = ihvs.length then ev (mkAppN mk (fs ++ ihvs).toArray) else none
    | _, _ => none
  | _, _ => none

/-- A saturated spine `c us as` of the recursor `c = T.rec` of a type `T` of a block. -/
def recMutWith (σ : EvalEnv) (ev : Expr → Option Expr) (c : Name) (us : List Level)
    (rv : RecursorVal) (as : List Expr) : Option Expr :=
  match rv.all.find? (fun T => mkRecName T == c) with
  | none => none
  | some T =>
    match σ.recBlock? rv, rv.all.idxOf? T with
    | some (ivs, cvs), some j =>
      match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
      | some (motives, minors) =>
        if rv.numIndices = 0 ∧ (∀ iv ∈ ivs, iv.numIndices = 0) ∧
            (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
              (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map
                fun f => (f, [])) ∧
            (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length) ∧
            sibOK σ rv cvs motives minors = true ∧ sortOK ivs = true ∧
            as.length = rv.numParams + rv.numMotives + rv.numMinors + 1 then
          match as.getLast?, (recMins rv as).mapM ev with
          | some maj, some mvs =>
            match ev maj with
            | some mj =>
              match ctorView σ T (natLitCtor mj) with
              | some (k, fs) => recTailMut ev us rv ivs j minors as mvs k fs
              | none => none
            | none => none
          | _, _ => none
        else none
      | none => none
    | _, _ => none

/-- Saturated spines with both recursor rules. -/
def spineWithM (σ : EvalEnv) (ev : Expr → Option Expr) (c : Name) (us : List Level)
    (as : List Expr) : Option Expr :=
  match findDecl σ.decls c with
  | some (.recInfo rv) =>
    match recWith σ ev c us rv as with
    | some v => some v
    | none => recMutWith σ ev c us rv as
  | _ => spineWith σ ev c us as

/-- The evaluator (structural in the fuel, so that the kernel reduces it). -/
def evalM (σ : EvalEnv) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .lam .. | .sort _ | .forallE .. => some e
    | .lit (.natVal k) => some (.lit (.natVal k))
    | .mdata _ x => evalM σ n x
    | .const c us =>
      if σ.isAtom c then some (.const c us)
      else match σ.unfold? c with
        | some (ci, body) => evalM σ n (Pure.instLevels ci.levelParams us body)
        | none => spineWithM σ (evalM σ n) c us []
    | .app f a =>
      match e.getAppFn with
      | .const c us =>
        if shortB σ e then spineWithM σ (evalM σ n) c us (argsOf e)
        else betaWith (evalM σ n) f a
      | _ => betaWith (evalM σ n) f a
    | _ => none

section Sound

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem recMutWith_sound {ev : Expr → Option Expr} (hev : ∀ e v, ev e = some v → SrcEval σ C e v)
    {c : Name} {us : List Level} {rv : RecursorVal} {as : List Expr} {v : Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (h : recMutWith σ ev c us rv as = some v) :
    SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
  unfold recMutWith at h
  split at h
  · cases h
  · rename_i T hT
    have hTm : T ∈ rv.all := List.mem_of_find?_eq_some hT
    have hcT : c = mkRecName T := by
      have h0 := List.find?_some hT
      simp only [beq_iff_eq] at h0
      exact h0.symm
    split at h
    · rename_i ivs cvs j hblk hj
      split at h
      · rename_i motives minors hshape
        split at h
        · rename_i hcond
          obtain ⟨hni, hniv, hihs, hmemb, hsib, hsort, hlen⟩ := hcond
          split at h
          · rename_i maj mvs hmaj hmvs
            split at h
            · rename_i mj hmj
              split at h
              · rename_i k fs hcv
                unfold recTailMut at h
                split at h
                · rename_i mi mk hmi hmk
                  split at h
                  · rename_i rfs ihvs hrfs hihvs
                    split at h
                    · rename_i hrlen
                      rw [split4 hlen hmaj]
                      obtain ⟨hml, hmp⟩ := mapM_some hmvs
                      obtain ⟨-, hrp⟩ := mapM_some hrfs
                      obtain ⟨-, hip⟩ := mapM_some hihvs
                      refine SrcEval.recIotaMut hcr hTm hcT hblk hni hniv hj hshape hihs hmemb
                        (sibOK_sound hsib) (sortOK_sound hsort) ?_ ?_ ?_ hml
                        (fun i m mv h1 h2 => hev _ _ (hmp i m mv h1 h2)) (hev _ _ hmj)
                        (ctorView_sound hcv) hmi hmk hrfs hrlen ?_ (hev _ _ h)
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

theorem evalM_sound (σ : EvalEnv) (C : Expr → Expr → Prop) :
    ∀ (n : Nat) (e v : Expr), evalM σ n e = some v → SrcEval σ C e v := by
  intro n
  induction n with
  | zero => intro e v h; simp [evalM] at h
  | succ n ih =>
    have hspine : ∀ (c : Name) (us : List Level) (as : List Expr) (v : Expr),
        spineWithM σ (evalM σ n) c us as = some v →
          SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
      intro c us as v h
      unfold spineWithM at h
      split at h
      · rename_i rv hcr
        split at h
        · rename_i w hw
          cases h
          exact recWith_sound ih hcr hw
        · exact recMutWith_sound ih hcr h
      · exact spineWith_sound ih h
    have hbeta : ∀ f a v, shortB σ (.app f a) = false → betaWith (evalM σ n) f a = some v →
        SrcEval σ C (.app f a) v := by
      intro f a v hs h
      unfold betaWith at h
      split at h
      · rename_i x A b bi hf
        cases ha : evalM σ n a with
        | none => rw [ha] at h; cases h
        | some a' =>
          rw [ha] at h
          exact .beta (not_short_of hs) (ih f _ hf) (ih a a' ha) (ih _ v h)
      · cases h
    intro e v h
    cases e with
    | lam x A b bi => simp only [evalM, Option.some.injEq] at h; subst h; exact .atom trivial
    | sort l => simp only [evalM, Option.some.injEq] at h; subst h; exact .atom trivial
    | forallE x A b bi => simp only [evalM, Option.some.injEq] at h; subst h; exact .atom trivial
    | lit l =>
      cases l with
      | natVal k => simp only [evalM, Option.some.injEq] at h; subst h; exact .lit
      | strVal s => simp [evalM] at h
    | mdata d x => simp only [evalM] at h; exact .mdata (ih x v h)
    | const c us =>
      simp only [evalM] at h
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
      simp only [evalM] at h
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
    | bvar _ => simp [evalM] at h
    | fvar _ => simp [evalM] at h
    | mvar _ => simp [evalM] at h
    | letE _ _ _ _ _ => simp [evalM] at h
    | proj _ _ _ => simp [evalM] at h

end Sound

end EraseProof.Nest
