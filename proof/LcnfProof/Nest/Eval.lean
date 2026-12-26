import LcnfProof.Nest.Value

/-!
# Computed views of application spines

Computable versions of two notions that the rules of source evaluation read.

* `argsOf e`: the arguments of the application spine `e`; `e` is its head applied to them
  (`mkAppN_argsOf`).
* `shortB σ e` computes `ShortSpine σ e`: if it is false, `e` is not a short spine (`not_short_of`).
* `ctorView σ T m` reads `m` as a value of the inductive `T`: the index of the constructor and the
  fields. A result is a `CtorValue` (`ctorView_sound`).
-/

open Lean Erasure

namespace EraseProof.Nest

/-! ## Spines -/

/-- The arguments of an application spine. -/
abbrev argsOf : Expr → List Expr := Steps.spineArgs

theorem mkAppN_argsOf (e : Expr) : mkAppN e.getAppFn (argsOf e).toArray = e := Steps.mkAppN_spine e

theorem getAppNumArgs_eq (e : Expr) : e.getAppNumArgs = (argsOf e).length := Steps.numArgs_eq e

/-- `ShortSpine`, decided. -/
def shortB (σ : EvalEnv) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => match specialArity σ c with
    | some ar => decide ((argsOf e).length ≤ ar)
    | none => false
  | _ => false

theorem not_short_of {σ : EvalEnv} {e : Expr} (h : shortB σ e = false) : ¬ ShortSpine σ e := by
  rintro ⟨c, us, ar, h1, h2, h3⟩
  unfold shortB at h
  rw [h1] at h
  simp only [h2] at h
  rw [getAppNumArgs_eq] at h3
  simp [h3] at h

theorem mapM_some {α β : Type} {g : α → Option β} :
    ∀ {as : List α} {vs : List β}, as.mapM g = some vs →
      as.length = vs.length ∧ ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → g a = some v
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ _ _ h => by simp at h⟩
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind] at h
    cases ha : g a with
    | none => rw [ha] at h; cases h
    | some w =>
      rw [ha] at h
      cases has : as.mapM g with
      | none => rw [has] at h; cases h
      | some ws =>
        rw [has] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        obtain ⟨hl, hp⟩ := mapM_some has
        refine ⟨by simp [hl], ?_⟩
        intro i x y h1 h2
        cases i with
        | zero => simp at h1 h2; subst h1 h2; exact ha
        | succ i => exact hp i x y (by simpa using h1) (by simpa using h2)

/-! ## Constructor values -/

/-- The constructor value decomposition of `mv` for the inductive `T`: the constructor's index
and the fields. -/
def ctorView (σ : EvalEnv) (T : Name) (mv : Expr) : Option (Nat × List Expr) :=
  match mv.getAppFn with
  | .const C _ => match findDecl σ.decls C with
    | some (.ctorInfo cv) =>
      if cv.induct = T ∧ (argsOf mv).length = cv.numParams + cv.numFields then
        some (cv.cidx, (argsOf mv).drop cv.numParams)
      else none
    | _ => none
  | _ => none

theorem ctorView_sound {σ : EvalEnv} {T : Name} {mv : Expr} {i : Nat} {fs : List Expr}
    (h : ctorView σ T mv = some (i, fs)) : CtorValue σ T mv i fs := by
  unfold ctorView at h
  split at h
  · rename_i C us hC
    split at h
    · rename_i cv hcv
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨C, us, cv, (argsOf mv).take cv.numParams, hcv, hc.1, rfl, ?_, ?_, ?_⟩
        · simp [List.length_take, hc.2]
        · simp [List.length_drop, hc.2]
        · rw [List.take_append_drop, ← hC, mkAppN_argsOf]
      · cases h
    · cases h
  · cases h

/-- β with the evaluator `ev` of the premises. -/
def betaWith (ev : Expr → Option Expr) (f a : Expr) : Option Expr :=
  match ev f with
  | some (.lam _ _ b _) => (ev a).bind fun a' => ev (b.instantiate1' a')
  | _ => none

/-- A saturated constructor or `casesOn` spine `c us as`, with the evaluator `ev` of the
premises. -/
def spineWith (σ : EvalEnv) (ev : Expr → Option Expr) (c : Name) (us : List Level)
    (as : List Expr) : Option Expr :=
  match findDecl σ.decls c with
  | some (.ctorInfo cv) =>
    if as.length = cv.numParams + cv.numFields then
      (as.mapM ev).map fun vs => mkAppN (.const c us) vs.toArray
    else none
  | _ => match σ.casesOn? c with
    | some iv =>
      if as.length = casesArity iv then
        match as[casesMajor iv]? with
        | some m => match ev m with
          | some mv => match ctorView σ iv.name mv with
            | some (i, fs) => match as[casesMajor iv + 1 + i]? with
              | some alt => ev (mkAppN alt fs.toArray)
              | none => none
            | none => none
          | none => none
        | none => none
      else none
    | none => none

/-- The evaluator (structural in the fuel, so that the kernel reduces it). -/
def evalF (σ : EvalEnv) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .lam .. | .sort _ | .forallE .. => some e
    | .lit (.natVal k) => some (.lit (.natVal k))
    | .mdata _ x => evalF σ n x
    | .const c us =>
      if σ.isAtom c then some (.const c us)
      else match σ.unfold? c with
        | some (ci, body) => evalF σ n (Pure.instLevels ci.levelParams us body)
        | none => spineWith σ (evalF σ n) c us []
    | .app f a =>
      match e.getAppFn with
      | .const c us =>
        if shortB σ e then spineWith σ (evalF σ n) c us (argsOf e)
        else betaWith (evalF σ n) f a
      | _ => betaWith (evalF σ n) f a
    | _ => none

/-! ## Soundness -/

theorem evalF_sound (σ : EvalEnv) (C : Expr → Expr → Prop) :
    ∀ (n : Nat) (e v : Expr), evalF σ n e = some v → SrcEval σ C e v := by
  intro n
  induction n with
  | zero => intro e v h; simp [evalF] at h
  | succ n ih =>
    have hspine : ∀ (c : Name) (us : List Level) (as : List Expr) (v : Expr),
        spineWith σ (evalF σ n) c us as = some v → SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
      intro c us as v h
      unfold spineWith at h
      split at h
      · rename_i cv hcv
        split at h
        · rename_i hlen
          cases hm : as.mapM (evalF σ n) with
          | none => rw [hm] at h; cases h
          | some vs =>
            rw [hm] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hl, hp⟩ := mapM_some hm
            exact .ctor hcv hlen hl (fun i a w h1 h2 => ih a w (hp i a w h1 h2))
        · cases h
      · rename_i hnot
        split at h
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
                    exact .casesIota hiv hlen hm (ih m mv hmv) (ctorView_sound hcv) halt
                      (ih _ v h)
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
    have hbeta : ∀ f a v, shortB σ (.app f a) = false → betaWith (evalF σ n) f a = some v →
        SrcEval σ C (.app f a) v := by
      intro f a v hs h
      unfold betaWith at h
      split at h
      · rename_i x A b bi hf
        cases ha : evalF σ n a with
        | none => rw [ha] at h; cases h
        | some a' =>
          rw [ha] at h
          exact .beta (not_short_of hs) (ih f _ hf) (ih a a' ha) (ih _ v h)
      · cases h
    intro e v h
    cases e with
    | lam x A b bi => simp only [evalF, Option.some.injEq] at h; subst h; exact .atom trivial
    | sort l => simp only [evalF, Option.some.injEq] at h; subst h; exact .atom trivial
    | forallE x A b bi => simp only [evalF, Option.some.injEq] at h; subst h; exact .atom trivial
    | lit l =>
      cases l with
      | natVal k => simp only [evalF, Option.some.injEq] at h; subst h; exact .lit
      | strVal s => simp [evalF] at h
    | mdata d x => simp only [evalF] at h; exact .mdata (ih x v h)
    | const c us =>
      simp only [evalF] at h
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
      simp only [evalF] at h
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
    | bvar _ => simp [evalF] at h
    | fvar _ => simp [evalF] at h
    | mvar _ => simp [evalF] at h
    | letE _ _ _ _ _ => simp [evalF] at h
    | proj _ _ _ => simp [evalF] at h

/-! ## First-order values, decided -/

/-- A sufficient test for `FirstOrderValue` (the `ctor` and `atom` cases), with fuel. -/
def foB (σ : EvalEnv) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match e.getAppFn with
    | .const c _ =>
      match findDecl σ.decls c with
      | some (.ctorInfo cv) =>
        match findDecl σ.decls cv.induct with
        | some (.inductInfo iv) =>
          match arityShape iv.type with
          | some (_, u) => u.isNeverZero && decide ((argsOf e).length = cv.numParams + cv.numFields)
              && (argsOf e).attach.all fun ⟨a, _⟩ => foB σ n a
          | none => false
        | _ => false
      | _ => atomB σ e
    | _ => false
where
  atomB (σ : EvalEnv) : Expr → Bool
    | .const c _ => σ.isAtom c
    | .app f _ => atomB σ f
    | _ => false

theorem atomB_sound (σ : EvalEnv) : ∀ e, foB.atomB σ e = true → AtomSpine σ e
  | .const c us, h => .const h
  | .app f _, h => .app (atomB_sound σ f h)
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .lam .., h | .forallE .., h
  | .letE .., h | .lit _, h | .mdata .., h | .proj .., h => by simp [foB.atomB] at h

theorem foB_sound (σ : EvalEnv) : ∀ (n : Nat) (e : Expr), foB σ n e = true → FirstOrderValue σ e
  | 0, _, h => by simp [foB] at h
  | n + 1, e, h => by
    unfold foB at h
    split at h
    · rename_i c us hfn
      split at h
      · rename_i cv hcv
        split at h
        · rename_i iv hiv
          split at h
          · rename_i k u har
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
            obtain ⟨⟨hnz, hlen⟩, hall⟩ := h
            have := FirstOrderValue.ctor (σ := σ) (us := us) hcv hiv har hnz hlen
              (fun a ha => foB_sound σ n a (hall ⟨a, ha⟩ (List.mem_attach _ _)))
            rw [← hfn, mkAppN_argsOf] at this
            exact this
          · cases h
        · cases h
      · exact .atom (atomB_sound σ e h)
    · cases h

end EraseProof.Nest
