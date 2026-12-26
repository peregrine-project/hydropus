import LcnfProof.Nest.Eval

/-!
# Constants that unfold to a pre-definition

A definition by recursion can be evaluated through its compiled pre-definition (`EvalEnv.recPre?`)
instead of its kernel value. `recHead? σ c` computes the declaration and the pre-definition of `c`
when this applies: `c` is a definition, not a recognized `casesOn`, not an atom, not remapped to an
axiom, and its pre-definition has at least one leading λ. `recHead_sound`: a result of `recHead?`
satisfies these conditions.
-/

open Lean Erasure EraseProof EraseProof.Nest

namespace LcnfProof.Keq

/-! ## The computation -/

/-- The declaration and the pre-definition of a constant that is evaluated through its
pre-definition; `none` for any other constant. -/
def recHead? (σ : EvalEnv) (c : Name) : Option (ConstantInfo × Expr) :=
  match findDecl σ.decls c with
  | some ci =>
    if ci.isDefinition = true ∧ (σ.casesOn? c).isNone = true ∧ σ.isAtom c = false ∧
        σ.axiomatized ci = false then
      match σ.recPre? ci with
      | some pre => if 0 < lamArity pre then some (ci, pre) else none
      | none => none
    else none
  | none => none

/-- A saturated constructor or `casesOn` spine `c us as`, with the evaluator `ev` of the
premises; a `Nat.casesOn` on a raw literal continues with the `zero` or `succ` alternative. -/
def spineR (σ : EvalEnv) (ev : Expr → Option Expr) (c : Name) (us : List Level)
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
          | some (.lit (.natVal 0)) =>
            if iv.name = ``Nat then
              match as[casesMajor iv + 1]? with
              | some alt => ev alt
              | none => none
            else none
          | some (.lit (.natVal (k + 1))) =>
            if iv.name = ``Nat then
              match as[casesMajor iv + 2]? with
              | some alt => ev (.app alt (.lit (.natVal k)))
              | none => none
            else none
          | some mv => match ctorView σ iv.name mv with
            | some (i, fs) => match as[casesMajor iv + 1 + i]? with
              | some alt => ev (mkAppN alt fs.toArray)
              | none => none
            | none => none
          | none => none
        | none => none
      else none
    | none => none

/-- `deltaRec` with the evaluator `ev` of the premises. -/
def recWith (ev : Expr → Option Expr) (ci : ConstantInfo) (pre : Expr) (us : List Level)
    (as : List Expr) : Option Expr :=
  if as.length = lamArity pre then
    (as.mapM ev).bind fun vs => ev (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray)
  else none

/-- A spine whose head is an atom constant that is no constructor, `casesOn` or quotient (a type
former such as `List`): its applications are values that block no congruence. -/
def congHeadB (σ : EvalEnv) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => σ.isAtom c && (σ.casesOn? c).isNone &&
      (match findDecl σ.decls c with
        | some (.ctorInfo _) => false
        | some (.quotInfo _) => false
        | _ => true)
  | _ => false

theorem not_blocksCong_of_congHeadB {σ : EvalEnv} {e : Expr} (h : congHeadB σ e = true) :
    ¬ BlocksCong σ e := by
  unfold congHeadB at h
  split at h
  · rename_i c us hfn
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨-, hcs⟩, hcq⟩ := h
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
  · cases h

/-- β, or `appCong` on a spine of a type former (`congHeadB`), with the evaluator `ev` of the
premises. -/
def betaCongR (σ : EvalEnv) (ev : Expr → Option Expr) (f a : Expr) : Option Expr :=
  match betaWith ev f a with
  | some v => some v
  | none => match ev f with
    | some f' => if congHeadB σ f' then (ev a).map fun a' => .app f' a' else none
    | none => none

/-- The evaluator (structural in the fuel, so that the kernel reduces it). -/
def evalR (σ : EvalEnv) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .lam .. | .sort _ | .forallE .. => some e
    | .lit (.natVal k) => some (.lit (.natVal k))
    | .mdata _ x => evalR σ n x
    | .letE _ _ v b _ => (evalR σ n v).bind fun v' => evalR σ n (b.instantiate1' v')
    | .const c us =>
      if σ.isAtom c then some (.const c us)
      else match σ.unfold? c with
        | some (ci, body) => evalR σ n (Pure.instLevels ci.levelParams us body)
        | none => spineR σ (evalR σ n) c us []
    | .app f a =>
      match e.getAppFn with
      | .const c us =>
        if shortB σ e then spineR σ (evalR σ n) c us (argsOf e)
        else match recHead? σ c with
          | some (ci, pre) => recWith (evalR σ n) ci pre us (argsOf e)
          | none => betaCongR σ (evalR σ n) f a
      | _ => betaCongR σ (evalR σ n) f a
    | .proj S i x => (evalR σ n x).bind fun m =>
      match ctorView σ S m with
      | some (0, fs) => fs[i]?
      | _ => none
    | _ => none

/-! ## Soundness -/

/-- The conversion premise holds of every pair that `deltaRec` asks it of. -/
def CRec (σ : EvalEnv) (C : Expr → Expr → Prop) : Prop :=
  ∀ c us ci pre (vs : List Expr), recHead? σ c = some (ci, pre) →
    C (mkAppN (.const c us) vs.toArray) (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray)

theorem cRec_true (σ : EvalEnv) : CRec σ (fun _ _ => True) := fun _ _ _ _ _ _ => trivial

theorem recHead_sound {σ : EvalEnv} {c : Name} {ci : ConstantInfo} {pre : Expr}
    (h : recHead? σ c = some (ci, pre)) :
    findDecl σ.decls c = some ci ∧ ci.isDefinition = true ∧ σ.casesOn? c = none ∧
      σ.isAtom c = false ∧ σ.axiomatized ci = false ∧ σ.recPre? ci = some pre ∧
      0 < lamArity pre := by
  unfold recHead? at h
  split at h
  · rename_i ci' hci
    split at h
    · rename_i hc
      split at h
      · rename_i pre' hpre
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hci, hc.1, Option.isNone_iff_eq_none.mp hc.2.1, hc.2.2.1, hc.2.2.2, hpre, hl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem evalR_sound (σ : EvalEnv) (C : Expr → Expr → Prop) (hC : CRec σ C) :
    ∀ (n : Nat) (e v : Expr), evalR σ n e = some v → SrcEval σ C e v := by
  intro n
  induction n with
  | zero => intro e v h; simp [evalR] at h
  | succ n ih =>
    have hspine : ∀ (c : Name) (us : List Level) (as : List Expr) (v : Expr),
        spineR σ (evalR σ n) c us as = some v → SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
      intro c us as v h
      unfold spineR at h
      split at h
      · rename_i cv hcv
        split at h
        · rename_i hlen
          cases hm : as.mapM (evalR σ n) with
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
              · rename_i hmv
                split at h
                · rename_i hN
                  split at h
                  · rename_i alt halt
                    exact .casesLitZero hiv hN hlen hm (ih m _ hmv) halt (ih _ v h)
                  · cases h
                · cases h
              · rename_i k hmv
                split at h
                · rename_i hN
                  split at h
                  · rename_i alt halt
                    exact .casesLitSucc hiv hN hlen hm (ih m _ hmv) halt (ih _ v h)
                  · cases h
                · cases h
              · split at h
                · rename_i i fs hcv
                  split at h
                  · rename_i alt halt
                    exact .casesIota hiv hlen hm (ih m _ (by assumption)) (ctorView_sound hcv) halt
                      (ih _ v h)
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
    have hbeta0 : ∀ f a v, shortB σ (.app f a) = false → betaWith (evalR σ n) f a = some v →
        SrcEval σ C (.app f a) v := by
      intro f a v hs h
      unfold betaWith at h
      split at h
      · rename_i x A b bi hf
        cases ha : evalR σ n a with
        | none => rw [ha] at h; cases h
        | some a' =>
          rw [ha] at h
          exact .beta (not_short_of hs) (ih f _ hf) (ih a a' ha) (ih _ v h)
      · cases h
    have hbeta : ∀ f a v, shortB σ (.app f a) = false → betaCongR σ (evalR σ n) f a = some v →
        SrcEval σ C (.app f a) v := by
      intro f a v hs h
      unfold betaCongR at h
      cases hb : betaWith (evalR σ n) f a with
      | some v' => rw [hb] at h; cases h; exact hbeta0 f a _ hs hb
      | none =>
        rw [hb] at h
        cases hf : evalR σ n f with
        | none => rw [hf] at h; cases h
        | some f' =>
          rw [hf] at h
          simp only at h
          split at h
          · rename_i hcg
            cases ha : evalR σ n a with
            | none => rw [ha] at h; cases h
            | some a' =>
              rw [ha] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              exact .appCong (not_short_of hs) (ih f f' hf) (not_blocksCong_of_congHeadB hcg)
                (ih a a' ha)
          · cases h
    have hrec : ∀ c us ci pre (as : List Expr) v, recHead? σ c = some (ci, pre) →
        recWith (evalR σ n) ci pre us as = some v →
        SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
      intro c us ci pre as v hh h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := recHead_sound hh
      unfold recWith at h
      split at h
      · rename_i hlen
        cases hm : as.mapM (evalR σ n) with
        | none => rw [hm] at h; cases h
        | some vs =>
          rw [hm] at h
          simp only [Option.bind_some] at h
          obtain ⟨hl, hp⟩ := mapM_some hm
          exact .deltaRec h1 h2 h3 h4 h5 h6 h7 hlen hl (fun i a w h1 h2 => ih a w (hp i a w h1 h2))
            (hC c us ci pre vs hh) (ih _ v h)
      · cases h
    intro e v h
    cases e with
    | lam x A b bi => simp only [evalR, Option.some.injEq] at h; subst h; exact .atom trivial
    | sort l => simp only [evalR, Option.some.injEq] at h; subst h; exact .atom trivial
    | forallE x A b bi => simp only [evalR, Option.some.injEq] at h; subst h; exact .atom trivial
    | lit l =>
      cases l with
      | natVal k => simp only [evalR, Option.some.injEq] at h; subst h; exact .lit
      | strVal s => simp [evalR] at h
    | mdata d x => simp only [evalR] at h; exact .mdata (ih x v h)
    | const c us =>
      simp only [evalR] at h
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
      simp only [evalR] at h
      split at h
      · rename_i c us hfn
        split at h
        · have := hspine c us (argsOf (.app f a)) v h
          rw [← hfn, mkAppN_argsOf] at this
          exact this
        · rename_i hs
          split at h
          · rename_i ci pre hh
            have := hrec c us ci pre (argsOf (.app f a)) v hh h
            rw [← hfn, mkAppN_argsOf] at this
            exact this
          · exact hbeta f a v (by simpa using hs) h
      · rename_i hfn
        have hs : shortB σ (.app f a) = false := by
          unfold shortB
          split
          · rename_i c us h'
            exact absurd h' (hfn c us)
          · rfl
        exact hbeta f a v hs h
    | bvar _ => simp [evalR] at h
    | fvar _ => simp [evalR] at h
    | mvar _ => simp [evalR] at h
    | letE x T val b nd =>
      simp only [evalR] at h
      cases hv : evalR σ n val with
      | none => rw [hv] at h; cases h
      | some v' =>
        rw [hv] at h
        exact .zeta (ih val v' hv) (ih _ v h)
    | proj S i x =>
      simp only [evalR] at h
      cases hx : evalR σ n x with
      | none => rw [hx] at h; cases h
      | some m =>
        rw [hx] at h
        simp only [Option.bind_some] at h
        split at h
        · rename_i fs hcv
          exact .proj (ih x m hx) (ctorView_sound hcv) h
        · cases h

end LcnfProof.Keq
