import LcnfProof.Keq.EvalRec
import LcnfProof.Nest.EvalMut

/-!
# The step `deltaRec` of an evaluator, with a conversion oracle

The rule `deltaRec` of the source semantics unfolds a definition by structural recursion to its
pre-definition. It has a premise `C`: the applications of the constant and of the pre-definition to
the values of the arguments are related by `C`.

* `recWithC orc ev c ci pre us as`: the step of an evaluator `ev` for this rule. It evaluates the
  arguments to values `vs`, asks the oracle `orc c us vs`, and evaluates the pre-definition applied
  to `vs` if the oracle accepts.
* `CRecC σ orc C`: `C` holds of every pair that the oracle accepts. The oracle of `SrcEvalConv.lean`
  checks Metalean's conversion, and `C` is then the premise `SrcConv` of the erasure theorems.
-/

open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq

namespace EraseProof.ProgModel.Gen

/-- `deltaRec` with the evaluator `ev` of the premises and the oracle `orc`. -/
def recWithC (orc : Name → List Level → List Expr → Bool) (ev : Expr → Option Expr)
    (c : Name) (ci : ConstantInfo) (pre : Expr) (us : List Level) (as : List Expr) : Option Expr :=
  if as.length = lamArity pre then
    (as.mapM ev).bind fun vs =>
      if orc c us vs then ev (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) else none
  else none

/-- Saturated special spines: the recursor ι of a single block or of a mutual block
(`Nest.recWith`, `Nest.recMutWith`, the rules `recIota`, `recIotaMut`), else constructors and
recognized `casesOn` (`spineR`). -/
def spineRC (σ : EvalEnv) (ev : Expr → Option Expr) (c : Name) (us : List Level)
    (as : List Expr) : Option Expr :=
  match findDecl σ.decls c with
  | some (.recInfo rv) =>
    match EraseProof.Nest.recWith σ ev c us rv as with
    | some v => some v
    | none => EraseProof.Nest.recMutWith σ ev c us rv as
  | _ => spineR σ ev c us as

/-- The evaluator (structural in the fuel, so that the kernel reduces it). -/
def evalRC (σ : EvalEnv) (orc : Name → List Level → List Expr → Bool) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .lam .. | .sort _ | .forallE .. => some e
    | .lit (.natVal k) => some (.lit (.natVal k))
    | .mdata _ x => evalRC σ orc n x
    | .letE _ _ v b _ => (evalRC σ orc n v).bind fun v' => evalRC σ orc n (b.instantiate1' v')
    | .const c us =>
      if σ.isAtom c then some (.const c us)
      else match σ.unfold? c with
        | some (ci, body) => evalRC σ orc n (Pure.instLevels ci.levelParams us body)
        | none => spineRC σ (evalRC σ orc n) c us []
    | .app f a =>
      match e.getAppFn with
      | .const c us =>
        if shortB σ e then spineRC σ (evalRC σ orc n) c us (argsOf e)
        else match recHead? σ c with
          | some (ci, pre) => recWithC orc (evalRC σ orc n) c ci pre us (argsOf e)
          | none => betaCongR σ (evalRC σ orc n) f a
      | _ => betaCongR σ (evalRC σ orc n) f a
    | .proj S i x => (evalRC σ orc n x).bind fun m =>
      match ctorView σ S m with
      | some (0, fs) => fs[i]?
      | _ => none
    | _ => none


/-- The conversion premise holds of every pair that the oracle accepts. -/
def CRecC (σ : EvalEnv) (orc : Name → List Level → List Expr → Bool) (C : Expr → Expr → Prop) :
    Prop :=
  ∀ c us ci pre (vs : List Expr), recHead? σ c = some (ci, pre) → orc c us vs = true →
    C (mkAppN (.const c us) vs.toArray) (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray)

theorem evalRC_sound (σ : EvalEnv) (orc : Name → List Level → List Expr → Bool)
    (C : Expr → Expr → Prop) (hC : CRecC σ orc C) :
    ∀ (n : Nat) (e v : Expr), evalRC σ orc n e = some v → SrcEval σ C e v := by
  intro n
  induction n with
  | zero => intro e v h; simp [evalRC] at h
  | succ n ih =>
    have hspine : ∀ (c : Name) (us : List Level) (as : List Expr) (v : Expr),
        spineR σ (evalRC σ orc n) c us as = some v → SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
      intro c us as v h
      unfold spineR at h
      split at h
      · rename_i cv hcv
        split at h
        · rename_i hlen
          cases hm : as.mapM (evalRC σ orc n) with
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
    have hspineRC : ∀ (c : Name) (us : List Level) (as : List Expr) (v : Expr),
        spineRC σ (evalRC σ orc n) c us as = some v →
          SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
      intro c us as v h
      unfold spineRC at h
      split at h
      · rename_i rv hcr
        split at h
        · rename_i w hw
          cases h
          exact EraseProof.Nest.recWith_sound (fun e v h => ih e v h) hcr hw
        · exact EraseProof.Nest.recMutWith_sound (fun e v h => ih e v h) hcr h
      · exact hspine c us as v h
    have hbeta0 : ∀ f a v, shortB σ (.app f a) = false → betaWith (evalRC σ orc n) f a = some v →
        SrcEval σ C (.app f a) v := by
      intro f a v hs h
      unfold betaWith at h
      split at h
      · rename_i x A b bi hf
        cases ha : evalRC σ orc n a with
        | none => rw [ha] at h; cases h
        | some a' =>
          rw [ha] at h
          exact .beta (not_short_of hs) (ih f _ hf) (ih a a' ha) (ih _ v h)
      · cases h
    have hbeta : ∀ f a v, shortB σ (.app f a) = false → betaCongR σ (evalRC σ orc n) f a = some v →
        SrcEval σ C (.app f a) v := by
      intro f a v hs h
      unfold betaCongR at h
      cases hb : betaWith (evalRC σ orc n) f a with
      | some v' => rw [hb] at h; cases h; exact hbeta0 f a _ hs hb
      | none =>
        rw [hb] at h
        cases hf : evalRC σ orc n f with
        | none => rw [hf] at h; cases h
        | some f' =>
          rw [hf] at h
          simp only at h
          split at h
          · rename_i hcg
            cases ha : evalRC σ orc n a with
            | none => rw [ha] at h; cases h
            | some a' =>
              rw [ha] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              exact .appCong (not_short_of hs) (ih f f' hf) (not_blocksCong_of_congHeadB hcg)
                (ih a a' ha)
          · cases h
    have hrec : ∀ c us ci pre (as : List Expr) v, recHead? σ c = some (ci, pre) →
        recWithC orc (evalRC σ orc n) c ci pre us as = some v →
        SrcEval σ C (mkAppN (.const c us) as.toArray) v := by
      intro c us ci pre as v hh h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := recHead_sound hh
      unfold recWithC at h
      split at h
      · rename_i hlen
        cases hm : as.mapM (evalRC σ orc n) with
        | none => rw [hm] at h; cases h
        | some vs =>
          rw [hm] at h
          simp only [Option.bind_some] at h
          obtain ⟨hl, hp⟩ := mapM_some hm
          split at h
          · rename_i hcv
            exact .deltaRec h1 h2 h3 h4 h5 h6 h7 hlen hl (fun i a w h1 h2 => ih a w (hp i a w h1 h2))
              (hC c us ci pre vs hh hcv) (ih _ v h)
          · cases h
      · cases h
    intro e v h
    cases e with
    | lam x A b bi => simp only [evalRC, Option.some.injEq] at h; subst h; exact .atom trivial
    | sort l => simp only [evalRC, Option.some.injEq] at h; subst h; exact .atom trivial
    | forallE x A b bi => simp only [evalRC, Option.some.injEq] at h; subst h; exact .atom trivial
    | lit l =>
      cases l with
      | natVal k => simp only [evalRC, Option.some.injEq] at h; subst h; exact .lit
      | strVal s => simp [evalRC] at h
    | mdata d x => simp only [evalRC] at h; exact .mdata (ih x v h)
    | const c us =>
      simp only [evalRC] at h
      split at h
      · rename_i ha
        simp only [Option.some.injEq] at h
        subst h
        exact .constAtom ha
      · split at h
        · rename_i ci body hu
          exact .delta hu (ih _ v h)
        · exact hspineRC c us [] v h
    | app f a =>
      simp only [evalRC] at h
      split at h
      · rename_i c us hfn
        split at h
        · have := hspineRC c us (argsOf (.app f a)) v h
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
    | bvar _ => simp [evalRC] at h
    | fvar _ => simp [evalRC] at h
    | mvar _ => simp [evalRC] at h
    | letE x T val b nd =>
      simp only [evalRC] at h
      cases hv : evalRC σ orc n val with
      | none => rw [hv] at h; cases h
      | some v' =>
        rw [hv] at h
        exact .zeta (ih val v' hv) (ih _ v h)
    | proj S i x =>
      simp only [evalRC] at h
      cases hx : evalRC σ orc n x with
      | none => rw [hx] at h; cases h
      | some m =>
        rw [hx] at h
        simp only [Option.bind_some] at h
        split at h
        · rename_i fs hcv
          exact .proj (ih x m hx) (ctorView_sound hcv) h
        · cases h


end EraseProof.ProgModel.Gen
