import LcnfProof.Keq.SimData
import LcnfProof.Keq.Subst
import LcnfProof.Keq.Impl
import LcnfProof.Nest.Eval

/-!
# A projection function applied to a term that is not a value

At the `init` stage every numeral is `OfNat.ofNat Nat k (instOfNatNat k)`, which LCNF computes as
`let i := instOfNatNat k; let x := i.1`. The kernel side reaches the projection by δ of the
projection function `OfNat.ofNat := fun α n self => self.1`; `convStep0` does not take that step,
because the argument `instOfNatNat k` is not fixed (β substitutes only fixed arguments).

`projStep σ e`: when the head of `e` is a constant whose unfolding is `λ x₁ … xₙ, xₙ.i`
(`projBodyN`, a projection function of a structure `S` not in `Prop`) and `e` has exactly `n`
arguments, `e` steps to `.proj S i s` for its last argument `s`, fixed or not. Sound for strict
evaluation (`projStep_sound`): the arguments of the application are evaluated
(`srcEval_app_delta`), the value of `s` evaluates to itself only (`Res`), and the projection of
the value is the projection of `s`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init

open LcnfProof.Keq EraseProof.Nest

/-- `λ x₁ … xₙ, xₙ.i` of a structure `S`: `(n, S, i)`. -/
def projBodyN : Expr → Option (Nat × Name × Nat)
  | .lam _ _ b _ =>
    match projBodyN b with
    | some (n, S, i) => some (n + 1, S, i)
    | none =>
      match b with
      | .proj S i (.bvar 0) => some (1, S, i)
      | _ => none
  | _ => none

theorem projBodyN_lam {x : Name} {t b : Expr} {bi : BinderInfo} {n : Nat} {S : Name} {i : Nat}
    (h : projBodyN (.lam x t b bi) = some (n, S, i)) :
    (∃ m, n = m + 1 ∧ projBodyN b = some (m, S, i)) ∨
      (n = 1 ∧ projBodyN b = none ∧ b = .proj S i (.bvar 0)) := by
  unfold projBodyN at h
  split at h
  · rename_i m S' i' hb
    cases h
    exact .inl ⟨m, rfl, hb⟩
  · rename_i hb
    split at h
    · rename_i S' i'
      cases h
      exact .inr ⟨rfl, hb, rfl⟩
    · cases h

theorem projBodyN_inv : ∀ {E : Expr} {n : Nat} {S : Name} {i : Nat},
    projBodyN E = some (n, S, i) →
      ∃ x t b bi, E = .lam x t b bi ∧
        ((∃ m, n = m + 1 ∧ projBodyN b = some (m, S, i)) ∨
          (n = 1 ∧ projBodyN b = none ∧ b = .proj S i (.bvar 0)))
  | .lam x t b bi, _, _, _, h => ⟨x, t, b, bi, rfl, projBodyN_lam h⟩
  | .bvar _, _, _, _, h | .fvar _, _, _, _, h | .mvar _, _, _, _, h | .sort _, _, _, _, h
  | .const .., _, _, _, h | .app .., _, _, _, h | .forallE .., _, _, _, h
  | .letE .., _, _, _, h | .lit _, _, _, _, h | .mdata .., _, _, _, h | .proj .., _, _, _, h => by
    simp [projBodyN] at h

theorem projBodyN_pos : ∀ {E : Expr} {n : Nat} {S : Name} {i : Nat},
    projBodyN E = some (n, S, i) → 0 < n := by
  intro E n S i h
  obtain ⟨_, _, _, _, -, h | h⟩ := projBodyN_inv h
  · obtain ⟨m, rfl, -⟩ := h; omega
  · omega

/-- The shape survives the instantiation of a loose variable other than that of the projection. -/
theorem projBodyN_inst (a : Expr) : ∀ (b : Expr) (d : Nat) {n : Nat} {S : Name} {i : Nat},
    projBodyN b = some (n, S, i) → projBodyN (b.instantiate1' a d) = some (n, S, i)
  | .lam x t b bi, d, n, S, i, h => by
    rcases projBodyN_lam h with ⟨m, rfl, hb⟩ | ⟨rfl, hb, rfl⟩
    · have ih := projBodyN_inst a b (d + 1) hb
      simp only [Expr.instantiate1', projBodyN, ih]
    · simp [Expr.instantiate1', projBodyN]
  | .bvar _, _, _, _, _, h | .fvar _, _, _, _, _, h | .mvar _, _, _, _, _, h
  | .sort _, _, _, _, _, h | .const .., _, _, _, _, h | .app .., _, _, _, _, h
  | .forallE .., _, _, _, _, h | .letE .., _, _, _, _, h | .lit _, _, _, _, _, h
  | .mdata .., _, _, _, _, h | .proj .., _, _, _, _, h => by
    simp [projBodyN] at h

theorem projBodyN_lamArity : ∀ {E : Expr} {n : Nat} {S : Name} {i : Nat},
    projBodyN E = some (n, S, i) → n ≤ lamArity E
  | .lam x t b bi, n, S, i, h => by
    rcases projBodyN_lam h with ⟨m, rfl, hb⟩ | ⟨rfl, -, rfl⟩
    · have := projBodyN_lamArity hb
      simp only [lamArity]; omega
    · simp [lamArity]
  | .bvar _, _, _, _, h | .fvar _, _, _, _, h | .mvar _, _, _, _, h | .sort _, _, _, _, h
  | .const .., _, _, _, h | .app .., _, _, _, h | .forallE .., _, _, _, h
  | .letE .., _, _, _, h | .lit _, _, _, _, h | .mdata .., _, _, _, h | .proj .., _, _, _, h => by
    simp [projBodyN] at h

/-- β of a projection function on all its arguments is the projection of the last one. -/
theorem betaN_projBodyN : ∀ (vs : List Expr) {E : Expr} {n : Nat} {S : Name} {i : Nat},
    projBodyN E = some (n, S, i) → vs.length = n →
      ∃ s, vs.getLast? = some s ∧ betaN E vs = .proj S i s
  | [], _, n, _, _, h, hl => by
    have := projBodyN_pos h; simp at hl; omega
  | a :: as, E, n, S, i, h, hl => by
    obtain ⟨x, t, b, bi, rfl, hb | ⟨rfl, -, rfl⟩⟩ := projBodyN_inv h
    · obtain ⟨m, rfl, hb⟩ := hb
      have hm := projBodyN_pos hb
      have hl' : as.length = m := by simp at hl; omega
      obtain ⟨s, hs, he⟩ := betaN_projBodyN as (projBodyN_inst a b 0 hb) hl'
      refine ⟨s, ?_, ?_⟩
      · cases as with
        | nil => simp at hl'; omega
        | cons a' as' => simpa using hs
      · simp only [betaN]; exact he
    · have : as = [] := by simpa using hl
      subst this
      refine ⟨a, rfl, ?_⟩
      simp only [betaN, Expr.instantiate1', Nat.lt_irrefl, ite_false, ite_true,
        Keq.liftLooseBVars'_zero]
      rfl

/-- The step of a projection function on its last argument. -/
def projStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const g us =>
    match σ.unfold? g with
    | some (ci, eg) =>
      match projBodyN (Pure.instLevels ci.levelParams us eg) with
      | some (n, S, i) =>
        if (argsOf e).length = n ∧ σ.propInd S = false then (argsOf e).getLast?.map (.proj S i)
        else none
      | none => none
    | none => none
  | _ => none

theorem projStep_sound {σ : EvalEnv} {C : Expr → Expr → Prop} {e e' : Expr}
    (h : projStep σ e = some e') :
    ∀ θ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold projStep at h
  split at h
  · rename_i g us hfn
    split at h
    · rename_i ci eg hu
      split at h
      · rename_i n S i hp
        split at h
        · rename_i hc
          obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
          intro θ v hv
          have he := mkAppN_argsOf e
          rw [hfn] at he
          rw [← he, substF_mkAppN] at hv
          change SrcEval σ C (mkAppN (.const g us) _) v at hv
          obtain ⟨vs, hlen, hargs, hbeta⟩ := srcEval_app_delta hu _
            (by rw [List.length_map, hc.1]; exact projBodyN_lamArity hp) v hv
          obtain ⟨s', hs', hb⟩ := betaN_projBodyN vs hp (by rw [← hlen, List.length_map, hc.1])
          rw [hb] at hbeta
          obtain ⟨m, fs, hsm, hcv, hfi⟩ := srcEval_proj_inv hc.2 hbeta
          have hsl : (argsOf e)[(argsOf e).length - 1]? = some s := by
            rw [← List.getLast?_eq_getElem?]; exact hs
          have hvl : vs[vs.length - 1]? = some s' := by
            rw [← List.getLast?_eq_getElem?]; exact hs'
          have hl' : (argsOf e).length = vs.length := by rw [← hlen, List.length_map]
          have hev : SrcEval σ C (substF θ 0 s) s' := by
            refine hargs ((argsOf e).length - 1) _ _ ?_ (by rw [hl']; exact hvl)
            rw [List.getElem?_map, hsl]; rfl
          have hfix : m = s' := by
            cases EraseProof.SimIota.res_of_eval hev with
            | mk _ hf _ => exact hf m hsm
          subst hfix
          show SrcEval σ C (.proj S i (substF θ 0 s)) v
          exact .proj hev hcv hfi
        · cases h
      · cases h
    · cases h
  · cases h

end LcnfProof.Init
