import LcnfProof.Nest.Stuck
import EraseProof.Simulation.Iota

/-!
# Results of the source evaluation evaluate to themselves

A result of the source evaluation is a value that evaluates only to itself
(`EraseProof/Simulation/Iota.lean`); `srcEval_self` adds that it does evaluate to
itself. An evaluator may therefore return a result unchanged where the source evaluation would
evaluate it again (the arguments of a pre-definition or of a β-redex), and a derivation built from
the values of subterms may use them as arguments. By
induction on the derivation: the rules whose result is the result of a premise give it from the
induction hypothesis; a constructor value by `ctor`, a projection of a proof by `projProp`, an
application of a value that blocks no congruence by `appCong` (its head has no arity), a
quotient element by `quotMk`, a λ of `eta` as an atom.
-/

open Lean EraseProof Erasure

namespace LcnfProof.Init.SrcSelf

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem lamsOf_lam : ∀ (k : Nat) (ty body e : Expr), lamsOf (k + 1) ty body = some e → e.isLambda = true
  | k, .forallE n d b bi, body, e, h => by
    simp only [lamsOf, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  | _, .bvar _, _, _, h | _, .fvar _, _, _, h | _, .mvar _, _, _, h | _, .sort _, _, _, h
  | _, .const .., _, _, h | _, .app .., _, _, h | _, .lam .., _, _, h | _, .letE .., _, _, h
  | _, .lit _, _, _, h | _, .mdata .., _, _, h | _, .proj .., _, _, h => by simp [lamsOf] at h

theorem etaSpine_lam {c : Name} {us : List Level} {as : List Expr} {e : Expr}
    (h : σ.etaSpine? c us as = some e) : e.isLambda = true := by
  unfold EvalEnv.etaSpine? at h
  split at h
  · rename_i ci ar _ _
    split at h
    · rename_i hlt
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨ty, -, h⟩ := h
      obtain ⟨k, hk⟩ : ∃ k, ar - as.length = k + 1 := ⟨ar - as.length - 1, by omega⟩
      rw [hk] at h
      exact lamsOf_lam k _ _ _ h
    · cases h
  · cases h

theorem srcEval_of_lambda {e : Expr} (h : e.isLambda = true) : SrcEval σ C e e := by
  cases e with
  | lam => exact .atom trivial
  | _ => simp [Expr.isLambda] at h

/-- **A result evaluates to itself.** -/
theorem srcEval_self {e v : Expr} (h : SrcEval σ C e v) : SrcEval σ C v v := by
  induction h with
  | ctor hcv hlen hlv hargs ih =>
    refine .ctor hcv (by rw [← hlv]; exact hlen) rfl fun i a w h1 h2 => ?_
    rw [h1] at h2; cases h2
    have hi := (List.getElem?_eq_some_iff.mp h1).1
    rw [← hlv] at hi
    exact ih i _ a (List.getElem?_eq_getElem hi) h1
  | proj hm hcv hfi ihm =>
    rename_i fs i a
    obtain ⟨K, us, cv, ps, hK, -, -, hpl, hfl, rfl⟩ := hcv
    have hcs : σ.casesOn? K = none := by
      cases hc : σ.casesOn? K with
      | none => rfl
      | some iv =>
        obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hc
        rw [hK] at hd; cases hd
    by_cases hne : ps ++ fs = []
    · simp only [List.append_eq_nil_iff] at hne
      obtain ⟨-, rfl⟩ := hne
      simp at hfi
    · obtain ⟨vs, heq, -, hargs⟩ := Nest.srcEval_ctor_inv ihm hK (by simp [hpl, hfl]) hne hcs
      obtain ⟨-, -, hvs⟩ := SimIota.mkAppN_inj heq
      rw [← hvs] at hargs
      have hx : (ps ++ fs)[ps.length + i]? = some a := by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hfi
      exact hargs _ _ _ hx hx
  | constAtom ha => exact .constAtom ha
  | eta he => exact srcEval_of_lambda (etaSpine_lam he)
  | quotMk hc hk _ ih => exact .quotMk hc hk ih
  | projProp hS _ hsp ih => exact .projProp hS ih hsp
  | lit => exact .lit
  | @appCong f a f' a' _ hf hnb _ ihf iha =>
    refine .appCong ?_ ihf hnb iha
    rintro ⟨c, us, ar, hfn, har, -⟩
    have hv : SrcValue σ f' := by cases SimIota.res_of_eval hf with | mk hv _ _ => exact hv
    exact SimIota.srcValue_noArity hv hnb (by simpa [Expr.getAppFn] using hfn) har
  | atom ha => exact .atom ha
  | _ => assumption

end LcnfProof.Init.SrcSelf
