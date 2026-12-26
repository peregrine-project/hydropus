import Middle.Feat.PrimEq.Leaf

/-!
# The check of one conversion in three parts

`JD.part j`: the context and the type of the left side, the type of the right side, the conversion. The
kernel frees its caches after each declaration, so a leaf in three declarations stays below the memory limit.

Counterpart: none.
-/

open EraseProof EraseProof.ProgModel
open Metalean (Sigs Expr)

namespace Middle.Prim.Eq.PF

variable {ζ : Sigs}

/-- Part `p` of the check of a leaf. -/
def JD.part (R : Rc ζ 0) (p : Nat) : JD ζ → Bool
  | .ty Γ e t => match p with
    | 0 => okB R Γ
    | _ => tyB R Γ e t
  | .cv Γ t a b => match p with
    | 0 => okB R Γ && tyB R Γ a t
    | 1 => chkS R Γ b t
    | _ => R.deq Γ t a b

/-- **The three parts are the check.** -/
theorem JD.chk_of_parts {R : Rc ζ 0} {j : JD ζ} (h0 : j.part R 0 = true) (h1 : j.part R 1 = true)
    (h2 : j.part R 2 = true) : j.chk R = true := by
  cases j with
  | ty Γ e t =>
    simp only [JD.part] at h0 h1
    simp only [JD.chk, h0, h1, Bool.and_self]
  | cv Γ t a b =>
    simp only [JD.part, Bool.and_eq_true] at h0 h1 h2
    simp only [JD.chk, cvB, h0.1, h0.2, h1, h2, Bool.and_self]

/-- Part `p` of `leafB`. -/
def leafPB (T : Tab ζ) (B : Binds ζ) (k i p : Nat) : Bool :=
  match lparts T B with
  | some G => (leaf G i).part (rc T (stopOf B (leafStops i)) k) p
  | none => false

theorem leafB_of_parts {T : Tab ζ} {B : Binds ζ} {k i : Nat} (h0 : leafPB T B k i 0 = true)
    (h1 : leafPB T B k i 1 = true) (h2 : leafPB T B k i 2 = true) : leafB T B k i = true := by
  unfold leafPB at h0 h1 h2
  unfold leafB
  split at h0
  · rename_i G hG
    simp only [hG] at h1 h2 ⊢
    exact JD.chk_of_parts h0 h1 h2
  · cases h0

end Middle.Prim.Eq.PF

namespace Middle.Prim.Eq

open Lean in
/-- Closes the goal by `t`, whose type the kernel compares with the goal: the elaborator would unfold the
literals. -/
elab "kernel_exact " t:term : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let e ← Lean.Elab.Term.elabTerm t none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    g.assign (← instantiateMVars e)

end Middle.Prim.Eq
