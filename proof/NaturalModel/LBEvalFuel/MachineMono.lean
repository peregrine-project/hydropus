import NaturalModel.LBEvalFuel.MachineSound

/-!
# Monotonicity of the environment machine in the fuel

`lbEvalEnv_mono : n ≤ m → lbEvalEnv n lenv t = some v → lbEvalEnv m lenv t = some v`.
-/

open Lean EraseProof

namespace NaturalModel.LBEvalFuel

set_option linter.unnecessarySimpa false

theorem foldl_mono {n : Nat} {lenv : GlobalDeclarations}
    (hm : ∀ vf va v, mapp n lenv vf va = some v → mapp (n + 1) lenv vf va = some v) :
    ∀ (ws : List Val) (v0 v : Val), ws.foldlM (fun v w => mapp n lenv v w) v0 = some v →
      ws.foldlM (fun v w => mapp (n + 1) lenv v w) v0 = some v
  | [], _, _, h => h
  | w :: ws, v0, v, h => by
    simp only [List.foldlM_cons] at h ⊢
    obtain ⟨v1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [hm _ _ _ h1]
    exact foldl_mono hm ws v1 v h2

theorem mev_mono_all : ∀ n : Nat,
    (∀ lenv env t v, mev n lenv env t = some v → mev (n + 1) lenv env t = some v) ∧
    (∀ lenv vf va v, mapp n lenv vf va = some v → mapp (n + 1) lenv vf va = some v)
  | 0 => ⟨fun _ _ _ _ h => by simp [mev] at h, fun _ _ _ _ h => by simp [mapp] at h⟩
  | n + 1 => by
    have ih := mev_mono_all n
    refine ⟨fun lenv env t v h => ?_, fun lenv vf va v h => ?_⟩
    · cases t with
      | const kn =>
        rw [mev.eq_def] at h ⊢; dsimp only at h ⊢
        repeat' split
        all_goals first
          | exact ih.1 _ _ _ _ (by simpa [*] using h)
          | simpa [*] using h
      | letIn na b0 b1 =>
        rw [mev.eq_def] at h ⊢; dsimp only at h ⊢
        split at h
        · rename_i v0 h0
          rw [ih.1 _ _ _ _ h0]
          exact ih.1 _ _ _ _ h
        · cases h
      | app f a =>
        rw [mev.eq_def] at h ⊢; dsimp only at h ⊢
        split at h
        · rename_i vf va hf ha
          rw [ih.1 _ _ _ _ hf, ih.1 _ _ _ _ ha]
          exact ih.2 _ _ _ _ h
        · cases h
      | case ip discr brs =>
        obtain ⟨ind, pars⟩ := ip
        rw [mev.eq_def] at h ⊢; dsimp only at h ⊢
        split at h
        · rename_i hd
          rw [ih.1 _ _ _ _ hd]
          dsimp only at h ⊢
          split at h
          · rename_i pars' ns f hi
            split at h
            · rename_i hp
              rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
              exact ih.1 _ _ _ _ h
            · cases h
          · cases h
        · rename_i ind' c args hd
          rw [ih.1 _ _ _ _ hd]
          dsimp only at h ⊢
          split at h
          · rename_i hi
            rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
            split at h
            · rename_i pars' cdecl br hc hb
              split at h
              · rename_i hcond
                rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
                exact ih.1 _ _ _ _ h
              · cases h
            · cases h
          · cases h
        · cases h
      | proj p discr =>
        rw [mev.eq_def] at h ⊢; dsimp only at h ⊢
        split at h
        · rename_i hd
          rw [ih.1 _ _ _ _ hd]
          exact h
        · rename_i ind' c args hd
          rw [ih.1 _ _ _ _ hd]
          exact h
        · cases h
      | _ => simpa [mev] using h
    · cases vf with
      | lam na b env =>
        rw [mapp.eq_def] at h ⊢; dsimp only at h ⊢
        exact ih.1 _ _ _ _ h
      | fix defs idx env args =>
        rw [mapp.eq_def] at h ⊢; dsimp only at h ⊢
        split at h
        · rename_i d hd
          split at h
          · rename_i hp
            rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
            split at h
            · rename_i vfn hfn
              rw [ih.1 _ _ _ _ hfn]
              exact foldl_mono (ih.2 lenv) _ _ _ h
            · cases h
          · rename_i hp
            rw [ite_eq_right_iff.mpr (fun h' => absurd h' hp)]
            exact h
        · cases h
      | _ => simpa [mapp] using h

theorem mev_mono {n m : Nat} {lenv : GlobalDeclarations} {env : List Val} {t : LBTerm} {v : Val}
    (hnm : n ≤ m) (h : mev n lenv env t = some v) : mev m lenv env t = some v := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (mev_mono_all _).1 _ _ _ _ ih

theorem lbEvalEnv_mono {n m : Nat} {lenv : GlobalDeclarations} {t v : LBTerm} (hnm : n ≤ m)
    (h : lbEvalEnv n lenv t = some v) : lbEvalEnv m lenv t = some v := by
  unfold lbEvalEnv lbEvalM at *
  split at h
  · rename_i hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [mev_mono hnm hw]
    rfl
  · cases h

end NaturalModel.LBEvalFuel
