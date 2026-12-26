import Middle.LPure.Link.Box
import Middle.M4.KnownSim

/-!
# An application to several arguments, one argument at a time

`applyVal_append`: an application to `xs ++ ys` is the application to `xs` and then to `ys`, for every value and every program.
`evalCode_apLet`: the code `apLet` runs as the `let` that it replaces.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.LPure.Link

open LcnfProof.Impure
open Middle.Known (argsMention argVals_cons_ne find?_cons_eq find?_cons_ne)
open Middle.M4 (ofOption_eq_ok)

variable {P : IProg}

/-- **An application in two parts.** -/
theorem applyVal_append : ∀ {n : Nat} {v w : IVal} {xs ys : List IVal}, applyVal P n v (xs ++ ys) = .ok w →
    ∃ m u, applyVal P m v xs = .ok u ∧ applyVal P m u ys = .ok w
  | 0, _, _, _, _, h => by simp [applyVal] at h
  | n + 1, v, w, [], ys, h => ⟨n + 1, v, by simp only [applyVal], h⟩
  | n + 1, v, w, x :: xs, [], h => ⟨n + 1, w, by simpa using h, by simp only [applyVal]⟩
  | n + 1, v, w, x :: xs, y :: ys, h => by
    cases v with
    | pap f us =>
      simp only [List.cons_append, applyVal] at h
      cases har : P.arity? f with
      | none => rw [har] at h; cases h
      | some a =>
        rw [har] at h
        have e : us ++ x :: (xs ++ y :: ys) = (us ++ x :: xs) ++ y :: ys := by simp
        simp only [e] at h
        by_cases hA : (us ++ x :: xs).length < a
        · refine ⟨n + 1, .pap f (us ++ x :: xs), by simp only [applyVal, har, hA, ite_true], ?_⟩
          simp only [applyVal, har]
          exact h
        · have hB : ¬ ((us ++ x :: xs) ++ y :: ys).length < a := by
            rw [List.length_append]; omega
          simp only [hB, ite_false] at h
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          have ha : a ≤ (us ++ x :: xs).length := by omega
          rw [List.take_append_of_le_length ha] at h1
          rw [List.drop_append_of_le_length ha] at h2
          obtain ⟨m, u, h3, h4⟩ := applyVal_append h2
          refine ⟨n + m + 1, u, ?_, applyVal_mono h4 (by omega)⟩
          simp only [applyVal, har, hA, ite_false]
          exact bind_eq_ok.mpr ⟨r, callDecl_mono h1 (by omega), applyVal_mono h3 (by omega)⟩
    | _ => simp [applyVal] at h

theorem argVals_cons {ρ : IEnv} {a : Arg .impure} {l : List (Arg .impure)} {vs : List IVal}
    (h : argVals ρ (a :: l).toArray = .ok vs) :
    ∃ v ws, vs = v :: ws ∧ argVals ρ #[a] = .ok ([v]) ∧ argVals ρ l.toArray = .ok ws := by
  simp only [argVals, List.mapM_cons, List.mapM_nil] at h ⊢
  obtain ⟨v, h1, h⟩ := bind_eq_ok.mp h
  obtain ⟨ws, h2, h⟩ := bind_eq_ok.mp h
  cases h
  exact ⟨v, ws, rfl, bind_eq_ok.mpr ⟨v, h1, rfl⟩, h2⟩

theorem stepV_ne (x : FVarId) (i : Nat) (s : String) : stepV x i ≠ sub x s := by
  intro e; simp [stepV, sub] at e

/-- **The chain** runs the join point `x.j` with the value of the application. -/
theorem evalCode_chain {x : FVarId} {env : IEnv} {k : Code .impure} {w r : IVal} {n : Nat}
    (hk : evalCode P n ((x, w) :: env) k = .ok r) : ∀ (as : List (Arg .impure)) (i m : Nat) (y : FVarId) (ρ : IEnv) (v : IVal)
      (vs : List IVal), ρ.find? y = some v → ρ.find? (sub x "j") = some (.jp env [x] k) → chainOk x i as = true →
      argVals ρ as.toArray = .ok vs → applyVal P m v vs = .ok w → ∃ m', evalCode P m' ρ (chain x i y as) = .ok r := by
  -- the last application, with all arguments that are left
  have last : ∀ (as : List (Arg .impure)) (m : Nat) (y : FVarId) (ρ : IEnv) (v : IVal) (vs : List IVal), ρ.find? y = some v →
      ρ.find? (sub x "j") = some (.jp env [x] k) → argVals ρ as.toArray = .ok vs → applyVal P m v vs = .ok w →
      ∃ m', evalCode P m' ρ (.let (mkLet (sub x "r") tobj (.fvar y as.toArray)) (.jmp (sub x "j") #[.fvar (sub x "r")])) =
        .ok r := by
    intro as m y ρ v vs hy hj ha hv
    have hne : sub x "r" ≠ sub x "j" := by intro e; simp [sub] at e
    refine ⟨m + n + 2, ?_⟩
    simp only [evalCode, evalLet, mkLet]
    refine bind_eq_ok.mpr ⟨w, bind_eq_ok.mpr ⟨vs, ha, ?_⟩, ?_⟩
    · simp only [hy]; exact applyVal_mono hv (by omega)
    · refine bind_eq_ok.mpr ⟨[w], by simp [argVals, argVal, find?_cons_eq, bind, LcnfProof.Res.bind, pure, LcnfProof.Res.ofOption], ?_⟩
      rw [find?_cons_ne hne, hj]
      simp only [List.length_cons, List.length_nil, ite_true]
      exact evalCode_mono hk (by omega)
  intro as
  induction as with
  | nil => intro i m y ρ v vs hy hj _ ha hv; exact last [] m y ρ v vs hy hj ha hv
  | cons a l ih =>
    intro i m y ρ v vs hy hj hok ha hv
    cases l with
    | nil => exact last [a] m y ρ v vs hy hj ha hv
    | cons b l =>
      simp only [chainOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨v1, ws, rfl, h1, h2⟩ := argVals_cons ha
      obtain ⟨m1, u, h3, h4⟩ := applyVal_append (xs := [v1]) (ys := ws) hv
      obtain ⟨m2, h5⟩ := ih (i + 1) m1 (stepV x i) ((stepV x i, u) :: ρ) u ws (find?_cons_eq ..)
        (by rw [find?_cons_ne (stepV_ne x i "j")]; exact hj) hok.2 (by rw [argVals_cons_ne hok.1]; exact h2) h4
      refine ⟨m1 + m2 + 2, ?_⟩
      simp only [chain, evalCode, evalLet, mkLet]
      refine bind_eq_ok.mpr ⟨u, bind_eq_ok.mpr ⟨[v1], h1, ?_⟩, evalCode_mono h5 (by omega)⟩
      simp only [hy]
      exact applyVal_mono h3 (by omega)

/-- **`apLet`** runs as `let x := y as; k`. -/
theorem evalCode_apLet {x y : FVarId} {as : List (Arg .impure)} {k : Code .impure} {ρ : IEnv} {w r : IVal} {n m : Nat}
    (hok : apOk x y as = true) (hv : evalLet P m ρ (.fvar y as.toArray) = .ok w)
    (hk : evalCode P n ((x, w) :: ρ) k = .ok r) : ∃ m', evalCode P m' ρ (apLet x y as k) = .ok r := by
  simp only [apOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  cases m with
  | zero => simp [evalLet] at hv
  | succ m =>
    simp only [evalLet] at hv
    obtain ⟨vs, ha, hv⟩ := bind_eq_ok.mp hv
    cases hy : ρ.find? y with
    | none => rw [hy] at hv; cases hv
    | some v =>
      rw [hy] at hv
      obtain ⟨m', h⟩ := evalCode_chain hk as 0 m y ((sub x "j", .jp ρ [x] k) :: ρ) v vs
        (by rw [find?_cons_ne (Ne.symm h1)]; exact hy) (find?_cons_eq ..) h3 (by rw [argVals_cons_ne h2]; exact ha) hv
      refine ⟨m' + 1, ?_⟩
      simp only [apLet, evalCode, jpParams, FunDecl.params, FunDecl.value, FunDecl.fvarId, mkParam, List.map_cons, List.map_nil]
      exact h

end Middle.LPure.Link
