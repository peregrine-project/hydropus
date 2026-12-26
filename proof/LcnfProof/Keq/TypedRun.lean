import LcnfProof.Sim.Typed

/-!
# A typed run is an untyped run

`evalCodeT` (`LcnfProof/Sim/Typed.lean`) is `evalCode` with more conditions under which it is
stuck. A successful run of the typed semantics is therefore a run of the untyped semantics with
the same clock and value (`typed_sound`, by induction on the clock); `evalDeclT_evalDecl` for
declarations. The kernel evaluates the typed run (`propLike` tests the number of constructors,
then the total level test `mayBeProp`); this lemma lets the composite of the LCNF front use the
typed run (`erase_lcnf_correct_evalDeclT`) instead of the type checker `Typed.typeCheck`.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Keq

open LcnfProof.Sim

theorem resBind_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | stuck => cases h
  | timeout => cases h

theorem resBind_ok_eq {α β : Type} {x : Res α} {f : α → Res β} {a : α} (h : x = .ok a) :
    (x >>= f) = f a := by
  subst h; rfl

/-- **A typed run is an untyped run**: at every clock, a successful run of `evalCodeT`,
`evalLetT`, `applyValT` is one of `evalCode`, `evalLet`, `applyVal` with the same value. -/
theorem typed_sound (F : Name → Option ConstantInfo) (P : Prog) : ∀ n : Nat,
    (∀ ρ c v, evalCodeT F P n ρ c = .ok v → evalCode P n ρ c = .ok v) ∧
    (∀ ρ lv v, evalLetT F P n ρ lv = .ok v → evalLet P n ρ lv = .ok v) ∧
    (∀ f vs v, applyValT F P n f vs = .ok v → applyVal P n f vs = .ok v)
  | 0 => ⟨fun _ _ _ h => by simp [evalCodeT] at h, fun _ _ _ h => by simp [evalLetT] at h,
      fun _ _ _ h => by simp [applyValT] at h⟩
  | n + 1 => by
    obtain ⟨ihC, ihL, ihA⟩ := typed_sound F P n
    refine ⟨?_, ?_, ?_⟩
    · intro ρ c v h
      cases c with
      | «let» d k =>
        simp only [evalCodeT] at h
        obtain ⟨a, ha, hk⟩ := resBind_ok h
        simp only [evalCode]
        rw [resBind_ok_eq (ihL _ _ _ ha)]
        exact ihC _ _ _ hk
      | «fun» d k _ =>
        simp only [evalCodeT] at h
        simp only [evalCode]
        exact ihC _ _ _ h
      | jp d k =>
        simp only [evalCodeT] at h
        simp only [evalCode]
        exact ihC _ _ _ h
      | jmp j args =>
        simp only [evalCodeT] at h
        obtain ⟨vs, hvs, h2⟩ := resBind_ok h
        simp only [evalCode]
        rw [resBind_ok_eq hvs]
        cases hj : ρ.find? j with
        | none => simp [hj] at h2
        | some w =>
          cases w with
          | clo ρ' ps body =>
            simp only [hj] at h2 ⊢
            by_cases hl : (ps.length == vs.length) = true
            · simp only [hl, ite_true] at h2 ⊢
              exact ihC _ _ _ h2
            · simp only [hl, ite_false, Bool.false_eq_true] at h2; cases h2
          | _ => simp [hj] at h2
      | cases cs =>
        simp only [evalCodeT] at h
        simp only [evalCode]
        cases hd : ρ.find? cs.discr with
        | none => simp [hd] at h
        | some w =>
          cases w with
          | ctor ctor args =>
            simp only [hd] at h ⊢
            split at h
            · cases hA : altFor cs.alts.toList ctor with
              | none => simp [hA] at h
              | some pc =>
                obtain ⟨ps, code⟩ := pc
                cases hC : P.ctor? ctor with
                | none => simp [hA, hC] at h
                | some q =>
                  obtain ⟨np, nf⟩ := q
                  simp only [hA, hC] at h ⊢
                  split at h
                  · cases h
                  · by_cases hp : ps.isEmpty = true
                    · simp only [hp, ite_true] at h ⊢; exact ihC _ _ _ h
                    · simp only [hp, ite_false, Bool.false_eq_true] at h ⊢; exact ihC _ _ _ h
            · cases h
          | nat m =>
            cases m with
            | zero =>
              simp only [hd] at h ⊢
              split at h
              · cases hA : altFor cs.alts.toList ``Nat.zero with
                | none => simp [hA] at h
                | some pc =>
                  obtain ⟨ps, code⟩ := pc
                  simp only [hA] at h ⊢; exact ihC _ _ _ h
              · cases h
            | succ m =>
              simp only [hd] at h ⊢
              split at h
              · cases hA : altFor cs.alts.toList ``Nat.succ with
                | none => simp [hA] at h
                | some pc =>
                  obtain ⟨ps, code⟩ := pc
                  simp only [hA] at h ⊢; exact ihC _ _ _ h
              · cases h
          | erased =>
            simp only [hd] at h ⊢
            split at h
            · cases hA : onlyAlt cs.alts.toList with
              | none => simp [hA] at h
              | some pc =>
                obtain ⟨ps, code⟩ := pc
                simp only [hA] at h ⊢; exact ihC _ _ _ h
            · cases h
          | _ => simp [hd] at h
      | «return» x =>
        simp only [evalCodeT] at h
        simp only [evalCode]
        exact h
      | unreach _ =>
        simp [evalCodeT] at h
      | _ => simp [evalCodeT] at h
    · intro ρ lv v h
      cases lv with
      | lit l => cases l <;> simp_all [evalLetT, evalLet]
      | erased => simpa [evalLetT, evalLet] using h
      | proj s i x _ =>
        simp only [evalLetT] at h
        simp only [evalLet]
        cases hx : ρ.find? x with
        | none => simp [hx] at h
        | some w =>
          cases w with
          | ctor c args =>
            simp only [hx] at h ⊢
            split at h
            · cases hC : P.ctor? c with
              | none => simp [hC] at h
              | some q => simp only [hC] at h ⊢; exact h
            · cases h
          | _ => simp [hx] at h
      | const c us args _ =>
        simp only [evalLetT] at h
        obtain ⟨vs, hvs, h2⟩ := resBind_ok h
        simp only [evalLet]
        rw [resBind_ok_eq hvs]
        cases hC : P.ctor? c with
        | some q => simp only [hC] at h2 ⊢; exact h2
        | none =>
          simp only [hC] at h2 ⊢
          cases hD : P.decl? c with
          | none => simp only [hD] at h2 ⊢; exact ihA _ _ _ h2
          | some d =>
            simp only [hD] at h2 ⊢
            cases hv : d.value with
            | extern _ => simp [hv] at h2
            | code body =>
              simp only [hv] at h2 ⊢
              by_cases hp : d.params.isEmpty = true
              · simp only [hp, ite_true] at h2 ⊢
                obtain ⟨w, hw, h3⟩ := resBind_ok h2
                rw [resBind_ok_eq (ihC _ _ _ hw)]
                exact ihA _ _ _ h3
              · simp only [hp, ite_false, Bool.false_eq_true] at h2 ⊢
                exact ihA _ _ _ h2
      | fvar f args =>
        simp only [evalLetT] at h
        obtain ⟨vs, hvs, h2⟩ := resBind_ok h
        simp only [evalLet]
        rw [resBind_ok_eq hvs]
        cases hf : ρ.find? f with
        | none => simp [hf] at h2
        | some w => simp only [hf] at h2 ⊢; exact ihA _ _ _ h2
      | _ => simp [evalLetT] at h
    · intro f vs v h
      cases vs with
      | nil =>
        cases f <;> simpa [applyValT, applyVal] using h
      | cons a as =>
        cases f with
        | erased => simpa [applyValT, applyVal] using h
        | clo ρ ps body =>
          simp only [applyValT] at h
          simp only [applyVal]
          by_cases he : ps.isEmpty = true
          · simp [he] at h
          · simp only [he, ite_false, Bool.false_eq_true] at h
            by_cases hl : (a :: as).length < ps.length
            · simp only [hl, ite_true] at h ⊢; exact h
            · simp only [hl, ite_false] at h ⊢
              obtain ⟨r, hr, h3⟩ := resBind_ok h
              rw [resBind_ok_eq (ihC _ _ _ hr)]
              exact ihA _ _ _ h3
        | fn c us =>
          simp only [applyValT] at h
          simp only [applyVal]
          cases hD : P.decl? c with
          | some d =>
            simp only [hD] at h ⊢
            cases hv : d.value with
            | extern _ => simp [hv] at h
            | code body =>
              simp only [hv] at h ⊢
              by_cases hl : (us ++ a :: as).length < d.params.size
              · simp only [hl, ite_true] at h ⊢; exact h
              · simp only [hl, ite_false] at h ⊢
                obtain ⟨r, hr, h3⟩ := resBind_ok h
                rw [resBind_ok_eq (ihC _ _ _ hr)]
                exact ihA _ _ _ h3
          | none =>
            simp only [hD] at h ⊢
            cases hp : P.prim? c with
            | none => simp [hp] at h
            | some q =>
              obtain ⟨ar, g⟩ := q
              simp only [hp] at h ⊢
              by_cases hl : (us ++ a :: as).length < ar
              · simp only [hl, ite_true] at h ⊢; exact h
              · simp only [hl, ite_false] at h ⊢
                obtain ⟨r, hr, h3⟩ := resBind_ok h
                rw [resBind_ok_eq hr]
                exact ihA _ _ _ h3
        | _ => simp [applyValT] at h

/-- A successful typed run of a declaration is a run of `evalDecl`. -/
theorem evalDeclT_evalDecl {F : Name → Option ConstantInfo} {P : Prog} {fuel : Nat} {f : Name}
    {v : Val} (h : evalDeclT F P fuel f = .ok v) : evalDecl P fuel f = .ok v := by
  unfold evalDeclT at h
  unfold evalDecl
  cases hD : P.decl? f with
  | none => simp [hD] at h
  | some d =>
    simp only [hD] at h ⊢
    cases hv : d.value with
    | extern _ => simp [hv] at h
    | code body =>
      simp only [hv] at h ⊢
      by_cases hp : d.params.isEmpty = true
      · simp only [hp, ite_true] at h ⊢; exact (typed_sound F P fuel).1 _ _ _ h
      · simp only [hp, ite_false, Bool.false_eq_true] at h ⊢; exact h

end LcnfProof.Keq
