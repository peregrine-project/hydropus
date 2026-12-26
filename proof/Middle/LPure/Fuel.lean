import LcnfProof.PassB.FuelMono
import Middle.Known.Rel

/-!
# The fuel of the λpure interpreter: approximation order

`Res.Le r r'`: `r` is a timeout or equal to `r'`. With more fuel the interpreter returns a result
above in this order (`fuel_le`, `evalCode_le`, ...): a result that is not a timeout stays the same
(`Le.eq`), and a timeout at some fuel is a timeout at every smaller fuel
(`evalCode_timeout_down`). This extends `evalCode_mono` (values) to every result, stuck included;
the divergence clauses of the λpure passes (`Middle/LPure/Div.lean`) use it to compare a run of
the target at a small fuel with the run that the simulation of terminating runs gives at a larger
one.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.LPure

open LcnfProof.Impure
open LcnfProof (Res)

/-- The approximation order on results: a timeout is below everything. -/
def Le {α : Type} (r r' : Res α) : Prop := r = .timeout ∨ r = r'

theorem Le.refl {α : Type} (r : Res α) : Le r r := .inr rfl

theorem Le.trans {α : Type} {r r' r'' : Res α} (h₁ : Le r r') (h₂ : Le r' r'') : Le r r'' := by
  rcases h₁ with h | rfl
  · exact .inl h
  · exact h₂

theorem Le.bind {α β : Type} {x x' : Res α} {f f' : α → Res β} (hx : Le x x')
    (hf : ∀ a, Le (f a) (f' a)) : Le (x >>= f) (x' >>= f') := by
  rcases hx with h | rfl
  · subst h; exact .inl rfl
  · cases x with
    | ok a => exact hf a
    | stuck => exact .inr rfl
    | timeout => exact .inl rfl

theorem Le.eq {α : Type} {r r' : Res α} (h : Le r r') (hr : r ≠ .timeout) : r' = r := by
  rcases h with h | rfl
  · exact absurd h hr
  · rfl

theorem Le.timeout {α : Type} {r r' : Res α} (h : Le r r') (hr : r' = .timeout) : r = .timeout := by
  rcases h with h | rfl
  · exact h
  · exact hr

theorem ok_ne_timeout {α : Type} {a : α} : (Res.ok a : Res α) ≠ .timeout := fun h => by cases h

theorem stuck_ne_timeout {α : Type} : (Res.stuck : Res α) ≠ .timeout := fun h => by cases h

/-- One more unit of fuel gives a result above. -/
theorem fuel_le (P : IProg) : ∀ n : Nat,
    (∀ ρ c, Le (evalCode P n ρ c) (evalCode P (n + 1) ρ c)) ∧
    (∀ ρ e, Le (evalLet P n ρ e) (evalLet P (n + 1) ρ e)) ∧
    (∀ f vs, Le (callDecl P n f vs) (callDecl P (n + 1) f vs)) ∧
    (∀ v vs, Le (applyVal P n v vs) (applyVal P (n + 1) v vs))
  | 0 => ⟨fun _ _ => .inl (by simp [evalCode]), fun _ _ => .inl (by simp [evalLet]),
      fun _ _ => .inl (by simp [callDecl]), fun _ _ => .inl (by simp [applyVal])⟩
  | n + 1 => by
    obtain ⟨ihC, ihL, ihD, ihA⟩ := fuel_le P n
    refine ⟨fun ρ c => ?_, fun ρ e => ?_, fun f vs => ?_, fun v vs => ?_⟩
    · cases c with
      | «let» d k =>
        simp only [evalCode]
        exact Le.bind (ihL _ _) (fun _ => ihC _ _)
      | jp d k => simp only [evalCode]; exact ihC _ _
      | jmp j as =>
        simp only [evalCode]
        refine Le.bind (Le.refl _) (fun vs => ?_)
        cases ρ.find? j with
        | none => exact Le.refl _
        | some w =>
          cases w with
          | jp ρ' ps body =>
            simp only
            split
            · exact ihC _ _
            · exact Le.refl _
          | _ => exact Le.refl _
      | cases cs =>
        simp only [evalCode]
        cases (ρ.find? cs.discr).bind tagOf with
        | none => exact Le.refl _
        | some t =>
          simp only
          cases altForTag cs.alts.toList t with
          | none => exact Le.refl _
          | some code => exact ihC _ _
      | «return» x => simp only [evalCode]; exact Le.refl _
      | uset x i y k h =>
        simp only [evalCode]
        exact Le.bind (Le.refl _) (fun _ => ihC _ _)
      | sset x i off y ty k h =>
        simp only [evalCode]
        exact Le.bind (Le.refl _) (fun _ => ihC _ _)
      | _ => simp only [evalCode]; exact Le.refl _
    · cases e with
      | fap f args hp =>
        simp only [evalLet]
        exact Le.bind (Le.refl _) (fun _ => ihD _ _)
      | fvar g args =>
        simp only [evalLet]
        refine Le.bind (Le.refl _) (fun vs => ?_)
        cases ρ.find? g with
        | none => exact Le.refl _
        | some w => exact ihA _ _
      | _ => simp only [evalLet]; exact Le.refl _
    · simp only [callDecl]
      cases P.decl? f with
      | none => exact Le.refl _
      | some d =>
        simp only
        cases d.value with
        | extern _ => exact Le.refl _
        | code body =>
          simp only
          split
          · exact ihC _ _
          · exact Le.refl _
    · cases vs with
      | nil => simp only [applyVal]; exact Le.refl _
      | cons a as =>
        cases v with
        | pap g us =>
          simp only [applyVal]
          cases P.arity? g with
          | none => exact Le.refl _
          | some ar =>
            simp only
            split
            · exact Le.refl _
            · exact Le.bind (ihD _ _) (fun _ => ihA _ _)
        | _ => simp only [applyVal]; exact Le.refl _

theorem evalCode_le {P : IProg} {n m : Nat} {ρ : IEnv} {c : Code .impure} (h : n ≤ m) :
    Le (evalCode P n ρ c) (evalCode P m ρ c) := by
  induction h with
  | refl => exact Le.refl _
  | step _ ih => exact ih.trans ((fuel_le P _).1 _ _)

theorem evalLet_le {P : IProg} {n m : Nat} {ρ : IEnv} {e : LetValue .impure} (h : n ≤ m) :
    Le (evalLet P n ρ e) (evalLet P m ρ e) := by
  induction h with
  | refl => exact Le.refl _
  | step _ ih => exact ih.trans ((fuel_le P _).2.1 _ _)

theorem callDecl_le {P : IProg} {n m : Nat} {f : Name} {vs : List IVal} (h : n ≤ m) :
    Le (callDecl P n f vs) (callDecl P m f vs) := by
  induction h with
  | refl => exact Le.refl _
  | step _ ih => exact ih.trans ((fuel_le P _).2.2.1 _ _)

theorem applyVal_le {P : IProg} {n m : Nat} {v : IVal} {vs : List IVal} (h : n ≤ m) :
    Le (applyVal P n v vs) (applyVal P m v vs) := by
  induction h with
  | refl => exact Le.refl _
  | step _ ih => exact ih.trans ((fuel_le P _).2.2.2 _ _)

theorem evalDecl_le {P : IProg} {n m : Nat} {c : Name} (h : n ≤ m) :
    Le (evalDecl P n c) (evalDecl P m c) := by
  unfold evalDecl
  cases P.decl? c with
  | none => exact Le.refl _
  | some d =>
    simp only
    cases d.value with
    | extern _ => exact Le.refl _
    | code body =>
      simp only
      split
      · exact evalCode_le h
      · exact Le.refl _

/-- A run at a smaller fuel that ends in a value is the run at the larger fuel; otherwise it
is a timeout. -/
theorem evalLet_of_ok {P : IProg} {n m : Nat} {ρ : IEnv} {e : LetValue .impure} {w : IVal}
    (h : evalLet P m ρ e = .ok w) (hnm : n ≤ m) :
    evalLet P n ρ e = .timeout ∨ evalLet P n ρ e = .ok w := by
  rcases evalLet_le (P := P) (ρ := ρ) (e := e) hnm with h' | h'
  · exact .inl h'
  · exact .inr (h'.trans h)

theorem callDecl_of_ok {P : IProg} {n m : Nat} {f : Name} {vs : List IVal} {w : IVal}
    (h : callDecl P m f vs = .ok w) (hnm : n ≤ m) :
    callDecl P n f vs = .timeout ∨ callDecl P n f vs = .ok w := by
  rcases callDecl_le (P := P) (f := f) (vs := vs) hnm with h' | h'
  · exact .inl h'
  · exact .inr (h'.trans h)

theorem evalCode_timeout_down {P : IProg} {n m : Nat} {ρ : IEnv} {c : Code .impure}
    (h : evalCode P m ρ c = .timeout) (hnm : n ≤ m) : evalCode P n ρ c = .timeout :=
  (evalCode_le hnm).timeout h

theorem evalDecl_timeout_down {P : IProg} {n m : Nat} {c : Name}
    (h : evalDecl P m c = .timeout) (hnm : n ≤ m) : evalDecl P n c = .timeout :=
  (evalDecl_le hnm).timeout h

/-- A bind that times out: the first computation times out, or it returns a value and the
second one times out. -/
theorem bind_eq_timeout {α β : Type} {x : Res α} {f : α → Res β} (h : (x >>= f) = .timeout) :
    x = .timeout ∨ ∃ a, x = .ok a ∧ f a = .timeout := by
  cases x with
  | ok a => exact .inr ⟨a, rfl, h⟩
  | stuck => cases h
  | timeout => exact .inl rfl

theorem ofOption_ne_timeout {α : Type} (o : Option α) : Res.ofOption o ≠ .timeout := by
  cases o <;> simp [Res.ofOption] <;> exact fun h => by cases h

/-! ## Computations without fuel -/

theorem argVal_ne_timeout (ρ : IEnv) (a : Arg .impure) : argVal ρ a ≠ .timeout := by
  cases a with
  | fvar x => exact ofOption_ne_timeout _
  | _ => exact ok_ne_timeout

theorem mapM_argVal_ne_timeout (ρ : IEnv) :
    ∀ l : List (Arg .impure), l.mapM (argVal ρ) ≠ .timeout
  | [] => ok_ne_timeout
  | a :: l => by
    rw [List.mapM_cons]
    intro h
    rcases bind_eq_timeout h with h1 | ⟨v, _, h2⟩
    · exact argVal_ne_timeout ρ a h1
    · rcases bind_eq_timeout h2 with h3 | ⟨ws, _, h4⟩
      · exact mapM_argVal_ne_timeout ρ l h3
      · cases h4

theorem argVals_ne_timeout (ρ : IEnv) (args : Array (Arg .impure)) :
    argVals ρ args ≠ .timeout :=
  mapM_argVal_ne_timeout ρ args.toList

/-- A bind whose first computation never times out. -/
theorem bind_timeout_of_ne {α β : Type} {x : Res α} {f : α → Res β} (hx : x ≠ .timeout)
    (h : (x >>= f) = .timeout) : ∃ a, x = .ok a ∧ f a = .timeout := by
  rcases bind_eq_timeout h with h1 | h1
  · exact absurd h1 hx
  · exact h1

theorem setScalar_ne_timeout (ρ : IEnv) (x y : FVarId) (key : Nat) :
    setScalar ρ x y key ≠ .timeout := by
  unfold setScalar
  split <;> exact fun h => by cases h

theorem scalarAt_ne_timeout (v : Option IVal) (key : Nat) : scalarAt v key ≠ .timeout := by
  unfold scalarAt
  split
  · exact ofOption_ne_timeout _
  · exact fun h => by cases h

/-- A run that returns a value at some fuel is, at any fuel, a timeout or the same value. -/
theorem evalLet_of_ok_any {P : IProg} {m₀ : Nat} {ρ : IEnv} {e : LetValue .impure} {w : IVal}
    (h : evalLet P m₀ ρ e = .ok w) (m : Nat) :
    evalLet P m ρ e = .timeout ∨ evalLet P m ρ e = .ok w := by
  rcases Nat.le_total m m₀ with hm | hm
  · exact evalLet_of_ok h hm
  · exact .inr (((evalLet_le (P := P) (ρ := ρ) (e := e) hm).eq (by rw [h]; exact ok_ne_timeout)).trans h)

theorem callDecl_of_ok_any {P : IProg} {m₀ : Nat} {f : Name} {vs : List IVal} {w : IVal}
    (h : callDecl P m₀ f vs = .ok w) (m : Nat) :
    callDecl P m f vs = .timeout ∨ callDecl P m f vs = .ok w := by
  rcases Nat.le_total m m₀ with hm | hm
  · exact callDecl_of_ok h hm
  · exact .inr (((callDecl_le (P := P) (f := f) (vs := vs) hm).eq (by rw [h]; exact ok_ne_timeout)).trans h)

end Middle.LPure
