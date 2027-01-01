import NaturalModel.Struct3.SK.GenParamCase

/-!
# A chain of β-steps in λ□, generic in the number of binders

`substAll n vs B`: the body `B` of `n` binders with the closed values `vs 0, …, vs (n-1)`
substituted in the order of a chain of β-steps (`vs 0` for the outermost binder). `ev_betaChain`:
a term evaluating to `λ … λ B` (`n + 1` binders) applied to arguments evaluating to `vs` has the
results of `substAll (n + 1) vs B`. `substAll_mkApps`, `substAll_bvar`: its value on applications
and on bound variables. Building blocks for erased recursors whose branches take the recursive
calls as arguments.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev)
open NaturalModel.Struct3.NatI (csubst_cl)

/-- Substitution of `vs 0, …, vs (n-1)` for the binders of `λ … λ B`, outermost first. -/
def substAll : (n : Nat) → (Fin n → LBTerm) → LBTerm → LBTerm
  | 0, _, B => B
  | n + 1, vs, B => substAll n (fun i => vs i.succ) (csubst (vs 0) n B)

variable {ρ : RParams}

/-- **A chain of β-steps.** -/
theorem ev_betaChain : ∀ (n : Nat) (xs vs : Fin (n + 1) → LBTerm) (B : LBTerm) {r f : LBTerm},
    (∀ i, Ev ρ (xs i) (vs i)) → Ev ρ f (lams (n + 1) B) →
    Ev ρ (substAll (n + 1) vs B) r → Ev ρ (mkApps f (List.ofFn xs)) r
  | 0, xs, vs, B, r, f, hxs, hf, hr => by
    simp only [List.ofFn_succ, List.ofFn_zero, mkApps]
    refine NaturalModel.SetModel.Real.Ev.beta hf (hxs 0) ?_
    exact hr
  | n + 1, xs, vs, B, r, f, hxs, hf, hr => by
    rw [List.ofFn_succ, mkApps]
    refine ev_betaChain n (fun i => xs i.succ) (fun i => vs i.succ) (csubst (vs 0) (n + 1) B)
      (fun i => hxs _) ?_ hr
    refine NaturalModel.SetModel.Real.Ev.beta hf (hxs 0) ?_
    show Ev ρ (csubst (vs 0) 0 (lams (n + 1) B)) _
    rw [csubst_lams, Nat.zero_add]
    exact .atom rfl

theorem substAll_mkApps : ∀ (n : Nat) (vs : Fin n → LBTerm) (H : LBTerm) (as : List LBTerm),
    substAll n vs (mkApps H as) = mkApps (substAll n vs H) (as.map (substAll n vs))
  | 0, _, H, as => by simp [substAll]
  | n + 1, vs, H, as => by
    simp only [substAll]
    rw [csubst_mkAppsG, substAll_mkApps n, List.map_map]
    rfl

/-- **A bound variable below the binders** is replaced by its value, one above them is lowered. -/
theorem substAll_bvar : ∀ (n : Nat) (vs : Fin n → LBTerm), (∀ i, closedn 0 (vs i) = true) →
    ∀ (i : Nat), substAll n vs (.bvar i) =
      if h : i < n then vs ⟨n - 1 - i, by omega⟩ else .bvar (i - n)
  | 0, _, _, i => by simp [substAll]
  | n + 1, vs, hvs, i => by
    simp only [substAll, csubst]
    by_cases h1 : n = i
    · subst h1
      rw [ite_eq_left rfl]
      have hc : ∀ (m : Nat) (ws : Fin m → LBTerm) (t : LBTerm), closedn 0 t = true →
          substAll m ws t = t := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ih => intro ws t ht; simp only [substAll]; rw [csubst_cl ht]; exact ih _ _ ht
      rw [hc _ _ _ (hvs 0), dite_eq_left (by omega)]
      congr 1
      ext; simp
    · rw [ite_eq_right h1]
      by_cases h2 : n < i
      · rw [ite_eq_left h2, substAll_bvar n _ (fun _ => hvs _) (i - 1), dite_eq_right (by omega),
          dite_eq_right (by omega)]
        congr 1
        omega
      · rw [ite_eq_right h2, substAll_bvar n _ (fun _ => hvs _) i, dite_eq_left (by omega),
          dite_eq_left (by omega)]
        congr 1
        ext
        simp only [Fin.val_succ]
        omega

/-- `fix f. λ t. b`. -/
def fix1 (b : LBTerm) : LBTerm := .fix (⟨.anon, .lambda .anon b, 0⟩ :: List.nil) 0

theorem cunfold_fix1 (b : LBTerm) :
    cunfoldFix (⟨.anon, .lambda .anon b, 0⟩ :: List.nil) 0 =
      some (0, .lambda .anon (csubst (fix1 b) 1 b)) := by
  simp [cunfoldFix, fixSubst, substl, csubst, fix1]

/-- **A one-definition fixpoint applied to an argument** unfolds once: the body with the fixpoint
for its own name and the argument's value for the bound variable. -/
theorem ev_fix1 {N : Nat} {k : Fin N → Nat} {b f a av r : LBTerm}
    (hf : Ev (ρG N k) f (fix1 b)) (ha : Ev (ρG N k) a av) (hav : Ev (ρG N k) av av)
    (hr : Ev (ρG N k) (csubst av 0 (csubst (fix1 b) 1 b)) r) :
    Ev (ρG N k) (.app f a) r :=
  LBEval.fix (argsv := List.nil) rfl hf ha (cunfold_fix1 b) (LBEval.beta (.atom rfl) hav hr)

/-- A closed substitution at the bottom index passes under `substAll`. -/
theorem csubst_substAll {a : LBTerm} (ha : closedn 0 a = true) :
    ∀ (n : Nat) (ws : Fin n → LBTerm), (∀ i, closedn 0 (ws i) = true) → ∀ B : LBTerm,
      csubst a 0 (substAll n ws B) = substAll n ws (csubst a n B)
  | 0, _, _, _ => rfl
  | n + 1, ws, hws, B => by
    simp only [substAll]
    rw [csubst_substAll ha n _ (fun _ => hws _),
      TargetSubst.csubst_comm ha (hws 0) B n n le_rfl]

theorem substl_append_single (l : List LBTerm) (a B : LBTerm) :
    substl (l ++ a :: List.nil) B = csubst a 0 (substl l B) := by
  simp [substl, List.foldl_append]

/-- **The `ι` substitution is `substAll`** for closed values: `substl` of the reversed list
substitutes the innermost binder first, `substAll` the outermost; they agree. -/
theorem substl_reverse_eq_substAll : ∀ (n : Nat) (vs : Fin n → LBTerm),
    (∀ i, closedn 0 (vs i) = true) → ∀ B : LBTerm,
      substl (List.ofFn vs).reverse B = substAll n vs B
  | 0, _, _, _ => rfl
  | n + 1, vs, hvs, B => by
    rw [List.ofFn_succ, List.reverse_cons, substl_append_single,
      substl_reverse_eq_substAll n _ (fun _ => hvs _), csubst_substAll (hvs 0) n _ (fun _ => hvs _)]
    rfl

/-- `substAll` below `d` further binders. -/
def substAllAt (d : Nat) : (n : Nat) → (Fin n → LBTerm) → LBTerm → LBTerm
  | 0, _, B => B
  | n + 1, vs, B => substAllAt d n (fun i => vs i.succ) (csubst (vs 0) (d + n) B)

theorem substAllAt_zero : ∀ (n : Nat) (vs : Fin n → LBTerm) (B : LBTerm),
    substAllAt 0 n vs B = substAll n vs B
  | 0, _, _ => rfl
  | n + 1, vs, B => by
    simp only [substAllAt, substAll, Nat.zero_add]
    exact substAllAt_zero n _ _

theorem substAllAt_lams (d m : Nat) : ∀ (n : Nat) (vs : Fin n → LBTerm) (B : LBTerm),
    substAllAt d n vs (lams m B) = lams m (substAllAt (d + m) n vs B)
  | 0, _, _ => rfl
  | n + 1, vs, B => by
    simp only [substAllAt]
    rw [csubst_lams, substAllAt_lams d m n, show d + n + m = d + m + n by omega]

theorem substAllAt_mkApps (d : Nat) : ∀ (n : Nat) (vs : Fin n → LBTerm) (H : LBTerm)
    (as : List LBTerm),
    substAllAt d n vs (mkApps H as) = mkApps (substAllAt d n vs H) (as.map (substAllAt d n vs))
  | 0, _, H, as => by simp [substAllAt]
  | n + 1, vs, H, as => by
    simp only [substAllAt]
    rw [csubst_mkAppsG, substAllAt_mkApps d n, List.map_map]
    rfl

theorem substAllAt_closed (d : Nat) : ∀ (n : Nat) (vs : Fin n → LBTerm) {B : LBTerm},
    closedn 0 B = true → substAllAt d n vs B = B
  | 0, _, _, _ => rfl
  | n + 1, vs, B, hB => by
    simp only [substAllAt]
    rw [csubst_cl hB]
    exact substAllAt_closed d n _ hB

/-- A bound variable below the substituted ones is unchanged, one among them is replaced. -/
theorem substAllAt_bvar (d : Nat) : ∀ (n : Nat) (vs : Fin n → LBTerm), (∀ i, closedn 0 (vs i) = true) →
    ∀ (i : Nat), substAllAt d n vs (.bvar i) =
      if hd : i < d then .bvar i else
        if h : i < d + n then vs ⟨d + n - 1 - i, by omega⟩ else .bvar (i - n)
  | 0, _, _, i => by
    simp only [substAllAt]
    split_ifs with h1 h2
    · rfl
    · omega
    · rfl
  | n + 1, vs, hvs, i => by
    simp only [substAllAt, csubst]
    by_cases h1 : d + n = i
    · subst h1
      rw [ite_eq_left rfl, substAllAt_closed d n _ (hvs 0), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      congr 1
      ext; simp
    · rw [ite_eq_right h1]
      by_cases h2 : d + n < i
      · rw [ite_eq_left h2, substAllAt_bvar d n _ (fun _ => hvs _) (i - 1), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1
        omega
      · rw [ite_eq_right h2, substAllAt_bvar d n _ (fun _ => hvs _) i]
        by_cases h3 : i < d
        · rw [dite_eq_left h3, dite_eq_left h3]
        · rw [dite_eq_right h3, dite_eq_right h3, dite_eq_left (by omega), dite_eq_left (by omega)]
          congr 1
          ext
          simp only [Fin.val_succ]
          omega

end NaturalModel.Struct3.SK.GP
