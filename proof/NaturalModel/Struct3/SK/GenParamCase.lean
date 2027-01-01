import NaturalModel.Struct3.SK.GenParamRec

/-!
# The erased recursor of the generic class in λ□

For the class of `GenParam.lean`, the erasure of `rec` at minor premises `xs` and major premise
`m` is `mkApps (case m brsG) xs`, with the closed branches
`brG c = λ x₁ … x_{k c}. λ m₀ … m_{N-1}. m_c x₁ … x_{k c}`. Since the branches are closed, the
substitution of a context does not enter them. `ev_recG`: if `m` evaluates to the constructor `c`
applied to closed values `ws`, and `xs` evaluate to closed values `vs`, then every result of
`vs c` applied to `ws` is a result of the erased recursor.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.NatI (csubst_cl)

/-- `λ … λ b` with `n` binders. -/
def lams : Nat → LBTerm → LBTerm
  | 0, b => b
  | n + 1, b => .lambda .anon (lams n b)

/-- The body of the branch of constructor `c`, below its `k c` field binders. -/
def brG (N : Nat) (k : Fin N → Nat) (c : Fin N) : LBTerm :=
  lams N (mkApps (.bvar (N - 1 - c)) (List.ofFn fun f : Fin (k c) => .bvar (N + k c - 1 - f)))

/-- The branches of the erased recursor. -/
def brsG (N : Nat) (k : Fin N → Nat) : List (List BinderName × LBTerm) :=
  List.ofFn fun c => (List.replicate (k c) .anon, brG N k c)

/-- The erased recursor at the minor premises `xs` and the major premise `m`. -/
def recG (N : Nat) (k : Fin N → Nat) (xs : List LBTerm) (m : LBTerm) : LBTerm :=
  mkApps (.case (iidG, 0) m (brsG N k)) xs

/-! ## Substitution -/

theorem csubst_lams (v : LBTerm) : ∀ (n j : Nat) (b : LBTerm),
    csubst v j (lams n b) = lams n (csubst v (j + n) b)
  | 0, j, b => rfl
  | n + 1, j, b => by
    simp only [lams, csubst, csubst_lams v n (j + 1) b]
    rw [Nat.add_assoc, Nat.add_comm 1 n]

theorem csubst_mkAppsG (v : LBTerm) (j : Nat) : ∀ (h : LBTerm) (as : List LBTerm),
    csubst v j (mkApps h as) = mkApps (csubst v j h) (as.map (csubst v j))
  | _, [] => rfl
  | h, a :: as => by simp only [mkApps, csubst_mkAppsG v j (.app h a) as, csubst, List.map_cons]

theorem closedn_lams : ∀ (n : Nat) {b : LBTerm}, closedn 0 b = true → closedn 0 (lams n b) = true
  | 0, _, h => h
  | n + 1, b, h => by
    have := closedn_lams n h
    simp only [lams, closedn]
    exact TargetLift.closedn_mono _ 0 _ this (Nat.zero_le _)

theorem closedn_mkAppsG : ∀ {h : LBTerm} {as : List LBTerm}, closedn 0 h = true →
    (∀ a ∈ as, closedn 0 a = true) → closedn 0 (mkApps h as) = true
  | _, [], hh, _ => hh
  | h, a :: as, hh, has => by
    simp only [mkApps]
    refine closedn_mkAppsG ?_ fun x hx => has x (List.mem_cons_of_mem _ hx)
    simp only [closedn, Bool.and_eq_true]
    exact ⟨hh, has a (List.mem_cons_self ..)⟩

theorem substl_cons (t : LBTerm) (ts : List LBTerm) (b : LBTerm) :
    substl (t :: ts) b = substl ts (csubst t 0 b) := rfl

/-- The substitution of the fields into a branch body. -/
theorem substl_brG {N : Nat} {h : Nat} (hh : h < N) :
    ∀ (k : Nat) (ws : Fin k → LBTerm) (rest : List LBTerm), (∀ f, closedn 0 (ws f) = true) →
      (∀ a ∈ rest, closedn 0 a = true) →
      substl (List.ofFn ws).reverse
          (lams N (mkApps (.bvar h) ((List.ofFn fun f : Fin k => .bvar (N + k - 1 - f)) ++ rest))) =
        lams N (mkApps (.bvar h) (List.ofFn ws ++ rest))
  | 0, ws, rest, _, _ => by simp [substl]
  | k + 1, ws, rest, hws, hrest => by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, substl_cons, csubst_lams, csubst_mkAppsG]
    have e1 : csubst (ws (Fin.last k)) (0 + N) (.bvar h) = .bvar h := by
      simp only [csubst]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have e2 : ((List.ofFn fun f : Fin (k + 1) => LBTerm.bvar (N + (k + 1) - 1 - f)) ++ rest).map
        (csubst (ws (Fin.last k)) (0 + N)) =
        (List.ofFn fun f : Fin k => LBTerm.bvar (N + k - 1 - f)) ++ (ws (Fin.last k) :: rest) := by
      rw [List.map_append, List.ofFn_succ', List.concat_eq_append, List.map_append, List.map_ofFn,
        List.append_assoc]
      congr 1
      · congr 1
        funext f
        simp only [Function.comp, csubst, Fin.val_castSucc]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1
        omega
      · simp only [List.map_cons, List.map_nil, Fin.val_last, csubst]
        rw [ite_eq_left (by omega), List.singleton_append]
        congr 1
        rw [List.map_congr_left (g := id) fun a ha => csubst_cl (hrest a ha) _, List.map_id]
    rw [e1, e2, substl_brG hh k (fun f => ws f.castSucc) (ws (Fin.last k) :: rest)
      (fun f => hws _) (by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hws _
        · exact hrest a ha)]
    simp only [List.append_assoc, List.singleton_append]

/-! ## Evaluation of applications of `lams` -/

variable {ρ : RParams}

theorem ev_lams_succ (n : Nat) (b : LBTerm) : Ev ρ (lams (n + 1) b) (lams (n + 1) b) :=
  .atom rfl

/-- Applying `n + 1` binders over a closed body to evaluating arguments. -/
theorem ev_lams_closed {C r : LBTerm} (hC : closedn 0 C = true) (hr : Ev ρ C r) :
    ∀ (n : Nat) (xs vs : Fin (n + 1) → LBTerm), (∀ i, Ev ρ (xs i) (vs i)) →
      ∀ {f : LBTerm}, Ev ρ f (lams (n + 1) C) → Ev ρ (mkApps f (List.ofFn xs)) r
  | 0, xs, vs, hxs, f, hf => by
    simp only [List.ofFn_succ, List.ofFn_zero, mkApps]
    refine NaturalModel.SetModel.Real.Ev.beta hf (hxs 0) ?_
    simp only [lams]; rw [csubst_cl hC]; exact hr
  | n + 1, xs, vs, hxs, f, hf => by
    rw [List.ofFn_succ, mkApps]
    refine ev_lams_closed hC hr n (fun i => xs i.succ) (fun i => vs i.succ) (fun i => hxs _) ?_
    refine NaturalModel.SetModel.Real.Ev.beta hf (hxs 0) ?_
    rw [csubst_cl (closedn_lams _ hC)]
    exact .atom rfl

/-- Applying `n` binders over `x_{n-1-c} ws` to evaluating arguments with closed values. -/
theorem ev_lams_bvar {ws : List LBTerm} (hws : ∀ a ∈ ws, closedn 0 a = true) {r : LBTerm} :
    ∀ (n : Nat) (xs vs : Fin n → LBTerm), (∀ i, Ev ρ (xs i) (vs i)) → (∀ i, closedn 0 (vs i) = true) →
      ∀ (c : Fin n), Ev ρ (mkApps (vs c) ws) r →
      ∀ {f : LBTerm}, Ev ρ f (lams n (mkApps (.bvar (n - 1 - c)) ws)) → Ev ρ (mkApps f (List.ofFn xs)) r
  | 0, _, _, _, _, c, _, _, _ => c.elim0
  | n + 1, xs, vs, hxs, hvs, c, hr, f, hf => by
    have hsub : ∀ h, csubst (vs 0) 0 (lams n (mkApps (.bvar h) ws)) =
        lams n (mkApps (csubst (vs 0) n (.bvar h)) ws) := by
      intro h
      rw [csubst_lams, csubst_mkAppsG, Nat.zero_add,
        List.map_congr_left (g := id) fun a ha => csubst_cl (hws a ha) _, List.map_id]
    refine Fin.cases (motive := fun c => Ev ρ (mkApps (vs c) ws) r →
      Ev ρ f (lams (n + 1) (mkApps (.bvar (n + 1 - 1 - c)) ws)) → _) ?_ ?_ c hr hf
    · intro hr hf
      have e : csubst (vs 0) n (.bvar (n + 1 - 1 - (0 : Fin (n + 1)))) = vs 0 := by
        simp [csubst]
      cases n with
      | zero =>
        simp only [List.ofFn_succ, List.ofFn_zero, mkApps]
        refine NaturalModel.SetModel.Real.Ev.beta hf (hxs 0) ?_
        rw [hsub, e]; exact hr
      | succ n =>
        rw [List.ofFn_succ, mkApps]
        refine ev_lams_closed (closedn_mkAppsG (hvs 0) hws) hr n (fun i => xs i.succ)
          (fun i => vs i.succ) (fun i => hxs _) ?_
        refine NaturalModel.SetModel.Real.Ev.beta hf (hxs 0) ?_
        rw [hsub, e]; exact .atom rfl
    · intro c' hr hf
      have e : csubst (vs 0) n (.bvar (n + 1 - 1 - c'.succ)) = .bvar (n - 1 - c') := by
        simp only [csubst, Fin.val_succ]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1
        omega
      rw [List.ofFn_succ, mkApps]
      refine ev_lams_bvar hws n (fun i => xs i.succ) (fun i => vs i.succ) (fun i => hxs _)
        (fun i => hvs _) c' hr ?_
      refine NaturalModel.SetModel.Real.Ev.beta hf (hxs 0) ?_
      rw [hsub, e]
      cases n with
      | zero => exact c'.elim0
      | succ n => exact .atom rfl

/-! ## The erased recursor -/

variable {N : Nat} {k : Fin N → Nat}

theorem ctorIsProp_G (c : Fin N) :
    ctorIsPropParsDecl (lenvG N k) iidG c.val = some (false, 0, ⟨"G.c", k c⟩) := by
  simp [ctorIsPropParsDecl, lookup_G c, bodyG]

/-- **The case analysis at a constructor value** reduces to the branch of the constructor with
the fields substituted. -/
theorem ev_caseG (c : Fin N) {m : LBTerm} {ws : Fin (k c) → LBTerm}
    (hws : ∀ f, closedn 0 (ws f) = true)
    (hm : Ev (ρG N k) m (mkApps (.construct iidG c.val List.nil) (List.ofFn ws))) :
    Ev (ρG N k) (.case (iidG, 0) m (brsG N k))
      (lams N (mkApps (.bvar (N - 1 - c)) (List.ofFn ws))) := by
  have hbr : (brsG N k)[c.val]? = some (List.replicate (k c) .anon, brG N k c) := by
    simp [brsG]
  refine LBEval.iota rfl hm (ctorIsProp_G c) hbr (by simp) (by simp) ?_
  have hN : N - 1 - c < N := by have := c.isLt; omega
  have e := substl_brG hN (k c) ws List.nil hws (by simp)
  simp only [List.append_nil] at e
  simp only [iotaRed, List.drop_zero, brG]
  rw [e]
  have gen : ∀ n (b : LBTerm), 0 < n → Ev (ρG N k) (lams n b) (lams n b) := by
    intro n b hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact .atom rfl
  exact gen N _ (by have := c.isLt; omega)

/-- **Evaluation of the erased recursor**: at a major premise evaluating to the constructor `c`
applied to closed values `ws`, and minor premises `xs` evaluating to closed values `vs`, a result
of `vs c` applied to `ws` is a result of the erased recursor. -/
theorem ev_recG (c : Fin N) {m : LBTerm} {ws : Fin (k c) → LBTerm}
    (hws : ∀ f, closedn 0 (ws f) = true)
    (hm : Ev (ρG N k) m (mkApps (.construct iidG c.val List.nil) (List.ofFn ws)))
    (xs vs : Fin N → LBTerm) (hxs : ∀ i, Ev (ρG N k) (xs i) (vs i))
    (hvs : ∀ i, closedn 0 (vs i) = true) {r : LBTerm}
    (hr : Ev (ρG N k) (mkApps (vs c) (List.ofFn ws)) r) :
    Ev (ρG N k) (recG N k (List.ofFn xs) m) r :=
  ev_lams_bvar (fun a ha => by
      obtain ⟨f, rfl⟩ := List.mem_ofFn.1 ha
      exact hws f) N xs vs hxs hvs c hr (ev_caseG c hws hm)

/-! ## Substitution of a context into the erased recursor -/

theorem closedn_lamsJ : ∀ (n j : Nat) {b : LBTerm}, closedn (j + n) b = true →
    closedn j (lams n b) = true
  | 0, _, _, h => h
  | n + 1, j, b, h => by
    simp only [lams, closedn]
    exact closedn_lamsJ n (j + 1) (by rw [Nat.add_assoc, Nat.add_comm 1 n]; exact h)

theorem closedn_mkAppsJ {j : Nat} : ∀ {h : LBTerm} {as : List LBTerm}, closedn j h = true →
    (∀ a ∈ as, closedn j a = true) → closedn j (mkApps h as) = true
  | _, [], hh, _ => hh
  | h, a :: as, hh, has => by
    simp only [mkApps]
    refine closedn_mkAppsJ ?_ fun x hx => has x (List.mem_cons_of_mem _ hx)
    simp only [closedn, Bool.and_eq_true]
    exact ⟨hh, has a (List.mem_cons_self ..)⟩

theorem closedn_brG (c : Fin N) : closedn (k c) (brG N k c) = true := by
  unfold brG
  refine closedn_lamsJ N (k c) (closedn_mkAppsJ ?_ ?_)
  · simp only [closedn, decide_eq_true_eq]; omega
  · intro a ha
    obtain ⟨f, rfl⟩ := List.mem_ofFn.1 ha
    simp only [closedn, decide_eq_true_eq]; omega

theorem csubstB_closed (t : LBTerm) (j : Nat) : ∀ (brs : List (List BinderName × LBTerm)),
    (∀ br ∈ brs, closedn br.1.length br.2 = true) → csubstB t j brs = brs
  | [], _ => rfl
  | (ns, b) :: bs, h => by
    simp only [csubstB]
    rw [TargetSubst.csubst_closedn t b ns.length (j + ns.length) (h _ (List.mem_cons_self ..))
      (by omega), csubstB_closed t j bs fun br hb => h br (List.mem_cons_of_mem _ hb)]

theorem csubst_recG (t : LBTerm) (j : Nat) (xs : List LBTerm) (m : LBTerm) :
    csubst t j (recG N k xs m) = recG N k (xs.map (csubst t j)) (csubst t j m) := by
  unfold recG
  rw [csubst_mkAppsG]
  simp only [csubst]
  rw [csubstB_closed t j (brsG N k) (by
    intro br hb
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hb
    simpa using closedn_brG c)]

/-- The substitution of a context commutes with the erased recursor. -/
theorem substl_recG : ∀ (σ xs : List LBTerm) (m : LBTerm),
    substl σ (recG N k xs m) = recG N k (xs.map (substl σ)) (substl σ m)
  | [], xs, m => by
    have : substl List.nil = id := funext fun _ => rfl
    simp [substl, this]
  | t :: σ, xs, m => by
    rw [substl_cons, csubst_recG, substl_recG σ, substl_cons, List.map_map]
    rfl

end NaturalModel.Struct3.SK.GP
