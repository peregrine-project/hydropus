import NaturalModel.Struct3.SK.GenBeta

/-!
# An erased recursor for blocks with recursive fields (λ□ side)

Constructor `c` has `k c` ordinary and `j c` recursive fields (all of arity `0`), declared in λ□
with `k c + j c` arguments (`ρG N (fun c => k c + j c)`). The erased recursor is
`recGR = fix f. λ t. λ m₀ … m_{N-1}. (case t brsR) f m₀ … m_{N-1}`, with closed branches
`brR c = λ x… r…. λ g m₀ … m_{N-1}. m_c x… r… (g r₁ m₀ … m_{N-1}) … (g r_j m₀ … m_{N-1})`;
the erasure of `rec` at minor premises `ms` and major premise `m` is `mkApps (recGR m) ms`.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev)
open NaturalModel.Struct3.NatI (csubst_cl)

/-- The arguments of `m_c` in the branch of `c`, below `N + 1` binders (`g`, `m₀ … m_{N-1}`)
and the `k + j` field binders. -/
def argsR (N k j : Nat) : List LBTerm :=
  (List.ofFn fun i : Fin k => .bvar (N + 1 + j + (k - 1 - i))) ++
  (List.ofFn fun i : Fin j => .bvar (N + 1 + (j - 1 - i))) ++
  (List.ofFn fun i : Fin j => mkApps (.bvar N)
    (.bvar (N + 1 + (j - 1 - i)) :: List.ofFn fun l : Fin N => .bvar (N - 1 - l)))

/-- The body of the branch of `c`. -/
def bodyR (N : Nat) (k j : Fin N → Nat) (c : Fin N) : LBTerm :=
  lams (N + 1) (mkApps (.bvar (N - 1 - c)) (argsR N (k c) (j c)))

def brsR (N : Nat) (k j : Fin N → Nat) : List (List BinderName × LBTerm) :=
  List.ofFn fun c => (List.replicate (k c + j c) .anon, bodyR N k j c)

/-- The body of the fixpoint, below `f` and `t`. -/
def recGRb (N : Nat) (k j : Fin N → Nat) : LBTerm :=
  lams N (mkApps (.case (iidG, 0) (.bvar N) (brsR N k j))
    (.bvar (N + 1) :: List.ofFn fun l : Fin N => .bvar (N - 1 - l)))

/-- The erased recursor. -/
def recGR (N : Nat) (k j : Fin N → Nat) : LBTerm := fix1 (recGRb N k j)

variable {N : Nat} {k j : Fin N → Nat}

theorem closedn_bodyR (c : Fin N) : closedn (k c + j c) (bodyR N k j c) = true := by
  unfold bodyR argsR
  refine closedn_lamsJ (N + 1) (k c + j c) (closedn_mkAppsJ ?_ ?_)
  · simp only [closedn, decide_eq_true_eq]; omega
  · intro a ha
    simp only [List.mem_append, List.mem_ofFn] at ha
    rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · simp only [closedn, decide_eq_true_eq]; omega
    · simp only [closedn, decide_eq_true_eq]; omega
    · refine closedn_mkAppsJ ?_ ?_
      · simp only [closedn, decide_eq_true_eq]; omega
      · intro b hb
        simp only [List.mem_cons, List.mem_ofFn] at hb
        rcases hb with rfl | ⟨l, rfl⟩
        · simp only [closedn, decide_eq_true_eq]; omega
        · simp only [closedn, decide_eq_true_eq]; omega

theorem csubstB_brsR (t : LBTerm) (d : Nat) : csubstB t d (brsR N k j) = brsR N k j :=
  csubstB_closed t d _ fun br hb => by
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hb
    simpa using closedn_bodyR c

theorem closedn_recGRb : closedn 2 (recGRb N k j) = true := by
  unfold recGRb
  refine closedn_lamsJ N 2 (closedn_mkAppsJ ?_ ?_)
  · simp only [closedn, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have h : ∀ brs : List (List BinderName × LBTerm),
        (∀ br ∈ brs, closedn br.1.length br.2 = true) → closednB (2 + N) brs = true := by
      intro brs
      induction brs with
      | nil => intro _; rfl
      | cons br brs ih =>
        intro h
        obtain ⟨ns, b⟩ := br
        simp only [closednB, Bool.and_eq_true]
        exact ⟨TargetLift.closedn_mono _ _ _ (h _ (List.mem_cons_self ..)) (Nat.le_add_left _ _),
          ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
    refine h _ fun br hb => ?_
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hb
    simpa using closedn_bodyR c
  · intro a ha
    simp only [List.mem_cons, List.mem_ofFn] at ha
    rcases ha with rfl | ⟨l, rfl⟩
    · simp only [closedn, decide_eq_true_eq]; omega
    · simp only [closedn, decide_eq_true_eq]; omega

theorem closedn_recGR : closedn 0 (recGR N k j) = true := by
  simp only [recGR, fix1, closedn, closednD, List.length_cons, List.length_nil, Bool.and_eq_true]
  exact ⟨closedn_recGRb, trivial⟩

theorem csubst_bvar_lt {t : LBTerm} {i d : Nat} (h : i < d) : csubst t d (.bvar i) = .bvar i := by
  simp only [csubst]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem csubst_bvar_self {t : LBTerm} {d : Nat} : csubst t d (.bvar d) = t := by
  simp [csubst]

theorem csubst_case' {t c : LBTerm} {d : Nat} {ip : InductiveId × Nat}
    {brs : List (List BinderName × LBTerm)} :
    csubst t d (.case ip c brs) = .case ip (csubst t d c) (csubstB t d brs) := by
  simp [csubst]

/-- **The fixpoint unfolds once at the major premise.** -/
theorem ev_recGR_head {m mv : LBTerm} (hm : Ev (ρG N (fun c => k c + j c)) m mv)
    (hmv : Ev (ρG N (fun c => k c + j c)) mv mv) (hN : 0 < N) :
    Ev (ρG N (fun c => k c + j c)) (.app (recGR N k j) m)
      (lams N (mkApps (.case (iidG, 0) mv (brsR N k j))
        (recGR N k j :: List.ofFn fun l : Fin N => .bvar (N - 1 - l)))) := by
  refine ev_fix1 (.atom rfl) hm hmv ?_
  have e : csubst mv 0 (csubst (fix1 (recGRb N k j)) 1 (recGRb N k j)) =
      lams N (mkApps (.case (iidG, 0) mv (brsR N k j))
        (recGR N k j :: List.ofFn fun l : Fin N => .bvar (N - 1 - l))) := by
    change csubst mv 0 (csubst (recGR N k j) 1 (recGRb N k j)) = _
    unfold recGRb
    rw [csubst_lams, csubst_lams, csubst_mkAppsG, csubst_mkAppsG, csubst_case', csubst_case',
      csubstB_brsR, csubstB_brsR, csubst_bvar_lt (by omega), show 1 + N = N + 1 by omega,
      show 0 + N = N by omega, csubst_bvar_self]
    simp only [List.map_cons, List.map_ofFn, Function.comp_def]
    rw [csubst_bvar_self, csubst_cl closedn_recGR]
    congr 3
    congr 1
    funext l
    rw [csubst_bvar_lt (by omega), csubst_bvar_lt (by omega)]
  rw [e]
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  exact .atom rfl

theorem closedn_case_brsR {mv : LBTerm} (hmv : closedn 0 mv = true) :
    closedn 0 (.case (iidG, 0) mv (brsR N k j)) = true := by
  simp only [closedn, Bool.and_eq_true]
  refine ⟨hmv, ?_⟩
  have h : ∀ brs : List (List BinderName × LBTerm),
      (∀ br ∈ brs, closedn br.1.length br.2 = true) → closednB 0 brs = true := by
    intro brs
    induction brs with
    | nil => intro _; rfl
    | cons br brs ih =>
      intro h
      obtain ⟨ns, b⟩ := br
      simp only [closednB, Bool.and_eq_true, Nat.zero_add]
      exact ⟨h _ (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
  refine h _ fun br hb => ?_
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hb
  simpa using closedn_bodyR c

theorem substAll_closed' {n : Nat} {vs : Fin n → LBTerm} {B : LBTerm} (hB : closedn 0 B = true) :
    substAll n vs B = B := by
  rw [← substAllAt_zero]; exact substAllAt_closed 0 n vs hB

/-- The minor premises substituted after the unfolding. -/
theorem substAll_B1 {mv : LBTerm} (hmv : closedn 0 mv = true) (vs : Fin N → LBTerm)
    (hvs : ∀ i, closedn 0 (vs i) = true) :
    substAll N vs (mkApps (.case (iidG, 0) mv (brsR N k j))
      (recGR N k j :: List.ofFn fun l : Fin N => .bvar (N - 1 - l))) =
      mkApps (.case (iidG, 0) mv (brsR N k j)) (recGR N k j :: List.ofFn vs) := by
  rw [substAll_mkApps, substAll_closed' (closedn_case_brsR hmv), List.map_cons,
    substAll_closed' closedn_recGR, List.map_ofFn]
  congr 2
  congr 1
  funext l
  simp only [Function.comp_apply]
  rw [substAll_bvar N vs hvs, dite_eq_left (by omega)]
  congr 1
  ext; simp; omega

/-- The branch body after the case analysis: the fields and the recursive children substituted. -/
theorem substl_bodyR (c : Fin N) (ws : Fin (k c) → LBTerm) (rs : Fin (j c) → LBTerm)
    (hws : ∀ i, closedn 0 (ws i) = true) (hrs : ∀ i, closedn 0 (rs i) = true) :
    substl (List.ofFn ws ++ List.ofFn rs).reverse (bodyR N k j c) =
      lams (N + 1) (mkApps (.bvar (N - 1 - c))
        (List.ofFn ws ++ List.ofFn rs ++ List.ofFn fun i : Fin (j c) => mkApps (.bvar N)
          (rs i :: List.ofFn fun l : Fin N => .bvar (N - 1 - l)))) := by
  have hcl : ∀ i, closedn 0 (Fin.append ws rs i) = true := by
    intro i
    refine Fin.addCases (motive := fun i => closedn 0 (Fin.append ws rs i) = true) ?_ ?_ i
    · intro i; rw [Fin.append_left]; exact hws i
    · intro i; rw [Fin.append_right]; exact hrs i
  rw [← List.ofFn_fin_append, substl_reverse_eq_substAll _ _ hcl, ← substAllAt_zero, bodyR,
    substAllAt_lams, Nat.zero_add, substAllAt_mkApps, substAllAt_bvar _ _ _ hcl,
    dite_eq_left (by omega)]
  have hX : (List.ofFn fun i : Fin (k c) => substAllAt (N + 1) (k c + j c) (Fin.append ws rs)
      (.bvar (N + 1 + j c + (k c - 1 - i)))) = List.ofFn ws := by
    congr 1
    funext i
    rw [substAllAt_bvar _ _ _ hcl, dite_eq_right (by omega), dite_eq_left (by omega)]
    have e : (⟨N + 1 + (k c + j c) - 1 - (N + 1 + j c + (k c - 1 - i)), by omega⟩ :
        Fin (k c + j c)) = Fin.castAdd (j c) i := Fin.ext (by simp; omega)
    rw [e, Fin.append_left]
  have hR : (List.ofFn fun i : Fin (j c) => substAllAt (N + 1) (k c + j c) (Fin.append ws rs)
      (.bvar (N + 1 + (j c - 1 - i)))) = List.ofFn rs := by
    congr 1
    funext i
    rw [substAllAt_bvar _ _ _ hcl, dite_eq_right (by omega), dite_eq_left (by omega)]
    have e : (⟨N + 1 + (k c + j c) - 1 - (N + 1 + (j c - 1 - i)), by omega⟩ :
        Fin (k c + j c)) = Fin.natAdd (k c) i := Fin.ext (by simp; omega)
    rw [e, Fin.append_right]
  have hI : (List.ofFn fun i : Fin (j c) => substAllAt (N + 1) (k c + j c) (Fin.append ws rs)
      (mkApps (.bvar N) (.bvar (N + 1 + (j c - 1 - i)) ::
        List.ofFn fun l : Fin N => .bvar (N - 1 - l)))) =
      List.ofFn fun i : Fin (j c) => mkApps (.bvar N)
        (rs i :: List.ofFn fun l : Fin N => .bvar (N - 1 - l)) := by
    congr 1
    funext i
    rw [substAllAt_mkApps, substAllAt_bvar _ _ _ hcl, dite_eq_left (by omega), List.map_cons,
      substAllAt_bvar _ _ _ hcl, dite_eq_right (by omega), dite_eq_left (by omega), List.map_ofFn]
    have e : (⟨N + 1 + (k c + j c) - 1 - (N + 1 + (j c - 1 - i)), by omega⟩ :
        Fin (k c + j c)) = Fin.natAdd (k c) i := Fin.ext (by simp; omega)
    rw [e, Fin.append_right]
    congr 2
    congr 1
    funext l
    simp only [Function.comp_apply]
    rw [substAllAt_bvar _ _ _ hcl, dite_eq_left (by omega)]
  unfold argsR
  simp only [List.map_append, List.map_ofFn, Function.comp_def]
  rw [hX, hR, hI, List.ofFn_fin_append]

/-- The fixpoint and the minor premises substituted into the branch. -/
theorem substAll_Bc (c : Fin N) (ws : Fin (k c) → LBTerm) (rs : Fin (j c) → LBTerm)
    (hws : ∀ i, closedn 0 (ws i) = true) (hrs : ∀ i, closedn 0 (rs i) = true)
    (vs : Fin N → LBTerm) (hvs : ∀ i, closedn 0 (vs i) = true) :
    substAll (N + 1) (Fin.cons (recGR N k j) vs)
      (mkApps (.bvar (N - 1 - c))
        (List.ofFn ws ++ List.ofFn rs ++ List.ofFn fun i : Fin (j c) => mkApps (.bvar N)
          (rs i :: List.ofFn fun l : Fin N => .bvar (N - 1 - l)))) =
      mkApps (vs c) (List.ofFn ws ++ List.ofFn rs ++
        List.ofFn fun i : Fin (j c) => mkApps (recGR N k j) (rs i :: List.ofFn vs)) := by
  have hcv : ∀ i, closedn 0 ((Fin.cons (recGR N k j) vs : Fin (N + 1) → LBTerm) i) = true := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact closedn_recGR
    · rw [Fin.cons_succ]; exact hvs i
  rw [substAll_mkApps, substAll_bvar _ _ hcv, dite_eq_left (by omega)]
  have e0 : (⟨N + 1 - 1 - (N - 1 - c), by omega⟩ : Fin (N + 1)) = c.succ := Fin.ext (by simp; omega)
  rw [e0, Fin.cons_succ]
  congr 1
  simp only [List.map_append, List.map_ofFn, Function.comp_def]
  rw [show (fun i => substAll (N + 1) (Fin.cons (recGR N k j) vs) (ws i)) = ws from
      funext fun i => substAll_closed' (hws i),
    show (fun i => substAll (N + 1) (Fin.cons (recGR N k j) vs) (rs i)) = rs from
      funext fun i => substAll_closed' (hrs i)]
  congr 2
  funext i
  rw [substAll_mkApps, substAll_bvar _ _ hcv, dite_eq_left (by omega), List.map_cons,
    substAll_closed' (hrs i), List.map_ofFn]
  have e1 : (⟨N + 1 - 1 - N, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp)
  rw [e1, Fin.cons_zero]
  congr 2
  congr 1
  funext l
  simp only [Function.comp_apply]
  rw [substAll_bvar _ _ hcv, dite_eq_left (by omega)]
  have e2 : (⟨N + 1 - 1 - (N - 1 - l), by omega⟩ : Fin (N + 1)) = l.succ := Fin.ext (by simp; omega)
  rw [e2, Fin.cons_succ]

/-- **Evaluation of the erased recursor with recursive fields**: at a major premise evaluating to
the constructor `c` applied to closed values `ws` (ordinary fields) and `rs` (recursive
children), and minor premises evaluating to closed values `vs`, a result of `vs c` applied to
`ws`, `rs` and the recursive calls `recGR rs_i vs₀ … vs_{N-1}` is a result of the erased
recursor. -/
theorem ev_recGR (c : Fin N) {m : LBTerm} {ws : Fin (k c) → LBTerm} {rs : Fin (j c) → LBTerm}
    (hws : ∀ i, closedn 0 (ws i) = true) (hrs : ∀ i, closedn 0 (rs i) = true)
    (hm : Ev (ρG N (fun c => k c + j c)) m
      (mkApps (.construct iidG c.val List.nil) (List.ofFn ws ++ List.ofFn rs)))
    (hmv : Ev (ρG N (fun c => k c + j c))
      (mkApps (.construct iidG c.val List.nil) (List.ofFn ws ++ List.ofFn rs))
      (mkApps (.construct iidG c.val List.nil) (List.ofFn ws ++ List.ofFn rs)))
    (xs vs : Fin N → LBTerm) (hxs : ∀ i, Ev (ρG N (fun c => k c + j c)) (xs i) (vs i))
    (hvs : ∀ i, closedn 0 (vs i) = true) (hvf : ∀ i, Ev (ρG N (fun c => k c + j c)) (vs i) (vs i))
    {r : LBTerm}
    (hr : Ev (ρG N (fun c => k c + j c)) (mkApps (vs c) (List.ofFn ws ++ List.ofFn rs ++
      List.ofFn fun i : Fin (j c) => mkApps (recGR N k j) (rs i :: List.ofFn vs))) r) :
    Ev (ρG N (fun c => k c + j c)) (mkApps (.app (recGR N k j) m) (List.ofFn xs)) r := by
  have hmvc : closedn 0 (mkApps (.construct iidG c.val List.nil)
      (List.ofFn ws ++ List.ofFn rs)) = true := by
    refine NatI.closedn_mkApps' rfl fun a ha => ?_
    simp only [List.mem_append, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hws i
    · exact hrs i
  have hbr : (brsR N k j)[c.val]? = some (List.replicate (k c + j c) .anon, bodyR N k j c) := by
    simp [brsR]
  obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := c.isLt; omega⟩
  subst hN'
  have hhead := ev_recGR_head (k := k) (j := j) hm hmv (Nat.succ_pos _)
  refine ev_betaChain N' xs vs _ hxs hhead ?_
  rw [substAll_B1 hmvc vs hvs]
  have hcase : Ev (ρG (N' + 1) (fun c => k c + j c)) (.case (iidG, 0)
      (mkApps (.construct iidG c.val List.nil) (List.ofFn ws ++ List.ofFn rs)) (brsR (N' + 1) k j))
      (lams (N' + 1 + 1) (mkApps (.bvar (N' + 1 - 1 - c))
        (List.ofFn ws ++ List.ofFn rs ++ List.ofFn fun i : Fin (j c) => mkApps (.bvar (N' + 1))
          (rs i :: List.ofFn fun l : Fin (N' + 1) => .bvar (N' + 1 - 1 - l))))) := by
    refine LBEval.iota rfl hmv (ctorIsProp_G (k := fun c => k c + j c) c) hbr (by simp) (by simp) ?_
    rw [iotaRed, List.drop_zero, substl_bodyR c ws rs hws hrs]
    exact .atom rfl
  have hl : (recGR (N' + 1) k j :: List.ofFn vs) =
      List.ofFn (Fin.cons (recGR (N' + 1) k j) vs : Fin (N' + 1 + 1) → LBTerm) := by
    simp [List.ofFn_succ]
  rw [hl]
  refine ev_betaChain (N' + 1) _ (Fin.cons (recGR (N' + 1) k j) vs) _ ?_ hcase ?_
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]; exact .atom rfl
    · simp only [Fin.cons_succ]; exact hvf i
  · rw [substAll_Bc c ws rs hws hrs vs hvs]
    exact hr

end NaturalModel.Struct3.SK.GP
