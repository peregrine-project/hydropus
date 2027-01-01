import NaturalModel.Struct3.SK.GenEnvX

/-!
# An erased recursor for blocks with recursive fields of any arity (λ□ side)

Constructor `c` has `k c` ordinary and `j c` recursive fields, the `i`-th of arity `ar c i`,
declared in λ□ with `k c + j c` arguments (`ρ`). The erased recursor is
`recGPI iid = fix f. λ t. λ m₀ … m_{N-1}. (case t brsP) f m₀ … m_{N-1}`, with closed branches
`brP c = λ x… r…. λ g m₀ … m_{N-1}. m_c x… r… ih₁ … ih_j`, where
`ih_i = λ y₁ … y_{ar c i}. g (r_i y₁ … y_{ar c i}) m₀ … m_{N-1}` (`ihArgP`); for arity `0` this is
`recGR`'s recursive call. `ev_recGP`: a result of `vs c` applied to the fields, the children and
the abstractions `ihValPI iid` is a result of the erased recursor.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev)
open NaturalModel.Struct3.NatI (csubst_cl)

/-- The induction hypothesis of a recursive field of arity `a` (the `i`-th of `j`) in the branch,
below `N + 1` binders (`g`, `m₀ … m_{N-1}`) and the field binders:
`λ y₁ … y_a. g (r_i y₁ … y_a) m₀ … m_{N-1}`. -/
def ihArgP (N j a i : Nat) : LBTerm :=
  lams a (mkApps (.bvar (N + a)) (mkApps (.bvar (a + N + 1 + (j - 1 - i)))
    (List.ofFn fun y : Fin a => .bvar (a - 1 - y)) :: List.ofFn fun l : Fin N => .bvar (a + N - 1 - l)))

/-- The arguments of `m_c` in the branch of `c`. -/
def argsP (N k j : Nat) (ar : Fin j → Nat) : List LBTerm :=
  (List.ofFn fun i : Fin k => .bvar (N + 1 + j + (k - 1 - i))) ++
  (List.ofFn fun i : Fin j => .bvar (N + 1 + (j - 1 - i))) ++
  (List.ofFn fun i : Fin j => ihArgP N j (ar i) i)

/-- The body of the branch of `c`. -/
def bodyP (N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (c : Fin N) : LBTerm :=
  lams (N + 1) (mkApps (.bvar (N - 1 - c)) (argsP N (k c) (j c) (ar c)))

def brsP (N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) :
    List (List BinderName × LBTerm) :=
  List.ofFn fun c => (List.replicate (k c + j c) .anon, bodyP N k j ar c)

/-- The body of the fixpoint, below `f` and `t`. -/
def recGPbI (iid : InductiveId) (N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) : LBTerm :=
  lams N (mkApps (.case (iid, 0) (.bvar N) (brsP N k j ar))
    (.bvar (N + 1) :: List.ofFn fun l : Fin N => .bvar (N - 1 - l)))

/-- The erased recursor. -/
def recGPI (iid : InductiveId) (N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) : LBTerm :=
  fix1 (recGPbI iid N k j ar)

/-- The induction hypothesis after the substitutions: `λ y₁ … y_a. recGPI iid (r_i y₁ … y_a) vs`. -/
def ihValPI (iid : InductiveId) (N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (c : Fin N)
    (rs : Fin (j c) → LBTerm) (vs : Fin N → LBTerm) (i : Fin (j c)) : LBTerm :=
  lams (ar c i) (mkApps (recGPI iid N k j ar) (mkApps (rs i)
    (List.ofFn fun y : Fin (ar c i) => .bvar (ar c i - 1 - y)) :: List.ofFn vs))

/-- The induction hypothesis after the substitution of the fields. -/
def ihMidP (N : Nat) {j : Nat} (ar : Fin j → Nat) (rs : Fin j → LBTerm) (i : Fin j) : LBTerm :=
  lams (ar i) (mkApps (.bvar (N + ar i)) (mkApps (rs i)
    (List.ofFn fun y : Fin (ar i) => .bvar (ar i - 1 - y)) ::
      List.ofFn fun l : Fin N => .bvar (ar i + N - 1 - l)))

/-- The erased recursor at the name `iid` (the λ□ environment `ρG`). -/
abbrev recGPb (N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) : LBTerm :=
  recGPbI iidG N k j ar

abbrev recGP (N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) : LBTerm :=
  recGPI iidG N k j ar

abbrev ihValP (N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (c : Fin N)
    (rs : Fin (j c) → LBTerm) (vs : Fin N → LBTerm) (i : Fin (j c)) : LBTerm :=
  ihValPI iidG N k j ar c rs vs i

variable {N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]

theorem closedn_bodyP (c : Fin N) : closedn (k c + j c) (bodyP N k j ar c) = true := by
  unfold bodyP argsP
  refine closedn_lamsJ (N + 1) (k c + j c) (closedn_mkAppsJ ?_ ?_)
  · simp only [closedn, decide_eq_true_eq]; omega
  · intro a ha
    simp only [List.mem_append, List.mem_ofFn] at ha
    rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · simp only [closedn, decide_eq_true_eq]; omega
    · simp only [closedn, decide_eq_true_eq]; omega
    · unfold ihArgP
      refine closedn_lamsJ _ _ (closedn_mkAppsJ ?_ ?_)
      · simp only [closedn, decide_eq_true_eq]; omega
      · intro b hb
        simp only [List.mem_cons, List.mem_ofFn] at hb
        rcases hb with rfl | ⟨l, rfl⟩
        · refine closedn_mkAppsJ ?_ ?_
          · simp only [closedn, decide_eq_true_eq]; omega
          · intro y hy
            obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hy
            simp only [closedn, decide_eq_true_eq]; omega
        · simp only [closedn, decide_eq_true_eq]; omega

theorem csubstB_brsP (t : LBTerm) (d : Nat) : csubstB t d (brsP N k j ar) = brsP N k j ar :=
  csubstB_closed t d _ fun br hb => by
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hb
    simpa using closedn_bodyP c

theorem closedn_recGPb : closedn 2 (recGPbI iid N k j ar) = true := by
  unfold recGPbI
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
    simpa using closedn_bodyP c
  · intro a ha
    simp only [List.mem_cons, List.mem_ofFn] at ha
    rcases ha with rfl | ⟨l, rfl⟩
    · simp only [closedn, decide_eq_true_eq]; omega
    · simp only [closedn, decide_eq_true_eq]; omega

theorem closedn_recGP : closedn 0 (recGPI iid N k j ar) = true := by
  simp only [recGPI, fix1, closedn, closednD, List.length_cons, List.length_nil, Bool.and_eq_true]
  exact ⟨closedn_recGPb, trivial⟩

theorem ev_recGP_head {m mv : LBTerm} (hm : Ev (ρ) m mv)
    (hmv : Ev (ρ) mv mv) (hN : 0 < N) :
    Ev (ρ) (.app (recGPI iid N k j ar) m)
      (lams N (mkApps (.case (iid, 0) mv (brsP N k j ar))
        (recGPI iid N k j ar :: List.ofFn fun l : Fin N => .bvar (N - 1 - l)))) := by
  refine ev_fix1X hρ.h.fl (.atom rfl) hm hmv ?_
  have e : csubst mv 0 (csubst (fix1 (recGPbI iid N k j ar)) 1 (recGPbI iid N k j ar)) =
      lams N (mkApps (.case (iid, 0) mv (brsP N k j ar))
        (recGPI iid N k j ar :: List.ofFn fun l : Fin N => .bvar (N - 1 - l))) := by
    change csubst mv 0 (csubst (recGPI iid N k j ar) 1 (recGPbI iid N k j ar)) = _
    unfold recGPbI
    rw [csubst_lams, csubst_lams, csubst_mkAppsG, csubst_mkAppsG, csubst_case', csubst_case',
      csubstB_brsP, csubstB_brsP, csubst_bvar_lt (by omega), show 1 + N = N + 1 by omega,
      show 0 + N = N by omega, csubst_bvar_self]
    simp only [List.map_cons, List.map_ofFn, Function.comp_def]
    rw [csubst_bvar_self, csubst_cl closedn_recGP]
    congr 3
    congr 1
    funext l
    rw [csubst_bvar_lt (by omega), csubst_bvar_lt (by omega)]
  rw [e]
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  exact .atom rfl

theorem closedn_case_brsP {mv : LBTerm} (hmv : closedn 0 mv = true) :
    closedn 0 (.case (iid, 0) mv (brsP N k j ar)) = true := by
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
  simpa using closedn_bodyP c

theorem substAll_B1P {mv : LBTerm} (hmv : closedn 0 mv = true) (vs : Fin N → LBTerm)
    (hvs : ∀ i, closedn 0 (vs i) = true) :
    substAll N vs (mkApps (.case (iid, 0) mv (brsP N k j ar))
      (recGPI iid N k j ar :: List.ofFn fun l : Fin N => .bvar (N - 1 - l))) =
      mkApps (.case (iid, 0) mv (brsP N k j ar)) (recGPI iid N k j ar :: List.ofFn vs) := by
  rw [substAll_mkApps, substAll_closed' (closedn_case_brsP hmv), List.map_cons,
    substAll_closed' closedn_recGP, List.map_ofFn]
  congr 2
  congr 1
  funext l
  simp only [Function.comp_apply]
  rw [substAll_bvar N vs hvs, dite_eq_left (by omega)]
  congr 1
  ext; simp; omega

/-- The branch body after the case analysis: the fields and the recursive children substituted. -/
theorem substl_bodyP (c : Fin N) (ws : Fin (k c) → LBTerm) (rs : Fin (j c) → LBTerm)
    (hws : ∀ i, closedn 0 (ws i) = true) (hrs : ∀ i, closedn 0 (rs i) = true) :
    substl (List.ofFn ws ++ List.ofFn rs).reverse (bodyP N k j ar c) =
      lams (N + 1) (mkApps (.bvar (N - 1 - c))
        (List.ofFn ws ++ List.ofFn rs ++ List.ofFn (ihMidP N (ar c) rs))) := by
  have hcl : ∀ i, closedn 0 (Fin.append ws rs i) = true := by
    intro i
    refine Fin.addCases (motive := fun i => closedn 0 (Fin.append ws rs i) = true) ?_ ?_ i
    · intro i; rw [Fin.append_left]; exact hws i
    · intro i; rw [Fin.append_right]; exact hrs i
  rw [← List.ofFn_fin_append, substl_reverse_eq_substAll _ _ hcl, ← substAllAt_zero, bodyP,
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
      (ihArgP N (j c) (ar c i) i)) = List.ofFn (ihMidP N (ar c) rs) := by
    congr 1
    funext i
    unfold ihArgP ihMidP
    rw [substAllAt_lams, substAllAt_mkApps, substAllAt_bvar _ _ _ hcl, dite_eq_left (by omega),
      List.map_cons, substAllAt_mkApps, substAllAt_bvar _ _ _ hcl, dite_eq_right (by omega),
      dite_eq_left (by omega), List.map_ofFn, List.map_ofFn]
    have e : (⟨N + 1 + ar c i + (k c + j c) - 1 - (ar c i + N + 1 + (j c - 1 - i)), by omega⟩ :
        Fin (k c + j c)) = Fin.natAdd (k c) i := Fin.ext (by simp; omega)
    rw [e, Fin.append_right]
    congr 3
    · congr 2
      funext y
      simp only [Function.comp_apply]
      rw [substAllAt_bvar _ _ _ hcl, dite_eq_left (by omega)]
    · congr 1
      funext l
      simp only [Function.comp_apply]
      rw [substAllAt_bvar _ _ _ hcl, dite_eq_left (by omega)]
  unfold argsP
  simp only [List.map_append, List.map_ofFn, Function.comp_def]
  rw [hX, hR, hI, List.ofFn_fin_append]

/-- The fixpoint and the minor premises substituted into the branch. -/
theorem substAll_BcP (c : Fin N) (ws : Fin (k c) → LBTerm) (rs : Fin (j c) → LBTerm)
    (hws : ∀ i, closedn 0 (ws i) = true) (hrs : ∀ i, closedn 0 (rs i) = true)
    (vs : Fin N → LBTerm) (hvs : ∀ i, closedn 0 (vs i) = true) :
    substAll (N + 1) (Fin.cons (recGPI iid N k j ar) vs)
      (mkApps (.bvar (N - 1 - c))
        (List.ofFn ws ++ List.ofFn rs ++ List.ofFn (ihMidP N (ar c) rs))) =
      mkApps (vs c) (List.ofFn ws ++ List.ofFn rs ++ List.ofFn (ihValPI iid N k j ar c rs vs)) := by
  have hcv : ∀ i, closedn 0 ((Fin.cons (recGPI iid N k j ar) vs : Fin (N + 1) → LBTerm) i) = true := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact closedn_recGP
    · rw [Fin.cons_succ]; exact hvs i
  rw [substAll_mkApps, substAll_bvar _ _ hcv, dite_eq_left (by omega)]
  have e0 : (⟨N + 1 - 1 - (N - 1 - c), by omega⟩ : Fin (N + 1)) = c.succ := Fin.ext (by simp; omega)
  rw [e0, Fin.cons_succ]
  congr 1
  simp only [List.map_append, List.map_ofFn, Function.comp_def]
  rw [show (fun i => substAll (N + 1) (Fin.cons (recGPI iid N k j ar) vs) (ws i)) = ws from
      funext fun i => substAll_closed' (hws i),
    show (fun i => substAll (N + 1) (Fin.cons (recGPI iid N k j ar) vs) (rs i)) = rs from
      funext fun i => substAll_closed' (hrs i)]
  congr 2
  funext i
  unfold ihMidP ihValPI
  rw [← substAllAt_zero, substAllAt_lams, Nat.zero_add, substAllAt_mkApps, substAllAt_bvar _ _ _ hcv,
    dite_eq_right (by omega), dite_eq_left (by omega), List.map_cons, substAllAt_mkApps,
    substAllAt_closed _ _ _ (hrs i), List.map_ofFn, List.map_ofFn]
  have e1 : (⟨ar c i + (N + 1) - 1 - (N + ar c i), by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp; omega)
  rw [e1, Fin.cons_zero]
  congr 3
  · congr 2
    funext y
    simp only [Function.comp_apply]
    rw [substAllAt_bvar _ _ _ hcv, dite_eq_left (by omega)]
  · congr 1
    funext l
    simp only [Function.comp_apply]
    rw [substAllAt_bvar _ _ _ hcv, dite_eq_right (by omega), dite_eq_left (by omega)]
    have e2 : (⟨ar c i + (N + 1) - 1 - (ar c i + N - 1 - l), by omega⟩ : Fin (N + 1)) = l.succ :=
      Fin.ext (by simp; omega)
    rw [e2, Fin.cons_succ]

/-- **Evaluation of the erased recursor with recursive fields**: at a major premise evaluating to
the constructor `c` applied to closed values `ws` (ordinary fields) and `rs` (recursive
children), and minor premises evaluating to closed values `vs`, a result of `vs c` applied to
`ws`, `rs` and the recursive calls `recGPI iid rs_i vs₀ … vs_{N-1}` is a result of the erased
recursor. -/
theorem ev_recGP (c : Fin N) {m : LBTerm} {ws : Fin (k c) → LBTerm} {rs : Fin (j c) → LBTerm}
    (hws : ∀ i, closedn 0 (ws i) = true) (hrs : ∀ i, closedn 0 (rs i) = true)
    (hm : Ev (ρ) m
      (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs)))
    (hmv : Ev (ρ)
      (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs))
      (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs)))
    (xs vs : Fin N → LBTerm) (hxs : ∀ i, Ev (ρ) (xs i) (vs i))
    (hvs : ∀ i, closedn 0 (vs i) = true) (hvf : ∀ i, Ev (ρ) (vs i) (vs i))
    {r : LBTerm}
    (hr : Ev (ρ) (mkApps (vs c) (List.ofFn ws ++ List.ofFn rs ++
      List.ofFn (ihValPI iid N k j ar c rs vs))) r) :
    Ev (ρ) (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) r := by
  have hmvc : closedn 0 (mkApps (.construct iid c.val List.nil)
      (List.ofFn ws ++ List.ofFn rs)) = true := by
    refine NatI.closedn_mkApps' rfl fun a ha => ?_
    simp only [List.mem_append, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hws i
    · exact hrs i
  have hbr : (brsP N k j ar)[c.val]? = some (List.replicate (k c + j c) .anon, bodyP N k j ar c) := by
    simp [brsP]
  obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := c.isLt; omega⟩
  subst hN'
  have hhead := ev_recGP_head (k := k) (j := j) (ar := ar) hm hmv (Nat.succ_pos _)
  refine ev_betaChain N' xs vs _ hxs hhead ?_
  rw [substAll_B1P hmvc vs hvs]
  have hcase : Ev (ρ) (.case (iid, 0)
      (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs)) (brsP (N' + 1) k j ar))
      (lams (N' + 1 + 1) (mkApps (.bvar (N' + 1 - 1 - c))
        (List.ofFn ws ++ List.ofFn rs ++ List.ofFn (ihMidP (N' + 1) (ar c) rs)))) := by
    obtain ⟨_, hcp⟩ := ctorIsProp_GX (ρ := ρ) (iid := iid) (k := fun c => k c + j c) c
    refine NaturalModel.SetModel.Real.Ev.iota (by rw [hρ.h.fl]; rfl) hmv hcp hbr (by simp) (by simp) ?_
    rw [iotaRed, List.drop_zero, substl_bodyP c ws rs hws hrs]
    exact .atom rfl
  have hl : (recGPI iid (N' + 1) k j ar :: List.ofFn vs) =
      List.ofFn (Fin.cons (recGPI iid (N' + 1) k j ar) vs : Fin (N' + 1 + 1) → LBTerm) := by
    simp [List.ofFn_succ]
  rw [hl]
  refine ev_betaChain (N' + 1) _ (Fin.cons (recGPI iid (N' + 1) k j ar) vs) _ ?_ hcase ?_
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]; exact .atom rfl
    · simp only [Fin.cons_succ]; exact hvf i
  · rw [substAll_BcP c ws rs hws hrs vs hvs]
    exact hr

end NaturalModel.Struct3.SK.GP
