import Middle.Inline.InlSim
import Middle.M4.DeadDiv

/-!
# Inlining: the timeout clause

An inlined call costs the target one level for the join point of the continuation, one per
parameter (the copies) and one for the jump, against two levels of the source (the `let` value
and the call); the inlined body and the continuation then run in sequence in the target, where
the source nests them. The target is therefore never faster than the source by more than a
constant factor: `ITStmt pr S ds n` states that a source run out of fuel at `N ≥ iA * n` gives a
target run out of fuel at `n`, with `iA = 3`. The inlined body has two clauses: out of fuel in the
source (`region`), and returning in the source while the continuation is out of fuel at every
smaller fuel (`cont`).

`inlDs_timeout`: the entry of the source out of fuel at `iA * n` gives the entry of the target out
of fuel at `n`; `inlDs_diverges`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline

open LcnfProof.Impure
open Middle.M4 (Prims progP ofOption_eq_ok NumPrims)
open Middle.Known (argsMention find?_cons_eq find?_cons_ne argVals_cons_ne)
open Middle.LPure (bind_eq_timeout bind_timeout_of_ne argVals_ne_timeout setScalar_ne_timeout
  ofOption_ne_timeout evalLet_of_ok_any callDecl_of_ok_any evalCode_timeout_down)

variable {pr : Prims} {ds : Array (Decl .impure)}

/-- The factor of the bound. -/
def iA : Nat := 3

/-! ## The copies at a small fuel -/

theorem evalLet_argCopy {P : IProg} {τ : IEnv} {a : Arg .impure} {v : IVal}
    (h : argVal τ a = .ok v) (j : Nat) :
    evalLet P j τ (argCopy a) = .timeout ∨ evalLet P j τ (argCopy a) = .ok v := by
  cases j with
  | zero => exact .inl (by simp [evalLet])
  | succ j =>
    cases a with
    | fvar y =>
      simp only [argVal] at h
      have hy := ofOption_eq_ok h
      simp only [argCopy]
      show (do let vs ← argVals τ #[]; match τ.find? y with
          | some v => applyVal P j v vs
          | none => .stuck) = .timeout ∨ _
      rw [hy]
      cases j with
      | zero => exact .inl rfl
      | succ j => exact .inr (by simp [evalLet, argVals, hy, applyVal])
    | erased => simp only [argVal] at h; cases h; exact .inr (by simp [argCopy, evalLet])
    | type _ _ => simp only [argVal] at h; cases h; exact .inr (by simp [argCopy, evalLet])

/-- The copies at any fuel: a timeout, or the body at one level less per parameter. -/
theorem copies_le {P : IProg} (k : Nat) : ∀ (ps : List (Param .impure)) (as : List (Arg .impure))
    (τ : IEnv) (vs : List IVal) (c : Code .impure),
    as.mapM (argVal τ) = .ok vs → ps.length = as.length →
    (∀ p ∈ ps, ∀ x ∈ argVars ⟨as⟩, x ≠ p.fvarId) →
    LPure.Le (evalCode P (k + ps.length) τ (copies ps as c))
      (evalCode P k (bindParams τ (ps.map (·.fvarId)) vs) c)
  | [], [], τ, vs, c, h, _, _ => by
    cases h; simp only [copies, List.length_nil, Nat.add_zero, List.map_nil]
    simp only [bindParams, List.zip_nil_left, List.reverse_nil, List.nil_append]
    exact LPure.Le.refl _
  | [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | p :: ps, a :: as, τ, vs, c, h, hl, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    have hl' : ps.length = as.length := by simpa using hl
    have hx' : ∀ q ∈ ps, ∀ x ∈ argVars ⟨as⟩, x ≠ q.fvarId := by
      intro q hq x hxm
      exact hx q (List.mem_cons_of_mem _ hq) x (by
        simp only [argVars, List.filterMap_cons] at hxm ⊢
        cases a <;> simp_all)
    have hm : argsMention p.fvarId ⟨as⟩ = false := by
      apply argsMention_of_notin
      intro hm
      exact hx p List.mem_cons_self _ (by
        simp only [argVars, List.filterMap_cons] at hm ⊢
        cases a <;> simp_all) rfl
    have h3' : as.mapM (argVal ((p.fvarId, v) :: τ)) = .ok ws := by
      have := argVals_cons_ne (x := p.fvarId) (w := v) (ρ := τ) (zs := ⟨as⟩) hm
      unfold argVals at this
      rw [this]; exact h3
    have e : k + (p :: ps).length = (k + ps.length) + 1 := by simp; omega
    rw [e]
    simp only [copies, evalCode]
    rcases evalLet_argCopy (P := P) h1 (k + ps.length) with e1 | e1
    · rw [e1]; exact .inl rfl
    · rw [e1]
      have := copies_le (P := P) k ps as ((p.fvarId, v) :: τ) ws c h3' hl' hx'
      have eb : bindParams ((p.fvarId, v) :: τ) (ps.map (·.fvarId)) ws =
          bindParams τ ((p :: ps).map (·.fvarId)) (v :: ws) := by simp [bindParams]
      rw [eb] at this
      exact this

/-! ## The timeout clause -/

/-- The timeout clause at target fuel `n`. -/
def ITStmt (pr : Prims) (S : InlSel) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ N ρ ρ' B c, iA * n ≤ N → VIE S ds ρ ρ' → DomB ρ' B →
      evalCode (PI pr ds) N ρ c = .timeout → evalCode (QI pr S ds) n ρ' (inlC S ds B c) = .timeout) ∧
  (∀ N (G : FVarId → Prop) ρ ρ' e, iA * n ≤ N → LPure.EnvV LPure.eqP (JI S ds) G ρ ρ' →
      (∀ x, G x → x ∉ lvVars e) → evalLet (PI pr ds) N ρ e = .timeout →
      evalLet (QI pr S ds) n ρ' e = .timeout) ∧
  (∀ N f vs vs', iA * n ≤ N → VIL S ds vs vs' → callDecl (PI pr ds) N f vs = .timeout →
      callDecl (QI pr S ds) n f vs' = .timeout) ∧
  (∀ N v v' vs vs', iA * n ≤ N → VI S ds v v' → VIL S ds vs vs' →
      applyVal (PI pr ds) N v vs = .timeout → applyVal (QI pr S ds) n v' vs' = .timeout) ∧
  (∀ N (vsF vs : List FVarId) σ τ c (j : FVarId) ρc (z : FVarId) k', iA * n ≤ N →
      VIG S ds vsF σ τ → flatVars c = some vs → (∀ x ∈ vs, x ∈ vsF) → j ∉ vsF →
      τ.find? j = some (.jp ρc [z] k') → evalCode (PI pr ds) N σ c = .timeout →
      evalCode (QI pr S ds) n τ (retToJmp j c) = .timeout) ∧
  (∀ N (vsF vs : List FVarId) σ τ c w (j : FVarId) ρc (z : FVarId) k',
      VIG S ds vsF σ τ → flatVars c = some vs → (∀ x ∈ vs, x ∈ vsF) → j ∉ vsF →
      τ.find? j = some (.jp ρc [z] k') → evalCode (PI pr ds) N σ c = .ok w →
      (∀ m, m < n → ∀ w', VI S ds w w' →
        evalCode (QI pr S ds) m (bindParams ρc [z] [w']) k' = .timeout) →
      evalCode (QI pr S ds) n τ (retToJmp j c) = .timeout)

theorem itstmt_zero (pr : Prims) (S : InlSel) (ds : Array (Decl .impure)) : ITStmt pr S ds 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ => by simp [evalCode], fun _ _ _ _ _ _ _ _ _ => by simp [evalLet],
    fun _ _ _ _ _ _ _ => by simp [callDecl], fun _ _ _ _ _ _ _ _ _ => by simp [applyVal],
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [evalCode],
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [evalCode]⟩

/-- The simulation of terminating runs. -/
theorem iokSim {S : InlSel} (hpr : NumPrims pr) (ds : Array (Decl .impure)) (n : Nat) :
    IStmt pr S ds n :=
  istmt_allF (Middle.MachineFrag.NumPrims.fo hpr _) ds n

section Succ

variable {S : InlSel} (hpr : NumPrims pr) (ds : Array (Decl .impure)) (m : Nat)
  (ih : ∀ k, k ≤ m → ITStmt pr S ds k)
include hpr ih

theorem itcall_succ : ∀ N f vs vs', iA * (m + 1) ≤ N → VIL S ds vs vs' →
    callDecl (PI pr ds) N f vs = .timeout → callDecl (QI pr S ds) (m + 1) f vs' = .timeout := by
  intro N f vs vs' hN hvs h
  have hA : iA * (m + 1) = iA * m + 3 := by simp [iA]; omega
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [callDecl] at h ⊢
  rw [decl?_inlDs]
  cases hd : (PI pr ds).decl? f with
  | none =>
    exfalso
    rw [hd] at h
    revert h
    simp only [progP]
    split
    · split
      · exact ofOption_ne_timeout _
      · exact fun h => by cases h
    · exact fun h => by cases h
  | some d =>
    rw [hd] at h
    simp only [Option.map_some] at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      have hv' : (inlDecl S ds d).value =
          .code (inlC S ds (d.params.toList.map (·.fvarId)) body) := by simp [inlDecl, hv]
      rw [hv']
      simp only at h ⊢
      rw [inlDecl_params, ← LPure.VL.length hvs]
      split at h
      · rename_i hl
        rw [if_pos hl]
        exact (ih m (Nat.le_refl _)).1 N' _ _ _ body (by omega)
          (LPure.EnvV.bindParams LPure.EnvV.nil hvs)
          (by simpa [declParams, inlDecl_params] using
            (DomB.nil []).bindParams (d.params.toList.map (·.fvarId)) vs')
          h
      · cases h

theorem itapply_succ : ∀ N v v' vs vs', iA * (m + 1) ≤ N → VI S ds v v' → VIL S ds vs vs' →
    applyVal (PI pr ds) N v vs = .timeout → applyVal (QI pr S ds) (m + 1) v' vs' = .timeout := by
  intro N v v' vs vs' hN hv hvs h
  have hA : iA * (m + 1) = iA * m + 3 := by simp [iA]; omega
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases hvs with
  | nil => simp [applyVal] at h
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap f us us' us'' hus e =>
      cases e
      simp only [applyVal] at h ⊢
      rw [arity?_inlDs]
      cases har : (PI pr ds).arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        simp only at h ⊢
        have hall := LPure.VL.append hus (LPure.VL.cons ha has)
        have hl := LPure.VL.length hall
        split at h
        · cases h
        · rename_i hlt
          rw [if_neg (hl ▸ hlt)]
          rcases bind_eq_timeout h with h1 | ⟨r, h1, h2⟩
          · rw [(ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega) (hall.take a0) h1]; rfl
          · obtain ⟨m0, r', e1, hr⟩ := (iokSim hpr ds N').2.2.1 _ _ _ _ (hall.take a0) h1
            rcases callDecl_of_ok_any e1 m with e2 | e2
            · rw [e2]; rfl
            · rw [e2]
              exact (ih m (Nat.le_refl _)).2.2.2.1 N' _ _ _ _ (by omega) hr (hall.drop a0) h2
    | _ => simp [applyVal] at h

theorem itlet_succ : ∀ N (G : FVarId → Prop) ρ ρ' e, iA * (m + 1) ≤ N →
    LPure.EnvV LPure.eqP (JI S ds) G ρ ρ' → (∀ x, G x → x ∉ lvVars e) →
    evalLet (PI pr ds) N ρ e = .timeout → evalLet (QI pr S ds) (m + 1) ρ' e = .timeout := by
  intro N G ρ ρ' e hN hρ hG h
  have hA : iA * (m + 1) = iA * m + 3 := by simp [iA]; omega
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases e with
  | fap f args hp =>
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel hρ
      (fun x hx => argsMention_of_notin (hG x hx)) h1
    rw [e1]
    exact (ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega) hvs h2
  | fvar y args =>
    have hy : ¬ G y := fun hx => hG y hx (by simp [lvVars])
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel hρ
      (fun x hx => argsMention_of_notin (fun hm => hG x hx (by simp [lvVars, hm]))) h1
    rw [e1]
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      simp only at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some hy ey
      show (match ρ'.find? y with
        | some v => applyVal (QI pr S ds) m v vs'
        | none => .stuck) = .timeout
      rw [ey']
      exact (ih m (Nat.le_refl _)).2.2.2.1 N' _ _ _ _ (by omega) hv0 hvs h2
  | lit _ => exact absurd h (M4.Dead.evalLet_simple_ne_timeout trivial)
  | erased => exact absurd h (M4.Dead.evalLet_simple_ne_timeout trivial)
  | ctor _ _ _ => exact absurd h (M4.Dead.evalLet_simple_ne_timeout trivial)
  | oproj _ _ _ => exact absurd h (M4.Dead.evalLet_simple_ne_timeout trivial)
  | uproj _ _ _ => exact absurd h (M4.Dead.evalLet_simple_ne_timeout trivial)
  | sproj _ _ _ _ => exact absurd h (M4.Dead.evalLet_simple_ne_timeout trivial)
  | pap _ _ _ => exact absurd h (M4.Dead.evalLet_simple_ne_timeout trivial)
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem itregion_succ : ∀ N (vsF vs : List FVarId) σ τ c (j : FVarId) ρc (z : FVarId) k',
    iA * (m + 1) ≤ N → VIG S ds vsF σ τ → flatVars c = some vs → (∀ x ∈ vs, x ∈ vsF) →
    j ∉ vsF → τ.find? j = some (.jp ρc [z] k') → evalCode (PI pr ds) N σ c = .timeout →
    evalCode (QI pr S ds) (m + 1) τ (retToJmp j c) = .timeout := by
  intro N vsF vs σ τ c j ρc z k' hN hρ hv hvs hj hτ h
  have hA : iA * (m + 1) = iA * m + 3 := by simp [iA]; omega
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have IR := (ih m (Nat.le_refl _)).2.2.2.2.1
  cases c with
  | «let» d k =>
    obtain ⟨vk, hk, rfl⟩ := flatVars_let hv
    have hx : d.fvarId ∈ vsF := hvs _ List.mem_cons_self
    have hjx : d.fvarId ≠ j := fun e => hj (e ▸ hx)
    have hG : ∀ x, x ∉ vsF → x ∉ lvVars d.value := fun x hx' hm =>
      hx' (hvs x (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))
    simp only [evalCode] at h
    simp only [retToJmp, evalCode]
    rcases bind_eq_timeout h with h1 | ⟨a, h1, h2⟩
    · rw [(ih m (Nat.le_refl _)).2.1 N' (fun x => x ∉ vsF) _ _ _ (by omega) hρ hG h1]; rfl
    · obtain ⟨m0, a', e1, ha⟩ := (iokSim hpr ds N').2.1 (fun x => x ∉ vsF) _ _ _ _ hρ hG h1
      rcases evalLet_of_ok_any e1 m with e2 | e2
      · rw [e2]; rfl
      · rw [e2]
        exact IR N' vsF vk _ _ k j ρc z k' (by omega) (hρ.cons ha) hk
          (fun x hx' => hvs x (List.mem_cons_of_mem _ (List.mem_append_right _ hx'))) hj
          (by rw [find?_cons_ne hjx]; exact hτ) h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [flatVars, flatVarsAs] at hv
    cases hal : flatVarsAl l with
    | none => rw [hal] at hv; cases hv
    | some va =>
      rw [hal] at hv
      cases hv
      have hd : dsc ∈ vsF := hvs _ List.mem_cons_self
      simp only [evalCode] at h
      have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [d1, e'] at h
      simp only [retToJmp, retToJmpAs, evalCode]
      have d2 : (Cases.mk tn rt dsc ({ toList := retToJmpAl j l } : Array _)).discr = dsc := rfl
      have e2 : (Cases.mk tn rt dsc ({ toList := retToJmpAl j l } : Array _)).alts.toList =
        retToJmpAl j l := rfl
      rw [d2, e2, LPure.find_bind_tagOf hρ (fun h' => h' hd)]
      cases et : (σ.find? dsc).bind tagOf with
      | none => rw [et] at h; cases h
      | some t =>
        rw [et] at h
        simp only at h ⊢
        rw [altForTag_rtj]
        cases hc : altForTag l t with
        | none => rw [hc] at h; cases h
        | some code =>
          rw [hc] at h
          simp only at h ⊢
          obtain ⟨vc, hvc, hsub⟩ := flatVarsAl_alt hal hc
          exact IR N' vsF vc _ _ code j ρc z k' (by omega) hρ hvc
            (fun x hx => hvs x (List.mem_cons_of_mem _ (hsub x hx))) hj hτ h
  | «return» y => simp only [evalCode] at h; exact absurd h (ofOption_ne_timeout _)
  | uset x i y k hp =>
    obtain ⟨vk, hk, rfl⟩ := flatVars_uset hv
    have hx : x ∈ vsF := hvs _ List.mem_cons_self
    have hy : y ∈ vsF := hvs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hjx : x ≠ j := fun e => hj (e ▸ hx)
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ :=
      LPure.setScalar_rel hρ (fun h' => h' hx) (fun h' => h' hy) h1
    simp only [retToJmp, evalCode]
    rw [e1]
    exact IR N' vsF vk _ _ k j ρc z k' (by omega) (hρ.cons hu) hk
      (fun x' hx' => hvs x' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))) hj
      (by rw [find?_cons_ne hjx]; exact hτ) h2
  | sset x i off y ty k hp =>
    obtain ⟨vk, hk, rfl⟩ := flatVars_sset hv
    have hx : x ∈ vsF := hvs _ List.mem_cons_self
    have hy : y ∈ vsF := hvs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hjx : x ≠ j := fun e => hj (e ▸ hx)
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ :=
      LPure.setScalar_rel hρ (fun h' => h' hx) (fun h' => h' hy) h1
    simp only [retToJmp, evalCode]
    rw [e1]
    exact IR N' vsF vk _ _ k j ρc z k' (by omega) (hρ.cons hu) hk
      (fun x' hx' => hvs x' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))) hj
      (by rw [find?_cons_ne hjx]; exact hτ) h2
  | unreach => simp [evalCode] at h
  | jp _ _ => simp [flatVars] at hv
  | jmp _ _ => simp [flatVars] at hv
  | «fun» _ _ hp => cases hp
  | oset => simp [flatVars] at hv
  | setTag => simp [flatVars] at hv
  | inc => simp [flatVars] at hv
  | dec => simp [flatVars] at hv
  | del => simp [flatVars] at hv

theorem itcont_succ : ∀ N (vsF vs : List FVarId) σ τ c w (j : FVarId) ρc (z : FVarId) k',
    VIG S ds vsF σ τ → flatVars c = some vs → (∀ x ∈ vs, x ∈ vsF) → j ∉ vsF →
    τ.find? j = some (.jp ρc [z] k') → evalCode (PI pr ds) N σ c = .ok w →
    (∀ m', m' < m + 1 → ∀ w', VI S ds w w' →
      evalCode (QI pr S ds) m' (bindParams ρc [z] [w']) k' = .timeout) →
    evalCode (QI pr S ds) (m + 1) τ (retToJmp j c) = .timeout := by
  intro N vsF vs σ τ c w j ρc z k' hρ hv hvs hj hτ h hK
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
    cases N with
    | zero => simp [evalCode] at h
    | succ N' => exact ⟨N', rfl⟩
  have IC := (ih m (Nat.le_refl _)).2.2.2.2.2
  have hK' : ∀ m', m' < m → ∀ w', VI S ds w w' →
      evalCode (QI pr S ds) m' (bindParams ρc [z] [w']) k' = .timeout :=
    fun m' hm' => hK m' (by omega)
  cases c with
  | «let» d k =>
    obtain ⟨vk, hk, rfl⟩ := flatVars_let hv
    have hx : d.fvarId ∈ vsF := hvs _ List.mem_cons_self
    have hjx : d.fvarId ≠ j := fun e => hj (e ▸ hx)
    have hG : ∀ x, x ∉ vsF → x ∉ lvVars d.value := fun x hx' hm =>
      hx' (hvs x (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    simp only [retToJmp, evalCode]
    obtain ⟨m0, a', e1, ha⟩ := (iokSim hpr ds N').2.1 (fun x => x ∉ vsF) _ _ _ _ hρ hG h1
    rcases evalLet_of_ok_any e1 m with e2 | e2
    · rw [e2]; rfl
    · rw [e2]
      exact IC N' vsF vk _ _ k w j ρc z k' (hρ.cons ha) hk
        (fun x hx' => hvs x (List.mem_cons_of_mem _ (List.mem_append_right _ hx'))) hj
        (by rw [find?_cons_ne hjx]; exact hτ) h2 hK'
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [flatVars, flatVarsAs] at hv
    cases hal : flatVarsAl l with
    | none => rw [hal] at hv; cases hv
    | some va =>
      rw [hal] at hv
      cases hv
      have hd : dsc ∈ vsF := hvs _ List.mem_cons_self
      simp only [evalCode] at h
      have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [d1, e'] at h
      simp only [retToJmp, retToJmpAs, evalCode]
      have d2 : (Cases.mk tn rt dsc ({ toList := retToJmpAl j l } : Array _)).discr = dsc := rfl
      have e2 : (Cases.mk tn rt dsc ({ toList := retToJmpAl j l } : Array _)).alts.toList =
        retToJmpAl j l := rfl
      rw [d2, e2, LPure.find_bind_tagOf hρ (fun h' => h' hd)]
      cases et : (σ.find? dsc).bind tagOf with
      | none => rw [et] at h; cases h
      | some t =>
        rw [et] at h
        simp only at h ⊢
        rw [altForTag_rtj]
        cases hc : altForTag l t with
        | none => rw [hc] at h; cases h
        | some code =>
          rw [hc] at h
          simp only at h ⊢
          obtain ⟨vc, hvc, hsub⟩ := flatVarsAl_alt hal hc
          exact IC N' vsF vc _ _ code w j ρc z k' hρ hvc
            (fun x hx => hvs x (List.mem_cons_of_mem _ (hsub x hx))) hj hτ h hK'
  | «return» y =>
    simp only [flatVars] at hv
    cases hv
    have hy : y ∈ vsF := hvs _ List.mem_cons_self
    simp only [evalCode] at h
    have ey := ofOption_eq_ok h
    obtain ⟨w', ey', hw⟩ := hρ.find_some (fun h' => h' hy) ey
    simp only [retToJmp, evalCode]
    show (do let vs ← argVals τ #[.fvar y]; match τ.find? j with
      | some (.jp ρ' ps body) =>
        if ps.length == vs.length then evalCode (QI pr S ds) m (bindParams ρ' ps vs) body
        else .stuck
      | _ => .stuck) = _
    have ea : argVals τ #[.fvar y] = .ok [w'] := by
      unfold argVals
      simp only [List.mapM_cons, List.mapM_nil, argVal, ey']
      rfl
    rw [ea, hτ]
    exact hK m (by omega) w' hw
  | uset x i y k hp =>
    obtain ⟨vk, hk, rfl⟩ := flatVars_uset hv
    have hx : x ∈ vsF := hvs _ List.mem_cons_self
    have hy : y ∈ vsF := hvs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hjx : x ≠ j := fun e => hj (e ▸ hx)
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ :=
      LPure.setScalar_rel hρ (fun h' => h' hx) (fun h' => h' hy) h1
    simp only [retToJmp, evalCode]
    rw [e1]
    exact IC N' vsF vk _ _ k w j ρc z k' (hρ.cons hu) hk
      (fun x' hx' => hvs x' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))) hj
      (by rw [find?_cons_ne hjx]; exact hτ) h2 hK'
  | sset x i off y ty k hp =>
    obtain ⟨vk, hk, rfl⟩ := flatVars_sset hv
    have hx : x ∈ vsF := hvs _ List.mem_cons_self
    have hy : y ∈ vsF := hvs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hjx : x ≠ j := fun e => hj (e ▸ hx)
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ :=
      LPure.setScalar_rel hρ (fun h' => h' hx) (fun h' => h' hy) h1
    simp only [retToJmp, evalCode]
    rw [e1]
    exact IC N' vsF vk _ _ k w j ρc z k' (hρ.cons hu) hk
      (fun x' hx' => hvs x' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))) hj
      (by rw [find?_cons_ne hjx]; exact hτ) h2 hK'
  | unreach => simp [evalCode] at h
  | jp _ _ => simp [flatVars] at hv
  | jmp _ _ => simp [flatVars] at hv
  | «fun» _ _ hp => cases hp
  | oset => simp [flatVars] at hv
  | setTag => simp [flatVars] at hv
  | inc => simp [flatVars] at hv
  | dec => simp [flatVars] at hv
  | del => simp [flatVars] at hv

theorem itcode_succ : ∀ N ρ ρ' B c, iA * (m + 1) ≤ N → VIE S ds ρ ρ' → DomB ρ' B →
    evalCode (PI pr ds) N ρ c = .timeout →
    evalCode (QI pr S ds) (m + 1) ρ' (inlC S ds B c) = .timeout := by
  intro N ρ ρ' B c hN hρ hB h
  have hA : iA * (m + 1) = iA * m + 3 := by simp [iA]; omega
  have hAm : m ≤ iA * m := by simp [iA]; omega
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have IC := (ih m (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    obtain ⟨z, bn, ty, e⟩ := d
    simp only [evalCode] at h
    -- the `let` kept
    have hkeep : evalCode (QI pr S ds) (m + 1) ρ'
        (.let ⟨z, bn, ty, e⟩ (inlC S ds (z :: B) k)) = .timeout := by
      simp only [evalCode]
      rcases bind_eq_timeout h with h1 | ⟨a, h1, h2⟩
      · rw [(ih m (Nat.le_refl _)).2.1 N' LPure.noG _ _ _ (by omega) hρ (fun _ h => h.elim) h1]
        rfl
      · obtain ⟨m0, a', e1, ha⟩ := (iokSim hpr ds N').2.1 LPure.noG _ _ _ _ hρ
          (fun _ h => h.elim) h1
        rcases evalLet_of_ok_any e1 m with e2 | e2
        · rw [e2]; rfl
        · rw [e2]
          exact IC N' _ _ _ k (by omega) (hρ.cons ha) (hB.cons z a') h2
    cases e with
    | fap f args hp =>
      simp only [inlC]
      cases hi : inlineable S ds B f args with
      | none => exact hkeep
      | some t =>
        obtain ⟨ps, body, j⟩ := t
        simp only
        obtain ⟨df, vs0, hdf, hbody, hps, hfv, hsz, hfresh, hjB, hjF⟩ := inlineable_spec hi
        subst hps
        obtain ⟨N1, rfl⟩ : ∃ N1, N' = N1 + 1 := ⟨N' - 1, by omega⟩
        simp only [evalLet] at h
        rcases bind_eq_timeout h with h1 | ⟨a, h1, h2⟩
        · -- the call is out of fuel
          obtain ⟨vs, ha1, ha2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h1
          obtain ⟨N2, rfl⟩ : ∃ N2, N1 = N2 + 1 := ⟨N1 - 1, by omega⟩
          simp only [callDecl] at ha2
          have hdP : (PI pr ds).decl? f = some df := hdf
          rw [hdP] at ha2
          simp only at ha2
          rw [hbody] at ha2
          simp only at ha2
          split at ha2
          · obtain ⟨vs', ea, hvs⟩ := LPure.argVals_rel₀ hρ ha1
            -- as in the simulation: the environment of the inlined body
            let vsF := df.params.toList.map (·.fvarId) ++ vs0
            let K' := inlC S ds (z :: B) k
            let τ0 : IEnv := (j, .jp ρ' [z] K') :: ρ'
            have hargB : ∀ x ∈ argVars args, x ∈ B := fun x hx => by
              obtain ⟨v, hv⟩ := argVals_bound ea hx
              exact hB x v hv
            have hjm : argsMention j args = false :=
              argsMention_of_notin (fun hx => hjB (hargB j hx))
            have ea0 : argVals τ0 args = .ok vs' := by
              show argVals ((j, .jp ρ' [z] K') :: ρ') args = _
              rw [argVals_cons_ne hjm]; exact ea
            have hlenA : df.params.toList.length = args.toList.length := by simp [hsz]
            have hxp : ∀ p ∈ df.params.toList, ∀ x ∈ argVars ⟨args.toList⟩, x ≠ p.fvarId := by
              intro p hp x hx e
              have hxB := hargB x (by simpa using hx)
              exact hfresh p.fvarId (List.mem_append_left _ (List.mem_map_of_mem hp)) (e ▸ hxB)
            let τ := bindParams τ0 (df.params.toList.map (·.fvarId)) vs'
            have hστ : VIG S ds vsF (bindParams [] (declParams df) vs) τ := by
              apply LPure.EnvV.bindParams _ hvs
              intro x hx
              have hx' : x ∈ vsF := Classical.byContradiction hx
              have hxj : j ≠ x := fun e => hjF (e ▸ hx')
              show LPure.OptV _ _ (IEnv.find? [] x) (IEnv.find? τ0 x)
              have : IEnv.find? τ0 x = none := by
                show IEnv.find? ((j, _) :: ρ') x = none
                rw [find?_cons_ne hxj]
                cases e : ρ'.find? x with
                | none => rfl
                | some v => exact absurd (hB x v e) (hfresh x hx')
              rw [this]
              exact .none
            have hτj : τ.find? j = some (.jp ρ' [z] K') := by
              show IEnv.find? (bindParams τ0 _ vs') j = _
              unfold bindParams
              rw [Middle.Known.find?_append_notin (fun q hq e => hjF (List.mem_append_left _ (by
                have := (List.of_mem_zip (List.mem_reverse.mp hq)).1
                exact e ▸ this)))]
              exact find?_cons_eq
            simp only [evalCode]
            show evalCode (QI pr S ds) m τ0
              (copies df.params.toList args.toList (retToJmp j body)) = .timeout
            by_cases hm : df.params.toList.length ≤ m
            · obtain ⟨k0, rfl⟩ : ∃ k0, m = k0 + df.params.toList.length := ⟨m - df.params.toList.length, by omega⟩
              have hle := copies_le (P := QI pr S ds) k0 df.params.toList args.toList τ0 vs'
                (retToJmp j body) ea0 hlenA hxp
              refine LPure.Le.timeout hle ?_
              cases k0 with
              | zero => simp [evalCode]
              | succ k1 =>
                exact (ih (k1 + 1) (by omega)).2.2.2.2.1 N2 vsF vs0 _ τ body j ρ' z K'
                  (by simp only [iA] at hN ⊢; omega) hστ hfv (fun x hx => List.mem_append_right _ hx)
                  hjF hτj ha2
            · have hle := copies_le (P := QI pr S ds) 0 df.params.toList args.toList τ0 vs'
                (retToJmp j body) ea0 hlenA hxp
              have h0 : evalCode (QI pr S ds) (0 + df.params.toList.length) τ0
                  (copies df.params.toList args.toList (retToJmp j body)) = .timeout :=
                LPure.Le.timeout hle (by simp [evalCode])
              exact evalCode_timeout_down h0 (by omega)
          · cases ha2
        · -- the call returns; the continuation is out of fuel
          obtain ⟨vs, ha1, ha2⟩ := bind_eq_ok.mp h1
          cases N1 with
          | zero => simp [callDecl] at ha2
          | succ N2 =>
          simp only [callDecl] at ha2
          have hdP : (PI pr ds).decl? f = some df := hdf
          rw [hdP] at ha2
          simp only at ha2
          rw [hbody] at ha2
          simp only at ha2
          split at ha2
          · obtain ⟨vs', ea, hvs⟩ := LPure.argVals_rel₀ hρ ha1
            let vsF := df.params.toList.map (·.fvarId) ++ vs0
            let K' := inlC S ds (z :: B) k
            let τ0 : IEnv := (j, .jp ρ' [z] K') :: ρ'
            have hargB : ∀ x ∈ argVars args, x ∈ B := fun x hx => by
              obtain ⟨v, hv⟩ := argVals_bound ea hx
              exact hB x v hv
            have hjm : argsMention j args = false :=
              argsMention_of_notin (fun hx => hjB (hargB j hx))
            have ea0 : argVals τ0 args = .ok vs' := by
              show argVals ((j, .jp ρ' [z] K') :: ρ') args = _
              rw [argVals_cons_ne hjm]; exact ea
            have hlenA : df.params.toList.length = args.toList.length := by simp [hsz]
            have hxp : ∀ p ∈ df.params.toList, ∀ x ∈ argVars ⟨args.toList⟩, x ≠ p.fvarId := by
              intro p hp x hx e
              have hxB := hargB x (by simpa using hx)
              exact hfresh p.fvarId (List.mem_append_left _ (List.mem_map_of_mem hp)) (e ▸ hxB)
            let τ := bindParams τ0 (df.params.toList.map (·.fvarId)) vs'
            have hστ : VIG S ds vsF (bindParams [] (declParams df) vs) τ := by
              apply LPure.EnvV.bindParams _ hvs
              intro x hx
              have hx' : x ∈ vsF := Classical.byContradiction hx
              have hxj : j ≠ x := fun e => hjF (e ▸ hx')
              show LPure.OptV _ _ (IEnv.find? [] x) (IEnv.find? τ0 x)
              have : IEnv.find? τ0 x = none := by
                show IEnv.find? ((j, _) :: ρ') x = none
                rw [find?_cons_ne hxj]
                cases e : ρ'.find? x with
                | none => rfl
                | some v => exact absurd (hB x v e) (hfresh x hx')
              rw [this]
              exact .none
            have hτj : τ.find? j = some (.jp ρ' [z] K') := by
              show IEnv.find? (bindParams τ0 _ vs') j = _
              unfold bindParams
              rw [Middle.Known.find?_append_notin (fun q hq e => hjF (List.mem_append_left _ (by
                have := (List.of_mem_zip (List.mem_reverse.mp hq)).1
                exact e ▸ this)))]
              exact find?_cons_eq
            -- the continuation is out of fuel below `m`
            have hK : ∀ m', m' ≤ m → ∀ w', VI S ds a w' →
                evalCode (QI pr S ds) m' (bindParams ρ' [z] [w']) K' = .timeout := by
              intro m' hm' w' hw'
              have e0 : bindParams ρ' [z] [w'] = (z, w') :: ρ' := by simp [bindParams]
              rw [e0]
              exact (ih m' hm').1 (N2 + 1 + 1) _ _ _ k (by simp only [iA] at hN ⊢; omega)
                (hρ.cons hw') (hB.cons z w') h2
            simp only [evalCode]
            show evalCode (QI pr S ds) m τ0
              (copies df.params.toList args.toList (retToJmp j body)) = .timeout
            by_cases hm : df.params.toList.length ≤ m
            · obtain ⟨k0, rfl⟩ : ∃ k0, m = k0 + df.params.toList.length := ⟨m - df.params.toList.length, by omega⟩
              have hle := copies_le (P := QI pr S ds) k0 df.params.toList args.toList τ0 vs'
                (retToJmp j body) ea0 hlenA hxp
              refine LPure.Le.timeout hle ?_
              cases k0 with
              | zero => simp [evalCode]
              | succ k1 =>
                exact (ih (k1 + 1) (by omega)).2.2.2.2.2 N2 vsF vs0 _ τ body a j ρ' z K' hστ hfv
                  (fun x hx => List.mem_append_right _ hx) hjF hτj ha2
                  (fun m' hm' w' hw' => hK m' (by omega) w' hw')
            · have hle := copies_le (P := QI pr S ds) 0 df.params.toList args.toList τ0 vs'
                (retToJmp j body) ea0 hlenA hxp
              have h0 : evalCode (QI pr S ds) (0 + df.params.toList.length) τ0
                  (copies df.params.toList args.toList (retToJmp j body)) = .timeout :=
                LPure.Le.timeout hle (by simp [evalCode])
              exact evalCode_timeout_down h0 (by omega)
          · cases ha2
    | _ => exact hkeep
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [inlC, evalCode]
    exact IC N' _ _ (x :: B) _ (by omega) (hρ.cons (VI.jp hρ hB)) (hB.cons _ _) h
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [inlC, evalCode]
    rw [e1]
    show (match ρ'.find? j with
      | some (.jp ρ'' ps body) =>
        if ps.length == vs'.length then
          evalCode (QI pr S ds) m (bindParams ρ'' ps vs') body
        else .stuck
      | _ => .stuck) = .timeout
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some id ej
      rw [ej']
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨hG1, B0, hB0, rfl⟩ := hJ
        have hE : VIE S ds env env' := fun x _ => hE x (hG1 x)
        simp only at h2 ⊢
        split at h2
        · rename_i hl
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact IC N' _ _ _ _ (by omega) (LPure.EnvV.bindParams hE hvs) (hB0.bindParams ps vs') h2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
    have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
    rw [d1, e'] at h
    simp only [inlC, inlAs, evalCode]
    have d2 : (Cases.mk tn rt dsc ({ toList := inlAl S ds B l } : Array _)).discr = dsc := rfl
    have e2 : (Cases.mk tn rt dsc ({ toList := inlAl S ds B l } : Array _)).alts.toList =
      inlAl S ds B l := rfl
    rw [d2, e2, LPure.find_bind_tagOf hρ id]
    cases et : (ρ.find? dsc).bind tagOf with
    | none => rw [et] at h; cases h
    | some t =>
      rw [et] at h
      simp only at h ⊢
      rw [altForTag_inl]
      cases hc : altForTag l t with
      | none => rw [hc] at h; cases h
      | some code =>
        rw [hc] at h
        simp only at h ⊢
        exact IC N' _ _ _ _ (by omega) hρ hB h
  | «return» x => simp only [evalCode] at h; exact absurd h (ofOption_ne_timeout _)
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ id id h1
    simp only [inlC, evalCode]
    rw [e1]
    exact IC N' _ _ (x :: B) _ (by omega) (hρ.cons hu) (hB.cons _ _) h2
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ id id h1
    simp only [inlC, evalCode]
    rw [e1]
    exact IC N' _ _ (x :: B) _ (by omega) (hρ.cons hu) (hB.cons _ _) h2
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

end Succ

theorem itstmt_all {S : InlSel} (hpr : NumPrims pr) (ds : Array (Decl .impure)) :
    ∀ n, ITStmt pr S ds n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact itstmt_zero pr S ds
    | succ m =>
      have ih' : ∀ k, k ≤ m → ITStmt pr S ds k := fun k hk => ih k (Nat.lt_succ_of_le hk)
      exact ⟨itcode_succ hpr ds m ih', itlet_succ hpr ds m ih', itcall_succ hpr ds m ih',
        itapply_succ hpr ds m ih', itregion_succ hpr ds m ih', itcont_succ hpr ds m ih'⟩

/-- **The timeout clause of inlining**: the entry of the source out of fuel at `iA * n` gives the
entry of the target out of fuel at `n`. -/
theorem inlDs_timeout {S : InlSel} (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat}
    {c : Name} (h : evalDecl (PI pr ds) (iA * n) c = .timeout) :
    evalDecl (progP pr (inlDs S ds)) n c = .timeout := by
  show evalDecl (QI pr S ds) n c = .timeout
  unfold evalDecl at h ⊢
  rw [decl?_inlDs]
  cases hd : (PI pr ds).decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Option.map_some] at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      have hv' : (inlDecl S ds d).value =
          .code (inlC S ds (d.params.toList.map (·.fvarId)) body) := by simp [inlDecl, hv]
      rw [hv', inlDecl_params]
      simp only at h ⊢
      split at h
      · rename_i he
        rw [if_pos he]
        exact (itstmt_all hpr ds n).1 _ [] [] _ body (Nat.le_refl _) LPure.EnvV.nil (DomB.nil _) h
      · cases h

/-- **Inlining preserves divergence.** -/
theorem inlDs_diverges {S : InlSel} (hpr : NumPrims pr) {ds : Array (Decl .impure)} {c : Name}
    (h : ∀ N, evalDecl (PI pr ds) N c = .timeout) :
    ∀ n, evalDecl (progP pr (inlDs S ds)) n c = .timeout :=
  fun n => inlDs_timeout hpr (h _)

end Middle.Inline
