import Middle.LcnfCert.CheckK

/-!
# The check of a `let` value

* `Good`: what holds of the context during a check; `Fresh` follows from the test on names (`fresh_ok`)
* `argsOut_ok`: `argsOut` follows `ArgsR`
* `letOut_ok`: `letOut` follows `LetR`
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. The context during a check -/

/-- The terms of the equations are in scope; those of the join points and of the entries up to their parameters. (The names
`rs` of a block are in `Γ.V`, so the entries of the block satisfy `c`.) -/
structure Good (Cl : List Ent) (Γ : Ctx) : Prop where
  k : KScoped Γ
  j : ∀ p ∈ Γ.J, ∀ y, hasFVar y p.2.t = true → y ∈ Γ.vars ∨ y ∈ p.2.ps
  c : ∀ e ∈ Cl, ∀ y, hasFVar y e.t = true → y ∈ Γ.vars ∨ y ∈ e.ps

theorem Scoped.mono {Γ Γ' : Ctx} {t : LBTerm} (h : Scoped Γ t) (hs : ∀ x ∈ Γ.vars, x ∈ Γ'.vars) : Scoped Γ' t :=
  ⟨h.1, fun y hy => hs y (h.2 y hy)⟩

/-- A context with more names, and with equations in scope. -/
theorem Good.mono {Cl : List Ent} {Γ Γ' : Ctx} (h : Good Cl Γ) (hs : ∀ x ∈ Γ.vars, x ∈ Γ'.vars) (hJ : ∀ p ∈ Γ'.J, p ∈ Γ.J)
    (hK : ∀ e ∈ Γ'.K, e ∈ Γ.K ∨ Scoped Γ' e.2) : Good Cl Γ' where
  k e he := (hK e he).elim (fun h1 => (h.k e h1).mono hs) id
  j p hp y hy := (h.j p (hJ p hp) y hy).imp_left (hs y)
  c e he y hy := (h.c e he y hy).imp_left (hs y)

theorem notMem_of_contains {x : FVarId} {l : List FVarId} (h : l.contains x = false) : x ∉ l := fun hx => by
  have : l.contains x = true := List.elem_eq_true_of_mem hx
  rw [this] at h; cases h

theorem inJ_not {Γ : Ctx} {x : FVarId} (h : inJ Γ x = false) : x ∉ Γ.J.map (·.1) ∧ ∀ p ∈ Γ.J, x ∉ p.2.ps := by
  unfold inJ at h
  rw [List.any_eq_false] at h
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := h p hp
    simp only [Bool.or_eq_true, not_or] at this
    exact this.1 ((fv_beq_iff _ _).mpr rfl)
  · intro p hp hx
    have := h p hp
    simp only [Bool.or_eq_true, not_or] at this
    exact this.2 (List.elem_eq_true_of_mem hx)

theorem freshB_not {Γ : Ctx} {x : FVarId} (h : freshB Γ x = true) : x ∉ Γ.vars ∧ inJ Γ x = false := by
  simp only [freshB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨inScope_not h.1, h.2⟩

/-- `Fresh` from the test on names. -/
theorem fresh_ok {Cl : List Ent} {Γ : Ctx} {t : LBTerm} {x : FVarId} (hG : Good Cl Γ) (ht : hasFVar x t = false)
    (h : freshB Γ x = true) : Fresh Cl Γ t x := by
  obtain ⟨h1, h2⟩ := freshB_not h
  obtain ⟨h3, h4⟩ := inJ_not h2
  refine ⟨h1, h3, ht, hG.k.not h1, fun e he => ?_, fun e he => ?_⟩
  · cases hb : hasFVar x e.2.t
    · exact .inl rfl
    · exact .inr ((hG.j e he x hb).resolve_left h1)
  · cases hb : hasFVar x e.t
    · exact .inl rfl
    · exact .inr ((hG.c e he x hb).resolve_left h1)

theorem freshAll_ok {Γ : Ctx} : ∀ {xs : List FVarId}, freshAll Γ xs = true → xs.Nodup ∧ ∀ x ∈ xs, freshB Γ x = true
  | [], _ => ⟨List.nodup_nil, by simp⟩
  | x :: xs, h => by
    simp only [freshAll, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨h4, h5⟩ := freshAll_ok h3
    exact ⟨List.nodup_cons.mpr ⟨notMem_of_contains h2, h4⟩, List.forall_mem_cons.mpr ⟨h1, h5⟩⟩

theorem pars_vars {Γ : Ctx} {ps : List FVarId} {As : List RT} : ∀ x ∈ Γ.vars, x ∈ (Γ.pars ps As).vars := by
  intro x hx
  simp only [Ctx.pars, Ctx.vars, Ctx.all, List.map_append, List.mem_append] at hx ⊢
  rcases hx with (h | h) | h
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

theorem Good.pars {Cl : List Ent} {Γ : Ctx} (h : Good Cl Γ) (ps : List FVarId) (As : List RT) : Good Cl (Γ.pars ps As) :=
  h.mono pars_vars (fun _ h => h) fun _ h => .inl h

/-! ## 2. Arguments -/

section
variable {E : CEnv} {Γ : Ctx} {Δ : List (FVarId × RT)}

theorem typeIn_some {y : FVarId} (h : (typeIn Δ y).isSome = true) : y ∈ Δ.map (·.1) := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp h
  exact List.mem_map.mpr ⟨_, typeIn_mem hA, rfl⟩

theorem argOut_ok {c : AC} {a : Arg .pure} {A : RT} {s : LBTerm} (h : argOut E Δ Γ c a A = some s) : ArgR E.T Δ Γ s a A := by
  cases c with
  | fvar =>
    cases a with
    | fvar y =>
      replace h : (if typeIn Δ y == some A then some (.fvar y) else none) = some s := h
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact .fvar (typeIn_mem (optRT_sound h1))
    | _ => cases h
  | erased =>
    cases A with
    | erased =>
      cases a with
      | fvar y =>
        replace h : (if typeIn Δ y == some .erased then some .box else none) = some s := h
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
        obtain ⟨h1, rfl⟩ := h
        exact .erased fun z hz => by cases hz; exact typeIn_mem (optRT_sound h1)
      | erased => cases h; exact .erased fun z hz => (by cases hz)
      | type e he => cases h; exact .erased fun z hz => (by cases hz)
    | _ => cases a <;> cases h
  | top u =>
    cases A with
    | top =>
      replace h : (if vformB E Γ u && (match a with | .fvar y => (typeIn Δ y).isSome | _ => true) then some u else none) =
        some s := by cases a <;> exact h
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      exact .top (vformB_ok h1) fun y hy => by subst hy; exact typeIn_some h2
    | _ => cases a <;> cases h

theorem argsOut_ok : ∀ {cs : List AC} {as : List (Arg .pure)} {As : List RT} {ss : List LBTerm},
    argsOut E Δ Γ cs as As = some ss → ArgsR E.T Δ Γ ss as As
  | [], [], [], ss, h => by cases h; exact .nil
  | c :: cs, a :: as, A :: As, ss, h => by
    simp only [argsOut] at h
    split at h
    · rename_i s hs
      rw [Option.map_eq_some_iff] at h
      obtain ⟨ss', h1, rfl⟩ := h
      exact .cons (argOut_ok hs) (argsOut_ok h1)
    · cases h
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by cases h

theorem ArgsR.length {T : Tab} {ss : List LBTerm} {as : List (Arg .pure)} {As : List RT} (h : ArgsR T Δ Γ ss as As) :
    ss.length = as.length ∧ ss.length = As.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp only [List.length_cons]; omega

/-! ## 3. `let` values -/

theorem tauOf_ok {τ : List RT} (h : τ.all notSelf = true) (i j : Nat) : tauOf τ i ≠ .self j := by
  unfold tauOf
  rw [List.getD_eq_getElem?_getD]
  cases hi : τ[i]? with
  | none => simp
  | some A =>
    have := List.all_eq_true.mp h A (List.mem_of_getElem? hi)
    simp only [Option.getD_some]
    intro e; subst e; cases this

theorem preB_ok (hE : CEnvOK E) (hΓ : KScoped Γ) {t : LBTerm} {θ : List (FVarId × LBTerm)} :
    ∀ {pre : List (LBTerm × LBTerm)} {cs : List (EC × KC)}, preB E Γ t θ pre cs = true →
      ∀ p ∈ pre, Evals E.T E.L.toList Γ t (fsub θ p.1) ∧ KStep E.T E.L.toList Γ (fsub θ p.1) (fsub θ p.2)
  | [], _, _, p, hp => by cases hp
  | _ :: _, [], h, _, _ => by cases h
  | (s, s') :: pre, (e, k) :: cs, h, p, hp => by
    simp only [preB, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp
    · constructor
      · split at h1
        · rename_i u hu; rw [← teq_sound h1]; exact evalsOut_ok hE hΓ hu
        · cases h1
      · split at h2
        · rename_i u hu; rw [← teq_sound h2]; exact kstep_ok hE hΓ hu
        · cases h2
    · exact preB_ok hE hΓ h3 p hp

theorem arityB_ok {P : Prog} {g : Name} {n : Nat} (h : arityB P g n = true) : ArityOf P g n := by
  simp only [arityB, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨h1, h⟩ := h
  refine ⟨h1, ?_⟩
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h2, h3⟩ := h
    split at h2
    · rename_i b hb; exact .inl ⟨d, b, hd, hb, h3⟩
    · cases h2
  · rename_i hd
    split at h
    · rename_i m f hf
      have : m = n := by simpa using h
      subst this
      exact .inr ⟨hd, f, hf⟩
    · cases h

/-- The index of a constructor by its name. -/
def ciOf (E : CEnv) (n : Name) : Nat := match E.ctorOf n with
  | some p => p.2
  | none => 0

variable {Cl : List Ent} {C : CEnts} {t s : LBTerm} {A : RT} {lv : LetValue .pure}

theorem l_ctor (hE : CEnvOK E) {bl : Block} {j : Nat} {cs : List AC} (h : letOut E C Δ Γ t (.ctor bl j cs) lv = some (A, s)) :
    LetR E.T E.L.toList Cl Δ Γ t lv A s := by
  cases lv with
  | const g us args hp =>
    simp only [letOut] at h
    split at h
    · rename_i ctors ind c np nf h1 h2 h3
      split at h
      · rename_i g' Fs m i cd h4 h5
        simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
          beq_iff_eq, Prod.mk.injEq] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, as, q8, rfl, rfl⟩ := h
        have e1 : g' = g := by simpa using List.find?_some h4
        subst e1
        refine .ctor h1 (List.mem_of_find?_eq_some h4) (fun e => ?_) (hE.ctors _ _ _ h2).1 q2 q3 h3 q4 h5 q5 q6 q7 (argsOut_ok q8)
        rw [e, iidEq_refl] at q1; cases q1
      · cases h
    · cases h
  | _ => cases h

theorem l_call (hE : CEnvOK E) (hC : ∀ r e, C.get? r = some e → e ∈ Cl) (hΓ : KScoped Γ) {r : Ref} {τ : List RT} {cs : List AC}
    {ec : EC} {pre : List (EC × KC)} (h : letOut E C Δ Γ t (.call r τ cs ec pre) lv = some (A, s)) :
    LetR E.T E.L.toList Cl Δ Γ t lv A s := by
  cases lv with
  | const g us args hp =>
    simp only [letOut] at h
    split at h
    · rename_i e he
      split at h
      · rename_i q
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q
        obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := q
        split at h
        · rename_i As' A' h1
          split at h
          · rename_i q5
            split at h
            · rename_i as h2
              split at h
              · rename_i s' h3
                simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨q6, q7⟩, rfl, rfl⟩ := h
                obtain ⟨h4, h5⟩ := stripArr_sound h1
                have h6 := argsOut_ok h2
                have hl : as.length = args.size := by rw [h6.length.1, Array.length_toList]
                subst q1
                refine .call (e := e) (as := as.take e.ps.length) (as' := as.drop e.ps.length) (hC _ _ he) (tauOf_ok q4)
                  (by rw [List.length_take]; omega) q3 h4 ?_ (by rw [List.take_append_drop]; exact h6) ?_
                  (preB_ok hE hΓ q7)
                · simp only [Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at q5
                  exact q5.imp_left fun e => List.drop_eq_nil_of_le (by omega)
                · rw [teq_sound q6]; exact evalsOut_ok hE hΓ h3
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  | _ => cases h

theorem l_pap (hE : CEnvOK E) (hC : ∀ r e, C.get? r = some e → e ∈ Cl) (hG : Good Cl Γ) (ht : Scoped Γ t) {r : Ref}
    {τ : List RT} {cs : List AC} {ec : EC} {qs : List FVarId} {k : KC}
    (h : letOut E C Δ Γ t (.pap r τ cs ec qs k) lv = some (A, s)) : LetR E.T E.L.toList Cl Δ Γ t lv A s := by
  cases lv with
  | const g us args hp =>
    simp only [letOut] at h
    split at h
    · rename_i e s' he hs
      split at h
      · rename_i q
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff] at q
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩ := q
        split at h
        · rename_i as h2
          split at h
          · rename_i u hu
            simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨q10, rfl, rfl⟩ := h
            have h6 := argsOut_ok h2
            have hl : as.length = args.size := by rw [h6.length.1, Array.length_toList]
            obtain ⟨n1, n2⟩ := freshAll_ok q8
            subst q1
            rw [← hl] at h6 hu ⊢
            rw [← List.map_drop] at hu ⊢
            rw [← List.map_take] at h6
            refine .pap (hC _ _ he) q2 (arityB_ok q3) (tauOf_ok q4) (by omega) q6 q7 n1 (fun q hq => ?_) h6
              (evalsOut_ok hE hG.k hs) ?_
            · have hn := (freshB_not (n2 q hq)).1
              exact ⟨fresh_ok hG (scoped_not ht hn) (n2 q hq), scoped_not (scopedB_ok q9) hn⟩
            · rw [← teq_sound q10]; exact kstep_ok hE (hG.pars _ _).k hu
          · cases h
        · cases h
      · cases h
    · cases h
  | _ => cases h

theorem l_app (hE : CEnvOK E) (hΓ : KScoped Γ) {cs : List AC} {ec : EC}
    (h : letOut E C Δ Γ t (.app cs ec) lv = some (A, s)) : LetR E.T E.L.toList Cl Δ Γ t lv A s := by
  cases lv with
  | fvar f args =>
    simp only [letOut] at h
    split at h
    · rename_i As A' h1
      split at h
      · rename_i as h2
        split at h
        · rename_i s' h3
          simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨q1, rfl, rfl⟩ := h
          rw [Option.bind_eq_some_iff] at h1
          obtain ⟨B, h4, h5⟩ := h1
          have h6 := typeIn_mem h4
          rw [(stripArr_sound h5).1] at h6
          exact .app h6 (argsOut_ok h2) (by rw [teq_sound q1]; exact evalsOut_ok hE hΓ h3)
        · cases h
      · cases h
    · cases h
  | _ => cases h

theorem l_proj (hE : CEnvOK E) (h : letOut E C Δ Γ t .proj lv = some (A, s)) : LetR E.T E.L.toList Cl Δ Γ t lv A s := by
  cases lv with
  | proj tn i y hp =>
    simp only [letOut] at h
    split at h
    · rename_i bl j h1
      split at h
      · rename_i name Fs h2
        split at h
        · rename_i ind np nf h3 h4
          split at h
          · rename_i F h5
            simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at h
            obtain ⟨q1, rfl, rfl⟩ := h
            obtain ⟨h6, h7⟩ := hE.ctors _ _ _ h3
            exact .proj (typeIn_mem h1) h2 h5 h6 h7 h4 q1
          · cases h
        · cases h
      · cases h
    · cases h
  | _ => cases h

theorem l_tag (hE : CEnvOK E) {brs : List (List BinderName × LBTerm)} (h : letOut E C Δ Γ t (.tag brs) lv = some (A, s)) :
    LetR E.T E.L.toList Cl Δ Γ t lv A s := by
  cases lv with
  | const g us args hp =>
    simp only [letOut] at h
    split at h
    · rename_i q
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at q
      obtain ⟨⟨rfl, q2⟩, q3⟩ := q
      split at h
      · rename_i a y ha
        split at h
        · rename_i bl j h1
          split at h
          · rename_i n Fs ctors h2
            split at h
            · rename_i ind c np nf h3 h4
              simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at h
              obtain ⟨⟨q4, q5⟩, rfl, rfl⟩ := h
              refine .tag (ci := ciOf E) ha (fun x hx => ?_) (typeIn_mem h1) h2 fun n' Fs' hm => ?_
              · subst hx; exact typeIn_some q4
              · have h5 := List.all_eq_true.mp q5 _ hm
                simp only at h5
                split at h5
                · rename_i ind' c' np' nf' h6 h7
                  simp only [Bool.and_eq_true, beq_iff_eq] at h5
                  obtain ⟨⟨⟨q6, q7⟩, q8⟩, q9⟩ := h5
                  split at q9
                  · rename_i ns b h8
                    simp only [Bool.and_eq_true, beq_iff_eq] at q9
                    have hc : ciOf E n' = c' := by unfold ciOf; rw [h6]
                    obtain ⟨h9, h10⟩ := hE.ctors _ _ _ h6
                    rw [hc, iidEq_sound q6]
                    exact ⟨nf', ns, by rw [h7, q7], h9, h10, hE.tag _ _ q8 q2 q3, by rw [h8, teq_sound q9.2], q9.1⟩
                  · cases q9
                · cases h5
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  | _ => cases h

/-- **`letOut` follows the rules.** -/
theorem letOut_ok (hE : CEnvOK E) (hC : ∀ r e, C.get? r = some e → e ∈ Cl) (hG : Good Cl Γ) (ht : Scoped Γ t) {c : LC}
    (h : letOut E C Δ Γ t c lv = some (A, s)) : LetR E.T E.L.toList Cl Δ Γ t lv A s := by
  cases c with
  | lit =>
    cases lv with
    | lit v => cases v with
      | nat n => cases h; exact .lit
      | _ => cases h
    | _ => cases h
  | litE s' =>
    cases lv with
    | lit v => cases v with
      | nat n =>
        simp only [letOut, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        cases h4
        exact .litE h1 (noFV_sound h2) (litVal_ok hE h3)
      | _ => cases h
    | _ => cases h
  | erased =>
    cases lv with
    | erased => cases h; exact .erased
    | _ => cases h
  | zero =>
    cases lv with
    | const g us args hp =>
      simp only [letOut, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq,
        Array.isEmpty_iff] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      exact .zero
    | _ => cases h
  | ctor bl j as => exact l_ctor hE h
  | call r τ as e pre => exact l_call hE hC hG.k h
  | tag brs => exact l_tag hE h
  | pap r τ as e qs k => exact l_pap hE hC hG ht h
  | app as e => exact l_app hE hG.k h
  | proj => exact l_proj hE h

end

end LcnfGen
