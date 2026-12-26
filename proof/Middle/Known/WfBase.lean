import Pipeline.Spec.Statements

/-!
# Preservation of `WfPure` by the known-call pass: the alternatives and the programs

Helpers for `Middle.Known.Wf`: the translations `knownC` and `wrapC` (`E2E.NatW`) map the
alternatives of a `cases` one by one (`knownAs_eq_map`, `wrapAs_eq_map`), and the program of the
translated declarations has the declarations of the source with the same names, parameters and
types (`PgRel`), so the signatures read by the check (`sigB`, `fsigB`, `objSigB`) agree.

Counterpart: none (CertiRocq's λANF invariants are not checks of a code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW

namespace Middle.Known.Wf

/-! ## Alternatives -/

theorem knownAl_eq_map (ar : Name → Option Nat) (K : KEnv) :
    ∀ l : List (Alt .impure), knownAl ar K l = l.map (knownA ar K)
  | [] => by simp [knownAl]
  | a :: l => by simp [knownAl, knownAl_eq_map ar K l]

theorem knownAs_eq_map (ar : Name → Option Nat) (K : KEnv) (alts : Array (Alt .impure)) :
    knownAs ar K alts = alts.map (knownA ar K) := by
  rcases alts with ⟨l⟩
  simp [knownAs, knownAl_eq_map]

theorem wrapAl_eq_map : ∀ l : List (Alt .impure), wrapAl l = l.map wrapA
  | [] => by simp [wrapAl]
  | a :: l => by simp [wrapAl, wrapAl_eq_map l]

theorem wrapAs_eq_map (alts : Array (Alt .impure)) : wrapAs alts = alts.map wrapA := by
  rcases alts with ⟨l⟩
  simp [wrapAs, wrapAl_eq_map]

theorem getCode_knownA (ar : Name → Option Nat) (K : KEnv) (a : Alt .impure) :
    (knownA ar K a).getCode = knownC ar K a.getCode := by
  cases a <;> rfl

theorem getCode_wrapA (a : Alt .impure) : (wrapA a).getCode = wrapC a.getCode := by
  cases a <;> rfl

theorem ctorTag_knownA (ar : Name → Option Nat) (K : KEnv) (a : Alt .impure) :
    ctorTag? (knownA ar K a) = ctorTag? a := by
  cases a <;> rfl

theorem ctorTag_wrapA (a : Alt .impure) : ctorTag? (wrapA a) = ctorTag? a := by
  cases a <;> rfl

theorem finRange_all_iff {n : Nat} {p : Fin n → Bool} :
    (List.finRange n).all p = true ↔ ∀ j, p j = true := by
  simp [List.all_eq_true, List.mem_finRange]

theorem tagsBelow_map {f : Alt .impure → Alt .impure} (hf : ∀ a, ctorTag? (f a) = ctorTag? a)
    (alts : Array (Alt .impure)) (n : Nat) : tagsBelow (alts.map f) n = tagsBelow alts n := by
  simp [tagsBelow, hf]

theorem tagsB_map {f : Alt .impure → Alt .impure} (hf : ∀ a, ctorTag? (f a) = ctorTag? a)
    (alts : Array (Alt .impure)) (w : Nat) : tagsB (alts.map f) w = tagsB alts w := by
  simp [tagsB, hf]

/-- The check of every alternative, as a statement over the indices. -/
theorem all_alts_map {f : Alt .impure → Alt .impure} {g h : Code .impure → Bool}
    (alts : Array (Alt .impure))
    (hgh : ∀ j (hj : j < alts.size), g alts[j].getCode = true → h (f alts[j]).getCode = true)
    (hg : (List.finRange alts.size).all (fun j => g alts[j].getCode) = true) :
    (List.finRange (alts.map f).size).all (fun j => h (alts.map f)[j].getCode) = true := by
  rw [finRange_all_iff] at hg ⊢
  intro j
  have hj : j.1 < alts.size := by have := j.2; simpa using this
  have := hgh j.1 hj (hg ⟨j.1, hj⟩)
  simpa using this

/-! ## Programs with the same signatures -/

/-- Two programs whose declarations agree on name, parameters, type and the kind of their value
(code or `extern`), with the same builtins. -/
structure PgRel (Pg Pg' : IProg) : Prop where
  none_iff : ∀ f, Pg.decl? f = none ↔ Pg'.decl? f = none
  dsome : ∀ f d, Pg.decl? f = some d → ∃ d', Pg'.decl? f = some d' ∧ d'.params = d.params ∧
    d'.type = d.type ∧ ((∃ b, d.value = .code b) ↔ (∃ b, d'.value = .code b))

theorem PgRel.some' {Pg Pg' : IProg} (h : PgRel Pg Pg') {f : Name} {d' : Decl .impure}
    (hd : Pg'.decl? f = some d') : ∃ d, Pg.decl? f = some d ∧ d'.params = d.params ∧
      d'.type = d.type ∧ ((∃ b, d.value = .code b) ↔ (∃ b, d'.value = .code b)) := by
  cases e : Pg.decl? f with
  | none => rw [(h.none_iff f).mp e] at hd; cases hd
  | some d =>
    obtain ⟨d'', h1, h2⟩ := h.dsome f d e
    rw [hd] at h1; cases h1
    exact ⟨d, rfl, h2⟩

theorem value_code_iff (v : DeclValue .impure) : (∃ b, v = .code b) ↔ (match v with
    | .code _ => true | .extern _ => false) = true := by
  cases v <;> simp

/-- `sigB` of related programs: the same parameter and result representations. -/
theorem sigB_rel {Pg Pg' : IProg} (h : PgRel Pg Pg') (f : Name) :
    (sigB Pg' f).map (fun x => (x.1.params.size, x.2)) =
      (sigB Pg f).map (fun x => (x.1.params.size, x.2)) := by
  unfold sigB
  cases e : Pg.decl? f with
  | none => rw [(h.none_iff f).mp e]
  | some d =>
    obtain ⟨d', e', hp, ht, hv⟩ := h.dsome f d e
    rw [e']
    simp only
    rw [value_code_iff, value_code_iff] at hv
    rw [hp, ht]
    cases hd : d.value with
    | code b =>
      rw [hd] at hv
      cases hd' : d'.value with
      | code b' => simp only; split <;> simp [hp]
      | extern x => rw [hd'] at hv; simp at hv
    | extern x =>
      rw [hd] at hv
      cases hd' : d'.value with
      | code b' => rw [hd'] at hv; simp at hv
      | extern x' => rfl

theorem sigB_rel_some {Pg Pg' : IProg} (h : PgRel Pg Pg') {f : Name} {dd : Decl .impure}
    {ps : List RTy} {rt : RTy} (hs : sigB Pg f = some (dd, ps, rt)) :
    ∃ dd', sigB Pg' f = some (dd', ps, rt) ∧ dd'.params.size = dd.params.size := by
  have := sigB_rel h f
  rw [hs] at this
  cases e : sigB Pg' f with
  | none => rw [e] at this; cases this
  | some x =>
    rw [e] at this
    obtain ⟨dd', ps', rt'⟩ := x
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨h1, rfl, rfl⟩ := this
    exact ⟨dd', rfl, h1⟩

theorem sigB_rel_none {Pg Pg' : IProg} (h : PgRel Pg Pg') {f : Name} (hs : sigB Pg f = none) :
    sigB Pg' f = none := by
  have := sigB_rel h f
  rw [hs] at this
  cases e : sigB Pg' f with
  | none => rfl
  | some x => rw [e] at this; cases this

theorem fapB_rel {Pg Pg' : IProg} (h : PgRel Pg Pg') (Γ : Ctx) (d : LetDecl .impure) (f : Name)
    (args : Array (Arg .impure)) : fapB Pg' Γ d f args = fapB Pg Γ d f args := by
  unfold fapB fsigB
  cases hs : sigB Pg f with
  | some x =>
    obtain ⟨dd, ps, rt⟩ := x
    obtain ⟨dd', hs', -⟩ := sigB_rel_some h hs
    rw [hs']
  | none =>
    rw [sigB_rel_none h hs]
    have hn : (Pg'.decl? f).isNone = (Pg.decl? f).isNone := by
      cases e : Pg.decl? f with
      | none => rw [(h.none_iff f).mp e]
      | some d =>
        cases e' : Pg'.decl? f with
        | none => rw [← (h.none_iff f)] at e'; rw [e] at e'; cases e'
        | some d' => rfl
    rw [hn]

theorem objSigB_rel {Pg Pg' : IProg} (h : PgRel Pg Pg') (f : Name) :
    (objSigB Pg' f).map (·.params.size) = (objSigB Pg f).map (·.params.size) := by
  unfold objSigB
  cases hs : sigB Pg f with
  | some x =>
    obtain ⟨dd, ps, rt⟩ := x
    obtain ⟨dd', hs', hsz⟩ := sigB_rel_some h hs
    rw [hs']
    simp only
    split <;> simp [hsz]
  | none => rw [sigB_rel_none h hs]

end Middle.Known.Wf
