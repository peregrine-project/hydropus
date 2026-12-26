import Middle.Inline.InlDefs
import Middle.Inline.KcSim
import Middle.LPure.Fuel

/-!
# Inlining: invariants and lemmas

* `DomB ρ B`: every variable bound in `ρ` is in `B`. The translation `inlC S ds B` is applied to
  code whose target environment satisfies `DomB ρ' B`; an inlined body's variables avoid `B`, so
  they are unbound in the target environment at the call (`InlSim.lean`).
* `JI S ds`: the invariant of a join point of the pass: the target body is the source body
  translated by `inlC S ds (ps ++ B)` with `DomB env' B` for the target environment `env'`.
  `VI`, `VIL`, `VIE`: the λpure passes' relation `LPure.V` with the same arguments of partial
  applications and this invariant.
* The variables of a flat body (`flatVars`) cover what it reads; `retToJmp` commutes with the
  selection of an alternative; the copies of the arguments bind the parameters as `bindParams`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline

open LcnfProof.Impure
open Middle.M4 (Prims progP ofOption_eq_ok)
open Middle.Known (argsMention find?_cons_eq find?_cons_ne argVals_cons_ne)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

/-! ## Domains -/

/-- Every variable bound in `ρ` is in `B`. -/
def DomB (ρ : IEnv) (B : List FVarId) : Prop := ∀ x v, ρ.find? x = some v → x ∈ B

theorem DomB.nil (B : List FVarId) : DomB [] B := fun _ _ h => by simp [IEnv.find?] at h

theorem DomB.cons {ρ : IEnv} {B : List FVarId} (h : DomB ρ B) (x : FVarId) (v : IVal) :
    DomB ((x, v) :: ρ) (x :: B) := by
  intro y w hy
  by_cases e : x = y
  · subst e; exact List.mem_cons_self
  · rw [find?_cons_ne e] at hy; exact List.mem_cons_of_mem _ (h y w hy)

theorem DomB.mono {ρ : IEnv} {B B' : List FVarId} (h : DomB ρ B) (hB : ∀ x ∈ B, x ∈ B') :
    DomB ρ B' := fun x v hx => hB x (h x v hx)

theorem find?_zip_mem : ∀ {ps : List FVarId} {vs : List IVal} {x : FVarId} {v : IVal},
    IEnv.find? (ps.zip vs).reverse x = some v → x ∈ ps
  | [], _, _, _, h => by simp [IEnv.find?] at h
  | _ :: _, [], _, _, h => by simp [IEnv.find?] at h
  | p :: ps, w :: vs, x, v, h => by
    simp only [List.zip_cons_cons, List.reverse_cons] at h
    rw [LPure.find?_append] at h
    cases e : IEnv.find? (ps.zip vs).reverse x with
    | some u => exact List.mem_cons_of_mem _ (find?_zip_mem e)
    | none =>
      rw [e] at h
      simp only [Option.none_or] at h
      by_cases e' : p = x
      · subst e'; exact List.mem_cons_self
      · rw [find?_cons_ne e'] at h; simp [IEnv.find?] at h

theorem DomB.bindParams {ρ : IEnv} {B : List FVarId} (h : DomB ρ B) (ps : List FVarId)
    (vs : List IVal) : DomB (LcnfProof.Impure.bindParams ρ ps vs) (ps ++ B) := by
  intro x v hx
  unfold LcnfProof.Impure.bindParams at hx
  rw [LPure.find?_append] at hx
  cases e : IEnv.find? (ps.zip vs).reverse x with
  | some u => exact List.mem_append_left _ (find?_zip_mem e)
  | none =>
    rw [e] at hx
    simp only [Option.none_or] at hx
    exact List.mem_append_right _ (h x v hx)

/-! ## The value relation -/

/-- The invariant of a join point of the inlining pass. -/
def JI (S : InlSel) (ds : Array (Decl .impure)) : LPure.JInv := fun G _ env' ps body body' =>
  (∀ x, ¬ G x) ∧ ∃ B, DomB env' B ∧ body' = inlC S ds (ps ++ B) body

abbrev VI (S : InlSel) (ds : Array (Decl .impure)) : IVal → IVal → Prop := LPure.V LPure.eqP (JI S ds)
abbrev VIL (S : InlSel) (ds : Array (Decl .impure)) : List IVal → List IVal → Prop :=
  LPure.VL LPure.eqP (JI S ds)
/-- Environments related on every variable. -/
abbrev VIE (S : InlSel) (ds : Array (Decl .impure)) (ρ ρ' : IEnv) : Prop :=
  LPure.EnvV LPure.eqP (JI S ds) LPure.noG ρ ρ'
/-- Environments related on the variables of `vs` (the others are ghosts). -/
abbrev VIG (S : InlSel) (ds : Array (Decl .impure)) (vs : List FVarId) (ρ ρ' : IEnv) : Prop :=
  LPure.EnvV LPure.eqP (JI S ds) (fun x => x ∉ vs) ρ ρ'

theorem VI.jp {S : InlSel} {ds : Array (Decl .impure)} {env env' : IEnv} {ps : List FVarId}
    {body : Code .impure} {B : List FVarId} (hE : VIE S ds env env') (hB : DomB env' B) :
    VI S ds (.jp env ps body) (.jp env' ps (inlC S ds (ps ++ B) body)) :=
  LPure.V.jp hE ⟨fun _ h => h, B, hB, rfl⟩

/-! ## Variables of flat bodies -/

theorem argsMention_of_notin {x : FVarId} {args : Array (Arg .impure)} (h : x ∉ argVars args) :
    argsMention x args = false := by
  unfold argsMention
  rw [List.any_eq_false]
  intro a ha
  cases a with
  | fvar y =>
    simp only [beq_iff_eq]
    intro e
    subst e
    exact h (List.mem_filterMap.mpr ⟨.fvar y, ha, rfl⟩)
  | erased => simp
  | type _ _ => simp

theorem flatVars_let {d : LetDecl .impure} {k : Code .impure} {vs : List FVarId}
    (h : flatVars (.let d k) = some vs) :
    ∃ vk, flatVars k = some vk ∧ vs = d.fvarId :: lvVars d.value ++ vk := by
  simp only [flatVars] at h
  cases e : flatVars k with
  | none => rw [e] at h; cases h
  | some vk => rw [e] at h; cases h; exact ⟨vk, rfl, rfl⟩

theorem flatVars_uset {x y : FVarId} {i : Nat} {k : Code .impure} {hp} {vs : List FVarId}
    (h : flatVars (.uset x i y k hp) = some vs) :
    ∃ vk, flatVars k = some vk ∧ vs = x :: y :: vk := by
  simp only [flatVars] at h
  cases e : flatVars k with
  | none => rw [e] at h; cases h
  | some vk => rw [e] at h; cases h; exact ⟨vk, rfl, rfl⟩

theorem flatVars_sset {x y : FVarId} {i off : Nat} {ty : Expr} {k : Code .impure} {hp}
    {vs : List FVarId} (h : flatVars (.sset x i off y ty k hp) = some vs) :
    ∃ vk, flatVars k = some vk ∧ vs = x :: y :: vk := by
  simp only [flatVars] at h
  cases e : flatVars k with
  | none => rw [e] at h; cases h
  | some vk => rw [e] at h; cases h; exact ⟨vk, rfl, rfl⟩

theorem flatVarsAl_ctorSel {t : Nat} : ∀ {l : List (Alt .impure)} {vs : List FVarId}
    {code : Code .impure}, flatVarsAl l = some vs → l.findSome? (ctorSel t) = some code →
    ∃ vc, flatVars code = some vc ∧ ∀ x ∈ vc, x ∈ vs
  | [], _, _, _, h => by cases h
  | a :: l, vs, code, hv, h => by
    simp only [flatVarsAl] at hv
    cases ea : flatVarsA a with
    | none => rw [ea] at hv; cases hv
    | some va =>
      cases el : flatVarsAl l with
      | none => rw [ea, el] at hv; cases hv
      | some vl =>
        rw [ea, el] at hv
        cases hv
        simp only [List.findSome?_cons] at h
        cases a with
        | alt n ps c hp => cases hp
        | ctorAlt i c hp =>
          simp only [ctorSel] at h
          by_cases e : (i.cidx == t) = true
          · simp only [e, ite_true] at h
            cases h
            exact ⟨va, ea, fun x hx => List.mem_append_left _ hx⟩
          · simp only [e] at h
            obtain ⟨vc, h1, h2⟩ := flatVarsAl_ctorSel el h
            exact ⟨vc, h1, fun x hx => List.mem_append_right _ (h2 x hx)⟩
        | default c =>
          simp only [ctorSel] at h
          obtain ⟨vc, h1, h2⟩ := flatVarsAl_ctorSel el h
          exact ⟨vc, h1, fun x hx => List.mem_append_right _ (h2 x hx)⟩

theorem flatVarsAl_defSel : ∀ {l : List (Alt .impure)} {vs : List FVarId}
    {code : Code .impure}, flatVarsAl l = some vs → l.findSome? defSel = some code →
    ∃ vc, flatVars code = some vc ∧ ∀ x ∈ vc, x ∈ vs
  | [], _, _, _, h => by cases h
  | a :: l, vs, code, hv, h => by
    simp only [flatVarsAl] at hv
    cases ea : flatVarsA a with
    | none => rw [ea] at hv; cases hv
    | some va =>
      cases el : flatVarsAl l with
      | none => rw [ea, el] at hv; cases hv
      | some vl =>
        rw [ea, el] at hv
        cases hv
        simp only [List.findSome?_cons] at h
        cases a with
        | alt n ps c hp => cases hp
        | ctorAlt i c hp =>
          simp only [defSel] at h
          obtain ⟨vc, h1, h2⟩ := flatVarsAl_defSel el h
          exact ⟨vc, h1, fun x hx => List.mem_append_right _ (h2 x hx)⟩
        | default c =>
          simp only [defSel, Option.some.injEq] at h
          subst h
          exact ⟨va, ea, fun x hx => List.mem_append_left _ hx⟩

theorem flatVarsAl_alt {l : List (Alt .impure)} {vs : List FVarId} {t : Nat} {code : Code .impure}
    (hv : flatVarsAl l = some vs) (h : altForTag l t = some code) :
    ∃ vc, flatVars code = some vc ∧ ∀ x ∈ vc, x ∈ vs := by
  rw [altForTag_eq] at h
  cases e : l.findSome? (ctorSel t) with
  | some c => rw [e] at h; cases h; exact flatVarsAl_ctorSel hv e
  | none => rw [e] at h; exact flatVarsAl_defSel hv h

/-! ## `retToJmp` and the alternatives -/

theorem findSome?_ctorSel_rtj (j : FVarId) (t : Nat) : ∀ l : List (Alt .impure),
    (retToJmpAl j l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (retToJmp j)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [retToJmpAl, retToJmpA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact findSome?_ctorSel_rtj j t l
    | default c =>
      simp only [retToJmpAl, retToJmpA, List.findSome?_cons, ctorSel]
      exact findSome?_ctorSel_rtj j t l

theorem findSome?_defSel_rtj (j : FVarId) : ∀ l : List (Alt .impure),
    (retToJmpAl j l).findSome? defSel = (l.findSome? defSel).map (retToJmp j)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [retToJmpAl, retToJmpA, List.findSome?_cons, defSel]
      exact findSome?_defSel_rtj j l
    | default c => simp only [retToJmpAl, retToJmpA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_rtj (j : FVarId) (l : List (Alt .impure)) (t : Nat) :
    altForTag (retToJmpAl j l) t = (altForTag l t).map (retToJmp j) := by
  rw [altForTag_eq, altForTag_eq, findSome?_ctorSel_rtj, findSome?_defSel_rtj]
  cases l.findSome? (ctorSel t) <;> rfl

/-! ## The translated program -/

variable {pr : Prims} {ds : Array (Decl .impure)}

theorem inlDecl_params (S : InlSel) (ds : Array (Decl .impure)) (d : Decl .impure) :
    (inlDecl S ds d).params = d.params := rfl

theorem decl?_inlDs (S : InlSel) (f : Name) :
    (progP pr (inlDs S ds)).decl? f = ((progP pr ds).decl? f).map (inlDecl S ds) := by
  simp only [progP, inlDs, Array.find?_map]
  congr 1

theorem arity?_inlDs (S : InlSel) (f : Name) :
    (progP pr (inlDs S ds)).arity? f = (progP pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_inlDs]
  cases (progP pr ds).decl? f <;> rfl

/-! ## Fuel -/

theorem evalLet_mono {P : IProg} {n m : Nat} {ρ : IEnv} {e : LetValue .impure} {r : IVal}
    (h : evalLet P n ρ e = .ok r) (hnm : n ≤ m) : evalLet P m ρ e = .ok r := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (LcnfProof.Impure.fuel_step P _).2.1 _ _ _ ih

/-! ## The copies of the arguments -/

/-- The copies bind the parameters to the values of the arguments, as `bindParams`, after one
level of fuel per parameter (a copy needs two levels). -/
theorem copies_eval {P : IProg} : ∀ (ps : List (Param .impure)) (as : List (Arg .impure))
    (τ : IEnv) (vs : List IVal) (c : Code .impure) (m : Nat),
    as.mapM (argVal τ) = .ok vs → ps.length = as.length →
    (∀ p ∈ ps, ∀ x ∈ argVars ⟨as⟩, x ≠ p.fvarId) →
    evalCode P (m + 2 + ps.length) τ (copies ps as c) =
      evalCode P (m + 2) (bindParams τ (ps.map (·.fvarId)) vs) c
  | [], [], τ, vs, c, m, h, _, _ => by
    cases h; simp [copies, bindParams]
  | [], _ :: _, _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, hl, _ => by simp at hl
  | p :: ps, a :: as, τ, vs, c, m, h, hl, hx => by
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
    have e1 : evalLet P (m + 1 + ps.length + 1) τ (argCopy a) = .ok v := by
      cases a with
      | fvar y =>
        simp only [argVal] at h1
        simp only [argCopy]
        show (do let vs ← argVals τ #[]; match τ.find? y with
          | some v => applyVal P (m + 1 + ps.length) v vs
          | none => .stuck) = _
        have := ofOption_eq_ok h1
        rw [this]
        show applyVal P (m + 1 + ps.length) v [] = _
        rw [show m + 1 + ps.length = (m + ps.length) + 1 by omega]
        rfl
      | erased => simp only [argVal] at h1; cases h1; simp only [argCopy, evalLet]
      | type _ _ => simp only [argVal] at h1; cases h1; simp only [argCopy, evalLet]
    have e : m + 2 + (p :: ps).length = (m + 1 + ps.length + 1) + 1 := by simp; omega
    rw [e]
    simp only [copies, evalCode]
    rw [e1]
    show evalCode P (m + 1 + ps.length + 1) ((p.fvarId, v) :: τ) (copies ps as c) = _
    rw [show m + 1 + ps.length + 1 = m + 2 + ps.length by omega]
    rw [copies_eval ps as _ ws c m h3' hl' hx']
    congr 1
    simp [bindParams]

end Middle.Inline
