import LcnfProof.Keq.TypedRun
import LcnfProof.Keq.SimData

/-!
# `Nat.succ` without the 63-bit bound

The program of `#erase_lcnf` (`progOfComps`) runs `Nat.succ` as the builtin of `natPrims63`, stuck
at `2 ^ 63`; the simulation's rules for `Nat.succ` need a successor that always returns
(`SuccOK`). `Prog.withSucc P` is `P` with the unbounded successor. A successful run of a program
is a run of every program with the same declarations and constructors whose builtins extend its
builtins (`PrimExt`, `ext_sound`), so a successful run of `progOfComps` (the typed run of the
check) is a run of `(progOfComps …).withSucc` with the same value, which the simulation in
`withSucc` then meets (`evalDecl_ext`).
-/

open Lean Lean.Compiler.LCNF Erasure.FromLCNF

namespace LcnfProof.Keq

open LcnfProof.Sim

/-- The unbounded successor on numbers. -/
def succInf : List Val → Option Val
  | [.nat a] => some (.nat (a + 1))
  | _ => none

/-- `P` with the unbounded successor as the builtin `Nat.succ`. -/
def _root_.LcnfProof.Prog.withSucc (P : Prog) : Prog :=
  { P with prim? := fun c => if c == ``Nat.succ then some (1, succInf) else P.prim? c }

/-- `Q` has the declarations and constructors of `P`, and extends its builtins: same arity, and
the same result wherever `P`'s builtin returns. -/
structure PrimExt (P Q : Prog) : Prop where
  decl : Q.decl? = P.decl?
  ctor : Q.ctor? = P.ctor?
  prim : ∀ c ar g, P.prim? c = some (ar, g) →
    ∃ g', Q.prim? c = some (ar, g') ∧ ∀ vs r, g vs = some r → g' vs = some r

/-- **A successful run is a run of every extension.** -/
theorem ext_sound {P Q : Prog} (h : PrimExt P Q) : ∀ n : Nat,
    (∀ ρ c v, evalCode P n ρ c = .ok v → evalCode Q n ρ c = .ok v) ∧
    (∀ ρ lv v, evalLet P n ρ lv = .ok v → evalLet Q n ρ lv = .ok v) ∧
    (∀ f vs v, applyVal P n f vs = .ok v → applyVal Q n f vs = .ok v)
  | 0 => ⟨fun _ _ _ h => by simp [evalCode] at h, fun _ _ _ h => by simp [evalLet] at h,
      fun _ _ _ h => by simp [applyVal] at h⟩
  | n + 1 => by
    obtain ⟨ihC, ihL, ihA⟩ := ext_sound h n
    have hD := h.decl
    have hK := h.ctor
    refine ⟨?_, ?_, ?_⟩
    · intro ρ c v hr
      cases c with
      | «let» d k =>
        simp only [evalCode] at hr ⊢
        obtain ⟨a, ha, hk⟩ := resBind_ok hr
        rw [resBind_ok_eq (ihL _ _ _ ha)]
        exact ihC _ _ _ hk
      | «fun» d k _ => simp only [evalCode] at hr ⊢; exact ihC _ _ _ hr
      | jp d k => simp only [evalCode] at hr ⊢; exact ihC _ _ _ hr
      | jmp j args =>
        simp only [evalCode] at hr ⊢
        obtain ⟨vs, hvs, h2⟩ := resBind_ok hr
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
        simp only [evalCode] at hr ⊢
        rw [hK]
        cases hd : ρ.find? cs.discr with
        | none => simp [hd] at hr
        | some w =>
          cases w with
          | ctor ctor args =>
            simp only [hd] at hr ⊢
            cases hA : altFor cs.alts.toList ctor with
            | none => simp [hA] at hr
            | some pc =>
              obtain ⟨ps, code⟩ := pc
              cases hC : P.ctor? ctor with
              | none => simp [hA, hC] at hr
              | some q =>
                obtain ⟨np, nf⟩ := q
                simp only [hA, hC] at hr ⊢
                by_cases hp : ps.isEmpty = true
                · simp only [hp, ite_true] at hr ⊢; exact ihC _ _ _ hr
                · simp only [hp, ite_false, Bool.false_eq_true] at hr ⊢; exact ihC _ _ _ hr
          | nat m =>
            cases m with
            | zero =>
              simp only [hd] at hr ⊢
              cases hA : altFor cs.alts.toList ``Nat.zero with
              | none => simp [hA] at hr
              | some pc => simp only [hA] at hr ⊢; exact ihC _ _ _ hr
            | succ m =>
              simp only [hd] at hr ⊢
              cases hA : altFor cs.alts.toList ``Nat.succ with
              | none => simp [hA] at hr
              | some pc => simp only [hA] at hr ⊢; exact ihC _ _ _ hr
          | erased =>
            simp only [hd] at hr ⊢
            cases hA : onlyAlt cs.alts.toList with
            | none => simp [hA] at hr
            | some pc => simp only [hA] at hr ⊢; exact ihC _ _ _ hr
          | _ => simp [hd] at hr
      | «return» x => simp only [evalCode] at hr ⊢; exact hr
      | _ => simp [evalCode] at hr
    · intro ρ lv v hr
      cases lv with
      | lit l => cases l <;> simp_all [evalLet]
      | erased => simpa [evalLet] using hr
      | proj s i x _ =>
        simp only [evalLet] at hr ⊢
        rw [hK]
        exact hr
      | const c us args _ =>
        simp only [evalLet] at hr ⊢
        obtain ⟨vs, hvs, h2⟩ := resBind_ok hr
        rw [resBind_ok_eq hvs, hK, hD]
        cases hC : P.ctor? c with
        | some q => simp only [hC] at h2 ⊢; exact h2
        | none =>
          simp only [hC] at h2 ⊢
          cases hDc : P.decl? c with
          | none => simp only [hDc] at h2 ⊢; exact ihA _ _ _ h2
          | some d =>
            simp only [hDc] at h2 ⊢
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
        simp only [evalLet] at hr ⊢
        obtain ⟨vs, hvs, h2⟩ := resBind_ok hr
        rw [resBind_ok_eq hvs]
        cases hf : ρ.find? f with
        | none => simp [hf] at h2
        | some w => simp only [hf] at h2 ⊢; exact ihA _ _ _ h2
      | _ => simp [evalLet] at hr
    · intro f vs v hr
      cases vs with
      | nil => cases f <;> simpa [applyVal] using hr
      | cons a as =>
        cases f with
        | erased => simpa [applyVal] using hr
        | clo ρ ps body =>
          simp only [applyVal] at hr ⊢
          by_cases hl : (a :: as).length < ps.length
          · simp only [hl, ite_true] at hr ⊢; exact hr
          · simp only [hl, ite_false] at hr ⊢
            obtain ⟨r, hr', h3⟩ := resBind_ok hr
            rw [resBind_ok_eq (ihC _ _ _ hr')]
            exact ihA _ _ _ h3
        | fn c us =>
          simp only [applyVal] at hr ⊢
          rw [hD]
          cases hDc : P.decl? c with
          | some d =>
            simp only [hDc] at hr ⊢
            cases hv : d.value with
            | extern _ => simp [hv] at hr
            | code body =>
              simp only [hv] at hr ⊢
              by_cases hl : (us ++ a :: as).length < d.params.size
              · simp only [hl, ite_true] at hr ⊢; exact hr
              · simp only [hl, ite_false] at hr ⊢
                obtain ⟨r, hr', h3⟩ := resBind_ok hr
                rw [resBind_ok_eq (ihC _ _ _ hr')]
                exact ihA _ _ _ h3
          | none =>
            simp only [hDc] at hr ⊢
            cases hp : P.prim? c with
            | none => simp [hp] at hr
            | some q =>
              obtain ⟨ar, g⟩ := q
              obtain ⟨g', hq, hg⟩ := h.prim c ar g hp
              simp only [hp] at hr
              rw [hq]
              by_cases hl : (us ++ a :: as).length < ar
              · simp only [hl, ite_true] at hr ⊢; exact hr
              · simp only [hl, ite_false] at hr ⊢
                obtain ⟨r, hr', h3⟩ := resBind_ok hr
                cases hgr : g ((us ++ a :: as).take ar) with
                | none => rw [hgr] at hr'; cases hr'
                | some r' =>
                  rw [hgr] at hr'
                  cases hr'
                  have := hg _ _ hgr
                  rw [resBind_ok_eq (show Res.ofOption (g' ((us ++ a :: as).take ar)) = .ok r by
                    rw [this]; rfl)]
                  exact ihA _ _ _ h3
        | _ => simp [applyVal] at hr

/-- A successful run of a declaration is a run in every extension. -/
theorem evalDecl_ext {P Q : Prog} (h : PrimExt P Q) {fuel : Nat} {f : Name} {v : Val}
    (hr : evalDecl P fuel f = .ok v) : evalDecl Q fuel f = .ok v := by
  unfold evalDecl at hr ⊢
  rw [h.decl]
  cases hDc : P.decl? f with
  | none => simp [hDc] at hr
  | some d =>
    simp only [hDc] at hr ⊢
    cases hv : d.value with
    | extern _ => simp [hv] at hr
    | code body =>
      simp only [hv] at hr ⊢
      by_cases hp : d.params.isEmpty = true
      · simp only [hp, ite_true] at hr ⊢; exact (ext_sound h fuel).1 _ _ _ hr
      · simp only [hp, ite_false, Bool.false_eq_true] at hr ⊢; exact hr

/-- The successor of `natPrims63` is the unbounded one where it returns. -/
theorem withSucc_ext (F : Name → Option ConstantInfo) (comps : List Component) :
    PrimExt (progOfComps F comps) (progOfComps F comps).withSucc where
  decl := rfl
  ctor := rfl
  prim c ar g hc := by
    by_cases hs : (c == ``Nat.succ) = true
    · have hs' : c = ``Nat.succ := by simpa using hs
      subst hs'
      have hc' : natPrims63 ``Nat.succ = some (ar, g) := hc
      simp only [natPrims63, beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      refine ⟨succInf, by simp [LcnfProof.Prog.withSucc], ?_⟩
      intro vs r hr
      match vs, hr with
      | [.nat a], hr =>
        simp only at hr
        split at hr
        · cases hr; rfl
        · cases hr
    · refine ⟨g, ?_, fun _ _ h => h⟩
      simp only [Prog.withSucc, hs, Bool.false_eq_true, ite_false]
      exact hc

/-- The successor of `withSucc` always returns, when `Nat.succ` is neither a constructor nor a
declaration of the program. -/
theorem withSucc_succOK {P : Prog} (hc : P.ctor? ``Nat.succ = none)
    (hd : P.decl? ``Nat.succ = none) : SuccOK P.withSucc := by
  intro n
  refine ⟨2, ?_⟩
  simp [constApp, Prog.withSucc, hc, hd, applyVal, succInf, Res.ofOption, bind, Res.bind]

/-- The successor of `withSucc` returns only successors of numbers. -/
theorem withSucc_psucc {P : Prog} (hc : P.ctor? ``Nat.succ = none)
    (hd : P.decl? ``Nat.succ = none) :
    ∀ w0 k w, constApp P.withSucc k ``Nat.succ [w0] = .ok w →
      ∃ n, w0 = .nat n ∧ w = .nat (n + 1) := by
  intro w0 k w h
  have hc' : P.withSucc.ctor? ``Nat.succ = none := hc
  have hd' : P.withSucc.decl? ``Nat.succ = none := hd
  simp only [constApp, hc', hd'] at h
  cases k with
  | zero => simp [applyVal] at h
  | succ k =>
    simp only [applyVal, hd', List.nil_append] at h
    simp only [Prog.withSucc, beq_self_eq_true, ite_true] at h
    cases w0 with
    | nat a =>
      obtain ⟨r, hr, h2⟩ := resBind_ok h
      simp only [succInf, Res.ofOption] at hr
      cases hr
      cases k with
      | zero => simp [applyVal] at h2
      | succ k => cases h2; exact ⟨a, rfl, rfl⟩
    | _ => simp [succInf, Res.ofOption, bind, Res.bind] at h

end LcnfProof.Keq
