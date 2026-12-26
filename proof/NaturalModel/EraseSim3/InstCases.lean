import NaturalModel.EraseSim3.CasesRec
import NaturalModel.EraseSim3.InstNat

/-!
# A `casesOn` instance (λ□ level)

    pred n := Nat.casesOn n Nat.zero (fun m => m)

The pipeline erases the `casesOn` to λ□'s `case` (`predL`); Lean's `Nat.casesOn` is
`Nat.rec` with the minors `fun _ => zero`-style wrappers that discard the induction hypotheses, so
under the recursor encoding the right side is `Nat.rec`'s fixpoint with the wrapped minors
(`predR`), which computes the induction hypothesis (call by value) and discards it. `pred_sim`:
the two are related at every numeral and every index (`cr_casesRec`, `cr_wrapMinor`).
-/

namespace NaturalModel.EraseSim3.InstCases

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
open NaturalModel.EraseSim3 NaturalModel.EraseSim3.InstNat

variable (iid : InductiveId) {fl : WcbvFlags} {lenv : GlobalDeclarations}

def predL (maj : LBTerm) : LBTerm :=
  .case (iid, 0) maj ([(List.nil, .construct iid 0 List.nil), ([.named "m"], .bvar 0)])

/-- The wrapped minors, innermost (the minor of `succ`) first. -/
def predWs : List LBTerm :=
  [wrapMinor 2 1 (.lambda .anon (.bvar 0)), wrapMinor 0 0 (.construct iid 0 List.nil)]

def predR (maj : LBTerm) : LBTerm := .app (substl (predWs iid) (natFix iid)) maj

theorem natFix_eq : natFix iid = caseFix (Erasure.fixDefName (Lean.mkRecName `Nat))
    (Erasure.binderNameOf `t) iid 0
    ([(List.nil, .bvar 3), ([Erasure.binderNameOf `n],
      mkApps (.bvar 3) ([.bvar 0, .app (.bvar 2) (.bvar 0)]))]) := rfl

theorem pred_sim (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {maj : LBTerm} (hm : IsNat iid maj) : ∀ k, CR fl lenv k (predL iid maj) (predR iid maj) := by
  intro k
  unfold predR
  rw [natFix_eq]
  refine cr_casesRec hcl hfl (by intro w hw; simp [predWs] at hw; rcases hw with rfl | rfl <;> rfl)
    (by rw [← natFix_eq]; exact natFix_closed iid) (isNat_closed iid hm)
    (cr_of_or_snil (or_refl_closed hcl hfl (isNat_errel iid hm) (isNat_closed iid hm)))
    (fun v hv => by rw [isNat_stable iid hfl hm hv]; exact isNat_ne_box iid hm) rfl ?_
  intro c nsL bL nsF bF hL hF
  match c, hL, hF with
  | 0, hL, hF =>
    simp at hL hF
    obtain ⟨rfl, rfl⟩ := hL
    obtain ⟨rfl, rfl⟩ := hF
    refine ⟨rfl, fun j' _ xs ys fm w hfm hw hxy hxl => ?_⟩
    have hx : xs = List.nil := List.eq_nil_of_length_eq_zero hxl
    have hy : ys = List.nil := List.eq_nil_of_length_eq_zero (by rw [← hxy.length_eq, hx]; rfl)
    subst hx hy
    simp [substl, csubst, predWs, wrapMinor, lams, mkApps]
    exact cr_of_or_snil (or_ctor _ _)
  | 1, hL, hF =>
    simp at hL hF
    obtain ⟨rfl, rfl⟩ := hL
    obtain ⟨rfl, rfl⟩ := hF
    refine ⟨rfl, fun j' _ xs ys fm w hfm hw hxy hxl => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, xs = [x] := match xs, hxl with | [x], _ => ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y, ys = [y] := match ys, hxy.length_eq with | [y], _ => ⟨y, rfl⟩
    obtain ⟨⟨hcx, hcy, hx, hy, hrel⟩, -⟩ := List.forall₂_cons.mp hxy
    have hσ : ∀ t ∈ [y].reverse ++ w :: fm :: predWs iid, closedn 0 t = true := by
      intro t ht; simp [predWs] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [hcy, hw, hfm, rfl, rfl]
    have eL : substl [x].reverse (.bvar 0) = x := by simp [substl, csubst]
    have eR : substl ([y].reverse ++ w :: fm :: predWs iid)
        (mkApps (.bvar 3) ([.bvar 0, .app (.bvar 2) (.bvar 0)])) =
        mkApps (wrapMinor 2 1 (.lambda .anon (.bvar 0))) ([y, .app fm y]) := by
      rw [EraseSim2.substl_mkApps, substl_bvar_of (t := wrapMinor 2 1 (.lambda .anon (.bvar 0))) hσ rfl]
      simp only [List.map_cons, List.map_nil, substl_app]
      rw [substl_bvar_of (t := y) hσ rfl, substl_bvar_of (t := fm) hσ rfl]
    rw [eL, eR]
    show CR fl lenv j' x (mkApps (wrapMinor ([y, .app fm y]).length 1 (.lambda .anon (.bvar 0)))
      ([y, .app fm y]))
    refine cr_wrapMinor (as := [y, .app fm y]) (nf := 1) (a := .lambda .anon (.bvar 0)) hcl hfl rfl ?_
      (List.cons_ne_nil _ _) (by simp) ?_
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hcy
      · rw [List.mem_singleton.mp ht]; simp [closedn, hfm, hcy]
    intro vs hvs
    obtain ⟨y', vs', rfl, hy', -⟩ : ∃ y' vs', vs = y' :: vs' ∧ LBEval fl lenv y y' ∧ True := by
      cases hvs with | cons h₁ _ => exact ⟨_, _, rfl, h₁, trivial⟩
    obtain rfl := Test.LBEval.deterministic hy' hy
    intro i hi r hr
    simp only [List.take_succ_cons, List.take_zero, mkApps] at hr
    obtain ⟨n, hn, h⟩ := lbevalN_beta_inv hy hr
    simp only [csubst] at h
    have e := Test.LBEval.deterministic h.toEval hy
    subst e
    exact ⟨x, hx, vrel_mono hrel (by omega)⟩
  | c + 2, hL, _ => simp at hL

end NaturalModel.EraseSim3.InstCases
