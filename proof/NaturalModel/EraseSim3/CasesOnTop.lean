import NaturalModel.EraseSim3.CasesOnEval
import NaturalModel.EraseSim3.CaseFix

/-!
# A left `case` against the erased `casesOn` spine

`cr_casesOnFix` composes `cr_casesOnSpine` (the right λ-telescope and the closed head),
`cr_casesRec` (left `case` against the right fixpoint of a `case`) and `cr_wrapMinor` (the
wrapped minor discards the induction hypotheses): the pipeline's erasure
`case maj' brs` of the spine is related to the erased `casesOn` value applied to the erased arguments, given
the relation of the majors at every index, the typed condition that no left value of the major
is `□`, the shape of the fixpoint's branches (fields in order, then induction
hypotheses) and the relation of each left branch, at related fields, to the value of the right
alternative applied to them.
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem vrels_right {k : Nat} {xs ys : List LBTerm} (h : VRels fl lenv k xs ys) :
    ∀ y ∈ ys, closedn 0 y = true ∧ LBEval fl lenv y y := by
  induction h with
  | nil => intro y hy; cases hy
  | cons hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hx.2.1, hx.2.2.2.1⟩
    · exact ih y hy

theorem forall₂_vals_eq {as bs : List LBTerm} (ha : ∀ e ∈ as, LBEval fl lenv e e)
    (hab : List.Forall₂ (fun a v => LBEval fl lenv a v) as bs) : bs = as := by
  induction hab with
  | nil => rfl
  | cons hx _ ih =>
    rw [ih (fun e he => ha e (List.mem_cons_of_mem _ he)),
      Test.LBEval.deterministic hx (ha _ List.mem_cons_self)]

theorem brArg_substl_closed {B : Nat} {σ : List LBTerm} {t : LBTerm} (hσ : ∀ u ∈ σ, closedn 0 u = true)
    (hl : B + 2 ≤ σ.length) (ht : BrArg B t) : closedn 0 (substl σ t) = true := by
  cases ht with
  | box => rw [substl_closed _ _ rfl]; rfl
  | field p hp =>
    rw [substl_bvar σ _ hσ (by omega)]
    exact hσ _ (List.getElem_mem _)
  | ih p hp =>
    rw [substl_app, substl_bvar σ _ hσ (by omega), substl_bvar σ _ hσ (by omega)]
    simp only [closedn, Bool.and_eq_true]
    exact ⟨hσ _ (List.getElem_mem _), hσ _ (List.getElem_mem _)⟩

/-- **A left `case` against the erased `casesOn` spine** (λ□ level). -/
theorem cr_casesOnFix (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {j : Nat} {ind : InductiveId} {pars : Nat} {nm na : BinderName}
    {brsL brsF : List (List BinderName × LBTerm)} {maj' : LBTerm} {p n D : Nat}
    {Ls nfs : Nat → Nat} {args : List LBTerm}
    (hn : 0 < n) (hnf : ∀ i, nfs i ≤ Ls i) (hD : D = p + 2 + n)
    (hlen : args.length = D) (hca : ∀ a ∈ args, closedn 0 a = true)
    (hF : closedn n (caseFix nm na ind pars brsF) = true)
    (hmaj : ∀ k, CR fl lenv k maj' (args.getD (p + 1) .box))
    (hnb : ∀ v, LBEval fl lenv maj' v → v ≠ .box)
    (hlb : brsL.length = brsF.length)
    (hshape : ∀ c nsF bF, brsF[c]? = some (nsF, bF) → c < n ∧ ∃ rest,
      bF = mkApps (.bvar (nsF.length + 2 + (n - 1 - c)))
        (((List.range nsF.length).map fun q => LBTerm.bvar (nsF.length - 1 - q)) ++ rest) ∧
      (∀ t ∈ rest, BrArg nsF.length t) ∧ Ls c = nsF.length + rest.length ∧ nfs c = nsF.length)
    (halt : ∀ c nsL bL nsF bF, brsL[c]? = some (nsL, bL) → brsF[c]? = some (nsF, bF) →
      nsL.length = nsF.length ∧ ∀ altV, LBEval fl lenv (args.getD (p + 2 + c) .box) altV →
        ∀ j', j' ≤ j → ∀ xs ys, VRels fl lenv j' xs ys → xs.length = nsF.length →
          CR fl lenv j' (substl xs.reverse bL) (mkApps altV ys)) :
    CR fl lenv j (.case (ind, pars) maj' brsL)
      (mkApps (lams D (mkApps (lams n (caseFix nm na ind pars brsF))
        (List.ofFn (fun i : Fin n => wrapMinor (Ls i) (nfs i) (.bvar (Ls i + (n - 1 - i)))) ++
          [.bvar n]))) args) := by
  refine cr_casesOnSpine hcl hfl hn hnf hD hlen hca hF ?_
  intro vs hvs
  have hvl : vs.length = args.length := hvs.length_eq.symm
  have hvc : ∀ t ∈ vs, closedn 0 t = true := forall₂_eval_closed hcl hfl hvs hca
  have hget : ∀ q, q < vs.length → vs.getD q .box ∈ vs := by
    intro q hq
    rw [← List.getElem_eq_getD (h := hq) .box]; exact List.getElem_mem hq
  have hevq : ∀ q, q < args.length → LBEval fl lenv (args.getD q .box) (vs.getD q .box) := by
    intro q hq
    obtain ⟨b, hb, hr⟩ := f2_get hvs (getElem?_getD .box hq)
    rw [getElem?_getD .box (by omega)] at hb
    cases hb
    exact hr
  have hwsl : (List.ofFn fun i : Fin n => wrapMinor (Ls i) (nfs i) (vs.getD (p + 2 + i) .box)).length = n :=
    List.length_ofFn
  have hwc : ∀ w ∈ (List.ofFn fun i : Fin n => wrapMinor (Ls i) (nfs i)
      (vs.getD (p + 2 + i) .box)).reverse, closedn 0 w = true := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hw)
    exact closedn_wrapMinor (hnf i) (hvc _ (hget _ (by omega)))
  refine cr_casesRec hcl hfl hwc (by rw [List.length_reverse, hwsl]; exact hF)
    (hvc _ (hget _ (by omega))) (cr_of_eval hfl hmaj (hevq (p + 1) (by omega)) j) hnb hlb ?_
  intro c nsL bL nsF bF hL hR
  obtain ⟨hlen', H⟩ := halt c nsL bL nsF bF hL hR
  refine ⟨hlen', ?_⟩
  intro j' hj' xs ys fm w hfm hw hxy hxl
  obtain ⟨hc, rest, hbF, hrest, hLs, hnfs⟩ := hshape c nsF bF hR
  subst hbF
  have hyl : ys.length = nsF.length := by rw [← hxy.length_eq, hxl]
  have hyv := vrels_right hxy
  have hσc : ∀ u ∈ ys.reverse ++ w :: fm :: (List.ofFn fun i : Fin n => wrapMinor (Ls i) (nfs i)
      (vs.getD (p + 2 + i) .box)).reverse, closedn 0 u = true := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact (hyv u (List.mem_reverse.mp hu)).1
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact hw
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact hfm
        · exact hwc u hu
  have hσl : (ys.reverse ++ w :: fm :: (List.ofFn fun i : Fin n => wrapMinor (Ls i) (nfs i)
      (vs.getD (p + 2 + i) .box)).reverse).length = nsF.length + 2 + n := by
    simp [hyl]; omega
  rw [EraseSim2.substl_mkApps, List.map_append, List.map_map]
  have hhead : substl (ys.reverse ++ w :: fm :: (List.ofFn fun i : Fin n => wrapMinor (Ls i) (nfs i)
      (vs.getD (p + 2 + i) .box)).reverse) (.bvar (nsF.length + 2 + (n - 1 - c))) =
      wrapMinor (Ls c) (nfs c) (vs.getD (p + 2 + c) .box) := by
    refine substl_bvar_of hσc ?_
    rw [show nsF.length + 2 + (n - 1 - c) = nsF.length + (n - 1 - c + 1 + 1) by omega, idx_minor hyl]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_reverse (by rw [hwsl]; omega), List.getElem?_ofFn]
    simp only [hwsl, show n - 1 - (n - 1 - c) = c by omega, hc, dite_true]
  have hfields : (List.range nsF.length).map ((substl (ys.reverse ++ w :: fm ::
      (List.ofFn fun i : Fin n => wrapMinor (Ls i) (nfs i) (vs.getD (p + 2 + i) .box)).reverse)) ∘
      fun q => LBTerm.bvar (nsF.length - 1 - q)) = ys := by
    apply List.ext_getElem (by simp [hyl])
    intro q h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    simp only [List.length_map, List.length_range] at h1
    refine substl_bvar_of hσc ?_
    rw [idx_field hyl h1]
    exact List.getElem?_eq_getElem h2
  rw [hhead, hfields]
  have hevA := hevq (p + 2 + c) (by omega)
  have hrc : ∀ t ∈ rest.map (substl (ys.reverse ++ w :: fm :: (List.ofFn fun i : Fin n =>
      wrapMinor (Ls i) (nfs i) (vs.getD (p + 2 + i) .box)).reverse)), closedn 0 t = true := by
    intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact brArg_substl_closed hσc (by rw [hσl]; omega) (hrest t' ht')
  by_cases h0 : ys ++ rest.map (substl (ys.reverse ++ w :: fm :: (List.ofFn fun i : Fin n =>
      wrapMinor (Ls i) (nfs i) (vs.getD (p + 2 + i) .box)).reverse)) = []
  · have hy0 : ys = [] := (List.append_eq_nil_iff.mp h0).1
    have hrl : rest = [] := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp h0).2
    have hB0 : nsF.length = 0 := by rw [← hyl, hy0]; rfl
    rw [h0]
    have hL0 : Ls c = 0 := by rw [hLs, hB0, hrl]; rfl
    have hn0 : nfs c = 0 := by rw [hnfs, hB0]
    rw [hL0, hn0]
    have := H _ hevA j' hj' xs ys hxy hxl
    rw [hy0] at this
    simpa [wrapMinor, lams, mkApps] using this
  · have hlenA : (ys ++ rest.map (substl (ys.reverse ++ w :: fm :: (List.ofFn fun i : Fin n =>
        wrapMinor (Ls i) (nfs i) (vs.getD (p + 2 + i) .box)).reverse))).length = Ls c := by
      simp [hyl, hLs]
    rw [← hlenA]
    refine cr_wrapMinor hcl hfl (hvc _ (hget _ (by omega))) ?_ h0 (by rw [hlenA]; exact hnf c) ?_
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (hyv x hx).1
      · exact hrc x hx
    · intro vs' hvs'
      have ht := List.forall₂_take (nfs c) hvs'
      rw [hnfs, ← hyl, List.take_left'] at ht
      · rw [hnfs, ← hyl, forall₂_vals_eq (fun e he => (hyv e he).2) ht]
        exact H _ hevA j' hj' xs ys hxy hxl
      · rfl

end NaturalModel.EraseSim3
