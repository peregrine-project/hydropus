import NaturalModel.EraseSim3.RecEnc
import EraseProof.Bridge.CasesWhred

/-!
# Recursor spines with let-bound minors

`orelD_recLet`: for a saturated recursor spine without indices and without extra arguments, of
a block with one sort whose constructors' Metalean field orders are the identity (`wrapCase` is
then the identity), the erasure `visitRec` emits is related by `ORelD` to `erG` (under `recEnc`) of
every translation of the spine, given the induction hypotheses of the minors and of the major
premise (in the form of the term lemma's motive), the encoding condition `Fr η s = F` for the
pipeline's fixpoint `F`, the typed condition `P` on the left majors and `FixRel` (from
`fixRel_recFix`).
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

theorem flatten_ofFn_one {α : Type} : ∀ {n : Nat} (f : Fin n → List α) (h : n = 1),
    (List.ofFn f).flatten = f ⟨0, by omega⟩ := by
  intro n f h; subst h; simp

theorem encodeSigma_zero : ∀ {n : Nat} (f : Fin n → Nat) (t : Fin n) (c : Fin (f t)), t.val = 0 →
    (Fin.encodeSigma f ⟨t, c⟩).val = c.val := by
  intro n f t c h
  obtain ⟨tv, ht⟩ := t
  simp only at h
  subst h
  cases n with
  | zero => omega
  | succ n => rfl

theorem sum_one : ∀ {n : Nat} (f : Fin n → Nat) (h : n = 1), Fin.sum f = f ⟨0, by omega⟩ := by
  intro n f h; subst h; rfl

theorem args_idx_minor {α : Type} (ps ms mins : List α) (maj : α) (i : Nat) (hi : i < mins.length) :
    (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil)[ps.length + ms.length + i]? = mins[i]? := by
  rw [List.append_nil, List.append_nil,
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by simp only [List.length_append]; omega)]
  congr 1; simp only [List.length_append]; omega

theorem args_idx_major {α : Type} (ps ms mins : List α) (maj : α) :
    (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil)[ps.length + ms.length + mins.length]? =
      some maj := by
  rw [List.append_nil, List.append_nil,
    List.getElem?_append_right (by simp only [List.length_append]; omega)]
  simp only [List.length_append, Nat.add_assoc, Nat.sub_self]
  rfl

variable {ζ : Metalean.Sigs} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **A recursor spine with let-bound minors** (one sort, no indices, no extra arguments, identity field orders). -/
theorem orelD_recLet (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {ps ms mins : List Expr} {maj : Expr}
    {mins' : List LBTerm} {maj' F : LBTerm} {minors : List Erasure.RecMinor} {P : LBTerm → Prop}
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B c = some (.recr η s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = 0)
    (hps : ps.length = ι.nparams) (hms : ms.length = 1) (hmins : mins.length = Fin.sum ι.nctors)
    (hlen' : mins.length = mins'.length) (hlenm : minors.length = mins'.length)
    (ihm : ∀ (i : Nat) a a', mins[i]? = some a → mins'[i]? = some a' →
      ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → ORelD fl lenv (recEnc Ep₀ Fr) Δ a' ta)
    (ihM : ∀ Γ'' ta, TrM E B lps Γ'' Δ maj ta → ORelD fl lenv (recEnc Ep₀ Fr) Δ maj' ta)
    (hP : ∀ k σl σr, SD fl lenv (recEnc Ep₀ Fr) Δ k σl σr → ∀ v,
      LBEval fl lenv (substl σl maj') v → P v)
    (hFr : Fr η s.val = F) (hF : closedn mins'.length F = true)
    (hfix : FixRel fl lenv mins'.length P F F) {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).toArray) t) :
    ORelD fl lenv (recEnc Ep₀ Fr) Δ
      (mkApps (recLets 0 (mins'.zip minors)
        (mkApps F ((List.nil ++ [maj']).map (lbLift mins'.length 0)))) List.nil) t := by
  have hargs : (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).length = ι.recrEnd s := by
    simp only [List.length_append, List.length_nil, List.length_singleton, hps, hms, hmins,
      Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd, Metalean.IndSig.motivesEnd, hni, hns]
  obtain ⟨ls, l, mo, A, minsT, hA, hmo, hw, rfl, -⟩ :=
    CasesWhred.trM_recr_inv hB hargs ht
  have hid : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)),
      minsT t c' = A (Metalean.IndSig.RecrBinder.case (s := s) t c').resolve := by
    intro t c'
    have h := hw t c'
    unfold Metalean.Frontend.wrapCase at h
    simp only [hord t c' _ (hmo t c'), ite_true] at h
    exact (Except.ok.inj h).symm
  simp only [List.nil_append, List.map_cons, List.map_nil, mkApps]
  refine orelD_recSpine hcl hfl hc₀ mins' minors maj' F hlenm ?_ ?_ ?_ hP hFr hF hfix
  · rw [flatten_ofFn_one _ hns, List.length_ofFn, ← hlen', hmins, sum_one _ hns]
  · intro i a e ha he
    rw [flatten_ofFn_one _ hns, List.getElem?_ofFn] at he
    have hi : i < ι.nctors ⟨0, by omega⟩ := by
      by_contra hc; simp [hc] at he
    simp only [hi, dite_true, Option.some.injEq] at he
    subst he
    rw [hid]
    obtain ⟨x, hx, htx⟩ := hA (Metalean.IndSig.RecrBinder.case (s := s) ⟨0, by omega⟩ ⟨i, hi⟩).resolve
    have hres : ((Metalean.IndSig.RecrBinder.case (s := s) (⟨0, by omega⟩ : Fin ι.nsorts)
        ⟨i, hi⟩).resolve).val = ps.length + ms.length + i := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
        Fin.val_natAdd, Metalean.IndSig.motivesEnd]
      rw [encodeSigma_zero _ _ _ rfl]; simp only [hps, hms]; omega
    have him : i < mins.length := by rw [hmins, sum_one _ hns]; exact hi
    rw [hres, args_idx_minor ps ms mins maj i him] at hx
    exact ihm i x a hx ha _ _ htx
  · obtain ⟨x, hx, htx⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
    have hres : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
        ps.length + ms.length + mins.length := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_last, Metalean.IndSig.casesEnd,
        Metalean.IndSig.motivesEnd, hni, hps, hms, hmins, hns]
      omega
    rw [hres, args_idx_major] at hx
    cases hx
    exact ihM _ _ htx

end NaturalModel.EraseSim3
