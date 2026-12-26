import EraseProof.Machine.CasesIota0
import EraseProof.Machine.EtaAlt

/-!
# K1 at `nat := .machine`: `casesOn` reduced at erasure time, saturated special-spine alternative

`simM_casesIotaRed_sat`: the case `SrcEvalM.casesIota` under `CasesReduced` when the alternative is
a special spine `c bs` with `specialArity σ c = some ar`, `ar ≤ bs.length` (saturated), `c` neither
`Nat.zero` nor `Nat.succ`, and no prefix of the alternative applied to the fields erasable
(`simM_casesIotaRed` covers an alternative that is no special spine). The applications to the
erasable fields erase by `ErasesM.app_extend` (`erasesM_mkAppN_boxes_sat`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq EnvWF WHRedS)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
variable {P : List ConstantInfo} {lps : List Name} {lenv : GlobalDeclarations}

/-- A saturated special spine `c bs` applied to erasable arguments, no prefix of which is erasable,
erases to its erasure applied to `□` for each argument (`ErasesM.app_extend`). -/
theorem erasesM_mkAppN_boxes_sat {c : Name} {us : List Level} {ar : Nat}
    (har : specialArity σ c = some ar) (hz : c ≠ ``Nat.zero) (hsu : c ≠ ``Nat.succ) :
    ∀ (fs bs : List Lean.Expr) {alt' : LBTerm}, ar ≤ bs.length →
      ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) bs.toArray) alt' →
      (∀ f ∈ fs, ErasableS E B lps .nil List.nil f) →
      (∀ k, ¬ ErasableS E B lps .nil List.nil (mkAppN (.const c us) (bs ++ fs.take k).toArray)) →
      ErasesM E B lps σ .nil List.nil (mkAppN (mkAppN (.const c us) bs.toArray) fs.toArray)
        (mkApps alt' (List.replicate fs.length .box))
  | [], _, _, _, h, _, _ => h
  | f :: fs, bs, alt', hge, h, hfs, hne => by
    rcases ErasesM.app_extend har hge hz hsu h (.box (hfs f (List.mem_cons_self ..))) with
      ⟨-, hb⟩ | h'
    · exact absurd (by simpa using hb) (hne 0)
    rw [← SrcDefeq.mkAppN_snoc] at h'
    have := erasesM_mkAppN_boxes_sat har hz hsu fs (bs ++ [f]) (by simp; omega) h'
      (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
      (fun k => by simpa [List.append_assoc] using hne (k + 1))
    rw [SimIota.mkAppN_cons, List.length_cons, List.replicate_succ, ← SrcDefeq.mkAppN_snoc]
    exact this

/-- **`casesOn` reduced at erasure time** (`SrcEvalM.casesIota` under `CasesReduced`), for an
inductive other than `Nat` and a saturated special-spine alternative `c' bs` (`c'` neither
`Nat.zero` nor `Nat.succ`) no prefix of whose application to the fields is erasable: the proof of
`simM_casesIotaRed` with `erasesM_mkAppN_boxes_sat` in place of `erasesM_mkAppN_boxes`. -/
theorem simM_casesIotaRed_sat (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (hnN : iv.name ≠ ``Nat) (hred : CasesReduced iv us)
    {c' : Name} {us' : List Level} {bs : List Lean.Expr} {ar : Nat}
    (hsp : alt = mkAppN (.const c' us') bs.toArray) (har : specialArity σ c' = some ar)
    (hge : ar ≤ bs.length) (hz : c' ≠ ``Nat.zero) (hsu : c' ≠ ``Nat.succ)
    (hne : ∀ k, ¬ ErasableS E B lps .nil List.nil (mkAppN (.const c' us') (bs ++ fs.take k).toArray))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalM σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i fs)
    (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hv : SrcEvalM σ (SrcConv E B lps) (mkAppN alt fs.toArray) v)
    (iha : SimM E B lps σ lenv (mkAppN alt fs.toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hsrc : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesIota hcs hlen hm hmv hcv halt hv
  have hsnd : SrcDefeq.Sound E B lps m mv := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hsnd he ht
  have hjlt : casesMajor iv < as.length := (List.getElem?_eq_some_iff.mp hm).1
  obtain ⟨ι, η, s, L, l', ps₀, ms, mins, is₀, m', hBT, hm', hredR, -, -, -⟩ :=
    SrcProof.casesOn_recr henv hE hsub hcs (by simp [hlen]) (List.getElem?_set_self hjlt) ht₂
  have hR := (WHRedS.defeq hE hok hredR hd2.right).right
  obtain ⟨-, -, -, -, -, hmaj⟩ := Defeq.recr_typed hE hR
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set mv hj
  have ht₂' := ht₂
  rw [hsplit] at ht₂'
  obtain ⟨alt₀, fs₀, halt₀, hfs₀, hredI⟩ := CasesWhred.casesOn_whred_spine henv hsub hcs (by omega)
    hm₂ hcv (by rw [hrest _ (by omega)]; exact halt) ht₂'
  have hTI := (WHRedS.defeq hE hok hredI hd2.right).right
  obtain ⟨cn, us', cv, ps, hC, hind, hcidx, hps, hfs, rfl⟩ := hcv
  have hCi := (SimInd.ctor_block henv hsub hC (by rw [hind]; exact SimInd.casesOn?_ind hcs)).1
  rcases ErasesM.cases_inv H hcs hnN (by omega) her with ⟨rfl, hbx⟩ |
    ⟨-, -, -, -, -, -, -, -, -, hnr, -⟩ |
    ⟨pre, maj, alt₁, extra, cn₁, cv₁, alt', extra', rfl, hfe, hcn₁, hcv₁, -, hpre, halt₁, hlex, -,
      rfl⟩
  · exact simM_box H sr hsrc hbx
  · exact absurd hred hnr
  have hcn1 : iv.ctors.length = 1 := by rw [hcn₁]; rfl
  have hex : extra = List.nil := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_append, List.length_singleton, hpre, casesArity, hcn1] at hlen
    omega
  subst hex
  obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero hlex.symm
  have hipos : cv.cidx < iv.ctors.length := (List.getElem?_eq_some_iff.mp hCi).1
  have hi0 : cv.cidx = 0 := by omega
  rw [hcn₁, hi0] at hCi
  cases hCi
  rw [hC] at hcv₁
  cases hcv₁
  have halt₁' : alt₁ = alt := by
    rw [hcidx.symm.trans hi0, Nat.add_zero, ← hpre] at halt
    simpa using halt
  subst halt₁'
  have hfv := SimIota.fields_erasable henv hE hsub hC hps hfs hm' hmaj (hind ▸ hfe)
  subst hsp
  have hG := erasesM_mkAppN_boxes_sat har hz hsu fs bs hge halt₁ hfv hne
  obtain ⟨tA, htA, hredA⟩ := TrM.apps halt₀ hfs₀
  have htAT := (WHRedS.defeq hE hok hredA hTI).right
  rw [hfs] at hG
  rw [List.append_nil] at hdeps ⊢
  exact iha htA ⟨_, htAT⟩ hG hdeps

end EraseProof.Machine
