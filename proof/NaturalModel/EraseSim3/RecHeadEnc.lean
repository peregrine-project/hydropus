import NaturalModel.EraseSim3.RecHead
import NaturalModel.EraseSim3.RecLet
import NaturalModel.AsmRecrLB

open Metalean.OldSet

/-!
# The closed-head encoding `recHeadEnc`

`recHeadEnc Ep₀ Fr`: `Ep.recr η s ms m = mkApps (recHead N 0 (Fr η s)) (ms ++ [m])` with `N` the
number of minors of the block (`Fin.sum ι.nctors`), the β-form of `visitRec`'s let-spine
(`AsmRecrLB.lean`). It is an encoding by a closed head, so `ARecr` follows from its value
law (`recHeadEnc_arecr`, by `ARecr.ofEnc`). `orelD_recSpineH`, `orelD_recLetH`: the recursor
spine and the erasure of a recursor spine with let-bound minors, for this encoding, from those for the nested form (`or_recHead`).
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm NaturalModel.ZSem

universe u

variable {ζ : Metalean.Sigs}

/-- The closed head of the encoding for the block `η`, sort `s`. -/
def recHeadBody (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm)
    {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Nat) : LBTerm :=
  recHead (Fin.sum ι.nctors) 0 (recBody (Fin.sum ι.nctors) (Fr η s))

/-- **The closed-head recursor encoding.** -/
def recHeadEnc (Ep₀ : ErParams ζ)
    (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm) : ErParams ζ where
  cst := Ep₀.cst
  ctor := Ep₀.ctor
  recr η s ms m := mkApps (recHeadBody Fr η s) (ms ++ [m])

theorem recHead_lams (N : Nat) (F : LBTerm) : recHead N 0 F = lams N F := rfl

theorem recHeadBody_closed (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm)
    {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Nat) :
    closedn 0 (recHeadBody Fr η s) = true := by
  unfold recHeadBody; rw [recHead_lams, closedn_lams, Nat.zero_add]; exact closedn_recBody _ _

theorem recHeadEnc_closed {Ep₀ : ErParams ζ} (hc : Ep₀.Closed)
    (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm) :
    (recHeadEnc Ep₀ Fr).Closed where
  cst := hc.cst
  ctor := hc.ctor
  recr η s k ms m hms hm := by
    show closedn k (mkApps _ _) = true
    refine cl_mkApps.mpr ⟨TargetLift.closedn_mono _ _ _ (recHeadBody_closed Fr η s) (Nat.zero_le _), ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hms a h
    · rw [List.mem_singleton.mp h]; exact hm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **The recursor spine under the closed-head encoding** (as `orelD_recSpine`, through
`or_recHead`). -/
theorem orelD_recSpineH (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
    {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
    {mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Metalean.Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj : Metalean.Expr ζ ℓ n}
    (minsL : List LBTerm) (minors : List Erasure.RecMinor) (maj' F : LBTerm) {P : LBTerm → Prop}
    (hlen : minors.length = minsL.length)
    (hlen' : minsL.length = (List.ofFn fun t => List.ofFn fun c => erG (recHeadEnc Ep₀ Fr) (mins t c)).flatten.length)
    (hm : ∀ (i : Nat) (a e : LBTerm), minsL[i]? = some a →
      (List.ofFn fun t => List.ofFn fun c => erG (recHeadEnc Ep₀ Fr) (mins t c)).flatten[i]? = some e →
      closedn Δ.length a = true ∧ OR fl lenv (SD fl lenv (recHeadEnc Ep₀ Fr) Δ) a e)
    (hmaj : ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ maj' maj)
    (hP : ∀ k σl σr, SD fl lenv (recHeadEnc Ep₀ Fr) Δ k σl σr → ∀ v,
      LBEval fl lenv (substl σl maj') v → P v)
    (hFr : Fr η s.val = F) (hF : closedn minsL.length F = true)
    (hfix : FixRel fl lenv minsL.length P F F) (hN : minsL.length = Fin.sum ι.nctors)
    {defs : List (@FixDef LBTerm)} {idx : Nat} (hFfix : F = .fix defs idx) :
    ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ (recLets 0 (minsL.zip minors) (.app F (lbLift minsL.length 0 maj')))
      (.recr η s ls l ps ms mins is maj) := by
  have hc := recHeadEnc_closed hc₀ Fr
  have hzl : (minsL.zip minors).length = minsL.length := by simp [hlen]
  set es := (List.ofFn fun t => List.ofFn fun c => erG (recHeadEnc Ep₀ Fr) (mins t c)).flatten with hes
  have her : erG (recHeadEnc Ep₀ Fr) (.recr η s ls l ps ms mins is maj) =
      mkApps (recHeadBody Fr η s.val) (es ++ [erG (recHeadEnc Ep₀ Fr) maj]) := rfl
  have hbody : recHeadBody Fr η s.val = lams es.length F := by
    rw [recHeadBody, recHead_lams, hFr, recBody, ← hN, ite_eq_left hF, hlen']
  refine ⟨?_, ?_⟩
  · have hcm : ∀ a ∈ minsL, closedn Δ.length a = true := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : i < es.length := by rw [← hlen']; exact hi
      exact (hm i _ es[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')).1
    have := closedn_recLets Δ.length (minsL.zip minors) 0 (.app F (lbLift minsL.length 0 maj'))
      (fun p hp => hcm _ (List.of_mem_zip hp).1) ?_
    · simpa using this
    · rw [hzl]; simp only [closedn, Bool.and_eq_true, Nat.add_zero]
      exact ⟨TargetLift.closedn_mono _ _ _ hF (by omega),
        TargetLift.closedn_lbLift minsL.length maj' Δ.length 0 hmaj.1 (Nat.zero_le _)⟩
  · rw [her, hbody, hFfix]
    have hesc : ∀ e ∈ es, closedn n e = true := by
      intro e he
      rw [List.mem_flatten] at he
      obtain ⟨L', hL, he⟩ := he
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hL
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he
      exact erG_closed hc _
    refine or_recHead hcl hfl (SD.ok Δ) (by rw [← hlen', ← hFfix]; exact hF) hesc
      (erG_closed hc maj) ?_
    rw [← hFfix, ← hlen']
    have := or_recSpine hcl hfl (SD.ok Δ) (minsL.zip minors) es (by rw [hzl, hlen'])
      (fun i a mi e h₁ h₂ => by
        have ha : minsL[i]? = some a := by
          rw [List.getElem?_zip_eq_some] at h₁; exact h₁.1
        obtain ⟨x₁, x₂⟩ := hm i a e ha h₂
        refine ⟨x₁, ?_, x₂⟩
        have hmem := List.mem_of_getElem? h₂
        rw [List.mem_flatten] at hmem
        obtain ⟨L', hL, he⟩ := hmem
        obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hL
        obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he
        exact erG_closed hc _)
      (by rwa [hzl]) (by rwa [hzl]) hmaj.1 (erG_closed hc maj) hmaj.2 hP (by rwa [hzl])
    rwa [hzl] at this

/-- **A recursor spine with let-bound minors under the closed-head encoding** (as
`orelD_recLet`). -/
theorem orelD_recLetH (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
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
      ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ a' ta)
    (ihM : ∀ Γ'' ta, TrM E B lps Γ'' Δ maj ta → ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ maj' ta)
    (hP : ∀ k σl σr, SD fl lenv (recHeadEnc Ep₀ Fr) Δ k σl σr → ∀ v,
      LBEval fl lenv (substl σl maj') v → P v)
    (hFr : Fr η s.val = F) (hF : closedn mins'.length F = true)
    (hfix : FixRel fl lenv mins'.length P F F) {defs : List (@FixDef LBTerm)} {idx : Nat}
    (hFfix : F = .fix defs idx) {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).toArray) t) :
    ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ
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
  refine orelD_recSpineH hcl hfl hc₀ mins' minors maj' F hlenm ?_ ?_ ?_ hP hFr hF hfix ?_ hFfix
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
  · rw [← hlen', hmins]

end NaturalModel.EraseSim3

namespace NaturalModel.EraseSim3.Law

open Metalean EraseProof NaturalModel.SetModel.Real NaturalModel.Asm NaturalModel.ZSem
open NaturalModel.EraseSim3

universe u

variable {ζ : Metalean.Sigs}

variable (ρ : RParams) (ε : Metalean.OldSet.Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ) (E : Metalean.Env ζ) in
/-- The value law of `ARecr`, as a proposition. -/
def RecValueLaw : Prop :=
  ∀ {n : Nat} (γ : Fin n → ZFSet.{u}) {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
      {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
      {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
      (wm : (s : Fin ι.nsorts) → Fin (ι.nctors s) → LBTerm) (v : LBTerm),
      (E.get η).block.RecAllowed l →
      (∀ p, ZDefeq (asmZ ρ) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
      (∀ s, ZDefeq (asmZ ρ) ε ![] γ (ms s) (ms s) ((E.get η).block.motiveType η ls ps l s)) →
      (∀ s c, ZDefeq (asmZ ρ) ε ![] γ (mins s c) (mins s c)
        ((E.get η).block.caseFnType η ls ps ms s c)) →
      (∀ i, ZDefeq (asmZ ρ) ε ![] γ (is i) (is i) ((E.get η).block.indexType ls s ps is i)) →
      ZDefeq (asmZ ρ) ε ![] γ maj maj (.ind η s ls ps is) →
      (∀ s c, Final ρ (wm s c) ∧ closedn 0 (wm s c) = true ∧
        RelZ (aden ρ ε γ ((E.get η).block.caseFnType η ls ps ms s c)) (aden ρ ε γ (mins s c))
          (wm s c)) →
      (Final ρ v ∧ closedn 0 v = true ∧ RelZ (aden ρ ε γ (.ind η s ls ps is)) (aden ρ ε γ maj) v) →
      CompF ρ (aden ρ ε γ (Inductive.motiveResult (ms s) is maj))
        (aden ρ ε γ (.recr η s ls l ps ms mins is maj))
        (Ep.recr η s.val (List.ofFn fun s => List.ofFn fun c => wm s c).flatten v)

/-- **`ARecr` for the closed-head encoding**, from its value law. -/
theorem recHeadEnc_arecr (ρ : RParams) {ε : Metalean.OldSet.Atom ζ 0 → ZFSet.{u}} {E : Metalean.Env ζ}
    {Ep₀ : ErParams ζ} {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    (hv : RecValueLaw ρ ε (recHeadEnc Ep₀ Fr) E) : ARecr ρ ε (recHeadEnc Ep₀ Fr) E :=
  ARecr.ofEnc ρ (recHeadBody Fr) (recHeadBody_closed Fr) (fun _ _ _ _ => rfl) hv

end NaturalModel.EraseSim3.Law
