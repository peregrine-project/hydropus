import EraseProof.Core.StepsRecIdx
import EraseProof.Machine.Iface12.RecMutIdx

/-!
# The side conditions of the recursor step at a mutual block with indices

The erasure of a recursor by a λ□ fixpoint (`RecFixOf`) has two side conditions: the inductives of
the block are subsingletons when their values are proofs, and the `direct` flag of the fixpoint
agrees with the level of the major premise. `rec_side_mutIdx` proves them for a mutual block with
indices whose recursor the eraser does not keep as a constant (`recStaysConstant = false`).

* `idxVar_absurd_mut`: a field that is an index variable of its constructor's result, in any
  member of a block whose level is zero at some valuation, contradicts
  `recStaysConstant = false`. Every member's declared sort is the block's level
  (`SrcProof.ind_level`), so it does not matter which member `recStaysConstant` reads.

Counterpart: none (PCUIC has no recursors; Lean's kernel decides large elimination by its C++
function `elim_only_at_universe_zero`, `src/kernel/inductive.cpp`).
-/

open Lean Erasure EraseProof EraseProof.Steps EraseProof.RecFix EraseProof.TargetSubst
open EraseProof.TravFrame
open Metalean (Defeq TypeEq EnvWF)

namespace EraseProof.Machine.Iface12

open EraseProof.StepsIdx

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **A field that is an index variable of its constructor's result contradicts
`recStaysConstant = false`, in a mutual block**: the constructor of any member has an index field, and the
declared sort of the member the eraser finds by the major's name may be zero, so the eraser keeps
the recursor as a constant. Counterpart: none. -/
theorem idxVar_absurd_mut (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {lps : List Name} {Is : Fin ι.nsorts → InductiveVal}
    {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal} {Rs : Fin ι.nsorts → RecursorVal}
    {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (hb : CasesWhred.BlockAt P B η lps Is Cs Rs orders) {s : Fin ι.nsorts}
    {nat : Config.Nat}
    (hrsc : recStaysConstant nat (Rs s) (List.ofFn Is)
      ((List.ofFn fun t => List.ofFn (Cs t)).flatten) = false)
    (hmaj : (Rs s).getMajorInduct = (Is s).name)
    {ℓ : Nat} {ls : Fin ι.nlevels → Metalean.Level ℓ} {ν : Metalean.Param ℓ → Nat}
    (hν : ((E.get η).block.level{ls}).eval ν = 0)
    {t : Fin ι.nsorts} {c : Fin (ι.nctors t)} (i : Fin (ι.nindices t))
    (f : Fin (ι.ctors t c).nfields)
    (hiv : (((E.get η).block.ctors t c).targetIndices i).isVar = some (ι.nparams + f.val)) :
    False := by
  have hBt := MutFrag.ind_binds henv hb t
  have hBall := fun t' => MutFrag.ind_binds henv hb t'
  obtain ⟨lps', Is', Cs', Rs', orders', hb', hix⟩ := CasesWhred.ProgEnv.blockIdx henv η
  have hany := hix t c ⟨i, f, hiv⟩
  obtain ⟨⟨_, _, _, _, hIB⟩, -, hfd, -, -, -⟩ := hb
  obtain ⟨⟨_, _, _, _, hIB'⟩, -, hfd', -, hind', -⟩ := hb'
  have hnI : (Is t).name = (Is' t).name := hind' _ t hBt
  have hP : findDecl P (Is t).name = some (.inductInfo (Is t)) := by
    have h1 := hfd (.inductInfo (Is t)) (by simp [IndBlock.decls, List.mem_ofFn])
    rwa [CasesWhred.name_inductInfo] at h1
  have hI : Is t = Is' t := by
    have h2 := hfd' (.inductInfo (Is' t)) (by simp [IndBlock.decls, List.mem_ofFn])
    rw [CasesWhred.name_inductInfo, ← hnI, hP] at h2
    simp only [Option.some.injEq, ConstantInfo.inductInfo.injEq] at h2
    exact h2
  have hcn : (Cs t c).name = (Cs' t c).name := by
    have h1 := (hIB.ind t).2.2.2.2.2.1
    have h2 := (hIB'.ind t).2.2.2.2.2.1
    rw [hI, h2] at h1
    have := congrArg (·[c.val]?) h1
    simpa using this.symm
  have hC : Cs t c = Cs' t c := by
    have h1 := hfd (.ctorInfo (Cs t c)) (by
      simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
      exact .inl (.inr ⟨_, ⟨t, rfl⟩, List.mem_ofFn.mpr ⟨c, rfl⟩⟩))
    have h2 := hfd' (.ctorInfo (Cs' t c)) (by
      simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
      exact .inl (.inr ⟨_, ⟨t, rfl⟩, List.mem_ofFn.mpr ⟨c, rfl⟩⟩))
    rw [CasesWhred.name_ctorInfo] at h1 h2
    rw [hcn, h2] at h1
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at h1
    exact h1.symm
  rw [← hC] at hany
  have hnp : (Cs t c).numParams = ι.nparams := (hIB.ctor t c).2.2.2.2.1
  have hidxF : ((List.ofFn fun t => List.ofFn (Cs t)).flatten).any
      (fun cv => (indexFields cv.numParams cv.type).any Option.isSome) = true :=
    List.any_eq_true.2 ⟨Cs t c, List.mem_flatten.2 ⟨List.ofFn (Cs t), List.mem_ofFn.2 ⟨t, rfl⟩,
      List.mem_ofFn.2 ⟨c, rfl⟩⟩, by rw [hnp]; exact hany⟩
  -- the member the eraser finds by the major's name: some member of the block
  obtain ⟨t', hfind⟩ : ∃ t', (List.ofFn Is).find? (·.name == (Is s).name) = some (Is t') := by
    cases hf : (List.ofFn Is).find? (·.name == (Is s).name) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp) (hf (Is s) (List.mem_ofFn.2 ⟨s, rfl⟩))
    | some x =>
      obtain ⟨t', rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some hf)
      exact ⟨t', rfl⟩
  have hBt' := hBall t'
  have hP' : findDecl P (Is t').name = some (.inductInfo (Is t')) := by
    have h1 := hfd (.inductInfo (Is t')) (by simp [IndBlock.decls, List.mem_ofFn])
    rwa [CasesWhred.name_inductInfo] at h1
  unfold recStaysConstant at hrsc
  simp only [hmaj, hfind, Option.map_some, hidxF, Bool.and_true, Bool.or_eq_false_iff] at hrsc
  obtain ⟨-, hsp⟩ := hrsc
  split at hsp
  · rename_i u hu
    obtain ⟨k, hk⟩ := arityShape_of_piBinders (Option.some.inj hu)
    obtain ⟨a, hk', ha, -, hL⟩ := SrcProof.ind_level henv hE hP' hBt' hk
    have hnz : u.isNeverZero = true := by simpa using hsp
    rw [hL ls, Metalean.Level.eval_inst] at hν
    have := SimInd.isNeverZero_tr hnz ha (fun p => (ls (p.cast hk'.symm)).eval ν)
    simp only [Function.comp_def] at hν
    omega
  · cases hsp

/-- **The side conditions of the recursor step at a mutual block with indices**,
from `recStaysConstant = false`, the
case that `visitRec` erases through the fixpoint: the block's inductive types are subsingletons when
their values are proofs, and the level of the major premise decides the `direct` flag of the
fixpoint. A field that is an index variable is excluded by `idxVar_absurd_mut`. Counterpart:
none. -/
theorem rec_side_mutIdx {lps : List Name} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv decls P) {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hivσ : findDecl decls T = some (.inductInfo iv))
    (hlp : rv.levelParams.length ≠ iv.levelParams.length) (har : (arityShape iv.type).isSome)
    {nat : Config.Nat}
    (hrsc : recStaysConstant nat rv ivs cvs = false)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {locs : List Local}
    (hΓ : E[Γ] ⊢ ok) (hloc : LocalsOK E B lps Γ Δ locs) (hnb : ∀ i, Δ.findB i = none)
    {us : List Level} {as : List Lean.Expr} {t U : Metalean.Expr ζ lps.length n}
    (hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : E[Γ] ⊢ t : U) :
    (∀ t ∈ rv.all, Subsingleton E B t) ∧
    ∀ m u, as[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]? = some m →
      Pure.typeLevel ⟨decls⟩ oracleFuel locs m = .ok u →
      (u.isNeverZero = true → ∃ l, casesSortLevel iv us = some l ∧ l.isNeverZero = true) ∧
      (u.isNeverZero = false → ∀ iv' ∈ ivs, iv'.ctors.length = 1 → SortZeroOrPos iv' →
        FieldsErasable E B iv'.name) := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, hBT, hBc, hall, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := evalEnvOf view cfg decls) henv hsub hcr hT hcT hblk
  have hivs : iv = Is s := by
    obtain ⟨-, -, hfd, -⟩ := hb
    have h1 := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hsub hivσ
    have hm : ConstantInfo.inductInfo (Is s) ∈ IndBlock.decls Is Cs Rs := by
      simp [IndBlock.decls, List.mem_ofFn]
    rw [show findDecl P (Is s).name = some (.inductInfo (Is s)) from hfd _ hm] at h1
    cases h1; rfl
  subst hivs
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := id hb
  have hmajI := MutFrag.major_induct_mut (σ := evalEnvOf view cfg decls) henv hsub hcr hT hcT hblk
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  obtain ⟨-, hlpI, -⟩ := hIB.ind s
  -- the recursor's own translation at its level parameters fixes the block's large elimination
  have hLE : LeanLargeElim (E.get η).block := by
    obtain ⟨b, -, -, t₀, -, ht₀, -⟩ := ProgEnv.lookup henv hE
      (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hsub hcr)
    rw [(findDecl_eq_some hcr).2] at ht₀
    have ht₀' : TrM E B (Rs s).levelParams .nil List.nil (mkAppN (.const c ((Rs s).levelParams.map .param))
        ([] : List Lean.Expr).toArray) t₀ := ht₀
    obtain ⟨as0, hlen0, -, hsat0⟩ := TrM.special_inv hBc rfl ht₀'
    cases hsat0 with
    | recrSat mo A rest mins hRL hls hmo hw =>
      exfalso
      simp only [List.length_nil, List.length_append, List.length_ofFn] at hlen0
      have h1 : 0 < ι.recrEnd s := by simp [Metalean.IndSig.recrEnd]
      omega
    | recrEta mo hRL hls hmo hlt hrt =>
      rcases hRL with ⟨hL, -⟩ | ⟨-, hus', -⟩
      · exact hL
      · exfalso
        obtain ⟨hk, -⟩ := TrLevels_get hls
        rw [hus', List.length_map] at hk
        exact hlp (by rw [hk, hlpI, hIB.levels])
  -- the fields of a typed constructor node whose block's level is zero somewhere are erasable
  have hfields : ∀ (t : Fin ι.nsorts) (ls' : Fin ι.nlevels → Metalean.Level lps.length) ν,
      ((E.get η).block.level{ls'}).eval ν = 0 → SortZeroOrPos (Is t) →
        FieldsErasable E B (Is t).name := by
    intro t ls' ν hν hel ι' η' s' hB' ℓ' n' Γ' c' lc ps' fds recFds _ hΓ' ⟨U', hU⟩
    rw [MutFrag.ind_binds henv hb t] at hB'
    cases hB'
    have helig : ((E.get η).block.ctors t c').Eligible (E.get η).block.level :=
      eligible_of_sortZeroOrPos henv hE
        (hb.2.2.1 (.inductInfo (Is t)) (by simp [IndBlock.decls, List.mem_ofFn]))
        (MutFrag.ind_binds henv hb t) hel hLE ls' hν c'
    have hct := Metalean.Defeq.ctor_typed hE hU
    have hctor := (hE.entryWF η).block.ctors t c'
    refine ⟨fun f => ?_, fun f => ?_⟩
    · rcases helig.ordinary f with hz | ⟨i, hiv⟩
      · have hs := hctor.ordinaryFieldExpr f hct.1 hct.2.1
        rw [hz, Metalean.Level.inst_zero] at hs
        exact ⟨_, hct.2.1 f, .inr hs⟩
      · exact (idxVar_absurd_mut henv hE hb hrsc hmajI hν i f hiv).elim
    · have hz := helig.recursive f
      obtain ⟨v, hv⟩ := hctor.recursiveFieldExpr rfl f hΓ' hct.1 hct.2.1
      rw [Metalean.Ctor.recursiveFieldExpr_eq] at hv
      obtain ⟨hΓt, w, hindw⟩ := Metalean.Ctx.pi_isType_inv _ hΓ' hv
      obtain ⟨-, -, -, -, hsort⟩ := Metalean.Defeq.ind_inv hindw
      have hindp := hsort.conv hindw
      rw [hz, Metalean.Level.inst_zero] at hindp
      have hpi := Metalean.Ctx.pi_prop _ hΓt hindp
      rw [← Metalean.Ctor.recursiveFieldExpr_eq] at hpi
      exact ⟨_, hct.2.2 f, .inr hpi⟩
  refine ⟨?_, ?_⟩
  · -- a constructor node that is a proof
    intro t ht ι' η' s' hB' ℓ' n' Γ' c' lc ps' fds recFds _ hΓ' ⟨U', hU, hUp⟩
    rw [hall] at ht
    obtain ⟨t', rfl⟩ := List.mem_ofFn.1 ht
    rw [MutFrag.ind_binds henv hb t'] at hB'
    cases hB'
    obtain ⟨ps₁, fds₁, recFds₁, -, -, -, hind, hUI⟩ := hU.ctor_inv
    have hzero : (E.get η).block.level{lc} = .zero := by
      obtain ⟨l₂, hMI⟩ := TypeEq.sort_uniq hE hΓ' hUI
      have h1 := TypeEq.sort_inj hE hΓ' (Metalean.Defeq.uniqTy hE hΓ' hMI.left hUp)
      have h2 := TypeEq.sort_inj hE hΓ' (Metalean.Defeq.uniqTy hE hΓ' hMI.right hind.left)
      rw [← h2, h1]
    obtain ⟨h1, hsub⟩ := LeanLargeElim.singleton_of_eval_zero hLE lc (ν := fun _ => 0)
      (by rw [hzero]; rfl) c'
    have hct := Metalean.Defeq.ctor_typed hE hU
    have hctor := (hE.entryWF η).block.ctors t' c'
    refine ⟨by omega, fun f => ?_, fun f => ?_⟩
    · have hs := hctor.ordinaryFieldExpr f hct.1 hct.2.1
      rw [hsub.field_zero hzero f] at hs
      exact ⟨_, hct.2.1 f, hs⟩
    · exact (Fin.cast (hsub.no_recursive _ c') f).elim0
  -- the major premise of the translated spine
  intro m u hm hTL
  obtain ⟨as', hlen, hargs, hsatTr⟩ := TrM.special_inv hBc rfl he
  have hend : ι.recrEnd s = (Rs s).numParams + (Rs s).numMotives + (Rs s).numMinors +
      (Rs s).numIndices + 1 := by
    rw [hRnp, hRnm, hRmin, hRni, (OracleInfer.recrEnd_eq ι s).1, (OracleInfer.recrEnd_eq ι s).2,
      CasesWhred.fin_sum_eq]
  cases hsatTr with
  | recrEta mo hRL hls hmo hlt hrt => exfalso; rw [← hlen] at hlt; omega
  | recrSat mo Af rest mins hRL hls hmo hw =>
    rename_i us' l ls
    obtain ⟨⟨F, hF⟩, -⟩ := InstPre.appList_inv ht
    obtain ⟨-, hps, -, -, his, hmaj⟩ := Defeq.recr_typed hE hF
    have hres : (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve =
        ⟨ι.recrEnd s - 1, by simp [Metalean.IndSig.recrEnd]⟩ := by
      ext; simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_last]
      simp [Metalean.IndSig.recrEnd]
    have hma : (List.ofFn Af ++ rest)[ι.recrEnd s - 1]? =
        some (Af (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve) := by
      rw [List.getElem?_append_left (by simp [Metalean.IndSig.recrEnd]), List.getElem?_ofFn, hres]
      simp [Metalean.IndSig.recrEnd]
    have hmTr : TrM E B lps Γ Δ m (Af (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve) :=
      hargs _ m _ (by rw [show ι.recrEnd s - 1 = (Rs s).numParams + (Rs s).numMotives +
        (Rs s).numMinors + (Rs s).numIndices by omega]; exact hm) hma
    obtain ⟨l₁, M, hTr, hmM, hMl⟩ := Pure.typeLevel_sound henv hE hsub hΓ hloc hnb hmTr ⟨_, hmaj⟩ hTL
    have hl₁ : l₁ = (E.get η).block.level{ls} := by
      obtain ⟨l₂, hMI⟩ := TypeEq.sort_uniq hE hΓ (Defeq.uniqTy hE hΓ hmM hmaj)
      have h1 := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hMI.left hMl)
      have h2 := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hMI.right (Defeq.indDF hps his).left)
      rw [← h1, h2]
    have hrl := SimRec.rec_level henv hE
      (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hsub hivσ) hBT hRL hls
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, casesSortLevel (Is s) us = some l₀ :=
      Option.isSome_iff_exists.1 (by simpa [casesSortLevel] using har)
    have hTr₀ := hrl l₀ hl₀
    refine ⟨fun hu => ⟨l₀, hl₀, ?_⟩, fun hu => ?_⟩
    · refine (TrLevel.isNeverZero_iff hTr₀).2 fun ν => ?_
      rw [← hl₁]
      exact (TrLevel.isNeverZero_iff hTr).1 hu ν
    · obtain ⟨ν, hν⟩ : ∃ ν, l₁.eval ν = 0 := by
        by_contra hne
        have h := (TrLevel.isNeverZero_iff hTr).2 fun ν hν => hne ⟨ν, hν⟩
        rw [hu] at h
        cases h
      rw [hl₁] at hν
      intro iv' hiv' _
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hiv'
      exact hfields t ls ν hν

end EraseProof.Machine.Iface12
