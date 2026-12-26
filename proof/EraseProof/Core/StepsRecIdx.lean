import EraseProof.Bridge.SortLevel
import MetaleanExt.Compat.Typing.Telescope
import EraseProof.Bridge.Apps
import MetaleanExt.Compat.Typing.Inversion
import EraseProof.Bridge.Basic
import EraseProof.Bridge.Cases
import EraseProof.Bridge.CasesWhred
import EraseProof.Bridge.Inst
import EraseProof.Bridge.LargeElim
import EraseProof.Bridge.Levels
import EraseProof.Bridge.Lookup
import EraseProof.Bridge.ProgEnv
import EraseProof.Bridge.RecBlockMut
import EraseProof.Bridge.RecWhred
import EraseProof.Core.Frame
import EraseProof.Core.RegisterInd
import EraseProof.Core.State
import EraseProof.Core.Steps
import EraseProof.Core.StepsCtor
import EraseProof.Core.StepsQuot
import EraseProof.Core.StepsRec
import EraseProof.Core.StepsRecMut
import EraseProof.Metatheory.Syntax
import EraseProof.Oracle.InferRecr
import EraseProof.Oracle.Sound
import EraseProof.Oracle.Whnf
import EraseProof.Relation.Deps
import EraseProof.Relation.Extend
import EraseProof.Relation.Rec
import EraseProof.Simulation.Ind
import EraseProof.Simulation.Rec
import EraseProof.Simulation.RecEval
import EraseProof.Simulation.RecFix
import EraseProof.Source.Defeq
import EraseProof.Source.ProofSound
import EraseProof.Spec
import EraseProof.Target
import EraseProof.TargetLift
import EraseProof.Core.RecFixIdx

/-!
# Side conditions of the erasure of recursors of blocks with indices

`rec_side_gen`: the side conditions on the block of a recursor under which its erasure is a
fixpoint, for blocks whose inductives may have indices. Its premise `hnf` asks for no indices, or no
constructor fields, or one inductive whose recursor the eraser does not keep as a constant.
`idxVar_absurd` treats the last case: there no field is an index variable of its constructor's
result. Counterpart: none (PCUIC has no recursors; MetaRocq's erasure of `tFix` is
`erases_correct`'s fixpoint case).
-/

open Lean Erasure EraseProof EraseProof.Steps EraseProof.RecFix EraseProof.TargetSubst
open EraseProof.TravFrame
open Metalean (Defeq TypeEq EnvWF)

namespace EraseProof.StepsIdx

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-! ## Index-variable fields and `recStaysConstant` -/

/-- `piBinders` and `arityShape` agree on a type whose `Π`-codomain is a sort. -/
theorem arityShape_of_piBinders : ∀ {ty : Lean.Expr} {u : Level},
    (piBinders ty).2 = .sort u → ∃ k, arityShape ty = some (k, u)
  | .sort v, u, h => by simp [piBinders] at h; subst h; exact ⟨0, rfl⟩
  | .forallE _ _ b _, u, h => by
    simp only [piBinders] at h
    obtain ⟨k, hk⟩ := arityShape_of_piBinders h
    exact ⟨k + 1, by simp [arityShape, hk]⟩
  | .bvar _, _, h | .fvar _, _, h | .mvar _, _, h | .const _ _, _, h | .app _ _, _, h
  | .lam _ _ _ _, _, h | .letE _ _ _ _ _, _, h | .lit _, _, h | .mdata _ _, _, h
  | .proj _ _ _, _, h => by simp [piBinders] at h

/-- **A field that is an index variable of its constructor's result contradicts
`recStaysConstant = false`** when the block's level is zero at some valuation: the Lean type of the
constructor has an index field (`CasesWhred.IndexVarsAt`), and the declared sort of the major's
inductive may be zero (`SrcProof.ind_level`), so the eraser keeps the recursor as a constant. -/
theorem idxVar_absurd (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {lps : List Name} {Is : Fin ι.nsorts → InductiveVal}
    {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal} {Rs : Fin ι.nsorts → RecursorVal}
    {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (hb : CasesWhred.BlockAt P B η lps Is Cs Rs orders) {s : Fin ι.nsorts} (hns : ι.nsorts = 1)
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
  have hts : t = s := Fin.ext (by have := t.isLt; have := s.isLt; omega)
  subst hts
  have hBt := MutFrag.ind_binds henv hb t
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
  have hfind : (List.ofFn Is).find? (·.name == (Is t).name) = some (Is t) := by
    rw [RecWhred.ofFn_single hns t]; simp
  unfold recStaysConstant at hrsc
  simp only [hmaj, hfind, Option.map_some, hidxF, Bool.and_true, Bool.or_eq_false_iff] at hrsc
  obtain ⟨-, hsp⟩ := hrsc
  split at hsp
  · rename_i u hu
    obtain ⟨k, hk⟩ := arityShape_of_piBinders (Option.some.inj hu)
    obtain ⟨a, hk', ha, -, hL⟩ := SrcProof.ind_level henv hE hP hBt hk
    have hnz : u.isNeverZero = true := by simpa using hsp
    rw [hL ls, Metalean.Level.eval_inst] at hν
    have := SimInd.isNeverZero_tr hnz ha (fun p => (ls (p.cast hk'.symm)).eval ν)
    simp only [Function.comp_def] at hν
    omega
  · cases hsp

/-- **The side conditions of a recursor's erasure, for blocks with indices** (`hnf`: no indices, no
constructor fields, or one inductive with `recStaysConstant = false`): the block's inductive types are subsingletons when their values are proofs, and the level of the
major premise decides the `direct` flag of the fixpoint (`RecFixOf`'s side conditions). A field
of a `Prop` family that is eligible for large elimination through an index is not erasable; by
`hnf` there is none (`idxVar_absurd`: the eraser keeps the recursor of such a family as a
constant). -/
theorem rec_side_gen {lps : List Name} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv decls P) {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hivσ : findDecl decls T = some (.inductInfo iv))
    (hlp : rv.levelParams.length ≠ iv.levelParams.length) (har : (arityShape iv.type).isSome)
    {nat : Config.Nat}
    (hnf : (∀ iv' ∈ ivs, iv'.numIndices = 0) ∨ (∀ cv ∈ cvs, cv.numFields = 0) ∨
      (rv.all = [T] ∧ recStaysConstant nat rv ivs cvs = false))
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
  have hns1 : (Rs s).all = [(Is s).name] → ι.nsorts = 1 := fun h => by
    rw [hall] at h
    simpa using congrArg List.length h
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
      · rcases hnf with hni | hnf0 | ⟨hall1, hrsc⟩
        rotate_right
        · exact (idxVar_absurd henv hE hb (hns1 hall1) hrsc hmajI hν i f hiv).elim
        · have := (hIB.ind t).2.2.2.2.1
          rw [hni _ (List.mem_ofFn.mpr ⟨t, rfl⟩)] at this
          exact absurd i.isLt (by omega)
        · have h0 := hnf0 (Cs t c') (List.mem_flatten.2 ⟨List.ofFn (Cs t), List.mem_ofFn.2 ⟨t, rfl⟩,
            List.mem_ofFn.2 ⟨c', rfl⟩⟩)
          have hcf := (hIB.ctor t c').2.2.2.2.2.1
          exact absurd f.isLt (by omega)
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


/-! ## The fixpoint of an indexed recursor -/

/-- The fixpoint of the recursor of one indexed inductive whose alternatives keep every field
and have no induction hypotheses is closed under its `N` minors and has no free variable
(`MutFrag.recFix_closed_mut` for the member with the index binders). -/
theorem recFix_closed_idx {N npars : Nat} {direct : Bool} {m : RecMember} {xs : List Name}
    {x : Name} (hb : m.binders = xs ++ (x :: List.nil))
    (hc : ∀ c ∈ m.minors, c.2.2 = Array.replicate c.2.1.fields.length .keep ∧ c.2.1.ihs = [] ∧
      c.1 < N) :
    closedn N (recFix N npars direct (m :: List.nil) 0) = true ∧
      ∀ y, hasFVar y (recFix N npars direct (m :: List.nil) 0) = false := by
  rw [RecIdx.recFix_idx_eq N npars direct m hb (fun c h => ⟨(hc c h).1, (hc c h).2.1⟩)
    (fun _ => .box)]
  set k := xs.length
  have halt : ∀ c ∈ m.minors, ∀ y,
      closedn (N + 1 + k + 1 + (altG (fun gi B => .bvar (B + 2 + k + (N - 1 - gi)))
        (fun _ => LBTerm.box) c).1.length)
        (altG (fun gi B => .bvar (B + 2 + k + (N - 1 - gi))) (fun _ => LBTerm.box) c).2 = true ∧
      hasFVar y (altG (fun gi B => .bvar (B + 2 + k + (N - 1 - gi)))
        (fun _ => LBTerm.box) c).2 = false := by
    intro c hcm y
    obtain ⟨-, hih, hgi⟩ := hc c hcm
    obtain ⟨gi, mi, mask⟩ := c
    simp only at hgi hih
    simp only [altG, altNames, recAltS, hih, List.map_nil, List.append_nil, List.length_map,
      List.length_range]
    refine ⟨RecLam.closedn_mkApps.2 ⟨by simp [closedn]; omega, fun a ha => ?_⟩, ?_⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      have := List.mem_range.1 hf
      simp [closedn]; omega
    · cases hf : hasFVar y (mkApps (.bvar (mi.fields.length + 2 + k + (N - 1 - gi)))
        ((List.range mi.fields.length).map (fun f => .bvar (mi.fields.length - 1 - f)))) with
      | false => rfl
      | true =>
        rcases RecLam.hasFVar_mkApps hf with h | ⟨a, ha, h⟩
        · simp [hasFVar] at h
        · obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha; simp [hasFVar] at h
  have hinner : ∀ y, closedn (N + 1 + k + 1) (innerS direct m.indid npars m.minors
        (altG (fun gi B => .bvar (B + 2 + k + (N - 1 - gi))) fun _ => .box)) = true ∧
      hasFVar y (innerS direct m.indid npars m.minors
        (altG (fun gi B => .bvar (B + 2 + k + (N - 1 - gi))) fun _ => .box)) = false := by
    intro y
    unfold innerS
    split
    · rename_i c hcs'
      have hc' : c ∈ m.minors := by rw [hcs']; exact .head _
      obtain ⟨h1, h2⟩ := halt c hc' y
      obtain ⟨h3, h4⟩ := Steps.foldr_lambda_closed (N + 1 + k + 1) y _ _ h1 h2
      exact Steps.foldl_box_closed _ y _ _ h3 h4
    · refine ⟨?_, ?_⟩
      · simp only [closedn, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, Steps.closednB_iff.2 fun b hb => ?_⟩
        obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hb
        exact (halt c hc' y).1
      · simp only [hasFVar, Bool.or_eq_false_iff]
        refine ⟨trivial, Steps.hasFVarB_iff.2 fun b hb => ?_⟩
        obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hb
        exact (halt c hc' y).2
  have hlam : ∀ (ys : List BinderName) (j : Nat) (b : LBTerm) (y : FVarId),
      closedn (j + ys.length) b = true → hasFVar y b = false →
      closedn j (ys.foldr .lambda b) = true ∧ hasFVar y (ys.foldr .lambda b) = false :=
    fun ys j b y h1 h2 => Steps.foldr_lambda_closed j y ys b h1 h2
  refine ⟨?_, fun y => ?_⟩
  · simp only [closedn, List.length_cons, List.length_nil]
    refine MutFrag.closednD_iff.2 fun d hd => ?_
    rw [List.mem_singleton.1 hd]
    have h1 := (hinner default).1
    have h2 := hlam (xs.map binderNameOf ++ (binderNameOf x :: List.nil)) (N + 1) _ default
      (by simpa [k, Nat.add_assoc] using h1) (hinner default).2
    simpa [List.foldr_append] using h2.1
  · simp only [hasFVar]
    refine MutFrag.hasFVarD_iff.2 fun d hd => ?_
    rw [List.mem_singleton.1 hd]
    have h2 := hlam (xs.map binderNameOf ++ (binderNameOf x :: List.nil)) (N + 1) _ y
      (by simpa [k, Nat.add_assoc] using (hinner y).1) (hinner y).2
    simpa [List.foldr_append] using h2.2

/-- The dependencies of the fixpoint of an indexed recursor are erased when its inductive's are
(`MutFrag.deps_recFix_mut` for the member with the index binders). -/
theorem deps_recFix_idx {σ : EvalEnv} {lenv : GlobalDeclarations} {N npars : Nat} {direct : Bool}
    {m : RecMember} {xs : List Name} {x : Name} (hb : m.binders = xs ++ (x :: List.nil))
    (hc : ∀ c ∈ m.minors, c.2.2 = Array.replicate c.2.1.fields.length .keep ∧ c.2.1.ihs = [])
    (hid : IndIdOf σ m.name = some m.indid) (hi : ErasesInd E B σ lenv m.name) :
    ErasesDeps E B σ lenv (recFix N npars direct (m :: List.nil) 0) := by
  rw [RecIdx.recFix_idx_eq N npars direct m hb hc (fun _ => .box)]
  have halt : ∀ c, ErasesDeps E B σ lenv
      (altG (fun gi B => .bvar (B + 2 + xs.length + (N - 1 - gi))) (fun _ => LBTerm.box) c).2 := by
    rintro ⟨gi, mi, mask⟩
    simp only [altG, recAltS]
    refine ErasesDeps.mkApps_iff.2 ⟨.bvar, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha; exact .bvar
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 ha; exact .app .box .bvar
  have hlams : ∀ (ys : List BinderName) (b : LBTerm), ErasesDeps E B σ lenv b →
      ErasesDeps E B σ lenv (ys.foldr .lambda b) := by
    intro ys; induction ys with
    | nil => exact fun _ h => h
    | cons y ys ih => exact fun b h => .lambda (ih b h)
  refine .fix fun d hd => ?_
  rw [List.mem_singleton.1 hd]
  refine hlams _ _ (.lambda ?_)
  unfold innerS
  split
  · rename_i c _
    rw [RecEval.foldl_app_eq_mkApps]
    refine ErasesDeps.mkApps_iff.2 ⟨hlams _ _ (halt c), fun a ha => by
      rw [(List.mem_replicate.1 ha).2]; exact .box⟩
  · exact .case hid hi .bvar fun br hbr => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hbr
      exact halt c

/-- **`Steps.visitRec_spec_mut` for the recursor of one inductive with indices** whose minors have
no induction hypotheses (the grammar's `indexed` constructor), outside the cases the eraser keeps
as constants (`hnsc`): a successful run of
`visitRec` on a spine erases it (`Erases.recLet` with the indices' erasures), with erased
dependencies, and grows. The traversal step at the recursors that
`Erasure.recShapeIdxInFragment` admits. -/
theorem visitRec_spec_idx (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {c : Name} {us : List Level} {rv : RecursorVal}
    {T : Name} {iv : InductiveVal} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hall : rv.all = [T]) (hivs1 : ivs = [iv])
    (hivT : findDecl decls T = some (.inductInfo iv))
    (hnoih : ∀ motives minors, recShape rv.numParams rv.numMotives rv.type
      (cvs.map (·.numFields)) = some (motives, minors) → ∀ mi ∈ minors, mi.ihs = [])
    (hnsc : recStaysConstant cfg.nat rv ivs cvs = false)
    (hlp : rv.levelParams.length ≠ iv.levelParams.length)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n} (hfn : e.getAppFn = .const c us)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ U, E[Γ] ⊢ t : U)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ MachineFree cfg a ∧
      NatPlain cfg a ∧ RecShaped cfg decls a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (hrun : (visitRec (m := PureM) fuel rv e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  have har : (arityShape iv.type).isSome :=
    hG.arity iv ⟨_, (findDecl_eq_some hivT).1, rfl⟩
  obtain ⟨U, hU⟩ := ht
  cases fuel with
  | zero => rw [visitRec] at hrun; cases hrun
  | succ fuel =>
  rw [visitRec, runPure_bind] at hrun
  obtain ⟨⟨⟨ivs, st₁⟩, ps₁⟩, hivs0, hr1⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hivs, rfl, rfl⟩ := mapM_run_lookup (g := (evalEnvOf view cfg decls).indOf?)
    (fun x st ps b st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨hci, rfl, rfl⟩ := getConst_run h1
      cases ci <;> try cases h
      refine ⟨?_, rfl, rfl⟩
      simp only [EvalEnv.indOf?, evalEnvOf]
      rw [show findDecl decls x = _ from hci]) _ hivs0
  dsimp only at hr1
  rw [runPure_bind] at hr1
  obtain ⟨⟨⟨cvs', st₂⟩, ps₂⟩, hcvs0, hr2⟩ := OracleWhnf.ok_of_bind hr1
  obtain ⟨hcvs, rfl, rfl⟩ := mapM_run_lookup (g := (evalEnvOf view cfg decls).ctorOf?)
    (fun x st ps b st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨hci, rfl, rfl⟩ := getConst_run h1
      cases ci <;> try cases h
      refine ⟨?_, rfl, rfl⟩
      simp only [EvalEnv.ctorOf?, evalEnvOf]
      rw [show findDecl decls x = _ from hci]) _ hcvs0
  dsimp only at hr2
  have hblk' : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs') := by
    unfold EvalEnv.recBlock?
    rw [hivs]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hcvs]
    rfl
  rw [hblk] at hblk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
  rw [runPure_read_bind, hctx.config, hnsc] at hr2
  simp only [Bool.false_eq_true, ↓reduceIte] at hr2
  cases hsh : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
  | none => rw [hsh] at hr2; cases hr2
  | some mm =>
  obtain ⟨motives, minors⟩ := mm
  rw [hsh] at hr2
  dsimp only at hr2
  obtain ⟨⟨xs, x, hmot, hxs⟩, hcl, hmc, hmin⟩ := RecIdx.rec_minors_idx
    (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hall hcT (hivs1 ▸ hblk) hsh
  have hmolen : motives.length = ivs.length := by rw [hmot, hivs1]; rfl
  have hmaj : rv.getMajorInduct = T :=
    MutFrag.major_induct_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk
  obtain ⟨hivd, hcvd⟩ := MutFrag.recBlock_facts hblk
  have hirr : tc.config.remove_irrel_constr_args = false := by
    rw [hctx.config]; exact hG.irr iv ⟨_, (findDecl_eq_some hivT).1, rfl⟩
  have hph : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
      PhaseIDecl view tc.config (evalEnvOf view cfg decls).decls ci := by
    rw [hctx.config]; exact hG.phase
  -- the loop over the block's members
  rw [runPure_bind] at hr2
  obtain ⟨⟨⟨s3, st₃⟩, ps₃⟩, hloop, hr3⟩ := OracleWhnf.ok_of_bind hr2
  have hQ := forIn_run (tc := tc) (pc := ⟨decls, view⟩)
    (Q := fun (rest : List InductiveVal) (b : Array RecMember × Nat × List (List Name))
        (st' : ErasureState) (ps' : PureState) =>
      b.2.2.length = rest.length ∧
      recMembers (evalEnvOf view cfg decls) minors 0 ivs motives =
        (recMembers (evalEnvOf view cfg decls) minors b.2.1 rest b.2.2).map (b.1.toList ++ ·) ∧
      Grows E B (evalEnvOf view cfg decls) S st₂ st' ps₂ ps' ∧ ps' = ps₂ ∧
      ∃ pre, ivs = pre ++ rest ∧ ∀ iv' ∈ pre, ∃ q, st'.inductives[iv'.name]? = some q)
    ?_ ivs (#[], 0, motives) st₂ ps₂ s3 st₃ ps₃
    ⟨by simp [hmolen], by simp, Grows.refl hok, rfl, [], by simp, by simp⟩ hloop
  rotate_left
  · rintro x rest ⟨mem, gi, strm⟩ stx psx r stx' psx' ⟨hlen, hrm, hgr, hps, pre, hpre, hreg⟩ h
    dsimp only at hlen hrm hgr hps
    obtain ⟨xs, strm', rfl⟩ : ∃ xs strm', strm = xs :: strm' := by
      cases strm with
      | nil => simp at hlen
      | cons xs strm' => exact ⟨xs, strm', rfl⟩
    simp only [Std.Stream.next?] at h
    rw [runPure_bind] at h
    obtain ⟨⟨⟨⟨indid, masks⟩, st₅⟩, ps₅⟩, hreg0, hy⟩ := OracleWhnf.ok_of_bind h
    cases hy
    have hxd : findDecl decls x.name = some (.inductInfo x) :=
      hivd x (by rw [hpre]; exact List.mem_append_right _ (.head _))
    obtain ⟨hok₅, hext₅, hcon₅, hid, hmasks⟩ := register_inductive_ok hG.prog hG.wf hG.sub hgr.inv
      rfl (hctx.config ▸ hG.irr x ⟨_, (findDecl_eq_some hxd).1, rfl⟩) (hctx.config ▸ hG.phase)
      hG.bn hxd hreg0
    have hps₅ : ps₅ = psx := KeepsPS.register_inductive x _ _ _ _ _ _ hreg0
    subst hps₅
    have hmasks' : x.ctors.mapM (fun c => (ctorFields (evalEnvOf view cfg decls) c).map fun k =>
        (Array.replicate k .keep : ConstructorArgMask)) = some masks := by
      refine mapM_of_get hmasks.1 fun ci cn hcn => ?_
      have hcm : cn ∈ ivs.flatMap (·.ctors) := by
        rw [hpre, List.flatMap_append]
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, .head _, List.mem_of_getElem? hcn⟩)
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
      obtain ⟨cv, hfd, -⟩ := hcvd k cn hk
      have hfd' : findDecl decls cn = some (.ctorInfo cv) := hfd
      rw [hmasks.2 ci cn cv hcn hfd]
      simp [ctorFields, evalEnvOf, hfd']
    refine ⟨_, rfl, by simpa using hlen, ?_, hgr.trans ⟨hok₅, hext₅, Nat.le_refl _,
      fun c kn h h' => by rw [hcon₅, h] at h'; cases h'⟩, hps, pre ++ [x], by simp [hpre], ?_⟩
    · rw [hrm]
      simp only [recMembers, hid, hmasks', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      cases recMembers (evalEnvOf view cfg decls) minors (gi + x.ctors.length) rest strm' with
      | none => rfl
      | some l => simp
    · intro iv' hiv'
      rcases List.mem_append.1 hiv' with hiv' | hiv'
      · obtain ⟨q, hq⟩ := hreg iv' hiv'
        exact register_inductive_keeps hG.prog hG.sub rfl hirr hph hxd hreg0 hq
      · obtain rfl := List.mem_singleton.1 hiv'
        exact ⟨_, register_inductive_mem (σ := evalEnvOf view cfg decls) hG.prog hG.sub rfl
          hirr hph hxd hreg0⟩
  obtain ⟨-, hrm0, hgr₅, rfl, pre, hpre, hmem₅⟩ := hQ
  simp only [List.append_nil] at hpre
  subst hpre
  have hrm : recMembers (evalEnvOf view cfg decls) minors 0 ivs motives = some s3.1.toList := by
    rw [hrm0]; simp [recMembers]
  dsimp only at hr3
  rw [runPure_bind] at hr3
  obtain ⟨⟨⟨jx, st₆⟩, ps₆⟩, hj0, hr4⟩ := OracleWhnf.ok_of_bind hr3
  obtain ⟨hj, rfl, rfl⟩ := getOrFail_run hj0
  rw [hmaj] at hj
  dsimp only at hr4
  -- the recursor's declared type is a `Π`-telescope of its arity
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hcr
  obtain ⟨ι, η, s, os, hB, harity⟩ := hG.prog.lookup_recr hcP
  obtain ⟨rv', hrv', hpk⟩ := OracleInfer.ProgEnv.recrType hG.prog hcP hB
  cases hrv'
  refine (fun h => ⟨h.1, h.2.1, hgr₅.trans h.2.2⟩) (withAppEta_spec (ci := .recInfo rv)
    (I := fun st => ∀ iv' ∈ ivs, ∃ q, st.inductives[iv'.name]? = some q) hG hcr
    (by simp [specialArity, evalEnvOf, hcr]) (harity ▸ hpk) ?_ hfn hctx hsc hargs hgr₅.inv
    hmem₅ he ⟨U, hU⟩ hr4)
  -- the saturated spine
  intro lps' n' Γ' Δ' S' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hsc' hargs' hlen' hok' hI' hsp' hrun'
  beta_reduce at hrun'
  obtain ⟨t', U', he', hU'⟩ := hsp'
  obtain ⟨hss, hdir⟩ := rec_side_gen (view := view) (cfg := cfg) hG.prog hG.wf hG.sub hcr hT hcT
    hblk hivT hlp har (.inr (.inr ⟨hall, hnsc⟩)) hctx'.wf hctx'.locals hctx'.nobv hlen' he' hU'
  -- the major premise
  rw [runPure_bind] at hrun'
  obtain ⟨⟨⟨mj, st₇⟩, ps₇⟩, hm0, hr6⟩ := OracleWhnf.ok_of_bind hrun'
  obtain ⟨hmj, rfl, rfl⟩ := getOrFail_run hm0
  dsimp only at hr6
  rw [runPure_read_bind, runPure_read_bind, runPure_bind, runPure_liftM, typeLevel_run] at hr6
  rcases hTL : Pure.typeLevel ⟨decls⟩ oracleFuel tc'.locals mj with err | u
  · rw [hTL] at hr6; cases hr6
  rw [hTL] at hr6
  dsimp only [Except.map] at hr6
  rw [ok_bind', ok_bind'] at hr6
  dsimp only at hr6
  -- the arguments
  have hsub : ∀ l : List Lean.Expr, (∀ a ∈ l, a ∈ as) → ∀ a ∈ l,
      (∀ d ls, OccursAt d ls a → InScope tc' lps' S' d ls) ∧ MachineFree cfg a ∧ NatPlain cfg a ∧
        RecShaped cfg decls a ∧ ∃ a', TrM E B lps' Γ' Δ' a a' ∧ ∃ A, E[Γ'] ⊢ a' : A :=
    fun l hl a ha => hargs' a (hl a ha)
  -- the minor premises
  rw [runPure_bind] at hr6
  obtain ⟨⟨⟨ms, st₈⟩, ps₈⟩, hms, hr7⟩ := OracleWhnf.ok_of_bind hr6
  rw [show ((as).toArray.extract (rv.numParams + rv.numMotives)
      (rv.numParams + rv.numMotives + rv.numMinors)).toList =
      ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors by simp] at hms
  have hmsub : ∀ a ∈ ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors,
      a ∈ as := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  obtain ⟨hlenm, hersm, hdepsm, hgrm⟩ := visitExpr_mapM (fun e => ih.expr fuel (by omega) e)
    hctx' hsc' (hsub _ hmsub) hok' hms
  dsimp only at hr7
  rw [runPure_bind] at hr7
  obtain ⟨⟨⟨app, st₉⟩, ps₉⟩, happ, hr8⟩ := OracleWhnf.ok_of_bind hr7
  cases fuel with
  | zero => rw [visitAppArgs] at happ; cases happ
  | succ j =>
  rw [show (as).toArray.extract (rv.numParams + rv.numMotives + rv.numMinors)
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) =
      (((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
        (rv.numIndices + 1)).toArray by simp; congr 1; omega] at happ
  have hisub : ∀ a ∈ ((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
      (rv.numIndices + 1), a ∈ as := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  obtain ⟨as', rfl, hlena, hersa, hdepsa, hgra⟩ := visitAppArgs_list
    (fun e => ih.expr j (by omega) e) (hctx'.mono hgrm.next) hsc' (hsub _ hisub)
    hgrm.inv happ
  dsimp only at hr8
  rw [show (as).toArray.extract
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) =
      ((as).drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)).toArray
      by simp] at hr8
  have hxsub : ∀ a ∈ (as).drop (rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1), a ∈ as := fun a ha => List.mem_of_mem_drop ha
  obtain ⟨ex', rfl, hlenx, hersx, hdepsx, hgrx⟩ := visitAppArgs_list
    (fun e => ih.expr j (by omega) e) (hctx'.mono (hgrm.trans hgra).next) hsc'
    (hsub _ hxsub) hgra.inv hr8
  -- the shapes
  have hlenmin : minors.length = rv.numMinors := by
    rw [recShape_length hsh, List.length_map, hmc]
  have hA := hlen'
  have hmj' : (as)[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]? = some mj := by
    simpa using hmj
  obtain ⟨hd1, hd2⟩ := hdir mj u hmj' hTL
  -- the member of the fixpoint
  have hrm' := hrm
  rw [hivs1, hmot] at hrm'
  simp [recMembers, Option.bind_eq_some_iff] at hrm'
  obtain ⟨indid, hid, masks, hmasks, hmeq⟩ := hrm'
  have hcvs := (RecWhred.recBlock?_single hall (hivs1 ▸ hblk)).2
  have hlen : minors.length = iv.ctors.length := by omega
  have hcs : (List.range (min iv.ctors.length minors.length)).map (fun ci =>
      (ci, (minors.take iv.ctors.length)[ci]?.getD default, masks[ci]?.getD #[])) =
      SimRec.recCs minors := by
    unfold SimRec.recCs
    rw [← hlen, Nat.min_self, List.take_length]
    refine List.map_congr_left fun ci hci => ?_
    have hci' := List.mem_range.1 hci
    simp only [List.getD_eq_getElem?_getD, Prod.mk.injEq, true_and]
    obtain ⟨n, hn⟩ : ∃ n, iv.ctors[ci]? = some n := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hml', hmget⟩ := RecWhred.mapM_get hmasks
    obtain ⟨mk, hmk, hfk⟩ := hmget ci n hn
    obtain ⟨-, hcget⟩ := RecWhred.mapM_get hcvs
    obtain ⟨cv, hcv, hcvd⟩ := hcget ci n hn
    obtain ⟨mi, hmi, hmf, -⟩ := hmin ci cv hcv
    rw [hmk, hmi]
    simp only [Option.getD_some]
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hfk
    unfold ctorFields at hk
    unfold EvalEnv.ctorOf? at hcvd
    split at hcvd
    · rename_i cv' hcv'
      cases hcvd
      rw [hcv'] at hk
      cases hk
      rw [hmf]
    · cases hcvd
  have hrc : ∀ c ∈ SimRec.recCs minors,
      c.2.2 = Array.replicate c.2.1.fields.length .keep ∧ c.2.1.ihs = [] ∧ c.1 < rv.numMinors := by
    intro c hc
    unfold SimRec.recCs at hc
    obtain ⟨ci, hci, rfl⟩ := List.mem_map.1 hc
    have hci' := List.mem_range.1 hci
    refine ⟨rfl, hnoih _ _ hsh _ ?_, by omega⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci', Option.getD_some]
    exact List.getElem_mem _
  have hjx : jx = 0 := by
    rw [hall, List.idxOf?_eq_some_iff] at hj
    obtain ⟨hj1, -, -⟩ := hj
    simpa using hj1
  subst hjx
  rw [hcs] at hmeq
  set mem : RecMember := ⟨iv.name, xs ++ [x], indid, SimRec.recCs minors⟩ with hmemdef
  have hcF : closedn rv.numMinors (recFix rv.numMinors rv.numParams (!u.isNeverZero)
      s3.1.toList 0) = true ∧ ∀ y, hasFVar y (recFix rv.numMinors rv.numParams (!u.isNeverZero)
      s3.1.toList 0) = false := by
    rw [← hmeq]
    exact recFix_closed_idx (m := mem) rfl hrc
  have hRF : RecFixOf E B (evalEnvOf view cfg decls) rv us minors
      (recFix rv.numMinors rv.numParams (!u.isNeverZero) s3.1.toList 0) :=
    ⟨ivs, cvs, motives, _, T, iv, 0, !u.isNeverZero, hblk, hsh, hlenmin, hrm, hmaj, hivT,
      hj, fun h => hd1 (by simpa using h), fun h iv' hiv' h1 => fieldsErasable_of_phase hG.prog hG.sub hG.deps
        (recBlock?_found hblk iv' hiv')
        (hG.phase _ (findDecl_eq_some (recBlock?_found hblk iv' hiv')).1) h1
        (hd2 (by simpa using h) iv' hiv' h1), hss,
      rfl, hcF.1, hcF.2⟩
  -- the indices and the major premise
  set D := rv.numParams + rv.numMotives + rv.numMinors with hD
  set NI := rv.numIndices with hNI
  have hdrop2 : (as).drop (D + NI) = mj :: (as).drop (D + NI + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at hmj'
    cases hmj'
    rfl
  have hlena' : as'.length = NI + 1 := by
    rw [← hlena]; simp; omega
  obtain ⟨isE, a', rfl⟩ : ∃ isE a', as' = isE ++ [a'] :=
    ⟨as'.dropLast, as'.getLast (by intro h; rw [h] at hlena'; simp at hlena'),
      (List.dropLast_append_getLast _).symm⟩
  have hisEl : isE.length = NI := by simp at hlena'; omega
  have htk : ∀ i, i < NI → (((as).drop D).take (NI + 1))[i]? = (((as).drop D).take NI)[i]? := by
    intro i hi
    rw [List.getElem?_take, List.getElem?_take, ite_eq_left (by omega), ite_eq_left hi]
  have hera : Erases E B lps' (evalEnvOf view cfg decls) Γ' Δ' mj a' := by
    refine hersa NI mj a' ?_ (by rw [List.getElem?_append_right (by omega), hisEl]; simp)
    rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop]
    exact hmj'
  have hersI : ∀ (i : Nat) y y', (((as).drop D).take NI)[i]? = some y → isE[i]? = some y' →
      Erases E B lps' (evalEnvOf view cfg decls) Γ' Δ' y y' := by
    intro i y y' h1 h2
    have hi : i < NI := by have := (List.getElem?_eq_some_iff.1 h2).1; omega
    exact hersa i y y' (by rw [htk i hi]; exact h1) (by rw [List.getElem?_append_left (by omega)]; exact h2)
  have hisLl : (((as).drop D).take NI).length = NI := by simp; omega
  have hdec : as = (as).take rv.numParams ++
      ((as).drop rv.numParams).take rv.numMotives ++
      ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors ++
      ((as).drop D).take NI ++ [mj] ++ (as).drop (D + NI + 1) := by
    conv_lhs => rw [← List.take_append_drop rv.numParams (as),
      ← List.take_append_drop rv.numMotives ((as).drop rv.numParams), List.drop_drop,
      ← List.take_append_drop rv.numMinors ((as).drop (rv.numParams + rv.numMotives)),
      List.drop_drop, ← List.take_append_drop NI ((as).drop D), List.drop_drop, hdrop2]
    simp [List.append_assoc]
  -- the closedness of the erasures
  have hclm : ∀ m ∈ ms, closedn 0 m = true := by
    intro m hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have hi' : i < (((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors).length := by
      rw [hlenm]; exact (List.getElem?_eq_some_iff.1 hi).1
    exact closed_of_arg hctx' hargs' (hmsub _ (List.getElem_mem hi'))
      (hersm i _ _ (List.getElem?_eq_getElem hi') hi)
  have hcla : closedn 0 a' = true :=
    closed_of_arg hctx' hargs' (List.mem_of_getElem? hmj') hera
  have hclI : ∀ b ∈ isE, closedn 0 b = true := by
    intro b hb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
    have hil : i < NI := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
    obtain ⟨y, hy⟩ : ∃ y, (((as).drop D).take NI)[i]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hya : y ∈ as := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_getElem? hy))
    exact closed_of_arg hctx' hargs' hya (hersI i y b hy hi)
  have hclA : ∀ b ∈ isE ++ [a'], closedn 0 b = true := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hclI b hb
    · rw [List.mem_singleton.1 hb]; exact hcla
  have hclx := closed_of_args (hctx'.mono ((hgrm.trans hgra)).next) hargs' hxsub hlenx hersx
  have hlift : (isE ++ [a']).map (lbLift rv.numMinors 0) = isE ++ [a'] := by
    conv_rhs => rw [← List.map_id (isE ++ [a'])]
    exact List.map_congr_left fun b hb => TargetLift.lbLift_closedn _ _ 0 (hclA b hb)
  have hform : List.foldr (fun x b => LBTerm.letIn (binderNameOf x.2.name) x.1 b)
      (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList 0) (isE ++ [a'])) (ms.zip minors) =
      recLets 0 (ms.zip minors) (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList 0) ((isE ++ [a']).map (lbLift rv.numMinors 0))) := by
    rw [RecLam.recLets_closed _ 0 _ fun p hp => hclm p.1 (List.of_mem_zip hp).1, hlift]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hform]
    conv_lhs => rw [hdec]
    refine Erases.recLet hcr hRF ?_ ?_ ?_ hisLl hlenm hersm (by rw [hisLl, hisEl]) hersI hera
      hlenx hersx
    · simp; omega
    · simp; omega
    · simp; omega
  · have hlets : ∀ (zs : List (LBTerm × RecMinor)) (b : LBTerm),
        (∀ p ∈ zs, ErasesDeps E B (evalEnvOf view cfg decls) st₁'.gdecls p.1) →
        ErasesDeps E B (evalEnvOf view cfg decls) st₁'.gdecls b →
        ErasesDeps E B (evalEnvOf view cfg decls) st₁'.gdecls
          (zs.foldr (fun x b => LBTerm.letIn (binderNameOf x.2.name) x.1 b) b) := by
      intro zs b hz hb
      induction zs with
      | nil => exact hb
      | cons z zs ih => exact .letIn (hz z (.head _)) (ih fun p hp => hz p (.tail _ hp))
    refine deps_mkApps_intro (hlets _ _ (fun p hp => ?_) ?_) hdepsx
    · exact ErasesDeps.ext (hgra.trans hgrx).ext (hdepsm p.1 (List.of_mem_zip hp).1)
    · refine deps_mkApps_intro ?_ fun b hb => ErasesDeps.ext hgrx.ext (hdepsa b hb)
      have hmemm : mem ∈ s3.1.toList := by rw [← hmeq]; exact List.mem_singleton_self _
      obtain ⟨hidm, iv', hiv', hname⟩ := MutFrag.recMembers_indid ivs motives 0 _ hrm mem hmemm
      obtain ⟨q, hq⟩ := hI' iv' hiv'
      rw [← hmeq]
      refine deps_recFix_idx (m := mem) rfl (fun c hc => ⟨(hrc c hc).1, (hrc c hc).2.1⟩) hidm ?_
      rw [hname]
      exact StateLemmas.ErasesInd.ext ((hgrm.trans hgra).trans hgrx).ext
        (hok'.inductives iv'.name _ hq).2.1
  · exact (hgrm.trans hgra).trans hgrx
  · rw [hform]
    refine RecLam.closedn_mkApps.2 ⟨?_, hclx⟩
    have := RecLam.closedn_recLets (ms.zip minors) 0 0
      (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList 0) ((isE ++ [a']).map (lbLift rv.numMinors 0)))
      (fun p hp => hclm p.1 (List.of_mem_zip hp).1) ?_
    · simpa using this
    have hz : (ms.zip minors).length = rv.numMinors := by
      rw [List.length_zip, ← hlenm, hlenmin]; simp; omega
    rw [hz]
    refine RecLam.closedn_mkApps.2 ⟨by simpa using hcF.1, fun b hb => ?_⟩
    rw [hlift] at hb
    exact TargetLift.closedn_mono _ 0 _ (hclA b hb) (Nat.zero_le _)

/-- **The static step of a spine of an indexed recursor** (the grammar's `indexed` constructor):
the minors have no induction hypotheses, so Metalean's field orders are the identity
(`RecWhred.orders_identity`) and the arguments of a typed spine are translated and typed
(`RecWhred.satTr_recr_typed`); no premise beyond the shape. -/
theorem rec_args_typed_idx (hG : Steps.CoreEnv E B P decls view cfg) {c : Name} {us : List Level}
    {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor}
    (hcr : findDecl decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ mi ∈ minors, mi.ihs = [])
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t U : Metalean.Expr ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    (hfn : e.getAppFn = .const c us) (he : TrM E B lps Γ Δ e t) (ht : E[Γ] ⊢ t : U) :
    ∀ a ∈ Steps.spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
  have hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []) := by
    intro mi hmi; rw [hnoih mi hmi]; rfl
  exact Steps.rec_args_typed hG hcr hall hcT hblk hshape hihs hΓ hfn he ht


/-- **`Steps.visitApp_rec` at an indexed recursor**: `visitApp` at a spine whose head
is the recursor of one inductive with indices whose minors have no induction hypotheses, outside the
cases the eraser keeps as constants, through `visitRec_spec_idx` (the typing of the arguments by
`rec_args_typed_idx`). In place of `RecShaped` of the spine it takes the shape of the arguments
(`hrfA`) and the facts of `Steps.recInFragment_facts`'s second disjunct for the head. -/
theorem visitApp_rec_idx (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Lean.Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e) (hnp : NatPlain cfg e)
    {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    (hRn : rv.name = mkRecName T) (hall : rv.all = (T :: List.nil))
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some ((iv :: List.nil), cvs))
    (hivT : findDecl decls T = some (.inductInfo iv))
    {motives : List (List Name)} {minors : List RecMinor}
    (hsh : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ motives minors, recShape rv.numParams rv.numMotives rv.type
      (cvs.map (·.numFields)) = some (motives, minors) → ∀ mi ∈ minors, mi.ihs = List.nil)
    (hnsc : recStaysConstant cfg.nat rv (iv :: List.nil) cvs = false)
    (hlp : rv.levelParams.length ≠ iv.levelParams.length)
    (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a) (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hoccA⟩ := hQ (Q := fun x => ∀ d ls, OccursAt d ls x → InScope tc lps S d ls)
    (fun f a h => ⟨fun d ls hd => h d ls (.inl hd), fun d ls hd => h d ls (.inr hd)⟩) hocc
  obtain ⟨-, hmfA⟩ := hQ (Q := MachineFree cfg) (fun _ _ h => h) hmf
  obtain ⟨-, hnpA⟩ := hQ (Q := NatPlain cfg) (fun _ _ h => h) hnp
  have hT : T ∈ rv.all := by rw [hall]; exact List.mem_singleton_self _
  have hcT : c = mkRecName T := (findDecl_eq_some hrv).2.symm.trans hRn
  obtain ⟨U, hU⟩ := ht
  have htyped := rec_args_typed_idx hG hrv hall hcT hblk hsh (hnoih _ _ hsh) hctx.wf hfn he hU
  have hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ MachineFree cfg a ∧
      NatPlain cfg a ∧ RecShaped cfg decls a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hoccA a ha, hmfA a ha, hnpA a ha, hrfA a ha, htyped a ha⟩
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ f1 =>
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  cases f1 with
  | zero => rw [visitConstApp] at hrun; cases hrun
  | succ f2 =>
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  rename_i c' us' hc'
  rw [hfn] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) c) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls c, st), ps) = _; rw [hci], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) c) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls c, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) c) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.recInfo rv), st), ps) by
    show Except.ok ((findConst decls c, st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hrv], ok_bind'] at hrun
  dsimp only at hrun
  exact visitRec_spec_idx hG ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩
    hrv hT hcT hblk hall rfl hivT hnoih hnsc hlp hfn he ⟨U, hU⟩ hctx hsc hargs hok hrun


end EraseProof.StepsIdx
