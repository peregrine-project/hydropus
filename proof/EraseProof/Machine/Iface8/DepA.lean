import EraseProof.Core.StepsCasesBox
import EraseProof.Core.StepsCasesCase
import EraseProof.Machine.DepClosedA

/-!
# Two facts on the universe of `casesOn` under `DepClosedA`

`DepClosedA decls ax` says that a list of declarations is closed under dependencies, except that the
values of the declarations selected by `ax` (the axiomatized ones) may mention other constants. For
a recognized, typed `casesOn` application whose constant and inductive differ in the number of
universe parameters (large elimination):

* `fieldsErasable_reducedA`: if the sort `u` of the discriminant's type is not never zero and the
  inductive's sort satisfies `SortZeroOrPos`, the fields of the constructors are erasable;
* `subsingleton_largeA`: the inductive is a `Subsingleton`.

The proofs read of `DepClosedA` only that the constructors of an inductive are declared, so `ax` is
arbitrary.

Counterpart: MetaRocq's `Subsingleton` (`MR P/PCUICElimination.v:45`); `elim_only_at_universe_zero`
of Lean's kernel (`src/kernel/inductive.cpp`).
-/

open Lean Erasure
open Metalean (Defeq TypeEq EnvWF WHRedS)
open EraseProof.Machine (DepClosedA)

namespace EraseProof

namespace StepsCases

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name}

/-- **The fields are erasable** for a typed `casesOn` with large elimination, when the sort `u` of the
discriminant's type is not never zero and `SortZeroOrPos` holds of the inductive. The proof reads
only the constructors conjunct of `DepClosedA`. Counterpart: `elim_only_at_universe_zero` of Lean's
kernel (`src/kernel/inductive.cpp`). -/
theorem fieldsErasable_reducedA {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {ax : ConstantInfo → Bool} (hdc : DepClosedA σ.decls ax) (hidx : NoIndexFields σ.decls)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {c : Name} {ci : CasesInfo} {iv : InductiveVal} {d : DefinitionVal} {us : List Level}
    {as : List Lean.Expr} {t T : Metalean.Expr ζ lps.length n} {u : Level}
    (hci : casesInfo? σ.decls c = some ci) (hcs : σ.casesOn? c = some iv)
    (hd : findDecl σ.decls c = some (.defnInfo d))
    (hlp : d.levelParams.length ≠ iv.levelParams.length) (hsat : casesArity iv ≤ as.length)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : E[Γ] ⊢ t : T)
    (hlev : ∀ m m'', as[casesMajor iv]? = some m → TrM E B lps Γ Δ m m'' →
      (∃ M, E[Γ] ⊢ m'' : M) →
      ∃ l M, TrLevel lps u = some l ∧ E[Γ] ⊢ m'' : M ∧ E[Γ] ⊢ M : .sort l)
    (hu : u.isNeverZero = false) :
    SortZeroOrPos iv → FieldsErasable E B iv.name := by
  obtain ⟨t₁, F, xs, -, -, ι, η, s, L, l, ps, ms, mins, is, m, m'', hm, hBT, hm'', hR, -, hlv,
    -⟩ := cases_sat_split henv hE hsub hΓ hcs hd hsat he ht
  have hLE : LeanLargeElim (E.get η).block :=
    Classical.byContradiction fun h => hlp (hlv.2 h)
  obtain ⟨-, hps, -, -, his, hmaj⟩ := Defeq.recr_typed hE hR
  obtain ⟨l₁, M, hTr, hmM, hMl⟩ := hlev m m'' hm hm'' ⟨_, hmaj⟩
  -- the sort of the discriminant's type is the block's level at `L`, zero somewhere
  have hl₁ : l₁ = (E.get η).block.level{L} := by
    obtain ⟨l₂, hMI⟩ := TypeEq.sort_uniq hE hΓ (Defeq.uniqTy hE hΓ hmM hmaj)
    have h1 := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hMI.left hMl)
    have h2 := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hMI.right (Defeq.indDF hps his).left)
    rw [← h1, h2]
  obtain ⟨ν, hν⟩ : ∃ ν, l₁.eval ν = 0 := by
    by_contra hne
    have h := (TrLevel.isNeverZero_iff hTr).2 fun ν hν => hne ⟨ν, hν⟩
    rw [hu] at h
    cases h
  rw [hl₁] at hν
  -- the block's ctors have no index variable among their fields
  obtain ⟨lps₀, Is, Cs, Rs, orders, ⟨⟨_, _, _, _, hblk⟩, -, hfd, -, hind, -⟩, hix⟩ :=
    CasesWhred.ProgEnv.blockIdx henv η
  have hT := hind _ s hBT
  have hivd := SimInd.casesOn?_ind hcs
  have hI := hfd (.inductInfo (Is s)) (by simp [IndBlock.decls, List.mem_ofFn])
  rw [CasesWhred.name_inductInfo, ← hT, SrcDefeq.findDecl_sub hsub hivd] at hI
  cases hI
  obtain ⟨-, -, -, hpI, -, hcsI, -⟩ := hblk.ind s
  have hindI : findConst σ.decls ci.indName = some (.inductInfo (Is s)) := by
    have hcs' := hcs
    simp only [EvalEnv.casesOn?, hci] at hcs'
    split at hcs'
    · cases hcs'
      assumption
    · cases hcs'
  have hnoidx : ∀ (c' : Fin (ι.nctors s)) (i : Fin (ι.nindices s))
      (f : Fin (ι.ctors s c').nfields),
      (((E.get η).block.ctors s c').targetIndices i).isVar ≠ some (ι.nparams + f.val) := by
    intro c' i f hx
    have hany := hix s c' ⟨i, f, hx⟩
    have hmem : (Cs s c').name ∈ (Is s).ctors := by
      rw [hcsI]; exact List.mem_ofFn.mpr ⟨c', rfl⟩
    obtain ⟨ci₀, hci₀⟩ := Option.isSome_iff_exists.1
      ((hdc _ (findDecl_eq_some hivd).1).2.2.1 _ rfl _ hmem)
    have hC := hfd (.ctorInfo (Cs s c')) (by
      simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
      exact .inl (.inr ⟨_, ⟨s, rfl⟩, List.mem_ofFn.mpr ⟨c', rfl⟩⟩))
    rw [CasesWhred.name_ctorInfo, SrcDefeq.findDecl_sub hsub hci₀] at hC
    cases hC
    have hall := hidx c ci (Is s) hci hindI _ hmem _ hci₀
    rw [hpI, List.all_eq_true] at hall
    obtain ⟨x, hx, hxs⟩ := List.any_eq_true.1 hany
    have := hall x hx
    cases x <;> simp_all
  -- the fields of a typed constructor node
  intro hel ι' η' s' hB' ℓ' n' Γ' c' ls ps' fds recFds _ hΓ' ⟨U, hU⟩
  rw [hBT] at hB'
  cases hB'
  have helig : ((E.get η).block.ctors s c').Eligible (E.get η).block.level :=
    eligible_of_sortZeroOrPos henv hE (SrcDefeq.findDecl_sub hsub hivd) hBT hel hLE L hν c'
  have hct := Metalean.Defeq.ctor_typed hE hU
  have hctor := (hE.entryWF η).block.ctors s c'
  refine ⟨fun f => ?_, fun f => ?_⟩
  · rcases helig.ordinary f with hz | ⟨i, hi⟩
    · have hs := hctor.ordinaryFieldExpr f hct.1 hct.2.1
      rw [hz, Metalean.Level.inst_zero] at hs
      exact ⟨_, hct.2.1 f, .inr hs⟩
    · exact absurd hi (hnoidx c' i f)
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

end

end StepsCases

namespace StepsCasesCase

open Steps TravFrame StepsCases

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name}

/-- **The inductive of a typed `casesOn` with large elimination is a `Subsingleton`.** The proof reads
only the constructors conjunct of `DepClosedA`. Counterpart: MetaRocq's `Subsingleton`
(`MR P/PCUICElimination.v:45`). -/
theorem subsingleton_largeA {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {ax : ConstantInfo → Bool} (hdc : DepClosedA σ.decls ax) (hidx : NoIndexFields σ.decls)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {c : Name} {ci : CasesInfo} {iv : InductiveVal} {d : DefinitionVal} {us : List Level}
    {as : List Lean.Expr} {t T : Metalean.Expr ζ lps.length n}
    (hci : casesInfo? σ.decls c = some ci) (hcs : σ.casesOn? c = some iv)
    (hd : findDecl σ.decls c = some (.defnInfo d))
    (hlp : d.levelParams.length ≠ iv.levelParams.length) (hsat : casesArity iv ≤ as.length)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : E[Γ] ⊢ t : T) :
    Subsingleton E B iv.name := by
  obtain ⟨t₁, F, xs, -, -, ι, η, s, L, l, ps, ms, mins, is, m, m'', hm, hBT, hm'', hR, -, hlv,
    -⟩ := StepsCases.cases_sat_split henv hE hsub hΓ hcs hd hsat he ht
  have hLE : LeanLargeElim (E.get η).block :=
    Classical.byContradiction fun h => hlp (hlv.2 h)
  -- the block's ctors have no index variable among their fields
  obtain ⟨lps₀, Is, Cs, Rs, orders, ⟨⟨_, _, _, _, hblk⟩, -, hfd, -, hind, -⟩, hix⟩ :=
    CasesWhred.ProgEnv.blockIdx henv η
  have hT := hind _ s hBT
  have hivd := SimInd.casesOn?_ind hcs
  have hI := hfd (.inductInfo (Is s)) (by simp [IndBlock.decls, List.mem_ofFn])
  rw [CasesWhred.name_inductInfo, ← hT, SrcDefeq.findDecl_sub hsub hivd] at hI
  cases hI
  obtain ⟨-, -, -, hpI, -, hcsI, -⟩ := hblk.ind s
  have hindI : findConst σ.decls ci.indName = some (.inductInfo (Is s)) := by
    have hcs' := hcs
    simp only [EvalEnv.casesOn?, hci] at hcs'
    split at hcs'
    · cases hcs'
      assumption
    · cases hcs'
  have hnoidx : ∀ (c' : Fin (ι.nctors s)) (i : Fin (ι.nindices s))
      (f : Fin (ι.ctors s c').nfields),
      (((E.get η).block.ctors s c').targetIndices i).isVar ≠ some (ι.nparams + f.val) := by
    intro c' i f hx
    have hany := hix s c' ⟨i, f, hx⟩
    have hmem : (Cs s c').name ∈ (Is s).ctors := by
      rw [hcsI]; exact List.mem_ofFn.mpr ⟨c', rfl⟩
    obtain ⟨ci₀, hci₀⟩ := Option.isSome_iff_exists.1
      ((hdc _ (findDecl_eq_some hivd).1).2.2.1 _ rfl _ hmem)
    have hC := hfd (.ctorInfo (Cs s c')) (by
      simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
      exact .inl (.inr ⟨_, ⟨s, rfl⟩, List.mem_ofFn.mpr ⟨c', rfl⟩⟩))
    rw [CasesWhred.name_ctorInfo, SrcDefeq.findDecl_sub hsub hci₀] at hC
    cases hC
    have hall := hidx c ci (Is s) hci hindI _ hmem _ hci₀
    rw [hpI, List.all_eq_true] at hall
    obtain ⟨x, hx, hxs⟩ := List.any_eq_true.1 hany
    have := hall x hx
    cases x <;> simp_all
  -- a constructor node that is a proof
  intro ι' η' s' hB' ℓ' n' Γ' c' ls ps' fds recFds _ hΓ' ⟨U, hU, hUp⟩
  rw [hBT] at hB'
  cases hB'
  obtain ⟨ps₁, fds₁, recFds₁, -, -, -, hind, hUI⟩ := hU.ctor_inv
  have hzero : (E.get η).block.level{ls} = .zero := by
    obtain ⟨l₂, hMI⟩ := TypeEq.sort_uniq hE hΓ' hUI
    have h1 := TypeEq.sort_inj hE hΓ' (Metalean.Defeq.uniqTy hE hΓ' hMI.left hUp)
    have h2 := TypeEq.sort_inj hE hΓ' (Metalean.Defeq.uniqTy hE hΓ' hMI.right hind.left)
    rw [← h2, h1]
  obtain ⟨h1, hsub⟩ := LeanLargeElim.singleton_of_eval_zero hLE ls (ν := fun _ => 0)
    (by rw [hzero]; rfl) c'
  have hct := Metalean.Defeq.ctor_typed hE hU
  have hctor := (hE.entryWF η).block.ctors s c'
  refine ⟨by omega, fun f => ?_, fun f => ?_⟩
  · have hs := hctor.ordinaryFieldExpr f hct.1 hct.2.1
    rw [hsub.field_zero hzero f] at hs
    exact ⟨_, hct.2.1 f, hs⟩
  · exact (Fin.cast (hsub.no_recursive _ c') f).elim0

end

end StepsCasesCase

end EraseProof
