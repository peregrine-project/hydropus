import NaturalModel.Struct3.Fund
import EraseProof.Test.NV2Model

/-!
# Large elimination from a proposition: the recursor of `T`

`T` is the block `tBlock` of the `NV2` test (`inductive T : Prop | i`, one constructor without fields). Its
recursor eliminates into every universe; the major premise is a proof and is erased. The erasure
of `T.rec m h` is the erasure of the minor premise `m` (`Ep.recr ηT 0 [m] _ = m`). In every model:
by proof irrelevance the value of `h` is that of `T.i`, so by Metalean's `ι` rule (`iota_T`) the
value of the recursor is that of `m`, and the type of `m` is the motive at `h`. `real_recrT`.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NV2 (tSig tBlock mTT mI indT_typed mI_typed)
open NaturalModel.SetModel.Real (RParams ErParams)

universe u

variable {ζ : Sigs} {E : Env ζ} {ηT : Head ζ (.inductive tSig)}

section Iota

variable {n : Nat} {l : Level 0} {ms : Fin tSig.nsorts → Expr ζ 0 n}
  {mins : (s : Fin tSig.nsorts) → Fin (tSig.nctors s) → Expr ζ 0 n}

theorem motiveType_T (ht : (E.get ηT).block = tBlock) :
    (E.get ηT).block.motiveType ηT Fin.elim0 (Fin.elim0 : Fin 0 → Expr ζ 0 n) l 0 =
      .forallE (.ind ηT 0 Fin.elim0 Fin.elim0 Fin.elim0) (.sort l) := by
  rw [ht]
  simp! [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele]

theorem iotaType_T :
    (E.get ηT).block.iotaType ηT Fin.elim0 Fin.elim0 ms 0 0 Fin.elim0 Fin.elim0 =
      .app (ms 0) (mI ηT) := by
  simp [Inductive.iotaType, Inductive.motiveResult, mI]

theorem caseFnType_T (ht : (E.get ηT).block = tBlock) :
    (E.get ηT).block.caseFnType ηT Fin.elim0 Fin.elim0 ms 0 0 = .app (ms 0) (mI ηT) := by
  rw [← iotaType_T, ht]
  show (tBlock (ζ := ζ)).caseType ηT Fin.elim0 Fin.elim0 ms 0 0 = _
  simp only [Inductive.caseType, Inductive.iotaType]
  congr 1
  · funext i; exact i.elim0
  · congr 1 <;> funext i <;> exact i.elim0

theorem iotaRhs_T (ht : (E.get ηT).block = tBlock) :
    (E.get ηT).block.iotaRhs ηT Fin.elim0 l Fin.elim0 ms mins 0 0 Fin.elim0 Fin.elim0 =
      mins 0 0 := by
  rw [ht]
  simp [Inductive.iotaRhs]

/-- **The `ι` rule of `T`.** -/
theorem iota_T (ht : (E.get ηT).block = tBlock) {Γ : Ctx ζ 0 0 n}
    (hal : (E.get ηT).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ (Fin.elim0 p : Expr ζ 0 n) :
      (E.get ηT).block.paramType Fin.elim0 Fin.elim0 p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηT).block.motiveType ηT Fin.elim0 Fin.elim0 l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get ηT).block.caseFnType ηT Fin.elim0 Fin.elim0 ms s c) :
    E[Γ] ⊢ .recr ηT 0 Fin.elim0 l Fin.elim0 ms mins
        (fun index => ((E.get ηT).block.ctors 0 0).targetIndex Fin.elim0 Fin.elim0 Fin.elim0 index)
        (mI ηT) ≡ mins 0 0 : .app (ms 0) (mI ηT) := by
  have hms' : E[Γ] ⊢ ms 0 : .forallE (.ind ηT 0 Fin.elim0 Fin.elim0 Fin.elim0) (.sort l) := by
    rw [← motiveType_T ht]; exact hms 0
  have hc : E[Γ] ⊢ mI ηT : .ind ηT 0 Fin.elim0 Fin.elim0 Fin.elim0 := mI_typed ht
  have hidx : (fun index => ((E.get ηT).block.ctors 0 0).targetIndex Fin.elim0 Fin.elim0
      (Fin.elim0 : Fin 0 → Expr ζ 0 n) index) = Fin.elim0 := funext fun i => i.elim0
  have happ : E[Γ] ⊢ .app (ms 0) (mI ηT) : .sort l := by
    have h := Defeq.appDF (indT_typed ht) .sortDF hms' hc .sortDF
    simpa [Expr.inst, Expr.subst] using h
  have hty : E[Γ] ⊢ (E.get ηT).block.iotaType ηT Fin.elim0 Fin.elim0 ms 0 0 Fin.elim0 Fin.elim0 :
      .sort l := by rw [iotaType_T]; exact happ
  have hl : E[Γ] ⊢ (E.get ηT).block.iotaLhs ηT Fin.elim0 l Fin.elim0 ms mins 0 0 Fin.elim0
      Fin.elim0 : (E.get ηT).block.iotaType ηT Fin.elim0 Fin.elim0 ms 0 0 Fin.elim0 Fin.elim0 :=
    Defeq.recrDF hal hps hms hmins (fun i => i.elim0) (by rw [hidx]; exact hc) hty
  have hr : E[Γ] ⊢ (E.get ηT).block.iotaRhs ηT Fin.elim0 l Fin.elim0 ms mins 0 0 Fin.elim0
      Fin.elim0 : (E.get ηT).block.iotaType ηT Fin.elim0 Fin.elim0 ms 0 0 Fin.elim0 Fin.elim0 := by
    rw [iotaRhs_T ht, iotaType_T, ← caseFnType_T ht]; exact hmins 0 0
  -- Upstream's `iota` needs `LargeElim`; with `l = 0` both sides are proofs of `iotaType`.
  have h : E[Γ] ⊢ (E.get ηT).block.iotaLhs ηT Fin.elim0 l Fin.elim0 ms mins 0 0 Fin.elim0
      Fin.elim0 ≡ (E.get ηT).block.iotaRhs ηT Fin.elim0 l Fin.elim0 ms mins 0 0 Fin.elim0
      Fin.elim0 : (E.get ηT).block.iotaType ηT Fin.elim0 Fin.elim0 ms 0 0 Fin.elim0 Fin.elim0 := by
    rcases hal with hle | rfl
    · exact Defeq.iota hle hps hms hmins (fds := Fin.elim0) (recFds := Fin.elim0)
        (fun f => f.elim0) (fun f => f.elim0) hty hl hr
    · exact Defeq.proofIrrel hty hl hr
  rw [iotaRhs_T ht, iotaType_T] at h
  exact h

end Iota

variable {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ}

/-- **Large elimination from `T`**: the recursor of `T` with an erased major premise is
realised by the erasure of its minor premise. The node may have arguments convertible to typed
ones (the right side of `recrDF`). -/
theorem real_recrT (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (ht : (E.get ηT).block = tBlock) (hEp : ∀ x m, Ep.recr ηT 0 (x :: List.nil) m = x)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin tSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin tSig.nparams → Expr ζ 0 n} {ms : Fin tSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin tSig.nsorts) → Fin (tSig.nctors s) → Expr ζ 0 n}
    {is : Fin (tSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hal : (E.get ηT).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get ηT).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηT).block.motiveType ηT ls ps l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get ηT).block.caseFnType ηT ls ps ms s c)
    (hmaj : E[Γ] ⊢ maj : .ind ηT s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηT s ls l ps' ms' mins' is' maj' ≡ .recr ηT s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηT).block.caseFnType ηT ls ps ms s c)
    (ihmins : ∀ s c, Real E H S Ep pf Γ (mins' s c) ((E.get ηT).block.caseFnType ηT ls ps ms s c)) :
    Real E H S Ep pf Γ (.recr ηT s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hres hl
  have hp : pf Γ (.recr ηT s ls l ps' ms' mins' is' maj') = false := by
    simpa using (hpf Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : ps = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : is = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : ps' = Fin.elim0 := funext fun i => i.elim0
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep pf Γ (mins' s c)) =
      erS Ep pf Γ (mins' 0 0) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL, show ((0 : Fin 1) : Nat) = 0 from rfl, hEp]
  have CM := ihmins 0 0 γ σ hσ
  have hval : den E M H ν0 Γ maj γ = den E M H ν0 Γ (mI ηT) γ :=
    (snd hE HS hΓ (Defeq.proofIrrel (indT_typed ht) hmaj (mI_typed ht)) hγ).1
  have hiota := snd hE HS hΓ (iota_T ht hal hps hms hmins) hγ
  have hv : den E M H ν0 Γ (mins' 0 0) γ =
      den E M H ν0 Γ (.recr ηT 0 Fin.elim0 l Fin.elim0 ms' mins' is' maj') γ := by
    rw [(snd hE HS hΓ (hmins' 0 0) hγ).1, ← hiota.1, (snd hE HS hΓ hd' hγ).1, den_recr, den_recr,
      hval]
    congr 1
    funext i; exact i.elim0
  have hT : M.decode (den E M H ν0 Γ
        ((E.get ηT).block.caseFnType ηT Fin.elim0 Fin.elim0 ms 0 0) γ) =
      M.decode (den E M H ν0 Γ (Inductive.motiveResult (ms 0) Fin.elim0 maj) γ) := by
    rw [caseFnType_T ht]
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app, hval]
  rw [hv, hT] at CM
  exact CM

end NaturalModel.Struct3
