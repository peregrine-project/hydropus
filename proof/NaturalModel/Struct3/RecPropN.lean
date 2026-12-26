import NaturalModel.Struct3.RecProp

/-!
# Large elimination from propositional blocks with several sorts

`propSigN nl np m k nidx`: `m` sorts, one constructor per sort whose `k s` ordinary fields are
propositions, no recursive field, indices `nidx s`, the block at level `0`. Such a block is a
subsingleton. With erasure parameters whose recursor at the sort `s` is the `s`-th minor premise
applied to `k s` boxes, `rec` at `s` with an erased major premise is realised (`real_recrPropN`,
the proof of `real_recrProp` at the sort `s`).
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams substl_app substl_closed Ev final_box)

universe u

variable {M : StructModel.{u}}

/-- `m` sorts, one constructor each with `k s` ordinary and no recursive fields. -/
abbrev propSigN (nl np m : Nat) (k nidx : Fin m → Nat) : IndSig where
  nlevels := nl
  nparams := np
  nsorts := m
  nindices s := nidx s
  nctors _ := 1
  ctors s _ := { nfields := k s, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ρ : RParams}
  {S' : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ} {Sm : SmallModel M}

/-- **Large elimination from a propositional block with `m` sorts**: `rec` at the sort `s` with an
erased major premise is realised by the erasure of the minor premise of `s` applied to `k s`
boxes. -/
theorem real_recrPropN {nl np m : Nat} {k nidx : Fin m → Nat}
    {η : Head ζ (.inductive (propSigN nl np m k nidx))}
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hOK : BlockOK Sm (recrVal Sm) E H η)
    (hlev : (E.get η).block.level = .zero)
    (hfl : ∀ s f, (((E.get η).block.ctors s 0).ordinary f).level = .zero)
    (hEp : ∀ (s : Fin m) (xs : List LBTerm) (t : LBTerm), Ep.recr η s xs t = appBoxes (k s) (xs.getD s .box))
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin m}
    {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin m → Expr ζ 0 n}
    {mins : (s : Fin m) → Fin 1 → Expr ζ 0 n}
    {is : Fin (nidx s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' ≡ .recr η s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (ihmins : ∀ s c, Real E H S' Ep pf Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c)) :
    Real E H S' Ep pf Γ (.recr η s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hres hl
  have hp : pf Γ (.recr η s ls l ps' ms' mins' is' maj') = false := by
    simpa using (hpf Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hOK
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' := envWF_of_snoc hE₀
  have hblk : (E.get (Head.here.map pre.sigs)).block = (I₀.map stepP).map pre.sigs := by
    rw [Env.get_map]; rfl
  have hlev₀ : I₀.level = .zero := by rw [hblk] at hlev; exact hlev
  have hfl₀ : ∀ f, ((I₀.ctors s 0).ordinary f).level = .zero := fun f => by
    have h := hfl s f; rw [hblk] at h; exact h
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have flat : ∀ {j : Nat} (f : Fin j → LBTerm), (List.ofFn fun s => [f s]).flatten = List.ofFn f := by
    intro j f
    induction j with
    | zero => rfl
    | succ j ih => simp [List.ofFn_succ, ih (fun i => f i.succ)]
  have hL : (List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep pf Γ (mins' s c))).getD s
      .box = erS Ep pf Γ (mins' s 0) := by
    have e : List.flatten (List.ofFn fun s : Fin m => List.ofFn fun c : Fin 1 =>
        erS Ep pf Γ (mins' s c)) = List.ofFn fun s : Fin m => erS Ep pf Γ (mins' s 0) :=
      flat _
    rw [e]
    simp [List.getD_eq_getElem?_getD]
  rw [erS, boxIf_of_not hp, hEp, hL]
  have CM := ihmins s 0 γ σ hσ
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change M.Mem _ (M.decode (Block.indVal E₀ M H₀ I₀ _ _ Sm s _)) at hmem
  have h0 : Level.eval (fun i => (ls i).eval ν0) I₀.level = 0 := by rw [hlev₀]; rfl
  simp only [Block.indVal, h0] at hmem
  rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨hnone, hne⟩ := hmem
  have hne : Nonempty (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) ⟨s, fun i => den E M H ν0 Γ (is i) γ⟩) := hne
  -- the value of the recursor
  have hrec : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) γ =
      recrVal Sm ζ₀ E₀ H₀ _ I₀ s (fun i => (ls i).eval ν0) (l.eval ν0)
        (fun p => den E M H ν0 Γ (ps p) γ) (fun t => den E M H ν0 Γ (ms t) γ)
        (fun t c => den E M H ν0 Γ (mins t c) γ) (fun i => den E M H ν0 Γ (is i) γ)
        (den E M H ν0 Γ maj γ) := by
    rw [den_recr, hX.recr Head.here]; rfl
  unfold recrVal at hrec
  simp only [h0, hne, ↓reduceDIte] at hrec
  revert hrec
  generalize Classical.choice hne = t
  intro hrec
  cases t with
  | sup x a ch =>
  obtain ⟨c, fv, hfv, htgt⟩ := a
  obtain rfl : c = 0 := Subsingleton.elim _ _
  erw [Block.recVal_sup] at hrec
  simp only [append_nil_right] at hrec
  have hv : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') γ =
      appChain (den E M H ν0 Γ (mins' s 0) γ) fv := by
    rw [(snd hE HS hΓ hd' hγ).1, hrec, (snd hE HS hΓ (hmins' s 0) hγ).1]
  have hfn := fields_none hE₀' hI₀ (HS₀ _) hfl₀ hfv
  have ihps : ∀ p, Sound E M H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env M H ν0 hE HS (hps p) hΓ γ hγ
  have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hfv
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓcase := (hB.caseTele (s := s) (c := 0) hΓ hps hms).appendCtxWF hΓ
  have hct := caseType_typed pre hX hE hE₀ hΓ (s := s) (c := 0) hps hms
  have C := comp_appBoxes_none (S := S') hE HS _ hΓcase hct hl hfn (by exact hγf) (by exact CM)
  have hcty := den_caseType pre hX hE hE₀ hΓ (ν := ν0) (s := s) (c := 0) hps hms γ fv Fin.elim0
    Fin.elim0
  simp only [append_nil_right] at hcty
  have hc0 : Block.ctorVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ)
      Sm s 0 fv Fin.elim0 = none := by
    simp only [Block.ctorVal, h0]
  have htgt' : Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) s 0
      fv = fun i => den E M H ν0 Γ (is i) γ := htgt
  have hbody : den E M H ν0 (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele
      (Head.here.map pre.sigs) ls ps ms s 0)
      ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms s 0)
      (show Fin (n + k s) → M.Obj from Fin.append γ fv) =
        den E M H ν0 Γ (Inductive.motiveResult (ms s) is maj) γ := by
    rw [hcty, hc0, htgt']
    simp only [Inductive.motiveResult, den_app, den_apps, hnone]
  rw [hbody] at C
  show CompR ρ _ _
  rw [hv, substl_appBoxes]
  exact C

end NaturalModel.Struct3
