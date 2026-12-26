import NaturalModel.Struct3.PropTele

/-!
# Large elimination from propositional structures

One theorem for every block with one sort and one constructor whose `k` ordinary fields are
propositions and which has no recursive field (`propSig nl np k nidx`, any parameters and
indices, the block at level `0`): such a block is a subsingleton, `rec` eliminates into every
universe, and the erasure of `rec m h` is `m □ ⋯ □` with `k` boxes (`appBoxes`).

* `fields_none`: the field values of a tree are proofs (`none`), from the typing of the field
  types at `Prop` in the block (`CtorWF.ordinaryTele_get`);
* `real_recrProp`: the head of the block satisfies Metalean's `BlockOK` (every model gives it);
  the value of the recursor at a proof is the minor premise applied to the field values of the
  chosen tree; those values give a valuation of the case telescope
  (`ctxVal_ordinaryFieldTele`), at which the case type has the value of the motive at the major
  premise (`den_caseType`: the target indices are the indices of the tree, the constructor value
  is a proof); the realizer of the minor premise applied to `k` boxes realises that value
  (`comp_appBoxes_none`).

`Iff.sig`, the signature of `Iff` and of `andBlock`, is `propSig 0 2 2 0`.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams substl_app substl_closed Ev final_box)

universe u

variable {M : StructModel.{u}}

/-- **The fields of a propositional constructor are proofs**: at a valuation of the fields of a
constructor whose ordinary fields are all propositions, every field value is `none`. -/
theorem fields_none {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M} {ι : IndSig}
    {I₀ : Inductive ζ₀ ι} {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.Obj}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fv : Fin (ι.ctors s c).nfields → M.Obj}
    (hE₀ : EnvWF E₀) (hI₀ : InductiveWF E₀ I₀) (HS₀ : HeadSound E₀ M H₀ us)
    (hlev : ∀ f, ((I₀.ctors s c).ordinary f).level = .zero)
    (h : Block.FieldsOK E₀ M H₀ I₀ us pv s c fv) (f : Fin (ι.ctors s c).nfields) : fv f = none := by
  have hpar₀ : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hctx : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI₀.ctors s c).ordinaryTeleAux _ _) hpar₀
  have hm := ctxVal_get (substFacts hE₀) hctx h (Fin.natAdd _ f)
  have ht := (hI₀.ctors s c).ordinaryTele_get f
  rw [hlev f] at ht
  have hs := (soundness_env M H₀ us hE₀ HS₀ ht hctx _ h).2
  rw [den_sort] at hs
  rw [decode_of_mem_sortVal hs, Fin.append_right] at hm
  exact (M.mem_zero.1 hm).1

/-- The signature of a block with one sort, one constructor, `k` ordinary and no recursive
fields. -/
abbrev propSig (nl np k nidx : Nat) : IndSig where
  nlevels := nl
  nparams := np
  nsorts := 1
  nindices _ := nidx
  nctors _ := 1
  ctors _ _ := { nfields := k, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }

/-- Substitution commutes with applying boxes. -/
theorem substl_appBoxes (σ : List LBTerm) (w : LBTerm) : ∀ k,
    substl σ (appBoxes k w) = appBoxes k (substl σ w)
  | 0 => rfl
  | k + 1 => by
    show substl σ (.app (appBoxes k w) .box) = .app (appBoxes k (substl σ w)) .box
    rw [substl_app, substl_appBoxes σ w k, substl_closed σ .box rfl]

/-- Appending an empty tuple. -/
theorem append_nil_right {α : Type*} {n : Nat} (γ : Fin n → α) (x : Fin 0 → α) :
    Fin.append γ x = γ := funext fun i => Fin.append_left γ x i

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ρ : RParams}
  {S' : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ} {Sm : SmallModel M}

/-- **Large elimination from a propositional structure**: `rec` with an erased major premise is
realised by the erasure of its minor premise applied to `k` boxes. The node may have arguments
convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrProp {nl np k nidx : Nat} {η : Head ζ (.inductive (propSig nl np k nidx))}
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hOK : BlockOK Sm (recrVal Sm) E H η)
    (hlev : (E.get η).block.level = .zero)
    (hfl : ∀ f, (((E.get η).block.ctors 0 0).ordinary f).level = .zero)
    (hEp : ∀ x m, Ep.recr η 0 (x :: List.nil) m = appBoxes k x)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    {mins : (s : Fin 1) → Fin 1 → Expr ζ 0 n}
    {is : Fin nidx → Expr ζ 0 n} {maj : Expr ζ 0 n}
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
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hOK
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' := envWF_of_snoc hE₀
  have hblk : (E.get (Head.here.map pre.sigs)).block = (I₀.map stepP).map pre.sigs := by
    rw [Env.get_map]; rfl
  have hlev₀ : I₀.level = .zero := by rw [hblk] at hlev; exact hlev
  have hfl₀ : ∀ f, ((I₀.ctors 0 0).ordinary f).level = .zero := fun f => by
    have h := hfl f; rw [hblk] at h; exact h
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep pf Γ (mins' s c)) =
      erS Ep pf Γ (mins' 0 0) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL, show ((0 : Fin 1) : Nat) = 0 from rfl, hEp]
  have CM := ihmins 0 0 γ σ hσ
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change M.Mem _ (M.decode (Block.indVal E₀ M H₀ I₀ _ _ Sm 0 _)) at hmem
  have h0 : Level.eval (fun i => (ls i).eval ν0) I₀.level = 0 := by rw [hlev₀]; rfl
  simp only [Block.indVal, h0] at hmem
  rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨hnone, hne⟩ := hmem
  have hne : Nonempty (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) ⟨0, fun i => den E M H ν0 Γ (is i) γ⟩) := hne
  -- the value of the recursor
  have hrec : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) 0 ls l ps ms mins is maj) γ =
      recrVal Sm ζ₀ E₀ H₀ _ I₀ 0 (fun i => (ls i).eval ν0) (l.eval ν0)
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
  have hv : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) 0 ls l ps' ms' mins' is' maj') γ =
      appChain (den E M H ν0 Γ (mins' 0 0) γ) fv := by
    rw [(snd hE HS hΓ hd' hγ).1, hrec, (snd hE HS hΓ (hmins' 0 0) hγ).1]
  have hfn := fields_none hE₀' hI₀ (HS₀ _) hfl₀ hfv
  have ihps : ∀ p, Sound E M H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env M H ν0 hE HS (hps p) hΓ γ hγ
  have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hfv
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓcase := (hB.caseTele (s := 0) (c := 0) hΓ hps hms).appendCtxWF hΓ
  have hct := caseType_typed pre hX hE hE₀ hΓ (s := 0) (c := 0) hps hms
  have C := comp_appBoxes_none (S := S') hE HS _ hΓcase hct hl hfn (by exact hγf) (by exact CM)
  have hcty := den_caseType pre hX hE hE₀ hΓ (ν := ν0) (s := 0) (c := 0) hps hms γ fv Fin.elim0
    Fin.elim0
  simp only [append_nil_right] at hcty
  have hc0 : Block.ctorVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ)
      Sm 0 0 fv Fin.elim0 = none := by
    simp only [Block.ctorVal, h0]
  have htgt' : Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) 0 0
      fv = fun i => den E M H ν0 Γ (is i) γ := htgt
  have hbody : den E M H ν0 (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele
      (Head.here.map pre.sigs) ls ps ms 0 0)
      ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms 0 0)
      (show Fin (n + k) → M.Obj from Fin.append γ fv) =
        den E M H ν0 Γ (Inductive.motiveResult (ms 0) is maj) γ := by
    rw [hcty, hc0, htgt']
    simp only [Inductive.motiveResult, den_app, den_apps, hnone]
  rw [hbody] at C
  show CompR ρ _ _
  rw [hv, substl_appBoxes]
  exact C

end NaturalModel.Struct3
