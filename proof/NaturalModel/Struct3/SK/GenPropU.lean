import NaturalModel.Struct3.SK.GenPropEmpty
import NaturalModel.Struct3.SK.GenRecSortU

/-!
# Subsingletons of any level with propositional fields

A block of `propSigN` (one constructor per sort, propositional ordinary fields, no recursive
fields) of any level, e.g. `PUnit.{u} : Sort u` or `S.{u} (P : Prop) : Sort u | mk (h : P)`, is a
syntactic subsingleton with large elimination at every assignment of its universe levels. Erased
with constructors to `□` and the recursor at the sort `s` to the minor premise of `s` applied to
`k s` boxes (the erasure of `headOC_propLarge`), uniformly in the levels:

* at an assignment where the level is `0`: `real_recrPropN0` (`real_recrPropNK` with the level `0`
  at the node's assignment in place of `level = .zero`);
* at an assignment where the level is positive, with the relation family that relates every tree
  of the block to `□` only: `real_ctorPropU` (constructors), `real_recrPropU` (the recursor: the
  major premise is the value of a tree, its fields are proofs);
* `headOC_propU`: the certificate of the head, for every level.

So a `Sort u` subsingleton with propositional fields is realised with an erasure that does not
depend on the universe arguments; `recGPI` (the erasure `EpX`) is not one (`case_box_stuck`).
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams substl_app substl_closed Ev final_box)
open NaturalModel.Struct3 (propSigN fields_none substl_appBoxes comp_appBoxes_none appBoxes)

universe u

variable {M : StructModel.{u}}

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ρ : RParams}
  {S' : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ} {Sm : SmallModelK M}

/-- **`real_recrPropNK` at an assignment where the level of the block is `0`**, for a block of any
level (`h0'` in place of `level = .zero`). -/
theorem real_recrPropN0 {nl np m : Nat} {k nidx : Fin m → Nat}
    {η : Head ζ (.inductive (propSigN nl np m k nidx))}
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hOK : BlockOK Sm (recrVal Sm) E H η)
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
    (h0' : Level.eval (fun i => (ls i).eval ν0) (E.get η).block.level = 0)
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
  have h0 : Level.eval (fun i => (ls i).eval ν0) I₀.level = 0 := by rw [hblk] at h0'; exact h0'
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


/-! ## Constructor values at a positive level -/

section values

open NaturalModel.Struct3.SK.GP (genSigX treeVal_eqX ctorVal_specX)

variable {nl np m : Nat} {k nidx : Fin m → Nat} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}
  {I : Inductive ζ (propSigN nl np m k nidx)} {us : Fin nl → Nat} {pv : Fin np → M.Obj}
  {S : SmallModelK M} {lev : Nat} (hL : I.level.eval us = lev + 1)
  (hs : ∀ x, S.Small lev (Block.Tree E M H I us pv x))
include hL hs

/-- **The value of a tree is the constructor value of its fields** (no recursive fields), at any
index equal to the target index of the fields. -/
theorem treeVal_eq_ctorValU (s : Fin m) (c : Fin 1) (fv : Fin (k s) → M.Obj)
    (hfv : Block.FieldsOK E M H I us pv s c fv) :
    ∀ (iv : Fin (nidx s) → M.Obj) (h : Block.tgt E M H I us pv s c fv = iv)
      (ch : (b : Block.Pos E M H I us pv ⟨s, iv⟩ ⟨c, fv, hfv, h⟩) →
        Block.Tree E M H I us pv (Block.src E M H I us pv ⟨s, iv⟩ ⟨c, fv, hfv, h⟩ b)),
    Block.treeVal E M H I us pv S ⟨s, iv⟩ (IW.sup _ ⟨c, fv, hfv, h⟩ ch) =
      Block.ctorVal E M H I us pv S s c fv Fin.elim0 := by
  intro iv h ch
  cases h
  have hne : Block.ctorVal E M H I us pv S s c fv Fin.elim0 ≠ none := by
    unfold Block.ctorVal
    rw [hL]
    dsimp only
    rw [dif_pos hs, dif_pos ⟨hfv, fun f => f.elim0⟩, M.enc_ne_zero (by simp)]
    simp
  obtain ⟨hF, ch', ht', -⟩ := ctorVal_specX (I := I) hL hs s c fv Fin.elim0 hne
  obtain rfl : hF = hfv := rfl
  rw [ht']
  congr 2
  funext b
  exact b.1.elim0

end values

/-! ## Positive levels -/

section pos

open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP (genSigX SKX indVal_eqX treeVal_eqX mem_treeValX ctorVal_specX)
open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}
variable (W : TreeRelK (MR hm hi ρ) LBTerm)
variable {nl np m : Nat} {k nidx : Fin m → Nat}
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)}
  (I : Inductive ζ₀ (propSigN nl np m k nidx))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us ≠ 0 → I.level.eval us = lev us + 1)
  (hW : ∀ us pv x t v, W E₀ H₀ I us pv x t v ↔ (Val ρ v ∧ v = .box))
  (hsm : ∀ us, I.level.eval us ≠ 0 → ∀ pv x, (SKX hm hi W).Small (lev us)
    (Block.Tree E₀ (MR hm hi ρ) H₀ I us pv x))
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0)
  (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (propSigN nl np m k nidx))
    (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
  (hE₀ : EnvWF (E₀.snoc (.inductive I)))
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi ρ) H₀ ν)
  {Ep : ErParams ζ}
include hlev hW hsm hE HS hX hE₀ HS₀

/-- **A constructor of the block at a positive level is realised by `□`.** -/
theorem real_ctorPropU
    (hEpc : ∀ s c args, Ep.ctor (Head.here.map pre.sigs) s c args = .box)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin m} {c : Fin 1}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k s) → Expr ζ 0 n}
    (hpos : I.level.eval (fun i => (ls i).eval ν0) ≠ 0)
    {recFds : Fin 0 → Expr ζ 0 n} {T : Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor (Head.here.map pre.sigs) s c ls ps fds recFds : T)
    (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) T := by
  have hlev1 := hlev _ hpos
  have hsm1 := hsm _ hpos
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 hl
  rw [erS, boxIf_of_not hpf, hEpc, NaturalModel.SetModel.Real.substl_box]
  refine compR_val ρ (val_box ρ) ?_
  have hdec := decode_of_typ hE HS hΓ hT hγ
  have e : den E (MR hm hi ρ) H ν0 Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s c
        (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hX.ctor Head.here]; rfl
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ T γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s c
      (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi ρ).enc_ne_zero h1]; simp
  obtain ⟨hF, ch, ht, -⟩ := ctorVal_specX (I := I) hlev1 (hsm1 _) s c _ _ hne
  rw [treeVal_eqX (I := I) hlev1 (hsm1 _)] at ht
  have hA' := ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA']
  refine (SR hm hi ρ).relO_enc.2
    ((rel_codeKK hm hi _ _ W (hsm1 _ _) _ _).2 ((hW _ _ _ _ _).2 ⟨val_box ρ, rfl⟩))

set_option maxHeartbeats 1000000 in
/-- **The recursor of the block at a positive level with an erased major premise**: the major
premise is the value of a tree; its fields are proofs; the erasure is the minor premise applied to
boxes. -/
theorem real_recrPropU
    (hfl : ∀ s f, ((I.ctors s 0).ordinary f).level = .zero)
    (hEpr : ∀ (s : Fin m) (xs : List LBTerm) (t : LBTerm),
      Ep.recr (Head.here.map pre.sigs) s xs t = appBoxes (k s) (xs.getD s .box))
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin m}
    {ls : Fin nl → Level 0} {l : Level 0}
    (hpos : I.level.eval (fun i => (ls i).eval ν0) ≠ 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin m → Expr ζ 0 n}
    {mins : (s : Fin m) → Fin 1 → Expr ζ 0 n}
    {is : Fin (nidx s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind (Head.here.map pre.sigs) s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj' ≡
      .recr (Head.here.map pre.sigs) s ls l ps ms mins is maj : Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c :
      (E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c)
    (ihmins : ∀ s c, Real E H (SR hm hi ρ) Ep (canonPf E) Γ (mins' s c)
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c)) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  have hlev1 := hlev _ hpos
  have hsm1 := hsm _ hpos
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl
  have hp : canonPf E Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' := envWF_of_snoc hE₀
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have flat : ∀ {j : Nat} (f : Fin j → LBTerm), (List.ofFn fun s => [f s]).flatten = List.ofFn f := by
    intro j f
    induction j with
    | zero => rfl
    | succ j ih => simp [List.ofFn_succ, ih (fun i => f i.succ)]
  have hL : (List.flatten (List.ofFn fun s => List.ofFn fun c =>
      erS Ep (canonPf E) Γ (mins' s c))).getD s .box = erS Ep (canonPf E) Γ (mins' s 0) := by
    have e : List.flatten (List.ofFn fun s : Fin m => List.ofFn fun c : Fin 1 =>
        erS Ep (canonPf E) Γ (mins' s c)) = List.ofFn fun s : Fin m => erS Ep (canonPf E) Γ (mins' s 0) :=
      flat _
    rw [e]
    simp [List.getD_eq_getElem?_getD]
  rw [erS, boxIf_of_not hp, hEpr, hL]
  have CM := ihmins s 0 γ σ hσ
  -- the major premise is the value of a tree
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (MR hm hi ρ).Mem _ ((MR hm hi ρ).decode
    (Block.indVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s
      (fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ))) at hmem
  obtain ⟨t, ho⟩ := mem_treeValX (I := I) hlev1 (hsm1 _) _ _ hmem
  have hmv : (fun s c => den E (MR hm hi ρ) H ν0 Γ (mins s c) γ) =
      fun s c => den E (MR hm hi ρ) H ν0 Γ (mins' s c) γ := by
    funext s c
    exact (snd hE HS hΓ (hmins' s c) hγ).1.symm
  have hv0 : den E (MR hm hi ρ) H ν0 Γ
      (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi ρ) H ν0 Γ (mins' s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, hX.recr Head.here]
    rw [hmv, ho]
    exact Block.recrVal_treeVal hlev1 (hsm1 _) (l.eval ν0)
      (fun t => den E (MR hm hi ρ) H ν0 Γ (ms t) γ) _ s _ t
  cases t with
  | sup x a ch =>
  obtain ⟨c, fv, hfv, htgt⟩ := a
  obtain rfl : c = 0 := Subsingleton.elim _ _
  have htgt' : Block.tgt E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s 0 fv =
      fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ := htgt
  erw [Block.recVal_sup] at hv0
  simp only [append_nil_right] at hv0
  have hfn := fields_none hE₀' hI₀ (HS₀ _) (fun f => hfl s f) hfv
  have ihps : ∀ p, Sound E (MR hm hi ρ) H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env (MR hm hi ρ) H ν0 hE HS (hps p) hΓ γ hγ
  have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hfv
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓcase := (hB.caseTele (s := s) (c := 0) hΓ hps hms).appendCtxWF hΓ
  have hct := caseType_typed pre hX hE hE₀ hΓ (s := s) (c := 0) hps hms
  have C := comp_appBoxes_none (S := SR hm hi ρ) hE HS _ hΓcase hct hl hfn (by exact hγf)
    (by exact CM)
  have hcty := den_caseType pre hX hE hE₀ hΓ (ν := ν0) (s := s) (c := 0) hps hms γ fv Fin.elim0
    Fin.elim0
  simp only [append_nil_right] at hcty
  have hctor : Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s 0 fv Fin.elim0 =
      den E (MR hm hi ρ) H ν0 Γ maj γ := by
    rw [ho]
    exact (treeVal_eq_ctorValU (S := SKX hm hi W) hlev1 (hsm1 _) s 0 fv hfv _ htgt ch).symm
  have hbody : den E (MR hm hi ρ) H ν0 (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele
      (Head.here.map pre.sigs) ls ps ms s 0)
      ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms s 0)
      (show Fin (n + k s) → (MR hm hi ρ).Obj from Fin.append γ fv) =
        den E (MR hm hi ρ) H ν0 Γ (Inductive.motiveResult (ms s) is maj) γ := by
    rw [hcty, hctor]
    rw [htgt']
    simp only [Inductive.motiveResult, den_app, den_apps]
  rw [hbody] at C
  show CompR ρ _ _
  rw [hv0, substl_appBoxes]
  exact C

end pos

/-! ## The certificate -/

section certU

open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP (SKX)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}

/-- **The certificate of the head of a block of `propSigN` of any level** (one constructor per sort,
propositional fields, no recursive fields), erased with its constructors to `□` and its recursor
at the sort `s` to the minor premise of `s` applied to `k s` boxes, in the model whose relation
family relates the trees of the block to `□` only: at the assignments where the level is `0` the
constructor nodes are proofs and the recursor is `real_recrPropN0`; where it is positive,
`real_ctorPropU`, `real_recrPropU`. -/
theorem headOC_propU (W : TreeRelK (MR hm hi ρ) LBTerm) {nl np m : Nat} {k nidx : Fin m → Nat}
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)}
    (I : Inductive ζ₀ (propSigN nl np m k nidx))
    (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us ≠ 0 → I.level.eval us = lev us + 1)
    (hW : ∀ us pv x t v, W E₀ H₀ I us pv x t v ↔ (Val ρ v ∧ v = .box))
    (hsm : ∀ us, I.level.eval us ≠ 0 → ∀ pv x, (SKX hm hi W).Small (lev us)
      (Block.Tree E₀ (MR hm hi ρ) H₀ I us pv x))
    (hfl : ∀ s f, ((I.ctors s 0).ordinary f).level = .zero)
    (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi ρ) H₀ ν)
    {Ep : ErParams (ζ₀.snoc (.inductive (propSigN nl np m k nidx)))}
    (hEpc : ∀ s c args, Ep.ctor Head.here s c args = .box)
    (hEp : ∀ (s : Fin m) (xs : List LBTerm) (t : LBTerm),
      Ep.recr Head.here s xs t = appBoxes (k s) (xs.getD s .box)) :
    NaturalModel.Struct3.HeadOC (SR hm hi ρ) (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (propSigN nl np m k nidx))
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)) Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp' hE' HS'
  have hOK : BlockOK (SKX hm hi W) (recrVal (SKX hm hi W)) E' H' (Head.here.map pre.sigs) :=
    ⟨_, E₀, H₀, I, pre, rfl, hX, hE₀, HS₀⟩
  have hfl' : ∀ s f, (((E'.get (Head.here.map pre.sigs)).block.ctors s 0).ordinary f).level = .zero :=
    fun s f => by rw [block_of_pre pre]; exact hfl s f
  have hEpc' : ∀ s c args, Ep'.ctor (Head.here.map pre.sigs) s c args = .box :=
    fun s c args => (hEp'.ctor _ s c args).trans (hEpc s c args)
  have hEpr : ∀ (s : Fin m) (xs : List LBTerm) (t : LBTerm),
      Ep'.recr (Head.here.map pre.sigs) s xs t = appBoxes (k s) (xs.getD s .box) :=
    fun s xs t => (hEp'.recr _ s xs t).trans (hEp s xs t)
  have hlevE : ∀ ls : Fin nl → Level 0,
      Level.eval (fun i => (ls i).eval ν0) (E'.get (Head.here.map pre.sigs)).block.level =
        I.level.eval (fun i => (ls i).eval ν0) := fun ls => by
    rw [block_of_pre pre]; rfl
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _ _ _ hΓ
    obtain ⟨l, hT⟩ := Defeq.regular hd
    obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
    have hle : l.eval ν0 = I.level.eval (fun i => (ls i).eval ν0) := by
      rw [TypeEq.sort_inj hE' hΓ hTs, Level.eval_inst, ← hlevE ls]; rfl
    by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
    · have hl : l.eval ν0 = 0 := hle.trans hpos
      exact ⟨fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.left hT hl,
        fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.right hT hl⟩
    have hl : l.eval ν0 ≠ 0 := by rw [hle]; exact hpos
    exact ⟨fun _ => real_ctorPropU hm hi W I lev hlev hW hsm hE' HS' pre hX hE₀ HS₀ hEpc' hΓ hpos
        hd.left hT hl,
      fun _ => real_ctorPropU hm hi W I lev hlev hW hsm hE' HS' pre hX hE₀ HS₀ hEpc' hΓ hpos
        hd.right hT hl⟩
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ _ hΓ
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, humins, -⟩
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
    · by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
      · exact real_recrPropN0 hE' HS' (canonPf_ok hE') hOK hfl' hEpr hΓ
          (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left
          ((hlevE ls).trans hpos) hd.left
          (fun s c => (hmins s c).left) (fun s c => (ihmins s c hΓ).1 (humins s c))
      · exact real_recrPropU hm hi W I lev hlev hW hsm hE' HS' pre hX hE₀ HS₀ hfl hEpr hΓ hpos
          (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.left
          (fun s c => (hmins s c).left) (fun s c => (ihmins s c hΓ).1 (humins s c))
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
    · by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
      · exact real_recrPropN0 hE' HS' (canonPf_ok hE') hOK hfl' hEpr hΓ
          (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left
          ((hlevE ls).trans hpos) hd.symm
          (fun s c => (hmins s c).symm) (fun s c => (ihmins s c hΓ).2 (humins s c))
      · exact real_recrPropU hm hi W I lev hlev hW hsm hE' HS' pre hX hE₀ HS₀ hfl hEpr hΓ hpos
          (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.symm
          (fun s c => (hmins s c).symm) (fun s c => (ihmins s c hΓ).2 (humins s c))

end certU

/-! ## Instances: `PUnit.{u}` and `PS.{u} (P : Prop) : Sort u | mk (h : P)` -/

section instU

open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP (SKX HS0X)

abbrev punitSig : IndSig := propSigN 1 0 1 (fun _ => 0) (fun _ => 0)

/-- `PUnit.{u} : Sort u | unit`. -/
@[reducible] def punitBlock {ζ : Sigs} : Inductive ζ punitSig where
  params := .nil
  indices _ := .nil
  level := .param 0
  ctors _ _ := { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                 targetIndices := fun i => Fin.elim0 i }

theorem punitBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (punitBlock (ζ := ζ)) :=
  ⟨.nil, fun _ => .nil, fun s c => by
    fin_cases s; fin_cases c
    exact ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩⟩

theorem punitBlock_subsingleton : (punitBlock (ζ := Sigs.nil)).Subsingleton :=
  ⟨rfl, fun _ c c' => Subsingleton.elim c c', fun _ _ => rfl, fun _ _ => .inl rfl,
    fun _ _ f => Fin.elim0 f⟩

abbrev psSig : IndSig := propSigN 1 1 1 (fun _ => 1) (fun _ => 0)

/-- `PS.{u} (P : Prop) : Sort u | mk (h : P)`. -/
@[reducible] def psBlock {ζ : Sigs} : Inductive ζ psSig where
  params := #t[.sort .zero]
  indices _ := .nil
  level := .param 0
  ctors _ _ := { ordinary := fun _ => ⟨.var 0, .zero⟩, recursive := fun f => Fin.elim0 f,
                 targetIndices := fun i => Fin.elim0 i }

theorem psBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (psBlock (ζ := ζ)) := by
  have h1 : E[(#t[.sort .zero] : Ctx ζ 1 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  refine ⟨.snoc .nil ⟨_, trivial, .sortDF⟩, fun _ => .nil, fun s c => ?_⟩
  fin_cases s; fin_cases c
  exact ⟨fun f => by fin_cases f; exact ⟨GP.varGetL h1 0 rfl, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩, fun f => f.elim0,
    fun i => i.elim0⟩

theorem psBlock_subsingleton : (psBlock (ζ := Sigs.nil)).Subsingleton :=
  ⟨rfl, fun _ c c' => Subsingleton.elim c c', fun _ _ => rfl, fun _ _ => .inl rfl,
    fun _ _ _ _ => Nat.zero_le _⟩

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (ρ : RParams)

/-- The relation family of a block declared alone whose trees are realised by `□`. -/
def WBox : TreeRelK (MR hm hi ρ) LBTerm := fun {_} _ _ {_} _ _ _ _ _ v => Val ρ v ∧ v = .box

/-- The erasure of a block of `propSigN` of any level: constructors to `□`, the recursor at `s`
to the minor premise of `s` applied to `k s` boxes. -/
def EpU {nl np m : Nat} (k nidx : Fin m → Nat) : ErParams (Sigs.nil.snoc (.inductive (propSigN nl np m k nidx))) where
  cst _ := .box
  ctor _ _ _ _ := .box
  recr _ s ms _ := appBoxes (if h : s < m then k ⟨s, h⟩ else 0) (ms.getD s .box)

/-- **`OpenCasesX` for a block of `propSigN` of any level declared first**, with propositional
fields, erased by `EpU`, every `A`. -/
theorem OC_propU {nl np m : Nat} {k nidx : Fin m → Nat}
    (I : ∀ {ζ : Sigs}, Inductive ζ (propSigN nl np m k nidx))
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
    (hfl : ∀ s f, (((I (ζ := Sigs.nil)).ctors s 0).ordinary f).level = .zero)
    (A : Allow (Sigs.nil.snoc (.inductive (propSigN nl np m k nidx)))) :
    OpenCasesX (Env.nil.snoc (.inductive (I (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil (MR hm hi ρ)).snoc (sig := .inductive (propSigN nl np m k nidx))
        (blockSem (SKX hm hi (WBox hm hi ρ)) (recrVal (SKX hm hi (WBox hm hi ρ))) Env.nil
          (HeadSem.trivial .nil _) I))
      (SR hm hi ρ) (EpU k nidx) (canonPf (Env.nil.snoc (.inductive (I (ζ := Sigs.nil))))) A := by
  have hE : EnvWF (Env.nil.snoc (.inductive (I (ζ := Sigs.nil)))) := .snoc .nil (.inductive hI)
  have HS0 : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound Env.nil (MR hm hi ρ)
      (HeadSem.trivial .nil (MR hm hi ρ)) ν :=
    fun ν => headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
      (kleene.{u} ρ)) (Ind := structInterpK (SKX hm hi (WBox hm hi ρ)))).ok .nil) ν
  have HS := headSound_of_ok hE ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
      (kleene.{u} ρ)) (Ind := structInterpK (SKX hm hi (WBox hm hi ρ)))).ind.ok hE) ν0
  refine NaturalModel.Struct3.openCasesX_of_headOC (SR hm hi ρ) hE HS (fun θ => ?_) A
  cases θ with
  | here =>
    exact headOC_propU hm hi (WBox hm hi ρ) I (fun us => (I (ζ := Sigs.nil)).level.eval us - 1)
      (fun us h => (Nat.succ_pred_eq_of_ne_zero h).symm) (fun _ _ _ _ _ => Iff.rfl)
      (fun us h pv x => small_tree_of_wf (SKX hm hi (WBox hm hi ρ)) .nil hI (HS0 us)
        (Nat.succ_pred_eq_of_ne_zero h).symm pv x)
      hfl hE (fun ν => HS0 ν) (fun _ _ _ => rfl) (fun s _ _ => by simp [EpU, s.isLt])
  | there θ => exact nomatch θ

/-- **`PUnit.{u}`**: `OpenCasesX`, a subsingleton of every level. -/
theorem OCPUnit (A : Allow (Sigs.nil.snoc (.inductive punitSig))) :
    OpenCasesX (Env.nil.snoc (.inductive (punitBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil (MR hm hi ρ)).snoc (sig := .inductive punitSig)
        (blockSem (SKX hm hi (WBox hm hi ρ)) (recrVal (SKX hm hi (WBox hm hi ρ))) Env.nil
          (HeadSem.trivial .nil _) punitBlock))
      (SR hm hi ρ) (EpU _ _) (canonPf (Env.nil.snoc (.inductive (punitBlock (ζ := Sigs.nil))))) A :=
  OC_propU hm hi ρ (fun {_} => punitBlock) (punitBlock_wf _) (fun _ f => f.elim0) A

/-- **`PS.{u} (P : Prop) : Sort u | mk (h : P)`**: `OpenCasesX`. -/
theorem OCPS (A : Allow (Sigs.nil.snoc (.inductive psSig))) :
    OpenCasesX (Env.nil.snoc (.inductive (psBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil (MR hm hi ρ)).snoc (sig := .inductive psSig)
        (blockSem (SKX hm hi (WBox hm hi ρ)) (recrVal (SKX hm hi (WBox hm hi ρ))) Env.nil
          (HeadSem.trivial .nil _) psBlock))
      (SR hm hi ρ) (EpU _ _) (canonPf (Env.nil.snoc (.inductive (psBlock (ζ := Sigs.nil))))) A :=
  OC_propU hm hi ρ (fun {_} => psBlock) (psBlock_wf _) (fun _ _ => rfl) A

end instU

end NaturalModel.Struct3.SK
