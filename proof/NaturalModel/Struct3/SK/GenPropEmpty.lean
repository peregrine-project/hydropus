import NaturalModel.Struct3.SK.GenPropLarge
import NaturalModel.Struct3.SK.GenRecRel

/-!
# Propositional blocks whose constructors all have a recursive field of arity `0`

A block of `genSigR` (one sort, recursive fields of arity `0`) in which every constructor has a
recursive field has no tree (`tree_emptyR`: a tree has a child at that field, by induction along
trees). At level `0` its sort is empty in the model; every term in a context with a typed proof of
it is realised (`real_of_noTreeK`), and the head has a certificate for every erasure
(`headOC_emptyR`). Such a block with one constructor, `Q : Prop | mk (h : P) (q : Q) : Q`, is a
syntactic subsingleton outside `propSigN` (it has a recursive field), with large elimination.
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)
open NaturalModel.Struct3.SK.GP (genSigR)

universe u

variable {M : StructModel.{u}}

/-- **No tree** in a block of `genSigR` whose constructors all have a recursive field. -/
theorem tree_emptyR {nl np N : Nat} {k j : Fin N → Nat} (hj : ∀ c, 0 < j c)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M} {I : Inductive ζ₀ (genSigR nl np N k j)}
    {us : Fin nl → ℕ} {pv : Fin np → M.Obj} {x : IdxSet M (genSigR nl np N k j)}
    (t : Block.Tree E₀ M H₀ I us pv x) : False := by
  induction t with
  | sup x a ch ih =>
    obtain ⟨c, fv, hF, htgt⟩ := a
    exact ih ⟨⟨0, hj c⟩, ⟨Fin.elim0, (ctxVal_append_zero _ _ _).2 hF⟩⟩

/-- **Propositions without trees**: in a context with a typed proof of a proposition whose sort has
no tree at any arguments, every term is realised at every type (`real_of_emptyK` with the
absence of trees in place of the absence of constructors). -/
theorem real_of_noTreeK {ζ ζ₀ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
    {ρ : RParams} {S' : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ}
    {Sm : SmallModelK M} (hE : EnvWF E) (HS : HeadSound E M H ν0) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {I : Inductive ζ₀ ι} {s : Fin ι.nsorts}
    (hHi : ∀ us pv iv, H.ind η s us pv iv = Block.indVal E₀ M H₀ I us pv Sm s iv)
    (hlev : I.level = .zero)
    (hnt : ∀ us pv iv, Block.Tree E₀ M H₀ I us pv ⟨s, iv⟩ → False) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is) (e T : Expr ζ 0 n) :
    Real E H S' Ep pf Γ e T := by
  intro γ σ hσ
  exfalso
  have hmem := (snd hE HS hΓ hmaj (rctx_ctxVal hσ)).2
  rw [den_ind, hHi] at hmem
  have h0 : Level.eval (fun i => (ls i).eval ν0) (Level.zero : Level ι.nlevels) = 0 := rfl
  simp only [Block.indVal, hlev, h0] at hmem
  rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨-, ⟨t⟩⟩ := hmem
  exact hnt _ _ _ t

section cert

variable {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- **The certificate of the head of a propositional block of `genSigR` whose constructors all
have a recursive field**, for every erasure: the constructor nodes are proofs, the recursor nodes
are in a context with a proof of an empty proposition. -/
theorem headOC_emptyR {nl np N : Nat} {k j : Fin N → Nat} (hj : ∀ c, 0 < j c)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
    (I : Inductive ζ₀ (genSigR nl np N k j)) (hlev : I.level = .zero)
    {Ep : ErParams (ζ₀.snoc (.inductive (genSigR nl np N k j)))} :
    NaturalModel.Struct3.HeadOC S (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (genSigR nl np N k j)) (blockSem Sm (recrVal Sm) E₀ H₀ I))
      Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp' hE' HS'
  have hlev' : (E'.get (Head.here.map pre.sigs)).block.level = .zero := by
    rw [block_of_pre pre]; exact hlev
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _ _ _ hΓ
    obtain ⟨l, hT⟩ := Defeq.regular hd
    obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
    have hl : l.eval ν0 = 0 := by
      rw [TypeEq.sort_inj hE' hΓ hTs, hlev']; rfl
    exact ⟨fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.left hT hl,
      fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.right hT hl⟩
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ _ _ _ hΓ
    have hHi : ∀ us pv iv, H'.ind (Head.here.map pre.sigs) s us pv iv =
        Block.indVal E₀ M H₀ I us pv Sm s iv := fun us pv iv => by
      rw [hX.ind Head.here]; rfl
    exact ⟨fun _ => real_of_noTreeK hE' HS' hHi hlev (fun _ _ _ t => tree_emptyR hj t) hΓ
        hmaj.left _ _,
      fun _ => real_of_noTreeK hE' HS' hHi hlev (fun _ _ _ t => tree_emptyR hj t) hΓ hmaj.left _ _⟩

end cert

/-! ## Instance: `Q : Prop | mk (q : Q) : Q` -/

abbrev qSig : IndSig := genSigR 0 0 1 (fun _ => 0) (fun _ => 1)

/-- `Q : Prop | mk (q : Q) : Q`: a syntactic subsingleton with a recursive field (large
elimination, outside `propSigN`), without inhabitants. -/
@[reducible] def qBlock {ζ : Sigs} : Inductive ζ qSig where
  params := .nil
  indices _ := .nil
  level := .zero
  ctors _ _ := { ordinary := fun f => Fin.elim0 f, recursive := fun _ => ⟨.nil, fun i => Fin.elim0 i⟩,
                 targetIndices := fun i => Fin.elim0 i }

theorem qBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (qBlock (ζ := ζ)) :=
  ⟨.nil, fun _ => .nil, fun s c => by
    fin_cases s; fin_cases c
    exact ⟨fun f => Fin.elim0 f, fun _ => ⟨.nil, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩⟩

/-- `qBlock` (one constructor with one recursive field) is not a syntactic subsingleton
(`Inductive.Subsingleton.no_recursive`): under the renovated Lean kernel (lean4#14977, lean4#13851)
a recursive proposition eliminates only into `Prop`. -/
theorem qBlock_not_subsingleton : ¬ (qBlock (ζ := Sigs.nil)).Subsingleton := fun h => by
  have := h.no_recursive 0 0
  simp at this

variable {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- **`OpenCasesX` for `Q` declared first**, for every erasure and every `A`. -/
theorem OCQ (Ep : ErParams (Sigs.nil.snoc (.inductive qSig))) (A : Allow (Sigs.nil.snoc (.inductive qSig)))
    (HS : HeadSound (Env.nil.snoc (.inductive (qBlock (ζ := Sigs.nil)))) M
      ((HeadSem.trivial .nil M).snoc (sig := .inductive qSig)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) qBlock)) ν0) :
    OpenCasesX (Env.nil.snoc (.inductive (qBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil M).snoc (sig := .inductive qSig)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) qBlock)) S Ep
      (canonPf (Env.nil.snoc (.inductive (qBlock (ζ := Sigs.nil))))) A := by
  refine NaturalModel.Struct3.openCasesX_of_headOC S (.snoc .nil (.inductive (qBlock_wf _))) HS
    (fun θ => ?_) A
  cases θ with
  | here => exact headOC_emptyR S Sm (fun _ => Nat.one_pos) qBlock rfl
  | there θ => exact nomatch θ

section model

open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP (SKX)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (ρ : RParams)
  (W : TreeRelK (MR hm hi ρ) LBTerm)

/-- **`OpenCasesX` for `Q` declared first in the model `MR`**, every relation family, erasure and
`A`. -/
theorem OCQM (Ep : ErParams (Sigs.nil.snoc (.inductive qSig))) (A : Allow (Sigs.nil.snoc (.inductive qSig))) :
    OpenCasesX (Env.nil.snoc (.inductive (qBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil (MR hm hi ρ)).snoc (sig := .inductive qSig)
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) Env.nil (HeadSem.trivial .nil _) qBlock))
      (SR hm hi ρ) Ep (canonPf (Env.nil.snoc (.inductive (qBlock (ζ := Sigs.nil))))) A :=
  OCQ (SR hm hi ρ) (SKX hm hi W) Ep A
    (headSound_of_ok (.snoc .nil (.inductive (qBlock_wf _)))
      ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ))
        (Ind := structInterpK (SKX hm hi W))).ind.ok (.snoc .nil (.inductive (qBlock_wf _)))) ν0)

end model

end NaturalModel.Struct3.SK
