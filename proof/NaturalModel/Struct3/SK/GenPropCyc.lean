import NaturalModel.Struct3.SK.GenPropMut

/-!
# Propositional subsingletons with cycles among the recursive fields

A propositional block whose sorts have at most one constructor, with propositional fields and
recursive fields of any arity and target. All nodes of a sort have the same constructor and the
same fields (`none`), so the positions of a recursive field do not depend on the node: `StepZ s t`
(a position at a field of the constructor of `s` into `t`). A set of sorts each of which has a
position into the set has no tree (`tree_noC`); so from a sort with a tree no path of positions
returns (`not_reach_back`), and the set of sorts reachable from it shrinks along every position
(`card_reach_lt`). This bounds the depth of the recursion by the number of sorts, and `RSv` with
fuel above the number of sorts realises the recursor, without a rank of the sorts:

* `rec_claimC`, `real_recrC`, `headOC_C`;
* instance: `mutual P₁ (A : Prop) : Prop | mk (h : A → P₂ A); P₂ (A : Prop) : Prop | mk (h : A → P₁ A)
  end` (`OCPC`, `OCPCM`), a cycle of length `2` of fields of arity `1` (both sorts are inhabited
  exactly when `¬ A`). It has two sorts, so it is not a subsingleton (`pcBlock_not_subsingleton`,
  `Inductive.Subsingleton` requires one sort, as Lean's kernel) and its recursors eliminate
  exactly into `Prop` (`pcBlock_recAllowed_iff`); the cycle of length `1` is `paBlock`, which under
  the renovated kernel also eliminates only into `Prop` (`OCPA_sub`, `paBlock_not_largeElim`).
* every signature (`genSigX_complete`): `headOC_sub`, the certificate of every syntactic
  subsingleton (`Inductive.Subsingleton`) of level `0` whose ordinary fields are propositions;
  `OC_sub`, `OC_subM`: `OpenCasesX` for such a block declared first, erased by `EpSub` (closed);
  `OCPA_sub`, `OCPC_sub` as instances through `OC_prop`. The
  remaining syntactic subsingletons of level `0` have an index-determined ordinary field that is
  not a proposition (the obstruction for `Ex`, `Acc`).
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof CategoryTheory
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.SK (PiRelL RelTeleL relO_piLv_iff piRelL_mono piRelL_app piRelL_lams
  relTeleL_closed)
open NaturalModel.Struct3 (fields_none comp_appBoxes_none rctx_closed rctx_len erS_closed
  ErExtendsP OCAt openCasesX_of_OCAt)

universe u

/-! ## Positions independent of the node -/

section reach

variable {M : StructModel.{u}} {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
  {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
  {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
  {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg)} {us : Fin nl → Nat} {pv : Fin np → M.Obj}

variable (E₀ M H₀ I₀ us pv) in
/-- **A position at a recursive field of the constructor of `s` into `t`**, at propositional
fields (`none`). -/
def StepZ (s t : Fin ns) : Prop :=
  ∃ (c : Fin (Ns s)) (f : Fin (j (fl s c))) (tv : Fin (ar (fl s c) f) → M.Obj), tg (fl s c) f = t ∧
    CtxVal E₀ M H₀ us (Block.fieldCtx I₀ s c ++ ((I₀.ctors s c).recursive f).tele)
      (Fin.append (Fin.append pv (fun _ => none)) tv)

variable (E₀ M H₀ I₀ us pv) in
/-- The sorts reachable along positions. -/
noncomputable def reachSet (s : Fin ns) : Finset (Fin ns) := by
  classical
  exact Finset.univ.filter (Relation.ReflTransGen (StepZ M E₀ H₀ I₀ us pv) s)

theorem mem_reachSet {s t : Fin ns} :
    t ∈ reachSet M E₀ H₀ I₀ us pv s ↔ Relation.ReflTransGen (StepZ M E₀ H₀ I₀ us pv) s t := by
  classical
  unfold reachSet
  simp

theorem card_reach_le (s : Fin ns) : (reachSet M E₀ H₀ I₀ us pv s).card ≤ ns :=
  (Finset.card_le_univ _).trans (by simp)

variable (hNs : ∀ s, Ns s ≤ 1) (hE₀ : EnvWF E₀) (hI₀ : InductiveWF E₀ I₀)
  (HS₀ : HeadSound E₀ M H₀ us) (hfl : ∀ s c f, ((I₀.ctors s c).ordinary f).level = .zero)
include hNs hE₀ hI₀ HS₀ hfl

/-- **No tree in a set of sorts each with a position into the set.** -/
theorem tree_noC (C : Fin ns → Prop) (hC : ∀ s, C s → ∃ t, C t ∧ StepZ M E₀ H₀ I₀ us pv s t) :
    ∀ (x : IdxSet M (genSigX nl np ns Ns ni N fl k j ar tg)), Block.Tree E₀ M H₀ I₀ us pv x →
      C x.1 → False := by
  intro x t
  induction t with
  | sup x a ch ih =>
    intro hx
    obtain ⟨s', iv⟩ := x
    obtain ⟨c', fv', hF', htgt'⟩ := a
    obtain ⟨t', ht', c, f, tv, htg, hval⟩ := hC s' hx
    have h1 : c'.val < Ns s' := c'.isLt
    have h2 : c.val < Ns s' := c.isLt
    obtain rfl : c = c' := Fin.ext (by have := hNs s'; omega)
    obtain rfl : fv' = fun _ => none :=
      funext fun i => fields_none hE₀ hI₀ HS₀ (hfl s' c) hF' i
    exact ih ⟨f, tv, hval⟩ (by show C (tg (fl s' c) f); rw [htg]; exact ht')

/-- **No path of positions returns to a sort with a tree.** -/
theorem not_reach_back {s t : Fin ns} (hst : StepZ M E₀ H₀ I₀ us pv s t) {iv : Fin (ni s) → M.Obj}
    (ht : Block.Tree E₀ M H₀ I₀ us pv ⟨s, iv⟩) : ¬ Relation.ReflTransGen (StepZ M E₀ H₀ I₀ us pv) t s := by
  intro hts
  refine tree_noC hNs hE₀ hI₀ HS₀ hfl
    (fun u => Relation.ReflTransGen (StepZ M E₀ H₀ I₀ us pv) s u ∧
      Relation.ReflTransGen (StepZ M E₀ H₀ I₀ us pv) u s) (fun u hu => ?_) _ ht ⟨.refl, .refl⟩
  obtain ⟨hsu, hus⟩ := hu
  rcases Relation.ReflTransGen.cases_head hus with h | ⟨v, huv, hvs⟩
  · rw [h]; exact ⟨t, ⟨.single hst, hts⟩, hst⟩
  · exact ⟨v, ⟨hsu.tail huv, hvs⟩, huv⟩

/-- **The reachable set shrinks along a position** from a sort with a tree. -/
theorem card_reach_lt {s t : Fin ns} (hst : StepZ M E₀ H₀ I₀ us pv s t) {iv : Fin (ni s) → M.Obj}
    (ht : Block.Tree E₀ M H₀ I₀ us pv ⟨s, iv⟩) :
    (reachSet M E₀ H₀ I₀ us pv t).card < (reachSet M E₀ H₀ I₀ us pv s).card := by
  refine Finset.card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
  · exact mem_reachSet.2 (Relation.ReflTransGen.head hst (mem_reachSet.1 hu))
  · exact not_reach_back hNs hE₀ hI₀ HS₀ hfl hst ht (mem_reachSet.1 (hsub (mem_reachSet.2 .refl)))

end reach

section claim

variable {M : StructModel.{u}} {ρ : RParams} (S' : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)
variable {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}
  {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg)}
  (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
    (blockSem Sm (recrVal Sm) E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
  (HS : HeadSound E M H ν0)
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
include hX hE hE₀ HS HS₀

set_option maxHeartbeats 4000000 in
/-- **The erased recursor of a propositional subsingleton along trees**: at a tree of the sort
`s`, `RSv` with fuel above `rk s`, applied to closed realizers of the minor premises, realises the
value of the recursor, for any `rk` that decreases along the positions from sorts with a tree
(`hrk`; e.g. the size of the reachable set, `card_reach_lt`). -/
theorem rec_claimC (hNs : ∀ s, Ns s ≤ 1) (rk : Fin ns → Nat)
    (hfl : ∀ s c f, ((I₀.ctors s c).ordinary f).level = .zero)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {ls : Fin nl → Level 0} {l : Level 0} (hl : l.eval ν0 ≠ 0)
    (h0 : I₀.level.eval (fun i => (ls i).eval ν0) = 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin ns → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ)
    (hrk : ∀ (s : Fin ns) (iv : Fin (ni s) → M.Obj) (c : Fin (Ns s)) (f : Fin (j (fl s c)))
      (tv : Fin (ar (fl s c) f) → M.Obj), tg (fl s c) f ≠ s →
      Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) ⟨s, iv⟩ →
      CtxVal E₀ M H₀ (fun i => (ls i).eval ν0)
        (Block.fieldCtx I₀ s c ++ ((I₀.ctors s c).recursive f).tele)
        (Fin.append (Fin.append (fun p => den E M H ν0 Γ (ps p) γ) (fun _ => none)) tv) →
      rk (tg (fl s c) f) < rk s)
    (minsv : (s : Fin ns) → Fin (Ns s) → M.Obj) (msσ : List LBTerm)
    (hmsc : ∀ w ∈ msσ, closedn 0 w = true)
    (hcase : Block.CaseOK E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) Sm
      (motiveFam (l.eval ν0) fun t => den E M H ν0 Γ (ms t) γ) minsv)
    (hvs : ∀ s c, CompR ρ (S'.RelO (M.decode (den E M H ν0 Γ
        ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c) γ))
        (minsv s c)) (msσ.getD (fl s c) .box)) :
    ∀ (x : IdxSet M (genSigX nl np ns Ns ni N fl k j ar tg))
      (t : Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) x)
      (m : Nat), rk x.1 < m →
      CompR ρ (S'.RelO (M.decode (M.app (appChain (den E M H ν0 Γ (ms x.1) γ) x.2)
          (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) Sm
            x t)))
        (Block.recVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) Sm
          (l.eval ν0) minsv x t))
        (RSv Ns fl k j ar tg m x.1 msσ) := by
  intro x t
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have ihps : ∀ p, Sound E M H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env M H ν0 hE HS (hps p) hΓ γ hγ
  have ihms : ∀ t, Sound E M H ν0 Γ (ms t) (ms t)
      ((E.get (Head.here.map pre.sigs)).block.motiveType (Head.here.map pre.sigs) ls ps l t) :=
    fun t γ hγ => soundness_env M H ν0 hE HS (hms t) hΓ γ hγ
  have hS0 : ∀ k', I₀.level.eval (fun i => (ls i).eval ν0) = k' + 1 → ∀ x,
      Sm.Small k' (Metalean.StructSemantics.Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E M H ν0 Γ (ps p) γ) x) := by
    intro k' hk'; rw [h0] at hk'; exact absurd hk' (by omega)
  have hval0 : ∀ x (t : Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) x),
      Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) Sm x t
        = none := by
    intro x t; unfold Block.treeVal; rw [h0]
  induction t with
  | sup x a ch ih =>
    intro m hm
    have htree : Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) x :=
      IW.sup x a ch
    obtain ⟨s, iv⟩ := x
    obtain ⟨c, fv, hF, htgt⟩ := a
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hc : c.val < Ns s := c.isLt
    have hpos : 0 < Ns s := by omega
    have hceq : c = ⟨0, hpos⟩ := Fin.ext (by have := hNs s; show c.val = 0; omega)
    have hRS : RSv Ns fl k j ar tg (m' + 1) s msσ = mkApps (msσ.getD (fl s c) .box)
        (List.ofFn (fun _ : Fin (k (fl s c)) => LBTerm.box) ++
          List.ofFn (fun _ : Fin (j (fl s c)) => LBTerm.box) ++
          List.ofFn (fun i => if tg (fl s c) i = s then lams (ar (fl s c) i) .box
            else lams (ar (fl s c) i) (RSv Ns fl k j ar tg m' (tg (fl s c) i)
              (msσ.map (lbLift (ar (fl s c) i) 0))))) := by
      subst hceq; rw [RSv, dite_eq_left hpos]
    show CompR ρ _ (RSv Ns fl k j ar tg (m' + 1) s msσ)
    rw [hRS]
    have happ := Block.appChain_recFieldVals hE₀' hI₀ (HS₀ _) hS0 ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ ch
    set rv := Block.recFieldVals E₀ M H₀ I₀
      (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ)
      Sm ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ ch with hrv
    set ihv := Block.ihVals E₀ M H₀ I₀
      (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ)
      (l.eval ν0) ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩
      (fun b => Block.recVal E₀ M H₀ I₀
        (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ)
        Sm (l.eval ν0) minsv _ (ch b)) with hihv
    set calls : Fin (j (fl s c)) → LBTerm := fun i => if tg (fl s c) i = s then
      lams (ar (fl s c) i) .box else lams (ar (fl s c) i) (RSv Ns fl k j ar tg m' (tg (fl s c) i)
        (msσ.map (lbLift (ar (fl s c) i) 0))) with hcalls
    -- the typings of the case telescope in three stages
    have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele
      (η := Head.here.map pre.sigs) hps) hΓ
    have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
    have hΓ₃ := (hB.caseTele (s := s) (c := c) hΓ hps hms).appendCtxWF hΓ
    have hct := caseType_typed pre hX hE hE₀ hΓ (s := s) (c := c) hps hms
    rw [Inductive.caseTele, ← Tele.append_assoc] at hΓ₃ hct
    obtain ⟨l3, hT3, hl3⟩ := pi_typed_ne (ν := ν0) hΓ₃ hct hl
    rw [Ctor.fieldTele, ← Tele.append_assoc] at hΓ₂ hΓ₃ hct hT3
    obtain ⟨l2, hT2, hl2⟩ := pi_typed_ne (ν := ν0) hΓ₂ hT3 hl3
    -- stage 1: the ordinary fields, propositions, applied to boxes
    have hpi : (E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c =
        Ctx.pi (Ctx.pi (Ctx.pi ((E.get (Head.here.map pre.sigs)).block.caseType
          (Head.here.map pre.sigs) ls ps ms s c)
          (((E.get (Head.here.map pre.sigs)).block.ctors s c).ihTele ls ps ms))
          (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k (fl s c)))
            (Expr.boundVars n (k (fl s c)) 0) _ le_rfl))
          (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
            (Head.here.map pre.sigs) ls ps) := by
      unfold Inductive.caseFnType Inductive.caseTele Ctor.fieldTele
      simp only [Ctx.pi, Tele.foldr_append]
    have hW0 := hvs s c
    rw [hpi] at hW0
    have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hF
    have hfn := fields_none hE₀' hI₀ (HS₀ _) (hfl s c) hF
    have C1 := comp_appBoxes_none (S := S') hE HS
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) hΓ₁ hT2 hl2 hfn hγf hW0
    rw [appBoxes_eq_appWs] at C1
    -- stage 2: the recursive fields, proofs, realised by boxes
    have hRr : RelTeleC E M H ρ S'
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
          (Head.here.map pre.sigs) ls ps) (Fin.append γ fv) (j (fl s c))
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k (fl s c)))
            (Expr.boundVars n (k (fl s c)) 0) _ le_rfl) rv (fun _ => .box) := by
      refine NaturalModel.Struct3.SK.relTeleC_ofTypes hE hΓ₁ (Fin.append γ fv) _
        (fun f => recFieldTypes_typed pre hX hE hE₀ hΓ hps f) rv _ fun f => ?_
      refine compR_val ρ (val_box ρ) ?_
      rw [decode_recEntry pre hX hE hE₀ HS₀ hΓ hps ihps hγ hF f]
      refine (S'.relO_zero ?_ _).2
        (Block.recFieldVals_mem hE₀' hI₀ (HS₀ _) hS0 ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ ch f)
      exact piLv_level_zero _ _ _ h0
    have hγ₂ := ctxVal_of_relTeleC hγf hRr
    have C2 := comp_appTeleC hE HS hRr hΓ₂ hT3 hl3 hγ₂ C1
    -- stage 3: the induction hypotheses, realised by the erased recursor at the target sorts
    have hγ₂f : CtxVal E M H ν0
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele (Head.here.map pre.sigs) ls ps)
        (Fin.append (Fin.append γ fv) rv) := by
      rw [Ctor.fieldTele, ← Tele.append_assoc]; exact hγ₂
    have hmemR : ∀ (f : Fin (j (fl s c))) tv (htv : CtxVal E₀ M H₀
        (fun i => (ls i).eval ν0) (Metalean.StructSemantics.Block.fieldCtx I₀ s c ++
          ((I₀.ctors s c).recursive f).tele) (Fin.append (Fin.append
            (fun p => den E M H ν0 Γ (ps p) γ) fv) tv)),
        M.Mem
          (Block.recVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) Sm
            (l.eval ν0) minsv _ (ch ⟨f, tv, htv⟩))
          ⟨l.eval ν0, motiveFam (l.eval ν0)
            (fun t => den E M H ν0 Γ (ms t) γ)
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv)
            (appChain (rv f) tv)⟩ := by
      intro f tv htv
      have h := Block.recVal_mem hE₀' hI₀ (HS₀ _) hS0 hcase _ (ch ⟨f, tv, htv⟩)
      rw [← happ ⟨f, tv, htv⟩] at h
      exact h
    have hRih : RelTeleC E M H ρ S'
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
          (Head.here.map pre.sigs) ls ps ++
          ((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k (fl s c)))
            (Expr.boundVars n (k (fl s c)) 0) _ le_rfl) (Fin.append (Fin.append γ fv) rv) (j (fl s c))
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).ihTele ls ps ms) ihv calls := by
      have hts := ihTypes_typed pre hX hE hE₀ hΓ hps hms (s := s) (c := c)
      simp only [Ctor.fieldTele, ← Tele.append_assoc] at hts
      refine NaturalModel.Struct3.SK.relTeleC_ofTypes hE hΓ₂ _ _ hts ihv calls fun f => ?_
      have hd := decode_ihEntry pre hX hE hE₀ HS₀ hΓ hps ihps hms ihms hγ₂f f
      rw [Ctor.fieldTele, ← Tele.append_assoc] at hd
      rw [hd]
      have hsem := Block.fieldTele_sem hE₀' hI₀ (HS₀ (fun i => (ls i).eval ν0)) s c f
      have hok := Block.fieldTele_ok hI₀ s c f
      have hmemI : M.Mem (ihv f) (piLv E₀ M H₀ (fun i => (ls i).eval ν0)
          (Metalean.StructSemantics.Block.fieldCtx I₀ s c) ((I₀.ctors s c).recursive f).tele (l.eval ν0)
          (Fin.append (fun p => den E M H ν0 Γ (ps p) γ) fv)
          fun tv => motiveFam (l.eval ν0)
            (fun t => den E M H ν0 Γ (ms t) γ)
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv)
            (appChain (rv f) tv)) :=
        mem_lamLv_piLv hE₀' _ hok hsem hF fun tv htv => by
          rw [dite_eq_left htv]; exact hmemR f tv htv
      by_cases hself : tg (fl s c) f = s
      · have hcf : calls f = lams (ar (fl s c) f) .box := by
          simp only [hcalls, hself, ↓reduceIte]
        rw [hcf]
        refine NaturalModel.Struct3.SK.compR_piLv_lams hE₀' _ hok hsem hl hF _ hmemI rfl
          fun tv ws hR => ?_
        exfalso
        have htv := NaturalModel.Struct3.SK.ctxVal_of_relTeleL hF hR
        exact tree_noSelf hNs hE₀' hI₀ (HS₀ _) hfl s c f hself fv hfn tv htv _ (ch ⟨f, tv, htv⟩) hself
      have hlift : msσ.map (lbLift (ar (fl s c) f) 0) = msσ :=
        (List.map_congr_left (g := id) fun w hw => TargetLift.lbLift_closedn _ w 0 (hmsc w hw)).trans
          (List.map_id msσ)
      have hcl := closedn_RSv Ns fl k j ar tg hmsc m' (tg (fl s c) f)
      have hcf : calls f = lams (ar (fl s c) f) (RSv Ns fl k j ar tg m' (tg (fl s c) f) msσ) := by
        simp only [hcalls, hself, ↓reduceIte, hlift]
      rw [hcf]
      refine NaturalModel.Struct3.SK.compR_piLv_lams hE₀' _ hok hsem hl hF _ hmemI
        (TargetLift.closedn_mono _ 0 _ hcl (Nat.zero_le _)) fun tv ws hR => ?_
      rw [substAll_closed' hcl]
      have htv := NaturalModel.Struct3.SK.ctxVal_of_relTeleL hF hR
      have htv0 := htv
      rw [show fv = fun _ => none from funext hfn] at htv0
      have hrkf := hrk s iv c f tv hself htree htv0
      have hm' : rk s < m' + 1 := hm
      have IH := ih ⟨f, tv, htv⟩ m' (lt_of_lt_of_le hrkf (Nat.lt_succ_iff.1 hm'))
      have hap : appChain (ihv f) tv = Block.recVal E₀ M H₀ I₀
          (fun i => (ls i).eval ν0)
          (fun p => den E M H ν0 Γ (ps p) γ) Sm
          (l.eval ν0) minsv _ (ch ⟨f, tv, htv⟩) := by
        show appChain (lamLv _ _ _ _ _ _ _ _ _) tv = _
        rw [appChain_lamLv_sem hE₀' _ hok hsem (fun tv htv => by rw [dite_eq_left htv]; exact hmemR f tv htv)
          tv htv, dite_eq_left htv]
      have hmT : M.Mem (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E M H ν0 Γ (ps p) γ) Sm _ (ch ⟨f, tv, htv⟩))
          (M.decode (Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) Sm
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).1
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).2)) := by
        have ho := Block.treeVal_mem (S := Sm) hS0 _ (ch ⟨f, tv, htv⟩)
        obtain ⟨cc, hcc⟩ := Block.indVal_eq (S := Sm)
          (s := (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).1)
          (iv := (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).2)
          (I := I₀) (E := E₀) (H := H₀) (us := fun i => (ls i).eval ν0)
          (pv := fun p => den E M H ν0 Γ (ps p) γ) fun k' hk' => hS0 k' hk' _
        unfold Block.treeTy at ho
        change M.Mem _ ⟨_, M.decodeAt _ (Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) Sm
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).1
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).2)⟩ at ho
        rw [hcc, M.decodeAt_tyVal'] at ho
        rw [hcc, M.decode_tyVal]
        exact ho
      obtain ⟨cc, hcc⟩ := motive_app_tyVal pre hX hE hE₀ HS₀ hΓ hps ihps (hms _) (ihms _) hγ
        (Block.srcIdx_idxOK hE₀' hI₀ (HS₀ _) fv f tv htv) hmT
      have e1 : motiveFam (l.eval ν0)
          (fun t => den E M H ν0 Γ (ms t) γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv)
          (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) Sm _
            (ch ⟨f, tv, htv⟩)) = cc := by
        refine (congrArg (M.decodeAt (l.eval ν0)) hcc).trans ?_
        exact M.decodeAt_tyVal' _ _
      have e2 : M.decode (M.app
          (appChain (den E M H ν0 Γ (ms (tg (fl s c) f)) γ)
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).2)
          (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) Sm _
            (ch ⟨f, tv, htv⟩))) = ⟨l.eval ν0, cc⟩ := by
        erw [hcc, M.decode_tyVal]
      rw [hap, happ ⟨f, tv, htv⟩, e1]
      erw [e2] at IH
      exact IH
    have hγ₃ := ctxVal_of_relTeleC hγ₂ hRih
    have C3 := comp_appTeleC hE HS hRih hΓ₃ hct hl hγ₃ C2
    -- the value of the case body
    have hd := den_caseType pre hX hE hE₀ hΓ hps hms (S := Sm) (ν := ν0) (s := s) (c := c)
      γ fv rv ihv
    rw [Inductive.caseTele, ← Tele.append_assoc, Ctor.fieldTele, ← Tele.append_assoc] at hd
    rw [appWs_eq_mkApps, appWs_eq_mkApps, appWs_eq_mkApps, ← mkApps_appendR, ← mkApps_appendR,
      ← List.append_assoc] at C3
    have htv := Block.ctorVal_recFieldVals hS0 ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ ch happ
    refine compR_mono _ (fun w hw => ?_) C3
    convert hw using 3
    · rw [hd, ← htv]
      show _ = M.app (appChain _ (Block.tgt E₀
        M H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E M H ν0 Γ (ps p) γ) s c fv)) _
      exact congrArg (fun z => M.app
        (appChain (den E M H ν0 Γ (ms s) γ) z) _) htgt.symm
    · rw [← appChain_append (minsv s c) fv rv, ← appChain_append (minsv s c) (Fin.append fv rv) ihv]
      rfl


end claim

section recr

variable {M : StructModel.{u}} {ρ : RParams} {S' : AsmStruct M (kleene.{u} ρ)} {Sm : SmallModelK M}
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} {pf : ProofOracle ζ}

set_option maxHeartbeats 2000000 in
/-- **The recursor of a propositional subsingleton with recursive fields of any arity and target at
an assignment where its level is `0`**, for a closed erasure, is realised by `RSv` with fuel above
the number of sorts, applied to the erased minor premises in the flat order. -/
theorem real_recrC {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    {η : Head ζ (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))}
    (law : FlatLaw ns Ns N fl) (hNs : ∀ s, Ns s ≤ 1) (F : Nat) (hF : ns < F)
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hOK : BlockOK Sm (recrVal Sm) E H η)
    (hfl : ∀ s c f, (((E.get η).block.ctors s c).ordinary f).level = .zero)
    (hEp : ∀ (s : Fin ns) (xs : List LBTerm) (t : LBTerm), Ep.recr η s xs t = RSv Ns fl k j ar tg F s xs)
    (hc : Ep.Closed)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ns}
    {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin ns → Expr ζ 0 n}
    {mins : (s : Fin ns) → Fin (Ns s) → Expr ζ 0 n}
    {is : Fin (ni s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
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
  have hblk : (E.get (Head.here.map pre.sigs)).block = (I₀.map stepP).map pre.sigs := by
    rw [Env.get_map]; rfl
  have hfl₀ : ∀ s c f, ((I₀.ctors s c).ordinary f).level = .zero := fun s c f => by
    have h := hfl s c f; rw [hblk] at h; exact h
  have h0 : Level.eval (fun i => (ls i).eval ν0) I₀.level = 0 := by rw [hblk] at h0'; exact h0'
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  rw [erS, boxIf_of_not hp, hEp, substl_RSv Ns fl k j ar tg (rctx_closed hσ)]
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change M.Mem _ (M.decode (Block.indVal E₀ M H₀ I₀ _ _ Sm s _)) at hmem
  simp only [Block.indVal, h0] at hmem
  rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨hnone, hne⟩ := hmem
  have hne : Nonempty (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) ⟨s, fun i => den E M H ν0 Γ (is i) γ⟩) := hne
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
  have ihps : ∀ p, Sound E M H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env M H ν0 hE HS (hps p) hΓ γ hγ
  have ihms : ∀ t, Sound E M H ν0 Γ (ms t) (ms t)
      ((E.get (Head.here.map pre.sigs)).block.motiveType (Head.here.map pre.sigs) ls ps l t) :=
    fun t γ hγ => soundness_env M H ν0 hE HS (hms t) hΓ γ hγ
  have hmv : (fun s c => den E M H ν0 Γ (mins s c) γ) =
      fun s c => den E M H ν0 Γ (mins' s c) γ := by
    funext s c
    exact (snd hE HS hΓ (hmins' s c) hγ).1.symm
  have hcase := NaturalModel.Struct3.SK.caseRule Sm pre hX hE hE₀ HS₀ ν0 hΓ hps hms
    (fun s c => (hmins' s c).right) ihps ihms
    (fun s c γ hγ => soundness_env M H ν0 hE HS (hmins' s c).right hΓ γ hγ) γ hγ
  rw [hmv] at hcase
  have hvs : ∀ s c, CompR ρ (S'.RelO (M.decode (den E M H ν0 Γ
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c) γ))
      (den E M H ν0 Γ (mins' s c) γ))
      ((List.map (substl σ) (List.flatten (List.ofFn fun s => List.ofFn fun c =>
        erS Ep pf Γ (mins' s c)))).getD (fl s c) .box) := by
    intro s c
    rw [law.flatten, List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [Function.comp_apply, Fin.is_lt, ↓reduceDIte, Option.getD_some]
    rw [law.right s c]
    exact ihmins s c γ σ hσ
  have hmsc : ∀ w ∈ List.map (substl σ) (List.flatten (List.ofFn fun s => List.ofFn fun c =>
      erS Ep pf Γ (mins' s c))), closedn 0 w = true := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.1 hx
    obtain ⟨s', rfl⟩ := List.mem_ofFn.1 hL
    obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hxL
    refine TargetLift.closedn_substl σ _ 0 (rctx_closed hσ) ?_
    rw [Nat.zero_add, rctx_len hσ]
    exact erS_closed hc Γ _
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' := envWF_of_snoc hE₀
  have C := rec_claimC S' Sm pre hX hE hE₀ HS HS₀ hNs
    (fun s => (reachSet M E₀ H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) s).card)
    hfl₀ hΓ hl h0 hps hms hγ
    (fun _ _ c f tv _ ht hval => card_reach_lt hNs hE₀' hI₀ (HS₀ _) hfl₀ ⟨c, f, tv, rfl, hval⟩ ht)
    (fun s c => den E M H ν0 Γ (mins' s c) γ) _ hmsc hcase hvs _ t F
    (lt_of_le_of_lt (card_reach_le _) hF)
  have hv : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) Sm
        (l.eval ν0) (fun s c => den E M H ν0 Γ (mins' s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, hrec, hmv]
  have hval0 : Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) Sm _ t = none := by
    unfold Block.treeVal; rw [h0]
  have hres' : den E M H ν0 Γ (Inductive.motiveResult (ms s) is maj) γ =
      M.app (appChain (den E M H ν0 Γ (ms s) γ) (fun i => den E M H ν0 Γ (is i) γ))
        (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E M H ν0 Γ (ps p) γ) Sm _ t) := by
    rw [hval0, ← hnone]
    simp only [Inductive.motiveResult, den_app, den_apps]
  show CompR ρ _ _
  rw [hv, hres']
  exact C

end recr

/-! ## The certificate -/

section certC2

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- **The certificate under closedness of the head of a propositional block of `genSigX`** with
at most one constructor per sort and propositional fields, whose recursor at the sort `s` is erased
to `RSv` with fuel `F` above the number of sorts (`hEp`): recursive fields of any arity and target,
no rank. -/
theorem headOC_C {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    (law : FlatLaw ns Ns N fl) (hNs : ∀ s, Ns s ≤ 1) (F : Nat) (hF : ns < F)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
    (I : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg)) (hlev : I.level = .zero)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {Ep : ErParams (ζ₀.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))}
    (hEp : ∀ (s : Fin ns) (xs : List LBTerm) (t : LBTerm),
      Ep.recr Head.here s xs t = RSv Ns fl k j ar tg F s xs) :
    HeadOCc S (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg)) (blockSem Sm (recrVal Sm) E₀ H₀ I))
      Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp' hc' hE' HS'
  have hOK : BlockOK Sm (recrVal Sm) E' H' (Head.here.map pre.sigs) :=
    ⟨_, E₀, H₀, I, pre, rfl, hX, hE₀, HS₀⟩
  have hlev' : (E'.get (Head.here.map pre.sigs)).block.level = .zero := by
    rw [block_of_pre pre]; exact hlev
  have hfl' : ∀ s c f, (((E'.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).level = .zero :=
    fun s c f => by rw [block_of_pre pre]; exact hfl s c f
  have hEpr : ∀ (s : Fin ns) (xs : List LBTerm) (t : LBTerm),
      Ep'.recr (Head.here.map pre.sigs) s xs t = RSv Ns fl k j ar tg F s xs :=
    fun s xs t => (hEp'.recr _ s xs t).trans (hEp s xs t)
  have h0 : ∀ ls : Fin nl → Level 0,
      Level.eval (fun i => (ls i).eval ν0) (E'.get (Head.here.map pre.sigs)).block.level = 0 :=
    fun ls => by rw [hlev']; rfl
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _ _ _ hΓ
    obtain ⟨l, hT⟩ := Defeq.regular hd
    obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
    have hl : l.eval ν0 = 0 := by
      rw [TypeEq.sort_inj hE' hΓ hTs, hlev']; rfl
    exact ⟨fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.left hT hl,
      fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.right hT hl⟩
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ _ hΓ
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, humins, -⟩
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
    · exact real_recrC law hNs F hF hE' HS' (canonPf_ok hE') hOK hfl' hEpr hc' hΓ
        (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left (h0 ls) hd.left
        (fun s c => (hmins s c).left) (fun s c => (ihmins s c hΓ).1 (humins s c))
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
    · exact real_recrC law hNs F hF hE' HS' (canonPf_ok hE') hOK hfl' hEpr hc' hΓ
        (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left (h0 ls) hd.symm
        (fun s c => (hmins s c).symm) (fun s c => (ihmins s c hΓ).2 (humins s c))

/-- `headOC_C` along an equation of signatures. -/
theorem headOC_C_eq {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns} {ι : IndSig}
    (e : ι = genSigX nl np ns Ns ni N fl k j ar tg)
    (law : FlatLaw ns Ns N fl) (hNs : ∀ s, Ns s ≤ 1) (F : Nat) (hF : ns < F)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
    (I : Inductive ζ₀ ι) (hlev : I.level = .zero)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {Ep : ErParams (ζ₀.snoc (.inductive ι))}
    (hEp : ∀ (s : Fin ns) (xs : List LBTerm) (t : LBTerm),
      Ep.recr Head.here s xs t = RSv Ns fl k j ar tg F s xs) :
    HeadOCc S (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive ι) (blockSem Sm (recrVal Sm) E₀ H₀ I)) Ep Head.here := by
  subst e
  exact headOC_C S Sm law hNs F hF I hlev hfl hE₀ HS₀ hEp

/-- A syntactic subsingleton has at most one constructor per sort. -/
theorem nctors_le_one {ζ₀ : Sigs} {ι : IndSig} {I : Inductive ζ₀ ι} (hsub : I.Subsingleton)
    (s : Fin ι.nsorts) : ι.nctors s ≤ 1 := by
  by_contra h
  have h01 := hsub.unique s ⟨0, by omega⟩ ⟨1, by omega⟩
  simp at h01

/-- **The certificate of every syntactic subsingleton of level `0` with propositional ordinary
fields** (any sorts, parameters, indices, recursive fields of any arity and target), for the
erasure `RSv` over the presentation of `genSigX_complete`, with fuel `ns + 1`. -/
theorem headOC_sub {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M} {ι : IndSig}
    (I : Inductive ζ₀ ι) (hsub : I.Subsingleton) (hlev : I.level = .zero)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {Ep : ErParams (ζ₀.snoc (.inductive ι))}
    (hEp : ∀ (s : Fin ι.nsorts) (xs : List LBTerm) (t : LBTerm),
      Ep.recr Head.here s xs t = RSv ι.nctors (flT ι.nctors) (fun i => (ctorT ι i).nfields)
        (fun i => (ctorT ι i).nrecFields) (fun i => (ctorT ι i).recursiveArity)
        (fun i => (ctorT ι i).recursiveTarget) (ι.nsorts + 1) s xs) :
    HeadOCc S (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive ι) (blockSem Sm (recrVal Sm) E₀ H₀ I)) Ep Head.here :=
  headOC_C_eq S Sm (genSigX_complete ι) (lawT _ _) (nctors_le_one hsub) (ι.nsorts + 1)
    (Nat.lt_succ_self _) I hlev hfl hE₀ HS₀ hEp

end certC2

/-! ## Every syntactic subsingleton of level `0` declared first -/

/-- The erasure of a block declared first: constructors to `□`, the recursor at `s` to `RSv` with
fuel `ns + 1`. -/
def EpSub (ι : IndSig) : ErParams (Sigs.nil.snoc (.inductive ι)) where
  cst _ := .box
  ctor _ _ _ _ := .box
  recr _ s ms _ := if h : s < ι.nsorts then
      RSv ι.nctors (flT ι.nctors) (fun i => (ctorT ι i).nfields) (fun i => (ctorT ι i).nrecFields)
        (fun i => (ctorT ι i).recursiveArity) (fun i => (ctorT ι i).recursiveTarget) (ι.nsorts + 1)
        ⟨s, h⟩ ms
    else .box

theorem EpSub_closed (ι : IndSig) : (EpSub ι).Closed where
  cst _ := rfl
  ctor _ _ _ _ _ _ := rfl
  recr _ s _ _ _ hms _ := by
    show closedn _ (if h : s < ι.nsorts then _ else _) = true
    split
    · exact closedn_RSv _ _ _ _ _ _ hms _ _
    · rfl

section sub

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- **`OpenCasesX` for every syntactic subsingleton of level `0` with propositional ordinary fields
declared first**, erased by `EpSub`, every `A`. -/
theorem OC_sub {ι : IndSig} (I : Inductive Sigs.nil ι) (hI : InductiveWF Env.nil I)
    (hsub : I.Subsingleton) (hlev : I.level = .zero)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero) (A : Allow (Sigs.nil.snoc (.inductive ι)))
    (HS : HeadSound (Env.nil.snoc (.inductive I)) M
      ((HeadSem.trivial .nil M).snoc (sig := .inductive ι)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) I)) ν0)
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound Env.nil M (HeadSem.trivial .nil M) ν) :
    OpenCasesX (Env.nil.snoc (.inductive I))
      ((HeadSem.trivial .nil M).snoc (sig := .inductive ι)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) I)) S (EpSub ι)
      (canonPf (Env.nil.snoc (.inductive I))) A := by
  refine openCasesX_of_headOCc (.snoc .nil (.inductive hI)) HS (EpSub_closed ι) (fun θ => ?_) A
  cases θ with
  | here =>
    refine headOC_sub S Sm I hsub hlev hfl (.snoc .nil (.inductive hI)) HS₀ (fun s xs t => ?_)
    show (if h : s.val < ι.nsorts then _ else _) = _
    rw [dite_eq_left s.isLt]
  | there θ => exact nomatch θ

end sub

section subM

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (ρ : RParams)
  (W : TreeRelK (MR hm hi ρ) LBTerm)

/-- **`OC_sub` in the model `MR`**, every relation family. -/
theorem OC_subM {ι : IndSig} (I : Inductive Sigs.nil ι) (hI : InductiveWF Env.nil I)
    (hsub : I.Subsingleton) (hlev : I.level = .zero)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero) (A : Allow (Sigs.nil.snoc (.inductive ι))) :
    OpenCasesX (Env.nil.snoc (.inductive I))
      ((HeadSem.trivial .nil (MR hm hi ρ)).snoc (sig := .inductive ι)
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) Env.nil (HeadSem.trivial .nil _) I))
      (SR hm hi ρ) (EpSub ι) (canonPf (Env.nil.snoc (.inductive I))) A :=
  OC_sub (SR hm hi ρ) (SKX hm hi W) I hI hsub hlev hfl A
    (headSound_of_ok (.snoc .nil (.inductive hI))
      ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ))
        (Ind := structInterpK (SKX hm hi W))).ind.ok (.snoc .nil (.inductive hI))) ν0)
    (fun ν => headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi
      (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ)) (Ind := structInterpK (SKX hm hi W))).ok .nil) ν)

end subM



/-! ## Instance: `P₁ (A : Prop) | mk (h : A → P₂ A)`, `P₂ (A : Prop) | mk (h : A → P₁ A)` -/

/-- Targets: the field of `P₁.mk` into `P₂`, that of `P₂.mk` into `P₁`. -/
def tgPC (c : Fin 2) (_ : Fin 1) : Fin 2 := if c.val = 0 then 1 else 0

abbrev pcSig : IndSig := genSigX 0 1 2 (fun _ => 1) (fun _ => 0) 2 flPQ (fun _ => 0) (fun _ => 1)
  (fun _ _ => 1) tgPC

/-- `mutual P₁ (A : Prop) : Prop | mk (h : A → P₂ A); P₂ (A : Prop) : Prop | mk (h : A → P₁ A)
end`: a cycle of length `2` of recursive fields of arity `1`. -/
@[reducible] def pcBlock {ζ : Sigs} : Inductive ζ pcSig where
  params := #t[.sort .zero]
  indices _ := .nil
  level := .zero
  ctors _ _ :=
    { ordinary := fun f => f.elim0
      recursive := fun _ => ⟨#t[.var 0], fun i => i.elim0⟩
      targetIndices := fun i => i.elim0 }

theorem pcBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (pcBlock (ζ := ζ)) := by
  have h1 : E[(#t[.sort .zero] : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  refine ⟨.snoc .nil ⟨_, trivial, .sortDF⟩, fun _ => .nil, fun s c => ?_⟩
  exact ⟨fun f => f.elim0, fun _ => ⟨.snoc .nil ⟨_, fun ν => by simp, varGetL h1 0 rfl⟩,
    fun i => i.elim0⟩, fun i => i.elim0⟩

/-- `P₁`, `P₂` is not a syntactic subsingleton: it has two sorts. -/
theorem pcBlock_not_subsingleton : ¬ (pcBlock (ζ := Sigs.nil)).Subsingleton :=
  fun h => absurd h.single (by decide)

/-- **The recursors of `P₁`, `P₂` eliminate exactly into `Prop`**, as Lean's kernel allows for this
mutual block of propositions. -/
theorem pcBlock_recAllowed_iff {ℓ : Nat} (ls : Fin 0 → Level ℓ) (l : Level ℓ) :
    (pcBlock (ζ := Sigs.nil)).RecAllowed l ↔ ∀ ν, l.eval ν = 0 := by
  constructor
  · rintro (h | rfl)
    · exfalso
      rcases h with h | h
      · exact pcBlock_not_subsingleton h
      · have := h (fun _ => 0)
        simp [Level.one] at this
    · intro ν
      rfl
  · intro h
    exact .inr (Level.ext fun ν => by simpa using h ν)

/-- The erasure: constructors to `□`, the recursor at `s` to `RSv` with fuel `3`. -/
def EpPC : ErParams (Sigs.nil.snoc (.inductive pcSig)) where
  cst _ := .box
  ctor _ _ _ _ := .box
  recr _ s ms _ := if h : s < 2 then
      RSv (fun _ => 1) flPQ (fun _ => 0) (fun _ => 1) (fun _ _ => 1) tgPC 3 ⟨s, h⟩ ms
    else .box

theorem EpPC_closed : EpPC.Closed where
  cst _ := rfl
  ctor _ _ _ _ _ _ := rfl
  recr _ s _ _ _ hms _ := by
    show closedn _ (if h : s < 2 then _ else _) = true
    split
    · exact closedn_RSv _ _ _ _ _ _ hms _ _
    · rfl

section instC

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- **`OpenCasesX` for `P₁`, `P₂`** (a cycle of recursive fields), every `A`. -/
theorem OCPC (A : Allow (Sigs.nil.snoc (.inductive pcSig)))
    (HS : HeadSound (Env.nil.snoc (.inductive (pcBlock (ζ := Sigs.nil)))) M
      ((HeadSem.trivial .nil M).snoc (sig := .inductive pcSig)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) pcBlock)) ν0)
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound Env.nil M (HeadSem.trivial .nil M) ν) :
    OpenCasesX (Env.nil.snoc (.inductive (pcBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil M).snoc (sig := .inductive pcSig)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) pcBlock)) S EpPC
      (canonPf (Env.nil.snoc (.inductive (pcBlock (ζ := Sigs.nil))))) A := by
  refine openCasesX_of_headOCc (.snoc .nil (.inductive (pcBlock_wf _))) HS EpPC_closed
    (fun θ => ?_) A
  cases θ with
  | here =>
    refine headOC_C S Sm lawPQ (fun _ => le_rfl) 3 (by decide) pcBlock rfl (fun _ _ f => f.elim0)
      (.snoc .nil (.inductive (pcBlock_wf _))) HS₀ (fun s xs t => ?_)
    show (if h : s.val < 2 then _ else _) = _
    rw [dite_eq_left s.isLt]
  | there θ => exact nomatch θ

end instC

section modelC

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (ρ : RParams)
  (W : TreeRelK (MR hm hi ρ) LBTerm)

/-- **`OpenCasesX` for `P₁`, `P₂` in the model `MR`**, every relation family and `A`. -/
theorem OCPCM (A : Allow (Sigs.nil.snoc (.inductive pcSig))) :
    OpenCasesX (Env.nil.snoc (.inductive (pcBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil (MR hm hi ρ)).snoc (sig := .inductive pcSig)
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) Env.nil (HeadSem.trivial .nil _) pcBlock))
      (SR hm hi ρ) EpPC (canonPf (Env.nil.snoc (.inductive (pcBlock (ζ := Sigs.nil))))) A :=
  OCPC (SR hm hi ρ) (SKX hm hi W) A
    (headSound_of_ok (.snoc .nil (.inductive (pcBlock_wf _)))
      ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ))
        (Ind := structInterpK (SKX hm hi W))).ind.ok (.snoc .nil (.inductive (pcBlock_wf _)))) ν0)
    (fun ν => headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi
      (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ)) (Ind := structInterpK (SKX hm hi W))).ok .nil) ν)

end modelC

section subEx

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (ρ : RParams)
  (W : TreeRelK (MR hm hi ρ) LBTerm)

/-- `PA (A : Prop) | mk (h : A → PA A)` by the general theorem. -/
theorem OCPA_sub (A : Allow (Sigs.nil.snoc (.inductive paSig))) :
    OpenCasesX (Env.nil.snoc (.inductive (paBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil (MR hm hi ρ)).snoc (sig := .inductive paSig)
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) Env.nil (HeadSem.trivial .nil _) paBlock))
      (SR hm hi ρ) (EpSub paSig) (canonPf (Env.nil.snoc (.inductive (paBlock (ζ := Sigs.nil))))) A :=
  OC_prop (SR hm hi ρ) paBlock (fun _ => rfl) paBlock_not_subsingleton
    (.snoc .nil (.inductive (paBlock_wf _)))
    (headSound_of_ok (.snoc .nil (.inductive (paBlock_wf _)))
      ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ))
        (Ind := structInterpK (SKX hm hi W))).ind.ok (.snoc .nil (.inductive (paBlock_wf _)))) ν0)
    (EpSub paSig) A

/-- The cycle of length `1`, `PA (A : Prop) | mk (h : A → PA A)`, eliminates only into `Prop` under
the renovated Lean kernel (lean4#14977, lean4#13851): it is recursive, so not a syntactic
subsingleton, and its level is `0`. -/
theorem paBlock_not_largeElim : ¬ (paBlock (ζ := Sigs.nil)).LargeElim := by
  rintro (h | h)
  · exact paBlock_not_subsingleton h
  · have := h (fun _ => 0)
    simp [Level.one] at this

/-- The cycle `P₁ (A) | mk (h : A → P₂ A)`, `P₂ (A) | mk (h : A → P₁ A)`, every erasure: its recursors
eliminate into `Prop` only (`OC_prop`). -/
theorem OCPC_sub (A : Allow (Sigs.nil.snoc (.inductive pcSig))) :
    OpenCasesX (Env.nil.snoc (.inductive (pcBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil (MR hm hi ρ)).snoc (sig := .inductive pcSig)
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) Env.nil (HeadSem.trivial .nil _) pcBlock))
      (SR hm hi ρ) (EpSub pcSig) (canonPf (Env.nil.snoc (.inductive (pcBlock (ζ := Sigs.nil))))) A :=
  OC_prop (SR hm hi ρ) pcBlock (fun _ => rfl) pcBlock_not_subsingleton
    (.snoc .nil (.inductive (pcBlock_wf _)))
    (headSound_of_ok (.snoc .nil (.inductive (pcBlock_wf _)))
      ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ))
        (Ind := structInterpK (SKX hm hi W))).ind.ok (.snoc .nil (.inductive (pcBlock_wf _)))) ν0)
    (EpSub pcSig) A

end subEx

end NaturalModel.Struct3.SK.GP
