module

public import MetaleanExt.StructSemantics.IndIota

/-!
# The rule `ι`

`BlockOK.sound_iota`: for a valid block whose recursors take the values `recrVal`, the recursor at
a constructor has the value of the minor premise at the fields, the recursive fields and the
induction hypotheses. Cases: the motive level is `0` (both values are proofs, by `caseRule` and
`recrVal_mem`); the block level is `k + 1` (the tree of the constructor value is rebuilt from the
recursive fields); the block level is `0` and the block is a subsingleton (`RecIndep`: the value of
the recursor at a tree does not depend on the tree).
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {M : StructModel.{w}} (S : SmallModel M)

/-- The value of the recursor at a tree does not depend on the tree, for subsingleton blocks of
level `0`. -/
def RecIndep : Prop :=
  ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι}
    {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.Obj} {u : Nat}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → M.Obj},
    EnvWF E → InductiveWF E I → HeadSound E M H us → I.Subsingleton → I.level.eval us = 0 →
    ∀ (x : IdxSet M ι) (t t' : Block.Tree E M H I us pv x),
      Block.recVal E M H I us pv S u mins x t = Block.recVal E M H I us pv S u mins x t'

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ℓ : Nat} {ν : Param ℓ → Nat} {ι : IndSig}

/-- **The rule `ι`** for a valid block, from `RecIndep`. -/
theorem BlockOK.sound_iota (hindep : RecIndep S) (hE : EnvWF E) {η : Head ζ (.inductive ι)}
    (hok : BlockOK S (recrVal S) E H η) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hRA : (E.get η).block.LargeElim)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t)
    (hmins : ∀ t c, E[Γ] ⊢ mins t c : (E.get η).block.caseFnType η ls ps ms t c)
    (hfds : ∀ f, E[Γ] ⊢ fds f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))
    (hrecFds : ∀ f, E[Γ] ⊢ recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p))
    (ihms : ∀ t, Sound E M H ν Γ (ms t) (ms t) ((E.get η).block.motiveType η ls ps u t))
    (ihmins : ∀ t c, Sound E M H ν Γ (mins t c) (mins t c) ((E.get η).block.caseFnType η ls ps ms t c))
    (ihfds : ∀ f, Sound E M H ν Γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (ihrecFds : ∀ f, Sound E M H ν Γ (recFds f) (recFds f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)))
    (ihlhs : Sound E M H ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds)) :
    Sound E M H ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  intro γ hγ
  refine ⟨?_, (ihlhs γ hγ).2⟩
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have hI₀ := inductiveWF_of_snoc hE₀
  unfold Inductive.iotaLhs Inductive.iotaRhs
  rw [den_recr, hX.recr Head.here, den_apps, den_apps, den_apps,
    ← appChain_append (den E M H ν Γ (mins s c) γ) (fun f => den E M H ν Γ (fds f) γ)
      (fun f => den E M H ν Γ (recFds f) γ), ← appChain_append]
  have htg : (fun i => den E M H ν Γ (((E.get (Head.here.map pre.sigs)).block.ctors s c).targetIndex
      ls ps fds i) γ) = Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ)
        s c (fun f => den E M H ν Γ (fds f) γ) :=
    funext (tgt_eq_of_sound pre hX hE hE₀ hΓ hps hfds γ)
  have hmj : den E M H ν Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) γ =
      Block.ctorVal E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S s c
        (fun f => den E M H ν Γ (fds f) γ) (fun f => den E M H ν Γ (recFds f) γ) := by
    rw [den_ctor, hX.ctor Head.here]
    rfl
  rw [htg, hmj]
  have hihv : (fun f => den E M H ν Γ ((E.get (Head.here.map pre.sigs)).block.iotaIHs
      (Head.here.map pre.sigs) ls u ps ms mins s c fds recFds f) γ) = fun f =>
      lamLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c) ((I₀.ctors s c).recursive f).tele
        (u.eval ν) (Fin.append (fun p => den E M H ν Γ (ps p) γ) fun f => den E M H ν Γ (fds f) γ)
        fun tv => recrVal S ζ₀ E₀ H₀ ι I₀ ((ι.ctors s c).recursiveTarget f) (fun i => (ls i).eval ν)
          (u.eval ν) (fun p => den E M H ν Γ (ps p) γ) (fun t => den E M H ν Γ (ms t) γ)
          (fun t c' => den E M H ν Γ (mins t c') γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
            (fun f => den E M H ν Γ (fds f) γ) f tv).2
          (appChain (den E M H ν Γ (recFds f) γ) tv) :=
    funext fun f => den_iotaIH pre hX hE hE₀ hΓ (.inl hRA) hps hms hmins hfds f (hrecFds f) γ
  rw [hihv]
  change recrVal S ζ₀ E₀ H₀ ι I₀ s (fun i => (ls i).eval ν) (u.eval ν)
    (fun p => den E M H ν Γ (ps p) γ) (fun t => den E M H ν Γ (ms t) γ)
    (fun t c' => den E M H ν Γ (mins t c') γ)
    (Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
      (fun f => den E M H ν Γ (fds f) γ))
    (Block.ctorVal E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S s c
      (fun f => den E M H ν Γ (fds f) γ) (fun f => den E M H ν Γ (recFds f) γ)) = _
  have hF := fieldsOK_of_sound pre hX hE hE₀ hΓ hps hfds ihps ihfds hγ
  have hrvm : ∀ f, M.Mem (den E M H ν Γ (recFds f) γ) (piLv E₀ M H₀ (fun i => (ls i).eval ν)
      (Block.fieldCtx I₀ s c) ((I₀.ctors s c).recursive f).tele (I₀.level.eval fun i => (ls i).eval ν)
      (Fin.append (fun p => den E M H ν Γ (ps p) γ) fun f => den E M H ν Γ (fds f) γ)
      fun tv => Block.treeTy E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
          (fun f => den E M H ν Γ (fds f) γ) f tv)) := by
    intro f
    have h := (ihrecFds f γ hγ).2
    have hd := decode_recFieldExpr pre hX hE hE₀ hΓ hps hfds ihps ihfds f
      ⟨_, (Defeq.regular (hrecFds f)).choose_spec⟩ HS hγ
    unfold Ctor.recursiveFieldExpr at hd
    rwa [hd] at h
  have hcase := caseRule S pre hX hE hE₀ HS ν hΓ hps hms hmins ihps ihms ihmins γ hγ
  have hmajc : ∀ f tv, CtxVal E₀ M H₀ (fun i => (ls i).eval ν)
      (Block.fieldCtx I₀ s c ++ ((I₀.ctors s c).recursive f).tele)
      (Fin.append (Fin.append (fun p => den E M H ν Γ (ps p) γ) fun f => den E M H ν Γ (fds f) γ) tv) →
      M.Mem (appChain (den E M H ν Γ (recFds f) γ) tv) (M.decode (Block.indVal E₀ M H₀ I₀
        (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
          (fun f => den E M H ν Γ (fds f) γ) f tv).1
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
          (fun f => den E M H ν Γ (fds f) γ) f tv).2)) := by
    intro f tv htv
    have ho := mem_appChain_piLv hE₀' _ (Block.fieldTele_ok hI₀ s c f)
      (Block.fieldTele_sem hE₀' hI₀ (HS _) s c f) (hrvm f) tv htv
    obtain ⟨cc, hcc⟩ := Block.indVal_eq (S := S)
      (s := (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
        (fun f => den E M H ν Γ (fds f) γ) f tv).1)
      (iv := (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
        (fun f => den E M H ν Γ (fds f) γ) f tv).2)
      (I := I₀) (E := E₀) (H := H₀) (us := fun i => (ls i).eval ν)
      (pv := fun p => den E M H ν Γ (ps p) γ)
      fun k hk => small_tree_of_wf S hE₀' hI₀ (HS _) hk _ _
    unfold Block.treeTy at ho
    rw [hcc, M.decodeAt_tyVal'] at ho
    rw [hcc, M.decode_tyVal]
    exact ho
  by_cases hu0 : u.eval ν = 0
  · -- the motive level is `0`: both values are proofs
    have hl := recrVal_mem S hE₀' hI₀ (HS _) (fun t => den E M H ν Γ (ms t) γ) hcase s _
      (Block.ctorVal_mem hE₀' hI₀ (HS _) hF hrvm)
    have hih : ∀ f, M.Mem (lamLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c)
        ((I₀.ctors s c).recursive f).tele
        (u.eval ν) (Fin.append (fun p => den E M H ν Γ (ps p) γ) fun f => den E M H ν Γ (fds f) γ)
        fun tv => recrVal S ζ₀ E₀ H₀ ι I₀ ((ι.ctors s c).recursiveTarget f) (fun i => (ls i).eval ν)
          (u.eval ν) (fun p => den E M H ν Γ (ps p) γ) (fun t => den E M H ν Γ (ms t) γ)
          (fun t c' => den E M H ν Γ (mins t c') γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
            (fun f => den E M H ν Γ (fds f) γ) f tv).2
          (appChain (den E M H ν Γ (recFds f) γ) tv)) (Block.ihTy E₀ M H₀ I₀ (fun i => (ls i).eval ν)
        (fun p => den E M H ν Γ (ps p) γ) (motiveFam (u.eval ν) fun t => den E M H ν Γ (ms t) γ)
        ⟨s, Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
          (fun f => den E M H ν Γ (fds f) γ)⟩ ⟨c, fun f => den E M H ν Γ (fds f) γ, hF, rfl⟩
        (fun f => den E M H ν Γ (recFds f) γ) f) := fun f =>
      mem_lamLv_piLv hE₀' _ (Block.fieldTele_ok hI₀ s c f) (Block.fieldTele_sem hE₀' hI₀ (HS _) s c f)
        hF fun tv htv => recrVal_mem S hE₀' hI₀ (HS _) (fun t => den E M H ν Γ (ms t) γ) hcase _ _
          (hmajc f tv htv)
    have hr := hcase ⟨s, Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
      (fun f => den E M H ν Γ (fds f) γ)⟩ ⟨c, fun f => den E M H ν Γ (fds f) γ, hF, rfl⟩
      (fun f => den E M H ν Γ (recFds f) γ) (fun (f : Fin (ι.ctors s c).nrecFields) =>
      lamLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c) ((I₀.ctors s c).recursive f).tele
        (u.eval ν) (Fin.append (fun p => den E M H ν Γ (ps p) γ) fun f => den E M H ν Γ (fds f) γ)
        fun tv => recrVal S ζ₀ E₀ H₀ ι I₀ ((ι.ctors s c).recursiveTarget f) (fun i => (ls i).eval ν)
          (u.eval ν) (fun p => den E M H ν Γ (ps p) γ) (fun t => den E M H ν Γ (ms t) γ)
          (fun t c' => den E M H ν Γ (mins t c') γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
            (fun f => den E M H ν Γ (fds f) γ) f tv).2
          (appChain (den E M H ν Γ (recFds f) γ) tv)) hrvm hih
    have e1 := M.mem_of_zero hu0 hl
    have e2 := M.mem_of_zero hu0 hr
    rw [e1]
    exact e2.symm
  cases hL : I₀.level.eval (fun i => (ls i).eval ν) with
  | succ k =>
    have hs : ∀ x, S.Small k (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν)
        (fun p => den E M H ν Γ (ps p) γ) x) := fun x => small_tree_of_wf S hE₀' hI₀ (HS _) hL _ x
    have hS' : ∀ k', I₀.level.eval (fun i => (ls i).eval ν) = k' + 1 → ∀ x, S.Small k'
        (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) x) :=
      fun k' hk' x => small_tree_of_wf S hE₀' hI₀ (HS _) hk' _ x
    have hRec : Block.RecOK E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S k hs
        s c (fun f => den E M H ν Γ (fds f) γ) (fun f => den E M H ν Γ (recFds f) γ) := by
      intro f tv htv
      have h := mem_appChain_piLv hE₀' _ (Block.fieldTele_ok hI₀ s c f)
        (Block.fieldTele_sem hE₀' hI₀ (HS _) s c f) (hrvm f) tv htv
      unfold Block.treeTy Block.indVal at h
      simp only [hL, dif_pos (hs _)] at h
      rw [hL] at h
      rwa [M.decodeAt_tyVal'] at h
    rw [Block.recrVal_ctorVal hL hs _ _ _ hF hRec]
    refine congrArg₂ (fun a b => appChain (den E M H ν Γ (mins s c) γ)
      (Fin.append (Fin.append (fun f => den E M H ν Γ (fds f) γ) a) b)) ?_ ?_
    · funext f
      exact piLv_ext hE₀' _ (Block.fieldTele_ok hI₀ s c f) (Block.fieldTele_sem hE₀' hI₀ (HS _) s c f)
        hF (Block.recFieldVals_mem hE₀' hI₀ (HS _) hS' _ _ _ f) (hrvm f) fun tv htv =>
          (Block.appChain_recFieldVals hE₀' hI₀ (HS _) hS' _ _ _ ⟨f, tv, htv⟩).trans
            (Block.treeVal_child hL hs hRec f tv htv)
    · funext f
      unfold Block.ihVals
      refine lamLv_congr _ _ hF fun tv htv => ?_
      rw [dif_pos htv, ← Block.treeVal_child hL hs hRec f tv htv]
      exact (Block.recrVal_treeVal hL hs (u.eval ν) (fun t => den E M H ν Γ (ms t) γ)
        (fun t c' => den E M H ν Γ (mins t c') γ) _ _
        ((S.codeEquiv (hs _)) (M.toElt (hRec f tv htv)))).symm
  | zero =>
    have hsub : I₀.Subsingleton := by
      have h := hRA
      rw [block_of_pre pre, Inductive.largeElim_map, Inductive.largeElim_map] at h
      rcases h with h | h
      · exact h
      · have h1 := h (fun i => (ls i).eval ν)
        simp only [Level.eval_one] at h1
        omega
    have h0 := Block.ctorVal_mem hE₀' hI₀ (HS _) hF hrvm
    unfold Block.indVal at h0
    simp only [hL] at h0
    rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at h0
    have hch : ∀ b : Block.Pos E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ)
        ⟨s, Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
          (fun f => den E M H ν Γ (fds f) γ)⟩ ⟨c, fun f => den E M H ν Γ (fds f) γ, hF, rfl⟩,
        Nonempty (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ)
          (Block.src E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) _ _ b)) := by
      intro b
      have h := mem_appChain_piLv hE₀' _ (Block.fieldTele_ok hI₀ s c b.1)
        (Block.fieldTele_sem hE₀' hI₀ (HS _) s c b.1) (hrvm b.1) b.2.1 b.2.2
      unfold Block.treeTy Block.indVal at h
      simp only [hL] at h
      rw [hL] at h
      rw [M.decodeAt_tyVal', M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at h
      exact h.2
    have hrv0 : ∀ f tv, CtxVal E₀ M H₀ (fun i => (ls i).eval ν)
        (Block.fieldCtx I₀ s c ++ ((I₀.ctors s c).recursive f).tele)
        (Fin.append (Fin.append (fun p => den E M H ν Γ (ps p) γ) fun f => den E M H ν Γ (fds f) γ) tv) →
        appChain (den E M H ν Γ (recFds f) γ) tv = none := by
      intro f tv htv
      have h := mem_appChain_piLv hE₀' _ (Block.fieldTele_ok hI₀ s c f)
        (Block.fieldTele_sem hE₀' hI₀ (HS _) s c f) (hrvm f) tv htv
      exact M.mem_of_zero hL h
    unfold recrVal
    simp only [hL]
    rw [dif_pos h0.2]
    rw [hindep hE₀' hI₀ (HS _) hsub hL _ _ (IW.sup _ ⟨c, fun f => den E M H ν Γ (fds f) γ, hF, rfl⟩
      fun b => Classical.choice (hch b))]
    refine congrArg₂ (fun a b => appChain (den E M H ν Γ (mins s c) γ)
      (Fin.append (Fin.append (fun f => den E M H ν Γ (fds f) γ) a) b)) ?_ ?_
    · funext f
      have hS' : ∀ k', I₀.level.eval (fun i => (ls i).eval ν) = k' + 1 → ∀ x, S.Small k'
          (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) x) :=
        fun k' hk' x => small_tree_of_wf S hE₀' hI₀ (HS _) hk' _ x
      refine piLv_ext hE₀' _ (Block.fieldTele_ok hI₀ s c f) (Block.fieldTele_sem hE₀' hI₀ (HS _) s c f)
        hF (Block.recFieldVals_mem hE₀' hI₀ (HS _) hS' _ _ _ f) (hrvm f) fun tv htv => ?_
      rw [Block.appChain_recFieldVals hE₀' hI₀ (HS _) hS' _ _ _ ⟨f, tv, htv⟩, hrv0 f tv htv]
      unfold Block.treeVal
      simp only [hL]
    · funext f
      unfold Block.ihVals
      refine lamLv_congr _ _ hF fun tv htv => ?_
      have hne : Nonempty (Block.Tree E₀ M H₀ I₀
          (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ)
          ⟨(ι.ctors s c).recursiveTarget f, (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν)
            (fun p => den E M H ν Γ (ps p) γ) s c (fun f => den E M H ν Γ (fds f) γ) f tv).2⟩) :=
        hch ⟨f, tv, htv⟩
      rw [dif_pos htv, dif_pos hne]
      exact hindep (pv := fun p => den E M H ν Γ (ps p) γ) (u := u.eval ν)
        (mins := fun t c' => den E M H ν Γ (mins t c') γ) hE₀' hI₀ (HS _) hsub hL
        ⟨(ι.ctors s c).recursiveTarget f, (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν)
          (fun p => den E M H ν Γ (ps p) γ) s c (fun f => den E M H ν Γ (fds f) γ) f tv).2⟩
        (Classical.choice (hch ⟨f, tv, htv⟩)) (Classical.choice hne)

/-- The rule `ι` for valid blocks from `RecIndep`. -/
theorem iotaOpen_of_indep (hindep : RecIndep S) : IotaOpen S :=
  fun hE hok _ ν =>
    ⟨fun hΓ hRA hps hms hmins hfds hrecFds _ _ _ ihps ihms ihmins ihfds ihrecFds ihlhs _ =>
      BlockOK.sound_iota S hindep hE (hok _) hΓ hRA hps hms hmins hfds hrecFds ihps ihms ihmins
        ihfds ihrecFds ihlhs⟩

/-- **Consistency** (the statement of `Metalean.consistency`) from a strictly increasing sequence of
inaccessibles and `RecIndep` in its model. -/
theorem consistency_of_inaccessibles_indep (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (hindep : RecIndep (towerSmallI κ hm hi)) : Con :=
  consistency_of_inaccessibles_iota κ hm hi (iotaOpen_of_indep _ hindep)

end Metalean.StructSemantics
