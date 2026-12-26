module

public import MetaleanExt.StructSemantics.IndIotaRule

/-!
# The value of the recursor does not depend on the tree (subsingletons of level `0`)

`recIndep S : RecIndep S`. For a subsingleton block of level `0` all trees of an index have the
same constructor and the same field values: a field of level `0` has a proof as value, a field that
is a target index is determined by the index. The recursive fields are proofs, and the induction
hypotheses agree by induction.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

namespace Block

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ι : IndSig}
  {I : Inductive ζ ι} {us : Fin ι.nlevels → Nat}

/-- A field of level `0` has a proof as value. -/
theorem field_none (hE : EnvWF E) (hI : InductiveWF E I) (HS : HeadSound E M H us)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} :
    ∀ (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields) (δ : Fin (ι.nparams + count) → M.Obj),
      CtxVal E M H us (I.params ++ (I.ctors s c).ordinaryTeleAux count hcount) δ →
      ∀ f : Fin count, ((I.ctors s c).ordinary (f.castLE hcount)).level.eval us = 0 →
        δ (Fin.natAdd ι.nparams f) = none
  | 0, _, _, _, f, _ => f.elim0
  | count + 1, hcount, δ, hδ, f, hf => by
    have hpar : E[I.params] ⊢ ok := by
      simpa using TeleWF.appendCtxWF (Γ := .nil) hI.params .nil
    rw [← Fin.snoc_init_self δ] at hδ
    obtain ⟨hinit, hlast⟩ := ctxVal_init.1 hδ
    cases f using Fin.lastCases with
    | last =>
      have hctx : E[I.params ++ (I.ctors s c).ordinaryTeleAux count (by omega)] ⊢ ok :=
        TeleWF.appendCtxWF ((hI.ctors s c).ordinaryTeleAux count (by omega)) hpar
      have hty := ((hI.ctors s c).ordinary ⟨count, by omega⟩).typeExact
      have hs := (soundness_env M H us hE HS hty hctx (Fin.init δ) hinit).2
      rw [den_sort] at hs
      obtain ⟨cc, hcc⟩ := mem_sortVal_iff.1 hs
      change M.Mem (δ (Fin.last _)) (M.decode (den E M H us _ ((I.ctors s c).ordinary
        ⟨count, by omega⟩).type (Fin.init δ))) at hlast
      have hcc' : den E M H us (I.params ++ (I.ctors s c).ordinaryTeleAux count (by omega))
          ((I.ctors s c).ordinary ⟨count, by omega⟩).type (Fin.init δ) =
          M.tyVal ⟨((I.ctors s c).ordinary ⟨count, by omega⟩).level.eval us, cc⟩ := hcc
      have hm : M.Mem (δ (Fin.last _)) ⟨((I.ctors s c).ordinary ⟨count, by omega⟩).level.eval us, cc⟩ := by
        rw [← M.decode_tyVal ⟨_, cc⟩, ← hcc']
        exact hlast
      exact M.mem_of_zero hf hm
    | cast j =>
      have h := field_none hE hI HS count (by omega) (Fin.init δ) hinit j hf
      exact h

theorem lamLv_zero_none {ℓ : Nat} {ν : Param ℓ → Nat} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) :
    ∀ {u : Nat} (γ : Fin n → M.Obj) {B : (Fin k → M.Obj) → M.Obj}, u = 0 → (∀ tv, B tv = none) →
      lamLv E M H ν Γ Δ u γ B = none := by
  induction Δ using Tele.addInduction with
  | nil => intro u γ B _ hB; exact hB _
  | snoc k Δ A ih =>
    intro u γ B hu _
    rw [lamLv_snoc]
    exact ih γ (by subst hu; simp [Nat.imax]) fun tv => by subst hu; exact M.lam_zero _ _

/-- **The value of the recursor does not depend on the tree** for subsingleton blocks of level
`0`. -/
theorem recVal_indep (hE : EnvWF E) (hI : InductiveWF E I) (HS : HeadSound E M H us)
    (hsub : I.Subsingleton) (hL : I.level.eval us = 0) {pv : Fin ι.nparams → M.Obj}
    {S : SmallModel M} {u : Nat} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → M.Obj}
    (x : IdxSet M ι) (t t' : Tree E M H I us pv x) :
    recVal E M H I us pv S u mins x t = recVal E M H I us pv S u mins x t' := by
  induction t with
  | sup x a ch ih =>
    cases t' with
    | sup _ a' ch' =>
      obtain ⟨c, fv, hF, htgt⟩ := a
      obtain ⟨c', fv', hF', htgt'⟩ := a'
      have hc : c = c' := hsub.unique _ c c'
      subst hc
      have hfv : fv = fv' := by
        funext f
        have hl : ((I.ctors x.1 c).ordinary (f.castLE le_rfl)).level.eval us = 0 := by
          have := hsub.ordinary x.1 c (f.castLE le_rfl) us
          omega
        have h1 := field_none hE hI HS _ le_rfl _ hF f hl
        have h2 := field_none hE hI HS _ le_rfl _ hF' f hl
        rw [Fin.append_right] at h1 h2
        rw [h1, h2]
      subst hfv
      refine congrArg₂ (fun a b => appChain (mins x.1 c) (Fin.append (Fin.append fv a) b)) ?_ ?_
      · funext f
        unfold recFieldVals
        rw [lamLv_zero_none _ _ hL fun tv => ?_, lamLv_zero_none _ _ hL fun tv => ?_]
        · split
          · unfold treeVal; simp only [hL]
          · rfl
        · split
          · unfold treeVal; simp only [hL]
          · rfl
      · funext f
        unfold ihVals
        refine lamLv_congr _ _ hF fun tv htv => ?_
        rw [dif_pos htv, dif_pos htv]
        exact ih _ _

end Block

/-- **`RecIndep` holds.** -/
theorem recIndep {M : StructModel.{w}} (S : SmallModel M) : RecIndep S :=
  fun hE hI HS hsub hL x t t' => Block.recVal_indep hE hI HS hsub hL x t t'

/-- **Consistency** (the statement of `Metalean.consistency`) from a strictly increasing sequence of
inaccessibles. -/
theorem consistency_of_inaccessibles_struct (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) : Con :=
  consistency_of_inaccessibles_indep κ hm hi (recIndep _)

end Metalean.StructSemantics
