import NaturalModel.Struct3.NatK
import NaturalModel.Struct3.NatRec

/-!
# The canonical recursor of `Nat` at any position

The argument of `NatRec.lean` for `Nat` declared after any prefix `E₀` with head values `H₀`, in
the model of `NatK.lean` (relations chosen with the block, λ□ environment `lenvNB`). The trees of
`Nat` over the prefix are small (`hsA`; Metalean's `small_tree_of_wf` gives it from the validity
of the prefix). Main theorem: `real_recrG`.
-/

namespace NaturalModel.Struct3.NatK

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_app substl_closed)
open NaturalModel.Struct3.NatI (iidN recHN fixN defsN brsN csubst_cl subst_recHN)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

variable {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MNB hm hi))

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive nSig)} {H : HeadSem ζ (MNB hm hi)}
  (hE : EnvWF E) (HS : HeadSound E (MNB hm hi) H ν0) (hn : (E.get η).block = nBlock)
  (hHi : ∀ us pv iv, H.ind η 0 us pv iv =
    Block.indVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀) 0 iv)
  (hsA : ∀ us pv x, (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv x))
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀)
      s c fv rv)
  (hHr : ∀ us u pv mv mins iv maj, H.recr η 0 us u pv mv mins iv maj =
    recrVal (SKN hm hi E₀ H₀) ζ₀ E₀ H₀ nSig nBlock 0 us u pv
      mv mins iv maj)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor η s c args = mkApps (.construct iidN c List.nil) args)
  (hEpr : ∀ s ms m, Ep.recr η s ms m = mkApps recHN (ms ++ m :: List.nil))

include hn in
theorem caseFnType_zeroG {n : Nat} (ms : Fin 1 → Expr ζ 0 n) :
    (E.get η).block.caseFnType η Fin.elim0 Fin.elim0 ms 0 0 =
      .app (ms 0) (.ctor η 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) := by
  rw [hn]
  show (nBlock (ζ := ζ)).caseType η Fin.elim0 Fin.elim0 ms 0 0 = _
  simp only [Inductive.caseType, Inductive.motiveResult, Expr.apps_zero]
  congr 1
  congr 1 <;> funext i <;> exact i.elim0

include hn in
theorem caseFnType_succG {n : Nat} (ms : Fin 1 → Expr ζ 0 n) :
    (E.get η).block.caseFnType η Fin.elim0 Fin.elim0 ms 0 1 =
      .forallE (.ind η 0 Fin.elim0 Fin.elim0 Fin.elim0)
        (.forallE (.app (ms 0).wk (.var (Fin.last n)))
          (.app (ms 0).wk.wk (.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0
            (fun _ => .var (Fin.castSucc (Fin.last n)))))) := by
  rw [hn]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one]
  exact ⟨Fin.ext (by simp), Fin.ext (by simp)⟩

theorem val_encN {us : Fin 0 → ℕ} {pv : Fin 0 → (MNB hm hi).Obj} :
    ∀ {x : IdxSet (MNB hm hi) nSig} (t : TreeNK hm hi E₀ H₀ us pv x), Val ρNB (encNK hm hi E₀ H₀ t)
  | _, .sup x ⟨⟨0, hc⟩, fv, hfv⟩ ch => by
    erw [encN_zero hm hi E₀ H₀ _ _ rfl]; exact ⟨final_c0, rfl⟩
  | _, .sup x ⟨⟨1, hc⟩, fv, hfv⟩ ch => by
    obtain ⟨b⟩ := pos_nonempty hm hi E₀ H₀ (a := ⟨⟨1, hc⟩, fv, hfv⟩) rfl
    erw [encN_succ hm hi E₀ H₀ _ _ b]
    have ih := val_encN (ch b)
    exact ⟨final_c1 ih.1, by simp only [closedn, Bool.and_eq_true]; exact ⟨rfl, ih.2⟩⟩

/-- **The encoding of trees is injective.** -/
theorem encN_inj {us : Fin 0 → ℕ} {pv : Fin 0 → (MNB hm hi).Obj} :
    ∀ {x : IdxSet (MNB hm hi) nSig} (t t' : TreeNK hm hi E₀ H₀ us pv x), encNK hm hi E₀ H₀ t = encNK hm hi E₀ H₀ t' → t = t'
  | _, .sup x ⟨⟨0, hc⟩, fv, hfv⟩ ch, .sup _ ⟨⟨0, hc'⟩, fv', hfv'⟩ ch', _ => by
    obtain rfl : fv = fv' := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
    obtain rfl : ch = ch' := funext fun b => (Fin.cast (by rfl) b.1 : Fin 0).elim0
    rfl
  | _, .sup x ⟨⟨0, hc⟩, fv, hfv⟩ ch, .sup _ ⟨⟨1, hc'⟩, fv', hfv'⟩ ch', h => by
    obtain ⟨b⟩ := pos_nonempty hm hi E₀ H₀ (a := ⟨⟨1, hc'⟩, fv', hfv'⟩) rfl
    erw [encN_zero hm hi E₀ H₀ _ _ rfl, encN_succ hm hi E₀ H₀ _ _ b] at h
    exact LBTerm.noConfusion h
  | _, .sup x ⟨⟨1, hc⟩, fv, hfv⟩ ch, .sup _ ⟨⟨0, hc'⟩, fv', hfv'⟩ ch', h => by
    obtain ⟨b⟩ := pos_nonempty hm hi E₀ H₀ (a := ⟨⟨1, hc⟩, fv, hfv⟩) rfl
    erw [encN_succ hm hi E₀ H₀ _ _ b, encN_zero hm hi E₀ H₀ _ _ rfl] at h
    exact LBTerm.noConfusion h
  | _, .sup x ⟨⟨1, hc⟩, fv, hfv⟩ ch, .sup _ ⟨⟨1, hc'⟩, fv', hfv'⟩ ch', h => by
    obtain rfl : fv = fv' := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
    obtain ⟨b⟩ := pos_nonempty hm hi E₀ H₀ (a := ⟨⟨1, hc⟩, fv, hfv⟩) rfl
    erw [encN_succ hm hi E₀ H₀ _ _ b, encN_succ hm hi E₀ H₀ _ _ b] at h
    have hcb : ch b = ch' b := encN_inj (ch b) (ch' b) (LBTerm.app.inj h).2
    have hss := pos_subsingleton hm hi E₀ H₀ (us := us) (pv := pv) (x := x) ⟨⟨1, hc⟩, fv, hfv⟩
    obtain rfl : ch = ch' := funext fun b' => by rw [Subsingleton.elim b' b]; exact hcb
    rfl

/-! ## Typings under the binders of the minor of `succ` -/

section Typings

variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hmt : E[Γ] ⊢ m : .forallE (mN η) (.sort l))
include hn hΓ hmt

abbrev ΓN1 (η : Head ζ (.inductive nSig)) (Γ : Ctx ζ 0 0 n) : Ctx ζ 0 0 (n + 1) := Γ.snoc (mN η)
abbrev ihN (m : Expr ζ 0 n) : Expr ζ 0 (n + 1) := .app m.wk (.var (Fin.last n))
abbrev codN (η : Head ζ (.inductive nSig)) (m : Expr ζ 0 n) : Expr ζ 0 (n + 2) :=
  .app m.wk.wk (.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => .var (Fin.castSucc (Fin.last n))))

omit hmt in
theorem hΓ1 : E[ΓN1 η Γ] ⊢ ok := hΓ.snoc ⟨_, indN_typed hn⟩

omit hmt in
theorem var1_typed : E[ΓN1 η Γ] ⊢ (.var (Fin.last n) : Expr ζ 0 (n + 1)) : mN η := by
  refine EraseProof.Test.NV1.var_of_get (hΓ1 hn hΓ) (Fin.last n) ?_
  simp [Ctx.get, mN, Expr.wk, Expr.wkFrom]

theorem ihN_typed : E[ΓN1 η Γ] ⊢ ihN m : .sort l := by
  have hw := hmt.wk (mN η)
  have hw' : E[ΓN1 η Γ] ⊢ m.wk : .forallE (mN η) (.sort l) := by
    convert hw using 1; simp [mN, Expr.wk, Expr.wkFrom]
  have h := Defeq.appDF (l₂ := l.succ) (indN_typed hn) (Defeq.sortDF (l := l)) hw' (var1_typed hn hΓ)
    (by simpa [Expr.inst, Expr.subst] using (Defeq.sortDF (l := l) (Γ := ΓN1 η Γ) (E := E)))
  simpa [Expr.inst, Expr.subst] using h

abbrev ΓN2 (η : Head ζ (.inductive nSig)) (Γ : Ctx ζ 0 0 n) (m : Expr ζ 0 n) : Ctx ζ 0 0 (n + 2) :=
  (ΓN1 η Γ).snoc (ihN m)

theorem hΓ2 : E[ΓN2 η Γ m] ⊢ ok := (hΓ1 hn hΓ).snoc ⟨_, ihN_typed hn hΓ hmt⟩

theorem var2_typed :
    E[ΓN2 η Γ m] ⊢ (.var (Fin.castSucc (Fin.last n)) : Expr ζ 0 (n + 2)) : mN η := by
  refine EraseProof.Test.NV1.var_of_get (hΓ2 hn hΓ hmt) _ ?_
  simp [Ctx.get, mN, Expr.wk, Expr.wkFrom]

theorem ctorS2_typed : E[ΓN2 η Γ m] ⊢ (.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0
      (fun _ => .var (Fin.castSucc (Fin.last n))) : Expr ζ 0 (n + 2)) : mN η := by
  have h := mS_typed hn (var2_typed hn hΓ hmt)
  have e : (.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0
      (fun _ => .var (Fin.castSucc (Fin.last n))) : Expr ζ 0 (n + 2)) =
      mS η (.var (Fin.castSucc (Fin.last n))) := by
    unfold mS; congr 1; funext i; fin_cases i; rfl
  rw [e]; exact h

theorem codN_typed : E[ΓN2 η Γ m] ⊢ codN η m : .sort l := by
  have hw := (hmt.wk (mN η)).wk (ihN m)
  have hw' : E[ΓN2 η Γ m] ⊢ m.wk.wk : .forallE (mN η) (.sort l) := by
    convert hw using 1; simp [mN, Expr.wk, Expr.wkFrom]
  have hc : E[ΓN2 η Γ m] ⊢ (.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0
      (fun _ => .var (Fin.castSucc (Fin.last n))) : Expr ζ 0 (n + 2)) : mN η := by
    have h := mS_typed hn (var2_typed hn hΓ hmt)
    have e : (.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0
        (fun _ => .var (Fin.castSucc (Fin.last n))) : Expr ζ 0 (n + 2)) =
        mS η (.var (Fin.castSucc (Fin.last n))) := by
      unfold mS; congr 1; funext i; fin_cases i; rfl
    rw [e]; exact h
  have h := Defeq.appDF (l₂ := l.succ) (indN_typed hn) (Defeq.sortDF (l := l)) hw' hc
    (by simpa [Expr.inst, Expr.subst] using (Defeq.sortDF (l := l) (Γ := ΓN2 η Γ m) (E := E)))
  simpa [Expr.inst, Expr.subst] using h

theorem piN_typed : E[ΓN1 η Γ] ⊢ .forallE (ihN m) (codN η m) : .sort (.imax l l) :=
  .forallEDF (ihN_typed hn hΓ hmt) (codN_typed hn hΓ hmt) (codN_typed hn hΓ hmt)

end Typings

/-! ## The recursor realised along trees -/

include hHi hsA in
theorem decode_indG {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MNB hm hi).Obj}
    {ls : Fin 0 → Level 0} {ps : Fin 0 → Expr ζ 0 n} {is : Fin 0 → Expr ζ 0 n} :
    (MNB hm hi).decode (den E (MNB hm hi) H ν0 Γ (.ind η 0 ls ps is) γ) =
      ⟨1, (SKN hm hi E₀ H₀).code (hsA (fun i => (ls i).eval ν0)
        (fun p => den E (MNB hm hi) H ν0 Γ (ps p) γ)
        ⟨0, fun i => den E (MNB hm hi) H ν0 Γ (is i) γ⟩)⟩ := by
  rw [den_ind, hHi]
  unfold Block.indVal
  have hL : (nBlock (ζ := ζ₀)).level.eval (fun i => (ls i).eval ν0) = 0 + 1 := rfl
  simp only [hL]
  split
  · rw [(MNB hm hi).decode_tyVal]
  · rename_i h; exact absurd (hsA _ _ _) h

section Index

variable {us : Fin 0 → ℕ} {pv : Fin 0 → (MNB hm hi).Obj}

theorem tree_real' {xi xi' : IdxSet (MNB hm hi) nSig} (e : xi = xi')
    (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi)) (hs' : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi'))
    (t : TreeNK hm hi E₀ H₀ us pv xi) :
    (SNB hm hi).RelO ⟨1, (SKN hm hi E₀ H₀).code hs'⟩
      ((MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs⟩ (((SKN hm hi E₀ H₀).codeEquiv hs).symm t)) (encNK hm hi E₀ H₀ t) := by
  subst e
  exact tree_real hm hi E₀ H₀ hs t (val_encN hm hi E₀ H₀ t)

theorem encN_of_enc {xi xi' : IdxSet (MNB hm hi) nSig} (e : xi = xi')
    (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi)) (hs' : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi'))
    (t : TreeNK hm hi E₀ H₀ us pv xi) (t' : TreeNK hm hi E₀ H₀ us pv xi')
    (h : (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs⟩ (((SKN hm hi E₀ H₀).codeEquiv hs).symm t) =
      (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs'⟩ (((SKN hm hi E₀ H₀).codeEquiv hs').symm t')) :
    encNK hm hi E₀ H₀ t = encNK hm hi E₀ H₀ t' := by
  subst e
  have h1 := (MNB hm hi).enc_inj _ h
  rw [((SKN hm hi E₀ H₀).codeEquiv hs).symm.injective h1]

theorem enc_of_encN {xi xi' : IdxSet (MNB hm hi) nSig} (e : xi = xi')
    (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi)) (hs' : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi'))
    (t : TreeNK hm hi E₀ H₀ us pv xi) (t' : TreeNK hm hi E₀ H₀ us pv xi') (h : encNK hm hi E₀ H₀ t = encNK hm hi E₀ H₀ t') :
    (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs⟩ (((SKN hm hi E₀ H₀).codeEquiv hs).symm t) =
      (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs'⟩ (((SKN hm hi E₀ H₀).codeEquiv hs').symm t') := by
  subst e
  rw [encN_inj hm hi E₀ H₀ t t' h]

theorem encN_of_enc2 {us' : Fin 0 → ℕ} {pv' : Fin 0 → (MNB hm hi).Obj}
    {xi xi' : IdxSet (MNB hm hi) nSig} (hu : us = us') (hp : pv = pv') (e : xi = xi')
    (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi)) (hs' : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us' pv' xi'))
    (t : TreeNK hm hi E₀ H₀ us pv xi) (t' : TreeNK hm hi E₀ H₀ us' pv' xi')
    (h : (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs⟩ (((SKN hm hi E₀ H₀).codeEquiv hs).symm t) =
      (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs'⟩ (((SKN hm hi E₀ H₀).codeEquiv hs').symm t')) :
    encNK hm hi E₀ H₀ t = encNK hm hi E₀ H₀ t' := by
  subst hu hp
  exact encN_of_enc hm hi E₀ H₀ e hs hs' t t' h

theorem enc_of_encN2 {us' : Fin 0 → ℕ} {pv' : Fin 0 → (MNB hm hi).Obj}
    {xi xi' : IdxSet (MNB hm hi) nSig} (hu : us = us') (hp : pv = pv') (e : xi = xi')
    (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi)) (hs' : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us' pv' xi'))
    (t : TreeNK hm hi E₀ H₀ us pv xi) (t' : TreeNK hm hi E₀ H₀ us' pv' xi') (h : encNK hm hi E₀ H₀ t = encNK hm hi E₀ H₀ t') :
    (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs⟩ (((SKN hm hi E₀ H₀).codeEquiv hs).symm t) =
      (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs'⟩ (((SKN hm hi E₀ H₀).codeEquiv hs').symm t') := by
  subst hu hp
  exact enc_of_encN hm hi E₀ H₀ e hs hs' t t' h

end Index

section Claim

variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hl : l.eval ν0 ≠ 0) (hmt : E[Γ] ⊢ m : .forallE (mN η) (.sort l))
  {γ : Fin n → (MNB hm hi).Obj} (hγ : CtxVal E (MNB hm hi) H ν0 Γ γ)
  {minsv : (s : Fin 1) → Fin (nSig.nctors s) → (MNB hm hi).Obj} {zv sv : LBTerm}
  (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
  (hZ : Val ρNB zv ∧ (SNB hm hi).RelO
    ((MNB hm hi).decode (den E (MNB hm hi) H ν0 Γ (.app m (mZ η)) γ)) (minsv 0 0) zv)
  (hS : Val ρNB sv ∧ (SNB hm hi).RelO ((MNB hm hi).decode (den E (MNB hm hi) H ν0 Γ
    (.forallE (mN η) (.forallE (ihN m) (codN η m))) γ)) (minsv 0 1) sv)
include hE HS hn hHi hsA hHc hΓ hl hmt hγ hzc hsc hZ hS

/-- **The recursor along trees**: the unfolded λ□ fixpoint applied to the encoding of a tree
realises the value of the recursor at the tree, at the motive applied to the tree's value. -/
theorem rec_claim (us : Fin 0 → ℕ) (pv : Fin 0 → (MNB hm hi).Obj) :
    ∀ {x : IdxSet (MNB hm hi) nSig} (t : TreeNK hm hi E₀ H₀ us pv x),
      CompR ρNB ((SNB hm hi).RelO ((MNB hm hi).decode ((MNB hm hi).app (den E (MNB hm hi) H ν0 Γ m γ)
        (Block.treeVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀) x t)))
        (Block.recVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀)
          (l.eval ν0) minsv x t)) (.app (fnN zv sv) (encNK hm hi E₀ H₀ t)) := by
  intro x t
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    match c, hc, fv, hfv, ch, ih with
    | 0, hc, fv, hfv, ch, ih =>
        obtain ⟨s, iv⟩ := x
        obtain rfl : s = 0 := Subsingleton.elim _ _
        have hev := ev_fnN_zero hzc hsc (sv := sv) hZ.1.1
        erw [Block.recVal_sup, encN_zero hm hi E₀ H₀ _ _ rfl]
        refine ⟨⟨zv, hev⟩, fun r hr => ?_⟩
        rw [Test.LBEval.deterministic hr hev]
        refine ⟨hZ.1, ?_⟩
        obtain ⟨xi, hs, t0, ht0, h0, -, hA⟩ := ctor_valueG hm hi E₀ H₀ hE HS hn hHc hΓ (c := 0) (ls := Fin.elim0)
          (ps := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0) (mZ_typed hn) hγ
        obtain ⟨rfl, rfl, rfl⟩ := argsUN hm hi E₀ H₀ us (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0)
          pv (fun p => den E (MNB hm hi) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ)
          ⟨0, iv⟩ xi
        have e0 := encN_inj hm hi E₀ H₀ t0 _
          ((h0 rfl).trans (encN_zero hm hi E₀ H₀ ⟨⟨0, hc⟩, fv, hfv⟩ ch rfl).symm)
        have hZ2 := hZ.2
        unfold mZ at hZ2
        rw [den_app, ht0, e0, ← treeVal_eqN hm hi E₀ H₀ hs] at hZ2
        exact hZ2
    | 1, hc, fv, hfv, ch, ih =>
        obtain ⟨s, iv⟩ := x
        obtain rfl : s = 0 := Subsingleton.elim _ _
        obtain ⟨b⟩ := pos_nonempty hm hi E₀ H₀ (a := ⟨⟨1, hc⟩, fv, hfv⟩) rfl
        have ih := ih b
        have hvc := val_encN hm hi E₀ H₀ (ch b)
        erw [recVal_succN hm hi E₀ H₀ (l.eval ν0) minsv _ _ rfl b, encN_succ hm hi E₀ H₀ _ _ b]
        -- the child value is realised at `Nat`
        have hA0 := decode_indG hm hi E₀ H₀ hHi hsA (E := E) (Γ := Γ) (γ := γ) (ls := Fin.elim0) (ps := Fin.elim0) (is := Fin.elim0)
        obtain ⟨e1, e2, e3⟩ := argsUN hm hi E₀ H₀ us (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0)
          pv (fun p => den E (MNB hm hi) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ)
          (Block.src E₀ (MNB hm hi) H₀ nBlock us pv ⟨0, iv⟩
            ⟨⟨1, hc⟩, fv, hfv⟩ b)
          ⟨0, fun i => den E (MNB hm hi) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) i) γ⟩
        subst e1 e2
        have hrx : (SNB hm hi).RelO ((MNB hm hi).decode (den E (MNB hm hi) H ν0 Γ (mN η) γ))
            (Block.treeVal E₀ (MNB hm hi) H₀ nBlock _ _ (SKN hm hi E₀ H₀)
              _ (ch b)) (encNK hm hi E₀ H₀ (ch b)) := by
          unfold mN; rw [hA0, treeVal_eqN hm hi E₀ H₀ (hsA _ _ _)]
          exact tree_real' hm hi E₀ H₀ e3 _ _ (ch b)
        have hl2 : (Level.imax l l).eval ν0 ≠ 0 := by
          simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl
        have C1 := comp_app_val (S := SNB hm hi) hE HS hΓ (mN_typed hn) (piN_typed hn hΓ hmt)
          hl2 hγ hS.2 hvc hrx
        have hA := compR_fwd (fun r hr => ev_fixN_app hzc hsc (.atom rfl) hvc.1.1 hr) ih
        refine compR_fwd (fun r hr => ev_fnN_succ hzc hsc hvc.1 hvc.2 hr) ?_
        refine compR_app ρNB C1.1 hA.1 (fun wf wa hwf hwa => ?_)
        obtain ⟨-, hrf⟩ := C1.2 wf hwf
        obtain ⟨hva, hry⟩ := hA.2 wa hwa
        have hγ1 := (ctxVal_init (E := E) (M := MNB hm hi) (H := H) (ν := ν0)).2
          ⟨hγ, (SNB hm hi).relO_mem hrx⟩
        have hden1 : den E (MNB hm hi) H ν0 (ΓN1 η Γ) (ihN m)
            (Fin.snoc (α := fun _ => (MNB hm hi).Obj) γ (Block.treeVal E₀ (MNB hm hi) H₀ nBlock _ _ (SKN hm hi E₀ H₀) _ (ch b))) =
            (MNB hm hi).app (den E (MNB hm hi) H ν0 Γ m γ) (Block.treeVal E₀ (MNB hm hi) H₀ nBlock _ _ (SKN hm hi E₀ H₀) _ (ch b)) := by
          simp only [ihN, den_app, den_var, Fin.snoc_last]
          rw [den_wk hE hΓ ⟨_, mN_typed hn⟩ hmt]
        have C2 := comp_app_val (S := SNB hm hi) hE HS (hΓ1 hn hΓ) (ihN_typed hn hΓ hmt)
          (codN_typed hn hΓ hmt) hl hγ1 hrf hva (by rw [hden1]; exact hry)
        refine compR_mono ρNB (fun w hw => ?_) C2
        have hγ2 := (ctxVal_init (E := E) (M := MNB hm hi) (H := H) (ν := ν0)).2
          ⟨hγ1, by rw [hden1]; exact (SNB hm hi).relO_mem hry⟩
        obtain ⟨xi, hs, t2, ht2, -, hrec, -⟩ := ctor_valueG hm hi E₀ H₀ hE HS hn hHc (hΓ2 hn hΓ hmt) (c := 1)
          (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
          (recFds := fun _ => .var (Fin.castSucc (Fin.last n))) (ctorS2_typed hn hΓ hmt) hγ2
        obtain ⟨xi', hs', tc, hv, henc⟩ := hrec 0
        rw [den_var] at hv
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hv
        rw [treeVal_eqN hm hi E₀ H₀ (hsA _ _ _)] at hv
        have hcc := encN_of_enc2 hm hi E₀ H₀ (funext fun i => i.elim0) (funext fun i => i.elim0)
          (argsUN hm hi E₀ H₀ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 _ _).2.2 _ hs' (ch b) tc hv
        have htt : encNK hm hi E₀ H₀ t2 = encNK hm hi E₀ H₀ (IW.sup ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ ch) := by
          rw [henc, ← hcc]
          exact (encN_succ hm hi E₀ H₀ ⟨⟨1, hc⟩, fv, hfv⟩ ch b).symm
        have hden2 : den E (MNB hm hi) H ν0 (ΓN2 η Γ m) (codN η m)
            (Fin.snoc (α := fun _ => (MNB hm hi).Obj) (Fin.snoc (α := fun _ => (MNB hm hi).Obj) γ
              (Block.treeVal E₀ (MNB hm hi) H₀ nBlock _ _
                (SKN hm hi E₀ H₀) _ (ch b)))
              (Block.recVal E₀ (MNB hm hi) H₀ nBlock _ _
                (SKN hm hi E₀ H₀) (l.eval ν0) minsv _ (ch b))) =
            (MNB hm hi).app (den E (MNB hm hi) H ν0 Γ m γ)
              (Block.treeVal E₀ (MNB hm hi) H₀ nBlock _ _
                (SKN hm hi E₀ H₀) _ (IW.sup ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ ch)) := by
          simp only [codN, den_app]
          rw [den_wk hE (hΓ1 hn hΓ) ⟨_, ihN_typed hn hΓ hmt⟩ (hmt.wk (mN η)),
            den_wk hE hΓ ⟨_, mN_typed hn⟩ hmt, ht2]
          congr 1
          exact (enc_of_encN2 hm hi E₀ H₀ (funext fun i => i.elim0) (funext fun i => i.elim0)
            (argsUN hm hi E₀ H₀ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 _ _).2.2 hs (hsA _ _ _)
            t2 _ htt).trans
            (treeVal_eqN hm hi E₀ H₀ _ _).symm
        rw [hden2] at hw
        exact hw

end Claim

/-! ## The recursor node -/

include hn in
theorem motiveType_G {n : Nat} {l : Level 0} :
    (E.get η).block.motiveType η Fin.elim0 (Fin.elim0 : Fin 0 → Expr ζ 0 n) l 0 =
      .forallE (.ind η 0 Fin.elim0 Fin.elim0 Fin.elim0) (.sort l) := by
  rw [hn]
  simp! [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele]

include hE HS hn hHi hsA hHc hHr hEpc hEpr in
/-- **The recursor of `Nat` is realised by the canonical λ□ fixpoint.** The node may have
arguments convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrG {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin nSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin nSig.nparams → Expr ζ 0 n} {ms : Fin nSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin nSig.nsorts) → Fin (nSig.nctors s) → Expr ζ 0 n}
    {is : Fin (nSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' ≡ .recr η s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind η s ls ps is)
    (ihmins : ∀ s c, Real E H (SNB hm hi) Ep (canonPf E) Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c))
    (ihmaj : Real E H (SNB hm hi) Ep (canonPf E) Γ maj' (.ind η s ls ps is)) :
    Real E H (SNB hm hi) Ep (canonPf E) Γ (.recr η s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl
  have hp : canonPf E Γ (.recr η s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : ps = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : is = Fin.elim0 := funext fun i => i.elim0
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      erS Ep (canonPf E) Γ (mins' 0 0) :: erS Ep (canonPf E) Γ (mins' 0 1) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL, hEpr]
  change Comp (SNB hm hi) _ _ (substl σ (.app (.app (.app recHN (erS Ep (canonPf E) Γ (mins' 0 0)))
    (erS Ep (canonPf E) Γ (mins' 0 1))) (erS Ep (canonPf E) Γ maj')))
  rw [substl_app, substl_app, substl_app, substl_closed _ _ rfl]
  -- realizers of the minors and of the major premise
  obtain ⟨zv, hzv⟩ := (ihmins 0 0 γ σ hσ).1
  obtain ⟨hZv, hZr⟩ := (ihmins 0 0 γ σ hσ).2 zv hzv
  obtain ⟨sv, hsv⟩ := (ihmins 0 1 γ σ hσ).1
  obtain ⟨hSv, hSr⟩ := (ihmins 0 1 γ σ hσ).2 sv hsv
  obtain ⟨w, hw⟩ := (ihmaj γ σ hσ).1
  obtain ⟨-, hwr⟩ := (ihmaj γ σ hσ).2 w hw
  rw [(snd hE HS hΓ hmaj' hγ).1, decode_indG hm hi E₀ H₀ hHi hsA] at hwr
  obtain ⟨y, hy, hry⟩ := hwr
  set t := ((SKN hm hi E₀ H₀).codeEquiv (hsA _ _ _)) y with ht
  have hyt : (MNB hm hi).enc _ y =
      (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code (hsA _ _ _)⟩
        (((SKN hm hi E₀ H₀).codeEquiv (hsA _ _ _)).symm t) := by
    rw [ht, Equiv.symm_apply_apply]
  have hwt : w = encNK hm hi E₀ H₀ t := by
    have h := real_tree hm hi E₀ H₀ (hsA _ _ _) (hsA _ _ _) t
      (w := w) (by rw [← hyt]; exact (SNB hm hi).relO_enc.2 hry)
    exact h
  -- the motive
  have hmt : E[Γ] ⊢ ms 0 : .forallE (mN η) (.sort l) := by
    have h := hms 0; rw [motiveType_G hn] at h; exact h
  have hZ : Val ρNB zv ∧ (SNB hm hi).RelO ((MNB hm hi).decode
      (den E (MNB hm hi) H ν0 Γ (.app (ms 0) (mZ η)) γ))
      (den E (MNB hm hi) H ν0 Γ (mins 0 0) γ) zv := by
    refine ⟨hZv, ?_⟩
    have h := hZr
    rw [caseFnType_zeroG hn, (snd hE HS hΓ (hmins' 0 0) hγ).1] at h
    exact h
  have hS : Val ρNB sv ∧ (SNB hm hi).RelO ((MNB hm hi).decode
      (den E (MNB hm hi) H ν0 Γ (.forallE (mN η) (.forallE (ihN (ms 0)) (codN η (ms 0)))) γ))
      (den E (MNB hm hi) H ν0 Γ (mins 0 1) γ) sv := by
    refine ⟨hSv, ?_⟩
    have h := hSr
    rw [caseFnType_succG hn, (snd hE HS hΓ (hmins' 0 1) hγ).1] at h
    exact h
  have C := rec_claim hm hi E₀ H₀ hE HS hn hHi hsA hHc hΓ hl hmt hγ
    (minsv := fun s c => den E (MNB hm hi) H ν0 Γ (mins s c) γ) hZv.2 hSv.2 hZ hS _ _ t
  have C' := compR_fwd (fun r hr => ev_fixN_app hZv.2 hSv.2 (ev_head hZv.2 hSv.2 hzv hsv)
    (hwt ▸ hw) hr) C
  -- values and types
  have hv : den E (MNB hm hi) H ν0 Γ (.recr η 0 Fin.elim0 l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MNB hm hi) H₀ nBlock _ _ (SKN hm hi E₀ H₀)
        (l.eval ν0) (fun s c => den E (MNB hm hi) H ν0 Γ (mins s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, ← hy, hyt]
    exact recr_treeG hm hi E₀ H₀ hHr _ t
  have hT : (MNB hm hi).decode (den E (MNB hm hi) H ν0 Γ
      (Inductive.motiveResult (ms 0) Fin.elim0 maj) γ) =
      (MNB hm hi).decode ((MNB hm hi).app (den E (MNB hm hi) H ν0 Γ (ms 0) γ)
        (Block.treeVal E₀ (MNB hm hi) H₀ nBlock _ _ (SKN hm hi E₀ H₀)
          _ t)) := by
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app]
    rw [← hy, hyt, ← treeVal_eqN hm hi E₀ H₀ (hsA _ _ _) t]
  unfold Comp
  rw [hv, hT]
  exact C'

end NaturalModel.Struct3.NatK
