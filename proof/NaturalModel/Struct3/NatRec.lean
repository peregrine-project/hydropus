import NaturalModel.Struct3.NatI

/-!
# The canonical recursor of `Nat` declared first

The erasure of `Nat.rec m z s n` is `recHN ⌜z⌝ ⌜s⌝ ⌜n⌝` (`NatI.lean`). By induction on the tree of
the value of `n`, the λ□ fixpoint applied to the encoding of a tree realises the value of the
recursor at the tree: at `zero` the minor premise `z`; at `succ t` the minor `s` applied to the
child and to the induction hypothesis, by two applications of Kleene's `Π` realizers
(`comp_app_val`).
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_app substl_closed)

universe u

section Generic

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)}

/-- **Application of a realised `Π` value to a realised argument**, at the level of values. -/
theorem comp_app_val (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (hl : l₂.eval ν0 ≠ 0)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) {F x : M.Obj} {wf wa : LBTerm}
    (hrf : S.RelO (M.decode (den E M H ν0 Γ (.forallE t t') γ)) F wf) (hva : Val ρ wa)
    (hrx : S.RelO (M.decode (den E M H ν0 Γ t γ)) x wa) :
    CompR ρ (S.RelO (M.decode (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ x)))
      (M.app F x)) (.app wf wa) := by
  have hΓt := hΓ.snoc ⟨_, ht⟩
  obtain ⟨x', hx, hrx'⟩ := hrx
  rw [den_forallE_eq hE hΓt ht', M.decode_tyVal] at hrf
  obtain ⟨y, hy, hry⟩ := hrf
  have hk := (S.rel_pi _ _ hl y wf).1 hry
  have C := hk.2 x' wa hva hrx'
  refine compR_mono ρ (fun w hw => ?_) C
  have hy' : M.piElt _ _ _ (M.piEquiv _ _ y) = y := (M.piEquiv _ _).symm_apply_apply y
  rw [← hy, ← hx, ← hy', M.app_enc _ hl _ _ x', decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ x')]
  exact S.relO_enc.2 hw

end Generic

/-- Results transfer along forward evaluation, by determinism. -/
theorem compR_fwd {ρ : RParams} {R : LBTerm → Prop} {A B : LBTerm} (hf : ∀ r, Ev ρ B r → Ev ρ A r)
    (h : CompR ρ R B) : CompR ρ R A := by
  unfold CompR at h ⊢
  obtain ⟨w, hw⟩ := h.1
  refine ⟨⟨w, hf w hw⟩, fun r hr => ?_⟩
  have e : r = w := NaturalModel.SetModel.Real.Ev.det hr (hf w hw)
  rw [e]
  exact h.2 w hw

namespace NatI

open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive nSig)} {H : HeadSem ζ (MN hm hi)}
  (hE : EnvWF E) (HS : HeadSound E (MN hm hi) H ν0) (hn : (E.get η).block = nBlock)
  (hHi : ∀ us pv iv, H.ind η 0 us pv iv =
    Block.indVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi) 0 iv)
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi)
      s c fv rv)
  (hHr : ∀ us u pv mv mins iv maj, H.recr η 0 us u pv mv mins iv maj =
    recrVal (SmN hm hi) Sigs.nil Env.nil (HeadSem.trivial .nil (MN hm hi)) nSig nBlock 0 us u pv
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

theorem val_encN {us : Fin 0 → ℕ} {pv : Fin 0 → (MN hm hi).Obj} :
    ∀ {x : IdxSet (MN hm hi) nSig} (t : TreeN hm hi us pv x), Val ρN (encN hm hi t)
  | _, .sup x ⟨⟨0, hc⟩, fv, hfv⟩ ch => by
    erw [encN_zero hm hi _ _ rfl]; exact ⟨final_c0, rfl⟩
  | _, .sup x ⟨⟨1, hc⟩, fv, hfv⟩ ch => by
    obtain ⟨b⟩ := pos_nonempty hm hi (a := ⟨⟨1, hc⟩, fv, hfv⟩) rfl
    erw [encN_succ hm hi _ _ b]
    have ih := val_encN (ch b)
    exact ⟨final_c1 ih.1, by simp only [closedn, Bool.and_eq_true]; exact ⟨rfl, ih.2⟩⟩

/-- **The encoding of trees is injective.** -/
theorem encN_inj {us : Fin 0 → ℕ} {pv : Fin 0 → (MN hm hi).Obj} :
    ∀ {x : IdxSet (MN hm hi) nSig} (t t' : TreeN hm hi us pv x), encN hm hi t = encN hm hi t' → t = t'
  | _, .sup x ⟨⟨0, hc⟩, fv, hfv⟩ ch, .sup _ ⟨⟨0, hc'⟩, fv', hfv'⟩ ch', _ => by
    obtain rfl : fv = fv' := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
    obtain rfl : ch = ch' := funext fun b => (Fin.cast (by rfl) b.1 : Fin 0).elim0
    rfl
  | _, .sup x ⟨⟨0, hc⟩, fv, hfv⟩ ch, .sup _ ⟨⟨1, hc'⟩, fv', hfv'⟩ ch', h => by
    obtain ⟨b⟩ := pos_nonempty hm hi (a := ⟨⟨1, hc'⟩, fv', hfv'⟩) rfl
    erw [encN_zero hm hi _ _ rfl, encN_succ hm hi _ _ b] at h
    exact LBTerm.noConfusion h
  | _, .sup x ⟨⟨1, hc⟩, fv, hfv⟩ ch, .sup _ ⟨⟨0, hc'⟩, fv', hfv'⟩ ch', h => by
    obtain ⟨b⟩ := pos_nonempty hm hi (a := ⟨⟨1, hc⟩, fv, hfv⟩) rfl
    erw [encN_succ hm hi _ _ b, encN_zero hm hi _ _ rfl] at h
    exact LBTerm.noConfusion h
  | _, .sup x ⟨⟨1, hc⟩, fv, hfv⟩ ch, .sup _ ⟨⟨1, hc'⟩, fv', hfv'⟩ ch', h => by
    obtain rfl : fv = fv' := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
    obtain ⟨b⟩ := pos_nonempty hm hi (a := ⟨⟨1, hc⟩, fv, hfv⟩) rfl
    erw [encN_succ hm hi _ _ b, encN_succ hm hi _ _ b] at h
    have hcb : ch b = ch' b := encN_inj (ch b) (ch' b) (LBTerm.app.inj h).2
    have hss := pos_subsingleton hm hi (us := us) (pv := pv) (x := x) ⟨⟨1, hc⟩, fv, hfv⟩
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

include hHi in
theorem decode_indG {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MN hm hi).Obj}
    {ls : Fin 0 → Level 0} {ps : Fin 0 → Expr ζ 0 n} {is : Fin 0 → Expr ζ 0 n} :
    (MN hm hi).decode (den E (MN hm hi) H ν0 Γ (.ind η 0 ls ps is) γ) =
      ⟨1, (SmN hm hi).code (hs_all hm hi (fun i => (ls i).eval ν0)
        (fun p => den E (MN hm hi) H ν0 Γ (ps p) γ)
        ⟨0, fun i => den E (MN hm hi) H ν0 Γ (is i) γ⟩)⟩ := by
  rw [den_ind, hHi]
  unfold Block.indVal
  have hL : (nBlock (ζ := Sigs.nil)).level.eval (fun i => (ls i).eval ν0) = 0 + 1 := rfl
  simp only [hL]
  split
  · rw [(MN hm hi).decode_tyVal]
  · rename_i h; exact absurd (hs_all hm hi _ _ _) h

section Index

variable {us : Fin 0 → ℕ} {pv : Fin 0 → (MN hm hi).Obj}

theorem tree_real' {xi xi' : IdxSet (MN hm hi) nSig} (e : xi = xi')
    (hs : (SmN hm hi).Small 0 (TreeN hm hi us pv xi)) (hs' : (SmN hm hi).Small 0 (TreeN hm hi us pv xi'))
    (t : TreeN hm hi us pv xi) :
    (SN hm hi).RelO ⟨1, (SmN hm hi).code hs'⟩
      ((MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t)) (encN hm hi t) := by
  subst e
  exact tree_real hm hi hs t (val_encN hm hi t)

theorem encN_of_enc {xi xi' : IdxSet (MN hm hi) nSig} (e : xi = xi')
    (hs : (SmN hm hi).Small 0 (TreeN hm hi us pv xi)) (hs' : (SmN hm hi).Small 0 (TreeN hm hi us pv xi'))
    (t : TreeN hm hi us pv xi) (t' : TreeN hm hi us pv xi')
    (h : (MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t) =
      (MN hm hi).enc ⟨1, (SmN hm hi).code hs'⟩ (((SmN hm hi).codeEquiv hs').symm t')) :
    encN hm hi t = encN hm hi t' := by
  subst e
  have h1 := (MN hm hi).enc_inj _ h
  rw [((SmN hm hi).codeEquiv hs).symm.injective h1]

theorem enc_of_encN {xi xi' : IdxSet (MN hm hi) nSig} (e : xi = xi')
    (hs : (SmN hm hi).Small 0 (TreeN hm hi us pv xi)) (hs' : (SmN hm hi).Small 0 (TreeN hm hi us pv xi'))
    (t : TreeN hm hi us pv xi) (t' : TreeN hm hi us pv xi') (h : encN hm hi t = encN hm hi t') :
    (MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t) =
      (MN hm hi).enc ⟨1, (SmN hm hi).code hs'⟩ (((SmN hm hi).codeEquiv hs').symm t') := by
  subst e
  rw [encN_inj hm hi t t' h]

theorem encN_of_enc2 {us' : Fin 0 → ℕ} {pv' : Fin 0 → (MN hm hi).Obj}
    {xi xi' : IdxSet (MN hm hi) nSig} (hu : us = us') (hp : pv = pv') (e : xi = xi')
    (hs : (SmN hm hi).Small 0 (TreeN hm hi us pv xi)) (hs' : (SmN hm hi).Small 0 (TreeN hm hi us' pv' xi'))
    (t : TreeN hm hi us pv xi) (t' : TreeN hm hi us' pv' xi')
    (h : (MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t) =
      (MN hm hi).enc ⟨1, (SmN hm hi).code hs'⟩ (((SmN hm hi).codeEquiv hs').symm t')) :
    encN hm hi t = encN hm hi t' := by
  subst hu hp
  exact encN_of_enc hm hi e hs hs' t t' h

theorem enc_of_encN2 {us' : Fin 0 → ℕ} {pv' : Fin 0 → (MN hm hi).Obj}
    {xi xi' : IdxSet (MN hm hi) nSig} (hu : us = us') (hp : pv = pv') (e : xi = xi')
    (hs : (SmN hm hi).Small 0 (TreeN hm hi us pv xi)) (hs' : (SmN hm hi).Small 0 (TreeN hm hi us' pv' xi'))
    (t : TreeN hm hi us pv xi) (t' : TreeN hm hi us' pv' xi') (h : encN hm hi t = encN hm hi t') :
    (MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t) =
      (MN hm hi).enc ⟨1, (SmN hm hi).code hs'⟩ (((SmN hm hi).codeEquiv hs').symm t') := by
  subst hu hp
  exact enc_of_encN hm hi e hs hs' t t' h

end Index

section Claim

variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hl : l.eval ν0 ≠ 0) (hmt : E[Γ] ⊢ m : .forallE (mN η) (.sort l))
  {γ : Fin n → (MN hm hi).Obj} (hγ : CtxVal E (MN hm hi) H ν0 Γ γ)
  {minsv : (s : Fin 1) → Fin (nSig.nctors s) → (MN hm hi).Obj} {zv sv : LBTerm}
  (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
  (hZ : Val ρN zv ∧ (SN hm hi).RelO
    ((MN hm hi).decode (den E (MN hm hi) H ν0 Γ (.app m (mZ η)) γ)) (minsv 0 0) zv)
  (hS : Val ρN sv ∧ (SN hm hi).RelO ((MN hm hi).decode (den E (MN hm hi) H ν0 Γ
    (.forallE (mN η) (.forallE (ihN m) (codN η m))) γ)) (minsv 0 1) sv)
include hE HS hn hHi hHc hΓ hl hmt hγ hzc hsc hZ hS

/-- **The recursor along trees**: the unfolded λ□ fixpoint applied to the encoding of a tree
realises the value of the recursor at the tree, at the motive applied to the tree's value. -/
theorem rec_claim (us : Fin 0 → ℕ) (pv : Fin 0 → (MN hm hi).Obj) :
    ∀ {x : IdxSet (MN hm hi) nSig} (t : TreeN hm hi us pv x),
      CompR ρN ((SN hm hi).RelO ((MN hm hi).decode ((MN hm hi).app (den E (MN hm hi) H ν0 Γ m γ)
        (Block.treeVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi) x t)))
        (Block.recVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi)
          (l.eval ν0) minsv x t)) (.app (fnN zv sv) (encN hm hi t)) := by
  intro x t
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    match c, hc, fv, hfv, ch, ih with
    | 0, hc, fv, hfv, ch, ih =>
        obtain ⟨s, iv⟩ := x
        obtain rfl : s = 0 := Subsingleton.elim _ _
        have hev := ev_fnN_zero hzc hsc (sv := sv) hZ.1.1
        erw [Block.recVal_sup, encN_zero hm hi _ _ rfl]
        refine ⟨⟨zv, hev⟩, fun r hr => ?_⟩
        rw [Test.LBEval.deterministic hr hev]
        refine ⟨hZ.1, ?_⟩
        obtain ⟨xi, hs, t0, ht0, h0, -, hA⟩ := ctor_valueG hm hi hE HS hn hHc hΓ (c := 0) (ls := Fin.elim0)
          (ps := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0) (mZ_typed hn) hγ
        obtain ⟨rfl, rfl, rfl⟩ := args_eq hm hi us (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0)
          pv (fun p => den E (MN hm hi) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ)
          ⟨0, iv⟩ xi
        have e0 := encN_inj hm hi t0 _
          ((h0 rfl).trans (encN_zero hm hi ⟨⟨0, hc⟩, fv, hfv⟩ ch rfl).symm)
        have hZ2 := hZ.2
        unfold mZ at hZ2
        rw [den_app, ht0, e0, ← treeVal_eqN hm hi hs] at hZ2
        exact hZ2
    | 1, hc, fv, hfv, ch, ih =>
        obtain ⟨s, iv⟩ := x
        obtain rfl : s = 0 := Subsingleton.elim _ _
        obtain ⟨b⟩ := pos_nonempty hm hi (a := ⟨⟨1, hc⟩, fv, hfv⟩) rfl
        have ih := ih b
        have hvc := val_encN hm hi (ch b)
        erw [recVal_succN hm hi (l.eval ν0) minsv _ _ rfl b, encN_succ hm hi _ _ b]
        -- the child value is realised at `Nat`
        have hA0 := decode_indG hm hi hHi (E := E) (Γ := Γ) (γ := γ) (ls := Fin.elim0) (ps := Fin.elim0) (is := Fin.elim0)
        obtain ⟨e1, e2, e3⟩ := args_eq hm hi us (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0)
          pv (fun p => den E (MN hm hi) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ)
          (Block.src Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv ⟨0, iv⟩
            ⟨⟨1, hc⟩, fv, hfv⟩ b)
          ⟨0, fun i => den E (MN hm hi) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) i) γ⟩
        subst e1 e2
        have hrx : (SN hm hi).RelO ((MN hm hi).decode (den E (MN hm hi) H ν0 Γ (mN η) γ))
            (Block.treeVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock _ _ (SmN hm hi)
              _ (ch b)) (encN hm hi (ch b)) := by
          unfold mN; rw [hA0, treeVal_eqN hm hi (hs_all hm hi _ _ _)]
          exact tree_real' hm hi e3 _ _ (ch b)
        have hl2 : (Level.imax l l).eval ν0 ≠ 0 := by
          simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl
        have C1 := comp_app_val (S := SN hm hi) hE HS hΓ (mN_typed hn) (piN_typed hn hΓ hmt)
          hl2 hγ hS.2 hvc hrx
        have hA := compR_fwd (fun r hr => ev_fixN_app hzc hsc (.atom rfl) hvc.1.1 hr) ih
        refine compR_fwd (fun r hr => ev_fnN_succ hzc hsc hvc.1 hvc.2 hr) ?_
        refine compR_app ρN C1.1 hA.1 (fun wf wa hwf hwa => ?_)
        obtain ⟨-, hrf⟩ := C1.2 wf hwf
        obtain ⟨hva, hry⟩ := hA.2 wa hwa
        have hγ1 := (ctxVal_init (E := E) (M := MN hm hi) (H := H) (ν := ν0)).2
          ⟨hγ, (SN hm hi).relO_mem hrx⟩
        have hden1 : den E (MN hm hi) H ν0 (ΓN1 η Γ) (ihN m)
            (Fin.snoc (α := fun _ => (MN hm hi).Obj) γ (Block.treeVal Env.nil (MN hm hi)
              (HeadSem.trivial .nil (MN hm hi)) nBlock _ _ (SmN hm hi) _ (ch b))) =
            (MN hm hi).app (den E (MN hm hi) H ν0 Γ m γ) (Block.treeVal Env.nil (MN hm hi)
              (HeadSem.trivial .nil (MN hm hi)) nBlock _ _ (SmN hm hi) _ (ch b)) := by
          simp only [ihN, den_app, den_var, Fin.snoc_last]
          rw [den_wk hE hΓ ⟨_, mN_typed hn⟩ hmt]
        have C2 := comp_app_val (S := SN hm hi) hE HS (hΓ1 hn hΓ) (ihN_typed hn hΓ hmt)
          (codN_typed hn hΓ hmt) hl hγ1 hrf hva (by rw [hden1]; exact hry)
        refine compR_mono ρN (fun w hw => ?_) C2
        have hγ2 := (ctxVal_init (E := E) (M := MN hm hi) (H := H) (ν := ν0)).2
          ⟨hγ1, by rw [hden1]; exact (SN hm hi).relO_mem hry⟩
        obtain ⟨xi, hs, t2, ht2, -, hrec, -⟩ := ctor_valueG hm hi hE HS hn hHc (hΓ2 hn hΓ hmt) (c := 1)
          (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
          (recFds := fun _ => .var (Fin.castSucc (Fin.last n))) (ctorS2_typed hn hΓ hmt) hγ2
        obtain ⟨xi', hs', tc, hv, henc⟩ := hrec 0
        rw [den_var] at hv
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hv
        rw [treeVal_eqN hm hi (hs_all hm hi _ _ _)] at hv
        have hcc := encN_of_enc2 hm hi (funext fun i => i.elim0) (funext fun i => i.elim0)
          (args_eq hm hi Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 _ _).2.2 _ hs' (ch b) tc hv
        have htt : encN hm hi t2 = encN hm hi (IW.sup ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ ch) := by
          rw [henc, ← hcc]
          exact (encN_succ hm hi ⟨⟨1, hc⟩, fv, hfv⟩ ch b).symm
        have hden2 : den E (MN hm hi) H ν0 (ΓN2 η Γ m) (codN η m)
            (Fin.snoc (α := fun _ => (MN hm hi).Obj) (Fin.snoc (α := fun _ => (MN hm hi).Obj) γ
              (Block.treeVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock _ _
                (SmN hm hi) _ (ch b)))
              (Block.recVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock _ _
                (SmN hm hi) (l.eval ν0) minsv _ (ch b))) =
            (MN hm hi).app (den E (MN hm hi) H ν0 Γ m γ)
              (Block.treeVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock _ _
                (SmN hm hi) _ (IW.sup ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ ch)) := by
          simp only [codN, den_app]
          rw [den_wk hE (hΓ1 hn hΓ) ⟨_, ihN_typed hn hΓ hmt⟩ (hmt.wk (mN η)),
            den_wk hE hΓ ⟨_, mN_typed hn⟩ hmt, ht2]
          congr 1
          exact (enc_of_encN2 hm hi (funext fun i => i.elim0) (funext fun i => i.elim0)
            (args_eq hm hi Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 _ _).2.2 hs (hs_all hm hi _ _ _)
            t2 _ htt).trans
            (treeVal_eqN hm hi _ _).symm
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

include hE HS hn hHi hHc hHr hEpc hEpr in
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
    (ihmins : ∀ s c, Real E H (SN hm hi) Ep (canonPf E) Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c))
    (ihmaj : Real E H (SN hm hi) Ep (canonPf E) Γ maj' (.ind η s ls ps is)) :
    Real E H (SN hm hi) Ep (canonPf E) Γ (.recr η s ls l ps' ms' mins' is' maj')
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
  change Comp (SN hm hi) _ _ (substl σ (.app (.app (.app recHN (erS Ep (canonPf E) Γ (mins' 0 0)))
    (erS Ep (canonPf E) Γ (mins' 0 1))) (erS Ep (canonPf E) Γ maj')))
  rw [substl_app, substl_app, substl_app, substl_closed _ _ rfl]
  -- realizers of the minors and of the major premise
  obtain ⟨zv, hzv⟩ := (ihmins 0 0 γ σ hσ).1
  obtain ⟨hZv, hZr⟩ := (ihmins 0 0 γ σ hσ).2 zv hzv
  obtain ⟨sv, hsv⟩ := (ihmins 0 1 γ σ hσ).1
  obtain ⟨hSv, hSr⟩ := (ihmins 0 1 γ σ hσ).2 sv hsv
  obtain ⟨w, hw⟩ := (ihmaj γ σ hσ).1
  obtain ⟨-, hwr⟩ := (ihmaj γ σ hσ).2 w hw
  rw [(snd hE HS hΓ hmaj' hγ).1, decode_indG hm hi hHi] at hwr
  obtain ⟨y, hy, hry⟩ := hwr
  set t := ((SmN hm hi).codeEquiv (hs_all hm hi _ _ _)) y with ht
  have hyt : (MN hm hi).enc _ y =
      (MN hm hi).enc ⟨1, (SmN hm hi).code (hs_all hm hi _ _ _)⟩
        (((SmN hm hi).codeEquiv (hs_all hm hi _ _ _)).symm t) := by
    rw [ht, Equiv.symm_apply_apply]
  have hwt : w = encN hm hi t := by
    have h := real_tree hm hi (hs_all hm hi _ _ _) (hs_all hm hi _ _ _) t
      (w := w) (by rw [← hyt]; exact (SN hm hi).relO_enc.2 hry)
    exact h
  -- the motive
  have hmt : E[Γ] ⊢ ms 0 : .forallE (mN η) (.sort l) := by
    have h := hms 0; rw [motiveType_G hn] at h; exact h
  have hZ : Val ρN zv ∧ (SN hm hi).RelO ((MN hm hi).decode
      (den E (MN hm hi) H ν0 Γ (.app (ms 0) (mZ η)) γ))
      (den E (MN hm hi) H ν0 Γ (mins 0 0) γ) zv := by
    refine ⟨hZv, ?_⟩
    have h := hZr
    rw [caseFnType_zeroG hn, (snd hE HS hΓ (hmins' 0 0) hγ).1] at h
    exact h
  have hS : Val ρN sv ∧ (SN hm hi).RelO ((MN hm hi).decode
      (den E (MN hm hi) H ν0 Γ (.forallE (mN η) (.forallE (ihN (ms 0)) (codN η (ms 0)))) γ))
      (den E (MN hm hi) H ν0 Γ (mins 0 1) γ) sv := by
    refine ⟨hSv, ?_⟩
    have h := hSr
    rw [caseFnType_succG hn, (snd hE HS hΓ (hmins' 0 1) hγ).1] at h
    exact h
  have C := rec_claim hm hi hE HS hn hHi hHc hΓ hl hmt hγ
    (minsv := fun s c => den E (MN hm hi) H ν0 Γ (mins s c) γ) hZv.2 hSv.2 hZ hS _ _ t
  have C' := compR_fwd (fun r hr => ev_fixN_app hZv.2 hSv.2 (ev_head hZv.2 hSv.2 hzv hsv)
    (hwt ▸ hw) hr) C
  -- values and types
  have hv : den E (MN hm hi) H ν0 Γ (.recr η 0 Fin.elim0 l ps' ms' mins' is' maj') γ =
      Block.recVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock _ _ (SmN hm hi)
        (l.eval ν0) (fun s c => den E (MN hm hi) H ν0 Γ (mins s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, ← hy, hyt]
    exact recr_treeG hm hi hHr _ t
  have hT : (MN hm hi).decode (den E (MN hm hi) H ν0 Γ
      (Inductive.motiveResult (ms 0) Fin.elim0 maj) γ) =
      (MN hm hi).decode ((MN hm hi).app (den E (MN hm hi) H ν0 Γ (ms 0) γ)
        (Block.treeVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock _ _ (SmN hm hi)
          _ t)) := by
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app]
    rw [← hy, hyt, ← treeVal_eqN hm hi (hs_all hm hi _ _ _) t]
  unfold Comp
  rw [hv, hT]
  exact C'

theorem decode_indN {n : Nat} {Γ : Ctx ζN 0 0 n} {γ : Fin n → (MN hm hi).Obj}
    {ls : Fin 0 → Level 0} {ps : Fin 0 → Expr ζN 0 n} {is : Fin 0 → Expr ζN 0 n} :
    (MN hm hi).decode (den EN (MN hm hi) (HN hm hi) ν0 Γ (.ind ηN 0 ls ps is) γ) =
      ⟨1, (SmN hm hi).code (hs_all hm hi (fun i => (ls i).eval ν0)
        (fun p => den EN (MN hm hi) (HN hm hi) ν0 Γ (ps p) γ)
        ⟨0, fun i => den EN (MN hm hi) (HN hm hi) ν0 Γ (is i) γ⟩)⟩ :=
  decode_indG hm hi (fun _ _ _ => rfl)

/-- **The recursor of `Nat` in `EN` is realised by the canonical λ□ fixpoint.** -/
theorem real_recrN {n : Nat} {Γ : Ctx ζN 0 0 n} (hΓ : EN[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin nSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin nSig.nparams → Expr ζN 0 n} {ms : Fin nSig.nsorts → Expr ζN 0 n}
    {mins : (s : Fin nSig.nsorts) → Fin (nSig.nctors s) → Expr ζN 0 n}
    {is : Fin (nSig.nindices s) → Expr ζN 0 n} {maj : Expr ζN 0 n}
    (hms : ∀ s, EN[Γ] ⊢ ms s : (EN.get ηN).block.motiveType ηN ls ps l s)
    (hmaj : EN[Γ] ⊢ maj : .ind ηN s ls ps is)
    (hres : EN[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : EN[Γ] ⊢ .recr ηN s ls l ps' ms' mins' is' maj' ≡ .recr ηN s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, EN[Γ] ⊢ mins' s c ≡ mins s c : (EN.get ηN).block.caseFnType ηN ls ps ms s c)
    (hmaj' : EN[Γ] ⊢ maj' ≡ maj : .ind ηN s ls ps is)
    (ihmins : ∀ s c, Real EN (HN hm hi) (SN hm hi) EpN (canonPf EN) Γ (mins' s c)
      ((EN.get ηN).block.caseFnType ηN ls ps ms s c))
    (ihmaj : Real EN (HN hm hi) (SN hm hi) EpN (canonPf EN) Γ maj' (.ind ηN s ls ps is)) :
    Real EN (HN hm hi) (SN hm hi) EpN (canonPf EN) Γ (.recr ηN s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) :=
  real_recrG hm hi wfN (HSN hm hi) hnN (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hΓ hms hmaj hres hd' hmins' hmaj'
    ihmins ihmaj

end NatI

end NaturalModel.Struct3
