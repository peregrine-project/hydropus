import NaturalModel.Struct3.SK.IdxB

open Metalean.OldSet

/-!
# The indexed family `IB` in the assembly tower with codes per block and arguments

For `IB` declared after a prefix `E₀` (with head values `H₀`) that holds `B` at `ηB₀`, in the model
`asmSmallKK W` with a relation family `W` that realises the trees of `IB` by the λ□ constructor
value `construct iidI 0 []` (`hWI`): the codes of `IB b` at the two values of `b` are different
codes (codes are chosen per index), and the relation is that of the block at the index.

* `ctorVal_specI`, `relI`: constructor values and the relation of their codes;
* `real_ctorI`: `IB.mk` is realised by `construct iidI 0 []`;
* `ib_val`: a member of `⟦IB b⟧` is the value of `IB.mk`, `⟦b⟧ = ⟦B.t⟧`, and the recursor's value at
  it is the minor premise;
* `real_recrI`: `IB.rec m b t` is realised by the case analysis `case t [m]`.
-/

namespace NaturalModel.Struct3.SK.IB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (ty_eq_of_enc brs0)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

/-! ## λ□ -/

def iidI : InductiveId := ⟨mutualBlockKername [`IB], 0⟩

def bodyI : OneInductiveBody :=
  { name := toString `IB, propositional := false, ctors := [⟨toString `IB.mk, 0⟩], projs := [] }

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (ρ : RParams)

/-- The small types: codes per block and arguments with the relation family `W`. -/
noncomputable abbrev SKI (W : TreeRelK (MR hm hi ρ) LBTerm) : SmallModelK (MR hm hi ρ) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ) W

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρ) LBTerm}

theorem level_ib (us : Fin 0 → ℕ) : (ibBlock (ζ := ζ₀) ηB₀).level.eval us = 0 + 1 := rfl

/-- A constructor value of `IB` that is not `none` is the code of a tree. -/
theorem ctorVal_specI (us : Fin 0 → ℕ) (pv : Fin 0 → (MR hm hi ρ).Obj)
    (fv : Fin 0 → (MR hm hi ρ).Obj) (rv : Fin 0 → (MR hm hi ρ).Obj)
    (h : Block.ctorVal E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv (SKI hm hi ρ W) 0 0 fv rv ≠ none) :
    ∃ (xi : IdxSet (MR hm hi ρ) ibSig)
      (hs : (SKI hm hi ρ W).Small 0 (Block.Tree E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv xi))
      (t : Block.Tree E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv xi),
      Block.ctorVal E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv (SKI hm hi ρ W) 0 0 fv rv =
        (MR hm hi ρ).enc ⟨1, (SKI hm hi ρ W).codeK hs⟩ (((SKI hm hi ρ W).codeKEquiv hs).symm t) := by
  unfold Block.ctorVal at h ⊢
  rw [level_ib] at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨_, h1 _, _, rfl⟩
  all_goals exact absurd rfl h

variable (hWI : ∀ us pv xi t v, W E₀ H₀ (ibBlock ηB₀) us pv xi t v ↔
  (Val ρ v ∧ v = .construct iidI 0 List.nil))
include hWI

theorem relI {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj} {xi : IdxSet (MR hm hi ρ) ibSig}
    (hs : (SKI hm hi ρ W).Small 0 (Block.Tree E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv xi))
    (x : (MR hm hi ρ).El ((SKI hm hi ρ W).codeK hs)) (v : LBTerm) :
    (SR hm hi ρ).Rel ((SKI hm hi ρ W).codeK hs) x v ↔ (Val ρ v ∧ v = .construct iidI 0 List.nil) :=
  (rel_codeKK hm hi _ _ W hs x v).trans (hWI _ _ _ _ _)

omit hWI

variable {ζ : Sigs} {E : Env ζ} {ηI : Head ζ (.inductive ibSig)} {H : HeadSem ζ (MR hm hi ρ)}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηI s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv (SKI hm hi ρ W) s c fv rv)
  {Ep : ErParams ζ}

include hE HS hHc hWI in
/-- **`IB.mk` is realised by `construct iidI 0 []`.** -/
theorem real_ctorI (hfin : Final ρ (.construct iidI 0 List.nil))
    (hEpc : ∀ s c : Nat, Ep.ctor ηI s c List.nil = .construct iidI c List.nil)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ls : Fin 0 → Level 0}
    {ps : Fin 0 → Expr ζ 0 n} {fds : Fin 0 → Expr ζ 0 n} {recFds : Fin 0 → Expr ζ 0 n}
    {T : Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor ηI 0 0 ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (.ctor ηI 0 0 ls ps fds recFds) T := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (.ctor ηI 0 0 ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 hl
  have her : erS Ep (canonPf E) Γ (.ctor ηI 0 0 ls ps fds recFds) =
      .construct iidI 0 List.nil := by
    rw [erS, boxIf_of_not hpf]; simp [hEpc]
  have hv : Val ρ (.construct iidI 0 List.nil) := ⟨hfin, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρ hv ?_
  have hdec := decode_of_typ hE HS hΓ hT hγ
  have e : den E (MR hm hi ρ) H ν0 Γ (.ctor ηI 0 0 ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKI hm hi ρ W) 0 0
        (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ T γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKI hm hi ρ W) 0 0
      (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi ρ).enc_ne_zero h1]; simp
  obtain ⟨xi, hs, t, ht⟩ := ctorVal_specI hm hi ρ _ _ _ _ hne
  have hA := ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA]
  exact (SR hm hi ρ).relO_enc.2 ((relI hm hi ρ hWI hs _ _).2 ⟨hv, rfl⟩)

/-! ## The recursor -/

theorem substl_caseG (ind : InductiveId × Nat) : ∀ (σ : List LBTerm) (d : LBTerm) (ms : List LBTerm),
    substl σ (.case ind d (brs0 ms)) = .case ind (substl σ d) (brs0 (ms.map (substl σ)))
  | [], d, ms => by
    have h : ms.map (substl []) = ms := by
      induction ms with
      | nil => rfl
      | cons a as ih => simp only [List.map_cons, ih]; rfl
    rw [h]
    rfl
  | t :: σ, d, ms => by
    show substl σ (csubst t 0 (.case ind d (brs0 ms))) = _
    rw [csubst, NaturalModel.Struct3.VDecideB.csubstB_brs0, substl_caseG ind σ, List.map_map]
    rfl

variable (hsA : ∀ us pv x, (SKI hm hi ρ W).Small 0
  (Block.Tree E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv x))

theorem enc_congrI {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj}
    {x y : IdxSet (MR hm hi ρ) ibSig} (h : x = y)
    (t : Block.Tree E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv x)
    (t' : Block.Tree E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv y) :
    (MR hm hi ρ).enc ⟨1, (SKI hm hi ρ W).codeK (hsA us pv x)⟩
        (((SKI hm hi ρ W).codeKEquiv (hsA us pv x)).symm t) =
      (MR hm hi ρ).enc ⟨1, (SKI hm hi ρ W).codeK (hsA us pv y)⟩
        (((SKI hm hi ρ W).codeKEquiv (hsA us pv y)).symm t') := by
  subst h
  congr 2
  cases t with
  | sup x a f =>
    cases t' with
    | sup x' a' f' =>
      obtain ⟨c, fv, p⟩ := a
      obtain ⟨c', fv', p'⟩ := a'
      obtain rfl : c = c' := Subsingleton.elim _ _
      obtain rfl : fv = fv' := funext fun i => i.elim0
      obtain rfl : f = f' := funext fun b => b.1.elim0
      rfl

/-- The value of `IB.mk` is the value of every tree. -/
theorem ctorVal_eqI {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj}
    {iv : Fin 1 → (MR hm hi ρ).Obj}
    (t : Block.Tree E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv ⟨0, iv⟩) :
    Block.ctorVal E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv (SKI hm hi ρ W) 0 0 Fin.elim0 Fin.elim0 =
      (MR hm hi ρ).enc ⟨1, (SKI hm hi ρ W).codeK (hsA us pv ⟨0, iv⟩)⟩
        (((SKI hm hi ρ W).codeKEquiv (hsA us pv ⟨0, iv⟩)).symm t) := by
  have hF : Block.FieldsOK E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv 0 0 Fin.elim0 := by
    cases t with
    | sup x a ch =>
      obtain ⟨c, fv, hF, -⟩ := a
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain rfl : fv = Fin.elim0 := funext fun i => i.elim0
      exact hF
  have hR : Block.RecOK E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv (SKI hm hi ρ W) 0
      (fun x => hsA us pv x) 0 0 Fin.elim0 Fin.elim0 := fun f => f.elim0
  have hidx : (⟨0, Block.tgt E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv 0 0 Fin.elim0⟩ :
      IdxSet (MR hm hi ρ) ibSig) = ⟨0, iv⟩ := by
    cases t with
    | sup x a ch =>
      obtain ⟨c, fv, -, htgt⟩ := a
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain rfl : fv = Fin.elim0 := funext fun i => i.elim0
      exact congrArg _ htgt
  unfold Block.ctorVal
  rw [level_ib]
  dsimp only
  rw [dif_pos (fun x => hsA us pv x), dif_pos ⟨hF, hR⟩]
  exact enc_congrI hm hi ρ hsA hidx _ _

/-- **Values of `IB` and of its recursor.** -/
theorem ib_val {ζ : Sigs} {ηI : Head ζ (.inductive ibSig)} {H : HeadSem ζ (MR hm hi ρ)}
    (hHi : ∀ us pv iv, H.ind ηI 0 us pv iv =
      Block.indVal E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv (SKI hm hi ρ W) 0 iv)
    (hHr : ∀ us u pv mv mins iv maj, H.recr ηI 0 us u pv mv mins iv maj =
      recrVal (SKI hm hi ρ W) ζ₀ E₀ H₀ ibSig (ibBlock ηB₀) 0 us u pv mv mins iv maj)
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj} {iv : Fin 1 → (MR hm hi ρ).Obj} (u : ℕ)
    (mv : Fin 1 → (MR hm hi ρ).Obj)
    (mins : (s : Fin 1) → Fin (ibSig.nctors s) → (MR hm hi ρ).Obj)
    {o : (MR hm hi ρ).Obj} (hmem : (MR hm hi ρ).Mem o ((MR hm hi ρ).decode (H.ind ηI 0 us pv iv))) :
    ∃ t : Block.Tree E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv ⟨0, iv⟩,
      (MR hm hi ρ).decode (H.ind ηI 0 us pv iv) =
        ⟨1, (SKI hm hi ρ W).codeK (hsA us pv ⟨0, iv⟩)⟩ ∧
      o = (MR hm hi ρ).enc ⟨1, (SKI hm hi ρ W).codeK (hsA us pv ⟨0, iv⟩)⟩
        (((SKI hm hi ρ W).codeKEquiv (hsA us pv ⟨0, iv⟩)).symm t) ∧
      iv 0 = Block.tgt E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv 0 0 Fin.elim0 0 ∧
      H.recr ηI 0 us u pv mv mins iv o = mins 0 0 := by
  have hD : (MR hm hi ρ).decode (H.ind ηI 0 us pv iv) =
      ⟨1, (SKI hm hi ρ W).codeK (hsA us pv ⟨0, iv⟩)⟩ := by
    rw [hHi]
    unfold Block.indVal
    rw [level_ib]
    dsimp only
    rw [dif_pos (hsA _ _ _), (MR hm hi ρ).decode_tyVal]
  rw [hD] at hmem
  obtain ⟨y, hy⟩ := hmem
  have htv : ∀ t : Block.Tree E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv ⟨0, iv⟩,
      Block.treeVal E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv (SKI hm hi ρ W) ⟨0, iv⟩ t =
        (MR hm hi ρ).enc ⟨1, (SKI hm hi ρ W).codeK (hsA us pv ⟨0, iv⟩)⟩
          (((SKI hm hi ρ W).codeKEquiv (hsA us pv ⟨0, iv⟩)).symm t) := by
    intro t
    unfold Block.treeVal
    rw [level_ib]
    dsimp only
    rw [dif_pos (fun x => hsA us pv x)]
  set t := ((SKI hm hi ρ W).codeKEquiv (hsA us pv ⟨0, iv⟩)) y with ht
  refine ⟨t, hD, ?_, ?_, ?_⟩
  · rw [ht, Equiv.symm_apply_apply, hy]
  · generalize t = t' at *
    cases t' with
    | sup x a ch =>
      obtain ⟨c, fv, -, htgt⟩ := a
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain rfl : fv = Fin.elim0 := funext fun i => i.elim0
      exact (congrFun htgt 0).symm
  · rw [hHr, ← hy, ← ((SKI hm hi ρ W).codeKEquiv (hsA us pv ⟨0, iv⟩)).symm_apply_apply y, ← ht,
      ← htv, Block.recrVal_treeVal (level_ib us) (fun x => hsA us pv x) u mv mins 0 iv]
    generalize t = t' at *
    cases t' with
    | sup x a ch =>
      obtain ⟨c, fv, p⟩ := a
      obtain rfl : c = 0 := Subsingleton.elim _ _
      erw [Block.recVal_sup]
      rfl

omit hsA in
/-- The type of the minor premise of `IB.rec`: the motive at `B.t` and `IB.mk`. -/
theorem caseFnType_I {ζ : Sigs} {E : Env ζ} {ηI : Head ζ (.inductive ibSig)}
    {ηB : Head ζ (.inductive bSig)} (h : (E.get ηI).block = ibBlock ηB) {n : Nat}
    (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n) (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηI).block.caseFnType ηI ls ps ms 0 0 =
      .app (.app (ms 0) (mT ηB)) (.ctor ηI 0 0 ls ps Fin.elim0 Fin.elim0) := by
  rw [h]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL,
    mT, Ctor.targetIndex, Inductive.motiveResult]
  rw [Expr.apps_last, Expr.apps_zero]
  congr 2 <;> funext i <;> exact i.elim0

include hE HS hHc hWI hsA in
/-- **The recursor of `IB` is realised by the canonical case analysis.** The index of the major
premise is `B.t` in the model (the target index of the only tree), so the type of the minor
premise and the type of the result have the same value. -/
theorem real_recrI {ηB : Head ζ (.inductive bSig)} (hi' : (E.get ηI).block = ibBlock ηB)
    (hB1 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρ).Obj} (us : Fin 0 → ℕ)
      (pv : Fin 0 → (MR hm hi ρ).Obj),
      Block.tgt E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv 0 0 Fin.elim0 0 =
        den E (MR hm hi ρ) H ν0 Γ (mT ηB) γ)
    (hHi : ∀ us pv iv, H.ind ηI 0 us pv iv =
      Block.indVal E₀ (MR hm hi ρ) H₀ (ibBlock ηB₀) us pv (SKI hm hi ρ W) 0 iv)
    (hHr : ∀ us u pv mv mins iv maj, H.recr ηI 0 us u pv mv mins iv maj =
      recrVal (SKI hm hi ρ W) ζ₀ E₀ H₀ ibSig (ibBlock ηB₀) 0 us u pv mv mins iv maj)
    (hcase : ∀ {d : LBTerm}, Ev ρ d (.construct iidI 0 List.nil) →
      (∀ w, Ev ρ d w → w = .construct iidI 0 List.nil) → ∀ (b r : LBTerm),
      (Ev ρ (.case (iidI, 0) d (brs0 (b :: List.nil))) r ↔ Ev ρ b r))
    (hEpr : ∀ s ms m, Ep.recr ηI s ms m = .case (iidI, 0) m (brs0 ms))
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin 0 → Level 0} {l : Level 0}
    {ps : Fin 0 → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    {mins : (s : Fin 1) → Fin (ibSig.nctors s) → Expr ζ 0 n}
    {is : Fin (ibSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηI s ls l ps' ms' mins' is' maj' ≡ .recr ηI s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηI).block.caseFnType ηI ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηI s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi ρ) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηI).block.caseFnType ηI ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρ) Ep (canonPf E) Γ maj' (.ind ηI s ls ps is)) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (.recr ηI s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl
  have hpf : canonPf E Γ (.recr ηI s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      erS Ep (canonPf E) Γ (mins' 0 0) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hpf, hL, hEpr, substl_caseG]
  have CA := ihmaj γ σ hσ
  have hmem := (snd hE HS hΓ hmaj'.right hγ).2
  rw [den_ind] at hmem
  obtain ⟨t, hD, ho, hidx, hV⟩ := ib_val hm hi ρ hsA hHi hHr (l.eval ν0)
    (fun t => den E (MR hm hi ρ) H ν0 Γ (ms t) γ)
    (fun t c => den E (MR hm hi ρ) H ν0 Γ (mins t c) γ) hmem
  have hdet : ∀ w, Ev ρ (substl σ (erS Ep (canonPf E) Γ maj')) w →
      w = .construct iidI 0 List.nil := fun w hw => by
    have h := (CA.2 w hw).2
    rw [(snd hE HS hΓ hmaj' hγ).1, den_ind, hD, ho] at h
    exact ((relI hm hi ρ hWI _ _ _).1 ((SR hm hi ρ).relO_enc.1 h)).2
  obtain ⟨w0, hw0⟩ := CA.1
  have hw0' := hdet w0 hw0
  subst hw0'
  have hiff := hcase hw0 hdet (substl σ (erS Ep (canonPf E) Γ (mins' 0 0)))
  have CM := ihmins 0 0 γ σ hσ
  -- values and types
  have hv : den E (MR hm hi ρ) H ν0 Γ (mins' 0 0) γ =
      den E (MR hm hi ρ) H ν0 Γ (.recr ηI 0 ls l ps' ms' mins' is' maj') γ := by
    rw [(snd hE HS hΓ (hmins' 0 0) hγ).1, (snd hE HS hΓ hd' hγ).1, den_recr, hV]
  have hmajv : den E (MR hm hi ρ) H ν0 Γ maj γ =
      den E (MR hm hi ρ) H ν0 Γ (.ctor ηI 0 0 ls ps Fin.elim0 Fin.elim0) γ := by
    rw [ho, den_ctor, hHc, ← ctorVal_eqI hm hi ρ hsA t]
    congr 1 <;> funext i <;> exact i.elim0
  have ht : (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
        ((E.get ηI).block.caseFnType ηI ls ps ms 0 0) γ) =
      (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
        (Inductive.motiveResult (ms 0) is maj) γ) := by
    rw [caseFnType_I hi']
    simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero, den_app]
    rw [hmajv, ← hB1 (Γ := Γ) (γ := γ) (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ), ← hidx]
    rfl
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := CM.1
    exact ⟨r, (hiff r).2 (by simpa using hr)⟩
  · obtain ⟨hvr, hrr⟩ := CM.2 r (by simpa using (hiff r).1 (by simpa using hr))
    rw [hv, ht] at hrr
    exact ⟨hvr, hrr⟩

end NaturalModel.Struct3.SK.IB
