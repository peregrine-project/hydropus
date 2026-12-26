import NaturalModel.Struct3.SK.ProdK
import NaturalModel.Struct3.IffRec

open Metalean.OldSet

/-!
# The canonical recursor of `Prod`

`Prod.rec m p` erases to `m (p.1) (p.2)`, with λ□ projections (hypothesis `hEp` of `real_recrP`). With the relation of
`ProdK.lean`, a realizer of `p` is a λ□ pair of realizers of the fields at `⟦α⟧`, `⟦β⟧`; the
projections evaluate to them, and the realizer of `m` applied to them realises the value of the
recursor, Metalean's `recVal` at the tree of `p`, the minor premise applied to the fields.

* `prod_val`: a member of `⟦Prod α β⟧` is the code of a tree, and the recursor's value at it is the
  minor premise applied to the tree's fields;
* `caseFnType_Prod`: the type of the minor premise, `(a : α) → (b : β) → motive (Prod.mk a b)`;
* `real_recrP`: the recursor is realised, for `Prod` declared after any prefix.
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics EraseProof Cardinal
open EraseProof.Test.NVS (ppSig mPP mPPmk)
open EraseProof.Test.NVQP (prBlock prLevel prBlock_wf mPr_typed mPrmk_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)

universe u

/-! ## λ□ projections -/

def proj0 : ProjectionInfo := ⟨iidP, 0, 0⟩
def proj1 : ProjectionInfo := ⟨iidP, 0, 1⟩

theorem substl_proj (p : ProjectionInfo) : ∀ (σ : List LBTerm) (t : LBTerm),
    substl σ (.proj p t) = .proj p (substl σ t)
  | [], _ => rfl
  | a :: σ, t => by
    show substl σ (csubst a 0 (.proj p t)) = _
    rw [csubst, substl_proj p σ]
    rfl

theorem ev_proj0 {d wa wb : LBTerm} (hd : Ev ρP d (pairV wa wb)) (ha : Final ρP wa) :
    Ev ρP (.proj proj0 d) wa :=
  LBEval.proj rfl (show LBEval _ _ d (mkApps (.construct iidP 0 List.nil) (wa :: wb :: List.nil))
    from hd) rfl rfl rfl ha.1

theorem ev_proj1 {d wa wb : LBTerm} (hd : Ev ρP d (pairV wa wb)) (hb : Final ρP wb) :
    Ev ρP (.proj proj1 d) wb :=
  LBEval.proj rfl (show LBEval _ _ d (mkApps (.construct iidP 0 List.nil) (wa :: wb :: List.nil))
    from hd) rfl rfl rfl hb.1

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

variable (W : TreeRelK (MP hm hi) LBTerm)
  (hWP : ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MP hm hi)} {us : Fin 2 → ℕ}
    {pv : Fin 2 → (MP hm hi).Obj} {x : IdxSet (MP hm hi) ppSig}
    (t : Block.Tree E (MP hm hi) H prBlock us pv x) (v : LBTerm),
    W E H prBlock us pv x t v ↔ WPr hm hi t v)

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MP hm hi)}

/-! ## Values -/

/-- Trees of `Prod` with the same fields are equal. -/
theorem tree_extP {us : Fin 2 → ℕ} {pv : Fin 2 → (MP hm hi).Obj} {x : IdxSet (MP hm hi) ppSig}
    (t t' : Block.Tree E₀ (MP hm hi) H₀ prBlock us pv x)
    (h : fieldsP hm hi t = fieldsP hm hi t') : t = t' := by
  cases t with
  | sup x a f =>
    cases t' with
    | sup x' a' f' =>
      obtain ⟨c, fv, p⟩ := a
      obtain ⟨c', fv', p'⟩ := a'
      simp only [fieldsP] at h
      obtain rfl : c = c' := Subsingleton.elim _ _
      obtain rfl := h
      obtain rfl : f = f' := funext fun b => b.1.elim0
      rfl

variable (hsA : ∀ us pv x, (SKP hm hi W).Small (max (us 0) (us 1))
    (Block.Tree E₀ (MP hm hi) H₀ prBlock us pv x))

theorem indVal_P (us : Fin 2 → ℕ) (pv : Fin 2 → (MP hm hi).Obj) (iv : Fin 0 → (MP hm hi).Obj) :
    Block.indVal E₀ (MP hm hi) H₀ prBlock us pv (SKP hm hi W) 0 iv =
      (MP hm hi).tyVal ⟨max (us 0) (us 1) + 1, (SKP hm hi W).codeK (hsA us pv ⟨0, iv⟩)⟩ := by
  unfold Block.indVal
  rw [level_prBlock]
  dsimp only
  rw [dif_pos (hsA _ _ _)]

theorem treeVal_P {us : Fin 2 → ℕ} {pv : Fin 2 → (MP hm hi).Obj} {x : IdxSet (MP hm hi) ppSig}
    (t : Block.Tree E₀ (MP hm hi) H₀ prBlock us pv x) :
    Block.treeVal E₀ (MP hm hi) H₀ prBlock us pv (SKP hm hi W) x t =
      (MP hm hi).enc ⟨max (us 0) (us 1) + 1, (SKP hm hi W).codeK (hsA us pv x)⟩
        (((SKP hm hi W).codeKEquiv (hsA us pv x)).symm t) := by
  unfold Block.treeVal
  rw [level_prBlock]
  dsimp only
  rw [dif_pos (fun y => hsA us pv y)]

/-- **Values of `Prod` and of its recursor.** -/
theorem prod_val {ζ : Sigs} {η : Head ζ (.inductive ppSig)} {H : HeadSem ζ (MP hm hi)}
    (hHi : ∀ us pv iv, H.ind η 0 us pv iv =
      Block.indVal E₀ (MP hm hi) H₀ prBlock us pv (SKP hm hi W) 0 iv)
    (hHr : ∀ us u pv mv mins iv maj, H.recr η 0 us u pv mv mins iv maj =
      recrVal (SKP hm hi W) ζ₀ E₀ H₀ ppSig prBlock 0 us u pv mv mins iv maj)
    {us : Fin 2 → ℕ} {pv : Fin 2 → (MP hm hi).Obj} {iv : Fin 0 → (MP hm hi).Obj} (u : ℕ)
    (mv : Fin 1 → (MP hm hi).Obj) (mins : (s : Fin 1) → Fin (ppSig.nctors s) → (MP hm hi).Obj)
    {o : (MP hm hi).Obj} (hmem : (MP hm hi).Mem o ((MP hm hi).decode (H.ind η 0 us pv iv))) :
    ∃ t : Block.Tree E₀ (MP hm hi) H₀ prBlock us pv ⟨0, iv⟩,
      (MP hm hi).decode (H.ind η 0 us pv iv) =
        ⟨max (us 0) (us 1) + 1, (SKP hm hi W).codeK (hsA us pv ⟨0, iv⟩)⟩ ∧
      o = (MP hm hi).enc ⟨max (us 0) (us 1) + 1, (SKP hm hi W).codeK (hsA us pv ⟨0, iv⟩)⟩
        (((SKP hm hi W).codeKEquiv (hsA us pv ⟨0, iv⟩)).symm t) ∧
      H.recr η 0 us u pv mv mins iv o =
        (MP hm hi).app ((MP hm hi).app (mins 0 0) (fieldsP hm hi t 0)) (fieldsP hm hi t 1) := by
  have hD : (MP hm hi).decode (H.ind η 0 us pv iv) =
      ⟨max (us 0) (us 1) + 1, (SKP hm hi W).codeK (hsA us pv ⟨0, iv⟩)⟩ := by
    rw [hHi, indVal_P hm hi W hsA, (MP hm hi).decode_tyVal]
  rw [hD] at hmem
  obtain ⟨y, hy⟩ := hmem
  refine ⟨((SKP hm hi W).codeKEquiv (hsA us pv ⟨0, iv⟩)) y, hD, ?_, ?_⟩
  · rw [Equiv.symm_apply_apply, hy]
  · rw [hHr, ← hy, ← ((SKP hm hi W).codeKEquiv (hsA us pv ⟨0, iv⟩)).symm_apply_apply y,
      ← treeVal_P hm hi W hsA,
      Block.recrVal_treeVal (level_prBlock us) (fun x => hsA us pv x) u mv mins 0 iv,
      Equiv.apply_symm_apply]
    generalize ((SKP hm hi W).codeKEquiv (hsA us pv ⟨0, iv⟩)) y = t
    cases t with
    | sup x a ch =>
      obtain ⟨c, fv, p⟩ := a
      obtain rfl : c = 0 := Subsingleton.elim _ _
      erw [Block.recVal_sup]
      rfl

/-- The type of the minor premise of `Prod.rec`. -/
theorem caseFnType_Prod {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive ppSig)}
    (h : (E.get η).block = prBlock) {n : Nat} (ls : Fin 2 → Level 0)
    (ps : Fin 2 → Expr ζ 0 n) (ms : Fin 1 → Expr ζ 0 n) :
    (E.get η).block.caseFnType η ls ps ms 0 0 =
      .forallE (ps 0) (.forallE (ps 1).wk
        (.app (ms 0).wk.wk (.ctor η 0 0 ls (fun i => (ps i).wk.wk)
          ![.var (Fin.castSucc (Fin.last n)), .var (Fin.last (n + 1))] Fin.elim0))) := by
  rw [h]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL]
  exact ⟨Fin.ext (by simp), Fin.ext (by simp)⟩

/-- The constructor value at the fields of a tree is the tree's value. -/
theorem enc_congrP {us : Fin 2 → ℕ} {pv : Fin 2 → (MP hm hi).Obj} {x y : IdxSet (MP hm hi) ppSig}
    (h : x = y) (t : Block.Tree E₀ (MP hm hi) H₀ prBlock us pv x)
    (t' : Block.Tree E₀ (MP hm hi) H₀ prBlock us pv y) (hf : fieldsP hm hi t = fieldsP hm hi t') :
    (MP hm hi).enc ⟨max (us 0) (us 1) + 1, (SKP hm hi W).codeK (hsA us pv x)⟩
        (((SKP hm hi W).codeKEquiv (hsA us pv x)).symm t) =
      (MP hm hi).enc ⟨max (us 0) (us 1) + 1, (SKP hm hi W).codeK (hsA us pv y)⟩
        (((SKP hm hi W).codeKEquiv (hsA us pv y)).symm t') := by
  subst h
  rw [tree_extP hm hi t t' hf]

theorem ctorVal_fieldsP {us : Fin 2 → ℕ} {pv : Fin 2 → (MP hm hi).Obj} {iv : Fin 0 → (MP hm hi).Obj}
    (t : Block.Tree E₀ (MP hm hi) H₀ prBlock us pv ⟨0, iv⟩) :
    Block.ctorVal E₀ (MP hm hi) H₀ prBlock us pv (SKP hm hi W) 0 0 (fieldsP hm hi t) Fin.elim0 =
      (MP hm hi).enc ⟨max (us 0) (us 1) + 1, (SKP hm hi W).codeK (hsA us pv ⟨0, iv⟩)⟩
        (((SKP hm hi W).codeKEquiv (hsA us pv ⟨0, iv⟩)).symm t) := by
  have hF : Block.FieldsOK E₀ (MP hm hi) H₀ prBlock us pv 0 0 (fieldsP hm hi t) := by
    cases t with | sup x a ch => exact a.2.2.1
  have hR : Block.RecOK E₀ (MP hm hi) H₀ prBlock us pv (SKP hm hi W) (max (us 0) (us 1))
      (fun x => hsA us pv x) 0 0 (fieldsP hm hi t) Fin.elim0 := fun f => f.elim0
  unfold Block.ctorVal
  rw [level_prBlock]
  dsimp only
  rw [dif_pos (fun x => hsA us pv x), dif_pos ⟨hF, hR⟩]
  refine enc_congrP hm hi W hsA (by congr 1; funext i; exact i.elim0) _ _ ?_
  rfl

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive ppSig)} {H : HeadSem ζ (MP hm hi)}
  (hE : EnvWF E) (HS : HeadSound E (MP hm hi) H ν0) (hp : (E.get η).block = prBlock)
  (hHi : ∀ us pv iv, H.ind η 0 us pv iv =
    Block.indVal E₀ (MP hm hi) H₀ prBlock us pv (SKP hm hi W) 0 iv)
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal E₀ (MP hm hi) H₀ prBlock us pv (SKP hm hi W) s c fv rv)
  (hHr : ∀ us u pv mv mins iv maj, H.recr η 0 us u pv mv mins iv maj =
    recrVal (SKP hm hi W) ζ₀ E₀ H₀ ppSig prBlock 0 us u pv mv mins iv maj)
  {Ep : ErParams ζ}
  (hEp : ∀ x m, Ep.recr η 0 (x :: List.nil) m = .app (.app x (.proj proj0 m)) (.proj proj1 m))
include hWP hE HS hp hsA hHi hHc hHr hEp

/-- **The recursor of `Prod` is realised by the minor premise applied to the projections of the
major premise.** The node may have arguments convertible to typed ones (the right side of
`recrDF`). -/
theorem real_recrP {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin 2 → Level 0} {l : Level 0}
    {ps : Fin 2 → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    {mins : (s : Fin 1) → Fin (ppSig.nctors s) → Expr ζ 0 n}
    {is : Fin (ppSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps0 : E[Γ] ⊢ ps 0 : .sort (.succ (ls 0))) (hps1 : E[Γ] ⊢ ps 1 : .sort (.succ (ls 1)))
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' ≡ .recr η s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind η s ls ps is)
    (ihmins : ∀ s c, Real E H (SPs hm hi) Ep (canonPf E) Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c))
    (ihmaj : Real E H (SPs hm hi) Ep (canonPf E) Γ maj' (.ind η s ls ps is)) :
    Real E H (SPs hm hi) Ep (canonPf E) Γ (.recr η s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl
  have hpf : canonPf E Γ (.recr η s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      erS Ep (canonPf E) Γ (mins' 0 0) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hpf, hL, show ((0 : Fin 1) : Nat) = 0 from rfl, hEp]
  have CM := ihmins 0 0 γ σ hσ
  have CA := ihmaj γ σ hσ
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind] at hmem
  obtain ⟨t, hD, ho, hV⟩ := prod_val hm hi W hsA hHi hHr (l.eval ν0)
    (fun t => den E (MP hm hi) H ν0 Γ (ms t) γ)
    (fun t c => den E (MP hm hi) H ν0 Γ (mins t c) γ) hmem
  -- the realizer of the major premise
  obtain ⟨w, hw⟩ := CA.1
  obtain ⟨-, hrw⟩ := CA.2 w hw
  rw [(snd hE HS hΓ hmaj' hγ).1, den_ind, hD, ho] at hrw
  have hrw' := (relP_Prod hm hi W hWP _ _ _).1 ((SPs hm hi).relO_enc.1 hrw)
  rw [Equiv.apply_symm_apply] at hrw'
  have hBodyCtor := ctorVal_fieldsP hm hi W hsA t
  generalize hfv : fieldsP hm hi t = fv at hBodyCtor hV
  cases t with
  | sup x a ch =>
  obtain ⟨-, wa, wb, rfl, hva, hvb, hra, hrb⟩ := hrw'
  have hfa : a.2.1 = fv := hfv
  rw [hfa] at hra hrb
  -- the case telescope
  have hΓ1 := hΓ.snoc ⟨_, hps0⟩
  have hF1 : E[Γ.snoc (ps 0)] ⊢ (ps 1).wk : .sort (.succ (ls 1)) := Defeq.wk _ hps1
  have hΓ2 := hΓ1.snoc ⟨_, hF1⟩
  obtain ⟨lc, hc⟩ := (hmins' 0 0).regular
  rw [caseFnType_Prod hp] at hc
  obtain ⟨l1, l2, -, hc2, -⟩ := Defeq.forallE_ty_inv hc
  obtain ⟨l3, l4, -, hB, -⟩ := Defeq.forallE_ty_inv hc2
  have wk0 : ∀ e : Expr ζ 0 n, ∀ {T : Expr ζ 0 n}, E[Γ] ⊢ e : T →
      den E (MP hm hi) H ν0 (Γ.snoc (ps 0)) e.wk (Fin.snoc (α := fun _ => (MP hm hi).Obj) γ (fv 0)) =
        den E (MP hm hi) H ν0 Γ e γ :=
    fun e _ he => den_wk hE hΓ ⟨_, hps0⟩ he γ (fv 0)
  have hx : (MP hm hi).Mem (fv 0) ((MP hm hi).decode (den E (MP hm hi) H ν0 Γ (ps 0) γ)) :=
    (SPs hm hi).relO_mem hra
  have hγ1 : CtxVal E (MP hm hi) H ν0 (Γ.snoc (ps 0))
      (Fin.snoc (α := fun _ => (MP hm hi).Obj) γ (fv 0)) := by
    rw [CtxVal]; simp only [Fin.init_snoc, Fin.snoc_last]; exact ⟨hγ, hx⟩
  have hrb' : (SPs hm hi).RelO ((MP hm hi).decode (den E (MP hm hi) H ν0 (Γ.snoc (ps 0)) (ps 1).wk
      (Fin.snoc (α := fun _ => (MP hm hi).Obj) γ (fv 0)))) (fv 1) wb := by
    rw [wk0 _ hps1]; exact hrb
  have hγ2 : CtxVal E (MP hm hi) H ν0 ((Γ.snoc (ps 0)).snoc (ps 1).wk)
      (Fin.snoc (α := fun _ => (MP hm hi).Obj) (Fin.snoc (α := fun _ => (MP hm hi).Obj) γ (fv 0))
        (fv 1)) := by
    rw [CtxVal]; simp only [Fin.init_snoc, Fin.snoc_last]
    exact ⟨hγ1, (SPs hm hi).relO_mem hrb'⟩
  -- the value of the case body
  have hBody : den E (MP hm hi) H ν0 ((Γ.snoc (ps 0)).snoc (ps 1).wk)
      (.app (ms 0).wk.wk (.ctor η 0 0 ls (fun i => (ps i).wk.wk)
          ![.var (Fin.castSucc (Fin.last n)), .var (Fin.last (n + 1))] Fin.elim0))
      (Fin.snoc (α := fun _ => (MP hm hi).Obj) (Fin.snoc (α := fun _ => (MP hm hi).Obj) γ (fv 0))
        (fv 1)) =
      den E (MP hm hi) H ν0 Γ (Inductive.motiveResult (ms 0) is maj) γ := by
    have hpsw : ∀ i, den E (MP hm hi) H ν0 ((Γ.snoc (ps 0)).snoc (ps 1).wk) (ps i).wk.wk
        (Fin.snoc (α := fun _ => (MP hm hi).Obj) (Fin.snoc (α := fun _ => (MP hm hi).Obj) γ (fv 0))
          (fv 1)) = den E (MP hm hi) H ν0 Γ (ps i) γ := by
      intro i
      fin_cases i
      · show den E (MP hm hi) H ν0 _ (ps 0).wk.wk _ = den E (MP hm hi) H ν0 Γ (ps 0) γ
        rw [den_wk hE hΓ1 ⟨_, hF1⟩ (Defeq.wk _ hps0), wk0 _ hps0]
      · show den E (MP hm hi) H ν0 _ (ps 1).wk.wk _ = den E (MP hm hi) H ν0 Γ (ps 1) γ
        rw [den_wk hE hΓ1 ⟨_, hF1⟩ (Defeq.wk _ hps1), wk0 _ hps1]
    rw [den_app, den_wk hE hΓ1 ⟨_, hF1⟩ (Defeq.wk _ (hms 0)), wk0 _ (hms 0), den_ctor, hHc]
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app, hpsw]
    rw [(snd hE HS hΓ hmaj' hγ).1.symm.trans (snd hE HS hΓ hmaj' hγ).1, ho, ← hBodyCtor]
    congr 2
    · funext f
      fin_cases f
      · simp [den_var]
      · simp [den_var]
    · funext f; exact f.elim0
  -- levels
  have hl4 : l4.eval ν0 ≠ 0 := by
    have e := congrArg Sigma.fst ((decode_of_typ hE HS hΓ2 hB hγ2).symm.trans
      ((congrArg (MP hm hi).decode hBody).trans (decode_of_typ hE HS hΓ hres hγ)))
    simp only at e
    rw [e]; exact hl
  have hP1 : E[Γ.snoc (ps 0)] ⊢ .forallE (ps 1).wk
      (.app (ms 0).wk.wk (.ctor η 0 0 ls (fun i => (ps i).wk.wk)
          ![.var (Fin.castSucc (Fin.last n)), .var (Fin.last (n + 1))] Fin.elim0)) :
      .sort (.imax (.succ (ls 1)) l4) := .forallEDF hF1 hB hB
  have hl2 : (Level.imax (.succ (ls 1)) l4).eval ν0 ≠ 0 := by
    simp only [Level.eval_imax, Nat.imax, hl4, ↓reduceIte, Level.eval_succ]
    show max _ _ ≠ 0
    omega
  -- the run
  rw [caseFnType_Prod hp] at CM
  have hpa := ev_proj0 hw hva.1
  have hpb := ev_proj1 hw hvb.1
  have C1 := compR_app ρP CM.1 ⟨_, hpa⟩ fun wf wa' hwf hwa' => by
    obtain rfl : wa' = wa := Test.LBEval.deterministic hwa' hpa
    exact comp_app_val hE HS hΓ hps0 hP1 hl2 hγ (CM.2 wf hwf).2 hva hra
  have C2 := compR_app ρP C1.1 ⟨_, hpb⟩ fun wf wb' hwf hwb' => by
    obtain rfl : wb' = wb := Test.LBEval.deterministic hwb' hpb
    exact comp_app_val hE HS hΓ1 hF1 hB hl4 hγ1 (C1.2 wf hwf).2 hvb hrb'
  rw [hBody] at C2
  have hv : den E (MP hm hi) H ν0 Γ (.recr η 0 ls l ps' ms' mins' is' maj') γ =
      (MP hm hi).app ((MP hm hi).app (den E (MP hm hi) H ν0 Γ (mins' 0 0) γ) (fv 0)) (fv 1) := by
    rw [(snd hE HS hΓ (hmins' 0 0) hγ).1, (snd hE HS hΓ hd' hγ).1, den_recr, hV]
  show CompR ρP _ _
  rw [hv, substl_app, substl_app, substl_proj, substl_proj]
  exact C2

end NaturalModel.Struct3.SK
