import NaturalModel.Struct3.SK.ListRec

/-!
# The recursor of `List` realised

Typings of the minor premise of `cons`, values of the recursor at trees, the claim along trees
(the unfolded λ□ fixpoint applied to a realizer of a tree realises the value of the recursor at the
tree), and `real_recrL`.
-/

namespace NaturalModel.Struct3.SK.LB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open CaseTrees.Rec (listSig listBlock listT nilT consT nilT_typed consT_typed listT_typed
  caseFnTypeL_nil caseTypeL_cons listCaseTele_eq motiveTypeL listT_wk listT_fold)

variable {ζ : Sigs} {E : Env ζ} {ηL : Head ζ (.inductive listSig)}
  (hl : (E.get ηL).block = listBlock)

/-- The type of the minor premise of `cons`. -/
theorem caseFnTypeL_cons {n : Nat} (A P : Expr ζ 0 n) :
    (listBlock : Inductive ζ listSig).caseFnType ηL Fin.elim0 ![A] (fun _ => P) 0 1 =
      .forallE A (.forallE (listT ηL A.wk) (.forallE (.app P.wk.wk (.var ⟨n + 1, by omega⟩))
        (.app P.wk.wk.wk (consT ηL A.wk.wk.wk (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩))))) := by
  unfold Inductive.caseFnType
  rw [caseTypeL_cons, listCaseTele_eq]
  simp [Ctx.pi, Tele.foldr, Expr.wkN]
  done

/-! ## Typings under the binders of the minor of `cons` -/

section Typings

variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A P : Expr ζ 0 n} {l : Level 0}
  (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hP : E[Γ] ⊢ P : .forallE (listT ηL A) (.sort l))
include hl hΓ hA

abbrev ΓL1 (Γ : Ctx ζ 0 0 n) (A : Expr ζ 0 n) : Ctx ζ 0 0 (n + 1) := Γ.snoc A
abbrev ΓL2 (ηL : Head ζ (.inductive listSig)) (Γ : Ctx ζ 0 0 n) (A : Expr ζ 0 n) :
    Ctx ζ 0 0 (n + 2) := (ΓL1 Γ A).snoc (listT ηL A.wk)
abbrev ihL (P : Expr ζ 0 n) : Expr ζ 0 (n + 2) := .app P.wk.wk (.var ⟨n + 1, by omega⟩)
abbrev ΓL3 (ηL : Head ζ (.inductive listSig)) (Γ : Ctx ζ 0 0 n) (A P : Expr ζ 0 n) :
    Ctx ζ 0 0 (n + 3) := (ΓL2 ηL Γ A).snoc (ihL P)
abbrev codL (ηL : Head ζ (.inductive listSig)) (A P : Expr ζ 0 n) : Expr ζ 0 (n + 3) :=
  .app P.wk.wk.wk (consT ηL A.wk.wk.wk (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩))

omit hl in
theorem hA1 : E[ΓL1 Γ A] ⊢ A.wk : .sort (.succ .zero) := hA.wk A

omit hl in
theorem hΓL1 : E[ΓL1 Γ A] ⊢ ok := hΓ.snoc ⟨_, hA⟩

theorem hΓL2 : E[ΓL2 ηL Γ A] ⊢ ok := (hΓL1 hΓ hA).snoc ⟨_, listT_typed hl (hA1 hΓ hA)⟩

theorem hA2 : E[ΓL2 ηL Γ A] ⊢ A.wk.wk : .sort (.succ .zero) := (hA1 hΓ hA).wk (listT ηL A.wk)

theorem varL2_typed : E[ΓL2 ηL Γ A] ⊢ (.var ⟨n + 1, by omega⟩ : Expr ζ 0 (n + 2)) :
    listT ηL A.wk.wk := by
  refine EraseProof.Test.NV1.var_of_get (hΓL2 hl hΓ hA) _ ?_
  simp [Ctx.get, listT_wk]

include hP in
theorem ihL_typed : E[ΓL2 ηL Γ A] ⊢ ihL P : .sort l := by
  have hw := (hP.wk A).wk (listT ηL A.wk)
  have hw' : E[ΓL2 ηL Γ A] ⊢ P.wk.wk : .forallE (listT ηL A.wk.wk) (.sort l) := by
    convert hw using 1
    simp [Expr.wk, Expr.wkFrom, Expr.rename, listT]
    funext i; fin_cases i; rfl
  have h := Defeq.appDF (l₂ := l.succ) (listT_typed hl (hA2 hl hΓ hA)) (Defeq.sortDF (l := l)) hw'
    (varL2_typed hl hΓ hA)
    (by simpa [Expr.inst, Expr.subst] using (Defeq.sortDF (l := l) (Γ := ΓL2 ηL Γ A) (E := E)))
  simpa [Expr.inst, Expr.subst] using h

include hP in
theorem hΓL3 : E[ΓL3 ηL Γ A P] ⊢ ok := (hΓL2 hl hΓ hA).snoc ⟨_, ihL_typed hl hΓ hA hP⟩

include hP in
theorem hA3 : E[ΓL3 ηL Γ A P] ⊢ A.wk.wk.wk : .sort (.succ .zero) :=
  (hA2 hl hΓ hA).wk (ihL P)

include hP in
theorem varA3_typed : E[ΓL3 ηL Γ A P] ⊢ (.var ⟨n, by omega⟩ : Expr ζ 0 (n + 3)) : A.wk.wk.wk := by
  refine EraseProof.Test.NV1.var_of_get (hΓL3 hl hΓ hA hP) _ ?_
  simp [Ctx.get]

include hP in
theorem varL3_typed : E[ΓL3 ηL Γ A P] ⊢ (.var ⟨n + 1, by omega⟩ : Expr ζ 0 (n + 3)) :
    listT ηL A.wk.wk.wk := by
  refine EraseProof.Test.NV1.var_of_get (hΓL3 hl hΓ hA hP) _ ?_
  simp [Ctx.get, listT_wk]

include hP in
theorem codL_typed : E[ΓL3 ηL Γ A P] ⊢ codL ηL A P : .sort l := by
  have hw := ((hP.wk A).wk (listT ηL A.wk)).wk (ihL P)
  have hw' : E[ΓL3 ηL Γ A P] ⊢ P.wk.wk.wk : .forallE (listT ηL A.wk.wk.wk) (.sort l) := by
    convert hw using 1
    simp [Expr.wk, Expr.wkFrom, Expr.rename, listT]
    funext i; fin_cases i; rfl
  have hc := consT_typed hl (hA3 hl hΓ hA hP) (varA3_typed hl hΓ hA hP) (varL3_typed hl hΓ hA hP)
  have h := Defeq.appDF (l₂ := l.succ) (listT_typed hl (hA3 hl hΓ hA hP)) (Defeq.sortDF (l := l))
    hw' hc (by simpa [Expr.inst, Expr.subst] using
      (Defeq.sortDF (l := l) (Γ := ΓL3 ηL Γ A P) (E := E)))
  simpa [Expr.inst, Expr.subst] using h

include hP in
theorem piL2_typed : E[ΓL2 ηL Γ A] ⊢ .forallE (ihL P) (codL ηL A P) : .sort (.imax l l) :=
  .forallEDF (ihL_typed hl hΓ hA hP) (codL_typed hl hΓ hA hP) (codL_typed hl hΓ hA hP)

include hP in
theorem piL1_typed : E[ΓL1 Γ A] ⊢ .forallE (listT ηL A.wk) (.forallE (ihL P) (codL ηL A P)) :
    .sort (.imax (.succ .zero) (.imax l l)) :=
  .forallEDF (listT_typed hl (hA1 hΓ hA)) (piL2_typed hl hΓ hA hP) (piL2_typed hl hΓ hA hP)

end Typings


/-! ## Helpers on trees of `List` -/

section TreeL

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

theorem rlt_val {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρL)} {us : Fin 0 → ℕ}
    {pv : Fin 1 → (MR hm hi ρL).Obj} {x : IdxSet (MR hm hi ρL) listSig}
    (t : Block.Tree E₀ (MR hm hi ρL) H₀ listBlock us pv x) {v : LBTerm} (h : RLt hm hi t v) :
    Val ρL v := by
  cases t with
  | sup x a ch => exact h.1

theorem treeVal_eqL {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρL)}
    {W : TreeRelK (MR hm hi ρL) LBTerm}
    (hsA : ∀ us pv x, (SKL hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρL) H₀ listBlock us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 1 → (MR hm hi ρL).Obj} {x : IdxSet (MR hm hi ρL) listSig}
    (t : Block.Tree E₀ (MR hm hi ρL) H₀ listBlock us pv x) :
    Block.treeVal E₀ (MR hm hi ρL) H₀ listBlock us pv (SKL hm hi W) x t =
      (MR hm hi ρL).enc ⟨1, (SKL hm hi W).codeK (hsA us pv x)⟩
        (((SKL hm hi W).codeKEquiv (hsA us pv x)).symm t) := by
  unfold Block.treeVal
  rw [level_l]
  dsimp only
  rw [dif_pos (fun y => hsA us pv y)]

end TreeL

/-! ## The claim along trees -/

section Claim

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρL)}
  {W : TreeRelK (MR hm hi ρL) LBTerm}
  (hsA : ∀ us pv x, (SKL hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρL) H₀ listBlock us pv x))
  (hE₀ : EnvWF E₀) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρL) H₀ us)
  (hWL' : ∀ us pv xi t v, W E₀ H₀ listBlock us pv xi t v ↔ RLt hm hi t v)
  {H : HeadSem ζ (MR hm hi ρL)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρL) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηL s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρL) H₀ listBlock us pv (SKL hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηL 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρL) H₀ listBlock us pv (SKL hm hi W) 0 iv)
  {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A P : Expr ζ 0 n} {l : Level 0}
  (hl0 : l.eval ν0 ≠ 0) (hA : E[Γ] ⊢ A : .sort (.succ .zero))
  (hP : E[Γ] ⊢ P : .forallE (listT ηL A) (.sort l))
  {γ : Fin n → (MR hm hi ρL).Obj} (hγ : CtxVal E (MR hm hi ρL) H ν0 Γ γ)
  {minsv : (s : Fin 1) → Fin (listSig.nctors s) → (MR hm hi ρL).Obj} {zv sv : LBTerm}
  (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
  (hZ : Val ρL zv ∧ (SR hm hi ρL).RelO
    ((MR hm hi ρL).decode (den E (MR hm hi ρL) H ν0 Γ (.app P (nilT ηL A)) γ)) (minsv 0 0) zv)
  (hS : Val ρL sv ∧ (SR hm hi ρL).RelO ((MR hm hi ρL).decode (den E (MR hm hi ρL) H ν0 Γ
    (.forallE A (.forallE (listT ηL A.wk) (.forallE (ihL P) (codL ηL A P)))) γ)) (minsv 0 1) sv)
include hsA hE₀ HS₀ hWL' hE HS hl hHc hHi hΓ hl0 hA hP hγ hzc hsc hZ hS

set_option Elab.async false in
/-- **The recursor of `List` along trees**: the unfolded λ□ fixpoint applied to a realizer of a
tree realises the value of the recursor at the tree, at the motive applied to the tree. -/
theorem rec_claimL :
    ∀ {x : IdxSet (MR hm hi ρL) listSig}
      (t : Block.Tree E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
        (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) x) (v : LBTerm),
      RLt hm hi t v →
        CompR ρL ((SR hm hi ρL).RelO ((MR hm hi ρL).decode ((MR hm hi ρL).app
          (den E (MR hm hi ρL) H ν0 Γ P γ)
          (Block.treeVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
            (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) x t)))
          (Block.recVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
            (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) (l.eval ν0) minsv x t))
          (.app (fnL zv sv) v) := by
  intro x t
  have hI₀ : InductiveWF E₀ (listBlock (ζ := ζ₀)) := listBlock_wf E₀
  have hS0 : ∀ k, (listBlock (ζ := ζ₀)).level.eval Fin.elim0 = k + 1 → ∀ x,
      (SKL hm hi W).Small k (Block.Tree E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
        (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) x) := by
    intro k hk x
    obtain rfl : k = 0 := by rw [level_l] at hk; omega
    exact hsA _ _ x
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    have htv := (Block.ctorVal_recFieldVals (S := SKL hm hi W) hS0
      ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch
      (Block.appChain_recFieldVals hE₀ hI₀ (HS₀ _) hS0 _ _ ch)).symm
    intro v hv
    rcases c with _ | _ | c
    · -- `nil`
      have hL := htv.trans (show _ = den E (MR hm hi ρL) H ν0 Γ (nilT ηL A) γ by
        rw [nilT, den_ctor, hHc]
        congr 1
        · funext i; exact i.elim0
        · funext i; fin_cases i; rfl
        · funext i; exact i.elim0
        · funext i; exact i.elim0)
      have hZ2 := hZ.2
      rw [den_app, ← hL] at hZ2
      obtain rfl : v = .construct iidL 0 List.nil := hv.2.1 rfl
      have hev := ev_fnL_nil hzc hsc (sv := sv) hZ.1.1
      refine ⟨⟨zv, hev⟩, fun r hr => ?_⟩
      rw [Test.LBEval.deterministic hr hev]
      exact ⟨hZ.1, hZ2⟩
    · -- `cons`
      obtain ⟨va, vt, rfl, hva, hra, hrt⟩ := hv.2.2 (by simp)
      have hpos : Nonempty (Block.Pos E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
          (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩) := by
        refine ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, ?_⟩⟩
        have h := hfv.1
        show CtxVal E₀ (MR hm hi ρL) H₀ Fin.elim0 (Block.fieldCtx listBlock 0 ⟨0 + 1, hc⟩ ++
          (Ctx.nil : Ctx ζ₀ 0 (listSig.nparams + (listSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
            (listSig.nparams + (listSig.ctors 0 ⟨0 + 1, hc⟩).nfields + 0)))
          (Fin.append (Fin.append (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) fv)
            (Fin.elim0 : Fin 0 → (MR hm hi ρL).Obj))
        rw [Fin.append_elim0]
        exact h
      obtain ⟨⟨⟨f, hf⟩, tv, htv'⟩⟩ := hpos
      obtain rfl : f = 0 := by
        have h := hf
        simp at h
        omega
      obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have happ := Block.appChain_recFieldVals (S := SKL hm hi W) hE₀ hI₀ (HS₀ _) hS0 _ _ ch
      have hT : Block.recFieldVals E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
          (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch
          ⟨0, Nat.zero_lt_one⟩ =
          Block.treeVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
            (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) _ (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) :=
        happ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩
      have hIH : Block.ihVals E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
          (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (l.eval ν0) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
            (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) (l.eval ν0) minsv _ (ch b))
          ⟨0, Nat.zero_lt_one⟩ =
          Block.recVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
            (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) (l.eval ν0) minsv _
            (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) := by
        unfold Block.ihVals
        erw [lamLv_nil]
        exact dif_pos htv'
      set T := Block.recFieldVals E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
          (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch
          ⟨0, Nat.zero_lt_one⟩ with hTdef
      set IH := Block.ihVals E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
          (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (l.eval ν0) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
            (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) (l.eval ν0) minsv _ (ch b))
          ⟨0, Nat.zero_lt_one⟩ with hIHdef
      set a0 := fv ⟨0, Nat.zero_lt_one⟩ with ha0
      have hvt := rlt_val hm hi _ (hrt ⟨⟨0, hf⟩, Fin.elim0, htv'⟩)
      have hA0 : (SR hm hi ρL).RelO ((MR hm hi ρL).decode (den E (MR hm hi ρL) H ν0 Γ A γ)) a0 va :=
        hra ⟨0, Nat.zero_lt_one⟩
      have hγ1 : CtxVal E (MR hm hi ρL) H ν0 (ΓL1 Γ A)
          (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj) γ a0) :=
        ctxVal_init.2 ⟨hγ, (SR hm hi ρL).relO_mem hA0⟩
      have hdA : den E (MR hm hi ρL) H ν0 (ΓL1 Γ A) A.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj) γ a0) = den E (MR hm hi ρL) H ν0 Γ A γ :=
        den_wk hE hΓ (s := A) ⟨_, hA⟩ hA γ a0
      have hrT : (SR hm hi ρL).RelO ((MR hm hi ρL).decode (den E (MR hm hi ρL) H ν0 (ΓL1 Γ A)
          (listT ηL A.wk) (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj) γ a0))) T vt := by
        rw [decode_L hm hi hsA hHi A.wk _ (Block.src E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
          (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩
          ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2]
        simp only [hdA]
        rw [hT, treeVal_eqL hm hi hsA]
        exact (SR hm hi ρL).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2
          ((hWL' _ _ _ _ _).2 (by erw [Equiv.apply_symm_apply]; exact hrt _)))
      have hγ2 : CtxVal E (MR hm hi ρL) H ν0 (ΓL2 ηL Γ A)
          (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj) γ a0) T) :=
        ctxVal_init.2 ⟨hγ1, (SR hm hi ρL).relO_mem hrT⟩
      have hP1 := hP.wk A
      have hP2 := hP1.wk (listT ηL A.wk)
      have hdI : den E (MR hm hi ρL) H ν0 (ΓL2 ηL Γ A) (ihL P)
          (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj) γ a0) T) =
          (MR hm hi ρL).app (den E (MR hm hi ρL) H ν0 Γ P γ) T := by
        simp only [ihL, den_app]
        rw [den_wk hE (hΓL1 hΓ hA) (s := listT ηL A.wk) ⟨_, listT_typed hl (hA1 hΓ hA)⟩ hP1,
          den_wk hE hΓ (s := A) ⟨_, hA⟩ hP]
        congr 1
        rw [den_var]
        exact Fin.snoc_last (α := fun _ => (MR hm hi ρL).Obj) _ _
      have CI := ih ⟨⟨0, hf⟩, Fin.elim0, htv'⟩ vt (hrt _)
      have CI' := compR_fwd (fun r hr => ev_fixL_app hzc hsc (.atom rfl) hvt.1.1 hr) CI
      have hl1 : (Level.imax (.succ .zero) (Level.imax l l)).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]
        exact ModelCore.imax_ne_zero (ModelCore.imax_ne_zero hl0)
      have hl2 : (Level.imax l l).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl0
      have C1 := comp_app_val (S := SR hm hi ρL) hE HS hΓ hA (piL1_typed hl hΓ hA hP) hl1 hγ hS.2
        hva hA0
      have D2 : CompR ρL ((SR hm hi ρL).RelO ((MR hm hi ρL).decode
          (den E (MR hm hi ρL) H ν0 (ΓL2 ηL Γ A) (.forallE (ihL P) (codL ηL A P))
            (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj) γ a0) T)))
          ((MR hm hi ρL).app ((MR hm hi ρL).app (minsv 0 ⟨0 + 1, hc⟩) a0) T))
          (.app (.app sv va) vt) := by
        refine compR_app ρL C1.1 ⟨vt, hvt.1.1⟩ (fun wf wt' hwf hwt' => ?_)
        obtain rfl := Test.LBEval.deterministic hwt' hvt.1.1
        obtain ⟨-, hrf⟩ := C1.2 wf hwf
        exact comp_app_val (S := SR hm hi ρL) hE HS (hΓL1 hΓ hA) (listT_typed hl (hA1 hΓ hA))
          (piL2_typed hl hΓ hA hP) hl2 hγ1 hrf hvt hrT
      have D3 : CompR ρL ((SR hm hi ρL).RelO ((MR hm hi ρL).decode
          (den E (MR hm hi ρL) H ν0 (ΓL3 ηL Γ A P) (codL ηL A P)
            (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj) γ a0) T) IH)))
          ((MR hm hi ρL).app ((MR hm hi ρL).app ((MR hm hi ρL).app (minsv 0 ⟨0 + 1, hc⟩) a0) T) IH))
          (.app (.app (.app sv va) vt) (.app (fixL zv sv) vt)) := by
        refine compR_app ρL D2.1 CI'.1 (fun wf wI hwf hwI => ?_)
        obtain ⟨-, hrf⟩ := D2.2 wf hwf
        obtain ⟨hvI, hrI⟩ := CI'.2 wI hwI
        refine comp_app_val (S := SR hm hi ρL) hE HS (hΓL2 hl hΓ hA) (ihL_typed hl hΓ hA hP)
          (codL_typed hl hΓ hA hP) hl0 hγ2 hrf hvI ?_
        rw [hdI, hT, hIH]
        exact hrI
      have hA2' := hA2 hl hΓ hA
      have hA1' := hA1 hΓ hA
      have hdC : den E (MR hm hi ρL) H ν0 (ΓL3 ηL Γ A P) (codL ηL A P)
          (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρL).Obj) γ a0) T) IH) =
          (MR hm hi ρL).app (den E (MR hm hi ρL) H ν0 Γ P γ)
            (Block.ctorVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
              (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) 0 ⟨0 + 1, hc⟩ fv
              (Block.recFieldVals E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
                (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) ⟨0, iv⟩
                ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch)) := by
        simp only [codL, den_app, consT, den_ctor]
        rw [den_wk hE (hΓL2 hl hΓ hA) (s := ihL P) ⟨_, ihL_typed hl hΓ hA hP⟩ hP2,
          den_wk hE (hΓL1 hΓ hA) (s := listT ηL A.wk) ⟨_, listT_typed hl hA1'⟩ hP1,
          den_wk hE hΓ (s := A) ⟨_, hA⟩ hP, hHc]
        congr 1
        congr 1
        · funext i; exact i.elim0
        · funext p
          fin_cases p
          show den E (MR hm hi ρL) H ν0 (ΓL3 ηL Γ A P) A.wk.wk.wk _ = _
          rw [den_wk hE (hΓL2 hl hΓ hA) (s := ihL P) ⟨_, ihL_typed hl hΓ hA hP⟩ hA2',
            den_wk hE (hΓL1 hΓ hA) (s := listT ηL A.wk) ⟨_, listT_typed hl hA1'⟩ hA1',
            den_wk hE hΓ (s := A) ⟨_, hA⟩ hA]
        · funext f
          fin_cases f
          simp [den_var, Fin.snoc, a0]
        · funext f
          fin_cases f
          simp [den_var, Fin.snoc, T]
      refine compR_fwd (fun r hr => ev_fnL_cons hzc hsc hva.1 hva.2 hvt.1 hvt.2 hr) ?_
      refine compR_mono ρL (fun w hw => ?_) D3
      rw [hdC] at hw
      rw [htv]
      erw [Block.recVal_sup]
      exact hw
    · exact absurd hc (by simp)

end Claim

/-! ## The recursor node -/

section Recr

universe u

open NaturalModel.Struct3.BlockKB (MR SR)
open CaseTrees.Rec (listParamType)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρL)}
  {W : TreeRelK (MR hm hi ρL) LBTerm}
  (hsA : ∀ us pv x, (SKL hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρL) H₀ listBlock us pv x))
  (hE₀ : EnvWF E₀) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρL) H₀ us)
  (hWL' : ∀ us pv xi t v, W E₀ H₀ listBlock us pv xi t v ↔ RLt hm hi t v)
  {H : HeadSem ζ (MR hm hi ρL)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρL) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηL s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρL) H₀ listBlock us pv (SKL hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηL 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρL) H₀ listBlock us pv (SKL hm hi W) 0 iv)
  (hHr : ∀ us u pv mv mins iv maj, H.recr ηL 0 us u pv mv mins iv maj =
    recrVal (SKL hm hi W) ζ₀ E₀ H₀ listSig listBlock 0 us u pv mv mins iv maj)
  {Ep : ErParams ζ}
  (hEpr : ∀ s ms m, Ep.recr ηL s ms m = mkApps recHL (ms ++ m :: List.nil))

set_option Elab.async false in
include hsA hE₀ HS₀ hWL' hE HS hl hHc hHi hHr hEpr in
/-- **The recursor of `List` is realised by the canonical λ□ fixpoint.** The node may have
arguments convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrL {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin listSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin listSig.nparams → Expr ζ 0 n} {ms : Fin listSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin listSig.nsorts) → Fin (listSig.nctors s) → Expr ζ 0 n}
    {is : Fin (listSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get ηL).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηL).block.motiveType ηL ls ps l s)
    (hmaj : E[Γ] ⊢ maj : .ind ηL s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηL s ls l ps' ms' mins' is' maj' ≡ .recr ηL s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηL).block.caseFnType ηL ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηL s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi ρL) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηL).block.caseFnType ηL ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρL) Ep (canonPf E) Γ maj' (.ind ηL s ls ps is)) :
    Real E H (SR hm hi ρL) Ep (canonPf E) Γ (.recr ηL s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl0 : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl0
  have hp : canonPf E Γ (.recr ηL s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl0
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : is = Fin.elim0 := funext fun i => i.elim0
  obtain ⟨A, rfl⟩ : ∃ A, ps = ![A] := ⟨ps 0, funext fun i => by fin_cases i; rfl⟩
  have hA : E[Γ] ⊢ A : .sort (.succ .zero) := by
    have h := hps 0; rw [hl, listParamType] at h; exact h
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      erS Ep (canonPf E) Γ (mins' 0 0) :: erS Ep (canonPf E) Γ (mins' 0 1) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL, hEpr]
  change Comp (SR hm hi ρL) _ _ (substl σ (.app (.app (.app recHL (erS Ep (canonPf E) Γ (mins' 0 0)))
    (erS Ep (canonPf E) Γ (mins' 0 1))) (erS Ep (canonPf E) Γ maj')))
  rw [substl_app, substl_app, substl_app, substl_closed _ _ rfl]
  obtain ⟨zv, hzv⟩ := (ihmins 0 0 γ σ hσ).1
  obtain ⟨hZv, hZr⟩ := (ihmins 0 0 γ σ hσ).2 zv hzv
  obtain ⟨sv, hsv⟩ := (ihmins 0 1 γ σ hσ).1
  obtain ⟨hSv, hSr⟩ := (ihmins 0 1 γ σ hσ).2 sv hsv
  obtain ⟨w, hw'⟩ := (ihmaj γ σ hσ).1
  obtain ⟨-, hwr⟩ := (ihmaj γ σ hσ).2 w hw'
  rw [(snd hE HS hΓ hmaj' hγ).1] at hwr
  have hdec : (MR hm hi ρL).decode (den E (MR hm hi ρL) H ν0 Γ
      (.ind ηL 0 Fin.elim0 ![A] Fin.elim0) γ) =
      ⟨1, (SKL hm hi W).codeK (hsA Fin.elim0 (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ)
        ⟨0, Fin.elim0⟩)⟩ :=
    decode_L hm hi hsA hHi A γ Fin.elim0
  rw [hdec] at hwr
  obtain ⟨y, hy, hry⟩ := hwr
  set t := ((SKL hm hi W).codeKEquiv (hsA Fin.elim0 (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ)
    ⟨0, Fin.elim0⟩)) y with ht
  have hyt : (MR hm hi ρL).enc _ y =
      (MR hm hi ρL).enc ⟨1, (SKL hm hi W).codeK (hsA Fin.elim0
        (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) ⟨0, Fin.elim0⟩)⟩
        (((SKL hm hi W).codeKEquiv (hsA Fin.elim0 (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ)
          ⟨0, Fin.elim0⟩)).symm t) := by
    rw [ht, Equiv.symm_apply_apply]
  have hwt : RLt hm hi t w := (hWL' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y w).1 hry)
  have hmt : E[Γ] ⊢ ms 0 : .forallE (listT ηL A) (.sort l) := by
    have h := hms 0; rw [hl, motiveTypeL] at h; exact h
  have hZ : Val ρL zv ∧ (SR hm hi ρL).RelO ((MR hm hi ρL).decode
      (den E (MR hm hi ρL) H ν0 Γ (.app (ms 0) (nilT ηL A)) γ))
      (den E (MR hm hi ρL) H ν0 Γ (mins 0 0) γ) zv := by
    refine ⟨hZv, ?_⟩
    have h := hZr
    have e : (E.get ηL).block.caseFnType ηL Fin.elim0 ![A] ms 0 0 = .app (ms 0) (nilT ηL A) := by
      rw [hl, show ms = fun _ => ms 0 from funext fun i => by fin_cases i; rfl, caseFnTypeL_nil]
    rw [e, (snd hE HS hΓ (hmins' 0 0) hγ).1] at h
    exact h
  have hS : Val ρL sv ∧ (SR hm hi ρL).RelO ((MR hm hi ρL).decode (den E (MR hm hi ρL) H ν0 Γ
      (.forallE A (.forallE (listT ηL A.wk) (.forallE (ihL (ms 0)) (codL ηL A (ms 0))))) γ))
      (den E (MR hm hi ρL) H ν0 Γ (mins 0 1) γ) sv := by
    refine ⟨hSv, ?_⟩
    have h := hSr
    have e : (E.get ηL).block.caseFnType ηL Fin.elim0 ![A] ms 0 1 =
        .forallE A (.forallE (listT ηL A.wk) (.forallE (ihL (ms 0)) (codL ηL A (ms 0)))) := by
      rw [hl, show ms = fun _ => ms 0 from funext fun i => by fin_cases i; rfl, caseFnTypeL_cons]
    rw [e, (snd hE HS hΓ (hmins' 0 1) hγ).1] at h
    exact h
  have C := rec_claimL hl hm hi hsA hE₀ HS₀ hWL' hE HS hHc hHi hΓ hl0 hA hmt hγ
    (minsv := fun s c => den E (MR hm hi ρL) H ν0 Γ (mins s c) γ) hZv.2 hSv.2 hZ hS t w hwt
  have C' := compR_fwd (fun r hr => ev_fixL_app hZv.2 hSv.2 (ev_headL hZv.2 hSv.2 hzv hsv)
    hw' hr) C
  have hv : den E (MR hm hi ρL) H ν0 Γ (.recr ηL 0 Fin.elim0 l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
        (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi ρL) H ν0 Γ (mins s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, ← hy, hyt, hHr, ← treeVal_eqL hm hi hsA t]
    have e1 : (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0) = Fin.elim0 :=
      funext fun i => i.elim0
    have e2 : (fun p => den E (MR hm hi ρL) H ν0 Γ ((![A] : Fin 1 → Expr ζ 0 n) p) γ) =
      fun _ => den E (MR hm hi ρL) H ν0 Γ A γ := funext fun i => by fin_cases i; rfl
    have e3 : (fun p => den E (MR hm hi ρL) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ) =
      Fin.elim0 := funext fun i => i.elim0
    simp only [e1, e2, e3]
    exact Block.recrVal_treeVal (level_l Fin.elim0) (fun x => hsA _ _ x) _ _ _ 0 _ t
  have hT : (MR hm hi ρL).decode (den E (MR hm hi ρL) H ν0 Γ
      (Inductive.motiveResult (ms 0) Fin.elim0 maj) γ) =
      (MR hm hi ρL).decode ((MR hm hi ρL).app (den E (MR hm hi ρL) H ν0 Γ (ms 0) γ)
        (Block.treeVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
          (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) _ t)) := by
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app]
    rw [← hy, hyt, ← treeVal_eqL hm hi hsA t]
  unfold Comp
  rw [hv, hT]
  exact C'

end Recr

end NaturalModel.Struct3.SK.LB
