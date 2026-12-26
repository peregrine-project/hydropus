import NaturalModel.Struct3.SK.WRec

/-!
# The recursor of `W` realised

Typings of the minor premises of `W.rec`, and the claim along trees: the unfolded λ□ fixpoint
applied to a realizer of a tree realises the value of the recursor at that tree.
-/

namespace NaturalModel.Struct3.SK.WB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηW : Head ζ (.inductive wSig)}
  (hw : (E.get ηW).block = wBlock ηB)

include hw in
theorem caseFnType_leafW {n : Nat} (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηW).block.caseFnType ηW Fin.elim0 Fin.elim0 ms 0 0 = .app (ms 0) (mL ηW) := by
  rw [hw]
  show (wBlock (ζ := ζ) ηB).caseType ηW Fin.elim0 Fin.elim0 ms 0 0 = _
  simp only [Inductive.caseType, Inductive.motiveResult, Expr.apps_zero, mL]
  congr 1
  congr 1 <;> funext i <;> exact i.elim0

include hw in
theorem caseFnType_nodeW {n : Nat} (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηW).block.caseFnType ηW Fin.elim0 Fin.elim0 ms 0 1 =
      .forallE (.forallE (mB ηB) (mW ηW))
        (.forallE (.forallE (mB ηB) (.app (ms 0).wk.wk
            (.app (.var (Fin.castSucc (Fin.last n))) (.var (Fin.last (n + 1))))))
          (.app (ms 0).wk.wk (.ctor ηW 0 1 Fin.elim0 Fin.elim0 Fin.elim0
            (fun _ => .var (Fin.castSucc (Fin.last n)))))) := by
  rw [hw]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    mB, mW, RecField.instantiatedIndices, Ctx.substN, Ctx.instL, InstLevel.inst, Expr.instL,
    Expr.subst, Expr.rename]
  exact Fin.ext (by simp)

/-! ## Typings under the binders of the minor of `node` -/

section Typings

variable (hb : (E.get ηB).block = bBlock)
variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hmt : E[Γ] ⊢ m : .forallE (mW ηW) (.sort l))
include hw hb hΓ hmt

abbrev FTW (ηB : Head ζ (.inductive bSig)) (ηW : Head ζ (.inductive wSig)) {k : Nat} :
    Expr ζ 0 k := .forallE (mB ηB) (mW ηW)
abbrev ΓW1 (ηB : Head ζ (.inductive bSig)) (ηW : Head ζ (.inductive wSig)) (Γ : Ctx ζ 0 0 n) :
    Ctx ζ 0 0 (n + 1) := Γ.snoc (FTW ηB ηW)
abbrev ihTW (ηB : Head ζ (.inductive bSig)) (m : Expr ζ 0 n) : Expr ζ 0 (n + 1) :=
  .forallE (mB ηB) (.app m.wk.wk (.app (.var (Fin.castSucc (Fin.last n))) (.var (Fin.last (n + 1)))))
abbrev ΓW2 (ηB : Head ζ (.inductive bSig)) (ηW : Head ζ (.inductive wSig)) (Γ : Ctx ζ 0 0 n)
    (m : Expr ζ 0 n) : Ctx ζ 0 0 (n + 2) := (ΓW1 ηB ηW Γ).snoc (ihTW ηB m)
abbrev codW (ηW : Head ζ (.inductive wSig)) (m : Expr ζ 0 n) : Expr ζ 0 (n + 2) :=
  .app m.wk.wk (.ctor ηW 0 1 Fin.elim0 Fin.elim0 Fin.elim0
    (fun _ => .var (Fin.castSucc (Fin.last n))))

omit hw hb hΓ hmt in
theorem mW_inst {k : Nat} (a : Expr ζ 0 k) : (mW ηW : Expr ζ 0 (k + 1)).inst a = mW ηW := by
  simp only [mW, Expr.inst, Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

omit hmt in
theorem FTW_typed {k : Nat} {Δ : Ctx ζ 0 0 k} :
    E[Δ] ⊢ (FTW ηB ηW : Expr ζ 0 k) : .sort (.imax (.succ .zero) (.succ .zero)) :=
  .forallEDF (indB_typed hb) (mW_typed hw) (mW_typed hw)

omit hmt in
theorem hΓW1 : E[ΓW1 ηB ηW Γ] ⊢ ok := hΓ.snoc ⟨_, FTW_typed hw hb hΓ⟩

omit hmt in
theorem varF1_typed : E[ΓW1 ηB ηW Γ] ⊢ (.var (Fin.last n) : Expr ζ 0 (n + 1)) : FTW ηB ηW := by
  refine EraseProof.Test.NV1.var_of_get (hΓW1 hw hb hΓ) (Fin.last n) ?_
  simp [Ctx.get, mB, mW, Expr.wk, Expr.wkFrom]

theorem ihBodyW_typed : E[(ΓW1 ηB ηW Γ).snoc (mB ηB)] ⊢ (.app m.wk.wk (.app
    (.var (Fin.castSucc (Fin.last n))) (.var (Fin.last (n + 1)))) : Expr ζ 0 (n + 2)) : .sort l := by
  have hΓb : E[(ΓW1 ηB ηW Γ).snoc (mB ηB)] ⊢ ok := (hΓW1 hw hb hΓ).snoc ⟨_, indB_typed hb⟩
  have hf : E[(ΓW1 ηB ηW Γ).snoc (mB ηB)] ⊢
      (.var (Fin.castSucc (Fin.last n)) : Expr ζ 0 (n + 2)) : FTW ηB ηW := by
    refine EraseProof.Test.NV1.var_of_get hΓb _ ?_
    simp [Ctx.get, mB, mW, Expr.wk, Expr.wkFrom]
  have hbv : E[(ΓW1 ηB ηW Γ).snoc (mB ηB)] ⊢ (.var (Fin.last (n + 1)) : Expr ζ 0 (n + 2)) :
      mB ηB := by
    refine EraseProof.Test.NV1.var_of_get hΓb _ ?_
    simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]
  have hfb : E[(ΓW1 ηB ηW Γ).snoc (mB ηB)] ⊢
      (.app (.var (Fin.castSucc (Fin.last n))) (.var (Fin.last (n + 1))) : Expr ζ 0 (n + 2)) :
      mW ηW := by
    have h := Defeq.appDF (indB_typed hb) (mW_typed hw) hf hbv
      (by rw [mW_inst]; exact mW_typed hw)
    rw [mW_inst] at h
    exact h
  have hw2 := (hmt.wk (FTW ηB ηW)).wk (mB ηB)
  have hw2' : E[(ΓW1 ηB ηW Γ).snoc (mB ηB)] ⊢ m.wk.wk : .forallE (mW ηW) (.sort l) := by
    convert hw2 using 1; simp [mW, Expr.wk, Expr.wkFrom]
  have happ := Defeq.appDF (l₂ := l.succ) (mW_typed hw) (Defeq.sortDF (l := l)) hw2' hfb
    (by simpa [Expr.inst, Expr.subst] using
      (Defeq.sortDF (l := l) (Γ := (ΓW1 ηB ηW Γ).snoc (mB ηB)) (E := E)))
  have happ' : E[(ΓW1 ηB ηW Γ).snoc (mB ηB)] ⊢ (.app m.wk.wk (.app (.var (Fin.castSucc (Fin.last n)))
      (.var (Fin.last (n + 1)))) : Expr ζ 0 (n + 2)) : .sort l := by
    simpa [Expr.inst, Expr.subst] using happ
  exact happ'

theorem ihTW_typed : E[ΓW1 ηB ηW Γ] ⊢ ihTW ηB m : .sort (.imax (.succ .zero) l) :=
  .forallEDF (indB_typed hb) (ihBodyW_typed hw hb hΓ hmt) (ihBodyW_typed hw hb hΓ hmt)

theorem hΓW2 : E[ΓW2 ηB ηW Γ m] ⊢ ok := (hΓW1 hw hb hΓ).snoc ⟨_, ihTW_typed hw hb hΓ hmt⟩

theorem codW_typed : E[ΓW2 ηB ηW Γ m] ⊢ codW ηW m : .sort l := by
  have hf : E[ΓW2 ηB ηW Γ m] ⊢ (.var (Fin.castSucc (Fin.last n)) : Expr ζ 0 (n + 2)) :
      .forallE (mB ηB) (mW ηW) := by
    refine EraseProof.Test.NV1.var_of_get (hΓW2 hw hb hΓ hmt) _ ?_
    simp [Ctx.get, mB, mW, Expr.wk, Expr.wkFrom]
  have hc : E[ΓW2 ηB ηW Γ m] ⊢ (.ctor ηW 0 1 Fin.elim0 Fin.elim0 Fin.elim0
      (fun _ => .var (Fin.castSucc (Fin.last n))) : Expr ζ 0 (n + 2)) : mW ηW := by
    have h := mNd_typed hw hb hf
    have e : (.ctor ηW 0 1 Fin.elim0 Fin.elim0 Fin.elim0
        (fun _ => .var (Fin.castSucc (Fin.last n))) : Expr ζ 0 (n + 2)) =
        mNd ηW (.var (Fin.castSucc (Fin.last n))) := by
      unfold mNd; congr 1; funext i; fin_cases i; rfl
    rw [e]; exact h
  have hw2 := (hmt.wk (FTW ηB ηW)).wk (ihTW ηB m)
  have hw2' : E[ΓW2 ηB ηW Γ m] ⊢ m.wk.wk : .forallE (mW ηW) (.sort l) := by
    convert hw2 using 1; simp [mW, Expr.wk, Expr.wkFrom]
  have h := Defeq.appDF (l₂ := l.succ) (mW_typed hw) (Defeq.sortDF (l := l)) hw2' hc
    (by simpa [Expr.inst, Expr.subst] using (Defeq.sortDF (l := l) (Γ := ΓW2 ηB ηW Γ m) (E := E)))
  simpa [codW, Expr.inst, Expr.subst] using h

theorem piW_typed : E[ΓW1 ηB ηW Γ] ⊢ .forallE (ihTW ηB m) (codW ηW m) :
    .sort (.imax (.imax (.succ .zero) l) l) :=
  .forallEDF (ihTW_typed hw hb hΓ hmt) (codW_typed hw hb hΓ hmt) (codW_typed hw hb hΓ hmt)

end Typings

/-! ## Semantic lemmas -/

section Sem

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- Application of an abstraction to a member of its domain, when the body maps the domain into
types of one level. -/
theorem app_lam {M : StructModel.{u}} (A : M.Ty) {l : Nat} (hl : l ≠ 0) (body : M.Obj → M.Obj)
    (hmem : ∀ x : M.Elt A, ∃ c : M.U l, M.Mem (body (M.enc A x)) ⟨l, c⟩) (x : M.Elt A) :
    M.app (M.lam A l body) (M.enc A x) = body (M.enc A x) := by
  choose B hB using hmem
  choose g hg using hB
  rw [M.lam_eq A hl B g (fun y => (hg y).symm), M.app_enc A hl B g x, hg x]

variable {H : HeadSem ζ (MR hm hi ρW)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρW) H ν0)
include hE HS

/-- **A realizer of an abstraction**: a closed value that maps realizers of the domain to
computations of realizers of the body. -/
theorem relO_lam {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (hl : l₂.eval ν0 ≠ 0) {γ : Fin n → (MR hm hi ρW).Obj}
    (hγ : CtxVal E (MR hm hi ρW) H ν0 Γ γ) {body : (MR hm hi ρW).Obj → (MR hm hi ρW).Obj}
    {A : (MR hm hi ρW).Ty} (hA : A = (MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ t γ))
    {L : Nat} (hL : L = l₂.eval ν0) {v : LBTerm} (hv : Val ρW v)
    (hmem : ∀ x : (MR hm hi ρW).Elt ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ t γ)),
      (MR hm hi ρW).Mem (body ((MR hm hi ρW).enc _ x)) ((MR hm hi ρW).decode
        (den E (MR hm hi ρW) H ν0 (Γ.snoc t) t'
          (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ ((MR hm hi ρW).enc _ x)))))
    (hb : ∀ x vx, Val ρW vx →
      (SR hm hi ρW).RelO ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ t γ)) x vx →
      CompR ρW ((SR hm hi ρW).RelO ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 (Γ.snoc t) t'
        (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ x))) (body x)) (.app v vx)) :
    (SR hm hi ρW).RelO ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ (.forallE t t') γ))
      ((MR hm hi ρW).lam A L body) v := by
  subst hA hL
  have hΓt := hΓ.snoc ⟨_, ht⟩
  have hd := fun x => decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ x)
  have hmem' := fun x => (hd x) ▸ hmem x
  choose g hg using hmem'
  rw [(MR hm hi ρW).lam_eq _ hl _ g (fun x => (hg x).symm), den_forallE_eq hE hΓt ht',
    (MR hm hi ρW).decode_tyVal]
  refine (SR hm hi ρW).relO_enc.2 (((SR hm hi ρW).rel_pi _ _ hl _ _).2 ⟨hv, fun x vx hvx hrx => ?_⟩)
  rw [ModelCore.piElt, ((MR hm hi ρW).piEquiv _ _).apply_symm_apply]
  have C := hb _ vx hvx ((SR hm hi ρW).relO_enc.2 hrx)
  rw [hd x, ← hg x] at C
  exact compR_mono ρW (fun w hw => (SR hm hi ρW).relO_enc.1 hw) C

/-- Membership of an abstraction in a `Π` type. -/
theorem mem_lam {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) {γ : Fin n → (MR hm hi ρW).Obj}
    (hγ : CtxVal E (MR hm hi ρW) H ν0 Γ γ) {body : (MR hm hi ρW).Obj → (MR hm hi ρW).Obj}
    {A : (MR hm hi ρW).Ty} (hA : A = (MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ t γ))
    {L : Nat} (hL : L = l₂.eval ν0)
    (hmem : ∀ x : (MR hm hi ρW).Elt ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ t γ)),
      (MR hm hi ρW).Mem (body ((MR hm hi ρW).enc _ x)) ((MR hm hi ρW).decode
        (den E (MR hm hi ρW) H ν0 (Γ.snoc t) t'
          (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ ((MR hm hi ρW).enc _ x))))) :
    (MR hm hi ρW).Mem ((MR hm hi ρW).lam A L body)
      ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ (.forallE t t') γ)) := by
  subst hA hL
  have hΓt := hΓ.snoc ⟨_, ht⟩
  have hd := fun x => decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ x)
  rw [den_forallE_eq hE hΓt ht', (MR hm hi ρW).decode_tyVal]
  exact (MR hm hi ρW).lam_mem _ _ fun x => (hd x) ▸ hmem x

/-- Membership of an application. -/
theorem mem_app {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) {γ : Fin n → (MR hm hi ρW).Obj}
    (hγ : CtxVal E (MR hm hi ρW) H ν0 Γ γ) {f a : (MR hm hi ρW).Obj}
    (hf : (MR hm hi ρW).Mem f ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ (.forallE t t') γ)))
    (ha : (MR hm hi ρW).Mem a ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ t γ))) :
    (MR hm hi ρW).Mem ((MR hm hi ρW).app f a) ((MR hm hi ρW).decode
      (den E (MR hm hi ρW) H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ a))) := by
  have hΓt := hΓ.snoc ⟨_, ht⟩
  obtain ⟨x, rfl⟩ := ha
  rw [den_forallE_eq hE hΓt ht', (MR hm hi ρW).decode_tyVal] at hf
  rw [decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ x)]
  exact (MR hm hi ρW).app_mem x hf

end Sem

/-! ## Values of the recursor of `W` at trees -/

section RecVal

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρW)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρW) LBTerm}
  (hsA : ∀ us pv x, (SKW hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x))

include hsA in
theorem hS_W (us : Fin 0 → ℕ) (pv : Fin 0 → (MR hm hi ρW).Obj) :
    ∀ k, (wBlock ηB₀).level.eval us = k + 1 → ∀ x,
      (SKW hm hi W).Small k (Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x) := by
  intro k hk x
  obtain rfl : k = 0 := by rw [level_w] at hk; omega
  exact hsA us pv x

include hsA in
theorem treeVal_eqW {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρW).Obj}
    {x : IdxSet (MR hm hi ρW) wSig} (t : Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x) :
    Block.treeVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) x t =
      (MR hm hi ρW).enc ⟨1, (SKW hm hi W).codeK (hsA us pv x)⟩
        (((SKW hm hi W).codeKEquiv (hsA us pv x)).symm t) := by
  unfold Block.treeVal
  rw [level_w]
  dsimp only
  rw [dif_pos (fun y => hsA us pv y)]

variable {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρW).Obj} (u : ℕ)
  (mins : (s : Fin wSig.nsorts) → Fin (wSig.nctors s) → (MR hm hi ρW).Obj)

theorem recVal_leafW {x : IdxSet (MR hm hi ρW) wSig} (hc : 0 < 2)
    (fv : Fin 0 → (MR hm hi ρW).Obj) (hfv)
    (ch : (b : Block.Pos E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x ⟨⟨0, hc⟩, fv, hfv⟩) →
      Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv
        (Block.src E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x ⟨⟨0, hc⟩, fv, hfv⟩ b)) :
    Block.recVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) u mins x
      (.sup x ⟨⟨0, hc⟩, fv, hfv⟩ ch) = mins x.1 ⟨0, hc⟩ := rfl

theorem recVal_nodeW {x : IdxSet (MR hm hi ρW) wSig} (hc : 1 < 2)
    (fv : Fin 0 → (MR hm hi ρW).Obj) (hfv)
    (ch : (b : Block.Pos E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x ⟨⟨1, hc⟩, fv, hfv⟩) →
      Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv
        (Block.src E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x ⟨⟨1, hc⟩, fv, hfv⟩ b)) :
    Block.recVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) u mins x
      (.sup x ⟨⟨1, hc⟩, fv, hfv⟩ ch) =
      (MR hm hi ρW).app ((MR hm hi ρW).app (mins x.1 ⟨1, hc⟩)
        (Block.recFieldVals E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) x
          ⟨⟨1, hc⟩, fv, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩))
        (Block.ihVals E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv u x ⟨⟨1, hc⟩, fv, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) u mins _
            (ch b)) ⟨0, Nat.zero_lt_one⟩) := by
  erw [Block.recVal_sup]
  rfl

open Classical in
/-- The value of the field of `node` rebuilt from the children: an abstraction over `B`. -/
theorem recFieldVals_W (iv : Fin 0 → (MR hm hi ρW).Obj) (hc : 1 < 2)
    (fv : Fin 0 → (MR hm hi ρW).Obj) (hfv)
    (ch : (b : Block.Pos E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩) →
      Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv
        (Block.src E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ b)) :
    Block.recFieldVals E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) ⟨0, iv⟩
      ⟨⟨1, hc⟩, fv, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ =
    (MR hm hi ρW).lam ((MR hm hi ρW).decode (den E₀ (MR hm hi ρW) H₀ us
        (Block.fieldCtx (wBlock ηB₀) 0 ⟨1, hc⟩ ++ (Ctx.nil : Ctx ζ₀ 0
          (wSig.nparams + (wSig.ctors 0 ⟨1, hc⟩).nfields)
          (wSig.nparams + (wSig.ctors 0 ⟨1, hc⟩).nfields + 0))) (mB ηB₀)
        (Fin.append (Fin.append pv fv) Fin.elim0))) ((wBlock ηB₀).level.eval us)
      (fun x => if h : CtxVal E₀ (MR hm hi ρW) H₀ us (Block.fieldCtx (wBlock ηB₀) 0 ⟨1, hc⟩ ++
            (((wBlock ηB₀).ctors 0 ⟨1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).tele)
            (Fin.append (Fin.append pv fv) (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) Fin.elim0 x))
        then Block.treeVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) _
          (ch ⟨⟨0, Nat.zero_lt_one⟩, Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) Fin.elim0 x, h⟩)
        else none) := by
  unfold Block.recFieldVals
  erw [lamLv_snoc, lamLv_nil]
  rfl

open Classical in
/-- The value of the induction hypothesis of `node`: an abstraction over `B`. -/
theorem ihVals_W (iv : Fin 0 → (MR hm hi ρW).Obj) (hc : 1 < 2)
    (fv : Fin 0 → (MR hm hi ρW).Obj) (hfv)
    (ih : Block.Pos E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ →
      (MR hm hi ρW).Obj) :
    Block.ihVals E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv u ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ ih
      ⟨0, Nat.zero_lt_one⟩ =
    (MR hm hi ρW).lam ((MR hm hi ρW).decode (den E₀ (MR hm hi ρW) H₀ us
        (Block.fieldCtx (wBlock ηB₀) 0 ⟨1, hc⟩ ++ (Ctx.nil : Ctx ζ₀ 0
          (wSig.nparams + (wSig.ctors 0 ⟨1, hc⟩).nfields)
          (wSig.nparams + (wSig.ctors 0 ⟨1, hc⟩).nfields + 0))) (mB ηB₀)
        (Fin.append (Fin.append pv fv) Fin.elim0))) u
      (fun x => if h : CtxVal E₀ (MR hm hi ρW) H₀ us (Block.fieldCtx (wBlock ηB₀) 0 ⟨1, hc⟩ ++
            (((wBlock ηB₀).ctors 0 ⟨1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).tele)
            (Fin.append (Fin.append pv fv) (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) Fin.elim0 x))
        then ih ⟨⟨0, Nat.zero_lt_one⟩, Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) Fin.elim0 x, h⟩
        else none) := by
  unfold Block.ihVals
  erw [lamLv_snoc, lamLv_nil]
  rfl

end RecVal

/-! ## The claim along trees -/

section Claim

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρW)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρW) LBTerm}
  (hsA : ∀ us pv x, (SKW hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x))
  (hE₀ : EnvWF E₀) (hI₀ : InductiveWF E₀ (wBlock ηB₀))
  (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρW) H₀ us)
  (hWW' : ∀ us pv xi t v, W E₀ H₀ (wBlock ηB₀) us pv xi t v ↔
    RWt hm hi (H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0) t v)
  {H : HeadSem ζ (MR hm hi ρW)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρW) H ν0)
  (hb : (E.get ηB).block = bBlock)
  (hHc : ∀ s c us pv fv rv, H.ctor ηW s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηW 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) 0 iv)
  (hHB : ∀ us pv iv, H.ind ηB 0 us pv iv = H₀.ind ηB₀ 0 us pv iv)
  {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hl : l.eval ν0 ≠ 0) (hmt : E[Γ] ⊢ m : .forallE (mW ηW) (.sort l))
  {γ : Fin n → (MR hm hi ρW).Obj} (hγ : CtxVal E (MR hm hi ρW) H ν0 Γ γ)
  {minsv : (s : Fin 1) → Fin (wSig.nctors s) → (MR hm hi ρW).Obj} {zv sv : LBTerm}
  (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
  (hZ : Val ρW zv ∧ (SR hm hi ρW).RelO
    ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ (.app m (mL ηW)) γ)) (minsv 0 0) zv)
  (hS : Val ρW sv ∧ (SR hm hi ρW).RelO ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ
    (.forallE (FTW ηB ηW) (.forallE (ihTW ηB m) (codW ηW m))) γ)) (minsv 0 1) sv)
include hsA hE₀ hI₀ HS₀ hWW' hE HS hw hb hHc hHi hHB hΓ hl hmt hγ hzc hsc hZ hS

set_option Elab.async false in
/-- **The recursor of `W` along trees**: the value of the recursor at a tree is a member of the
motive at the tree, and the unfolded λ□ fixpoint applied to a realizer of the tree realises it. -/
theorem rec_claimW :
    ∀ {x : IdxSet (MR hm hi ρW) wSig}
      (t : Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 x),
      (MR hm hi ρW).Mem (Block.recVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0
          (SKW hm hi W) (l.eval ν0) minsv x t)
        ((MR hm hi ρW).decode ((MR hm hi ρW).app (den E (MR hm hi ρW) H ν0 Γ m γ)
          (Block.treeVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W) x t))) ∧
      ∀ v, RWt hm hi (H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0) t v →
        CompR ρW ((SR hm hi ρW).RelO ((MR hm hi ρW).decode ((MR hm hi ρW).app
          (den E (MR hm hi ρW) H ν0 Γ m γ)
          (Block.treeVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W) x t)))
          (Block.recVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0
            (SKW hm hi W) (l.eval ν0) minsv x t)) (.app (fnW zv sv) v) := by
  intro x t
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    -- the value of the tree is the value of its constructor
    have htv := (Block.ctorVal_recFieldVals (S := SKW hm hi W) (hS_W hm hi hsA Fin.elim0 Fin.elim0)
      ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch
      (Block.appChain_recFieldVals hE₀ hI₀ (HS₀ _) (hS_W hm hi hsA Fin.elim0 Fin.elim0) _ _ ch)).symm
    rcases c with _ | _ | c
    · -- `leaf`
      have hL := htv.trans (show _ = den E (MR hm hi ρW) H ν0 Γ (mL ηW) γ by
        rw [mL, den_ctor, hHc]
        congr 1 <;> funext i <;> exact i.elim0)
      have hZ2 := hZ.2
      rw [den_app, ← hL] at hZ2
      refine ⟨(SR hm hi ρW).relO_mem hZ2, fun v hv => ?_⟩
      obtain rfl : v = .construct iidW 0 List.nil := hv.2.1 rfl
      have hev := ev_fnW_leaf hzc hsc (sv := sv) hZ.1.1
      refine ⟨⟨zv, hev⟩, fun r hr => ?_⟩
      rw [Test.LBEval.deterministic hr hev]
      exact ⟨hZ.1, hZ2⟩
    · -- `node`
      classical
      have hS0 := hS_W hm hi hsA (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → (MR hm hi ρW).Obj)
      have happ := Block.appChain_recFieldVals hE₀ hI₀ (HS₀ _) hS0 ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ ch
      have hTB : ∀ {k : Nat} {Δ : Ctx ζ 0 0 k} {δ : Fin k → (MR hm hi ρW).Obj},
          den E (MR hm hi ρW) H ν0 Δ (mB ηB) δ = H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0 := by
        intro k Δ δ
        simp only [mB, den_ind]
        rw [hHB]
        congr 1 <;> funext i <;> exact i.elim0
      have hcv : ∀ b, (MR hm hi ρW).Mem b
          ((MR hm hi ρW).decode (H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0)) →
          CtxVal E₀ (MR hm hi ρW) H₀ Fin.elim0 (Block.fieldCtx (wBlock ηB₀) 0 ⟨1, hc⟩ ++
            (((wBlock ηB₀).ctors 0 ⟨1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).tele)
            (Fin.append (Fin.append Fin.elim0 fv)
              (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) Fin.elim0 b)) := by
        intro b hb
        have e2 : Fin.append (Fin.append (Fin.elim0 : Fin 0 → (MR hm hi ρW).Obj) fv)
            (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) Fin.elim0 b) =
            Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) (Fin.elim0 : Fin 0 → (MR hm hi ρW).Obj) b := by
          funext i; fin_cases i; rfl
        have key : CtxVal E₀ (MR hm hi ρW) H₀ Fin.elim0 ((Ctx.nil : Ctx ζ₀ 0 0 0).snoc (mB ηB₀))
            (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) (Fin.elim0 : Fin 0 → (MR hm hi ρW).Obj) b) := by
          refine ctxVal_init.2 ⟨trivial, ?_⟩
          convert hb using 2
          simp only [mB, den_ind]
          congr 1 <;> funext i <;> exact i.elim0
        convert key using 1
        all_goals first | rfl | exact HEq.rfl | exact heq_of_eq e2
      have hTB0 : ∀ {k : Nat} {Δ : Ctx ζ₀ 0 0 k} {δ : Fin k → (MR hm hi ρW).Obj},
          den E₀ (MR hm hi ρW) H₀ Fin.elim0 Δ (mB ηB₀) δ =
          H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0 := by
        intro k Δ δ
        simp only [mB, den_ind]
        congr 1 <;> funext i <;> exact i.elim0
      -- the positions at members of `B`
      let pos : ∀ b, (MR hm hi ρW).Mem b
          ((MR hm hi ρW).decode (H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0)) →
          Block.Pos E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 ⟨0, iv⟩
            ⟨⟨1, hc⟩, fv, hfv⟩ := fun b hb =>
        ⟨⟨0, Nat.zero_lt_one⟩, Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) Fin.elim0 b, hcv b hb⟩
      have hmB : ∀ {k : Nat} {Δ : Ctx ζ 0 0 k} {δ : Fin k → (MR hm hi ρW).Obj} {b : (MR hm hi ρW).Obj},
          (MR hm hi ρW).Mem b ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Δ (mB ηB) δ)) →
          (MR hm hi ρW).Mem b ((MR hm hi ρW).decode (H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0)) :=
        fun h => by rw [← hTB]; exact h
      set F := Block.recFieldVals E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0
        (SKW hm hi W) ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ with hFdef
      have hFapp : ∀ b hb, (MR hm hi ρW).app F b =
          Block.treeVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W) _
            (ch (pos b hb)) := fun b hb => by
        exact happ (pos b hb)
      have hmemFx : ∀ x : (MR hm hi ρW).Elt ((MR hm hi ρW).decode
          (den E (MR hm hi ρW) H ν0 Γ (mB ηB) γ)),
          (MR hm hi ρW).Mem (Block.treeVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0
            (SKW hm hi W) _ (ch (pos _ (hmB ⟨x, rfl⟩))))
            ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 (Γ.snoc (mB ηB)) (mW ηW)
              (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ ((MR hm hi ρW).enc _ x)))) := by
        intro x
        rw [decode_W hm hi hsA hHi _ (Block.src E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0
          ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ (pos _ (hmB ⟨x, rfl⟩))).2, treeVal_eqW hm hi hsA]
        exact ⟨_, rfl⟩
      have hmemF : (MR hm hi ρW).Mem F
          ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ (FTW ηB ηW) γ)) := by
        rw [hFdef, recFieldVals_W hm hi iv hc fv hfv ch]
        refine mem_lam hm hi hE HS hΓ (t := mB ηB) (indB_typed hb) (mW_typed hw) hγ (by rw [hTB0]; exact congrArg _ (hTB (Δ := Γ) (δ := γ)).symm) rfl
          (fun x => ?_)
        split
        · exact hmemFx x
        · rename_i h; exact (h (hcv _ (hmB ⟨x, rfl⟩))).elim
      have hγ1 : CtxVal E (MR hm hi ρW) H ν0 (ΓW1 ηB ηW Γ)
          (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ F) := ctxVal_init.2 ⟨hγ, hmemF⟩
      have hmt1 := hmt.wk (FTW ηB ηW)
      have hd2 : ∀ x, den E (MR hm hi ρW) H ν0 ((ΓW1 ηB ηW Γ).snoc (mB ηB))
          (.app m.wk.wk (.app (.var (Fin.castSucc (Fin.last n))) (.var (Fin.last (n + 1)))))
          (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ F) x) =
          (MR hm hi ρW).app (den E (MR hm hi ρW) H ν0 Γ m γ) ((MR hm hi ρW).app F x) := by
        intro x
        simp only [den_app, den_var, Fin.snoc_last, Fin.snoc_castSucc]
        rw [den_wk hE (hΓW1 hw hb hΓ) (s := mB ηB) ⟨_, indB_typed hb⟩ hmt1,
          den_wk hE hΓ (s := FTW ηB ηW) ⟨_, FTW_typed hw hb hΓ⟩ hmt]
      set IH := Block.ihVals E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (l.eval ν0)
        ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ (fun b => Block.recVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀)
          Fin.elim0 Fin.elim0 (SKW hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩
        with hIHdef
      have hmemIH : (MR hm hi ρW).Mem IH ((MR hm hi ρW).decode
          (den E (MR hm hi ρW) H ν0 (ΓW1 ηB ηW Γ) (ihTW ηB m)
            (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ F))) := by
        rw [hIHdef, ihVals_W hm hi (l.eval ν0) iv hc fv hfv _]
        refine mem_lam hm hi hE HS (hΓW1 hw hb hΓ) (t := mB ηB) (indB_typed hb) (ihBodyW_typed hw hb hΓ hmt) hγ1
          (by rw [hTB0]; exact congrArg _ (hTB (Δ := ΓW1 ηB ηW Γ)
            (δ := Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ F)).symm) rfl (fun x => ?_)
        have hx := hmB (Δ := ΓW1 ηB ηW Γ) ⟨x, rfl⟩
        split
        · rw [hd2, hFapp _ hx]
          exact (ih (pos _ hx)).1
        · rename_i h; exact (h (hcv _ hx)).elim
      have hd3 : den E (MR hm hi ρW) H ν0 (ΓW2 ηB ηW Γ m) (codW ηW m)
          (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ F) IH) =
          (MR hm hi ρW).app (den E (MR hm hi ρW) H ν0 Γ m γ)
            (Block.treeVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W)
              ⟨0, iv⟩ (IW.sup (⟨0, iv⟩ : IdxSet (MR hm hi ρW) wSig)
                (⟨⟨1, hc⟩, fv, hfv⟩ : Block.Shape E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0
                  Fin.elim0 ⟨0, iv⟩) ch)) := by
        simp only [codW, den_app, den_ctor]
        rw [den_wk hE (hΓW1 hw hb hΓ) (s := ihTW ηB m) ⟨_, ihTW_typed hw hb hΓ hmt⟩ hmt1,
          den_wk hE hΓ (s := FTW ηB ηW) ⟨_, FTW_typed hw hb hΓ⟩ hmt, hHc, htv]
        congr 1
        congr 1
        · funext i; exact i.elim0
        · funext i; exact i.elim0
        · funext i; exact i.elim0
        · funext i
          fin_cases i
          simp [den_var]
          rfl
      have hl2 : (Level.imax (Level.imax (.succ .zero) l) l).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl
      have hmemS := (SR hm hi ρW).relO_mem hS.2
      have h1 := mem_app hm hi hE HS hΓ (FTW_typed hw hb hΓ) (piW_typed hw hb hΓ hmt) hγ hmemS hmemF
      have h2 := mem_app hm hi hE HS (hΓW1 hw hb hΓ) (ihTW_typed hw hb hΓ hmt)
        (codW_typed hw hb hΓ hmt) hγ1 h1 hmemIH
      have hrv := recVal_nodeW hm hi (E₀ := E₀) (H₀ := H₀) (ηB₀ := ηB₀) (W := W) (us := Fin.elim0)
        (pv := Fin.elim0) (l.eval ν0) minsv (x := ⟨0, iv⟩) hc fv hfv ch
      refine ⟨?_, fun v hv => ?_⟩
      · rw [hrv, ← hd3]
        exact h2
      obtain ⟨g, hg, rfl, hgch⟩ := hv.2.2 (by simp)
      have hrF : (SR hm hi ρW).RelO ((MR hm hi ρW).decode
          (den E (MR hm hi ρW) H ν0 Γ (FTW ηB ηW) γ)) F g := by
        rw [hFdef, recFieldVals_W hm hi iv hc fv hfv ch]
        refine relO_lam hm hi hE HS hΓ (t := mB ηB) (indB_typed hb) (mW_typed hw) (by simp) hγ
          (by rw [hTB0]; exact congrArg _ (hTB (Δ := Γ) (δ := γ)).symm) rfl hg (fun x => ?_)
          (fun x vx hvx hrx => ?_)
        · split
          · exact hmemFx x
          · rename_i h; exact (h (hcv _ (hmB ⟨x, rfl⟩))).elim
        · have hx := hmB ((SR hm hi ρW).relO_mem hrx)
          have hrx' := hrx
          rw [hTB] at hrx'
          have C := hgch (pos x hx) vx hvx (fun i => by fin_cases i; exact hrx')
          refine compR_mono ρW (fun w hw' => ?_) C
          split
          · rw [decode_W hm hi hsA hHi _ (Block.src E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0
              Fin.elim0 ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ (pos x hx)).2, treeVal_eqW hm hi hsA]
            exact (SR hm hi ρW).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2
              ((hWW' _ _ _ _ _).2 (by erw [Equiv.apply_symm_apply]; exact hw')))
          · rename_i h; exact (h (hcv _ hx)).elim
      have hvI : Val ρW (ihW zv sv g) := ⟨final_ihW hzc hsc, closed_ihW hzc hsc hg.2⟩
      have hrIH : (SR hm hi ρW).RelO ((MR hm hi ρW).decode
          (den E (MR hm hi ρW) H ν0 (ΓW1 ηB ηW Γ) (ihTW ηB m)
            (Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ F))) IH (ihW zv sv g) := by
        rw [hIHdef, ihVals_W hm hi (l.eval ν0) iv hc fv hfv _]
        refine relO_lam hm hi hE HS (hΓW1 hw hb hΓ) (t := mB ηB) (indB_typed hb) (ihBodyW_typed hw hb hΓ hmt) hl
          hγ1 (by rw [hTB0]; exact congrArg _ (hTB (Δ := ΓW1 ηB ηW Γ)
            (δ := Fin.snoc (α := fun _ => (MR hm hi ρW).Obj) γ F)).symm) rfl hvI (fun x => ?_)
          (fun x vx hvx hrx => ?_)
        · have hx := hmB (Δ := ΓW1 ηB ηW Γ) ⟨x, rfl⟩
          split
          · rw [hd2, hFapp _ hx]
            exact (ih (pos _ hx)).1
          · rename_i h; exact (h (hcv _ hx)).elim
        · have hx := hmB ((SR hm hi ρW).relO_mem hrx)
          have hrx' := hrx
          rw [hTB] at hrx'
          have C := hgch (pos x hx) vx hvx (fun i => by fin_cases i; exact hrx')
          obtain ⟨w, hw⟩ := C.1
          obtain ⟨-, hRw⟩ := C.2 w hw
          have C' := (ih (pos x hx)).2 w hRw
          obtain ⟨r0, hr0⟩ := C'.1
          have hev := ev_ihW hzc hsc hg.2 hvx.1 hvx.2 hw hr0
          refine ⟨⟨r0, hev⟩, fun r hr => ?_⟩
          obtain rfl := Test.LBEval.deterministic hr hev
          obtain ⟨hvr, hrr⟩ := C'.2 r hr0
          refine ⟨hvr, ?_⟩
          rw [hd2, hFapp _ hx]
          split
          · exact hrr
          · rename_i h; exact (h (hcv _ hx)).elim
      have C1 := comp_app_val (S := SR hm hi ρW) hE HS hΓ (FTW_typed hw hb hΓ)
        (piW_typed hw hb hΓ hmt) hl2 hγ hS.2 hg hrF
      refine compR_fwd (fun r hr => ev_fnW_node hzc hsc hg.1 hg.2 hr) ?_
      refine compR_app ρW C1.1 ⟨_, hvI.1.1⟩ (fun wf wa hwf hwa => ?_)
      obtain ⟨-, hrf⟩ := C1.2 wf hwf
      obtain rfl : wa = ihW zv sv g := Test.LBEval.deterministic hwa hvI.1.1
      have C2 := comp_app_val (S := SR hm hi ρW) hE HS (hΓW1 hw hb hΓ) (ihTW_typed hw hb hΓ hmt)
        (codW_typed hw hb hΓ hmt) hl hγ1 hrf hvI hrIH
      refine compR_mono ρW (fun w hw => ?_) C2
      rw [hrv, ← hd3]
      exact hw
    · exact absurd hc (by simp)

end Claim

/-! ## The recursor node -/

section Recr

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

include hw in
theorem motiveType_W {n : Nat} {l : Level 0} :
    (E.get ηW).block.motiveType ηW Fin.elim0 (Fin.elim0 : Fin 0 → Expr ζ 0 n) l 0 =
      .forallE (.ind ηW 0 Fin.elim0 Fin.elim0 Fin.elim0) (.sort l) := by
  rw [hw]
  simp! [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele]

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρW)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρW) LBTerm}
  (hsA : ∀ us pv x, (SKW hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x))
  (hE₀ : EnvWF E₀) (hI₀ : InductiveWF E₀ (wBlock ηB₀))
  (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρW) H₀ us)
  (hWW' : ∀ us pv xi t v, W E₀ H₀ (wBlock ηB₀) us pv xi t v ↔
    RWt hm hi (H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0) t v)
  {H : HeadSem ζ (MR hm hi ρW)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρW) H ν0)
  (hb : (E.get ηB).block = bBlock)
  (hHc : ∀ s c us pv fv rv, H.ctor ηW s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηW 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) 0 iv)
  (hHB : ∀ us pv iv, H.ind ηB 0 us pv iv = H₀.ind ηB₀ 0 us pv iv)
  (hHr : ∀ us u pv mv mins iv maj, H.recr ηW 0 us u pv mv mins iv maj =
    recrVal (SKW hm hi W) ζ₀ E₀ H₀ wSig (wBlock ηB₀) 0 us u pv mv mins iv maj)
  {Ep : ErParams ζ}
  (hEpr : ∀ s ms m, Ep.recr ηW s ms m = mkApps recHW (ms ++ m :: List.nil))

set_option Elab.async false in
include hsA hE₀ hI₀ HS₀ hWW' hE HS hw hb hHc hHi hHB hHr hEpr in
/-- **The recursor of `W` is realised by the canonical λ□ fixpoint**, whose recursive call goes
under the binder of the field `B → W`. The node may have arguments convertible to typed ones (the
right side of `recrDF`). -/
theorem real_recrW {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin wSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin wSig.nparams → Expr ζ 0 n} {ms : Fin wSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin wSig.nsorts) → Fin (wSig.nctors s) → Expr ζ 0 n}
    {is : Fin (wSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηW).block.motiveType ηW ls ps l s)
    (hmaj : E[Γ] ⊢ maj : .ind ηW s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηW s ls l ps' ms' mins' is' maj' ≡ .recr ηW s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηW).block.caseFnType ηW ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηW s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi ρW) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηW).block.caseFnType ηW ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρW) Ep (canonPf E) Γ maj' (.ind ηW s ls ps is)) :
    Real E H (SR hm hi ρW) Ep (canonPf E) Γ (.recr ηW s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl
  have hp : canonPf E Γ (.recr ηW s ls l ps' ms' mins' is' maj') = false := by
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
  change Comp (SR hm hi ρW) _ _ (substl σ (.app (.app (.app recHW (erS Ep (canonPf E) Γ (mins' 0 0)))
    (erS Ep (canonPf E) Γ (mins' 0 1))) (erS Ep (canonPf E) Γ maj')))
  rw [substl_app, substl_app, substl_app, substl_closed _ _ rfl]
  obtain ⟨zv, hzv⟩ := (ihmins 0 0 γ σ hσ).1
  obtain ⟨hZv, hZr⟩ := (ihmins 0 0 γ σ hσ).2 zv hzv
  obtain ⟨sv, hsv⟩ := (ihmins 0 1 γ σ hσ).1
  obtain ⟨hSv, hSr⟩ := (ihmins 0 1 γ σ hσ).2 sv hsv
  obtain ⟨w, hw'⟩ := (ihmaj γ σ hσ).1
  obtain ⟨-, hwr⟩ := (ihmaj γ σ hσ).2 w hw'
  rw [(snd hE HS hΓ hmaj' hγ).1] at hwr
  have hdec : (MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ
      (.ind ηW 0 Fin.elim0 Fin.elim0 Fin.elim0) γ) =
      ⟨1, (SKW hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)⟩ :=
    decode_W hm hi hsA hHi γ Fin.elim0
  rw [hdec] at hwr
  obtain ⟨y, hy, hry⟩ := hwr
  set t := ((SKW hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)) y with ht
  have hyt : (MR hm hi ρW).enc _ y =
      (MR hm hi ρW).enc ⟨1, (SKW hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)⟩
        (((SKW hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)).symm t) := by
    rw [ht, Equiv.symm_apply_apply]
  have hwt : RWt hm hi (H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0) t w :=
    (hWW' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y w).1 hry)
  have hmt : E[Γ] ⊢ ms 0 : .forallE (mW ηW) (.sort l) := by
    have h := hms 0; rw [motiveType_W hw] at h; exact h
  have hZ : Val ρW zv ∧ (SR hm hi ρW).RelO ((MR hm hi ρW).decode
      (den E (MR hm hi ρW) H ν0 Γ (.app (ms 0) (mL ηW)) γ))
      (den E (MR hm hi ρW) H ν0 Γ (mins 0 0) γ) zv := by
    refine ⟨hZv, ?_⟩
    have h := hZr
    rw [caseFnType_leafW hw, (snd hE HS hΓ (hmins' 0 0) hγ).1] at h
    exact h
  have hS : Val ρW sv ∧ (SR hm hi ρW).RelO ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ
      (.forallE (FTW ηB ηW) (.forallE (ihTW ηB (ms 0)) (codW ηW (ms 0)))) γ))
      (den E (MR hm hi ρW) H ν0 Γ (mins 0 1) γ) sv := by
    refine ⟨hSv, ?_⟩
    have h := hSr
    rw [caseFnType_nodeW hw, (snd hE HS hΓ (hmins' 0 1) hγ).1] at h
    exact h
  have C := (rec_claimW hw hm hi hsA hE₀ hI₀ HS₀ hWW' hE HS hb hHc hHi hHB hΓ hl hmt hγ
    (minsv := fun s c => den E (MR hm hi ρW) H ν0 Γ (mins s c) γ) hZv.2 hSv.2 hZ hS t).2 w hwt
  have C' := compR_fwd (fun r hr => ev_fixW_app hZv.2 hSv.2 (ev_headW hZv.2 hSv.2 hzv hsv)
    hw' hr) C
  have hv : den E (MR hm hi ρW) H ν0 Γ (.recr ηW 0 Fin.elim0 l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi ρW) H ν0 Γ (mins s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, ← hy, hyt, hHr, ← treeVal_eqW hm hi hsA t]
    have e1 : (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0) = Fin.elim0 :=
      funext fun i => i.elim0
    have e2 : (fun p => den E (MR hm hi ρW) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ) =
      Fin.elim0 := funext fun i => i.elim0
    simp only [e1, e2]
    exact Block.recrVal_treeVal (level_w Fin.elim0) (fun x => hsA _ _ x) _ _ _ 0 _ t
  have hT : (MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ
      (Inductive.motiveResult (ms 0) Fin.elim0 maj) γ) =
      (MR hm hi ρW).decode ((MR hm hi ρW).app (den E (MR hm hi ρW) H ν0 Γ (ms 0) γ)
        (Block.treeVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W) _ t)) := by
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app]
    rw [← hy, hyt, ← treeVal_eqW hm hi hsA t]
  unfold Comp
  rw [hv, hT]
  exact C'

end Recr

end NaturalModel.Struct3.SK.WB
