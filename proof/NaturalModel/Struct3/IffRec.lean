import NaturalModel.Struct3.NatRec
import EraseProof.Test.NVLModel

open Metalean.OldSet

/-!
# Large elimination from `Iff`

`Iff a b` is a proposition with one constructor whose two fields are proofs, so it is a
subsingleton and `Iff.rec` eliminates into every universe. The major premise and both fields are
erased; the erasure of `Iff.rec m h` applies the erasure of the minor premise to two boxes
(`Ep.recr ηf 0 [m] _ = m □ □`). The argument is semantic, in every model whose head values of
`Iff` are Metalean's block values:

* a value of `Iff a b` is a proof (`none`), and `recrVal` at it is the value of the minor premise
  at the field values of a tree (`iff_val`);
* the field values are members of `⟦a → b⟧` and `⟦b → a⟧` (`iff_fields`, `den_imp`);
* `□` realises every member of a proposition, so the realizer of the minor premise, applied to two
  boxes, realises its value at the field values (`comp_app_val`);
* the motive at `Iff.intro mp mpr` and at the major premise have the same value, since both are
  proofs of the same proposition (`ctorVal` at level zero).

`real_recrIff`.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams substl_app substl_closed Ev final_box)

universe u

variable {ζ : Sigs} {E : Env ζ} {ηf : Head ζ (.inductive Iff.sig)}
variable {M : StructModel.{u}} (S : SmallModel M) {H : HeadSem ζ M}
  {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}

/-- **The value of `Iff.rec` at a proof**: the value of the minor premise at the field values of a
tree of `Iff`. -/
theorem iff_val
    (hHi : ∀ us pv iv, H.ind ηf 0 us pv iv = Block.indVal E₀ M H₀ Iff.block us pv S 0 iv)
    (hHr : ∀ us u pv mv mins iv maj, H.recr ηf 0 us u pv mv mins iv maj =
      recrVal S ζ₀ E₀ H₀ Iff.sig Iff.block 0 us u pv mv mins iv maj)
    {us : Fin 0 → Nat} {u : Nat} {pv : Fin 2 → M.Obj} {mv : Fin 1 → M.Obj}
    {mins : (s : Fin 1) → Fin 1 → M.Obj} {iv : Fin 0 → M.Obj} {o : M.Obj}
    (hmem : M.Mem o (M.decode (H.ind ηf 0 us pv iv))) :
    o = none ∧ ∃ fv : Fin 2 → M.Obj, Block.FieldsOK E₀ M H₀ Iff.block us pv 0 0 fv ∧
      H.recr ηf 0 us u pv mv mins iv o = M.app (M.app (mins 0 0) (fv 0)) (fv 1) := by
  rw [hHi] at hmem
  have h0 : Level.eval us (Level.zero : Level 0) = 0 := rfl
  simp only [Block.indVal, Iff.block, h0] at hmem
  rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨ho, hne⟩ := hmem
  have hne : Nonempty (Block.Tree E₀ M H₀ Iff.block us pv ⟨0, iv⟩) := hne
  refine ⟨ho, ?_⟩
  rw [hHr]
  unfold recrVal
  simp only [hne, ↓reduceDIte]
  generalize Classical.choice hne = t
  cases t with
  | sup x a ch =>
    obtain ⟨c, fv, hfv, htgt⟩ := a
    obtain rfl : c = 0 := Subsingleton.elim _ _
    refine ⟨fv, hfv, ?_⟩
    erw [Block.recVal_sup]
    rfl

/-- The value of an implication between propositions. -/
theorem den_imp {ν : Param 0 → Nat} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E)
    {n : Nat}
    {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A B : Expr ζ 0 n} (hA : E[Γ] ⊢ A : .sort .zero)
    (hB : E[Γ] ⊢ B : .sort .zero) (γ : Fin n → M.Obj) :
    den E M H ν Γ (.forallE A B.wk) γ =
      M.tyVal (M.piTy (M.decode (den E M H ν Γ A γ)) 0 fun _ =>
        M.decodeAt _ (den E M H ν Γ B γ)) := by
  have hΓA : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨_, hA⟩
  have hBw : E[Γ.snoc A] ⊢ B.wk : .sort .zero := Defeq.wk A hB
  rw [den_forallE, tyLevel_eq hE hΓA hBw]
  have e : ∀ x, den E M H ν (Γ.snoc A) B.wk (Fin.snoc (α := fun _ => M.Obj) γ x) =
      den E M H ν Γ B γ := fun x => den_wk hE hΓ ⟨_, hA⟩ hB γ x
  simp only [e]
  rfl

/-- **The fields of `Iff.intro`**: at a tree, the field values are members of `a → b` and
`b → a`. -/
theorem iff_fields (hE₀ : EnvWF E₀) {us : Fin 0 → Nat} {pv : Fin 2 → M.Obj} {fv : Fin 2 → M.Obj}
    (h : Block.FieldsOK E₀ M H₀ Iff.block us pv 0 0 fv) :
    M.Mem (fv 0) (M.decode (M.tyVal (M.piTy (M.decode (pv 0)) 0 fun _ => M.decodeAt _ (pv 1)))) ∧
    M.Mem (fv 1) (M.decode (M.tyVal (M.piTy (M.decode (pv 1)) 0 fun _ =>
      M.decodeAt _ (pv 0)))) := by
  have c0 : E₀[(#t[.prop, .prop] : Ctx ζ₀ 0 0 2)] ⊢ ok :=
    .snoc (.snoc .nil ⟨_, .sortDF⟩) ⟨_, .sortDF⟩
  have v0 : E₀[(#t[.prop, .prop] : Ctx ζ₀ 0 0 2)] ⊢ (.var 0 : Expr ζ₀ 0 2) : .sort .zero :=
    EraseProof.Test.NV1.var_of_get c0 0 (by rsimp)
  have v1 : E₀[(#t[.prop, .prop] : Ctx ζ₀ 0 0 2)] ⊢ (.var 1 : Expr ζ₀ 0 2) : .sort .zero :=
    EraseProof.Test.NV1.var_of_get c0 1 (by rsimp)
  have i0 : E₀[(#t[.prop, .prop] : Ctx ζ₀ 0 0 2)] ⊢ (.forallE (.var 0) (.var 1) : Expr ζ₀ 0 2) :
      .sort (.imax .zero .zero) :=
    .forallEDF v0 (Defeq.wk _ v1) (Defeq.wk _ v1)
  have c1 : E₀[(#t[.prop, .prop, .forallE (.var 0) (.var 1)] : Ctx ζ₀ 0 0 3)] ⊢ ok :=
    c0.snoc ⟨_, i0⟩
  have w0 : E₀[(#t[.prop, .prop, .forallE (.var 0) (.var 1)] : Ctx ζ₀ 0 0 3)] ⊢
      (.var 0 : Expr ζ₀ 0 3) : .sort .zero := Defeq.wk _ v0
  have w1 : E₀[(#t[.prop, .prop, .forallE (.var 0) (.var 1)] : Ctx ζ₀ 0 0 3)] ⊢
      (.var 1 : Expr ζ₀ 0 3) : .sort .zero := Defeq.wk _ v1
  have e0 := den_imp (M := M) (H := H₀) (ν := us) hE₀ c0 v0 v1
  have e1 := den_imp (M := M) (H := H₀) (ν := us) hE₀ c1 w1 w0
  unfold Block.FieldsOK at h
  obtain ⟨⟨-, h0⟩, h1⟩ := h
  change M.Mem _ (M.decode (den E₀ M H₀ us (#t[.prop, .prop] : Ctx ζ₀ 0 0 2)
    (.forallE (.var 0) (Expr.var 1).wk) _)) at h0
  change M.Mem _ (M.decode (den E₀ M H₀ us
    (#t[.prop, .prop, .forallE (.var 0) (.var 1)] : Ctx ζ₀ 0 0 3)
    (.forallE (.var 1) (Expr.var 0).wk) _)) at h1
  rw [e0] at h0
  rw [e1] at h1
  simp only [den_var] at h0 h1
  erw [den_var] at h0 h1
  exact ⟨h0, h1⟩

/-- The case type of `Iff.rec`: `(a → b) → (b → a) → motive (Iff.intro mp mpr)`. -/
theorem caseFnType_Iff (h : (E.get ηf).block = Iff.block) {n : Nat} (ls : Fin 0 → Level 0)
    (ps : Fin 2 → Expr ζ 0 n) (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηf).block.caseFnType ηf ls ps ms 0 0 =
      .forallE (.forallE (ps 0) (ps 1).wk) (.forallE (.forallE (ps 1).wk (ps 0).wk.wk)
        (.app (ms 0).wk.wk (.ctor ηf 0 0 ls (fun i => (ps i).wk.wk)
          ![.var (Fin.castSucc (Fin.last n)), .var (Fin.last (n + 1))] Fin.elim0))) := by
  rw [h]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL]
  exact ⟨Fin.ext (by simp), Fin.ext (by simp)⟩

variable {ρ : RParams} {S' : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ}

/-- **Large elimination from `Iff`**: `Iff.rec` with an erased major premise is realised by the
erasure of its minor premise applied to two boxes. The node may have arguments convertible to typed
ones (the right side of `recrDF`). -/
theorem real_recrIff (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hf : (E.get ηf).block = Iff.block) (hE₀ : EnvWF E₀)
    (hHi : ∀ us pv iv, H.ind ηf 0 us pv iv = Block.indVal E₀ M H₀ Iff.block us pv S 0 iv)
    (hHc : ∀ us pv fv rv, H.ctor ηf 0 0 us pv fv rv =
      Block.ctorVal E₀ M H₀ Iff.block us pv S 0 0 fv rv)
    (hHr : ∀ us u pv mv mins iv maj, H.recr ηf 0 us u pv mv mins iv maj =
      recrVal S ζ₀ E₀ H₀ Iff.sig Iff.block 0 us u pv mv mins iv maj)
    (hEp : ∀ x m, Ep.recr ηf 0 (x :: List.nil) m = .app (.app x .box) .box)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin Iff.sig.nlevels → Level 0} {l : Level 0}
    {ps : Fin Iff.sig.nparams → Expr ζ 0 n} {ms : Fin Iff.sig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin Iff.sig.nsorts) → Fin (Iff.sig.nctors s) → Expr ζ 0 n}
    {is : Fin (Iff.sig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get ηf).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get ηf).block.motiveType ηf ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind ηf s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηf s ls l ps' ms' mins' is' maj' ≡ .recr ηf s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηf).block.caseFnType ηf ls ps ms s c)
    (ihmins : ∀ s c, Real E H S' Ep pf Γ (mins' s c)
      ((E.get ηf).block.caseFnType ηf ls ps ms s c)) :
    Real E H S' Ep pf Γ (.recr ηf s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hres hl
  have hp : pf Γ (.recr ηf s ls l ps' ms' mins' is' maj') = false := by
    simpa using (hpf Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain rfl : s = 0 := Subsingleton.elim _ _
  have hps0 : ∀ p, E[Γ] ⊢ ps p : .sort .zero := fun p => by
    have h := hps p; rw [hf] at h; fin_cases p <;> exact h
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep pf Γ (mins' s c)) =
      erS Ep pf Γ (mins' 0 0) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL, show ((0 : Fin 1) : Nat) = 0 from rfl, hEp]
  have CM := ihmins 0 0 γ σ hσ
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind] at hmem
  obtain ⟨hnone, fv, hfv, hV⟩ := iff_val S hHi hHr (u := l.eval ν0)
    (mv := fun t => den E M H ν0 Γ (ms t) γ) (mins := fun t c => den E M H ν0 Γ (mins t c) γ) hmem
  obtain ⟨hf0, hf1⟩ := iff_fields hE₀ hfv
  -- the case telescope
  have hF0 : E[Γ] ⊢ .forallE (ps 0) (ps 1).wk : .sort (.imax .zero .zero) :=
    .forallEDF (hps0 0) (Defeq.wk _ (hps0 1)) (Defeq.wk _ (hps0 1))
  have hΓ1 := hΓ.snoc ⟨_, hF0⟩
  have hF1 : E[Γ.snoc (.forallE (ps 0) (ps 1).wk)] ⊢ .forallE (ps 1).wk (ps 0).wk.wk :
      .sort (.imax .zero .zero) :=
    .forallEDF (Defeq.wk _ (hps0 1)) (Defeq.wk _ (Defeq.wk _ (hps0 0)))
      (Defeq.wk _ (Defeq.wk _ (hps0 0)))
  have hΓ2 := hΓ1.snoc ⟨_, hF1⟩
  obtain ⟨lc, hc⟩ := (hmins' 0 0).regular
  rw [caseFnType_Iff hf] at hc
  obtain ⟨l1, l2, -, hc2, -⟩ := Defeq.forallE_ty_inv hc
  obtain ⟨l3, l4, -, hB, -⟩ := Defeq.forallE_ty_inv hc2
  -- the field values
  have d0 := den_imp (M := M) (H := H) (ν := ν0) hE hΓ (hps0 0) (hps0 1) γ
  have hx : M.Mem (fv 0) (M.decode (den E M H ν0 Γ (.forallE (ps 0) (ps 1).wk) γ)) := by
    rw [d0]; exact hf0
  have hγ1 : CtxVal E M H ν0 (Γ.snoc (.forallE (ps 0) (ps 1).wk))
      (Fin.snoc (α := fun _ => M.Obj) γ (fv 0)) := by
    rw [CtxVal]; simp only [Fin.init_snoc, Fin.snoc_last]; exact ⟨hγ, hx⟩
  have wk0 : ∀ p, den E M H ν0 (Γ.snoc (.forallE (ps 0) (ps 1).wk)) (ps p).wk
      (Fin.snoc (α := fun _ => M.Obj) γ (fv 0)) = den E M H ν0 Γ (ps p) γ :=
    fun p => den_wk hE hΓ ⟨_, hF0⟩ (hps0 p) γ (fv 0)
  have d1 := den_imp (M := M) (H := H) (ν := ν0) hE hΓ1 (Defeq.wk _ (hps0 1))
    (Defeq.wk _ (hps0 0)) (Fin.snoc (α := fun _ => M.Obj) γ (fv 0))
  have hy : M.Mem (fv 1) (M.decode (den E M H ν0 (Γ.snoc (.forallE (ps 0) (ps 1).wk))
      (.forallE (ps 1).wk (ps 0).wk.wk) (Fin.snoc (α := fun _ => M.Obj) γ (fv 0)))) := by
    rw [d1, wk0, wk0]; exact hf1
  have hγ2 : CtxVal E M H ν0 ((Γ.snoc (.forallE (ps 0) (ps 1).wk)).snoc
      (.forallE (ps 1).wk (ps 0).wk.wk))
      (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) γ (fv 0)) (fv 1)) := by
    rw [CtxVal]; simp only [Fin.init_snoc, Fin.snoc_last]; exact ⟨hγ1, hy⟩
  -- the value of the case body
  have hBody : den E M H ν0 ((Γ.snoc (.forallE (ps 0) (ps 1).wk)).snoc
      (.forallE (ps 1).wk (ps 0).wk.wk))
      (.app (ms 0).wk.wk (.ctor ηf 0 0 ls (fun i => (ps i).wk.wk)
          ![.var (Fin.castSucc (Fin.last n)), .var (Fin.last (n + 1))] Fin.elim0))
      (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) γ (fv 0)) (fv 1)) =
      den E M H ν0 Γ (Inductive.motiveResult (ms 0) is maj) γ := by
    have h0 : Level.eval (fun i => (ls i).eval ν0) (Level.zero : Level 0) = 0 := rfl
    rw [den_app, den_wk hE hΓ1 ⟨_, hF1⟩ (Defeq.wk _ (hms 0)), den_wk hE hΓ ⟨_, hF0⟩ (hms 0),
      den_ctor, hHc]
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app, hnone]
    simp only [Block.ctorVal, h0]
  -- levels
  have hl4 : l4.eval ν0 ≠ 0 := by
    have e := congrArg Sigma.fst ((decode_of_typ hE HS hΓ2 hB hγ2).symm.trans
      ((congrArg M.decode hBody).trans (decode_of_typ hE HS hΓ hres hγ)))
    simp only at e
    rw [e]; exact hl
  have hP1 : E[Γ.snoc (.forallE (ps 0) (ps 1).wk)] ⊢ .forallE (.forallE (ps 1).wk (ps 0).wk.wk)
      (.app (ms 0).wk.wk (.ctor ηf 0 0 ls (fun i => (ps i).wk.wk)
          ![.var (Fin.castSucc (Fin.last n)), .var (Fin.last (n + 1))] Fin.elim0)) :
      .sort (.imax (.imax .zero .zero) l4) := .forallEDF hF1 hB hB
  have hl2 : (Level.imax (.imax .zero .zero) l4).eval ν0 ≠ 0 := by
    simp only [Level.eval_imax, Nat.imax, hl4, ↓reduceIte]; exact hl4
  -- realizers of the fields
  have hrx : S'.RelO (M.decode (den E M H ν0 Γ (.forallE (ps 0) (ps 1).wk) γ)) (fv 0) .box :=
    (S'.relO_zero (by rw [d0, M.decode_tyVal]; exact M.piTy_zero _ _) _).2 hx
  have hry : S'.RelO (M.decode (den E M H ν0 (Γ.snoc (.forallE (ps 0) (ps 1).wk))
      (.forallE (ps 1).wk (ps 0).wk.wk) (Fin.snoc (α := fun _ => M.Obj) γ (fv 0)))) (fv 1) .box :=
    (S'.relO_zero (by rw [d1, M.decode_tyVal]; exact M.piTy_zero _ _) _).2 hy
  -- the run
  rw [caseFnType_Iff hf] at CM
  have hbox : ∀ w, Ev ρ .box w → w = .box := (final_box ρ).2
  have C1 := compR_app ρ CM.1 ⟨_, (final_box ρ).1⟩ fun wf wa hwf hwa => by
    rw [hbox wa hwa]
    exact comp_app_val hE HS hΓ hF0 hP1 hl2 hγ (CM.2 wf hwf).2 (val_box ρ) hrx
  have C2 := compR_app ρ C1.1 ⟨_, (final_box ρ).1⟩ fun wf wa hwf hwa => by
    rw [hbox wa hwa]
    exact comp_app_val hE HS hΓ1 hF1 hB hl4 hγ1 (C1.2 wf hwf).2 (val_box ρ) hry
  rw [hBody] at C2
  have hv : den E M H ν0 Γ (.recr ηf 0 ls l ps' ms' mins' is' maj') γ =
      M.app (M.app (den E M H ν0 Γ (mins' 0 0) γ) (fv 0)) (fv 1) := by
    rw [(snd hE HS hΓ (hmins' 0 0) hγ).1, (snd hE HS hΓ hd' hγ).1, den_recr, hV]
  show CompR ρ _ _
  rw [hv, substl_app, substl_app, substl_closed σ .box rfl]
  exact C2

end NaturalModel.Struct3
