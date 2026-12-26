import NaturalModel.Struct3.SK.WB

/-!
# The block `W | leaf | node (f : B → W)` in the assembly tower

The λ□ environment `lenvW` (declaring `W` and `B`), the relation of the trees of `W` (`RWt`, by
recursion on the tree: `leaf` is realised by `construct iidW 0 []`, `node` by
`construct iidW 1 [] g` with `g` a closed value that maps every realizer of a value `b` of `B` to a
computation of a realizer of the child at `b`), and the relation family `WWB` (`RWt` on the trees of
`wBlock`, the enumeration relation on the trees of `B`).
-/

namespace NaturalModel.Struct3.SK.WB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)

universe u

/-! ## λ□ -/

def iidW : InductiveId := ⟨mutualBlockKername [`W], 0⟩

def bodyW : OneInductiveBody :=
  { name := toString `W, propositional := false,
    ctors := [⟨toString `W.leaf, 0⟩, ⟨toString `W.node, 1⟩], projs := [] }

def lenvW : GlobalDeclarations :=
  (mutualBlockKername [`W], .inductiveDecl ⟨.finite, 0, [bodyW]⟩) :: NV0.lenvB

def ρW : RParams := ⟨defaultFlags, lenvW, fun _ _ => .box, fun _ _ => .box⟩

theorem lookup_node : lookupCtor lenvW iidW 1 =
    some (⟨.finite, 0, [bodyW]⟩, bodyW, ⟨toString `W.node, 1⟩) := rfl

theorem ev_leaf : Ev ρW (.construct iidW 0 List.nil) (.construct iidW 0 List.nil) := .atom rfl

theorem final_leaf : Final ρW (.construct iidW 0 List.nil) :=
  ⟨ev_leaf, fun _ hw => Test.LBEval.deterministic hw ev_leaf⟩

theorem ev_node {a w : LBTerm} (h : Ev ρW a w) :
    Ev ρW (.app (.construct iidW 1 List.nil) a) (.app (.construct iidW 1 List.nil) w) :=
  LBEval.construct (args := List.nil) rfl lookup_node (.atom rfl) (by decide) h

theorem final_node {w : LBTerm} (hw : Final ρW w) :
    Final ρW (.app (.construct iidW 1 List.nil) w) :=
  ⟨ev_node hw.1, fun _ hr => Test.LBEval.deterministic hr (ev_node hw.1)⟩

theorem ev_node_iff {a w r : LBTerm} (h : Ev ρW a w) :
    Ev ρW (.app (.construct iidW 1 List.nil) a) r ↔ r = .app (.construct iidW 1 List.nil) w :=
  ⟨fun hr => Test.LBEval.deterministic hr (ev_node h), fun e => e ▸ ev_node h⟩

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The relation of the trees of `W` -/

/-- **The relation of a tree of `W`**, with `TB` the value of `B`: `leaf` is realised by
`construct iidW 0 []`; `node` by `construct iidW 1 [] g`, where `g` is a closed value and `g vb`
computes a realizer of the child at every position whose argument `vb` realises. -/
def RWt (TB : (MR hm hi ρW).Obj) {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρW)}
    {ηB : Head ζ (.inductive bSig)} {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρW).Obj} :
    {x : IdxSet (MR hm hi ρW) wSig} → Block.Tree E (MR hm hi ρW) H (wBlock ηB) us pv x →
      LBTerm → Prop
  | _, .sup _ a ch, v => Val ρW v ∧ (a.1.val = 0 → v = .construct iidW 0 List.nil) ∧
      (a.1.val ≠ 0 → ∃ g, Val ρW g ∧ v = .app (.construct iidW 1 List.nil) g ∧
        ∀ (p : Block.Pos E (MR hm hi ρW) H (wBlock ηB) us pv _ a) (vb : LBTerm), Val ρW vb →
          (∀ i, (SR hm hi ρW).RelO ((MR hm hi ρW).decode TB) (p.2.1 i) vb) →
          CompR ρW (RWt TB (ch p)) (.app g vb))

/-- A tree with its block and arguments. -/
abbrev PackW {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρW)) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi ρW).Obj, Σ x : IdxSet (MR hm hi ρW) ι,
      Block.Tree E (MR hm hi ρW) H I us pv x

/-- The number of constructors of the first sort. -/
def nc0 (ι : IndSig) : ℕ := if h : 0 < ι.nsorts then ι.nctors ⟨0, h⟩ else 0

/-- The number of recursive fields of the second constructor of the first sort. -/
def nr01 (ι : IndSig) : ℕ :=
  if h : 0 < ι.nsorts then (if h' : 1 < ι.nctors ⟨0, h⟩ then (ι.ctors ⟨0, h⟩ ⟨1, h'⟩).nrecFields
    else 0) else 0

/-- **The relation family**: `RWt` at the value of `B` on the trees of `wBlock ηB`, the
enumeration relation on the trees of `B`. -/
def WWB : TreeRelK (MR hm hi ρW) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val ρW v ∧
    (∀ (ηB : Head ζ (.inductive bSig)) (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρW).Obj)
      (x' : IdxSet (MR hm hi ρW) wSig) (t' : Block.Tree E (MR hm hi ρW) H (wBlock ηB) us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackW hm hi E H) = ⟨wSig, wBlock ηB, us', pv', x', t'⟩ →
        RWt hm hi (H.ind ηB 0 Fin.elim0 Fin.elim0 Fin.elim0) t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρW).Obj) (x' : IdxSet (MR hm hi ρW) bSig)
      (t' : Block.Tree E (MR hm hi ρW) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackW hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWW {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρW))
    (ηB₀ : Head ζ₀ (.inductive bSig)) :
    ∀ us pv xi t v, WWB hm hi E₀ H₀ (wBlock ηB₀) us pv xi t v ↔
      RWt hm hi (H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0) t v := by
  intro us pv xi t v
  constructor
  · intro h; exact h.2.1 ηB₀ us pv xi t rfl
  · intro h
    have hv : Val ρW v := by
      cases t with
      | sup x a ch => exact h.1
    refine ⟨hv, fun ηB' us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨e1, e⟩ := e
      obtain rfl : ηB₀ = ηB' := by
        have := congrArg (fun I : Inductive ζ₀ wSig =>
          ((I.ctors 0 ⟨1, by decide⟩).recursive ⟨0, by decide⟩).tele) e1
        simpa [wBlock, mB] using this
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h
    · have := congrArg (fun p : PackW hm hi E₀ H₀ => nr01 p.1) e
      simp [nr01] at this

theorem hWBW {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρW)) :
    ∀ us pv xi t v, WWB hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρW iidB (DB hm hi ρW E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackW hm hi E₀ H₀ => nr01 p.1) e
      simp [nr01] at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

/-! ## Constructors -/

open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)

/-- The small types of the tower over `ρW` with the relation family `W`. -/
noncomputable abbrev SKW (W : TreeRelK (MR hm hi ρW) LBTerm) : SmallModelK (MR hm hi ρW) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρW) W

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρW)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρW) LBTerm}

theorem level_w (us : Fin 0 → ℕ) : (wBlock (ζ := ζ₀) ηB₀).level.eval us = 0 + 1 := rfl

/-- Two realizers of trees at equal indices whose values agree. -/
theorem rwt_transfer (hsA : ∀ us pv x, (SKW hm hi W).Small 0
      (Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x))
    {TB : (MR hm hi ρW).Obj} {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρW).Obj}
    {x1 x2 : IdxSet (MR hm hi ρW) wSig} (hx : x1 = x2)
    (y1 : (MR hm hi ρW).Elt ⟨1, (SKW hm hi W).codeK (hsA us pv x1)⟩)
    (y2 : (MR hm hi ρW).Elt ⟨1, (SKW hm hi W).codeK (hsA us pv x2)⟩)
    (h : (MR hm hi ρW).enc _ y1 = (MR hm hi ρW).enc _ y2) (w : LBTerm) :
    RWt hm hi TB ((SKW hm hi W).codeKEquiv (hsA us pv x1) y1) w →
      RWt hm hi TB ((SKW hm hi W).codeKEquiv (hsA us pv x2) y2) w := by
  subst hx
  obtain rfl := (MR hm hi ρW).enc_inj _ h
  exact id

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηW : Head ζ (.inductive wSig)}
  {H : HeadSem ζ (MR hm hi ρW)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρW) H ν0)
  (hw : (E.get ηW).block = wBlock ηB) (hb : (E.get ηB).block = bBlock)
  (hWW' : ∀ us pv xi t v, W E₀ H₀ (wBlock ηB₀) us pv xi t v ↔
    RWt hm hi (H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0) t v)
  (hsA : ∀ us pv x, (SKW hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv x))
  (hHc : ∀ s c us pv fv rv, H.ctor ηW s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηW 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) us pv (SKW hm hi W) 0 iv)
  (hHB : ∀ us pv iv, H.ind ηB 0 us pv iv = H₀.ind ηB₀ 0 us pv iv)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor ηW s c args = mkApps (.construct iidW c List.nil) args)

include hsA hHi in
/-- The value of `W`, in every context. -/
theorem decode_W {n : Nat} {Γ : Ctx ζ 0 0 n} (γ : Fin n → (MR hm hi ρW).Obj)
    (iv : Fin 0 → (MR hm hi ρW).Obj) :
    (MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ (mW ηW) γ) =
      ⟨1, (SKW hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, iv⟩)⟩ := by
  have e : (Fin.elim0 : Fin 0 → (MR hm hi ρW).Obj) = iv := funext fun i => i.elim0
  simp only [mW, den_ind]
  rw [hHi]
  unfold Block.indVal
  rw [level_w]
  dsimp only
  rw [dif_pos (hsA _ _ _), (MR hm hi ρW).decode_tyVal]
  congr 3 <;> first | (funext i; exact i.elim0) | skip

include hE HS hw hb hWW' hsA hHc hHi hHB hEpc in
/-- **`W.node f` is realised by `construct iidW 1 [] wf`**, with `wf` the value of the erasure of
`f`: the realizer of `f : B → W` maps every realizer of a value `b` of `B` to a computation of a
realizer of `f b`, which is the child of the tree at `b`. -/
theorem real_nodeW {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {f : Expr ζ 0 n}
    (hty : E[Γ] ⊢ mNd ηW f : mW ηW)
    (ihf : Real E H (SR hm hi ρW) Ep (canonPf E) Γ f (.forallE (mB ηB) (mW ηW))) :
    Real E H (SR hm hi ρW) Ep (canonPf E) Γ (mNd ηW f) (mW ηW) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hT : E[Γ] ⊢ mW ηW : .sort (.succ .zero) := mW_typed hw
  have hpf : canonPf E Γ (mNd ηW f) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mNd ηW f) =
      .app (.construct iidW 1 List.nil) (erS Ep (canonPf E) Γ f) := by
    have hpf' := hpf
    rw [mNd] at hpf'
    rw [mNd, erS, boxIf_of_not hpf', hEpc]
    simp [List.ofFn_succ, mkApps]
  rw [her, NaturalModel.SetModel.Real.substl_app, substl_closed _ _ rfl]
  have CF := ihf γ σ hσ
  obtain ⟨wf, hwf⟩ := CF.1
  obtain ⟨hvf, hrf⟩ := CF.2 wf hwf
  refine ⟨⟨_, ev_node hwf⟩, fun r hr => ?_⟩
  obtain rfl : r = .app (.construct iidW 1 List.nil) wf :=
    Test.LBEval.deterministic hr (ev_node hwf)
  have hv : Val ρW (.app (.construct iidW 1 List.nil) wf) :=
    ⟨final_node hvf.1, by simp [closedn, closednL, hvf.2]⟩
  refine ⟨hv, ?_⟩
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi ρW) H ν0 Γ (mNd ηW f) γ =
      Block.ctorVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W) 0 1
        Fin.elim0 ![den E (MR hm hi ρW) H ν0 Γ f γ] := by
    rw [mNd, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
  have hne : Block.ctorVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W) 0 1
      Fin.elim0 ![den E (MR hm hi ρW) H ν0 Γ f γ] ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi ρW).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [level_w] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 0 1 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W) 0
        (fun x => hsA _ _ x) 0 1 Fin.elim0 ![den E (MR hm hi ρW) H ν0 Γ f γ] := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_W hm hi hsA hHi γ (Block.tgt E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0
    0 1 Fin.elim0)]
  refine (SR hm hi ρW).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWW' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  refine ⟨hv, fun h0 => by simp at h0, fun _ => ⟨wf, hvf, rfl, ?_⟩⟩
  rintro ⟨⟨i, hi1⟩, tv, htv⟩ vb hvb hrb
  obtain rfl : i = 0 := by simp at hi1; omega
  have hB : E[Γ] ⊢ mB ηB : .sort (.succ .zero) := indB_typed hb
  have hW' : E[Γ.snoc (mB ηB)] ⊢ mW ηW : .sort (.succ .zero) := mW_typed hw
  have hrx : (SR hm hi ρW).RelO ((MR hm hi ρW).decode (den E (MR hm hi ρW) H ν0 Γ (mB ηB) γ))
      (tv ⟨0, by simp⟩) vb := by
    have h0 := hrb ⟨0, by simp⟩
    have eB : den E (MR hm hi ρW) H ν0 Γ (mB ηB) γ =
        H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0 := by
      simp only [mB, den_ind]
      rw [hHB]
      congr 1 <;> funext i <;> exact i.elim0
    rw [eB]; exact h0
  have C := comp_app_val hE HS hΓ hB hW' (by simp) hγ hrf hvb hrx
  refine compR_mono ρW (fun w hw' => ?_) C
  rw [decode_W hm hi hsA hHi _ (Block.tgt E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0
    0 1 Fin.elim0)] at hw'
  obtain ⟨y1, hy1, hr1⟩ := hw'
  beta_reduce
  have hr1' : RWt hm hi (H₀.ind ηB₀ 0 Fin.elim0 Fin.elim0 Fin.elim0)
      ((SKW hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0 ⟨0, Block.tgt E₀ (MR hm hi ρW) H₀
        (wBlock ηB₀) Fin.elim0 Fin.elim0 0 1 Fin.elim0⟩) y1) w :=
    (hWW' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y1 w).1 hr1)
  refine rwt_transfer hm hi hsA ?_ y1 _ ?_ w hr1'
  · congr 1
    funext i; exact i.elim0
  · rw [hy1]
    exact ((MR hm hi ρW).enc_toElt _).symm

include hE HS hw hb hWW' hsA hHc hHi hEpc in
/-- **`W.leaf` is realised by `construct iidW 0 []`.** -/
theorem real_leafW {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) :
    Real E H (SR hm hi ρW) Ep (canonPf E) Γ (mL ηW) (mW ηW) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ mL ηW : mW ηW := mL_typed hw
  have hT : E[Γ] ⊢ mW ηW : .sort (.succ .zero) := mW_typed hw
  have hpf : canonPf E Γ (mL ηW) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mL ηW) = .construct iidW 0 List.nil := by
    have hpf' := hpf
    rw [mL] at hpf'
    rw [mL, erS, boxIf_of_not hpf', hEpc]
    simp [mkApps]
  have hv : Val ρW (.construct iidW 0 List.nil) := ⟨final_leaf, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρW hv ?_
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi ρW) H ν0 Γ (mL ηW) γ =
      Block.ctorVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W) 0 0
        Fin.elim0 Fin.elim0 := by
    rw [mL, den_ctor, hHc]
    congr 1 <;> funext i <;> exact i.elim0
  have hne : Block.ctorVal E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W) 0 0
      Fin.elim0 Fin.elim0 ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi ρW).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [level_w] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 0 0 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0 (SKW hm hi W) 0
        (fun x => hsA _ _ x) 0 0 Fin.elim0 Fin.elim0 := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_W hm hi hsA hHi γ (Block.tgt E₀ (MR hm hi ρW) H₀ (wBlock ηB₀) Fin.elim0 Fin.elim0
    0 0 Fin.elim0)]
  refine (SR hm hi ρW).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWW' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  exact ⟨hv, fun _ => rfl, fun h0 => absurd rfl h0⟩

end NaturalModel.Struct3.SK.WB
