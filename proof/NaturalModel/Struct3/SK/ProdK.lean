import NaturalModel.Struct3.SK.AsmK
import NaturalModel.Struct3.NatBProg
import EraseProof.Test.NVQPBlocks

open Metalean.OldSet

/-!
# `Prod` with a relation that reads its parameters

`Prod.{u, v} (α : Type u) (β : Type v)` (`prBlock`: two levels, two parameters, one constructor
with the fields `fst : α`, `snd : β`) in the assembly tower with codes per block and arguments
(`asmSmallKK`). The relation of a tree of `Prod` at the parameter values `pv` is

  `v = construct iidP 0 [] · wa · wb` with `wa` realising `fst` at `⟦α⟧ = pv 0` and `wb` realising
  `snd` at `⟦β⟧ = pv 1`,

which uses the parameter values; with one code per type (`SmallModel`) it could not be
stated, since `Tree … pv` and `Tree … pv'` may be equal types.

* `WP`: the relation family (the relation above on the trees of `prBlock` in every environment,
  every closed final value elsewhere), `relP_Prod`;
* `ctorVal_specP`: a defined constructor value of `Prod` is the code of the tree with the given
  fields;
* `real_ctorP`: `Prod.mk a b` is realised by `construct iidP 0 [] · ⌜a⌝ · ⌜b⌝`, for `Prod` declared
  after any prefix.
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics EraseProof Cardinal
open EraseProof.Test.NVS (ppSig mPP mPPmk)
open EraseProof.Test.NVQP (prBlock prLevel prBlock_wf mPr_typed mPrmk_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)

universe u

/-! ## The λ□ environment -/

def iidP : InductiveId := ⟨mutualBlockKername [`Prod], 0⟩

def bodyP : OneInductiveBody :=
  { name := Erasure.nameToString `Prod, propositional := false,
    ctors := [⟨Erasure.nameToString `Prod.mk, 2⟩], projs := [] }

/-- The λ□ environment: `Prod`, and NV-0's `B`. -/
def lenvP : GlobalDeclarations :=
  (mutualBlockKername [`Prod], .inductiveDecl ⟨.finite, 0, [bodyP]⟩) :: NV0.lenvB

def ρP : RParams := ⟨defaultFlags, lenvP, fun _ _ => .box, fun _ _ => .box⟩

theorem lookup_mk : lookupCtor lenvP iidP 0 =
    some (⟨.finite, 0, [bodyP]⟩, bodyP, ⟨Erasure.nameToString `Prod.mk, 2⟩) := rfl

/-- The λ□ value of `Prod.mk` applied to two values. -/
def pairV (a b : LBTerm) : LBTerm := .app (.app (.construct iidP 0 List.nil) a) b

theorem ev_pair {a b wa wb : LBTerm} (ha : Ev ρP a wa) (hb : Ev ρP b wb) :
    Ev ρP (pairV a b) (pairV wa wb) :=
  LBEval.construct (args := wa :: List.nil) rfl lookup_mk
    (LBEval.construct (args := List.nil) rfl lookup_mk (.atom rfl) (by decide) ha)
    (by simp [bodyP]) hb

theorem final_pair {wa wb : LBTerm} (ha : Final ρP wa) (hb : Final ρP wb) :
    Final ρP (pairV wa wb) :=
  ⟨ev_pair ha.1 hb.1, fun _ hr => Test.LBEval.deterministic hr (ev_pair ha.1 hb.1)⟩

theorem val_pair {wa wb : LBTerm} (ha : Val ρP wa) (hb : Val ρP wb) : Val ρP (pairV wa wb) :=
  ⟨final_pair ha.1 hb.1, by simp only [pairV, closedn, Bool.and_eq_true]; exact ⟨⟨rfl, ha.2⟩, hb.2⟩⟩

/-! ## The model and the relation family -/

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev MP : StructModel.{u} :=
  asmTower κ hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρP)

noncomputable abbrev SPs : AsmStruct (MP hm hi) (kleene.{u} ρP) :=
  asmTowerStruct hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρP)

/-- The relation of a tree of `Prod` at the parameter values `pv`: the λ□ pair of realizers of
the fields, at the types `pv 0`, `pv 1`. -/
def WPr {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MP hm hi)} {us : Fin 2 → ℕ}
    {pv : Fin 2 → (MP hm hi).Obj} {x : IdxSet (MP hm hi) ppSig} :
    Block.Tree E (MP hm hi) H prBlock us pv x → LBTerm → Prop
  | .sup _ a _, v => Val ρP v ∧ ∃ wa wb, v = pairV wa wb ∧ Val ρP wa ∧ Val ρP wb ∧
      (SPs hm hi).RelO ((MP hm hi).decode (pv 0)) (a.2.1 0) wa ∧
      (SPs hm hi).RelO ((MP hm hi).decode (pv 1)) (a.2.1 1) wb

/-- A tree with its block and arguments. -/
abbrev PackT {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MP hm hi)) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ, Σ pv : Fin ι.nparams → (MP hm hi).Obj,
    Σ x : IdxSet (MP hm hi) ι, Block.Tree E (MP hm hi) H I us pv x

/-- **The relation family**: `WPr` on the trees of `prBlock`, every closed final value elsewhere. -/
def WP : TreeRelK (MP hm hi) LBTerm :=
  fun {_} E H {ι} I us pv x t v => Val ρP v ∧
    ∀ (us' : Fin 2 → ℕ) (pv' : Fin 2 → (MP hm hi).Obj) (x' : IdxSet (MP hm hi) ppSig)
      (t' : Block.Tree E (MP hm hi) H prBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackT hm hi E H) = ⟨ppSig, prBlock, us', pv', x', t'⟩ →
        WPr hm hi t' v

theorem wP_iff {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MP hm hi)} {us : Fin 2 → ℕ}
    {pv : Fin 2 → (MP hm hi).Obj} {x : IdxSet (MP hm hi) ppSig}
    (t : Block.Tree E (MP hm hi) H prBlock us pv x) (v : LBTerm) :
    WP hm hi E H prBlock us pv x t v ↔ WPr hm hi t v := by
  constructor
  · intro h; exact h.2 us pv x t rfl
  · intro h
    refine ⟨?_, fun us' pv' x' t' e => ?_⟩
    · cases t with | sup _ a _ => exact h.1
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h

variable (W : TreeRelK (MP hm hi) LBTerm)
  (hWP : ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MP hm hi)} {us : Fin 2 → ℕ}
    {pv : Fin 2 → (MP hm hi).Obj} {x : IdxSet (MP hm hi) ppSig}
    (t : Block.Tree E (MP hm hi) H prBlock us pv x) (v : LBTerm),
    W E H prBlock us pv x t v ↔ WPr hm hi t v)

/-- The small types of the model, for a relation family `W` that is `WPr` on the trees of
`Prod` (`hWP`; `WP` is one, `wP_iff`). -/
noncomputable abbrev SKP : SmallModelK (MP hm hi) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρP) W

include hWP in
/-- **The relation of the code of a tree of `Prod`.** -/
theorem relP_Prod {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MP hm hi)} {us : Fin 2 → ℕ}
    {pv : Fin 2 → (MP hm hi).Obj} {x : IdxSet (MP hm hi) ppSig} {k : ℕ}
    (h : (SKP hm hi W).Small k (Block.Tree E (MP hm hi) H prBlock us pv x))
    (y : (MP hm hi).El ((SKP hm hi W).codeK h)) (v : LBTerm) :
    (SPs hm hi).Rel ((SKP hm hi W).codeK h) y v ↔ WPr hm hi ((SKP hm hi W).codeKEquiv h y) v :=
  (rel_codeKK hm hi _ _ W h y v).trans (hWP _ v)

/-! ## Constructor values -/

/-- The fields of a tree of `Prod`. -/
def fieldsP {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MP hm hi)} {us : Fin 2 → ℕ}
    {pv : Fin 2 → (MP hm hi).Obj} {x : IdxSet (MP hm hi) ppSig} :
    Block.Tree E (MP hm hi) H prBlock us pv x → Fin 2 → (MP hm hi).Obj
  | .sup _ a _ => a.2.1

theorem level_prBlock {ζ : Sigs} (us : Fin 2 → ℕ) :
    (prBlock (ζ := ζ)).level.eval us = max (us 0) (us 1) + 1 := by
  simp only [prLevel, Level.eval_max, Level.eval_succ, Level.eval_param]
  show max (us 0 + 1) (us 1 + 1) = _
  omega

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MP hm hi)}

/-- A constructor value of `Prod` that is not `none` is the code of a tree with these fields. -/
theorem ctorVal_specP (us : Fin 2 → ℕ) (pv : Fin 2 → (MP hm hi).Obj) (s : Fin 1)
    (c : Fin (ppSig.nctors s)) (fv : Fin 2 → (MP hm hi).Obj) (rv : Fin 0 → (MP hm hi).Obj)
    (h : Block.ctorVal E₀ (MP hm hi) H₀ prBlock us pv (SKP hm hi W) s c fv rv ≠ none) :
    ∃ (xi : IdxSet (MP hm hi) ppSig)
      (hs : (SKP hm hi W).Small (max (us 0) (us 1)) (Block.Tree E₀ (MP hm hi) H₀ prBlock us pv xi))
      (t : Block.Tree E₀ (MP hm hi) H₀ prBlock us pv xi),
      Block.ctorVal E₀ (MP hm hi) H₀ prBlock us pv (SKP hm hi W) s c fv rv =
        (MP hm hi).enc ⟨max (us 0) (us 1) + 1, (SKP hm hi W).codeK hs⟩
          (((SKP hm hi W).codeKEquiv hs).symm t) ∧
      fieldsP hm hi t = fv := by
  unfold Block.ctorVal at h ⊢
  rw [level_prBlock] at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨_, h1 _, _, rfl, rfl⟩
  all_goals exact absurd rfl h

/-! ## `Prod.mk` is realised -/

open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive ppSig)} {H : HeadSem ζ (MP hm hi)}
  (hE : EnvWF E) (HS : HeadSound E (MP hm hi) H ν0) (hp : (E.get η).block = prBlock)
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal E₀ (MP hm hi) H₀ prBlock us pv (SKP hm hi W) s c fv rv)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor η s c args = mkApps (.construct iidP c List.nil) args)
include hWP hE HS hp hHc hEpc

/-- **`Prod.mk a b` is realised by the λ□ pair of the realizers of `a` and `b`**, whose relations are
read from the values of the parameters `α`, `β`. -/
theorem real_ctorP {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ls : Fin 2 → Level 0}
    {ps : Fin 2 → Expr ζ 0 n} {fds : Fin 2 → Expr ζ 0 n} {recFds : Fin 0 → Expr ζ 0 n}
    {T A0 A1 : Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor η 0 0 ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0)
    (ih0 : Real E H (SPs hm hi) Ep (canonPf E) Γ (fds 0) A0)
    (ih1 : Real E H (SPs hm hi) Ep (canonPf E) Γ (fds 1) A1)
    (hA0 : ∀ γ, CtxVal E (MP hm hi) H ν0 Γ γ →
      den E (MP hm hi) H ν0 Γ A0 γ = den E (MP hm hi) H ν0 Γ (ps 0) γ)
    (hA1 : ∀ γ, CtxVal E (MP hm hi) H ν0 Γ γ →
      den E (MP hm hi) H ν0 Γ A1 γ = den E (MP hm hi) H ν0 Γ (ps 1) γ) :
    Real E H (SPs hm hi) Ep (canonPf E) Γ (.ctor η 0 0 ls ps fds recFds) T := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (.ctor η 0 0 ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 hl
  have her : erS Ep (canonPf E) Γ (.ctor η 0 0 ls ps fds recFds) =
      pairV (erS Ep (canonPf E) Γ (fds 0)) (erS Ep (canonPf E) Γ (fds 1)) := by
    rw [erS, boxIf_of_not hpf, hEpc]
    simp [List.ofFn_succ, pairV, mkApps]
  have hsub : ∀ a b : LBTerm, substl σ (pairV a b) = pairV (substl σ a) (substl σ b) := by
    intro a b
    simp only [pairV, substl_app]
    rw [substl_closed _ _ rfl]
  rw [her, hsub]
  have CA0 := ih0 γ σ hσ
  have CA1 := ih1 γ σ hσ
  obtain ⟨w0, hw0⟩ := CA0.1
  obtain ⟨w1, hw1⟩ := CA1.1
  obtain ⟨hv0, hr0⟩ := CA0.2 w0 hw0
  obtain ⟨hv1, hr1⟩ := CA1.2 w1 hw1
  have hv : Val ρP (pairV w0 w1) := val_pair hv0 hv1
  refine ⟨⟨_, ev_pair hw0 hw1⟩, fun r hr => ?_⟩
  obtain rfl : r = pairV w0 w1 := Test.LBEval.deterministic hr (ev_pair hw0 hw1)
  refine ⟨hv, ?_⟩
  -- the value of the constructor
  have hdec := decode_of_typ hE HS hΓ hT hγ
  have e : den E (MP hm hi) H ν0 Γ (.ctor η 0 0 ls ps fds recFds) γ =
      Block.ctorVal E₀ (MP hm hi) H₀ prBlock (fun i => (ls i).eval ν0)
        (fun p => den E (MP hm hi) H ν0 Γ (ps p) γ) (SKP hm hi W) 0 0
        (fun f => den E (MP hm hi) H ν0 Γ (fds f) γ)
        (fun f => den E (MP hm hi) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MP hm hi).decode (den E (MP hm hi) H ν0 Γ T γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MP hm hi) H₀ prBlock (fun i => (ls i).eval ν0)
      (fun p => den E (MP hm hi) H ν0 Γ (ps p) γ) (SKP hm hi W) 0 0
      (fun f => den E (MP hm hi) H ν0 Γ (fds f) γ)
      (fun f => den E (MP hm hi) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MP hm hi).enc_ne_zero h1]; simp
  obtain ⟨xi, hs, t, ht, hfv⟩ := ctorVal_specP hm hi W _ _ 0 0 _ _ hne
  have hA := ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA]
  refine (SPs hm hi).relO_enc.2 ((relP_Prod hm hi W hWP hs _ _).2 ?_)
  rw [Equiv.apply_symm_apply]
  cases t with
  | sup x a ch =>
    simp only [fieldsP] at hfv
    refine ⟨hv, w0, w1, rfl, hv0, hv1, ?_, ?_⟩
    · rw [hfv]; rw [hA0 γ hγ] at hr0; exact hr0
    · rw [hfv]; rw [hA1 γ hγ] at hr1; exact hr1

end NaturalModel.Struct3.SK
