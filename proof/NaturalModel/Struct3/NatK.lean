import NaturalModel.Struct3.BlockKB
import NaturalModel.Struct3.NatI

open Metalean.OldSet

/-!
# `Nat` and `B` in one λ□ environment

The λ□ environment `lenvNB` declares `Nat` and `B` (parameters `ρNB`). The file proves over `ρNB`
the evaluation lemmas of `NatI.lean` for the constructors of `Nat` and for its recursor: the values
of `zero` and `succ`, the unfolding of the fixpoint, and its application to `zero` and to a
successor.
-/

namespace NaturalModel.Struct3.NatK

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mZ_typed mS_typed)
open EraseProof.Test.NV1 (bSig bBlock)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.NatI (iidN bodyN lenvN recHN fixN defsN brsN csubst_cl subst_recHN)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum)
open Cardinal

universe u

/-! ## The λ□ environment and the relation family -/

def lenvNB : GlobalDeclarations := lenvN ++ NV0.lenvB

def ρNB : RParams := ⟨defaultFlags, lenvNB, fun _ _ => .box, fun _ _ => .box⟩

/-- Constructors without ordinary fields and with at most one recursive field without
arguments. -/
def Unary {M : StructModel.{u}} (D : BKey M) : Prop :=
  ∀ s c, (D.ι.ctors s c).nfields = 0 ∧ (D.ι.ctors s c).nrecFields ≤ 1 ∧
    ∀ r, (D.ι.ctors s c).recursiveArity r = 0

open Classical in
/-- The λ□ name of a block. -/
noncomputable def nmNB {M : StructModel.{u}} (D : BKey M) : InductiveId :=
  if ∃ s c, 0 < (D.ι.ctors s c).nrecFields then iidN else EraseProof.Test.NV1.iidB

open Classical in
/-- The unary encoding of a tree. -/
noncomputable def encU (nm : InductiveId) {M : StructModel.{u}} {D : BKey M}
    {us : Fin D.ι.nlevels → ℕ} {pv : Fin D.ι.nparams → M.Obj} :
    {xi : IdxSet M D.ι} → KTree D us pv xi → LBTerm
  | _, .sup x a ch =>
    if h : Nonempty (Block.Pos D.E M D.H D.I us pv x a)
    then .app (.construct nm a.1.val List.nil) (encU nm (ch (Classical.choice h)))
    else .construct nm a.1.val List.nil

/-- **The relation family**, for every block. -/
def WNB {M : StructModel.{u}} (D : BKey M) (us : Fin D.ι.nlevels → ℕ)
    (pv : Fin D.ι.nparams → M.Obj) (xi : IdxSet M D.ι) (t : KTree D us pv xi) (v : LBTerm) :
    Prop :=
  Val ρNB v ∧ (Unary D → v = encU (nmNB D) t)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev MNB : StructModel.{u} := MR hm hi ρNB
noncomputable abbrev SNB : AsmStruct (MNB hm hi) (kleene.{u} ρNB) := SR hm hi ρNB

/-- The block interpretation. -/
noncomputable abbrev IndNB : IndInterp (MNB hm hi) :=
  asmIndK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρNB)
    (fun D => relP (κ := κ) WNB D)

variable {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MNB hm hi))

abbrev DN : BKey (MNB hm hi) := ⟨ζ₀, E₀, H₀, nSig, nBlock⟩

noncomputable abbrev SKN : SmallModel (MNB hm hi) :=
  asmSmallK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρNB)
    (fun D => relP (κ := κ) WNB D) (DN hm hi E₀ H₀)

abbrev TreeNK (us : Fin 0 → ℕ) (pv : Fin 0 → (MNB hm hi).Obj) (xi : IdxSet (MNB hm hi) nSig) :
    Type u :=
  KTree (DN hm hi E₀ H₀) us pv xi

noncomputable abbrev encNK {us : Fin 0 → ℕ} {pv : Fin 0 → (MNB hm hi).Obj}
    {xi : IdxSet (MNB hm hi) nSig} (t : TreeNK hm hi E₀ H₀ us pv xi) : LBTerm :=
  encU iidN t

theorem argsUN : ArgsUnique (DN hm hi E₀ H₀) :=
  argsUnique_of _ rfl rfl rfl fun _ => rfl

theorem unary_N : Unary (DN hm hi E₀ H₀) := by
  intro s c
  obtain rfl : s = 0 := Subsingleton.elim _ _
  fin_cases c
  · exact ⟨rfl, Nat.zero_le _, fun r => r.elim0⟩
  · exact ⟨rfl, le_refl _, fun r => by fin_cases r; rfl⟩

theorem nm_N : nmNB (DN hm hi E₀ H₀) = iidN := by
  unfold nmNB
  split
  · rfl
  · rename_i h; exact absurd ⟨0, 1, Nat.one_pos⟩ h

/-- The relation of the code of a tree of `Nat`. -/
theorem relN {us : Fin 0 → ℕ} {pv : Fin 0 → (MNB hm hi).Obj} {xi : IdxSet (MNB hm hi) nSig}
    (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi))
    (x : (MNB hm hi).El ((SKN hm hi E₀ H₀).code hs)) (v : LBTerm) :
    (SNB hm hi).Rel ((SKN hm hi E₀ H₀).code hs) x v ↔
      Val ρNB v ∧ v = encNK hm hi E₀ H₀ ((SKN hm hi E₀ H₀).codeEquiv hs x) := by
  refine (rel_codeK_tree hm hi _ _ WNB (argsUN hm hi E₀ H₀) hs x v).trans ?_
  unfold WNB
  rw [nm_N]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 (unary_N hm hi E₀ H₀)⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩

/-! ## Positions and the encoding of a node -/

section Pos

variable {us : Fin 0 → ℕ} {pv : Fin 0 → (MNB hm hi).Obj}

abbrev PosNK (x : IdxSet (MNB hm hi) nSig)
    (a : Block.Shape E₀ (MNB hm hi) H₀ nBlock us pv x) :=
  Block.Pos E₀ (MNB hm hi) H₀ nBlock us pv x a

theorem pos_empty {x : IdxSet (MNB hm hi) nSig}
    {a : Block.Shape E₀ (MNB hm hi) H₀ nBlock us pv x}
    (h : a.1.val = 0) : IsEmpty (PosNK hm hi E₀ H₀ x a) := by
  obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
  simp only at h
  subst h
  exact ⟨fun b => b.1.elim0⟩

theorem pos_subsingleton {x : IdxSet (MNB hm hi) nSig}
    (a : Block.Shape E₀ (MNB hm hi) H₀ nBlock us pv x) :
    Subsingleton (PosNK hm hi E₀ H₀ x a) := by
  obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
  match c, hc with
  | 0, _ => exact ⟨fun b => b.1.elim0⟩
  | 1, _ =>
    refine ⟨fun ⟨f, tv, htv⟩ ⟨f', tv', htv'⟩ => ?_⟩
    obtain rfl : f = f' := Subsingleton.elim _ _
    obtain rfl : tv = tv' := funext fun i => (Fin.cast (by fin_cases f; rfl) i).elim0
    rfl

theorem pos_nonempty {x : IdxSet (MNB hm hi) nSig}
    {a : Block.Shape E₀ (MNB hm hi) H₀ nBlock us pv x}
    (h : a.1.val = 1) : Nonempty (PosNK hm hi E₀ H₀ x a) := by
  obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
  simp only at h
  subst h
  exact ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, trivial⟩⟩

theorem encN_zero {x : IdxSet (MNB hm hi) nSig}
    (a : Block.Shape E₀ (MNB hm hi) H₀ nBlock us pv x)
    (ch : (b : PosNK hm hi E₀ H₀ x a) → TreeNK hm hi E₀ H₀ us pv
      (Block.src E₀ (MNB hm hi) H₀ nBlock us pv x a b))
    (h : a.1.val = 0) : encNK hm hi E₀ H₀ (.sup x a ch) = .construct iidN 0 List.nil := by
  have he := pos_empty hm hi E₀ H₀ h
  have hne : ¬ Nonempty (PosNK hm hi E₀ H₀ x a) := fun ⟨b⟩ => he.false b
  rw [encNK, encU]
  simp only [hne, ↓reduceDIte, h]

theorem encN_succ {x : IdxSet (MNB hm hi) nSig}
    (a : Block.Shape E₀ (MNB hm hi) H₀ nBlock us pv x)
    (ch : (b : PosNK hm hi E₀ H₀ x a) → TreeNK hm hi E₀ H₀ us pv
      (Block.src E₀ (MNB hm hi) H₀ nBlock us pv x a b))
    (b : PosNK hm hi E₀ H₀ x a) :
    encNK hm hi E₀ H₀ (.sup x a ch) = .app (.construct iidN 1 List.nil) (encNK hm hi E₀ H₀ (ch b)) := by
  have hs := pos_subsingleton hm hi E₀ H₀ a
  have hne : Nonempty (PosNK hm hi E₀ H₀ x a) := ⟨b⟩
  have h1 : a.1.val = 1 := by
    have := a.1.isLt
    by_contra hc
    exact (pos_empty hm hi E₀ H₀ (show a.1.val = 0 by change _ < 2 at this; omega)).false b
  rw [encNK, encU]
  simp only [hne, ↓reduceDIte, h1]
  rw [Subsingleton.elim (Classical.choice hne) b]

end Pos

/-! ## Constructor values -/

/-- A constructor value of `Nat` that is not `none` is a tree; its encoding is `construct 0` for
`zero`, and `construct 1` applied to the encoding of the tree of the recursive field for
`succ`. -/
theorem ctorVal_specN (us : Fin 0 → ℕ) (pv : Fin 0 → (MNB hm hi).Obj) (s : Fin 1)
    (c : Fin (nSig.nctors s)) (fv : Fin (nSig.ctors s c).nfields → (MNB hm hi).Obj)
    (rv : Fin (nSig.ctors s c).nrecFields → (MNB hm hi).Obj)
    (h : Block.ctorVal E₀ (MNB hm hi) H₀ nBlock us pv
      (SKN hm hi E₀ H₀) s c fv rv ≠ none) :
    ∃ (xi : IdxSet (MNB hm hi) nSig) (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi))
      (t : TreeNK hm hi E₀ H₀ us pv xi),
      Block.ctorVal E₀ (MNB hm hi) H₀ nBlock us pv
        (SKN hm hi E₀ H₀) s c fv rv =
        (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs⟩ (((SKN hm hi E₀ H₀).codeEquiv hs).symm t) ∧
      (c.val = 0 → encNK hm hi E₀ H₀ t = .construct iidN 0 List.nil) ∧
      ∀ f, ∃ (xi' : IdxSet (MNB hm hi) nSig) (hs' : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi'))
        (t' : TreeNK hm hi E₀ H₀ us pv xi'),
        rv f = (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs'⟩ (((SKN hm hi E₀ H₀).codeEquiv hs').symm t') ∧
        encNK hm hi E₀ H₀ t = .app (.construct iidN 1 List.nil) (encNK hm hi E₀ H₀ t') := by
  fin_cases s
  fin_cases c
  · unfold Block.ctorVal at h ⊢
    simp only [nBlock, Level.eval_succ, Level.eval_zero] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact ⟨_, h1 _, _, rfl, fun _ => encN_zero hm hi E₀ H₀ _ _ rfl, fun f => f.elim0⟩
    all_goals exact absurd rfl h
  · unfold Block.ctorVal at h ⊢
    simp only [nBlock, Level.eval_succ, Level.eval_zero] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · refine ⟨_, h1 _, _, rfl, fun hc => absurd hc (by decide), fun f => ?_⟩
      have ha : (nSig.ctors 0 1).recursiveArity f = 0 := by fin_cases f; rfl
      let tv : Fin ((nSig.ctors 0 1).recursiveArity f) → (MNB hm hi).Obj :=
        fun i => (Fin.cast ha i).elim0
      have hp : CtxVal E₀ (MNB hm hi) H₀ us
          ((nBlock (ζ := ζ₀)).params ++ ((nBlock (ζ := ζ₀)).ctors 0 1).ordinaryTele ++
            (((nBlock (ζ := ζ₀)).ctors 0 1).recursive f).tele)
          (Fin.append (Fin.append pv fv) tv) := by fin_cases f; trivial
      refine ⟨_, h1 _, _, ?_, encN_succ hm hi E₀ H₀ _ _ ?b⟩
      case b => exact ⟨f, tv, hp⟩
      erw [Equiv.symm_apply_apply, (MNB hm hi).enc_toElt]
      fin_cases f; rfl
    all_goals exact absurd rfl h

/-! ## λ□ values of `Nat` -/

theorem lookup_succ : lookupCtor lenvNB iidN 1 =
    some (⟨.finite, 0, [bodyN]⟩, bodyN, ⟨toString `Nat.succ, 1⟩) := rfl

theorem ev_c0 : Ev ρNB (.construct iidN 0 List.nil) (.construct iidN 0 List.nil) := .atom rfl

theorem final_c0 : Final ρNB (.construct iidN 0 List.nil) :=
  ⟨ev_c0, fun _ hw => Test.LBEval.deterministic hw ev_c0⟩

theorem ev_c1 {a w : LBTerm} (h : Ev ρNB a w) :
    Ev ρNB (.app (.construct iidN 1 List.nil) a) (.app (.construct iidN 1 List.nil) w) :=
  LBEval.construct (args := List.nil) rfl lookup_succ (.atom rfl) (by decide) h

theorem final_c1 {w : LBTerm} (hw : Final ρNB w) :
    Final ρNB (.app (.construct iidN 1 List.nil) w) :=
  ⟨ev_c1 hw.1, fun _ hr => Test.LBEval.deterministic hr (ev_c1 hw.1)⟩

theorem ev_c1_iff {a w r : LBTerm} (h : Ev ρNB a w) :
    Ev ρNB (.app (.construct iidN 1 List.nil) a) r ↔ r = .app (.construct iidN 1 List.nil) w :=
  ⟨fun hr => Test.LBEval.deterministic hr (ev_c1 h), fun e => e ▸ ev_c1 h⟩

section Trees

/-- A realizer of a value of `Nat` given as a tree is the encoding of the tree. -/
theorem real_tree {xi : IdxSet (MNB hm hi) nSig} {us : Fin 0 → ℕ} {pv : Fin 0 → (MNB hm hi).Obj}
    (hs hs' : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi)) (t : TreeNK hm hi E₀ H₀ us pv xi) {w : LBTerm}
    (h : (SNB hm hi).RelO ⟨1, (SKN hm hi E₀ H₀).code hs⟩
      ((MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs'⟩ (((SKN hm hi E₀ H₀).codeEquiv hs').symm t)) w) :
    w = encNK hm hi E₀ H₀ t := by
  have h' := (SNB hm hi).relO_enc.1 h
  have h2 := ((relN hm hi E₀ H₀ hs _ _).1 h').2
  simpa using h2

/-- The encoding of a tree realises its value. -/
theorem tree_real {xi : IdxSet (MNB hm hi) nSig} {us : Fin 0 → ℕ} {pv : Fin 0 → (MNB hm hi).Obj}
    (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv xi)) (t : TreeNK hm hi E₀ H₀ us pv xi)
    (hv : Val ρNB (encNK hm hi E₀ H₀ t)) :
    (SNB hm hi).RelO ⟨1, (SKN hm hi E₀ H₀).code hs⟩
      ((MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs⟩ (((SKN hm hi E₀ H₀).codeEquiv hs).symm t)) (encNK hm hi E₀ H₀ t) := by
  refine (SNB hm hi).relO_enc.2 ((relN hm hi E₀ H₀ hs _ _).2 ?_)
  rw [Equiv.apply_symm_apply]
  exact ⟨hv, rfl⟩

end Trees

section CtorG

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive nSig)} {H : HeadSem ζ (MNB hm hi)}
  (hE : EnvWF E) (HS : HeadSound E (MNB hm hi) H ν0) (hn : (E.get η).block = nBlock)
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀)
      s c fv rv)
  {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin (nSig.nctors 0)}
  {ls : Fin nSig.nlevels → Level 0} {ps : Fin nSig.nparams → Expr ζ 0 n}
  {fds : Fin (nSig.ctors 0 c).nfields → Expr ζ 0 n}
  {recFds : Fin (nSig.ctors 0 c).nrecFields → Expr ζ 0 n}
  {γ : Fin n → (MNB hm hi).Obj}
include hE HS hn hHc hΓ

/-- The value of a constructor of `Nat`, and the semantic type `⟦Nat⟧`. -/
theorem ctor_valueG (hty : E[Γ] ⊢ .ctor η 0 c ls ps fds recFds : mN η)
    (hγ : CtxVal E (MNB hm hi) H ν0 Γ γ) :
    ∃ (xi : IdxSet (MNB hm hi) nSig) (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀
        (fun i => (ls i).eval ν0) (fun p => den E (MNB hm hi) H ν0 Γ (ps p) γ) xi))
      (t : TreeNK hm hi E₀ H₀ _ _ xi),
      den E (MNB hm hi) H ν0 Γ (.ctor η 0 c ls ps fds recFds) γ =
        (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs⟩ (((SKN hm hi E₀ H₀).codeEquiv hs).symm t) ∧
      (c.val = 0 → encNK hm hi E₀ H₀ t = .construct iidN 0 List.nil) ∧
      (∀ f, ∃ (xi' : IdxSet (MNB hm hi) nSig) (hs' : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀
          (fun i => (ls i).eval ν0) (fun p => den E (MNB hm hi) H ν0 Γ (ps p) γ) xi'))
        (t' : TreeNK hm hi E₀ H₀ _ _ xi'),
        den E (MNB hm hi) H ν0 Γ (recFds f) γ =
          (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs'⟩ (((SKN hm hi E₀ H₀).codeEquiv hs').symm t') ∧
        encNK hm hi E₀ H₀ t = .app (.construct iidN 1 List.nil) (encNK hm hi E₀ H₀ t')) ∧
      (MNB hm hi).decode (den E (MNB hm hi) H ν0 Γ (mN η) γ) =
        ⟨1, (SKN hm hi E₀ H₀).code hs⟩ := by
  have hind : E[Γ] ⊢ mN η : .sort (.succ .zero) := indN_typed hn
  have hdec := decode_of_typ hE HS hΓ hind hγ
  have e : den E (MNB hm hi) H ν0 Γ (.ctor η 0 c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MNB hm hi) H₀ nBlock
        (fun i => (ls i).eval ν0) (fun p => den E (MNB hm hi) H ν0 Γ (ps p) γ) (SKN hm hi E₀ H₀)
        0 c (fun f => den E (MNB hm hi) H ν0 Γ (fds f) γ)
        (fun f => den E (MNB hm hi) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MNB hm hi).decode (den E (MNB hm hi) H ν0 Γ (mN η) γ)).1 ≠ 0 := by
    rw [hdec]; simp
  have hne : Block.ctorVal E₀ (MNB hm hi) H₀ nBlock
      (fun i => (ls i).eval ν0) (fun p => den E (MNB hm hi) H ν0 Γ (ps p) γ) (SKN hm hi E₀ H₀)
      0 c (fun f => den E (MNB hm hi) H ν0 Γ (fds f) γ)
      (fun f => den E (MNB hm hi) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MNB hm hi).enc_ne_zero h1]; simp
  obtain ⟨xi, hs, t, ht, h0, hrec⟩ := ctorVal_specN hm hi E₀ H₀ _ _ 0 c _ _ hne
  exact ⟨xi, hs, t, e.trans ht, h0, hrec,
    VDecideB.ty_eq_of_enc h1 (hy.trans (e.trans ht))⟩

variable {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor η s c args = mkApps (.construct iidN c List.nil) args)
include hEpc

/-- **The constructors of `Nat` are realised by their erasures**, with the informative relation:
`zero ↦ construct 0`, `succ n ↦ construct 1 · ⌜n⌝`. -/
theorem real_ctorG (hty : E[Γ] ⊢ .ctor η 0 c ls ps fds recFds : mN η)
    (ihrec : ∀ f, Real E H (SNB hm hi) Ep (canonPf E) Γ (recFds f) (mN η)) :
    Real E H (SNB hm hi) Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) (mN η) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hp : canonPf E Γ (.ctor η 0 c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty (indN_typed hn)).not.2 (by simp)
  obtain ⟨xi, hs, t, ht, h0, hrec, hA⟩ := ctor_valueG hm hi E₀ H₀ hE HS hn hHc hΓ hty hγ
  rw [erS, boxIf_of_not hp, ht, hA, hEpc]
  fin_cases c
  · have hv : Val ρNB (encNK hm hi E₀ H₀ t) := by rw [h0 rfl]; exact ⟨final_c0, rfl⟩
    change Comp (SNB hm hi) _ _ (substl σ (LBTerm.construct iidN 0 List.nil))
    rw [substl_closed _ _ rfl, ← h0 rfl]
    exact compR_val ρNB hv (tree_real hm hi E₀ H₀ hs t hv)
  · obtain ⟨xi', hs', t', hrv, henc⟩ := hrec 0
    obtain rfl : xi' = xi := (argsUN hm hi E₀ H₀ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 xi' xi).2.2
    have CA := ihrec 0 γ σ hσ
    change Comp (SNB hm hi) _ _
      (substl σ (LBTerm.app (.construct iidN 1 List.nil) (erS Ep (canonPf E) Γ (recFds 0))))
    rw [substl_app, substl_closed _ _ rfl]
    obtain ⟨w0, hw0⟩ := CA.1
    obtain ⟨hv0, hr0⟩ := CA.2 w0 hw0
    rw [hA, hrv] at hr0
    have e0 := real_tree hm hi E₀ H₀ hs hs' t' hr0
    have hv : Val ρNB (encNK hm hi E₀ H₀ t) := by
      rw [henc, ← e0]
      exact ⟨final_c1 hv0.1, by simp only [closedn, Bool.and_eq_true]; exact ⟨rfl, hv0.2⟩⟩
    refine ⟨⟨_, ev_c1 hw0⟩, fun r hr => ?_⟩
    rw [(ev_c1_iff hw0).1 hr, e0, ← henc]
    exact ⟨hv, tree_real hm hi E₀ H₀ hs t hv⟩

end CtorG
/-! ## Values of the recursor at trees -/

theorem appChain_two {M : StructModel.{u}} (g : M.Obj) (fv : Fin 0 → M.Obj) (r i : Fin 1 → M.Obj) :
    appChain (m := 0 + 1 + 1) g (Fin.append (Fin.append fv r) i) = M.app (M.app g (r 0)) (i 0) := rfl

section RecVal

variable {us : Fin 0 → ℕ} {pv : Fin 0 → (MNB hm hi).Obj} (u : ℕ)
  (mins : (s : Fin nSig.nsorts) → Fin (nSig.nctors s) → (MNB hm hi).Obj)

theorem recVal_zeroN {x : IdxSet (MNB hm hi) nSig}
    (a : Block.Shape E₀ (MNB hm hi) H₀ nBlock us pv x)
    (ch : (b : PosNK hm hi E₀ H₀ x a) → TreeNK hm hi E₀ H₀ us pv
      (Block.src E₀ (MNB hm hi) H₀ nBlock us pv x a b))
    (h : a.1 = 0) :
    Block.recVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀) u
      mins x (.sup x a ch) = mins x.1 0 := by
  obtain ⟨c, fv, hfv⟩ := a
  simp only at h
  subst h
  rfl

theorem recVal_succN {x : IdxSet (MNB hm hi) nSig}
    (a : Block.Shape E₀ (MNB hm hi) H₀ nBlock us pv x)
    (ch : (b : PosNK hm hi E₀ H₀ x a) → TreeNK hm hi E₀ H₀ us pv
      (Block.src E₀ (MNB hm hi) H₀ nBlock us pv x a b))
    (h : a.1 = 1) (b : PosNK hm hi E₀ H₀ x a) :
    Block.recVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀) u
      mins x (.sup x a ch) =
      (MNB hm hi).app ((MNB hm hi).app (mins x.1 1)
        (Block.treeVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀)
          _ (ch b)))
        (Block.recVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀) u
          mins _ (ch b)) := by
  obtain ⟨c, fv, hfv⟩ := a
  simp only at h
  subst h
  obtain ⟨⟨f, hf⟩, tv, htv⟩ := b
  change f < 1 at hf
  obtain rfl : f = 0 := by omega
  obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
  erw [Block.recVal_sup, appChain_two]
  congr 2
  · unfold Block.recFieldVals
    erw [lamLv_nil]
    split
    · rfl
    · rename_i h; exact absurd htv h
  · unfold Block.ihVals
    erw [lamLv_nil]
    split
    · rfl
    · rename_i h; exact absurd htv h

end RecVal

/-- The unfolded fixpoint. -/
def fnN (zv sv : LBTerm) : LBTerm :=
  .lambda .anon (.case (iidN, 0) (.bvar 0) ((List.nil, zv) ::
    (.anon :: List.nil, .app (.app sv (.bvar 0)) (.app (fixN zv sv) (.bvar 0))) :: List.nil))

section EvN

variable {zv sv : LBTerm} (hz : closedn 0 zv = true) (hs : closedn 0 sv = true)
include hz hs

theorem cunfold_fixN : cunfoldFix (defsN zv sv) 0 = some (0, fnN zv sv) := by
  simp [cunfoldFix, fixSubst, defsN, brsN, fnN, substl, csubst, csubstB, csubst_cl hz,
    csubst_cl hs, fixN]

theorem ev_fixN_app {f a av r : LBTerm} (hf : Ev ρNB f (fixN zv sv)) (ha : Ev ρNB a av)
    (hb : Ev ρNB (.app (fnN zv sv) av) r) : Ev ρNB (.app f a) r :=
  LBEval.fix (argsv := List.nil) rfl hf ha (cunfold_fixN hz hs) hb

theorem ev_head {z s : LBTerm} (hez : Ev ρNB z zv) (hes : Ev ρNB s sv) :
    Ev ρNB (.app (.app recHN z) s) (fixN zv sv) := by
  refine LBEval.beta (na := .anon) (b := csubst zv 1 (.fix (defsN (.bvar 3) (.bvar 3)) 0))
    (LBEval.beta (.atom rfl) hez ?_) hes ?_
  · exact .atom rfl
  · rw [subst_recHN hz hs]; exact .atom rfl

theorem ev_fnN_zero (hzf : Final ρNB zv) :
    Ev ρNB (.app (fnN zv sv) (.construct iidN 0 List.nil)) zv := by
  refine LBEval.beta (.atom rfl) ev_c0 ?_
  refine LBEval.iota (args := List.nil) rfl ev_c0 rfl rfl rfl rfl ?_
  convert (show LBEval ρNB.fl ρNB.lenv zv zv from hzf.1) using 1
  simp [iotaRed, substl, csubst_cl hz]

theorem ev_fnN_succ {pv r : LBTerm} (hpf : Final ρNB pv) (hpc : closedn 0 pv = true)
    (h : Ev ρNB (.app (.app sv pv) (.app (fixN zv sv) pv)) r) :
    Ev ρNB (.app (fnN zv sv) (.app (.construct iidN 1 List.nil) pv)) r := by
  refine LBEval.beta (.atom rfl) (ev_c1 hpf.1) ?_
  refine LBEval.iota (args := pv :: List.nil) rfl (ev_c1 hpf.1) rfl rfl rfl rfl ?_
  have hF : closedn 0 (fixN zv sv) = true := by
    simp [fixN, closedn, closednD, closednB, defsN, brsN, TargetLift.closedn_mono _ 0 _ hz,
      TargetLift.closedn_mono _ 0 _ hs]
  convert (show LBEval ρNB.fl ρNB.lenv _ r from h) using 1
  simp [iotaRed, substl, csubst, csubst_cl hs, csubst_cl hF]

end EvN
/-! ## The recursor at tree values -/

theorem treeVal_eqN {us : Fin 0 → ℕ} {pv : Fin 0 → (MNB hm hi).Obj} {x : IdxSet (MNB hm hi) nSig}
    (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv x)) (t : TreeNK hm hi E₀ H₀ us pv x) :
    Block.treeVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀) x t =
      (MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs⟩ (((SKN hm hi E₀ H₀).codeEquiv hs).symm t) := by
  have hL : (nBlock (ζ := ζ₀)).level.eval us = 0 + 1 := rfl
  unfold Block.treeVal
  simp only [hL]
  split
  · rfl
  · rename_i h; exact absurd (fun y => (argsUN hm hi E₀ H₀ us us pv pv x y).2.2 ▸ hs) h

/-- **The value of `Nat.rec` at a tree value**, for head values given by Metalean's `recrVal`. -/
theorem recr_treeG {ζ : Sigs} {η : Head ζ (.inductive nSig)} {H : HeadSem ζ (MNB hm hi)}
    (hHr : ∀ us u pv mv mins iv maj, H.recr η 0 us u pv mv mins iv maj =
      recrVal (SKN hm hi E₀ H₀) ζ₀ E₀ H₀ nSig nBlock 0 us u pv
        mv mins iv maj)
    {us : Fin 0 → ℕ} {u : ℕ} {pv : Fin 0 → (MNB hm hi).Obj}
    {mv : Fin 1 → (MNB hm hi).Obj} {mins : (s : Fin 1) → Fin (nSig.nctors s) → (MNB hm hi).Obj}
    {iv : Fin 0 → (MNB hm hi).Obj} (hs : (SKN hm hi E₀ H₀).Small 0 (TreeNK hm hi E₀ H₀ us pv ⟨0, iv⟩))
    (t : TreeNK hm hi E₀ H₀ us pv ⟨0, iv⟩) :
    H.recr η 0 us u pv mv mins iv
      ((MNB hm hi).enc ⟨1, (SKN hm hi E₀ H₀).code hs⟩ (((SKN hm hi E₀ H₀).codeEquiv hs).symm t)) =
      Block.recVal E₀ (MNB hm hi) H₀ nBlock us pv (SKN hm hi E₀ H₀) u
        mins ⟨0, iv⟩ t := by
  rw [hHr, ← treeVal_eqN hm hi E₀ H₀ hs t]
  exact Block.recrVal_treeVal (S := SKN hm hi E₀ H₀) (hL := rfl)
    (fun x => (argsUN hm hi E₀ H₀ us us pv pv ⟨0, iv⟩ x).2.2 ▸ hs) u mv mins 0 iv t

end NaturalModel.Struct3.NatK
