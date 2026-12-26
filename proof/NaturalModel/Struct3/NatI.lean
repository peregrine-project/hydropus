import NaturalModel.Struct3.BlockBI
import EraseProof.Test.NVLModel
import EraseProof.Test.LBEval

open Metalean.OldSet

/-!
# The λ□ encoding and recursor of `Nat` declared first

`Nat` (`EraseProof.Test.NVL.nBlock`: `zero`, `succ` with one recursive field) declared first, in
the assembly tower over the λ□ environment `lenvN` that declares `Nat`. Its trees are encoded as
λ□ constructor values (`encN`: `zero ↦ construct 0`, `succ t ↦ construct 1 · encN t`). The
recursor is a λ□ fixpoint (`recHN`); the file proves how it evaluates at `zero` and at a successor.
-/

namespace NaturalModel.Struct3.NatI

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open Cardinal

universe u

/-! ## The λ□ environment -/

def iidN : InductiveId := ⟨mutualBlockKername [`Nat], 0⟩

/-- The λ□ body of `Nat`. -/
def bodyN : OneInductiveBody :=
  { name := toString `Nat, propositional := false,
    ctors := [⟨toString `Nat.zero, 0⟩, ⟨toString `Nat.succ, 1⟩], projs := [] }

def lenvN : GlobalDeclarations :=
  [(mutualBlockKername [`Nat], .inductiveDecl ⟨.finite, 0, [bodyN]⟩)]

def ρN : RParams := ⟨defaultFlags, lenvN, fun _ _ => .box, fun _ _ => .box⟩

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev MN : StructModel.{u} :=
  asmTower κ hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρN)

/-! ## Trees and their encoding -/

/-- The trees of `Nat` declared first. -/
abbrev TreeN (us : Fin 0 → ℕ) (pv : Fin 0 → (MN hm hi).Obj) (xi : IdxSet (MN hm hi) nSig) :
    Type u :=
  Block.Tree Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv xi

open Classical in
/-- The λ□ value of a tree: `construct 0` for `zero`, `construct 1` applied to the value of the
child for `succ`. -/
noncomputable def encN {us : Fin 0 → ℕ} {pv : Fin 0 → (MN hm hi).Obj} :
    {xi : IdxSet (MN hm hi) nSig} → TreeN hm hi us pv xi → LBTerm
  | _, .sup x a ch =>
    if h : Nonempty (Block.Pos Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x a)
    then .app (.construct iidN 1 List.nil) (encN (ch (Classical.choice h)))
    else .construct iidN 0 List.nil

attribute [irreducible] encN

theorem args_eq (us us' : Fin 0 → ℕ) (pv pv' : Fin 0 → (MN hm hi).Obj)
    (xi xi' : IdxSet (MN hm hi) nSig) : us = us' ∧ pv = pv' ∧ xi = xi' := by
  refine ⟨funext fun i => i.elim0, funext fun i => i.elim0, ?_⟩
  obtain ⟨s, iv⟩ := xi
  obtain ⟨s', iv'⟩ := xi'
  obtain rfl : s = s' := Subsingleton.elim _ _
  obtain rfl : iv = iv' := funext fun i => i.elim0
  rfl

/-- **The relation of small codes**: informative on the trees of `Nat`. -/
def relNI : ∀ {k : ℕ} {X : Type u}, #X < κ k → X → LBTerm → Prop :=
  fun {_ X} _ x v => Val ρN v ∧ ∀ (us : Fin 0 → ℕ) (pv : Fin 0 → (MN hm hi).Obj)
    (xi : IdxSet (MN hm hi) nSig) (e : X = TreeN hm hi us pv xi), v = encN hm hi (cast e x)

noncomputable abbrev SN : AsmStruct (MN hm hi) (kleene.{u} ρN) :=
  asmTowerStruct hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρN)

noncomputable abbrev IndN : IndInterp (MN hm hi) :=
  asmIndF hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρN) (relNI hm hi)

noncomputable abbrev SmN : SmallModel (MN hm hi) :=
  asmSmallF hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρN) (relNI hm hi)

/-! ## The environment: `Nat` -/

abbrev ζN : Sigs := Sigs.nil.snoc (.inductive nSig)
abbrev ηN : Head ζN (.inductive nSig) := .here

def EN : Env ζN := Env.nil.snoc (.inductive nBlock)

theorem hnN : (EN.get ηN).block = nBlock := by simp! [EN, Env.get, Entry.block]
theorem wfN : EnvWF EN := .snoc .nil (.inductive (nBlock_wf _))

noncomputable def HN : HeadSem ζN (MN hm hi) :=
  (HeadSem.trivial .nil (MN hm hi)).snoc (sig := .inductive nSig)
    ((IndN hm hi).sem Env.nil (HeadSem.trivial .nil (MN hm hi)) nBlock)

theorem modelsN : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρN))
    (IndN hm hi) EN (HN hm hi) := by
  unfold EN
  exact Models.nil.ind

theorem HSN : HeadSound EN (MN hm hi) (HN hm hi) ν0 :=
  headSound_of_ok wfN ((modelsN hm hi).ok wfN) ν0

/-! ## Positions and the encoding of a node -/

section Pos

variable {us : Fin 0 → ℕ} {pv : Fin 0 → (MN hm hi).Obj}

abbrev PosN (x : IdxSet (MN hm hi) nSig)
    (a : Block.Shape Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x) :=
  Block.Pos Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x a

theorem pos_empty {x : IdxSet (MN hm hi) nSig}
    {a : Block.Shape Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x}
    (h : a.1.val = 0) : IsEmpty (PosN hm hi x a) := by
  obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
  simp only at h
  subst h
  exact ⟨fun b => b.1.elim0⟩

theorem pos_subsingleton {x : IdxSet (MN hm hi) nSig}
    (a : Block.Shape Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x) :
    Subsingleton (PosN hm hi x a) := by
  obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
  match c, hc with
  | 0, _ => exact ⟨fun b => b.1.elim0⟩
  | 1, _ =>
    refine ⟨fun ⟨f, tv, htv⟩ ⟨f', tv', htv'⟩ => ?_⟩
    obtain rfl : f = f' := Subsingleton.elim _ _
    obtain rfl : tv = tv' := funext fun i => (Fin.cast (by fin_cases f; rfl) i).elim0
    rfl

theorem pos_nonempty {x : IdxSet (MN hm hi) nSig}
    {a : Block.Shape Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x}
    (h : a.1.val = 1) : Nonempty (PosN hm hi x a) := by
  obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
  simp only at h
  subst h
  exact ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, trivial⟩⟩

theorem encN_zero {x : IdxSet (MN hm hi) nSig}
    (a : Block.Shape Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x)
    (ch : (b : PosN hm hi x a) → TreeN hm hi us pv
      (Block.src Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x a b))
    (h : a.1.val = 0) : encN hm hi (.sup x a ch) = .construct iidN 0 List.nil := by
  have he := pos_empty hm hi h
  have hne : ¬ Nonempty (PosN hm hi x a) := fun ⟨b⟩ => he.false b
  rw [encN]
  simp only [hne, ↓reduceDIte]

theorem encN_succ {x : IdxSet (MN hm hi) nSig}
    (a : Block.Shape Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x)
    (ch : (b : PosN hm hi x a) → TreeN hm hi us pv
      (Block.src Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x a b))
    (b : PosN hm hi x a) :
    encN hm hi (.sup x a ch) = .app (.construct iidN 1 List.nil) (encN hm hi (ch b)) := by
  have hs := pos_subsingleton hm hi a
  have hne : Nonempty (PosN hm hi x a) := ⟨b⟩
  rw [encN]
  simp only [hne, ↓reduceDIte]
  rw [Subsingleton.elim (Classical.choice hne) b]

end Pos

/-! ## Constructor values -/

/-- A constructor value of `Nat` that is not `none` is a tree; its encoding is `construct 0` for
`zero`, and `construct 1` applied to the encoding of the tree of the recursive field for
`succ`. -/
theorem ctorVal_specN (us : Fin 0 → ℕ) (pv : Fin 0 → (MN hm hi).Obj) (s : Fin 1)
    (c : Fin (nSig.nctors s)) (fv : Fin (nSig.ctors s c).nfields → (MN hm hi).Obj)
    (rv : Fin (nSig.ctors s c).nrecFields → (MN hm hi).Obj)
    (h : Block.ctorVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv
      (SmN hm hi) s c fv rv ≠ none) :
    ∃ (xi : IdxSet (MN hm hi) nSig) (hs : (SmN hm hi).Small 0 (TreeN hm hi us pv xi))
      (t : TreeN hm hi us pv xi),
      Block.ctorVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv
        (SmN hm hi) s c fv rv =
        (MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t) ∧
      (c.val = 0 → encN hm hi t = .construct iidN 0 List.nil) ∧
      ∀ f, ∃ (xi' : IdxSet (MN hm hi) nSig) (hs' : (SmN hm hi).Small 0 (TreeN hm hi us pv xi'))
        (t' : TreeN hm hi us pv xi'),
        rv f = (MN hm hi).enc ⟨1, (SmN hm hi).code hs'⟩ (((SmN hm hi).codeEquiv hs').symm t') ∧
        encN hm hi t = .app (.construct iidN 1 List.nil) (encN hm hi t') := by
  fin_cases s
  fin_cases c
  · unfold Block.ctorVal at h ⊢
    simp only [nBlock, Level.eval_succ, Level.eval_zero] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact ⟨_, h1 _, _, rfl, fun _ => encN_zero hm hi _ _ rfl, fun f => f.elim0⟩
    all_goals exact absurd rfl h
  · unfold Block.ctorVal at h ⊢
    simp only [nBlock, Level.eval_succ, Level.eval_zero] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · refine ⟨_, h1 _, _, rfl, fun hc => absurd hc (by decide), fun f => ?_⟩
      have ha : (nSig.ctors 0 1).recursiveArity f = 0 := by fin_cases f; rfl
      let tv : Fin ((nSig.ctors 0 1).recursiveArity f) → (MN hm hi).Obj :=
        fun i => (Fin.cast ha i).elim0
      have hp : CtxVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) us
          ((nBlock (ζ := Sigs.nil)).params ++ ((nBlock (ζ := Sigs.nil)).ctors 0 1).ordinaryTele ++
            (((nBlock (ζ := Sigs.nil)).ctors 0 1).recursive f).tele)
          (Fin.append (Fin.append pv fv) tv) := by fin_cases f; trivial
      refine ⟨_, h1 _, _, ?_, encN_succ hm hi _ _ ?b⟩
      case b => exact ⟨f, tv, hp⟩
      erw [Equiv.symm_apply_apply, (MN hm hi).enc_toElt]
      fin_cases f; rfl
    all_goals exact absurd rfl h

/-! ## λ□ values of `Nat` -/

theorem lookup_succ : lookupCtor lenvN iidN 1 =
    some (⟨.finite, 0, [bodyN]⟩, bodyN, ⟨toString `Nat.succ, 1⟩) := rfl

theorem ev_c0 : Ev ρN (.construct iidN 0 List.nil) (.construct iidN 0 List.nil) := .atom rfl

theorem final_c0 : Final ρN (.construct iidN 0 List.nil) :=
  ⟨ev_c0, fun _ hw => Test.LBEval.deterministic hw ev_c0⟩

theorem ev_c1 {a w : LBTerm} (h : Ev ρN a w) :
    Ev ρN (.app (.construct iidN 1 List.nil) a) (.app (.construct iidN 1 List.nil) w) :=
  LBEval.construct (args := List.nil) rfl lookup_succ (.atom rfl) (by decide) h

theorem final_c1 {w : LBTerm} (hw : Final ρN w) :
    Final ρN (.app (.construct iidN 1 List.nil) w) :=
  ⟨ev_c1 hw.1, fun _ hr => Test.LBEval.deterministic hr (ev_c1 hw.1)⟩

theorem ev_c1_iff {a w r : LBTerm} (h : Ev ρN a w) :
    Ev ρN (.app (.construct iidN 1 List.nil) a) r ↔ r = .app (.construct iidN 1 List.nil) w :=
  ⟨fun hr => Test.LBEval.deterministic hr (ev_c1 h), fun e => e ▸ ev_c1 h⟩

/-! ## The canonical recursor of `Nat` in λ□ -/

/-- The branches `[z, λ p. s p (rec p)]`, with `z`, `s` given. -/
def brsN (z s : LBTerm) : List (List BinderName × LBTerm) :=
  (List.nil, z) :: (.anon :: List.nil, .app (.app s (.bvar 0)) (.app (.bvar 2) (.bvar 0))) :: List.nil

/-- The fixpoint body over the minors `z`, `s`. -/
def defsN (z s : LBTerm) : List (@FixDef LBTerm) :=
  ⟨.anon, .lambda .anon (.case (iidN, 0) (.bvar 0) (brsN z s)), 0⟩ :: List.nil

/-- `λ z s. fix rec. λ t. case t [z, λ p. s p (rec p)]`. -/
def recHN : LBTerm := .lambda .anon (.lambda .anon (.fix (defsN (.bvar 3) (.bvar 3)) 0))

def fixN (zv sv : LBTerm) : LBTerm := .fix (defsN zv sv) 0

theorem csubst_cl {f t : LBTerm} (h : closedn 0 t = true) (j : Nat) : csubst f j t = t :=
  TargetSubst.csubst_closedn f t 0 j h (Nat.zero_le _)

theorem subst_recHN {zv sv : LBTerm} (hz : closedn 0 zv = true) (hs : closedn 0 sv = true) :
    csubst sv 0 (csubst zv 1 (.fix (defsN (.bvar 3) (.bvar 3)) 0)) = fixN zv sv := by
  simp [csubst, csubstD, csubstB, defsN, brsN, csubst_cl hz, csubst_cl hs, fixN]

/-! ## Constructors are realised -/

/-- The erasure of the heads of `EN`: constructors become applied `construct`s. -/
def EpN : ErParams ζN where
  cst _ := .box
  ctor _ _ c args := mkApps (.construct iidN c List.nil) args
  recr _ _ ms m := mkApps recHN (ms ++ m :: List.nil)

section Trees

/-- A realizer of a value of `Nat` given as a tree is the encoding of the tree. -/
theorem real_tree {xi : IdxSet (MN hm hi) nSig} {us : Fin 0 → ℕ} {pv : Fin 0 → (MN hm hi).Obj}
    (hs hs' : (SmN hm hi).Small 0 (TreeN hm hi us pv xi)) (t : TreeN hm hi us pv xi) {w : LBTerm}
    (h : (SN hm hi).RelO ⟨1, (SmN hm hi).code hs⟩
      ((MN hm hi).enc ⟨1, (SmN hm hi).code hs'⟩ (((SmN hm hi).codeEquiv hs').symm t)) w) :
    w = encN hm hi t := by
  have h' := (SN hm hi).relO_enc.1 h
  have h2 := ((rel_codeF hm hi _ (kleene.{u} ρN) (relNI hm hi) hs _ _).1 h').2 _ _ _ rfl
  simpa using h2

/-- The encoding of a tree realises its value. -/
theorem tree_real {xi : IdxSet (MN hm hi) nSig} {us : Fin 0 → ℕ} {pv : Fin 0 → (MN hm hi).Obj}
    (hs : (SmN hm hi).Small 0 (TreeN hm hi us pv xi)) (t : TreeN hm hi us pv xi)
    (hv : Val ρN (encN hm hi t)) :
    (SN hm hi).RelO ⟨1, (SmN hm hi).code hs⟩
      ((MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t)) (encN hm hi t) := by
  refine (SN hm hi).relO_enc.2 ((rel_codeF hm hi _ (kleene.{u} ρN) (relNI hm hi) hs _ _).2 ?_)
  rw [Equiv.apply_symm_apply]
  refine ⟨hv, fun us' pv' xi' e => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := args_eq hm hi us us' pv pv' xi xi'
  rfl

end Trees

section CtorG

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive nSig)} {H : HeadSem ζ (MN hm hi)}
  (hE : EnvWF E) (HS : HeadSound E (MN hm hi) H ν0) (hn : (E.get η).block = nBlock)
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi)
      s c fv rv)
  {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin (nSig.nctors 0)}
  {ls : Fin nSig.nlevels → Level 0} {ps : Fin nSig.nparams → Expr ζ 0 n}
  {fds : Fin (nSig.ctors 0 c).nfields → Expr ζ 0 n}
  {recFds : Fin (nSig.ctors 0 c).nrecFields → Expr ζ 0 n}
  {γ : Fin n → (MN hm hi).Obj}
include hE HS hn hHc hΓ

/-- The value of a constructor of `Nat`, and the semantic type `⟦Nat⟧`. -/
theorem ctor_valueG (hty : E[Γ] ⊢ .ctor η 0 c ls ps fds recFds : mN η)
    (hγ : CtxVal E (MN hm hi) H ν0 Γ γ) :
    ∃ (xi : IdxSet (MN hm hi) nSig) (hs : (SmN hm hi).Small 0 (TreeN hm hi
        (fun i => (ls i).eval ν0) (fun p => den E (MN hm hi) H ν0 Γ (ps p) γ) xi))
      (t : TreeN hm hi _ _ xi),
      den E (MN hm hi) H ν0 Γ (.ctor η 0 c ls ps fds recFds) γ =
        (MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t) ∧
      (c.val = 0 → encN hm hi t = .construct iidN 0 List.nil) ∧
      (∀ f, ∃ (xi' : IdxSet (MN hm hi) nSig) (hs' : (SmN hm hi).Small 0 (TreeN hm hi
          (fun i => (ls i).eval ν0) (fun p => den E (MN hm hi) H ν0 Γ (ps p) γ) xi'))
        (t' : TreeN hm hi _ _ xi'),
        den E (MN hm hi) H ν0 Γ (recFds f) γ =
          (MN hm hi).enc ⟨1, (SmN hm hi).code hs'⟩ (((SmN hm hi).codeEquiv hs').symm t') ∧
        encN hm hi t = .app (.construct iidN 1 List.nil) (encN hm hi t')) ∧
      (MN hm hi).decode (den E (MN hm hi) H ν0 Γ (mN η) γ) =
        ⟨1, (SmN hm hi).code hs⟩ := by
  have hind : E[Γ] ⊢ mN η : .sort (.succ .zero) := indN_typed hn
  have hdec := decode_of_typ hE HS hΓ hind hγ
  have e : den E (MN hm hi) H ν0 Γ (.ctor η 0 c ls ps fds recFds) γ =
      Block.ctorVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock
        (fun i => (ls i).eval ν0) (fun p => den E (MN hm hi) H ν0 Γ (ps p) γ) (SmN hm hi)
        0 c (fun f => den E (MN hm hi) H ν0 Γ (fds f) γ)
        (fun f => den E (MN hm hi) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MN hm hi).decode (den E (MN hm hi) H ν0 Γ (mN η) γ)).1 ≠ 0 := by
    rw [hdec]; simp
  have hne : Block.ctorVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock
      (fun i => (ls i).eval ν0) (fun p => den E (MN hm hi) H ν0 Γ (ps p) γ) (SmN hm hi)
      0 c (fun f => den E (MN hm hi) H ν0 Γ (fds f) γ)
      (fun f => den E (MN hm hi) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MN hm hi).enc_ne_zero h1]; simp
  obtain ⟨xi, hs, t, ht, h0, hrec⟩ := ctorVal_specN hm hi _ _ 0 c _ _ hne
  exact ⟨xi, hs, t, e.trans ht, h0, hrec,
    VDecideB.ty_eq_of_enc h1 (hy.trans (e.trans ht))⟩

variable {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor η s c args = mkApps (.construct iidN c List.nil) args)
include hEpc

/-- **The constructors of `Nat` are realised by their erasures**, with the informative relation:
`zero ↦ construct 0`, `succ n ↦ construct 1 · ⌜n⌝`. -/
theorem real_ctorG (hty : E[Γ] ⊢ .ctor η 0 c ls ps fds recFds : mN η)
    (ihrec : ∀ f, Real E H (SN hm hi) Ep (canonPf E) Γ (recFds f) (mN η)) :
    Real E H (SN hm hi) Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) (mN η) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hp : canonPf E Γ (.ctor η 0 c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty (indN_typed hn)).not.2 (by simp)
  obtain ⟨xi, hs, t, ht, h0, hrec, hA⟩ := ctor_valueG hm hi hE HS hn hHc hΓ hty hγ
  rw [erS, boxIf_of_not hp, ht, hA, hEpc]
  fin_cases c
  · have hv : Val ρN (encN hm hi t) := by rw [h0 rfl]; exact ⟨final_c0, rfl⟩
    change Comp (SN hm hi) _ _ (substl σ (LBTerm.construct iidN 0 List.nil))
    rw [substl_closed _ _ rfl, ← h0 rfl]
    exact compR_val ρN hv (tree_real hm hi hs t hv)
  · obtain ⟨xi', hs', t', hrv, henc⟩ := hrec 0
    obtain rfl : xi' = xi := (args_eq hm hi Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 xi' xi).2.2
    have CA := ihrec 0 γ σ hσ
    change Comp (SN hm hi) _ _
      (substl σ (LBTerm.app (.construct iidN 1 List.nil) (erS Ep (canonPf E) Γ (recFds 0))))
    rw [substl_app, substl_closed _ _ rfl]
    obtain ⟨w0, hw0⟩ := CA.1
    obtain ⟨hv0, hr0⟩ := CA.2 w0 hw0
    rw [hA, hrv] at hr0
    have e0 := real_tree hm hi hs hs' t' hr0
    have hv : Val ρN (encN hm hi t) := by
      rw [henc, ← e0]
      exact ⟨final_c1 hv0.1, by simp only [closedn, Bool.and_eq_true]; exact ⟨rfl, hv0.2⟩⟩
    refine ⟨⟨_, ev_c1 hw0⟩, fun r hr => ?_⟩
    rw [(ev_c1_iff hw0).1 hr, e0, ← henc]
    exact ⟨hv, tree_real hm hi hs t hv⟩

end CtorG

section Ctor

variable {n : Nat} {Γ : Ctx ζN 0 0 n} (hΓ : EN[Γ] ⊢ ok) {c : Fin (nSig.nctors 0)}
  {ls : Fin nSig.nlevels → Level 0} {ps : Fin nSig.nparams → Expr ζN 0 n}
  {fds : Fin (nSig.ctors 0 c).nfields → Expr ζN 0 n}
  {recFds : Fin (nSig.ctors 0 c).nrecFields → Expr ζN 0 n}
  {γ : Fin n → (MN hm hi).Obj}
include hΓ

theorem ctor_valueN (hty : EN[Γ] ⊢ .ctor ηN 0 c ls ps fds recFds : mN ηN)
    (hγ : CtxVal EN (MN hm hi) (HN hm hi) ν0 Γ γ) :
    ∃ (xi : IdxSet (MN hm hi) nSig) (hs : (SmN hm hi).Small 0 (TreeN hm hi
        (fun i => (ls i).eval ν0) (fun p => den EN (MN hm hi) (HN hm hi) ν0 Γ (ps p) γ) xi))
      (t : TreeN hm hi _ _ xi),
      den EN (MN hm hi) (HN hm hi) ν0 Γ (.ctor ηN 0 c ls ps fds recFds) γ =
        (MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t) ∧
      (c.val = 0 → encN hm hi t = .construct iidN 0 List.nil) ∧
      (∀ f, ∃ (xi' : IdxSet (MN hm hi) nSig) (hs' : (SmN hm hi).Small 0 (TreeN hm hi
          (fun i => (ls i).eval ν0) (fun p => den EN (MN hm hi) (HN hm hi) ν0 Γ (ps p) γ) xi'))
        (t' : TreeN hm hi _ _ xi'),
        den EN (MN hm hi) (HN hm hi) ν0 Γ (recFds f) γ =
          (MN hm hi).enc ⟨1, (SmN hm hi).code hs'⟩ (((SmN hm hi).codeEquiv hs').symm t') ∧
        encN hm hi t = .app (.construct iidN 1 List.nil) (encN hm hi t')) ∧
      (MN hm hi).decode (den EN (MN hm hi) (HN hm hi) ν0 Γ (mN ηN) γ) =
        ⟨1, (SmN hm hi).code hs⟩ :=
  ctor_valueG hm hi wfN (HSN hm hi) hnN (fun _ _ _ _ _ _ => rfl) hΓ hty hγ

/-- **The constructors of `Nat` are realised by their erasures**, with the informative relation:
`zero ↦ construct 0`, `succ n ↦ construct 1 · ⌜n⌝`. -/
theorem real_ctorN (hty : EN[Γ] ⊢ .ctor ηN 0 c ls ps fds recFds : mN ηN)
    (ihrec : ∀ f, Real EN (HN hm hi) (SN hm hi) EpN (canonPf EN) Γ (recFds f) (mN ηN)) :
    Real EN (HN hm hi) (SN hm hi) EpN (canonPf EN) Γ (.ctor ηN 0 c ls ps fds recFds) (mN ηN) :=
  real_ctorG hm hi wfN (HSN hm hi) hnN (fun _ _ _ _ _ _ => rfl) hΓ (fun _ _ _ => rfl) hty ihrec

end Ctor

/-! ## Values of the recursor at trees -/

theorem appChain_two {M : StructModel.{u}} (g : M.Obj) (fv : Fin 0 → M.Obj) (r i : Fin 1 → M.Obj) :
    appChain (m := 0 + 1 + 1) g (Fin.append (Fin.append fv r) i) = M.app (M.app g (r 0)) (i 0) := rfl

section RecVal

variable {us : Fin 0 → ℕ} {pv : Fin 0 → (MN hm hi).Obj} (u : ℕ)
  (mins : (s : Fin nSig.nsorts) → Fin (nSig.nctors s) → (MN hm hi).Obj)

theorem recVal_zeroN {x : IdxSet (MN hm hi) nSig}
    (a : Block.Shape Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x)
    (ch : (b : PosN hm hi x a) → TreeN hm hi us pv
      (Block.src Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x a b))
    (h : a.1 = 0) :
    Block.recVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi) u
      mins x (.sup x a ch) = mins x.1 0 := by
  obtain ⟨c, fv, hfv⟩ := a
  simp only at h
  subst h
  rfl

theorem recVal_succN {x : IdxSet (MN hm hi) nSig}
    (a : Block.Shape Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x)
    (ch : (b : PosN hm hi x a) → TreeN hm hi us pv
      (Block.src Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv x a b))
    (h : a.1 = 1) (b : PosN hm hi x a) :
    Block.recVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi) u
      mins x (.sup x a ch) =
      (MN hm hi).app ((MN hm hi).app (mins x.1 1)
        (Block.treeVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi)
          _ (ch b)))
        (Block.recVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi) u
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

theorem ev_fixN_app {f a av r : LBTerm} (hf : Ev ρN f (fixN zv sv)) (ha : Ev ρN a av)
    (hb : Ev ρN (.app (fnN zv sv) av) r) : Ev ρN (.app f a) r :=
  LBEval.fix (argsv := List.nil) rfl hf ha (cunfold_fixN hz hs) hb

theorem ev_head {z s : LBTerm} (hez : Ev ρN z zv) (hes : Ev ρN s sv) :
    Ev ρN (.app (.app recHN z) s) (fixN zv sv) := by
  refine LBEval.beta (na := .anon) (b := csubst zv 1 (.fix (defsN (.bvar 3) (.bvar 3)) 0))
    (LBEval.beta (.atom rfl) hez ?_) hes ?_
  · exact .atom rfl
  · rw [subst_recHN hz hs]; exact .atom rfl

theorem ev_fnN_zero (hzf : Final ρN zv) :
    Ev ρN (.app (fnN zv sv) (.construct iidN 0 List.nil)) zv := by
  refine LBEval.beta (.atom rfl) ev_c0 ?_
  refine LBEval.iota (args := List.nil) rfl ev_c0 rfl rfl rfl rfl ?_
  convert (show LBEval ρN.fl ρN.lenv zv zv from hzf.1) using 1
  simp [iotaRed, substl, csubst_cl hz]

theorem ev_fnN_succ {pv r : LBTerm} (hpf : Final ρN pv) (hpc : closedn 0 pv = true)
    (h : Ev ρN (.app (.app sv pv) (.app (fixN zv sv) pv)) r) :
    Ev ρN (.app (fnN zv sv) (.app (.construct iidN 1 List.nil) pv)) r := by
  refine LBEval.beta (.atom rfl) (ev_c1 hpf.1) ?_
  refine LBEval.iota (args := pv :: List.nil) rfl (ev_c1 hpf.1) rfl rfl rfl rfl ?_
  have hF : closedn 0 (fixN zv sv) = true := by
    simp [fixN, closedn, closednD, closednB, defsN, brsN, TargetLift.closedn_mono _ 0 _ hz,
      TargetLift.closedn_mono _ 0 _ hs]
  convert (show LBEval ρN.fl ρN.lenv _ r from h) using 1
  simp [iotaRed, substl, csubst, csubst_cl hs, csubst_cl hF]

end EvN

/-! ## The recursor at tree values -/

theorem hs_all (us : Fin 0 → ℕ) (pv : Fin 0 → (MN hm hi).Obj) (x : IdxSet (MN hm hi) nSig) :
    (SmN hm hi).Small 0 (TreeN hm hi us pv x) :=
  small_tree_of_wf (SmN hm hi) envWF_nil (nBlock_wf _) (headSound_nil _ _ us) rfl pv x

theorem treeVal_eqN {us : Fin 0 → ℕ} {pv : Fin 0 → (MN hm hi).Obj} {x : IdxSet (MN hm hi) nSig}
    (hs : (SmN hm hi).Small 0 (TreeN hm hi us pv x)) (t : TreeN hm hi us pv x) :
    Block.treeVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi) x t =
      (MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t) := by
  have hL : (nBlock (ζ := Sigs.nil)).level.eval us = 0 + 1 := rfl
  unfold Block.treeVal
  simp only [hL]
  split
  · rfl
  · rename_i h; exact absurd (hs_all hm hi us pv) h

/-- **The value of `Nat.rec` at a tree value**, for head values given by Metalean's `recrVal`. -/
theorem recr_treeG {ζ : Sigs} {η : Head ζ (.inductive nSig)} {H : HeadSem ζ (MN hm hi)}
    (hHr : ∀ us u pv mv mins iv maj, H.recr η 0 us u pv mv mins iv maj =
      recrVal (SmN hm hi) Sigs.nil Env.nil (HeadSem.trivial .nil (MN hm hi)) nSig nBlock 0 us u pv
        mv mins iv maj)
    {us : Fin 0 → ℕ} {u : ℕ} {pv : Fin 0 → (MN hm hi).Obj}
    {mv : Fin 1 → (MN hm hi).Obj} {mins : (s : Fin 1) → Fin (nSig.nctors s) → (MN hm hi).Obj}
    {iv : Fin 0 → (MN hm hi).Obj} (hs : (SmN hm hi).Small 0 (TreeN hm hi us pv ⟨0, iv⟩))
    (t : TreeN hm hi us pv ⟨0, iv⟩) :
    H.recr η 0 us u pv mv mins iv
      ((MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t)) =
      Block.recVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi) u
        mins ⟨0, iv⟩ t := by
  rw [hHr, ← treeVal_eqN hm hi hs t]
  exact Block.recrVal_treeVal (S := SmN hm hi) (hL := rfl) (hs_all hm hi us pv) u mv mins 0 iv t

/-- **The value of `Nat.rec` at a tree value** is the value of the recursor at the tree. -/
theorem recr_treeN {us : Fin 0 → ℕ} {u : ℕ} {pv : Fin 0 → (MN hm hi).Obj}
    {mv : Fin 1 → (MN hm hi).Obj} {mins : (s : Fin 1) → Fin (nSig.nctors s) → (MN hm hi).Obj}
    {iv : Fin 0 → (MN hm hi).Obj} (hs : (SmN hm hi).Small 0 (TreeN hm hi us pv ⟨0, iv⟩))
    (t : TreeN hm hi us pv ⟨0, iv⟩) :
    (HN hm hi).recr ηN 0 us u pv mv mins iv
      ((MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t)) =
      Block.recVal Env.nil (MN hm hi) (HeadSem.trivial .nil (MN hm hi)) nBlock us pv (SmN hm hi) u
        mins ⟨0, iv⟩ t := by
  rw [← treeVal_eqN hm hi hs t]
  exact Block.recrVal_treeVal (S := SmN hm hi) (hL := rfl) (hs_all hm hi us pv) u mv mins 0 iv t

end NaturalModel.Struct3.NatI
