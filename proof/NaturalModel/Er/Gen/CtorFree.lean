import NaturalModel.Er.Gen.ValueV

/-!
# Constructors are free in the tower model

`CtorFree` is a law of the blocks that `BlockLaws` does not have: two equal values of constructors have the same constructor and the same
fields. It is not a law of each model of the environment: for a block in `Sort u` with elimination only into `Prop` the recursor of the source
cannot tell two constructors apart. In the tower a value is the code of a tree, and `ctorFree_tower` proves the law there.
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final)
open NaturalModel.Struct3 NaturalModel.E4

namespace KleeneReal
universe u
open NaturalModel.E4.Gen
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK
open NaturalModel.Struct3.SK.GP (SKX)

/-- The constructor, the values of its ordinary fields and of its recursive fields. -/
abbrev Node (M : StructModel.{u}) (ι : IndSig) (s : Fin ι.nsorts) : Type u :=
  Σ c : Fin (ι.nctors s), (Fin (ι.ctors s c).nfields → M.Obj) × (Fin (ι.ctors s c).nrecFields → M.Obj)

/-- **Constructors are free**, for a sort without indices and recursive fields that are no functions. -/
def CtorFree {ζ : Sigs} (E : Env ζ) {M : StructModel.{u}} (H : HeadSem ζ M) : Prop :=
  ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts), ι.nindices s = 0 → (∀ c f, (ι.ctors s c).recursiveArity f = 0) →
    ∀ (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 0) (T : Expr ζ 0 0), (M.decode (den E M H ν0 .nil T Fin.elim0)).1 ≠ 0 →
    ∀ (c c' : Fin (ι.nctors s)) (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 0) (rfs : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
      (fds' : Fin (ι.ctors s c').nfields → Expr ζ 0 0) (rfs' : Fin (ι.ctors s c').nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ .ctor η s c ls ps fds rfs : T → E[.nil] ⊢ .ctor η s c' ls ps fds' rfs' : T →
      den E M H ν0 .nil (.ctor η s c ls ps fds rfs) Fin.elim0 = den E M H ν0 .nil (.ctor η s c' ls ps fds' rfs') Fin.elim0 →
      (⟨c, fun f => den E M H ν0 .nil (fds f) Fin.elim0, fun f => den E M H ν0 .nil (rfs f) Fin.elim0⟩ : Node M ι s) =
        ⟨c', fun f => den E M H ν0 .nil (fds' f) Fin.elim0, fun f => den E M H ν0 .nil (rfs' f) Fin.elim0⟩

theorem appChain_zero {M : StructModel.{u}} {k : ℕ} (hk : k = 0) (g : M.Obj) (tv : Fin k → M.Obj) : appChain g tv = g := by
  subst hk; rfl

theorem ctxVal_tele_zero {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ℓ : ℕ} {us : Param ℓ → ℕ} {n k : ℕ} (hk : k = 0)
    (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n (n + k)) {γ : Fin n → M.Obj} (h : CtxVal E M H us Γ γ) (tv : Fin k → M.Obj) :
    CtxVal E M H us (Γ ++ Δ) (Fin.append γ tv) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have : Fin.append γ tv = γ := by
      funext i
      simp [Fin.append, Fin.addCases, Fin.castLT]
    rw [this]
    exact h
  | snoc k Δ s ih => omega

section values
variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι} {us : Fin ι.nlevels → ℕ}
  {pv : Fin ι.nparams → M.Obj} {S : SmallModelK M}

open Classical in
/-- The node at the root of a tree. -/
noncomputable def root (E : Env ζ) (M : StructModel.{u}) (H : HeadSem ζ M) (I : Inductive ζ ι) (us : Fin ι.nlevels → ℕ) (pv : Fin ι.nparams → M.Obj)
    (S : SmallModelK M) : (x : IdxSet M ι) → Block.Tree E M H I us pv x → Σ s, Node M ι s
  | x, .sup _ a ch => ⟨x.1, a.1, a.2.1, fun f =>
      if h : _ then Block.treeVal E M H I us pv S _ (ch ⟨f, fun _ => none, h⟩) else none⟩

theorem ctorVal_free {lev : ℕ} (hL : I.level.eval us = lev + 1) (hs : ∀ x, S.Small lev (Block.Tree E M H I us pv x)) {s : Fin ι.nsorts}
    (hix : ι.nindices s = 0) (har : ∀ c f, (ι.ctors s c).recursiveArity f = 0) {c c' : Fin (ι.nctors s)}
    {fv : Fin (ι.ctors s c).nfields → M.Obj} {rv : Fin (ι.ctors s c).nrecFields → M.Obj}
    {fv' : Fin (ι.ctors s c').nfields → M.Obj} {rv' : Fin (ι.ctors s c').nrecFields → M.Obj}
    (hne : Block.ctorVal E M H I us pv S s c fv rv ≠ none)
    (h : Block.ctorVal E M H I us pv S s c fv rv = Block.ctorVal E M H I us pv S s c' fv' rv') : (⟨c, fv, rv⟩ : Node M ι s) = ⟨c', fv', rv'⟩ := by
  have key : ∀ (c : Fin (ι.nctors s)) (fv : Fin (ι.ctors s c).nfields → M.Obj) (rv : Fin (ι.ctors s c).nrecFields → M.Obj),
      Block.ctorVal E M H I us pv S s c fv rv ≠ none → ∀ iv : Fin (ι.nindices s) → M.Obj, ∃ t : Block.Tree E M H I us pv ⟨s, iv⟩,
        Block.ctorVal E M H I us pv S s c fv rv = Block.treeVal E M H I us pv S ⟨s, iv⟩ t ∧ root E M H I us pv S _ t = ⟨s, c, fv, rv⟩ := by
    intro c fv rv hne iv
    classical
    obtain ⟨hF, ch, h1, h2⟩ := ctorVal_specG hL hs s c fv rv hne
    obtain rfl : iv = Block.tgt E M H I us pv s c fv := funext fun i => (Fin.cast hix i).elim0
    refine ⟨_, h1, ?_⟩
    change (⟨s, c, fv, fun f => if h : _ then Block.treeVal E M H I us pv S _ (ch ⟨f, fun _ => none, h⟩) else none⟩ : Σ s, Node M ι s) = _
    refine congrArg (fun r => (⟨s, c, fv, r⟩ : Σ s, Node M ι s)) (funext fun f => ?_)
    rw [dite_eq_left (ctxVal_tele_zero (har c f) _ _ hF _)]
    exact (h2 _).trans (appChain_zero (har c f) _ _)
  let iv : Fin (ι.nindices s) → M.Obj := fun _ => none
  obtain ⟨t, e, r⟩ := key c fv rv hne iv
  obtain ⟨t', e', r'⟩ := key c' fv' rv' (h ▸ hne) iv
  have ht : Block.treeVal E M H I us pv S ⟨s, iv⟩ t = Block.treeVal E M H I us pv S ⟨s, iv⟩ t' := e.symm.trans (h.trans e')
  rw [treeVal_eqG hL hs, treeVal_eqG hL hs] at ht
  have ht' := (S.codeKEquiv (hs ⟨s, iv⟩)).symm.injective (M.enc_inj _ ht)
  subst ht'
  exact eq_of_heq (Sigma.mk.inj_iff.1 (r.symm.trans r')).2

end values

/-- **The law holds in the tower.** -/
theorem ctorFree_tower {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams} {nf : NameFam} {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ (MR hm hi ρ)} (hE : EnvWF E) (hM : Models (Multi.QL hm hi ρ) (IndG hm hi nf) E H) : CtorFree E H := by
  intro ι η s hix har ls ps T hl c c' fds rfs fds' rfs' h1 h2 h
  have hok := hM.ok hE
  have HS : HeadSound E (MR hm hi ρ) H ν0 := headSound_of_ok hE hok ν0
  have hB : SK.BlockOK (SKX hm hi (WG hm hi nf)) (recrVal (SKX hm hi (WG hm hi nf))) E H η := hok.ind η
  obtain ⟨ζ₀, E₀, H₀, I, pre, rfl, hX, hE₀, HS₀⟩ := hB
  have hpos : I.level.eval (fun i => (ls i).eval ν0) ≠ 0 := by
    obtain ⟨ps', fds', rfs', _, _, _, hind, hTi⟩ := Defeq.ctor_inv h1
    rw [den_of_typeEq hE HS .nil hTi (γ := Fin.elim0) trivial, decode_of_typ hE HS .nil hind.left (γ := Fin.elim0) trivial] at hl
    rw [← level_eqG pre ls]
    exact hl
  obtain ⟨lev, hlev⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hsm := fun pv x => small_tree_of_wf (SKX hm hi (WG hm hi nf)) (envWF_of_snoc hE₀) (SK.inductiveWF_of_snoc hE₀) (HS₀ _) hlev pv x
  have hne : den E (MR hm hi ρ) H ν0 .nil (.ctor (Head.here.map pre.sigs) s c ls ps fds rfs) Fin.elim0 ≠ none := by
    obtain ⟨y, hy⟩ := (snd hE HS .nil h1 (γ := Fin.elim0) trivial).2
    rw [← hy, (MR hm hi ρ).enc_ne_zero hl]
    simp
  rw [den_ctor, hX.ctor Head.here] at hne
  rw [den_ctor, den_ctor, hX.ctor Head.here] at h
  exact ctorVal_free hlev (hsm _) hix har hne h

end KleeneReal
