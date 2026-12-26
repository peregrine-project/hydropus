module

public import MetaleanExt.StructSemantics.SmallModel
public import MetaleanExt.StructSemantics.EnvPrefix

/-!
# The values of an inductive block

For a block `I` of an environment `E` with head semantics `H`, at level values `us` and parameter
values `pv`:

* the indices are `IdxSet ι = Σ s, (Fin (nindices s) → Obj)`;
* a shape at `⟨s, iv⟩` is a constructor `c` with field values `fv` that form a valuation of the
  fields' telescope and whose target indices are `iv`;
* a position of a shape is a recursive field with a valuation of its telescope; its child index is
  given by the recursive field's indices;
* `Tree` is the indexed W-type of these shapes and positions.

`indVal`: at block level `0` the truth value of `Nonempty (Tree … ⟨s, iv⟩)`, at level `k + 1` the
code of `Tree … ⟨s, iv⟩` when it is small.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M) {ι : IndSig}
  (I : Inductive ζ ι)

/-- The indices of a block: a sort and values of its indices. -/
abbrev IdxSet (M : StructModel.{w}) (ι : IndSig) : Type w :=
  Σ s : Fin ι.nsorts, (Fin (ι.nindices s) → M.Obj)

/-! ## Small sets of valuations -/

theorem Tele.le_of {T : Nat → Type} {a b : Nat} : Tele T a b → a ≤ b
  | .nil => le_rfl
  | .snoc Δ _ => (Tele.le_of Δ).trans (Nat.le_succ _)

section small

variable {E M H} {ℓ : Nat} {ν : Param ℓ → Nat} (S : SmallModel M) (k : Nat)

variable (E M H ν) in
/-- Every entry of the telescope `Δ` over `Γ₀` denotes, at every valuation, a type of level at
most `k + 1`. -/
def LevelsLE {a : Nat} (Γ₀ : Ctx ζ ℓ 0 a) : {b : Nat} → Ctx ζ ℓ a b → Prop
  | _, .nil => True
  | _, .snoc Δ t => LevelsLE Γ₀ Δ ∧ ∀ δ, CtxVal E M H ν (Γ₀ ++ Δ) δ →
      ∃ l, l ≤ k + 1 ∧ ∃ c : M.U l, den E M H ν (Γ₀ ++ Δ) t δ = M.tyVal ⟨l, c⟩

/-- **The valuations of a telescope of small types, over a fixed valuation of `Γ₀`, form a small
type.** -/
theorem small_ctxVal {a : Nat} (Γ₀ : Ctx ζ ℓ 0 a) (γ0 : Fin a → M.Obj) :
    ∀ {b : Nat} (Δ : Ctx ζ ℓ a b), LevelsLE E M H ν k Γ₀ Δ → ∀ hab : a ≤ b,
      S.Small k {δ : Fin b → M.Obj // CtxVal E M H ν (Γ₀ ++ Δ) δ ∧
        ∀ i : Fin a, δ (Fin.castLE hab i) = γ0 i}
  | _, .nil, _, hab => by
    refine S.ofInjective (fun _ => PUnit.unit) (fun δ δ' _ => ?_) (S.punit k)
    apply Subtype.ext
    funext i
    have h1 := δ.2.2 i
    have h2 := δ'.2.2 i
    simp only [Fin.castLE_rfl, id] at h1 h2
    exact h1.trans h2.symm
  | _, .snoc Δ t, hlev, hab => by
    have h' : a ≤ _ := Tele.le_of Δ
    have ih := small_ctxVal Γ₀ γ0 Δ hlev.1 h'
    let f : {δ : Fin _ → M.Obj // CtxVal E M H ν (Γ₀ ++ Δ.snoc t) δ ∧
        ∀ i : Fin a, δ (Fin.castLE hab i) = γ0 i} →
        Σ p : {δ : Fin _ → M.Obj // CtxVal E M H ν (Γ₀ ++ Δ) δ ∧
          ∀ i : Fin a, δ (Fin.castLE h' i) = γ0 i},
          M.Elt (M.decode (den E M H ν (Γ₀ ++ Δ) t p.1)) := fun δ =>
      ⟨⟨Fin.init δ.1, δ.2.1.1, fun i => by
        have := δ.2.2 i
        have e : Fin.castSucc (Fin.castLE h' i) = Fin.castLE hab i := Fin.ext rfl
        simp only [Fin.init, e]
        exact this⟩, M.toElt δ.2.1.2⟩
    refine S.ofInjective f (fun δ δ' hδ => ?_) (S.sigma ih fun p => ?_)
    · have e1 : Fin.init δ.1 = Fin.init δ'.1 := congrArg (fun q => q.1.1) hδ
      have e2 : δ.1 (Fin.last _) = δ'.1 (Fin.last _) := by
        have h := congrArg (fun q : Σ p : {δ : Fin _ → M.Obj // CtxVal E M H ν (Γ₀ ++ Δ) δ ∧
            ∀ i : Fin a, δ (Fin.castLE h' i) = γ0 i},
            M.Elt (M.decode (den E M H ν (Γ₀ ++ Δ) t p.1)) => M.enc _ q.2) hδ
        simpa only [f, M.enc_toElt] using h
      apply Subtype.ext
      rw [← Fin.snoc_init_self δ.1, ← Fin.snoc_init_self δ'.1, e1, e2]
    · obtain ⟨l, hl, c, hc⟩ := hlev.2 p.1 p.2.1
      rw [hc, M.decode_tyVal]
      exact S.el hl c

end small

namespace Block

variable (us : Fin ι.nlevels → Nat) (pv : Fin ι.nparams → M.Obj)

/-- The target indices of a constructor at field values. -/
noncomputable def tgt (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fv : Fin (ι.ctors s c).nfields → M.Obj) : Fin (ι.nindices s) → M.Obj := fun i =>
  den E M H us (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).targetIndices i)
    (Fin.append pv fv)

/-- Field values: a valuation of the fields' telescope. -/
def FieldsOK (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fv : Fin (ι.ctors s c).nfields → M.Obj) : Prop :=
  CtxVal E M H us (I.params ++ (I.ctors s c).ordinaryTele) (Fin.append pv fv)

/-- The shapes at an index. -/
def Shape (x : IdxSet M ι) : Type w :=
  Σ c : Fin (ι.nctors x.1), {fv : Fin (ι.ctors x.1 c).nfields → M.Obj //
    FieldsOK E M H I us pv x.1 c fv ∧ tgt E M H I us pv x.1 c fv = x.2}

/-- The positions of a shape: a recursive field and a valuation of its telescope. -/
def Pos (x : IdxSet M ι) (a : Shape E M H I us pv x) : Type w :=
  Σ f : Fin (ι.ctors x.1 a.1).nrecFields,
    {tv : Fin ((ι.ctors x.1 a.1).recursiveArity f) → M.Obj //
      CtxVal E M H us (I.params ++ (I.ctors x.1 a.1).ordinaryTele ++
        ((I.ctors x.1 a.1).recursive f).tele) (Fin.append (Fin.append pv a.2.1) tv)}

/-- The index of the child at a position. -/
noncomputable def src (x : IdxSet M ι) (a : Shape E M H I us pv x)
    (b : Pos E M H I us pv x a) : IdxSet M ι :=
  ⟨(ι.ctors x.1 a.1).recursiveTarget b.1, fun i =>
    den E M H us (I.params ++ (I.ctors x.1 a.1).ordinaryTele ++
        ((I.ctors x.1 a.1).recursive b.1).tele)
      (((I.ctors x.1 a.1).recursive b.1).indices i) (Fin.append (Fin.append pv a.2.1) b.2.1)⟩

/-- The trees of a block. -/
abbrev Tree : IdxSet M ι → Type w :=
  IW (Shape E M H I us pv) (Pos E M H I us pv) (src E M H I us pv)

variable (S : SmallModel M)

open Classical in
/-- The value of the type former. -/
noncomputable def indVal (s : Fin ι.nsorts) (iv : Fin (ι.nindices s) → M.Obj) : M.Obj :=
  match I.level.eval us with
  | 0 => M.tyVal ⟨0, M.propEquiv.symm ⟨Nonempty (Tree E M H I us pv ⟨s, iv⟩)⟩⟩
  | k + 1 =>
    if h : S.Small k (Tree E M H I us pv ⟨s, iv⟩) then M.tyVal ⟨k + 1, S.code h⟩ else none

variable {E M H I us pv S} {k : Nat}

theorem small_shape
    (hF : ∀ s c, LevelsLE E M H us k I.params (I.ctors s c).ordinaryTele) (x : IdxSet M ι) :
    S.Small k (Shape E M H I us pv x) := by
  let Y : ULift.{w} (Fin (ι.nctors x.1)) → Type w := fun c =>
    {δ : Fin (ι.nparams + (ι.ctors x.1 c.down).nfields) → M.Obj //
      CtxVal E M H us (I.params ++ (I.ctors x.1 c.down).ordinaryTele) δ ∧
        ∀ i : Fin ι.nparams, δ (Fin.castLE (Nat.le_add_right _ _) i) = pv i}
  let g : Shape E M H I us pv x → Σ c, Y c := fun a =>
    ⟨⟨a.1⟩, ⟨Fin.append pv a.2.1, a.2.2.1, fun i => by
      rw [show (Fin.castLE (Nat.le_add_right _ _) i : Fin (ι.nparams + _)) = Fin.castAdd _ i from
        Fin.ext rfl, Fin.append_left]⟩⟩
  refine S.ofInjective g (fun a a' h => ?_) (S.sigma ?_ fun c => ?_)
  · obtain ⟨c, fv, hfv⟩ := a
    obtain ⟨c', fv', hfv'⟩ := a'
    have hc : c = c' := congrArg (fun q => q.1.down) h
    subst hc
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have hfv_eq : fv = fv' := by
      funext i
      have := congrArg (fun q => q.1 (Fin.natAdd ι.nparams i)) h2
      simpa [g, Fin.append_right] using this
    subst hfv_eq
    rfl
  · exact S.fin k _
  · exact small_ctxVal S k I.params pv _ (hF x.1 c.down) _

theorem small_pos
    (hR : ∀ s c f, LevelsLE E M H us k (I.params ++ (I.ctors s c).ordinaryTele)
      ((I.ctors s c).recursive f).tele) (x : IdxSet M ι) (a : Shape E M H I us pv x) :
    S.Small k (Pos E M H I us pv x a) := by
  let Y : ULift.{w} (Fin (ι.ctors x.1 a.1).nrecFields) → Type w := fun f =>
    {δ : Fin (ι.nparams + (ι.ctors x.1 a.1).nfields +
        (ι.ctors x.1 a.1).recursiveArity f.down) → M.Obj //
      CtxVal E M H us (I.params ++ (I.ctors x.1 a.1).ordinaryTele ++
        ((I.ctors x.1 a.1).recursive f.down).tele) δ ∧
        ∀ i : Fin (ι.nparams + (ι.ctors x.1 a.1).nfields),
          δ (Fin.castLE (Nat.le_add_right _ _) i) = Fin.append pv a.2.1 i}
  let g : Pos E M H I us pv x a → Σ f, Y f := fun b =>
    ⟨⟨b.1⟩, ⟨Fin.append (Fin.append pv a.2.1) b.2.1, b.2.2, fun i => by
      rw [show (Fin.castLE (Nat.le_add_right _ _) i : Fin (_ + _)) = Fin.castAdd _ i from
        Fin.ext rfl, Fin.append_left]⟩⟩
  refine S.ofInjective g (fun b b' h => ?_) (S.sigma (S.fin k _) fun f => ?_)
  · obtain ⟨f, tv, htv⟩ := b
    obtain ⟨f', tv', htv'⟩ := b'
    have hf : f = f' := congrArg (fun q => q.1.down) h
    subst hf
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have htv_eq : tv = tv' := by
      funext i
      have := congrArg (fun q => q.1 (Fin.natAdd _ i)) h2
      simpa [g, Fin.append_right] using this
    subst htv_eq
    rfl
  · exact small_ctxVal S k _ _ _ (hR x.1 a.1 f.down) _

theorem small_tree
    (hF : ∀ s c, LevelsLE E M H us k I.params (I.ctors s c).ordinaryTele)
    (hR : ∀ s c f, LevelsLE E M H us k (I.params ++ (I.ctors s c).ordinaryTele)
      ((I.ctors s c).recursive f).tele) (x : IdxSet M ι) :
    S.Small k (Tree E M H I us pv x) :=
  S.iw (small_shape hF) (small_pos hR) x

/-- The value of the type former is a type of the level of the block. -/
theorem indVal_eq {s : Fin ι.nsorts} {iv : Fin (ι.nindices s) → M.Obj}
    (hS : ∀ k, I.level.eval us = k + 1 → S.Small k (Tree E M H I us pv ⟨s, iv⟩)) :
    ∃ c, indVal E M H I us pv S s iv = M.tyVal ⟨I.level.eval us, c⟩ := by
  unfold indVal
  generalize hL : I.level.eval us = L at hS ⊢
  cases L with
  | zero => exact ⟨_, rfl⟩
  | succ k => exact ⟨_, dif_pos (hS k rfl)⟩

end Block

end Metalean.StructSemantics
