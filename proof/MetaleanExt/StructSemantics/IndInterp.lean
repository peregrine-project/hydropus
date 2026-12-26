module

public import MetaleanExt.StructSemantics.IndWF
public import MetaleanExt.StructSemantics.EnvModel

/-!
# The interpretation of inductive blocks

`blockSem S R E H I`: the values of the heads of a new block `I` in `E`: the type former
`indVal`, the constructors `ctorVal` (the encoded node of a tree, the subtrees being the recursive
fields applied to the valuations of their telescopes) and the recursor `R` (a parameter here).

`BlockOK S R E H η`: the block of `η` was added to a sound prefix `E₀` of `E`, with the values of
`blockSem` over `E₀`, and `H` extends them. It is stable under extension (`BlockOK.there`) and holds
for a new block (`BlockOK.here`).
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

/-- Iterated application of a value to the values of a telescope. -/
noncomputable def appChain {M : StructModel.{w}} : {m : Nat} → M.Obj → (Fin m → M.Obj) → M.Obj
  | 0, g, _ => g
  | _ + 1, g, tv => M.app (appChain g (Fin.init tv)) (tv (Fin.last _))

namespace Block

variable {ζ : Sigs} (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M) {ι : IndSig}
  (I : Inductive ζ ι) (us : Fin ι.nlevels → Nat) (pv : Fin ι.nparams → M.Obj)
  (S : SmallModel M)

/-- The child index of a recursive field at a valuation of its telescope. -/
noncomputable def srcIdx (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fv : Fin (ι.ctors s c).nfields → M.Obj) (f : Fin (ι.ctors s c).nrecFields)
    (tv : Fin ((ι.ctors s c).recursiveArity f) → M.Obj) : IdxSet M ι :=
  ⟨(ι.ctors s c).recursiveTarget f, fun i =>
    den E M H us (I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele)
      (((I.ctors s c).recursive f).indices i) (Fin.append (Fin.append pv fv) tv)⟩

/-- The recursive fields are functions into the trees at the child indices. -/
def RecOK (k : Nat) (hs : ∀ x, S.Small k (Tree E M H I us pv x)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fv : Fin (ι.ctors s c).nfields → M.Obj)
    (rv : Fin (ι.ctors s c).nrecFields → M.Obj) : Prop :=
  ∀ f tv, CtxVal E M H us (I.params ++ (I.ctors s c).ordinaryTele ++
      ((I.ctors s c).recursive f).tele) (Fin.append (Fin.append pv fv) tv) →
    M.Mem (appChain (rv f) tv) ⟨k + 1, S.code (hs (srcIdx E M H I us pv s c fv f tv))⟩

open Classical in
/-- The value of a constructor. -/
noncomputable def ctorVal (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fv : Fin (ι.ctors s c).nfields → M.Obj) (rv : Fin (ι.ctors s c).nrecFields → M.Obj) :
    M.Obj :=
  match I.level.eval us with
  | 0 => none
  | k + 1 =>
    if hs : ∀ x, S.Small k (Tree E M H I us pv x) then
      if h : FieldsOK E M H I us pv s c fv ∧ RecOK E M H I us pv S k hs s c fv rv then
        M.enc ⟨k + 1, S.code (hs ⟨s, tgt E M H I us pv s c fv⟩)⟩ ((S.codeEquiv _).symm
          (@IW.sup _ (Shape E M H I us pv) (Pos E M H I us pv) (src E M H I us pv)
            ⟨s, tgt E M H I us pv s c fv⟩ ⟨c, fv, h.1, rfl⟩ fun b =>
              (S.codeEquiv _) (M.toElt (h.2 b.1 b.2.1 b.2.2))))
      else none
    else none

end Block

variable {M : StructModel.{w}} (S : SmallModel M)

/-- The values of the recursors, as a parameter of the construction. -/
abbrev RecrSem (M : StructModel.{w}) : Type w :=
  ∀ (ζ : Sigs), Env ζ → HeadSem ζ M → (ι : IndSig) → Inductive ζ ι →
    (s : Fin ι.nsorts) → (Fin ι.nlevels → Nat) → Nat → (Fin ι.nparams → M.Obj) →
    (Fin ι.nsorts → M.Obj) → ((s : Fin ι.nsorts) → Fin (ι.nctors s) → M.Obj) →
    (Fin (ι.nindices s) → M.Obj) → M.Obj → M.Obj

variable (R : RecrSem M)

/-- The values of the heads of a new block. -/
noncomputable def blockSem {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) {ι : IndSig}
    (I : Inductive ζ ι) : IndSem M ι where
  ind s us pv iv := Block.indVal E M H I us pv S s iv
  ctor s c us pv fv rv := Block.ctorVal E M H I us pv S s c fv rv
  recr := R ζ E H ι I

/-- The validity of the head of a block. -/
def BlockOK {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) {ι : IndSig}
    (η : Head ζ (.inductive ι)) : Prop :=
  ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M) (I₀ : Inductive ζ₀ ι)
    (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as),
    η = Head.here.map pre.sigs ∧ (H₀.snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H ∧
      EnvWF (E₀.snoc (.inductive I₀)) ∧ ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν

theorem BlockOK.there {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig}
    {H : HeadSem ζ M} {H₂ : HeadSem (ζ.snoc sig) M} (X : H.Extends H₂) {ι : IndSig}
    {η : Head ζ (.inductive ι)} (h : BlockOK S R E H η) :
    BlockOK S R (E.snoc entry) H₂ η.there := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, hη, hX, hE₀, HS⟩ := h
  exact ⟨ζ₀, E₀, H₀, I₀, Env.Prefix.step pre, by subst hη; rfl, hX.step X, hE₀, HS⟩

theorem BlockOK.here {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig}
    {I : Inductive ζ ι} (hE : EnvWF (E.snoc (.inductive I)))
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E M H ν) :
    BlockOK S R (E.snoc (.inductive I)) (H.snoc (sig := .inductive ι) (blockSem S R E H I)) .here :=
  ⟨_, E, H, I, Env.Prefix.refl, rfl, HeadSem.ExtendsP.refl _, hE, HS⟩

section rules

variable {S R} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig}

theorem inductiveWF_of_snoc {ζ₀ : Sigs} {E₀ : Env ζ₀} {I₀ : Inductive ζ₀ ι}
    (h : EnvWF (E₀.snoc (.inductive I₀))) : InductiveWF E₀ I₀ := by
  cases entryWF_of_snoc h with | «inductive» hI => exact hI

/-- The block of a head is the block that was added, read in the current environment. -/
theorem block_level_of_pre {ζ₀ : Sigs} {E₀ : Env ζ₀} {I₀ : Inductive ζ₀ ι}
    (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as) :
    (E.get (Head.here.map pre.sigs)).block.level = I₀.level := by
  rw [Env.get_map pre Head.here]
  simp only [Entry.block_map]
  rfl

/-- **The formation rule** of a valid block. -/
theorem BlockOK.sound_ind {ℓ : Nat} {ν : Param ℓ → Nat} {η : Head ζ (.inductive ι)}
    (hok : BlockOK S R E H η) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
    (ihps : ∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p))
    (ihis : ∀ i, Sound E M H ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) :
    Sound E M H ν Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂)
      (.sort (E.get η).block.level{ls}) := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  intro γ hγ
  have hind : H.ind (Head.here.map pre.sigs) = (blockSem S R E₀ H₀ I₀).ind := hX.ind Head.here
  have hlev := block_level_of_pre pre
  simp only [den_ind, den_sort, hind]
  refine ⟨?_, ?_⟩
  · congr 1
    · funext p; exact (ihps p γ hγ).1
    · funext i; exact (ihis i γ hγ).1
  · have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
    have hI₀ := inductiveWF_of_snoc hE₀
    obtain ⟨c, hc⟩ := Block.indVal_eq (E := E₀) (H := H₀) (I := I₀) (S := S)
      (us := fun i => (ls i).eval ν) (pv := fun p => den E M H ν Γ (ps₁ p) γ)
      (s := s) (iv := fun i => den E M H ν Γ (is₁ i) γ)
      (fun k hk => small_tree_of_wf S hE₀' hI₀ (HS _) hk _ _)
    change M.Mem (Block.indVal E₀ M H₀ I₀ _ _ S s _) _
    rw [hc, hlev]
    exact tyVal_mem_sortVal _ (by rw [Level.eval_inst]; rfl)

end rules

end Metalean.StructSemantics
