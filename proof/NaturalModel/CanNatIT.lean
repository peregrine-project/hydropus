import NaturalModel.CanXTele

open Metalean.OldSet

/-!
# Tuple-coded blocks with arbitrary ordinary fields

A `TBlock` is a block with recursive fields of arity `0` and a level never `0`; nothing is asked
of its ordinary fields (they may be parameters, sorts of polymorphic or indexed blocks such as
`List Nat`, `Option α`, `Vector α n`, or dependent types). The carrier of a sort is that of an
`IBlock` (`icar`: tuple codes of well-founded trees with the target index values, at parameters
in their types), with the field-value bound `XofT` of the field telescope (`CanXTele.lean`) in
place of `XofB`. Every code lies in that bound (`iwt_mem_xofT`), so membership in the carrier
needs no condition on the field types; the formation rule needs the field carriers small at
typed parameters and reachable field prefixes (`FSmall`), which is the soundness of the field
typing (`FieldWF.typeExact`, `FieldWF.levelOK`) under the rules of the prefix.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- A block with recursive fields of arity `0` and a level never `0`, with any ordinary fields. -/
structure TBlock {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop where
  arity0 : ∀ s c f, (ι.ctors s c).recursiveArity f = 0
  large : ∀ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] ≠ 0

theorem TBlock.map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (h : TBlock I) (pre : ζ₁ ⟶ ζ₂) :
    TBlock (I.map pre) where
  arity0 := h.arity0
  large ls := h.large ls

theorem IBlock.toT {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} (h : IBlock I) : TBlock I :=
  ⟨h.arity0, h.large⟩

theorem GBlock.toT {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} (h : GBlock I) : TBlock I :=
  ⟨h.arity0, h.large⟩

theorem FBlock.toT {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} (h : FBlock I) : TBlock I :=
  ⟨h.arity0, h.large⟩

variable {ι : IndSig}

/-! ### A bound from arbitrary domains of the field telescopes -/

/-- The field values of the reachable tuples of the telescopes with domains `doms`. -/
noncomputable def XofD
    (doms : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (f : Fin (ι.ctors s c).nfields) →
      Dom.{u} (ι.nparams + f.val)) (vps : Fin ι.nparams → ZFSet.{u}) : ZFSet.{u} :=
  Lam ∪ ⋃₀ range fun sc : (Σ s : Fin ι.nsorts, Fin (ι.nctors s)) =>
    ⋃₀ image (fun vargs => ⋃₀ range fun f : Fin (ι.ctors sc.1 sc.2).nfields =>
      (Singleton.singleton ((NaturalModel.Asm.IndB.teleOf (doms sc.1 sc.2)).values vps vargs
        (Fin.natAdd ι.nparams f)) : ZFSet.{u}))
    ((NaturalModel.Asm.IndB.teleOf (doms sc.1 sc.2)).sigma (fun _ => {∅}) vps)

theorem mem_xofD
    (doms : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (f : Fin (ι.ctors s c).nfields) →
      Dom.{u} (ι.nparams + f.val)) (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (hk : ∀ f, vf f ∈ doms s c f (Fin.append vps fun j : Fin f.val => vf (j.castLE f.isLt.le)))
    (f : Fin (ι.ctors s c).nfields) :
    vf f ∈ XofD doms vps := by
  have hr := NaturalModel.Asm.IndB.reach_teleOf (doms s c) vps vf hk
  have hp := SemTele.pack_mem (leaf := fun _ => ({∅} : ZFSet.{u})) (tail := ∅) hr (mem_singleton.mpr rfl)
  have hbase : (fun base => Fin.append vps vf (base.castLE
      (NaturalModel.Asm.IndB.teleOf (doms s c)).le)) = vps :=
    funext fun b => by
      rw [show (b.castLE _ : Fin (ι.nparams + (ι.ctors s c).nfields)) = Fin.castAdd _ b from Fin.ext rfl,
        Fin.append_left]
  rw [hbase] at hp
  have hv := SemTele.values_pack (NaturalModel.Asm.IndB.teleOf (doms s c)) (Fin.append vps vf) ∅
  rw [hbase] at hv
  refine mem_union.mpr (.inr (mem_sUnion.mpr ⟨_, mem_range.mpr ⟨⟨s, c⟩, rfl⟩, ?_⟩))
  refine mem_sUnion.mpr ⟨_, mem_image.mpr ⟨_, hp, rfl⟩, ?_⟩
  refine mem_sUnion.mpr ⟨_, mem_range.mpr ⟨f, rfl⟩, ?_⟩
  rw [hv, Fin.append_right]
  exact mem_singleton.mpr rfl

theorem xofD_mem_type
    (doms : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (f : Fin (ι.ctors s c).nfields) →
      Dom.{u} (ι.nparams + f.val)) (vps : Fin ι.nparams → ZFSet.{u}) {k : Nat}
    (hd : ∀ s c f δ, doms s c f δ ∈ U_ k) : XofD doms vps ∈ U_ k := by
  unfold XofD
  refine union_mem_type (Lam_mem_type k) (sUnion_mem_type (range_mem_type ?_ fun sc => ?_))
  · have := countable_sc (ι := ι)
    exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (Cardinal.inaccessible_isInaccessible.{u} k).aleph0_lt
  · have hT : (NaturalModel.Asm.IndB.teleOf (doms sc.1 sc.2)).sigma (fun _ => {∅}) vps ∈ U_ k :=
      SemTele.sigma_mem_type (NaturalModel.Asm.IndB.domsIn_teleOf _ (hd sc.1 sc.2))
        (fun _ => singleton_mem_type empty_mem_type) vps
    refine sUnion_mem_type (image_mem_type hT fun vargs hv => sUnion_mem_type
      (range_mem_type ?_ fun f => singleton_mem_type ?_))
    · have : Countable (Shrink.{u} (Fin (ι.ctors sc.1 sc.2).nfields)) := Countable.of_equiv _ (equivShrink _)
      exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (Cardinal.inaccessible_isInaccessible.{u} k).aleph0_lt
    · obtain ⟨hreach, -, -⟩ := SemTele.mem_sigma.mp hv
      rw [SemTele.values_eq_append] at hreach
      have hm := NaturalModel.Asm.IndB.mem_of_reach_teleOf (doms sc.1 sc.2) vps _ hreach f
      exact mem_type_of_mem (hd sc.1 sc.2 f _) hm

variable {ζ : Sigs} (E : Env ζ) {ζ₁ : Sigs}

theorem xofT_eq_xofD (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) :
    XofT E I ε₁ ls vps = XofD (fdomK E I ε₁ ls) vps := rfl

/-- **Field-code smallness** at parameters `vps`: the field carriers at field prefixes in their
codes lie in `U_ k`. -/
def FSmall (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) (ls : Fin ι.nlevels → Level 0)
    (vps : Fin ι.nparams → ZFSet.{u}) (k : Nat) : Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (f : Fin (ι.ctors s c).nfields),
    (∀ g : Fin (ι.ctors s c).nfields, g.val < f.val → vf g ∈ fst (KofB E I ε₁ ls vps s c vf g)) →
    fst (KofB E I ε₁ ls vps s c vf f) ∈ U_ k

open Classical in
/-- The field domains truncated to `U_ k`. -/
noncomputable def fdomT (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (k : Nat) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (f : Fin (ι.ctors s c).nfields) → Dom.{u} (ι.nparams + f.val) :=
  fun f δ => if fdomK E I ε₁ ls s c f δ ∈ U_ k then fdomK E I ε₁ ls s c f δ else ∅

/-- **The bound is small** under field-code smallness. -/
theorem xofT_mem_type_of_small (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) {k : Nat}
    (hsm : FSmall E I ε₁ ls vps k) : XofT E I ε₁ ls vps ∈ U_ k := by
  have hD : XofD (fdomT E I ε₁ ls k) vps ∈ U_ k :=
    xofD_mem_type _ vps fun s c f δ => by
      unfold fdomT
      split_ifs with h
      · exact h
      · exact empty_mem_type
  refine mem_type_of_subset hD fun z hz => ?_
  rcases mem_union.mp hz with hz | hz
  · exact mem_union.mpr (.inl hz)
  obtain ⟨_, hsc, hz⟩ := mem_sUnion.mp hz
  obtain ⟨sc, rfl⟩ := mem_range.mp hsc
  obtain ⟨_, hva, hz⟩ := mem_sUnion.mp hz
  obtain ⟨vargs, hv, rfl⟩ := mem_image.mp hva
  obtain ⟨_, hf, hz⟩ := mem_sUnion.mp hz
  obtain ⟨f, rfl⟩ := mem_range.mp hf
  rw [mem_singleton] at hz
  subst hz
  obtain ⟨hreach, -, -⟩ := SemTele.mem_sigma.mp hv
  rw [SemTele.values_eq_append] at hreach
  have hm := NaturalModel.Asm.IndB.mem_of_reach_teleOf (fdomK E I ε₁ ls sc.1 sc.2) vps _ hreach
  refine mem_xofD (fdomT E I ε₁ ls k) vps sc.1 sc.2
    (fun f' => (NaturalModel.Asm.IndB.teleOf (fdomK E I ε₁ ls sc.1 sc.2)).values vps vargs
      (Fin.natAdd ι.nparams f')) (fun g => ?_) f
  unfold fdomT
  split_ifs with h1
  · exact hm g
  · exact absurd (hsm sc.1 sc.2 _ g fun g' _ => hm g') h1

/-- **Field-code smallness at typed parameters** (the hypothesis of the formation rule). -/
def TSmall (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) (ls : Fin ι.nlevels → Level 0) : Prop :=
  ∀ (k : Nat) (vps : Fin ι.nparams → ZFSet.{u}), I.level{ls}.eval ![] = k.succ →
    POof E I ε₁ ls vps → FSmall E I ε₁ ls vps k

/-! ### The atoms -/

theorem mem_icarT {I : Inductive ζ₁ ι} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ls : Fin ι.nlevels → Level 0}
    {vps : Fin ι.nparams → ZFSet.{u}} {T : TK.{u} ι} {R : RK.{u} ι} {PO : Prop} {s : Fin ι.nsorts}
    {vis : Fin (ι.nindices s) → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ icar (KofB E I ε₁ ls vps) T R (XofT E I ε₁ ls vps) PO s vis ↔
      PO ∧ IWT ι (KofB E I ε₁ ls vps) T R s vis z := by
  unfold icar
  rw [mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨iwt_mem_xofT E I ε₁ ls vps h.2, h⟩⟩

/-- **The atoms of a `TBlock` head** `η` of a prefix `E₁`, with image `ηr` in `E`. -/
structure CanTAtoms {ζ₁ : Sigs} (E₁ : Env ζ₁) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (η : Head ζ₁ (.inductive ι)) (ηr : Head ζ (.inductive ι)) : Prop where
  ind : ∀ s ls vps vis, ε₁ (.ind η s ls vps vis) =
    icode E ηr ls (KofB E (E₁.get η).block ε₁ ls vps) (TofB E (E₁.get η).block ε₁ ls vps)
      (RofB E (E₁.get η).block ε₁ ls vps) (XofT E (E₁.get η).block ε₁ ls vps)
      (POof E (E₁.get η).block ε₁ ls vps) s vis
  ctor : ∀ s c ls vps vfds vrec, ε₁ (.ctor η s c ls vps vfds vrec) = gnode c.val vfds vrec
  recr : ∀ s ls l vps vms vmins vis vmaj, ε₁ (.recr η s ls l vps vms vmins vis vmaj) =
    irecv (KofB E (E₁.get η).block ε₁ ls vps) (TofB E (E₁.get η).block ε₁ ls vps)
      (RofB E (E₁.get η).block ε₁ ls vps) vmins s vis vmaj

section RulesT

variable {E} {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive ι)}
  {ηr : Head ζ (.inductive ι)} (A : CanTAtoms E E₁ ε₁ η ηr) (hI : TBlock (E₁.get η).block)
  (ls : Fin ι.nlevels → Level 0)
include A

theorem ti_mem_ind {s : Fin ι.nsorts} {vps vis} {z : ZFSet.{u}} :
    z ∈ fst (ε₁ (.ind η s ls vps vis)) ↔ POof E (E₁.get η).block ε₁ ls vps ∧
      IWT ι (KofB E (E₁.get η).block ε₁ ls vps) (TofB E (E₁.get η).block ε₁ ls vps)
        (RofB E (E₁.get η).block ε₁ ls vps) s vis z := by
  rw [A.ind, icode, fst_mkCodeC, mem_icarT E]

include hI

theorem ti_mem_recField {n : Nat} (γ : Fin n → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (vps' : Fin ι.nparams → ZFSet.{u}) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (σ : Subst ζ₁ 0 (ι.nparams + (ι.ctors s c).nfields) n)
    (hps : ∀ p, zden (canZ E) ε₁ ![] γ (ps p) = vps' p)
    (hσ : (fun v => zden (canZ E) ε₁ ![] γ (σ v)) = Fin.append vps' vf) {z : ZFSet.{u}} :
    z ∈ fst (zden (canZ E) ε₁ ![] γ
      ((((E₁.get η).block.ctors s c).recursive f).instantiatedType η ls ps σ)) ↔
      POof E (E₁.get η).block ε₁ ls vps' ∧
      IWT ι (KofB E (E₁.get η).block ε₁ ls vps') (TofB E (E₁.get η).block ε₁ ls vps')
        (RofB E (E₁.get η).block ε₁ ls vps') ((ι.ctors s c).recursiveTarget f)
        (RofB E (E₁.get η).block ε₁ ls vps' s c vf f) z := by
  rw [zden_instantiatedType_idx _ (hI.arity0 s c f), ti_mem_ind A ls, hσ]
  have : (fun p => zden (canZ E) ε₁ ![] γ (ps p)) = vps' := funext hps
  rw [this]
  rfl

/-- **A minor premise applied to the fields, the recursive fields and values of the induction
hypotheses** lies in the motive at the target index values and the constructor code. -/
theorem ti_minor_app {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {vm : ZFSet.{u}}
    (h : vm ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c)))
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (hPO : POof E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p)))
    (hv : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls
      (fun p => zden (canZ E) ε₁ ![] δ (ps p)) s c vfds f))
    (hw : ∀ f, IWT ι (KofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p)))
      (TofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p)))
      (RofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p)))
      ((ι.ctors s c).recursiveTarget f)
      (RofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p)) s c vfds f) (vr f))
    (hrs : ∀ f, rs f ∈ fst (Aczel.app (Aczel.apps
      (zden (canZ E) ε₁ ![] δ (ms ((ι.ctors s c).recursiveTarget f)))
      (RofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p)) s c vfds f)) (vr f))) :
    Aczel.apps (Aczel.apps (Aczel.apps vm vfds) vr) rs ∈
      fst (Aczel.app (Aczel.apps (zden (canZ E) ε₁ ![] δ (ms s))
        (TofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p)) s c vfds))
        (gnode c.val vfds vr)) := by
  rw [caseFnType_eq_pi3] at h
  have G1 : ZArgs E ε₁ δ (((E₁.get η).block.ctors s c).ordinaryFieldTele η ls ps) vfds := by
    have := zargs_ordFTv ls δ ps vfds hv _ le_rfl
    have ev : (fun j : Fin (ι.ctors s c).nfields => vfds (j.castLE le_rfl)) = vfds :=
      funext fun j => by rw [Fin.castLE_refl]
    rw [ev] at this
    exact this
  have h1 := z_teleApps G1 _ _ h
  have G2 : ZArgs E ε₁ (Fin.append δ vfds)
      (((E₁.get η).block.ctors s c).recursiveFieldTele η ls
        (fun i => (ps i).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0)) vr := by
    unfold Ctor.recursiveFieldTele Ctor.recursiveFieldTeleAux
    refine zargs_ofTypes E ε₁ _ _ _ fun f => ?_
    refine (ti_mem_recField A hI ls _ s c (f.castLE le_rfl) _
      (fun p => zden (canZ E) ε₁ ![] δ (ps p)) vfds _ (fun p => ?_) ?_).mpr ⟨hPO, ?_⟩
    · rw [zden_wkN']
      congr 1
      funext b
      exact Fin.append_left _ _ b
    · funext v
      refine Fin.addCases (fun p => ?_) (fun f => ?_) v
      · rw [Fin.append_left, Fin.append_left, zden_wkN']
        congr 1
        funext b
        exact Fin.append_left _ _ b
      · rw [Fin.append_right, Fin.append_right]
        show Fin.append δ vfds (Fin.natAdd n f) = _
        rw [Fin.append_right]
    · rw [Fin.castLE_refl]
      exact hw f
  have h2 := z_teleApps G2 _ _ h1
  have G3 : ZArgs E ε₁ (Fin.append (Fin.append δ vfds) vr)
      (((E₁.get η).block.ctors s c).ihTele ls ps ms) rs := by
    unfold Ctor.ihTele
    refine zargs_ofTypes E ε₁ _ _ _ fun f => ?_
    unfold Ctor.ihType Ctor.ihTypeWith
    rw [zden_ihType_idx _ (hI.arity0 s c f)]
    rw [zden_wkN', zden_wkN']
    have e1 : (fun base : Fin n => Fin.append (Fin.append δ vfds) vr
        ((base.castAdd (ι.ctors s c).nfields).castAdd (ι.ctors s c).nrecFields)) = δ := by
      funext b; simp
    have e2 : zden (canZ E) ε₁ ![] (Fin.append (Fin.append δ vfds) vr)
        ((ι.ctors s c).fieldRecursive f) = vr f := by
      simp [CtorSig.fieldRecursive, zden]
    have e3 : (fun v => zden (canZ E) ε₁ ![] (Fin.append (Fin.append δ vfds) vr)
        (Fin.append ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary v)) =
        Fin.append (fun p => zden (canZ E) ε₁ ![] δ (ps p)) vfds := by
      funext v
      refine Fin.addCases (fun p => ?_) (fun f => ?_) v
      · rw [Fin.append_left, Fin.append_left]
        simp [CtorSig.fieldParams, zden_wkN']
      · rw [Fin.append_right, Fin.append_right]
        simp [CtorSig.fieldOrdinary, zden]
    rw [e1, e2, e3]
    exact hrs f
  have h3 := z_teleApps G3 _ _ h2
  rw [zden_caseTypeX, A.ctor] at h3
  exact h3

/-- **The recursor lies in the motive**, by induction on well-founded trees. -/
theorem tirecv_mem {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n)
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) (vps' : Fin ι.nparams → ZFSet.{u})
    (hps : ∀ p, zden (canZ E) ε₁ ![] δ (ps p) = vps' p)
    (hPO : POof E (E₁.get η).block ε₁ ls vps')
    (hmins : ∀ s c, vmins s c ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c)))
    {s : Fin ι.nsorts} {vis : Fin (ι.nindices s) → ZFSet.{u}} {z : ZFSet.{u}}
    (hz : IWT ι (KofB E (E₁.get η).block ε₁ ls vps') (TofB E (E₁.get η).block ε₁ ls vps')
      (RofB E (E₁.get η).block ε₁ ls vps') s vis z) :
    irecv (KofB E (E₁.get η).block ε₁ ls vps') (TofB E (E₁.get η).block ε₁ ls vps')
      (RofB E (E₁.get η).block ε₁ ls vps') vmins s vis z ∈
      fst (Aczel.app (Aczel.apps (zden (canZ E) ε₁ ![] δ (ms s)) vis) z) := by
  have e : (fun p => zden (canZ E) ε₁ ![] δ (ps p)) = vps' := funext hps
  subst e
  induction hz with
  | mk s c vf vr hk hw ih =>
    rw [irecv_node _ _ _ vmins c vf vr hk hw]
    exact ti_minor_app A hI ls δ ps ms s c (hmins s c) vf vr _ hPO hk hw ih

omit hI in
/-- **η for structures** of a `TBlock`: the projections of a code are its fields. -/
theorem tiEta {n : Nat} {γ : Fin n → ZFSet.{u}} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ps : Fin ι.nparams → Expr ζ₁ 0 n} {is : Fin (ι.nindices s) → Expr ζ₁ 0 n} {maj : Expr ζ₁ 0 n}
    (h : (E₁.get η).block.IsStructure s c)
    (hmaj : ZDefeq (canZ E) ε₁ ![] γ maj maj (.ind η s ls ps is)) :
    ZDefeq (canZ E) ε₁ ![] γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is) := by
  have hm := hmaj.mem
  change zden (canZ E) ε₁ ![] γ maj ∈ fst (ε₁ _) at hm
  have hm' := hm
  rw [ti_mem_ind A ls] at hm'
  obtain ⟨c', vf', vr', hk', hw', -, hc'⟩ := iwt_inv hm'.2
  have e : c' = c := h.ctor_unique c'
  subst e
  have hnr : (ι.ctors s c').nrecFields = 0 := by
    by_contra hne
    exact h.no_recursive.false ⟨0, Nat.pos_of_ne_zero hne⟩
  have eproj : ∀ f, zden (canZ E) ε₁ ![] γ (h.projTerm η ls ps f maj) = vf' f := by
    intro f
    rw [Inductive.IsStructure.projTerm_eq_recr]
    show ε₁ (.recr η s ls _ _ _ _ _ (zden (canZ E) ε₁ ![] γ maj)) = _
    have hvis : ∀ (a b : Fin (ι.nindices s) → ZFSet.{u}), a = b :=
      fun a b => funext fun i => h.no_indices.false i |>.elim
    rw [A.recr, hc', irecv_node' _ _ _ _ c' vf' vr' hk' hw' _ (hvis _ _),
      Aczel.apps_of_zero hnr, Aczel.apps_of_zero hnr]
    have e3 : zden (canZ E) ε₁ ![] γ (h.projectionCases η ls ps f (h.projectionMotives η ls ps f) s c') =
        zden (canZ E) ε₁ ![] γ (Ctx.lam ((ι.ctors s c').caseOrdinary f)
          ((E₁.get η).block.caseTele η ls ps (h.projectionMotives η ls ps f) s c')) := rfl
    rw [e3]
    have e4 : Ctx.lam ((ι.ctors s c').caseOrdinary f)
        ((E₁.get η).block.caseTele η ls ps (h.projectionMotives η ls ps f) s c') =
        Ctx.lam (Ctx.lam (Ctx.lam ((ι.ctors s c').caseOrdinary f)
            (((E₁.get η).block.ctors s c').ihTele ls ps (h.projectionMotives η ls ps f)))
          (((E₁.get η).block.ctors s c').recursiveFieldTele η ls
            (fun i => (ps i).wkN (ι.ctors s c').nfields)
            (Expr.boundVars n (ι.ctors s c').nfields 0)))
          (((E₁.get η).block.ctors s c').ordinaryFieldTele η ls ps) := by
      unfold Inductive.caseTele Ctor.fieldTele Ctx.lam
      rw [Tele.foldr_append, Tele.foldr_append]
    rw [e4]
    have G1 : ZArgs E ε₁ γ (((E₁.get η).block.ctors s c').ordinaryFieldTele η ls ps) vf' := by
      have := zargs_ordFTv ls γ ps vf' hk' _ le_rfl
      have ev : (fun j : Fin (ι.ctors s c').nfields => vf' (j.castLE le_rfl)) = vf' :=
        funext fun j => by rw [Fin.castLE_refl]
      rw [ev] at this
      exact this
    rw [z_teleLamApps E G1, zden_lam_zero E _ hnr _ _ (fun _ => ∅), zden_lam_zero E _ hnr _ _ (fun _ => ∅)]
    unfold CtorSig.caseOrdinary
    rw [zden_wkN']
    simp [CtorSig.fieldOrdinary, zden]
  have hval : zden (canZ E) ε₁ ![] γ (h.rebuildTerm η ls ps maj) = zden (canZ E) ε₁ ![] γ maj := by
    show ε₁ (.ctor η s c' ls _ _ _) = _
    rw [A.ctor, hc']
    congr 1
    · exact funext eproj
    · funext f; exact (h.no_recursive.false f).elim
  refine ⟨hval, ?_⟩
  show zden (canZ E) ε₁ ![] γ _ ∈ fst _
  rw [hval]
  exact hm

/-- **The rules of a `TBlock` in the glued model**, given the smallness of the field codes at
typed parameters (`hsm`). -/
theorem zindValR_T (hsm : TSmall E (E₁.get η).block ε₁ ls) :
    ZIndValR (canZ E) ε₁ ![] (E₁.get η).block η ls where
  ind := by
    intro s vps vis hps _
    show ε₁ _ ∈ fst (csort E _)
    rw [A.ind, csort, fst_mkCodeC]
    rcases Nat.eq_zero_or_eq_succ_pred ((E₁.get η).block.level{ls}.eval ![]) with h0 | hk
    · exact absurd h0 (hI.large ls)
    · rw [hk]
      have hPO : POof E (E₁.get η).block ε₁ ls vps :=
        poof_of E _ ls (Fin.append vps vis) (gvL _ _) vps (fun p => by simp) hps
      exact mkCodeC_mem E (icar_mem _ _ _ _ s vis
        (xofT_mem_type_of_small E _ ε₁ ls vps (hsm _ vps hk hPO)))
        (sat_IRel E ηr ls _ _ _ _ _ s)
  ctor := by
    intro s c vps vfds vrec hps hfd hrec
    show ε₁ _ ∈ fst (ε₁ _)
    rw [A.ctor, ti_mem_ind A ls]
    have eσ : (fun v => zden (canZ E) ε₁ ![] (Fin.append (Fin.append vps vfds) vrec)
        (Fin.append (cp ι.nparams (ι.ctors s c).nfields (ι.ctors s c).nrecFields)
          (cf ι.nparams (ι.ctors s c).nfields (ι.ctors s c).nrecFields) v)) = Fin.append vps vfds := by
      funext v
      refine Fin.addCases (fun p => ?_) (fun f => ?_) v
      · rw [Fin.append_left, Fin.append_left]; simp
      · rw [Fin.append_right, Fin.append_right]; simp
    have hPO : POof E (E₁.get η).block ε₁ ls vps :=
      poof_of E _ ls _ _ vps (fun p => by simp) hps
    have hk : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f) := fun f => by
      have h := hfd f
      change vfds f ∈ fst _ at h
      rw [zden_subst] at h
      have e2 : (fun v => zden (canZ E) ε₁ ![] (Fin.append (Fin.append vps vfds) vrec)
          (Fin.append (cp ι.nparams (ι.ctors s c).nfields (ι.ctors s c).nrecFields)
            (fun previous : Fin f.val => cf ι.nparams (ι.ctors s c).nfields (ι.ctors s c).nrecFields
              (previous.castLE f.isLt.le)) v)) =
          Fin.append vps fun prior : Fin f.val => vfds (prior.castLE f.isLt.le) := by
        rw [zden_append]
        congr 1 <;> funext v <;> simp
      rw [e2] at h
      exact h
    have eT : (fun i => zden (canZ E) ε₁ ![] (Fin.append (Fin.append vps vfds) vrec)
        (((E₁.get η).block.ctors s c).targetIndex ls
          (cp ι.nparams (ι.ctors s c).nfields (ι.ctors s c).nrecFields)
          (cf ι.nparams (ι.ctors s c).nfields (ι.ctors s c).nrecFields) i)) =
        TofB E (E₁.get η).block ε₁ ls vps s c vfds := by
      funext i
      unfold Ctor.targetIndex
      rw [zden_subst, eσ]
      rfl
    rw [eT]
    refine ⟨hPO, .mk s c vfds vrec hk fun f => ?_⟩
    exact ((ti_mem_recField A hI ls _ s c f _ vps vfds _ (fun p => by simp) eσ).mp (hrec f)).2
  recr := by
    intro s l vps vms vmins vis vmaj _ _ _ hmins _ hmaj
    change vmaj ∈ fst (ε₁ _) at hmaj
    rw [ti_mem_ind A ls] at hmaj
    have e : (fun p => zden (canZ E) ε₁ ![] (rγ vps vms vmins vis vmaj) (rp ι s p)) = vps :=
      funext fun p => by simp
    have ei : (fun i => zden (canZ E) ε₁ ![] (rγ vps vms vmins vis vmaj) (ri ι s i)) = vis :=
      funext fun i => by simp
    rw [e, ei] at hmaj
    show ε₁ _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((rm ι s s).apps (ri ι s))) _)
    rw [A.recr, zden_apps', ei, rj_zden]
    exact tirecv_mem A hI ls _ _ _ _ vps (fun p => by simp) hmaj.1 (fun s' c => hmins s' c) hmaj.2
  iota := by
    intro s c l vps vms vmins vfds vrec _ hps _ hmins hfd hrec
    set V : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u} := fun a b => vmins (mi a b) with hV
    have e1 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qp ι s c p)) = vps :=
      funext fun p => qp_zden _ _ _ _ _ p
    have e3 : (fun a b => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qmn ι s c a b)) = V :=
      funext fun a => funext fun b => qmn_zden _ _ _ _ _ a b
    have e4 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qf ι s c p)) = vfds :=
      funext fun p => qf_zden _ _ _ _ _ p
    have e5 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qr ι s c p)) = vrec :=
      funext fun p => qr_zden _ _ _ _ _ p
    have eσ : (fun v => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        (Fin.append (qp ι s c) (qf ι s c) v)) = Fin.append vps vfds := by
      funext v
      refine Fin.addCases (fun p => ?_) (fun f => ?_) v
      · rw [Fin.append_left, Fin.append_left]; simp
      · rw [Fin.append_right, Fin.append_right]; simp
    have hPO : POof E (E₁.get η).block ε₁ ls vps :=
      poof_of E _ ls _ _ vps (fun p => qp_zden _ _ _ _ _ p) hps
    have hk : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f) := fun f => by
      have h := hfd f
      change vfds f ∈ fst _ at h
      rw [zden_subst] at h
      have e2 : (fun v => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
          (Fin.append (qp ι s c) (fun previous : Fin f.val => qf ι s c (previous.castLE f.isLt.le)) v)) =
          Fin.append vps fun prior : Fin f.val => vfds (prior.castLE f.isLt.le) := by
        rw [zden_append]
        congr 1; funext v; simp
      rw [e2] at h
      exact h
    have hw : ∀ f, IWT ι (KofB E (E₁.get η).block ε₁ ls vps) (TofB E (E₁.get η).block ε₁ ls vps)
        (RofB E (E₁.get η).block ε₁ ls vps) ((ι.ctors s c).recursiveTarget f)
        (RofB E (E₁.get η).block ε₁ ls vps s c vfds f) (vrec f) := fun f =>
      ((ti_mem_recField A hI ls _ s c f _ vps vfds _ (fun p => qp_zden _ _ _ _ _ p) eσ).mp
        (hrec f)).2
    have eT : (fun i => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        (((E₁.get η).block.ctors s c).targetIndex ls (qp ι s c) (qf ι s c) i)) =
        TofB E (E₁.get η).block ε₁ ls vps s c vfds := by
      funext i
      unfold Ctor.targetIndex
      rw [zden_subst, eσ]
      rfl
    have hval : zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        ((E₁.get η).block.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        irecv (KofB E (E₁.get η).block ε₁ ls vps) (TofB E (E₁.get η).block ε₁ ls vps)
          (RofB E (E₁.get η).block ε₁ ls vps) V s (TofB E (E₁.get η).block ε₁ ls vps s c vfds)
          (gnode c.val vfds vrec) := by
      show ε₁ (.recr η s ls l _ _ _ _ (ε₁ (.ctor η s c ls _ _ _))) = _
      rw [A.ctor, A.recr, e1, e3, eT, e4, e5]
    have e6 : (fun f => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        (Inductive.iotaIHs (E₁.get η).block η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c)
          (qr ι s c) f)) =
        fun f => irecv (KofB E (E₁.get η).block ε₁ ls vps) (TofB E (E₁.get η).block ε₁ ls vps)
          (RofB E (E₁.get η).block ε₁ ls vps) V ((ι.ctors s c).recursiveTarget f)
          (RofB E (E₁.get η).block ε₁ ls vps s c vfds f) (vrec f) := by
      funext f
      unfold Inductive.iotaIHs
      rw [zden_iotaIH_idx _ (hI.arity0 s c f), A.recr, e1, e3, qr_zden, eσ]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hval, irecv_node _ _ _ V c vfds vrec hk hw]
      unfold Inductive.iotaRhs
      rw [zden_apps', zden_apps', zden_apps', e4, e5, e6, qmn_zden]
    · rw [hval]
      show _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((qm ι s c s).apps _)) (ε₁ (.ctor η s c ls _ _ _)))
      rw [zden_apps', eT, A.ctor, e4, e5]
      exact tirecv_mem A hI ls _ _ _ V vps (fun p => qp_zden _ _ _ _ _ p) hPO
        (fun s' c' => hmins s' c') (.mk s c vfds vrec hk hw)
  etaStruct := by
    intro n γ s c ps is maj h _ hmaj
    exact tiEta A ls h hmaj

theorem zindRules_T (hsm : TSmall E (E₁.get η).block ε₁ ls) :
    ZIndRules (canZ E) ε₁ ![] (E₁.get η).block η ls :=
  (zindValR_iff_rules _ η ls).mp (zindValR_T A hI ls hsm)

end RulesT

/-! ### Fibres and the motive law -/

section FinalT

variable {E} {ε : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive ι)}
  (A : CanTAtoms E E ε η η) (ls : Fin ι.nlevels → Level 0)
include A

/-- **Fibre separation** for a `TBlock`: from the injectivity of the tuple codes. -/
theorem glueFib_T : GlueFib E ε ι η ls := by
  intro s c vps vfds vrec vis h
  rw [A.ctor, ti_mem_ind A ls] at h
  obtain ⟨c', vf', vr', -, -, hvis, hz⟩ := iwt_inv h.2
  obtain ⟨hc, hf, -⟩ := gnode_inj' hz
  subst hc
  cases hf
  exact hvis

/-- **The motive law** for a `TBlock`, given that the target index values of the constructors
lie in the index telescope (`hIO`, soundness of `CtorWF.targetIndices`). -/
theorem motiveLaw_T
    (hIO : ∀ vps (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u}),
      POof E (E.get η).block ε ls vps → (∀ f, vf f ∈ fst (KofB E (E.get η).block ε ls vps s c vf f)) →
      IOof E (E.get η).block ε ls vps s (TofB E (E.get η).block ε ls vps s c vf)) :
    MotiveLaw E ε ι η ls := by
  intro l t vps vm vis z h hz
  have hz0 := hz
  rw [ti_mem_ind A ls] at hz0
  obtain ⟨c, vf, vr, hk, -, hvis, -⟩ := iwt_inv hz0.2
  have hio := hIO vps t c vf hz0.1 hk
  rw [← hvis] at hio
  change vm ∈ fst (cden E ε vps (Ctx.pi (.forallE (.ind η t ls
    (fun i => (Expr.var i).wkN (ι.nindices t)) fun index => .var ⟨ι.nparams + index.val, by omega⟩)
    (.sort l)) ((E.get η).block.indexTele ls t fun q => .var q))) at h
  have hmem := z_teleApps hio _ _ h
  change Aczel.apps vm vis ∈ fst (cpi E _ _) at hmem
  rw [cpi, fst_mkCodeC] at hmem
  have hz' : z ∈ fst (cden E ε (Fin.append vps vis) (.ind η t ls
      (fun i => (Expr.var i).wkN (ι.nindices t)) fun index => .var ⟨ι.nparams + index.val, by omega⟩)) := by
    change z ∈ fst (ε (.ind η t ls _ _))
    have e1 : (fun i => zden (canZ E) ε ![] (Fin.append vps vis) ((Expr.var i).wkN (ι.nindices t))) =
        vps := by
      funext i
      rw [zden_wkN']
      exact Fin.append_left vps vis i
    have e2 : (fun index : Fin (ι.nindices t) => zden (canZ E) ε ![] (Fin.append vps vis)
        (Expr.var ⟨ι.nparams + index.val, by omega⟩)) = vis := by
      funext i
      exact Fin.append_right vps vis i
    rw [e1, e2]
    exact hz
  have := Aczel.app_mem hmem hz'
  change _ ∈ fst (csort E _) at this
  rw [csort, fst_mkCodeC] at this
  exact ⟨_, this⟩

theorem rfcode_T (hI : TBlock (E.get η).block)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nrecFields) :
    rfcode E ε η ls s c vps vfds f =
      icode E η ls (KofB E (E.get η).block ε ls vps) (TofB E (E.get η).block ε ls vps)
        (RofB E (E.get η).block ε ls vps) (XofT E (E.get η).block ε ls vps)
        (POof E (E.get η).block ε ls vps) ((ι.ctors s c).recursiveTarget f)
        (RofB E (E.get η).block ε ls vps s c vfds f) := by
  unfold rfcode Ctor.recursiveFieldExpr
  rw [zden_instantiatedType_idx _ (hI.arity0 s c f), A.ind]
  have e1 : (fun p => zden (canZ E) ε ![] (Fin.append vps vfds) (gvL ι.nparams (ι.ctors s c).nfields p)) =
      vps := funext fun p => by simp
  have e2 : (fun v => zden (canZ E) ε ![] (Fin.append vps vfds)
      (Fin.append (gvL ι.nparams (ι.ctors s c).nfields) (gvR ι.nparams (ι.ctors s c).nfields) v)) =
      Fin.append vps vfds := by
    funext v
    refine Fin.addCases (fun p => ?_) (fun g => ?_) v
    · rw [Fin.append_left, Fin.append_left]; simp
    · rw [Fin.append_right, Fin.append_right]; simp
  rw [e1, e2]
  rfl

theorem irel_grelT (hI : TBlock (E.get η).block) (vps : Fin ι.nparams → ZFSet.{u})
    {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : IRel E η ls (KofB E (E.get η).block ε ls vps) (TofB E (E.get η).block ε ls vps)
      (RofB E (E.get η).block ε ls vps) (XofT E (E.get η).block ε ls vps)
      (POof E (E.get η).block ε ls vps) s z r) :
    GRel E ε η ls vps s z r := by
  induction h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf hw hS _ ih =>
    rw [← A.ctor s c ls vps vfds vrec]
    refine .mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf (fun f => ?_) ih
    rw [rfcode_T A ls hI s c vps vfds f]
    obtain ⟨l, hl⟩ := hS f
    refine ⟨?_, l, mkCodeC_mem E hl (sat_IRel E η ls _ _ _ _ _ _)⟩
    rw [icode, fst_mkCodeC]
    exact hw f

theorem grel_irelT (hI : TBlock (E.get η).block) (vps : Fin ι.nparams → ZFSet.{u})
    {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ} (h : GRel E ε η ls vps s z r) :
    IRel E η ls (KofB E (E.get η).block ε ls vps) (TofB E (E.get η).block ε ls vps)
      (RofB E (E.get η).block ε ls vps) (XofT E (E.get η).block ε ls vps)
      (POof E (E.get η).block ε ls vps) s z r := by
  induction h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf hrV _ ih =>
    rw [A.ctor]
    refine .mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf (fun f => ?_) (fun f => ?_) ih
    · have h := (hrV f).1
      rwa [rfcode_T A ls hI s c vps vfds f, icode, fst_mkCodeC] at h
    · obtain ⟨l, hl⟩ := (hrV f).2
      have h := fst_mem_of_mem_VC E hl
      rw [rfcode_T A ls hI s c vps vfds f, icode, fst_mkCodeC] at h
      exact ⟨l, h⟩

end FinalT

/-- **The sorts of a `TBlock` denote glued codes**: `IRel` is `GRel`. -/
theorem glueAtoms_T {ε : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive ι)}
    (A : CanTAtoms E E ε η η) (hI : TBlock (E.get η).block) : GlueAtoms E ε ι η := by
  intro ls s vps vis
  rw [A.ind]
  unfold gcode icode
  rw [fst_mkCodeC]
  exact mkCodeC_congr fun z _ r => ⟨irel_grelT A ls hI vps, grel_irelT A ls hI vps⟩

end NaturalModel.Can
