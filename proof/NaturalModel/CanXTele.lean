import NaturalModel.CanEnvI

open Metalean.OldSet

/-!
# A field-value bound from the field telescope

`XofT` collects the field values of all constructor codes reachable in the field telescope of a
block (domains: the carriers of the field codes `KofB`). Every field value of a code whose fields
lie in their codes lies in `XofT` (`mem_xofT`), without a condition on the field types, and `XofT`
is small if the field codes' carriers are (`xofT_mem_type`); the latter is the semantic typing of
the field types, which would have to be threaded through the construction (not done).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} (E : Env ζ) {ζ₁ : Sigs} {ι : IndSig}

/-- The domains of the field telescope of constructor `(s, c)`. -/
noncomputable def fdomK (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (f : Fin (ι.ctors s c).nfields) → Dom.{u} (ι.nparams + f.val) :=
  fun f δ => fst (zden (canZ E) ε₁ ![] δ ((I.ctors s c).ordinary f).type{ls})

/-- The packed field tuples of constructor `(s, c)` at the parameters `vps`. -/
noncomputable def ftuples (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) : ZFSet.{u} :=
  (NaturalModel.Asm.IndB.teleOf (fdomK E I ε₁ ls s c)).sigma (fun _ => {∅}) vps

/-- The field values of the packed tuples of `(s, c)`. -/
noncomputable def fvals (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) : ZFSet.{u} :=
  ⋃₀ image (fun vargs => ⋃₀ range fun f : Fin (ι.ctors s c).nfields =>
      (Singleton.singleton ((NaturalModel.Asm.IndB.teleOf (fdomK E I ε₁ ls s c)).values vps vargs
        (Fin.natAdd ι.nparams f)) : ZFSet.{u}))
    (ftuples E I ε₁ ls vps s c)

/-- **The bound from the field telescope.** -/
noncomputable def XofT (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) : ZFSet.{u} :=
  Lam ∪ ⋃₀ range fun sc : (Σ s : Fin ι.nsorts, Fin (ι.nctors s)) => fvals E I ε₁ ls vps sc.1 sc.2

/-- **Field values of codes lie in the bound.** -/
theorem mem_xofT (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) (ls : Fin ι.nlevels → Level 0)
    (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (hk : ∀ f, vf f ∈ fst (KofB E I ε₁ ls vps s c vf f)) (f : Fin (ι.ctors s c).nfields) :
    vf f ∈ XofT E I ε₁ ls vps := by
  have hr := NaturalModel.Asm.IndB.reach_teleOf (fdomK E I ε₁ ls s c) vps vf hk
  have hp := SemTele.pack_mem (leaf := fun _ => ({∅} : ZFSet.{u})) (tail := ∅) hr (mem_singleton.mpr rfl)
  have hbase : (fun base => Fin.append vps vf (base.castLE
      (NaturalModel.Asm.IndB.teleOf (fdomK E I ε₁ ls s c)).le)) = vps :=
    funext fun b => by
      rw [show (b.castLE _ : Fin (ι.nparams + (ι.ctors s c).nfields)) = Fin.castAdd _ b from Fin.ext rfl,
        Fin.append_left]
  rw [hbase] at hp
  have hv := SemTele.values_pack (NaturalModel.Asm.IndB.teleOf (fdomK E I ε₁ ls s c)) (Fin.append vps vf) ∅
  rw [hbase] at hv
  refine mem_union.mpr (.inr (mem_sUnion.mpr ⟨_, mem_range.mpr ⟨⟨s, c⟩, rfl⟩, ?_⟩))
  refine mem_sUnion.mpr ⟨_, mem_image.mpr ⟨_, hp, rfl⟩, ?_⟩
  refine mem_sUnion.mpr ⟨_, mem_range.mpr ⟨f, rfl⟩, ?_⟩
  rw [hv, Fin.append_right]
  exact mem_singleton.mpr rfl

/-- **The bound is small** if the carriers of the field codes are, at every prefix. -/
theorem xofT_mem_type (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) {k : Nat}
    (hd : ∀ s c f δ, fdomK E I ε₁ ls s c f δ ∈ U_ k) : XofT E I ε₁ ls vps ∈ U_ k := by
  unfold XofT
  refine union_mem_type (Lam_mem_type k) (sUnion_mem_type (range_mem_type ?_ fun sc => ?_))
  · have := countable_sc (ι := ι)
    exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (Cardinal.inaccessible_isInaccessible.{u} k).aleph0_lt
  · unfold fvals
    have hT : ftuples E I ε₁ ls vps sc.1 sc.2 ∈ U_ k :=
      SemTele.sigma_mem_type (NaturalModel.Asm.IndB.domsIn_teleOf _ (hd sc.1 sc.2))
        (fun _ => singleton_mem_type empty_mem_type) vps
    refine sUnion_mem_type (image_mem_type hT fun vargs hv => sUnion_mem_type
      (range_mem_type ?_ fun f => singleton_mem_type ?_))
    · have : Countable (Shrink.{u} (Fin (ι.ctors sc.1 sc.2).nfields)) := Countable.of_equiv _ (equivShrink _)
      exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (Cardinal.inaccessible_isInaccessible.{u} k).aleph0_lt
    · obtain ⟨hreach, -, -⟩ := SemTele.mem_sigma.mp hv
      rw [SemTele.values_eq_append] at hreach
      have hm := NaturalModel.Asm.IndB.mem_of_reach_teleOf (fdomK E I ε₁ ls sc.1 sc.2) vps _ hreach f
      exact mem_type_of_mem (hd sc.1 sc.2 f _) hm

/-- `gwt_mem_bound` with the bound required only for field tuples in their codes. -/
theorem gwt_mem_bound' {K : FK.{u} ι} {X : ZFSet.{u}}
    (hX : ∀ s c (vf : Fin (ι.ctors s c).nfields → ZFSet.{u}), (∀ f, vf f ∈ fst (K s c vf f)) →
      ∀ f, vf f ∈ X) {s : Fin ι.nsorts} {z : ZFSet.{u}}
    (h : GWT ι K s z) : z ∈ gbound ι X := by
  induction h with
  | mk s c vf vr hk _ ih =>
    have hx : ∀ f, vf f ∈ X := hX s c vf hk
    choose n hn using fun f => mem_gbound.mp (ih f)
    let m := Finset.univ.sup n
    have hr : ∀ f, vr f ∈ gB ι X m := fun f =>
      gB_mono X (Finset.le_sup (Finset.mem_univ f)) (hn f)
    exact mem_gbound.mpr ⟨m + 1, mem_union.mpr (.inr (gnode_mem_layer s c vf vr hx hr))⟩

/-- `iwt_mem_bound` with the bound required only for field tuples in their codes. -/
theorem iwt_mem_bound' {K : FK.{u} ι} {T : TK.{u} ι} {R : RK.{u} ι} {X : ZFSet.{u}}
    (hX : ∀ s c (vf : Fin (ι.ctors s c).nfields → ZFSet.{u}), (∀ f, vf f ∈ fst (K s c vf f)) →
      ∀ f, vf f ∈ X) {s : Fin ι.nsorts}
    {vis : Fin (ι.nindices s) → ZFSet.{u}} {z : ZFSet.{u}}
    (h : IWT ι K T R s vis z) : z ∈ gbound ι X := by
  induction h with
  | mk s c vf vr hk _ ih =>
    have hx : ∀ f, vf f ∈ X := hX s c vf hk
    choose n hn using fun f => mem_gbound.mp (ih f)
    let m := Finset.univ.sup n
    have hr : ∀ f, vr f ∈ gB ι X m := fun f =>
      gB_mono X (Finset.le_sup (Finset.mem_univ f)) (hn f)
    exact mem_gbound.mpr ⟨m + 1, mem_union.mpr (.inr (gnode_mem_layer s c vf vr hx hr))⟩

/-- **Well-founded codes lie in the bound from the field telescope** (no condition on the field
types). -/
theorem gwt_mem_xofT (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) {s : Fin ι.nsorts}
    {z : ZFSet.{u}} (h : GWT ι (KofB E I ε₁ ls vps) s z) : z ∈ gbound ι (XofT E I ε₁ ls vps) :=
  gwt_mem_bound' (fun s c vf hk f => mem_xofT E I ε₁ ls vps s c vf hk f) h

theorem iwt_mem_xofT (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) {T : TK.{u} ι} {R : RK.{u} ι}
    {s : Fin ι.nsorts} {vis : Fin (ι.nindices s) → ZFSet.{u}} {z : ZFSet.{u}}
    (h : IWT ι (KofB E I ε₁ ls vps) T R s vis z) : z ∈ gbound ι (XofT E I ε₁ ls vps) :=
  iwt_mem_bound' (fun s c vf hk f => mem_xofT E I ε₁ ls vps s c vf hk f) h

end NaturalModel.Can
