import NaturalModel.CanNatP

open Metalean.OldSet

/-!
# The glued interpretation of blocks with polymorphic fields

A `GBlock` (`List α`, `Prod α β`, `Option α`, `Sum α β`, trees over `α`): no indices, recursive
fields of arity `0`, a level never `0`, ordinary fields whose types are parameters (of a sort
below the block's) or sorts of earlier blocks. Values are ZF tuples (`gnode`: the numeral of the
constructor paired with the tuples of fields and children); the carrier of a sort is the set of
codes of well-founded trees in a bound `gbound ι X` built in `ω` layers over the set `X` of
possible field values, an element of `U_ k` when `X` is.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Finite tuples as nested pairs. -/
noncomputable def ztup : {k : Nat} → (Fin k → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ∅
  | k + 1, v => pair (ztup (Fin.init v)) (v (Fin.last k))

theorem ztup_inj : ∀ {k : Nat} {v w : Fin k → ZFSet.{u}}, ztup v = ztup w → v = w
  | 0, _, _, _ => funext fun i => i.elim0
  | k + 1, v, w, h => by
    have h2 := pair_inj.mp h
    have e1 := ztup_inj h2.1
    rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, e1, h2.2]

/-- The set of tuples of length `k` over `X`. -/
noncomputable def ztupSet (X : ZFSet.{u}) : Nat → ZFSet.{u}
  | 0 => {∅}
  | k + 1 => prod (ztupSet X k) X

theorem ztup_mem : ∀ {k : Nat} (v : Fin k → ZFSet.{u}) (X : ZFSet.{u}), (∀ i, v i ∈ X) →
    ztup v ∈ ztupSet X k
  | 0, _, _, _ => mem_singleton.mpr rfl
  | k + 1, v, X, h => pair_mem_prod.mpr ⟨ztup_mem (Fin.init v) X fun i => h _, h _⟩

theorem ztupSet_mem_type {X : ZFSet.{u}} {n : Nat} (hX : X ∈ U_ n) : ∀ k, ztupSet X k ∈ U_ n
  | 0 => singleton_mem_type empty_mem_type
  | k + 1 => prod_mem_type (ztupSet_mem_type hX k) hX

/-- The code of a tree. -/
noncomputable def gnode {k m : Nat} (c : Nat) (vf : Fin k → ZFSet.{u}) (vr : Fin m → ZFSet.{u}) :
    ZFSet.{u} :=
  pair (SetModel.numeral c) (pair (ztup vf) (ztup vr))

theorem gnode_inj {k m k' m' : Nat} {c c' : Nat} {vf : Fin k → ZFSet.{u}} {vr : Fin m → ZFSet.{u}}
    {vf' : Fin k' → ZFSet.{u}} {vr' : Fin m' → ZFSet.{u}} (h : gnode c vf vr = gnode c' vf' vr') :
    c = c' ∧ ztup vf = ztup vf' ∧ ztup vr = ztup vr' := by
  have h1 := pair_inj.mp h
  have h2 := pair_inj.mp h1.2
  exact ⟨SetModel.numeral_injective h1.1, h2.1, h2.2⟩

/-- A block with polymorphic or first-order ordinary fields. -/
structure GBlock {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop where
  noIdx : ∀ s, ι.nindices s = 0
  arity0 : ∀ s c f, (ι.ctors s c).recursiveArity f = 0
  large : ∀ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] ≠ 0
  fieldKind : ∀ s c (f : Fin (ι.ctors s c).nfields),
    (∃ (p : Fin ι.nparams) (lp : Level ι.nlevels),
      ((I.ctors s c).ordinary f).type = .var (Fin.castAdd f.val p) ∧
      I.params.entry (Nat.zero_le p.val) p.isLt = .sort lp ∧
      ∀ ls : Fin ι.nlevels → Level 0, lp{ls}.eval ![] ≤ I.level{ls}.eval ![]) ∨
    (∃ (ι' : IndSig) (η' : Head ζ (.inductive ι')) (s' : Fin ι'.nsorts)
      (ls' : Fin ι'.nlevels → Level ι.nlevels)
      (ps' : Fin ι'.nparams → Expr ζ ι.nlevels (ι.nparams + f.val))
      (is' : Fin (ι'.nindices s') → Expr ζ ι.nlevels (ι.nparams + f.val)),
      ι' ≠ Eq.sig ∧ ((I.ctors s c).ordinary f).type = .ind η' s' ls' ps' is')

variable {ι : IndSig}

theorem countable_sc : Countable (Shrink.{u} (Σ s : Fin ι.nsorts, Fin (ι.nctors s))) :=
  Countable.of_equiv _ (equivShrink _)

variable (ι) in
/-- One layer of trees: constructors with fields in `X` and children in `Y`. -/
noncomputable def glayer (X Y : ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ range fun sc : (Σ s : Fin ι.nsorts, Fin (ι.nctors s)) =>
    image (fun p => pair (SetModel.numeral sc.2.val) p)
      (prod (ztupSet X (ι.ctors sc.1 sc.2).nfields) (ztupSet Y (ι.ctors sc.1 sc.2).nrecFields))

variable (ι) in
/-- The layers. -/
noncomputable def gB (X : ZFSet.{u}) : Nat → ZFSet.{u}
  | 0 => ∅
  | n + 1 => gB X n ∪ glayer ι X (gB X n)

variable (ι) in
/-- The bound of the carriers. -/
noncomputable def gbound (X : ZFSet.{u}) : ZFSet.{u} := ⋃₀ range (gB ι X)

theorem gnode_mem_layer {X Y : ZFSet.{u}} (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vf : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (hf : ∀ f, vf f ∈ X) (hr : ∀ f, vr f ∈ Y) : gnode c.val vf vr ∈ glayer ι X Y := by
  unfold glayer
  rw [mem_sUnion]
  refine ⟨_, mem_range.mpr ⟨⟨s, c⟩, rfl⟩, ?_⟩
  rw [mem_image]
  exact ⟨pair (ztup vf) (ztup vr), pair_mem_prod.mpr ⟨ztup_mem vf X hf, ztup_mem vr Y hr⟩, rfl⟩

theorem gB_mono (X : ZFSet.{u}) {n m : Nat} (h : n ≤ m) : gB ι X n ⊆ gB ι X m := by
  induction m with
  | zero => obtain rfl : n = 0 := by omega
            exact fun _ hz => hz
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le h with h' | rfl
    · exact fun z hz => mem_union.mpr (.inl (ih (by omega) hz))
    · exact fun _ hz => hz

theorem mem_gbound {X z : ZFSet.{u}} : z ∈ gbound ι X ↔ ∃ n, z ∈ gB ι X n := by
  unfold gbound
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨n, rfl⟩ := mem_range.mp hy
    exact ⟨n, hz⟩
  · rintro ⟨n, hz⟩
    exact ⟨_, mem_range.mpr ⟨n, rfl⟩, hz⟩

theorem glayer_mem_type {X Y : ZFSet.{u}} {n : Nat} (hX : X ∈ U_ n) (hY : Y ∈ U_ n) :
    glayer ι X Y ∈ U_ n := by
  unfold glayer
  refine sUnion_mem_type (range_mem_type ?_ fun sc => ?_)
  · have := countable_sc (ι := ι)
    exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (Cardinal.inaccessible_isInaccessible.{u} n).aleph0_lt
  · have hp := prod_mem_type (ztupSet_mem_type hX (ι.ctors sc.1 sc.2).nfields)
      (ztupSet_mem_type hY (ι.ctors sc.1 sc.2).nrecFields)
    exact image_mem_type hp fun p hp' => pair_mem_type (numeral_mem_type n _) (mem_type_of_mem hp hp')

theorem gB_mem_type {X : ZFSet.{u}} {n : Nat} (hX : X ∈ U_ n) : ∀ k, gB ι X k ∈ U_ n
  | 0 => empty_mem_type
  | k + 1 => union_mem_type (gB_mem_type hX k) (glayer_mem_type hX (gB_mem_type hX k))

theorem gbound_mem_type {X : ZFSet.{u}} {n : Nat} (hX : X ∈ U_ n) : gbound ι X ∈ U_ n := by
  unfold gbound
  refine sUnion_mem_type (range_mem_type ?_ fun k => gB_mem_type hX k)
  have : Countable (Shrink.{u} Nat) := Countable.of_equiv _ (equivShrink _)
  exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (Cardinal.inaccessible_isInaccessible.{u} n).aleph0_lt

variable (ι) in
/-- Well-founded trees of a sort, with field values in the field codes `K`. -/
inductive GWT (K : FK.{u} ι) : Fin ι.nsorts → ZFSet.{u} → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
      (hk : ∀ f, vf f ∈ fst (K s c vf f))
      (h : ∀ f, GWT K ((ι.ctors s c).recursiveTarget f) (vr f)) : GWT K s (gnode c.val vf vr)

theorem gwt_mem_bound {K : FK.{u} ι} {X : ZFSet.{u}}
    (hXK : ∀ s c w f, ∀ z ∈ fst (K s c w f), z ∈ X) {s : Fin ι.nsorts} {z : ZFSet.{u}}
    (h : GWT ι K s z) : z ∈ gbound ι X := by
  induction h with
  | mk s c vf vr hk _ ih =>
    have hx : ∀ f, vf f ∈ X := fun f => hXK s c vf f _ (hk f)
    choose n hn using fun f => mem_gbound.mp (ih f)
    let m := Finset.univ.sup n
    have hr : ∀ f, vr f ∈ gB ι X m := fun f =>
      gB_mono X (Finset.le_sup (Finset.mem_univ f)) (hn f)
    exact mem_gbound.mpr ⟨m + 1, mem_union.mpr (.inr (gnode_mem_layer s c vf vr hx hr))⟩

theorem gwt_inv {K : FK.{u} ι} {s : Fin ι.nsorts} {z : ZFSet.{u}}
    (h : GWT ι K s z) :
    ∃ (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}),
      (∀ f, vf f ∈ fst (K s c vf f)) ∧
      (∀ f, GWT ι K ((ι.ctors s c).recursiveTarget f) (vr f)) ∧ z = gnode c.val vf vr := by
  cases h with
  | mk s c vf vr hk hw => exact ⟨c, vf, vr, hk, hw, rfl⟩

theorem gnode_inj' {s : Fin ι.nsorts} {c c' : Fin (ι.nctors s)}
    {vf : Fin (ι.ctors s c).nfields → ZFSet.{u}} {vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}}
    {vf' : Fin (ι.ctors s c').nfields → ZFSet.{u}} {vr' : Fin (ι.ctors s c').nrecFields → ZFSet.{u}}
    (h : gnode c.val vf vr = gnode c'.val vf' vr') : c = c' ∧ HEq vf vf' ∧ HEq vr vr' := by
  obtain ⟨h1, h2, h3⟩ := gnode_inj h
  have hc : c = c' := Fin.ext h1
  subst hc
  exact ⟨rfl, heq_of_eq (ztup_inj h2), heq_of_eq (ztup_inj h3)⟩

/-- The carrier of a sort. -/
noncomputable def gcar (K : FK.{u} ι) (X : ZFSet.{u}) (s : Fin ι.nsorts) : ZFSet.{u} :=
  (gbound ι X).sep (GWT ι K s)

theorem mem_gcar {K : FK.{u} ι} {X : ZFSet.{u}} (hXK : ∀ s c w f, ∀ z ∈ fst (K s c w f), z ∈ X)
    {s : Fin ι.nsorts} {z : ZFSet.{u}} : z ∈ gcar K X s ↔ GWT ι K s z := by
  unfold gcar
  rw [mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨gwt_mem_bound hXK h, h⟩⟩

theorem gcar_mem (K : FK.{u} ι) {X : ZFSet.{u}} (s : Fin ι.nsorts) {n : Nat} (hX : X ∈ U_ n) :
    gcar K X s ∈ U_ n :=
  sep_mem_type (gbound_mem_type hX)

variable (ι) in
/-- The graph of the recursor. -/
inductive GRecG (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) :
    Fin ι.nsorts → ZFSet.{u} → ZFSet.{u} → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
      (hw : ∀ f, GWT ι K ((ι.ctors s c).recursiveTarget f) (vr f))
      (h : ∀ f, GRecG K vmins ((ι.ctors s c).recursiveTarget f) (vr f) (rs f)) :
      GRecG K vmins s (gnode c.val vf vr) (Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vf) vr) rs)

theorem grecG_total (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} {z : ZFSet.{u}} (h : GWT ι K s z) : ∃ r, GRecG ι K vmins s z r := by
  induction h with
  | mk s c vf vr _ hw ih =>
    choose rs hrs using ih
    exact ⟨_, .mk s c vf vr rs hw hrs⟩

theorem grecG_inv {K : FK.{u} ι} {vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}}
    {s : Fin ι.nsorts} {z r : ZFSet.{u}} (h : GRecG ι K vmins s z r) :
    ∃ (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u}),
      (∀ f, GWT ι K ((ι.ctors s c).recursiveTarget f) (vr f)) ∧
      (∀ f, GRecG ι K vmins ((ι.ctors s c).recursiveTarget f) (vr f) (rs f)) ∧
      z = gnode c.val vf vr ∧ r = Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vf) vr) rs := by
  cases h with
  | mk s c vf vr rs hw h => exact ⟨c, vf, vr, rs, hw, h, rfl, rfl⟩

theorem grecG_unique {K : FK.{u} ι} (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} {z r r' : ZFSet.{u}} (h : GRecG ι K vmins s z r) :
    GRecG ι K vmins s z r' → r = r' := by
  induction h generalizing r' with
  | mk s c vf vr rs hw h ih =>
    intro h'
    obtain ⟨c', vf', vr', rs', hw', h'', hz, hr⟩ := grecG_inv h'
    obtain ⟨hc, hf, hv⟩ := gnode_inj' hz
    subst hc
    cases hf
    cases hv
    subst hr
    have : rs = rs' := funext fun f => ih f (h'' f)
    rw [this]

open Classical in
/-- The value of the recursor at a code. -/
noncomputable def grecv (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    (s : Fin ι.nsorts) (z : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ r, GRecG ι K vmins s z r then h.choose else ∅

theorem grecv_spec (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} {z : ZFSet.{u}} (h : GWT ι K s z) : GRecG ι K vmins s z (grecv K vmins s z) := by
  have h' := grecG_total K vmins h
  unfold grecv
  rw [dif_pos h']
  exact h'.choose_spec

/-- **The recursor equation** at a constructor code. -/
theorem grecv_node (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (hk : ∀ f, vf f ∈ fst (K s c vf f))
    (hw : ∀ f, GWT ι K ((ι.ctors s c).recursiveTarget f) (vr f)) :
    grecv K vmins s (gnode c.val vf vr) =
      Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vf) vr)
        fun f => grecv K vmins ((ι.ctors s c).recursiveTarget f) (vr f) := by
  have h1 : GRecG ι K vmins s (gnode c.val vf vr) _ :=
    .mk s c vf vr (fun f => grecv K vmins ((ι.ctors s c).recursiveTarget f) (vr f)) hw
      (fun f => grecv_spec K vmins (hw f))
  exact grecG_unique vmins (grecv_spec K vmins (.mk s c vf vr hk hw)) h1

/-! ### The glued relation and the atoms -/

variable {ζ : Sigs} (E : Env ζ)

/-- The relation of a sort of an `GBlock` with field codes `K` (`GRel` with the recursive fields
related again, without the atoms of the block). -/
inductive GRelG (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι)
    (X : ZFSet.{u}) : Fin ι.nsorts → ZFSet.{u} → CR ζ → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
      (T t : Expr ζ 0 0) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
      (hty : E[.nil] ⊢ t : T)
      (hT : E[.nil] ⊢ T ≡ .ind ηr s ls ps₀ (((E.get ηr).block.ctors s c).targetIndex ls ps₀ fds₀) typ)
      (ht : E[.nil] ⊢ t ≡ .ctor ηr s c ls ps₀ fds₀ rfds₀ : T)
      (hfV : ∀ f, ∃ l, K s c vfds f ∈ VC E l)
      (hf : ∀ f, RelC (K s c vfds f) (vfds f)
        (((E.get ηr).block.ctors s c).ordinaryFieldExpr ls ps₀ fds₀ f, fds₀ f))
      (hw : ∀ f, vrec f ∈ gcar K X ((ι.ctors s c).recursiveTarget f))
      (hS : ∀ f, ∃ l, gcar K X ((ι.ctors s c).recursiveTarget f) ∈ S_ l)
      (hr : ∀ f, GRelG ηr ls K X ((ι.ctors s c).recursiveTarget f) (vrec f)
        (((E.get ηr).block.ctors s c).recursiveFieldExpr ηr ls ps₀ fds₀ f, rfds₀ f)) :
      GRelG ηr ls K X s (gnode c.val vfds vrec) (T, t)

theorem sat_GRelG (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι)
    (X : ZFSet.{u}) (s : Fin ι.nsorts) : SatP.{u} E (fun z r => GRelG E ηr ls K X s z r) := by
  intro x T t h
  cases h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf hw hS hr =>
    refine ⟨hty, fun T' t' hTT' htt' => ?_⟩
    exact .mk s c vfds vrec T' t' ps₀ fds₀ rfds₀ (TypeEq.conv hTT' htt'.right) (hTT'.symm.trans hT)
      (TypeEq.conv hTT' (htt'.symm.trans ht)) hfV hf hw hS hr

/-- The code of a sort of an `GBlock`. -/
noncomputable def gcodeG (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι)
    (X : ZFSet.{u}) (s : Fin ι.nsorts) : ZFSet.{u} :=
  mkCodeC (gcar K X s) (fun z r => GRelG E ηr ls K X s z r)

open Classical in
/-- The possible field values of a block at parameter values `vps`: numerals, and the elements of
the parameters that are field types. -/
noncomputable def XofB {ζ₁ : Sigs} (I : Inductive ζ₁ ι) (vps : Fin ι.nparams → ZFSet.{u}) : ZFSet.{u} :=
  Lam ∪ ⋃₀ range fun p : Fin ι.nparams =>
    if (∃ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      ((I.ctors s c).ordinary f).type = .var (Fin.castAdd f.val p)) then fst (vps p) else ∅

theorem xofB_mem {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive ι)}
    (hG : GBlock (E₁.get η).block) (ls : Fin ι.nlevels → Level 0) {k : Nat}
    (hk : (E₁.get η).block.level{ls}.eval ![] = k.succ) (vps : Fin ι.nparams → ZFSet.{u})
    (vis : Fin (ι.nindices s) → ZFSet.{u})
    (hps : ∀ p, vps p ∈ (canZ E).car (zden (canZ E) ε₁ ![] (Fin.append vps vis)
      ((E₁.get η).block.paramType ls (gvL _ _) p))) :
    XofB (E₁.get η).block vps ∈ U_ k := by
  unfold XofB
  refine union_mem_type (Lam_mem_type k) (sUnion_mem_type (range_mem_type ?_ fun p => ?_))
  · have : Countable (Shrink.{u} (Fin ι.nparams)) := Countable.of_equiv _ (equivShrink _)
    exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (Cardinal.inaccessible_isInaccessible.{u} k).aleph0_lt
  · split_ifs with hp
    · obtain ⟨s', c', f', hty⟩ := hp
      rcases hG.fieldKind s' c' f' with ⟨p', lp, hty', hpp, hle⟩ | ⟨ι', η', s'', ls', ps', is', -, hty'⟩
      · rw [hty] at hty'
        have hpp' : p' = p := by
          have := Expr.var.inj hty'
          exact (Fin.castAdd_inj.mp this).symm
        subst hpp'
        have h := hps p'
        unfold Inductive.paramType at h
        rw [hpp] at h
        change vps p' ∈ fst (csort E _) at h
        rw [csort, fst_mkCodeC] at h
        exact mem_type_of_sort ((hle ls).trans hk.le) (fst_mem_of_mem_VC E h)
      · rw [hty] at hty'
        exact absurd hty' (by simp)
    · exact empty_mem_type

/-- **The atoms of an `GBlock` head** `η` of a prefix `E₁`, with image `ηr` in `E`. -/
structure CanGAtoms {ζ₁ : Sigs} (E₁ : Env ζ₁) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (η : Head ζ₁ (.inductive ι)) (ηr : Head ζ (.inductive ι)) : Prop where
  ind : ∀ s ls vps vis, ε₁ (.ind η s ls vps vis) =
    gcodeG E ηr ls (KofB E (E₁.get η).block ε₁ ls vps) (XofB (E₁.get η).block vps) s
  ctor : ∀ s c ls vps vfds vrec, ε₁ (.ctor η s c ls vps vfds vrec) = gnode c.val vfds vrec
  recr : ∀ s ls l vps vms vmins vis vmaj, ε₁ (.recr η s ls l vps vms vmins vis vmaj) =
    grecv (KofB E (E₁.get η).block ε₁ ls vps) vmins s vmaj

section Rules

variable {E} {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive ι)}
  {ηr : Head ζ (.inductive ι)} (A : CanGAtoms E E₁ ε₁ η ηr) (hG : GBlock (E₁.get η).block)
  (ls : Fin ι.nlevels → Level 0)
  (hXK : ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (w : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
    ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c w f), z ∈ XofB (E₁.get η).block vps)
include A hXK

theorem g_mem_ind {s : Fin ι.nsorts} {vps vis} {z : ZFSet.{u}} :
    z ∈ fst (ε₁ (.ind η s ls vps vis)) ↔ GWT ι (KofB E (E₁.get η).block ε₁ ls vps) s z := by
  rw [A.ind, gcodeG, fst_mkCodeC, mem_gcar (hXK vps)]

include hG

theorem g_mem_recField {n : Nat} (γ : Fin n → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (σ : Subst ζ₁ 0 (ι.nparams + (ι.ctors s c).nfields) n) (vps' : Fin ι.nparams → ZFSet.{u})
    (hps : ∀ p, zden (canZ E) ε₁ ![] γ (ps p) = vps' p) {z : ZFSet.{u}} :
    z ∈ fst (zden (canZ E) ε₁ ![] γ
      ((((E₁.get η).block.ctors s c).recursive f).instantiatedType η ls ps σ)) ↔
      GWT ι (KofB E (E₁.get η).block ε₁ ls vps') ((ι.ctors s c).recursiveTarget f) z := by
  obtain ⟨vis, e⟩ := NaturalModel.Asm.IndB.zden_instantiatedType_arity0 (Z := canZ E) (ε := ε₁)
    (((E₁.get η).block.ctors s c).recursive f) (hG.arity0 s c f) η ls ps σ γ
  rw [e, g_mem_ind A ls hXK]
  have : (fun p => zden (canZ E) ε₁ ![] γ (ps p)) = vps' := funext hps
  rw [this]

/-- **A minor premise applied to the fields, the recursive fields and values of the induction
hypotheses** lies in the motive at the constructor code. -/
theorem g_minor_app {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {vm : ZFSet.{u}}
    (h : vm ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c)))
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (hv : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls
      (fun p => zden (canZ E) ε₁ ![] δ (ps p)) s c vfds f))
    (hw : ∀ f, GWT ι (KofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p)))
      ((ι.ctors s c).recursiveTarget f) (vr f))
    (hrs : ∀ f, rs f ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms ((ι.ctors s c).recursiveTarget f)))
      (vr f))) :
    Aczel.apps (Aczel.apps (Aczel.apps vm vfds) vr) rs ∈
      fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms s)) (gnode c.val vfds vr)) := by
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
    refine (g_mem_recField A hG ls hXK _ s c (f.castLE le_rfl) _ _
      (fun p => zden (canZ E) ε₁ ![] δ (ps p)) (fun p => ?_)).mpr ?_
    · rw [zden_wkN']
      congr 1
      funext b
      exact Fin.append_left _ _ b
    · rw [Fin.castLE_refl]
      exact hw f
  have h2 := z_teleApps G2 _ _ h1
  have G3 : ZArgs E ε₁ (Fin.append (Fin.append δ vfds) vr)
      (((E₁.get η).block.ctors s c).ihTele ls ps ms) rs := by
    unfold Ctor.ihTele
    refine zargs_ofTypes E ε₁ _ _ _ fun f => ?_
    unfold Ctor.ihType Ctor.ihTypeWith
    rw [zden_ihType_arity0 ε₁ ls (hG.noIdx _) _ (hG.arity0 s c f)]
    rw [zden_wkN', zden_wkN']
    have e1 : (fun base : Fin n => Fin.append (Fin.append δ vfds) vr
        ((base.castAdd (ι.ctors s c).nfields).castAdd (ι.ctors s c).nrecFields)) = δ := by
      funext b; simp
    have e2 : zden (canZ E) ε₁ ![] (Fin.append (Fin.append δ vfds) vr)
        ((ι.ctors s c).fieldRecursive f) = vr f := by
      simp [CtorSig.fieldRecursive, zden]
    rw [e1, e2]
    exact hrs f
  have h3 := z_teleApps G3 _ _ h2
  rw [zden_caseTypeX, A.ctor, Aczel.apps_of_zero (hG.noIdx s)] at h3
  exact h3

/-- **The recursor lies in the motive**, by induction on well-founded trees. -/
theorem grecv_mem {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n)
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) (vps' : Fin ι.nparams → ZFSet.{u})
    (hps : ∀ p, zden (canZ E) ε₁ ![] δ (ps p) = vps' p)
    (hmins : ∀ s c, vmins s c ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c)))
    {s : Fin ι.nsorts} {z : ZFSet.{u}} (hz : GWT ι (KofB E (E₁.get η).block ε₁ ls vps') s z) :
    grecv (KofB E (E₁.get η).block ε₁ ls vps') vmins s z ∈
      fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms s)) z) := by
  have e : (fun p => zden (canZ E) ε₁ ![] δ (ps p)) = vps' := funext hps
  subst e
  induction hz with
  | mk s c vf vr hk hw ih =>
    rw [grecv_node _ vmins c vf vr hk hw]
    exact g_minor_app A hG ls hXK δ ps ms s c (hmins s c) vf vr _ hk hw ih

omit hG in
/-- **η for structures** of an `GBlock`: the projections of a code are its fields. -/
theorem gEta {n : Nat} {γ : Fin n → ZFSet.{u}} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ps : Fin ι.nparams → Expr ζ₁ 0 n} {is : Fin (ι.nindices s) → Expr ζ₁ 0 n} {maj : Expr ζ₁ 0 n}
    (h : (E₁.get η).block.IsStructure s c)
    (hmaj : ZDefeq (canZ E) ε₁ ![] γ maj maj (.ind η s ls ps is)) :
    ZDefeq (canZ E) ε₁ ![] γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is) := by
  have hm := hmaj.mem
  change zden (canZ E) ε₁ ![] γ maj ∈ fst (ε₁ _) at hm
  have hm' := hm
  rw [g_mem_ind A ls hXK] at hm'
  obtain ⟨c', vf', vr', hk', hw', hc'⟩ := gwt_inv hm'
  have e : c' = c := h.ctor_unique c'
  subst e
  have hnr : (ι.ctors s c').nrecFields = 0 := by
    by_contra hne
    exact h.no_recursive.false ⟨0, Nat.pos_of_ne_zero hne⟩
  have eproj : ∀ f, zden (canZ E) ε₁ ![] γ (h.projTerm η ls ps f maj) = vf' f := by
    intro f
    rw [Inductive.IsStructure.projTerm_eq_recr]
    show ε₁ (.recr η s ls _ _ _ _ _ (zden (canZ E) ε₁ ![] γ maj)) = _
    rw [A.recr, hc', grecv_node _ _ c' vf' vr' hk' hw', Aczel.apps_of_zero hnr,
      Aczel.apps_of_zero hnr]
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

/-- **The rules of an `GBlock` in the glued model**, given that the field values lie in the
bound (`hXK`). -/
theorem zindValR_G : ZIndValR (canZ E) ε₁ ![] (E₁.get η).block η ls where
  ind := by
    intro s vps vis hps _
    show ε₁ _ ∈ fst (csort E _)
    rw [A.ind, csort, fst_mkCodeC]
    rcases Nat.eq_zero_or_eq_succ_pred ((E₁.get η).block.level{ls}.eval ![]) with h0 | hk
    · exact absurd h0 (hG.large ls)
    · rw [hk]
      exact mkCodeC_mem E (gcar_mem _ s (xofB_mem E hG ls hk vps vis hps)) (sat_GRelG E ηr ls _ _ s)
  ctor := by
    intro s c vps vfds vrec _ hfd hrec
    show ε₁ _ ∈ fst (ε₁ _)
    rw [A.ctor, g_mem_ind A ls hXK]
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
    refine .mk s c vfds vrec hk fun f => ?_
    exact (g_mem_recField A hG ls hXK _ s c f _ _ vps (fun p => by simp)).mp (hrec f)
  recr := by
    intro s l vps vms vmins vis vmaj _ _ _ hmins _ hmaj
    change vmaj ∈ fst (ε₁ _) at hmaj
    rw [g_mem_ind A ls hXK] at hmaj
    have e : (fun p => zden (canZ E) ε₁ ![] (rγ vps vms vmins vis vmaj) (rp ι s p)) = vps :=
      funext fun p => by simp
    rw [e] at hmaj
    show ε₁ _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((rm ι s s).apps (ri ι s))) _)
    rw [A.recr, zden_apps', Aczel.apps_of_zero (hG.noIdx s), rj_zden]
    exact grecv_mem A hG ls hXK _ _ _ _ vps (fun p => by simp) (fun s' c => hmins s' c) hmaj
  iota := by
    intro s c l vps vms vmins vfds vrec _ _ _ hmins hfd hrec
    set V : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u} := fun a b => vmins (mi a b) with hV
    have e1 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qp ι s c p)) = vps :=
      funext fun p => qp_zden _ _ _ _ _ p
    have e3 : (fun a b => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qmn ι s c a b)) = V :=
      funext fun a => funext fun b => qmn_zden _ _ _ _ _ a b
    have e4 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qf ι s c p)) = vfds :=
      funext fun p => qf_zden _ _ _ _ _ p
    have e5 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qr ι s c p)) = vrec :=
      funext fun p => qr_zden _ _ _ _ _ p
    have hk : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f) := fun f => by
      have h := hfd f
      change vfds f ∈ fst _ at h
      rw [zden_subst] at h
      have e2 : (fun v => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
          (Fin.append (qp ι s c) (fun previous : Fin f.val => qf ι s c (previous.castLE f.isLt.le)) v)) =
          Fin.append vps fun prior : Fin f.val => vfds (prior.castLE f.isLt.le) := by
        rw [zden_append]
        congr 1 <;> funext v <;> simp
      rw [e2] at h
      exact h
    have hw : ∀ f, GWT ι (KofB E (E₁.get η).block ε₁ ls vps) ((ι.ctors s c).recursiveTarget f)
        (vrec f) := fun f =>
      (g_mem_recField A hG ls hXK _ s c f _ _ vps (fun p => qp_zden _ _ _ _ _ p)).mp (hrec f)
    have hval : zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        ((E₁.get η).block.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        grecv (KofB E (E₁.get η).block ε₁ ls vps) V s (gnode c.val vfds vrec) := by
      show ε₁ (.recr η s ls l _ _ _ _ (ε₁ (.ctor η s c ls _ _ _))) = _
      rw [A.ctor, A.recr, e1, e3, e4, e5]
    have hpack := fun f => arity0_pack η ls (((E₁.get η).block.ctors s c).recursive f) (hG.arity0 s c f)
    choose IX _ _ hIXc using hpack
    have e6 : (fun f => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        (Inductive.iotaIHs (E₁.get η).block η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c)
          (qr ι s c) f)) =
        fun f => grecv (KofB E (E₁.get η).block ε₁ ls vps) V ((ι.ctors s c).recursiveTarget f) (vrec f) := by
      funext f
      unfold Inductive.iotaIHs
      rw [hIXc]
      show ε₁ (.recr η _ ls l _ _ _ _ _) = _
      rw [A.recr, e1, e3, qr_zden]
    refine ⟨?_, ?_⟩
    · rw [hval, grecv_node _ V c vfds vrec hk hw]
      unfold Inductive.iotaRhs
      rw [zden_apps', zden_apps', zden_apps', e4, e5, e6, qmn_zden]
    · rw [hval]
      show _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((qm ι s c s).apps _)) (ε₁ (.ctor η s c ls _ _ _)))
      rw [zden_apps', Aczel.apps_of_zero (hG.noIdx s), A.ctor, e4, e5]
      exact grecv_mem A hG ls hXK _ _ _ V vps (fun p => qp_zden _ _ _ _ _ p) (fun s' c' => hmins s' c')
        (.mk s c vfds vrec hk hw)
  etaStruct := by
    intro n γ s c ps is maj h _ hmaj
    exact gEta A ls hXK h hmaj

theorem zindRules_G : ZIndRules (canZ E) ε₁ ![] (E₁.get η).block η ls :=
  (zindValR_iff_rules _ η ls).mp (zindValR_G A hG ls hXK)

end Rules

end NaturalModel.Can
