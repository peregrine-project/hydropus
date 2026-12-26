import NaturalModel.CanEnvW

open Metalean.OldSet

/-!
# The glued interpretation of indexed families in `Type`

An `IBlock` is a `GBlock` with indices (`Vector α n`; not `Fin n`, whose field `isLt` is a
sort of the propositional indexed family `Nat.le`). Codes are the ZF tuples of
`CanNatG.lean` (they do not record indices); the carrier of a sort at index values `vis` is the set
of codes of well-founded trees whose target indices, computed from the parameters and the field
values (`TofB`; for the children `RofB`), are `vis`, provided the parameters lie in their types
(`POof`, used for `MotiveLaw`).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- A block with polymorphic or first-order fields and indices. -/
structure IBlock {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop where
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

/-- Target-index functions. -/
abbrev TK (ι : IndSig) : Type (u + 1) :=
  (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (Fin (ι.ctors s c).nfields → ZFSet.{u}) →
    Fin (ι.nindices s) → ZFSet.{u}

/-- Recursive-field index functions. -/
abbrev RK (ι : IndSig) : Type (u + 1) :=
  (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (Fin (ι.ctors s c).nfields → ZFSet.{u}) →
    (f : Fin (ι.ctors s c).nrecFields) → Fin (ι.nindices ((ι.ctors s c).recursiveTarget f)) → ZFSet.{u}

variable (ι) in
/-- Well-founded trees of a sort at index values. -/
inductive IWT (K : FK.{u} ι) (T : TK.{u} ι) (R : RK.{u} ι) :
    (s : Fin ι.nsorts) → (Fin (ι.nindices s) → ZFSet.{u}) → ZFSet.{u} → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
      (hk : ∀ f, vf f ∈ fst (K s c vf f))
      (h : ∀ f, IWT K T R ((ι.ctors s c).recursiveTarget f) (R s c vf f) (vr f)) :
      IWT K T R s (T s c vf) (gnode c.val vf vr)

theorem iwt_mem_bound {K : FK.{u} ι} {T : TK.{u} ι} {R : RK.{u} ι} {X : ZFSet.{u}}
    (hXK : ∀ s c w f, ∀ z ∈ fst (K s c w f), z ∈ X) {s : Fin ι.nsorts}
    {vis : Fin (ι.nindices s) → ZFSet.{u}} {z : ZFSet.{u}}
    (h : IWT ι K T R s vis z) : z ∈ gbound ι X := by
  induction h with
  | mk s c vf vr hk _ ih =>
    have hx : ∀ f, vf f ∈ X := fun f => hXK s c vf f _ (hk f)
    choose n hn using fun f => mem_gbound.mp (ih f)
    let m := Finset.univ.sup n
    have hr : ∀ f, vr f ∈ gB ι X m := fun f =>
      gB_mono X (Finset.le_sup (Finset.mem_univ f)) (hn f)
    exact mem_gbound.mpr ⟨m + 1, mem_union.mpr (.inr (gnode_mem_layer s c vf vr hx hr))⟩

theorem iwt_inv {K : FK.{u} ι} {T : TK.{u} ι} {R : RK.{u} ι} {s : Fin ι.nsorts}
    {vis : Fin (ι.nindices s) → ZFSet.{u}} {z : ZFSet.{u}} (h : IWT ι K T R s vis z) :
    ∃ (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}),
      (∀ f, vf f ∈ fst (K s c vf f)) ∧
      (∀ f, IWT ι K T R ((ι.ctors s c).recursiveTarget f) (R s c vf f) (vr f)) ∧
      vis = T s c vf ∧ z = gnode c.val vf vr := by
  cases h with
  | mk s c vf vr hk hw => exact ⟨c, vf, vr, hk, hw, rfl, rfl⟩

/-- The carrier of a sort at index values. -/
noncomputable def icar (K : FK.{u} ι) (T : TK.{u} ι) (R : RK.{u} ι) (X : ZFSet.{u}) (PO : Prop)
    (s : Fin ι.nsorts) (vis : Fin (ι.nindices s) → ZFSet.{u}) : ZFSet.{u} :=
  (gbound ι X).sep fun z => PO ∧ IWT ι K T R s vis z

theorem mem_icar {K : FK.{u} ι} {T : TK.{u} ι} {R : RK.{u} ι} {X : ZFSet.{u}} {PO : Prop}
    (hXK : ∀ s c w f, ∀ z ∈ fst (K s c w f), z ∈ X) {s : Fin ι.nsorts}
    {vis : Fin (ι.nindices s) → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ icar K T R X PO s vis ↔ PO ∧ IWT ι K T R s vis z := by
  unfold icar
  rw [mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨iwt_mem_bound hXK h.2, h⟩⟩

theorem icar_mem (K : FK.{u} ι) (T : TK.{u} ι) (R : RK.{u} ι) {X : ZFSet.{u}} (PO : Prop)
    (s : Fin ι.nsorts) (vis : Fin (ι.nindices s) → ZFSet.{u}) {n : Nat} (hX : X ∈ U_ n) :
    icar K T R X PO s vis ∈ U_ n :=
  sep_mem_type (gbound_mem_type hX)

variable (ι) in
/-- The graph of the recursor. -/
inductive IRecG (K : FK.{u} ι) (T : TK.{u} ι) (R : RK.{u} ι)
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) :
    (s : Fin ι.nsorts) → (Fin (ι.nindices s) → ZFSet.{u}) → ZFSet.{u} → ZFSet.{u} → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
      (hw : ∀ f, IWT ι K T R ((ι.ctors s c).recursiveTarget f) (R s c vf f) (vr f))
      (h : ∀ f, IRecG K T R vmins ((ι.ctors s c).recursiveTarget f) (R s c vf f) (vr f) (rs f)) :
      IRecG K T R vmins s (T s c vf) (gnode c.val vf vr)
        (Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vf) vr) rs)

theorem irecG_total (K : FK.{u} ι) (T : TK.{u} ι) (R : RK.{u} ι)
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) {s : Fin ι.nsorts}
    {vis : Fin (ι.nindices s) → ZFSet.{u}} {z : ZFSet.{u}} (h : IWT ι K T R s vis z) :
    ∃ r, IRecG ι K T R vmins s vis z r := by
  induction h with
  | mk s c vf vr _ hw ih =>
    choose rs hrs using ih
    exact ⟨_, .mk s c vf vr rs hw hrs⟩

theorem irecG_inv {K : FK.{u} ι} {T : TK.{u} ι} {R : RK.{u} ι}
    {vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}} {s : Fin ι.nsorts}
    {vis : Fin (ι.nindices s) → ZFSet.{u}} {z r : ZFSet.{u}} (h : IRecG ι K T R vmins s vis z r) :
    ∃ (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u}),
      (∀ f, IRecG ι K T R vmins ((ι.ctors s c).recursiveTarget f) (R s c vf f) (vr f) (rs f)) ∧
      z = gnode c.val vf vr ∧ r = Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vf) vr) rs := by
  cases h with
  | mk s c vf vr rs _ h => exact ⟨c, vf, vr, rs, h, rfl, rfl⟩

theorem irecG_unique {K : FK.{u} ι} {T : TK.{u} ι} {R : RK.{u} ι}
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) {s : Fin ι.nsorts}
    {vis : Fin (ι.nindices s) → ZFSet.{u}} {z r : ZFSet.{u}} (h : IRecG ι K T R vmins s vis z r) :
    ∀ {vis' : Fin (ι.nindices s) → ZFSet.{u}} {r' : ZFSet.{u}},
      IRecG ι K T R vmins s vis' z r' → r = r' := by
  induction h with
  | mk s c vf vr rs hw h ih =>
    intro vis' r' h'
    obtain ⟨c', vf', vr', rs', h'', hz, hr⟩ := irecG_inv h'
    obtain ⟨hc, hf, hv⟩ := gnode_inj' hz
    subst hc
    cases hf
    cases hv
    subst hr
    have : rs = rs' := funext fun f => ih f (h'' f)
    rw [this]

open Classical in
/-- The value of the recursor at a code. -/
noncomputable def irecv (K : FK.{u} ι) (T : TK.{u} ι) (R : RK.{u} ι)
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) (s : Fin ι.nsorts)
    (vis : Fin (ι.nindices s) → ZFSet.{u}) (z : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ r, IRecG ι K T R vmins s vis z r then h.choose else ∅

theorem irecv_spec (K : FK.{u} ι) (T : TK.{u} ι) (R : RK.{u} ι)
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) {s : Fin ι.nsorts}
    {vis : Fin (ι.nindices s) → ZFSet.{u}} {z : ZFSet.{u}} (h : IWT ι K T R s vis z) :
    IRecG ι K T R vmins s vis z (irecv K T R vmins s vis z) := by
  have h' := irecG_total K T R vmins h
  unfold irecv
  rw [dif_pos h']
  exact h'.choose_spec

/-- **The recursor equation** at a constructor code. -/
theorem irecv_node (K : FK.{u} ι) (T : TK.{u} ι) (R : RK.{u} ι)
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}) (hk : ∀ f, vf f ∈ fst (K s c vf f))
    (hw : ∀ f, IWT ι K T R ((ι.ctors s c).recursiveTarget f) (R s c vf f) (vr f)) :
    irecv K T R vmins s (T s c vf) (gnode c.val vf vr) =
      Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vf) vr)
        fun f => irecv K T R vmins ((ι.ctors s c).recursiveTarget f) (R s c vf f) (vr f) := by
  have h1 : IRecG ι K T R vmins s (T s c vf) (gnode c.val vf vr) _ :=
    .mk s c vf vr (fun f => irecv K T R vmins ((ι.ctors s c).recursiveTarget f) (R s c vf f) (vr f)) hw
      (fun f => irecv_spec K T R vmins (hw f))
  exact irecG_unique vmins (irecv_spec K T R vmins (.mk s c vf vr hk hw)) h1

theorem irecv_node' (K : FK.{u} ι) (T : TK.{u} ι) (R : RK.{u} ι)
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}) (hk : ∀ f, vf f ∈ fst (K s c vf f))
    (hw : ∀ f, IWT ι K T R ((ι.ctors s c).recursiveTarget f) (R s c vf f) (vr f))
    (vis : Fin (ι.nindices s) → ZFSet.{u}) (hv : vis = T s c vf) :
    irecv K T R vmins s vis (gnode c.val vf vr) =
      Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vf) vr)
        fun f => irecv K T R vmins ((ι.ctors s c).recursiveTarget f) (R s c vf f) (vr f) := by
  subst hv
  exact irecv_node K T R vmins c vf vr hk hw

/-! ### The relation and the atoms -/

variable {ζ : Sigs} (E : Env ζ)

/-- The relation of a sort of an `IBlock`. -/
inductive IRel (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι)
    (T : TK.{u} ι) (R : RK.{u} ι) (X : ZFSet.{u}) (PO : Prop) :
    Fin ι.nsorts → ZFSet.{u} → CR ζ → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
      (T₀ t : Expr ζ 0 0) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
      (hty : E[.nil] ⊢ t : T₀)
      (hT : E[.nil] ⊢ T₀ ≡ .ind ηr s ls ps₀ (((E.get ηr).block.ctors s c).targetIndex ls ps₀ fds₀) typ)
      (ht : E[.nil] ⊢ t ≡ .ctor ηr s c ls ps₀ fds₀ rfds₀ : T₀)
      (hfV : ∀ f, ∃ l, K s c vfds f ∈ VC E l)
      (hf : ∀ f, RelC (K s c vfds f) (vfds f)
        (((E.get ηr).block.ctors s c).ordinaryFieldExpr ls ps₀ fds₀ f, fds₀ f))
      (hw : ∀ f, vrec f ∈ icar K T R X PO ((ι.ctors s c).recursiveTarget f) (R s c vfds f))
      (hS : ∀ f, ∃ l, icar K T R X PO ((ι.ctors s c).recursiveTarget f) (R s c vfds f) ∈ S_ l)
      (hr : ∀ f, IRel ηr ls K T R X PO ((ι.ctors s c).recursiveTarget f) (vrec f)
        (((E.get ηr).block.ctors s c).recursiveFieldExpr ηr ls ps₀ fds₀ f, rfds₀ f)) :
      IRel ηr ls K T R X PO s (gnode c.val vfds vrec) (T₀, t)

theorem sat_IRel (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι)
    (T : TK.{u} ι) (R : RK.{u} ι) (X : ZFSet.{u}) (PO : Prop) (s : Fin ι.nsorts) :
    SatP.{u} E (fun z r => IRel E ηr ls K T R X PO s z r) := by
  intro x T₀ t h
  cases h with
  | mk s c vfds vrec T₀ t ps₀ fds₀ rfds₀ hty hT ht hfV hf hw hS hr =>
    refine ⟨hty, fun T' t' hTT' htt' => ?_⟩
    exact .mk s c vfds vrec T' t' ps₀ fds₀ rfds₀ (TypeEq.conv hTT' htt'.right) (hTT'.symm.trans hT)
      (TypeEq.conv hTT' (htt'.symm.trans ht)) hfV hf hw hS hr

/-- The code of a sort of an `IBlock` at index values. -/
noncomputable def icode (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι)
    (T : TK.{u} ι) (R : RK.{u} ι) (X : ZFSet.{u}) (PO : Prop) (s : Fin ι.nsorts)
    (vis : Fin (ι.nindices s) → ZFSet.{u}) : ZFSet.{u} :=
  mkCodeC (icar K T R X PO s vis) (fun z r => IRel E ηr ls K T R X PO s z r)

/-- The target-index values of a block of a prefix. -/
noncomputable def TofB {ζ₁ : Sigs} (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) : TK.{u} ι :=
  fun s c vf i => zden (canZ E) ε₁ ![] (Fin.append vps vf) (((I.ctors s c).targetIndices i){ls})

/-- The index values of the recursive fields of a block of a prefix. -/
noncomputable def RofB {ζ₁ : Sigs} (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) : RK.{u} ι :=
  fun s c vf f i => zden (canZ E) ε₁ ![]
    (Fin.append (Fin.append vps vf) fun _ : Fin ((ι.ctors s c).recursiveArity f) => (∅ : ZFSet.{u}))
    ((((I.ctors s c).recursive f).indices i){ls})

/-- The parameters lie in their types. -/
def POof {ζ₁ : Sigs} (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) : Prop :=
  ∀ p : Fin ι.nparams, vps p ∈ fst (zden (canZ E) ε₁ ![]
    (fun j : Fin p.val => vps (j.castLE (by omega))) ((I.params.entry (Nat.zero_le p.val) p.isLt){ls}))

/-- **The atoms of an `IBlock` head** `η` of a prefix `E₁`, with image `ηr` in `E`. -/
structure CanIAtoms {ζ₁ : Sigs} (E₁ : Env ζ₁) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (η : Head ζ₁ (.inductive ι)) (ηr : Head ζ (.inductive ι)) : Prop where
  ind : ∀ s ls vps vis, ε₁ (.ind η s ls vps vis) =
    icode E ηr ls (KofB E (E₁.get η).block ε₁ ls vps) (TofB E (E₁.get η).block ε₁ ls vps)
      (RofB E (E₁.get η).block ε₁ ls vps) (XofB (E₁.get η).block vps)
      (POof E (E₁.get η).block ε₁ ls vps) s vis
  ctor : ∀ s c ls vps vfds vrec, ε₁ (.ctor η s c ls vps vfds vrec) = gnode c.val vfds vrec
  recr : ∀ s ls l vps vms vmins vis vmaj, ε₁ (.recr η s ls l vps vms vmins vis vmaj) =
    irecv (KofB E (E₁.get η).block ε₁ ls vps) (TofB E (E₁.get η).block ε₁ ls vps)
      (RofB E (E₁.get η).block ε₁ ls vps) vmins s vis vmaj

/-! ### The rules -/

omit E in
/-- **The instantiated type of a recursive field of arity `0`** denotes the atom of the target sort
at the index values of the field. -/
theorem zden_instantiatedType_idx {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {Z : ZModel.{u}}
    {nf arity : Nat} {t : Fin ι.nsorts}
    (fd : RecField ζ₁ ι nf arity t) (h : arity = 0) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) {n : Nat} (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (σ : Subst ζ₁ 0 (ι.nparams + nf) n) (γ : Fin n → ZFSet.{u}) :
    zden Z ε₁ ![] γ (fd.instantiatedType η ls ps σ) =
      ε₁ (.ind η t ls (fun p => zden Z ε₁ ![] γ (ps p)) fun i =>
        zden Z ε₁ ![] (Fin.append (fun v => zden Z ε₁ ![] γ (σ v)) fun _ : Fin arity => (∅ : ZFSet.{u}))
          ((fd.indices i){ls})) := by
  subst h
  show ε₁ (.ind η t ls (fun p => zden Z ε₁ ![] γ ((ps p).wkN 0))
    (fun i => zden Z ε₁ ![] γ ((fd.indices i){ls}.subst (σ.liftN 0)))) = _
  congr 2
  funext i
  rw [zden_subst]
  congr 1
  funext v
  show zden Z ε₁ ![] γ (σ v) =
    Fin.append (fun v => zden Z ε₁ ![] γ (σ v)) (fun _ : Fin 0 => (∅ : ZFSet.{u})) (Fin.castAdd 0 v)
  rw [Fin.append_left]

omit E in
/-- **The induction hypothesis of a recursive field of arity `0`** denotes the motive at the index
values of the field and the field. -/
theorem zden_ihType_idx {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {Z : ZModel.{u}}
    {nf arity : Nat} {t : Fin ι.nsorts}
    (fd : RecField ζ₁ ι nf arity t) (h : arity = 0) (ls : Fin ι.nlevels → Level 0) {n : Nat}
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n) (σ : Subst ζ₁ 0 (ι.nparams + nf) n) (r : Expr ζ₁ 0 n)
    (γ : Fin n → ZFSet.{u}) :
    zden Z ε₁ ![] γ (fd.ihType ls ms σ r) =
      Aczel.app (Aczel.apps (zden Z ε₁ ![] γ (ms t)) fun i =>
        zden Z ε₁ ![] (Fin.append (fun v => zden Z ε₁ ![] γ (σ v)) fun _ : Fin arity => (∅ : ZFSet.{u}))
          ((fd.indices i){ls})) (zden Z ε₁ ![] γ r) := by
  subst h
  show Aczel.app (zden Z ε₁ ![] γ (((ms t).wkN 0).apps fun i =>
    (fd.indices i){ls}.subst (σ.liftN 0))) (zden Z ε₁ ![] γ r) = _
  rw [zden_apps']
  congr 2
  funext i
  rw [zden_subst]
  congr 1
  funext v
  show zden Z ε₁ ![] γ (σ v) =
    Fin.append (fun v => zden Z ε₁ ![] γ (σ v)) (fun _ : Fin 0 => (∅ : ZFSet.{u})) (Fin.castAdd 0 v)
  rw [Fin.append_left]

omit E in
/-- **The ι-hypothesis of a recursive field of arity `0`** denotes the recursor atom at the index
values of the field. -/
theorem zden_iotaIH_idx {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {Z : ZModel.{u}}
    {nf arity : Nat} {t : Fin ι.nsorts}
    (fd : RecField ζ₁ ι nf arity t) (h : arity = 0) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) (l : Level 0) {n : Nat} (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₁ 0 n)
    (σ : Subst ζ₁ 0 (ι.nparams + nf) n) (r : Expr ζ₁ 0 n) (γ : Fin n → ZFSet.{u}) :
    zden Z ε₁ ![] γ (fd.iotaIH η ls l ps ms mins σ r) =
      ε₁ (.recr η t ls l (fun p => zden Z ε₁ ![] γ (ps p)) (fun s => zden Z ε₁ ![] γ (ms s))
        (fun s c => zden Z ε₁ ![] γ (mins s c))
        (fun i => zden Z ε₁ ![] (Fin.append (fun v => zden Z ε₁ ![] γ (σ v))
          fun _ : Fin arity => (∅ : ZFSet.{u})) ((fd.indices i){ls})) (zden Z ε₁ ![] γ r)) := by
  subst h
  show ε₁ (.recr η t ls l (fun p => zden Z ε₁ ![] γ ((ps p).wkN 0))
    (fun s => zden Z ε₁ ![] γ ((ms s).wkN 0)) (fun s c => zden Z ε₁ ![] γ ((mins s c).wkN 0))
    (fun i => zden Z ε₁ ![] γ ((fd.indices i){ls}.subst (σ.liftN 0))) (zden Z ε₁ ![] γ r)) = _
  congr 2
  funext i
  rw [zden_subst]
  congr 1
  funext v
  show zden Z ε₁ ![] γ (σ v) =
    Fin.append (fun v => zden Z ε₁ ![] γ (σ v)) (fun _ : Fin 0 => (∅ : ZFSet.{u})) (Fin.castAdd 0 v)
  rw [Fin.append_left]

/-- Parameters in their types give `POof`. -/
theorem poof_of {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level 0) {n : Nat} (γ : Fin n → ZFSet.{u})
    (ps : Fin ι.nparams → Expr ζ₁ 0 n) (vps : Fin ι.nparams → ZFSet.{u})
    (hps' : ∀ p, zden (canZ E) ε₁ ![] γ (ps p) = vps p)
    (h : ∀ p, vps p ∈ fst (zden (canZ E) ε₁ ![] γ (I.paramType ls ps p))) :
    POof E I ε₁ ls vps := by
  intro p
  have hp := h p
  unfold Inductive.paramType at hp
  rw [zden_subst] at hp
  have e : (fun j : Fin p.val => zden (canZ E) ε₁ ![] γ (ps (j.castLE (by omega)))) =
      fun j => vps (j.castLE (by omega)) := funext fun j => hps' _
  rw [e] at hp
  exact hp

theorem xofB_memI {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive ι)}
    (hI : IBlock (E₁.get η).block) (ls : Fin ι.nlevels → Level 0) {k : Nat}
    (hk : (E₁.get η).block.level{ls}.eval ![] = k.succ) (vps : Fin ι.nparams → ZFSet.{u})
    {s : Fin ι.nsorts} (vis : Fin (ι.nindices s) → ZFSet.{u})
    (hps : ∀ p, vps p ∈ (canZ E).car (zden (canZ E) ε₁ ![] (Fin.append vps vis)
      ((E₁.get η).block.paramType ls (gvL _ _) p))) :
    XofB (E₁.get η).block vps ∈ U_ k := by
  unfold XofB
  refine union_mem_type (Lam_mem_type k) (sUnion_mem_type (range_mem_type ?_ fun p => ?_))
  · have : Countable (Shrink.{u} (Fin ι.nparams)) := Countable.of_equiv _ (equivShrink _)
    exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (Cardinal.inaccessible_isInaccessible.{u} k).aleph0_lt
  · split_ifs with hp
    · obtain ⟨s', c', f', hty⟩ := hp
      rcases hI.fieldKind s' c' f' with ⟨p', lp, hty', hpp, hle⟩ | ⟨ι', η', s'', ls', ps', is', -, hty'⟩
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

section RulesI

variable {E} {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive ι)}
  {ηr : Head ζ (.inductive ι)} (A : CanIAtoms E E₁ ε₁ η ηr) (hI : IBlock (E₁.get η).block)
  (ls : Fin ι.nlevels → Level 0)
  (hXK : ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (w : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
    ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c w f), z ∈ XofB (E₁.get η).block vps)
include A hXK

theorem i_mem_ind {s : Fin ι.nsorts} {vps vis} {z : ZFSet.{u}} :
    z ∈ fst (ε₁ (.ind η s ls vps vis)) ↔ POof E (E₁.get η).block ε₁ ls vps ∧
      IWT ι (KofB E (E₁.get η).block ε₁ ls vps) (TofB E (E₁.get η).block ε₁ ls vps)
        (RofB E (E₁.get η).block ε₁ ls vps) s vis z := by
  rw [A.ind, icode, fst_mkCodeC, mem_icar (hXK vps)]

include hI

theorem i_mem_recField {n : Nat} (γ : Fin n → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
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
  rw [zden_instantiatedType_idx _ (hI.arity0 s c f), i_mem_ind A ls hXK, hσ]
  have : (fun p => zden (canZ E) ε₁ ![] γ (ps p)) = vps' := funext hps
  rw [this]
  rfl

/-- **A minor premise applied to the fields, the recursive fields and values of the induction
hypotheses** lies in the motive at the target index values and the constructor code. -/
theorem i_minor_app {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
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
    refine (i_mem_recField A hI ls hXK _ s c (f.castLE le_rfl) _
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
theorem irecv_mem {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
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
    exact i_minor_app A hI ls hXK δ ps ms s c (hmins s c) vf vr _ hPO hk hw ih

omit hI in
/-- **η for structures** of an `IBlock`: the projections of a code are its fields. -/
theorem iEta {n : Nat} {γ : Fin n → ZFSet.{u}} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ps : Fin ι.nparams → Expr ζ₁ 0 n} {is : Fin (ι.nindices s) → Expr ζ₁ 0 n} {maj : Expr ζ₁ 0 n}
    (h : (E₁.get η).block.IsStructure s c)
    (hmaj : ZDefeq (canZ E) ε₁ ![] γ maj maj (.ind η s ls ps is)) :
    ZDefeq (canZ E) ε₁ ![] γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is) := by
  have hm := hmaj.mem
  change zden (canZ E) ε₁ ![] γ maj ∈ fst (ε₁ _) at hm
  have hm' := hm
  rw [i_mem_ind A ls hXK] at hm'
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

/-- **The rules of an `IBlock` in the glued model**, given that the field values lie in the
bound (`hXK`). -/
theorem zindValR_I : ZIndValR (canZ E) ε₁ ![] (E₁.get η).block η ls where
  ind := by
    intro s vps vis hps _
    show ε₁ _ ∈ fst (csort E _)
    rw [A.ind, csort, fst_mkCodeC]
    rcases Nat.eq_zero_or_eq_succ_pred ((E₁.get η).block.level{ls}.eval ![]) with h0 | hk
    · exact absurd h0 (hI.large ls)
    · rw [hk]
      exact mkCodeC_mem E (icar_mem _ _ _ _ s vis (xofB_memI E hI ls hk vps vis hps))
        (sat_IRel E ηr ls _ _ _ _ _ s)
  ctor := by
    intro s c vps vfds vrec hps hfd hrec
    show ε₁ _ ∈ fst (ε₁ _)
    rw [A.ctor, i_mem_ind A ls hXK]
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
    exact ((i_mem_recField A hI ls hXK _ s c f _ vps vfds _ (fun p => by simp) eσ).mp (hrec f)).2
  recr := by
    intro s l vps vms vmins vis vmaj _ _ _ hmins _ hmaj
    change vmaj ∈ fst (ε₁ _) at hmaj
    rw [i_mem_ind A ls hXK] at hmaj
    have e : (fun p => zden (canZ E) ε₁ ![] (rγ vps vms vmins vis vmaj) (rp ι s p)) = vps :=
      funext fun p => by simp
    have ei : (fun i => zden (canZ E) ε₁ ![] (rγ vps vms vmins vis vmaj) (ri ι s i)) = vis :=
      funext fun i => by simp
    rw [e, ei] at hmaj
    show ε₁ _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((rm ι s s).apps (ri ι s))) _)
    rw [A.recr, zden_apps', ei, rj_zden]
    exact irecv_mem A hI ls hXK _ _ _ _ vps (fun p => by simp) hmaj.1 (fun s' c => hmins s' c) hmaj.2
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
        congr 1 <;> funext v <;> simp
      rw [e2] at h
      exact h
    have hw : ∀ f, IWT ι (KofB E (E₁.get η).block ε₁ ls vps) (TofB E (E₁.get η).block ε₁ ls vps)
        (RofB E (E₁.get η).block ε₁ ls vps) ((ι.ctors s c).recursiveTarget f)
        (RofB E (E₁.get η).block ε₁ ls vps s c vfds f) (vrec f) := fun f =>
      ((i_mem_recField A hI ls hXK _ s c f _ vps vfds _ (fun p => qp_zden _ _ _ _ _ p) eσ).mp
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
      exact irecv_mem A hI ls hXK _ _ _ V vps (fun p => qp_zden _ _ _ _ _ p) hPO
        (fun s' c' => hmins s' c') (.mk s c vfds vrec hk hw)
  etaStruct := by
    intro n γ s c ps is maj h _ hmaj
    exact iEta A ls hXK h hmaj

theorem zindRules_I : ZIndRules (canZ E) ε₁ ![] (E₁.get η).block η ls :=
  (zindValR_iff_rules _ η ls).mp (zindValR_I A hI ls hXK)

end RulesI

/-! ### Fibres and the motive law -/

/-- Index values lie in the index telescope at the parameters. -/
def IOof {ζ₁ : Sigs} (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts)
    (vis : Fin (ι.nindices s) → ZFSet.{u}) : Prop :=
  ZArgs E ε₁ vps (I.indexTele ls s fun q => .var q) vis

section Final

variable {E} {ε : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive ι)}
  (A : CanIAtoms E E ε η η) (ls : Fin ι.nlevels → Level 0)
  (hXK : ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (w : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
    ∀ z ∈ fst (KofB E (E.get η).block ε ls vps s c w f), z ∈ XofB (E.get η).block vps)
include A hXK

/-- **Fibre separation** for an `IBlock`: from the injectivity of the tuple codes. -/
theorem glueFib_I : GlueFib E ε ι η ls := by
  intro s c vps vfds vrec vis h
  rw [A.ctor, i_mem_ind A ls hXK] at h
  obtain ⟨c', vf', vr', -, -, hvis, hz⟩ := iwt_inv h.2
  obtain ⟨hc, hf, -⟩ := gnode_inj' hz
  subst hc
  cases hf
  exact hvis

/-- **The motive law** for an `IBlock`, given that the target index values of the constructors
lie in the index telescope (`hIO`, soundness of `CtorWF.targetIndices`). -/
theorem motiveLaw_I
    (hIO : ∀ vps (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u}),
      POof E (E.get η).block ε ls vps → (∀ f, vf f ∈ fst (KofB E (E.get η).block ε ls vps s c vf f)) →
      IOof E (E.get η).block ε ls vps s (TofB E (E.get η).block ε ls vps s c vf)) :
    MotiveLaw E ε ι η ls := by
  intro l t vps vm vis z h hz
  have hz0 := hz
  rw [i_mem_ind A ls hXK] at hz0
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

omit hXK in
theorem rfcode_I (hI : IBlock (E.get η).block)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nrecFields) :
    rfcode E ε η ls s c vps vfds f =
      icode E η ls (KofB E (E.get η).block ε ls vps) (TofB E (E.get η).block ε ls vps)
        (RofB E (E.get η).block ε ls vps) (XofB (E.get η).block vps)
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

omit hXK in
theorem irel_grel (hI : IBlock (E.get η).block) (vps : Fin ι.nparams → ZFSet.{u})
    {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : IRel E η ls (KofB E (E.get η).block ε ls vps) (TofB E (E.get η).block ε ls vps)
      (RofB E (E.get η).block ε ls vps) (XofB (E.get η).block vps)
      (POof E (E.get η).block ε ls vps) s z r) :
    GRel E ε η ls vps s z r := by
  induction h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf hw hS _ ih =>
    rw [← A.ctor s c ls vps vfds vrec]
    refine .mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf (fun f => ?_) ih
    rw [rfcode_I A ls hI s c vps vfds f]
    obtain ⟨l, hl⟩ := hS f
    refine ⟨?_, l, mkCodeC_mem E hl (sat_IRel E η ls _ _ _ _ _ _)⟩
    rw [icode, fst_mkCodeC]
    exact hw f

omit hXK in
theorem grel_irel (hI : IBlock (E.get η).block) (vps : Fin ι.nparams → ZFSet.{u})
    {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ} (h : GRel E ε η ls vps s z r) :
    IRel E η ls (KofB E (E.get η).block ε ls vps) (TofB E (E.get η).block ε ls vps)
      (RofB E (E.get η).block ε ls vps) (XofB (E.get η).block vps)
      (POof E (E.get η).block ε ls vps) s z r := by
  induction h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf hrV _ ih =>
    rw [A.ctor]
    refine .mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf (fun f => ?_) (fun f => ?_) ih
    · have h := (hrV f).1
      rwa [rfcode_I A ls hI s c vps vfds f, icode, fst_mkCodeC] at h
    · obtain ⟨l, hl⟩ := (hrV f).2
      have h := fst_mem_of_mem_VC E hl
      rw [rfcode_I A ls hI s c vps vfds f, icode, fst_mkCodeC] at h
      exact ⟨l, h⟩

end Final

/-- **The sorts of an `IBlock` denote glued codes**: `IRel` is `GRel`. -/
theorem glueAtoms_I {ε : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive ι)}
    (A : CanIAtoms E E ε η η) (hI : IBlock (E.get η).block) : GlueAtoms E ε ι η := by
  intro ls s vps vis
  rw [A.ind]
  unfold gcode icode
  rw [fst_mkCodeC]
  exact mkCodeC_congr fun z _ r => ⟨irel_grel A ls hI vps, grel_irel A ls hI vps⟩

/-! ### Soundness of the target indices -/

omit E in
theorem castLE_last_init {k : Nat} (vs : Fin (k + 1) → ZFSet.{u}) :
    (fun j : Fin (Fin.last k).val => vs (j.castLE (by simp))) = Fin.init vs := by
  funext j
  rfl

/-- **Arguments of a telescope substituted by variables** from memberships of its projections. -/
theorem zargs_substN_var {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {a : Nat} (γ : Fin a → ZFSet.{u}) :
    ∀ (k : Nat) (Δ : Ctx ζ₁ 0 a (a + k)) (vs : Fin k → ZFSet.{u}),
      (∀ i : Fin k, vs i ∈ fst (zden (canZ E) ε₁ ![]
        (Fin.append γ fun j : Fin i.val => vs (j.castLE i.isLt.le)) (Δ.proj i))) →
      ZArgs E ε₁ γ (Δ.substN (fun q => .var q) k) vs
  | 0, _, vs, _ => .nil vs
  | k + 1, .snoc Δ' t, vs, h => by
    have e : vs = Fin.snoc (Fin.init vs) (vs (Fin.last k)) := (Fin.snoc_init_self vs).symm
    rw [e]
    refine .snoc (zargs_substN_var γ k Δ' (Fin.init vs) fun i => ?_) ?_
    · have hi := h i.castSucc
      have ep : (Ctx.snoc Δ' t).proj i.castSucc = Δ'.proj i := by
        rw [Ctx.proj_eq_entry, Ctx.proj_eq_entry]
        exact Ctx.entry_snoc_of_lt _ _ _ _ (by simp)
      rw [ep] at hi
      exact hi
    · have hl := h (Fin.last k)
      have ep : (Ctx.snoc Δ' t).proj (Fin.last k) = t := by
        rw [Ctx.proj_eq_entry]
        exact Ctx.entry_snoc_self _ _ _ _
      rw [ep] at hl
      show vs (Fin.last k) ∈ fst (zden (canZ E) ε₁ ![] (Fin.append γ (Fin.init vs))
        (t.subst (Subst.liftN Subst.id k)))
      rw [Subst.liftN_id, Expr.subst_id]
      exact hl

/-- **The target index values lie in the index telescope**, under the rules of an environment in
which the block is well formed (soundness of `CtorWF.targetIndices`). -/
theorem ioof_of_wf {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {E₁ : Env ζ₁} {I : Inductive ζ₁ ι}
    (hrule : ZRules (canZ E) E₁ ε₁ ![]) (hE : EnvWF E₁) (hI : InductiveWF E₁ I)
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (hPO : POof E I ε₁ ls vps) (hk : ∀ f, vf f ∈ fst (KofB E I ε₁ ls vps s c vf f)) :
    IOof E I ε₁ ls vps s (TofB E I ε₁ ls vps s c vf) := by
  have hctx := czctx_ordinaryTele (E := E) (ε₁ := ε₁) (I := I) (ls := ls) hPO hk
  unfold IOof Inductive.indexTele
  refine zargs_substN_var E vps _ _ _ fun i => ?_
  have ht := Defeq.instLevel ls ((hI.ctors s c).targetIndices i)
  simp only [Inductive.indexType_instL] at ht
  have hz := (zsoundness (canZ E) hrule hE ht _ hctx).mem
  simp only [Level.inst_param_tuple] at hz
  unfold Inductive.indexType at hz
  rw [zden_subst] at hz
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, ← Ctx.proj_eq_entry]
  change _ ∈ fst (zden _ _ _ _ _) at hz
  change zden (canZ E) ε₁ ![] (Fin.append vps vf) (((I.ctors s c).targetIndices i){ls}) ∈ _
  convert hz using 3
  funext v
  refine Fin.addCases (fun p => ?_) (fun j => ?_) v
  · rw [Fin.append_left, Fin.append_left]
    show vps p = Fin.append vps vf _
    rw [show (⟨p.val, by omega⟩ : Fin (ι.nparams + (ι.ctors s c).nfields)) = Fin.castAdd _ p
      from Fin.ext rfl, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]
    rfl

end NaturalModel.Can
