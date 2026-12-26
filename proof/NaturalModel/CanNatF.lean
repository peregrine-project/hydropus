import NaturalModel.CanNat

open Metalean.OldSet

/-!
# The glued interpretation of blocks with first-order ordinary fields

An `FBlock`: no indices, recursive fields of arity `0`, a level never `0`, ordinary fields whose
types are sorts `.ind η' …` of other (earlier) blocks other than `Eq` (monomorphic records, lists
and trees over `Nat`, `Bool`, …). Values are
numerals coding trees with the numerals of the field values (`fnode`); the carrier of a sort is the
set of codes of well-founded trees whose field values lie in the field codes `K`
(given as data, computed from the atoms of the prefix, `KofB`) and are numerals.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- A block with first-order ordinary fields. -/
structure FBlock {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop where
  noIdx : ∀ s, ι.nindices s = 0
  arity0 : ∀ s c f, (ι.ctors s c).recursiveArity f = 0
  large : ∀ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] ≠ 0
  fieldInd : ∀ s c (f : Fin (ι.ctors s c).nfields), ∃ (ι' : IndSig) (η' : Head ζ (.inductive ι'))
    (s' : Fin ι'.nsorts) (ls' : Fin ι'.nlevels → Level ι.nlevels)
    (ps' : Fin ι'.nparams → Expr ζ ι.nlevels (ι.nparams + f.val))
    (is' : Fin (ι'.nindices s') → Expr ζ ι.nlevels (ι.nparams + f.val)),
    ι' ≠ Eq.sig ∧ ((I.ctors s c).ordinary f).type = .ind η' s' ls' ps' is'

variable {ι : IndSig}

/-- Field-code functions. -/
abbrev FK (ι : IndSig) : Type (u + 1) :=
  (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (Fin (ι.ctors s c).nfields → ZFSet.{u}) →
    Fin (ι.ctors s c).nfields → ZFSet.{u}

/-- The code of a tree: constructor `c`, field values `vf`, children `vr`. -/
noncomputable def fnode {k m : Nat} (c : Nat) (vf : Fin k → ZFSet.{u}) (vr : Fin m → ZFSet.{u}) :
    ZFSet.{u} :=
  SetModel.numeral (Nat.pair c (Nat.pair (Encodable.encode (List.ofFn fun f => numInv (vf f)))
    (Encodable.encode (List.ofFn fun f => numInv (vr f)))))

theorem fnode_inj {k m k' m' : Nat} {c c' : Nat} {vf : Fin k → ZFSet.{u}} {vr : Fin m → ZFSet.{u}}
    {vf' : Fin k' → ZFSet.{u}} {vr' : Fin m' → ZFSet.{u}} (h : fnode c vf vr = fnode c' vf' vr') :
    c = c' ∧ (List.ofFn fun f => numInv (vf f)) = (List.ofFn fun f => numInv (vf' f)) ∧
      (List.ofFn fun f => numInv (vr f)) = List.ofFn fun f => numInv (vr' f) := by
  have h1 := SetModel.numeral_injective h
  have h2 := Nat.pair_eq_pair.mp h1
  have h3 := Nat.pair_eq_pair.mp h2.2
  exact ⟨h2.1, Encodable.encode_injective h3.1, Encodable.encode_injective h3.2⟩

theorem fnode_mem_Lam {k m : Nat} (c : Nat) (vf : Fin k → ZFSet.{u}) (vr : Fin m → ZFSet.{u}) :
    fnode c vf vr ∈ Lam.{u} :=
  mem_range.mpr ⟨_, rfl⟩

theorem numInv_inj_Lam {x y : ZFSet.{u}} (hx : x ∈ Lam.{u}) (hy : y ∈ Lam.{u})
    (h : numInv x = numInv y) : x = y := by
  obtain ⟨n, rfl⟩ := mem_range.mp hx
  obtain ⟨m, rfl⟩ := mem_range.mp hy
  rw [numInv_numeral, numInv_numeral] at h
  rw [h]

theorem ofFn_numInv_inj {k : Nat} {v v' : Fin k → ZFSet.{u}} (hl : ∀ f, v f ∈ Lam.{u})
    (hl' : ∀ f, v' f ∈ Lam.{u})
    (h : (List.ofFn fun f => numInv (v f)) = List.ofFn fun f => numInv (v' f)) : v = v' :=
  funext fun f => numInv_inj_Lam (hl f) (hl' f) (congrFun (List.ofFn_injective h) f)

variable (ι) in
/-- Well-founded trees of a sort, with field values in `K`. -/
inductive FWT (K : FK.{u} ι) : Fin ι.nsorts → ZFSet.{u} → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}) (hl : ∀ f, vf f ∈ Lam.{u})
      (hk : ∀ f, vf f ∈ fst (K s c vf f))
      (h : ∀ f, FWT K ((ι.ctors s c).recursiveTarget f) (vr f)) : FWT K s (fnode c.val vf vr)

theorem FWT.lam {K : FK.{u} ι} {s : Fin ι.nsorts} {z : ZFSet.{u}} (h : FWT ι K s z) : z ∈ Lam.{u} := by
  cases h with
  | mk s c vf vr _ _ _ => exact fnode_mem_Lam _ _ _

theorem fwt_inv {K : FK.{u} ι} {s : Fin ι.nsorts} {z : ZFSet.{u}} (h : FWT ι K s z) :
    ∃ (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}),
      (∀ f, vf f ∈ Lam.{u}) ∧ (∀ f, vf f ∈ fst (K s c vf f)) ∧
      (∀ f, FWT ι K ((ι.ctors s c).recursiveTarget f) (vr f)) ∧ z = fnode c.val vf vr := by
  cases h with
  | mk s c vf vr hl hk hw => exact ⟨c, vf, vr, hl, hk, hw, rfl⟩

/-- Two trees with the same code at a sort have the same constructor, fields and children. -/
theorem fnode_inj_FWT {K : FK.{u} ι} {s : Fin ι.nsorts} {c c' : Fin (ι.nctors s)}
    {vf : Fin (ι.ctors s c).nfields → ZFSet.{u}} {vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}}
    {vf' : Fin (ι.ctors s c').nfields → ZFSet.{u}} {vr' : Fin (ι.ctors s c').nrecFields → ZFSet.{u}}
    (hl : ∀ f, vf f ∈ Lam.{u}) (hl' : ∀ f, vf' f ∈ Lam.{u})
    (hw : ∀ f, FWT ι K ((ι.ctors s c).recursiveTarget f) (vr f))
    (hw' : ∀ f, FWT ι K ((ι.ctors s c').recursiveTarget f) (vr' f))
    (h : fnode c.val vf vr = fnode c'.val vf' vr') : c = c' ∧ HEq vf vf' ∧ HEq vr vr' := by
  obtain ⟨h1, h2, h3⟩ := fnode_inj h
  have hc : c = c' := Fin.ext h1
  subst hc
  exact ⟨rfl, heq_of_eq (ofFn_numInv_inj hl hl' h2),
    heq_of_eq (ofFn_numInv_inj (fun f => (hw f).lam) (fun f => (hw' f).lam) h3)⟩

/-- The carrier of a sort. -/
noncomputable def fwcar (K : FK.{u} ι) (s : Fin ι.nsorts) : ZFSet.{u} := Lam.sep (FWT ι K s)

theorem mem_fwcar {K : FK.{u} ι} {s : Fin ι.nsorts} {z : ZFSet.{u}} : z ∈ fwcar K s ↔ FWT ι K s z := by
  unfold fwcar
  rw [mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨h.lam, h⟩⟩

theorem fwcar_mem (K : FK.{u} ι) (s : Fin ι.nsorts) (k : Nat) : fwcar K s ∈ U_ k :=
  sep_mem_type (Lam_mem_type k)

variable (ι) in
/-- The graph of the recursor. -/
inductive FRecG (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) :
    Fin ι.nsorts → ZFSet.{u} → ZFSet.{u} → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u}) (hl : ∀ f, vf f ∈ Lam.{u})
      (hw : ∀ f, FWT ι K ((ι.ctors s c).recursiveTarget f) (vr f))
      (h : ∀ f, FRecG K vmins ((ι.ctors s c).recursiveTarget f) (vr f) (rs f)) :
      FRecG K vmins s (fnode c.val vf vr) (Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vf) vr) rs)

theorem frecG_total (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} {z : ZFSet.{u}} (h : FWT ι K s z) : ∃ r, FRecG ι K vmins s z r := by
  induction h with
  | mk s c vf vr hl _ hw ih =>
    choose rs hrs using ih
    exact ⟨_, .mk s c vf vr rs hl hw hrs⟩

theorem frecG_inv {K : FK.{u} ι} {vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}}
    {s : Fin ι.nsorts} {z r : ZFSet.{u}} (h : FRecG ι K vmins s z r) :
    ∃ (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u}),
      (∀ f, vf f ∈ Lam.{u}) ∧ (∀ f, FWT ι K ((ι.ctors s c).recursiveTarget f) (vr f)) ∧
      (∀ f, FRecG ι K vmins ((ι.ctors s c).recursiveTarget f) (vr f) (rs f)) ∧
      z = fnode c.val vf vr ∧ r = Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vf) vr) rs := by
  cases h with
  | mk s c vf vr rs hl hw h => exact ⟨c, vf, vr, rs, hl, hw, h, rfl, rfl⟩

theorem frecG_unique {K : FK.{u} ι} (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} {z r r' : ZFSet.{u}} (h : FRecG ι K vmins s z r) :
    FRecG ι K vmins s z r' → r = r' := by
  induction h generalizing r' with
  | mk s c vf vr rs hl hw h ih =>
    intro h'
    obtain ⟨c', vf', vr', rs', hl', hw', h'', hz, hr⟩ := frecG_inv h'
    obtain ⟨hc, hf, hv⟩ := fnode_inj_FWT hl hl' hw hw' hz
    subst hc
    cases hf
    cases hv
    subst hr
    have : rs = rs' := funext fun f => ih f (h'' f)
    rw [this]

open Classical in
/-- The value of the recursor at a code. -/
noncomputable def frecv (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    (s : Fin ι.nsorts) (z : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ r, FRecG ι K vmins s z r then h.choose else ∅

theorem frecv_spec (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} {z : ZFSet.{u}} (h : FWT ι K s z) : FRecG ι K vmins s z (frecv K vmins s z) := by
  have h' := frecG_total K vmins h
  unfold frecv
  rw [dif_pos h']
  exact h'.choose_spec

/-- **The recursor equation** at a constructor code. -/
theorem frecv_node (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) (vf : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}) (hl : ∀ f, vf f ∈ Lam.{u})
    (hk : ∀ f, vf f ∈ fst (K s c vf f))
    (hw : ∀ f, FWT ι K ((ι.ctors s c).recursiveTarget f) (vr f)) :
    frecv K vmins s (fnode c.val vf vr) =
      Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vf) vr)
        fun f => frecv K vmins ((ι.ctors s c).recursiveTarget f) (vr f) := by
  have h1 : FRecG ι K vmins s (fnode c.val vf vr) _ :=
    .mk s c vf vr (fun f => frecv K vmins ((ι.ctors s c).recursiveTarget f) (vr f)) hl hw
      (fun f => frecv_spec K vmins (hw f))
  exact frecG_unique vmins (frecv_spec K vmins (.mk s c vf vr hl hk hw)) h1

/-! ### The glued relation and the atoms -/

variable {ζ : Sigs} (E : Env ζ)

/-- The relation of a sort of an `FBlock` with field codes `K` (`GRel` with the recursive fields
related again, without the atoms of the block). -/
inductive FRel (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι) :
    Fin ι.nsorts → ZFSet.{u} → CR ζ → Prop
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
      (hl : ∀ f, vfds f ∈ Lam.{u})
      (hw : ∀ f, FWT ι K ((ι.ctors s c).recursiveTarget f) (vrec f))
      (hr : ∀ f, FRel ηr ls K ((ι.ctors s c).recursiveTarget f) (vrec f)
        (((E.get ηr).block.ctors s c).recursiveFieldExpr ηr ls ps₀ fds₀ f, rfds₀ f)) :
      FRel ηr ls K s (fnode c.val vfds vrec) (T, t)

theorem sat_FRel (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι)
    (s : Fin ι.nsorts) : SatP.{u} E (fun z r => FRel E ηr ls K s z r) := by
  intro x T t h
  cases h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf hl hw hr =>
    refine ⟨hty, fun T' t' hTT' htt' => ?_⟩
    exact .mk s c vfds vrec T' t' ps₀ fds₀ rfds₀ (TypeEq.conv hTT' htt'.right) (hTT'.symm.trans hT)
      (TypeEq.conv hTT' (htt'.symm.trans ht)) hfV hf hl hw hr

/-- The code of a sort of an `FBlock`. -/
noncomputable def fcodeN (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι)
    (s : Fin ι.nsorts) : ZFSet.{u} :=
  mkCodeC (fwcar K s) (fun z r => FRel E ηr ls K s z r)

/-- The field codes of a block `I` of a prefix, at the atoms `ε₁`. -/
noncomputable def KofB {ζ₁ : Sigs} (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) : FK.{u} ι :=
  fun s c vfds f => zden (canZ E) ε₁ ![] (Fin.append vps fun prior : Fin f.val =>
    vfds (prior.castLE f.isLt.le)) ((I.ctors s c).ordinary f).type{ls}

/-- **The atoms of an `FBlock` head** `η` of a prefix `E₁`, with image `ηr` in `E`. -/
structure CanFAtoms {ζ₁ : Sigs} (E₁ : Env ζ₁) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (η : Head ζ₁ (.inductive ι)) (ηr : Head ζ (.inductive ι)) : Prop where
  ind : ∀ s ls vps vis, ε₁ (.ind η s ls vps vis) =
    fcodeN E ηr ls (KofB E (E₁.get η).block ε₁ ls vps) s
  ctor : ∀ s c ls vps vfds vrec, ε₁ (.ctor η s c ls vps vfds vrec) = fnode c.val vfds vrec
  recr : ∀ s ls l vps vms vmins vis vmaj, ε₁ (.recr η s ls l vps vms vmins vis vmaj) =
    frecv (KofB E (E₁.get η).block ε₁ ls vps) vmins s vmaj

/-- **A `λ` over a telescope applied to values of its entries.** -/
theorem z_teleLamApps {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {a k : Nat} {γ : Fin a → ZFSet.{u}}
    {Δ : Ctx ζ₁ 0 a (a + k)} {vs : Fin k → ZFSet.{u}} (hargs : ZArgs E ε₁ γ Δ vs) :
    ∀ b : Expr ζ₁ 0 (a + k), Aczel.apps (zden (canZ E) ε₁ ![] γ (Ctx.lam b Δ)) vs =
      zden (canZ E) ε₁ ![] (Fin.append γ vs) b := by
  induction hargs with
  | nil vs =>
    intro b
    have e1 : (Fin.append γ vs : Fin (a + 0) → ZFSet.{u}) = γ := by
      funext v; exact Fin.append_left γ vs v
    rw [e1, Aczel.apps_of_zero rfl]
    rfl
  | @snoc k Δ A vs x _ hx ih =>
    intro b
    have h := ih (.lam A b)
    show Aczel.apps (zden (canZ E) ε₁ ![] γ (Ctx.lam (.lam A b) Δ)) (Fin.snoc vs x) = _
    rw [Aczel.apps_snoc, h, append_snoc_val]
    exact Aczel.app_lam hx

/-- A `λ` over a telescope of length `0`. -/
theorem zden_lam_zero {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {a k : Nat}
    (Δ : Ctx ζ₁ 0 a (a + k)) (hk : k = 0) (b : Expr ζ₁ 0 (a + k)) (γ : Fin a → ZFSet.{u})
    (vs : Fin k → ZFSet.{u}) :
    zden (canZ E) ε₁ ![] γ (Ctx.lam b Δ) = zden (canZ E) ε₁ ![] (Fin.append γ vs) b := by
  subst hk
  have h := Tele.heq_nil Δ (le_refl _)
  have e0 : Δ = .nil := eq_of_heq h
  subst e0
  have e : (Fin.append γ vs : Fin (a + 0) → ZFSet.{u}) = γ := funext fun v => Fin.append_left γ vs v
  rw [e]
  rfl

section Rules

variable {E} {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive ι)}
  {ηr : Head ζ (.inductive ι)} (A : CanFAtoms E E₁ ε₁ η ηr) (hF : FBlock (E₁.get η).block)
  (ls : Fin ι.nlevels → Level 0)
include A

theorem f_mem_ind {s : Fin ι.nsorts} {vps vis} {z : ZFSet.{u}} :
    z ∈ fst (ε₁ (.ind η s ls vps vis)) ↔ FWT ι (KofB E (E₁.get η).block ε₁ ls vps) s z := by
  rw [A.ind, fcodeN, fst_mkCodeC, mem_fwcar]

include hF

theorem f_mem_recField {n : Nat} (γ : Fin n → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (σ : Subst ζ₁ 0 (ι.nparams + (ι.ctors s c).nfields) n) (vps' : Fin ι.nparams → ZFSet.{u})
    (hps : ∀ p, zden (canZ E) ε₁ ![] γ (ps p) = vps' p) {z : ZFSet.{u}} :
    z ∈ fst (zden (canZ E) ε₁ ![] γ
      ((((E₁.get η).block.ctors s c).recursive f).instantiatedType η ls ps σ)) ↔
      FWT ι (KofB E (E₁.get η).block ε₁ ls vps') ((ι.ctors s c).recursiveTarget f) z := by
  obtain ⟨vis, e⟩ := NaturalModel.Asm.IndB.zden_instantiatedType_arity0 (Z := canZ E) (ε := ε₁)
    (((E₁.get η).block.ctors s c).recursive f) (hF.arity0 s c f) η ls ps σ γ
  rw [e, f_mem_ind A ls]
  have : (fun p => zden (canZ E) ε₁ ![] γ (ps p)) = vps' := funext hps
  rw [this]

omit A hF in
/-- Values of the ordinary fields in the ordinary-field telescope. -/
theorem zargs_ordFTv {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (hv : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls
      (fun p => zden (canZ E) ε₁ ![] δ (ps p)) s c vfds f)) :
    ∀ (k : Nat) (hk : k ≤ (ι.ctors s c).nfields),
      ZArgs E ε₁ δ (((E₁.get η).block.ctors s c).ordinaryFieldTeleAux η ls ps k hk)
        (fun j : Fin k => vfds (j.castLE hk))
  | 0, _ => .nil _
  | k + 1, hk => by
    rw [castLE_snoc hk vfds]
    have hcode : zden (canZ E) ε₁ ![] (Fin.append δ fun j : Fin k => vfds (j.castLE (by omega)))
        ((((E₁.get η).block.ctors s c).ordinary ⟨k, hk⟩).type{ls}.subst (Subst.liftN ps k)) =
        KofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p)) s c vfds ⟨k, hk⟩ := by
      rw [zden_ordEntry]
      unfold KofB
      congr 1
      funext v
      refine Fin.addCases (fun i => ?_) (fun i => ?_) v
      · rw [Fin.append_left, Fin.append_left]
        congr 1
        funext b
        exact Fin.append_left _ _ b
      · rw [Fin.append_right, Fin.append_right, Fin.append_right]
    exact .snoc (zargs_ordFTv δ ps vfds hv k (by omega)) (by erw [hcode]; exact hv _)

/-- **A minor premise applied to the fields, the recursive fields and values of the induction
hypotheses** lies in the motive at the constructor code. -/
theorem f_minor_app {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {vm : ZFSet.{u}}
    (h : vm ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c)))
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (hv : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls
      (fun p => zden (canZ E) ε₁ ![] δ (ps p)) s c vfds f))
    (hw : ∀ f, FWT ι (KofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p)))
      ((ι.ctors s c).recursiveTarget f) (vr f))
    (hrs : ∀ f, rs f ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms ((ι.ctors s c).recursiveTarget f)))
      (vr f))) :
    Aczel.apps (Aczel.apps (Aczel.apps vm vfds) vr) rs ∈
      fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms s)) (fnode c.val vfds vr)) := by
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
    refine (f_mem_recField A hF ls _ s c (f.castLE le_rfl) _ _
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
    rw [zden_ihType_arity0 ε₁ ls (hF.noIdx _) _ (hF.arity0 s c f)]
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
  rw [zden_caseTypeX, A.ctor, Aczel.apps_of_zero (hF.noIdx s)] at h3
  exact h3

/-- **The recursor lies in the motive**, by induction on well-founded trees. -/
theorem frecv_mem {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n)
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) (vps' : Fin ι.nparams → ZFSet.{u})
    (hps : ∀ p, zden (canZ E) ε₁ ![] δ (ps p) = vps' p)
    (hmins : ∀ s c, vmins s c ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c)))
    {s : Fin ι.nsorts} {z : ZFSet.{u}} (hz : FWT ι (KofB E (E₁.get η).block ε₁ ls vps') s z) :
    frecv (KofB E (E₁.get η).block ε₁ ls vps') vmins s z ∈
      fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms s)) z) := by
  have e : (fun p => zden (canZ E) ε₁ ![] δ (ps p)) = vps' := funext hps
  subst e
  induction hz with
  | mk s c vf vr hl hk hw ih =>
    rw [frecv_node _ vmins c vf vr hl hk hw]
    exact f_minor_app A hF ls δ ps ms s c (hmins s c) vf vr _ hk hw ih

omit hF in
/-- **η for structures** of an `FBlock`: the projections of a code are its fields. -/
theorem fEta {n : Nat} {γ : Fin n → ZFSet.{u}} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ps : Fin ι.nparams → Expr ζ₁ 0 n} {is : Fin (ι.nindices s) → Expr ζ₁ 0 n} {maj : Expr ζ₁ 0 n}
    (h : (E₁.get η).block.IsStructure s c)
    (hmaj : ZDefeq (canZ E) ε₁ ![] γ maj maj (.ind η s ls ps is)) :
    ZDefeq (canZ E) ε₁ ![] γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is) := by
  have hm := hmaj.mem
  change zden (canZ E) ε₁ ![] γ maj ∈ fst (ε₁ _) at hm
  have hm' := hm
  rw [f_mem_ind A ls] at hm'
  obtain ⟨c', vf', vr', hl', hk', hw', hc'⟩ := fwt_inv hm'
  have e : c' = c := h.ctor_unique c'
  subst e
  have hnr : (ι.ctors s c').nrecFields = 0 := by
    by_contra hne
    exact h.no_recursive.false ⟨0, Nat.pos_of_ne_zero hne⟩
  have eproj : ∀ f, zden (canZ E) ε₁ ![] γ (h.projTerm η ls ps f maj) = vf' f := by
    intro f
    rw [Inductive.IsStructure.projTerm_eq_recr]
    show ε₁ (.recr η s ls _ _ _ _ _ (zden (canZ E) ε₁ ![] γ maj)) = _
    rw [A.recr, hc', frecv_node _ _ c' vf' vr' hl' hk' hw', Aczel.apps_of_zero hnr,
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

variable (hLam : ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
  ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f), z ∈ Lam.{u})
include hLam

/-- **The rules of an `FBlock` in the glued model**, given that the field codes have numerals as
elements (`hLam`). -/
theorem zindValR_F : ZIndValR (canZ E) ε₁ ![] (E₁.get η).block η ls where
  ind := by
    intro s vps vis _ _
    show ε₁ _ ∈ fst (csort E _)
    rw [A.ind, csort, fst_mkCodeC]
    rcases Nat.eq_zero_or_eq_succ_pred ((E₁.get η).block.level{ls}.eval ![]) with h0 | hk
    · exact absurd h0 (hF.large ls)
    · rw [hk]
      exact mkCodeC_mem E (fwcar_mem _ s _) (sat_FRel E ηr ls _ s)
  ctor := by
    intro s c vps vfds vrec _ hfd hrec
    show ε₁ _ ∈ fst (ε₁ _)
    rw [A.ctor, f_mem_ind A ls]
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
    refine .mk s c vfds vrec (fun f => hLam vps s c vfds f _ (hk f)) hk fun f => ?_
    exact (f_mem_recField A hF ls _ s c f _ _ vps (fun p => by simp)).mp (hrec f)
  recr := by
    intro s l vps vms vmins vis vmaj _ _ _ hmins _ hmaj
    change vmaj ∈ fst (ε₁ _) at hmaj
    rw [f_mem_ind A ls] at hmaj
    have e : (fun p => zden (canZ E) ε₁ ![] (rγ vps vms vmins vis vmaj) (rp ι s p)) = vps :=
      funext fun p => by simp
    rw [e] at hmaj
    show ε₁ _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((rm ι s s).apps (ri ι s))) _)
    rw [A.recr, zden_apps', Aczel.apps_of_zero (hF.noIdx s), rj_zden]
    exact frecv_mem A hF ls _ _ _ _ vps (fun p => by simp) (fun s' c => hmins s' c) hmaj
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
    have hl : ∀ f, vfds f ∈ Lam.{u} := fun f => hLam vps s c vfds f _ (hk f)
    have hw : ∀ f, FWT ι (KofB E (E₁.get η).block ε₁ ls vps) ((ι.ctors s c).recursiveTarget f)
        (vrec f) := fun f =>
      (f_mem_recField A hF ls _ s c f _ _ vps (fun p => qp_zden _ _ _ _ _ p)).mp (hrec f)
    have hval : zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        ((E₁.get η).block.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        frecv (KofB E (E₁.get η).block ε₁ ls vps) V s (fnode c.val vfds vrec) := by
      show ε₁ (.recr η s ls l _ _ _ _ (ε₁ (.ctor η s c ls _ _ _))) = _
      rw [A.ctor, A.recr, e1, e3, e4, e5]
    have hpack := fun f => arity0_pack η ls (((E₁.get η).block.ctors s c).recursive f) (hF.arity0 s c f)
    choose IX _ _ hIXc using hpack
    have e6 : (fun f => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        (Inductive.iotaIHs (E₁.get η).block η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c)
          (qr ι s c) f)) =
        fun f => frecv (KofB E (E₁.get η).block ε₁ ls vps) V ((ι.ctors s c).recursiveTarget f) (vrec f) := by
      funext f
      unfold Inductive.iotaIHs
      rw [hIXc]
      show ε₁ (.recr η _ ls l _ _ _ _ _) = _
      rw [A.recr, e1, e3, qr_zden]
    refine ⟨?_, ?_⟩
    · rw [hval, frecv_node _ V c vfds vrec hl hk hw]
      unfold Inductive.iotaRhs
      rw [zden_apps', zden_apps', zden_apps', e4, e5, e6, qmn_zden]
    · rw [hval]
      show _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((qm ι s c s).apps _)) (ε₁ (.ctor η s c ls _ _ _)))
      rw [zden_apps', Aczel.apps_of_zero (hF.noIdx s), A.ctor, e4, e5]
      exact frecv_mem A hF ls _ _ _ V vps (fun p => qp_zden _ _ _ _ _ p) (fun s' c' => hmins s' c')
        (.mk s c vfds vrec hl hk hw)
  etaStruct := by
    intro n γ s c ps is maj h _ hmaj
    exact fEta A ls h hmaj

theorem zindRules_F : ZIndRules (canZ E) ε₁ ![] (E₁.get η).block η ls :=
  (zindValR_iff_rules _ η ls).mp (zindValR_F A hF ls hLam)

end Rules

end NaturalModel.Can
