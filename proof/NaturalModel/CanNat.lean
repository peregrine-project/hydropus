import NaturalModel.CanEnum
import NaturalModel.CanTele
import NaturalModel.CanIndRX
import Mathlib.Logic.Encodable.Basic

open Metalean.OldSet

/-!
# The glued interpretation of blocks with recursive fields only (`Nat`)

A `NatBlock`: no indices, no ordinary fields, recursive fields of arity `0`, a level never `0`
(`Nat`, unlabeled trees, mutual blocks such as even/odd numbers; enumerations in `Type` are the
case without recursive fields). Values are numerals coding trees: `node c vr` codes the
constructor `c` and the codes of the children `vr`; the carrier of a sort is the set of codes of
well-founded trees of that sort (`WT`); the recursor is the function with graph `RecG` (the minor
premise applied to the children and to the values at the children).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- A block whose constructors have only recursive fields, of arity `0`. -/
structure NatBlock {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop where
  noIdx : ∀ s, ι.nindices s = 0
  noFields : ∀ s c, (ι.ctors s c).nfields = 0
  arity0 : ∀ s c f, (ι.ctors s c).recursiveArity f = 0
  large : ∀ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] ≠ 0

open Classical in
/-- The natural number coded by a numeral. -/
noncomputable def numInv (z : ZFSet.{u}) : Nat :=
  if h : ∃ n, z = SetModel.numeral n then h.choose else 0

theorem numInv_numeral (n : Nat) : numInv (SetModel.numeral.{u} n) = n := by
  have h : ∃ m, (SetModel.numeral n : ZFSet.{u}) = SetModel.numeral m := ⟨n, rfl⟩
  unfold numInv
  rw [dif_pos h]
  exact (SetModel.numeral_injective h.choose_spec).symm

/-- The code of a tree: constructor `c`, children `vr`. -/
noncomputable def node {k : Nat} (c : Nat) (vr : Fin k → ZFSet.{u}) : ZFSet.{u} :=
  SetModel.numeral (Nat.pair c (Encodable.encode (List.ofFn fun f => numInv (vr f))))

theorem node_mem_Lam {k : Nat} (c : Nat) (vr : Fin k → ZFSet.{u}) : node c vr ∈ Lam.{u} :=
  mem_range.mpr ⟨_, rfl⟩

theorem node_inj {k k' : Nat} {c c' : Nat} {vr : Fin k → ZFSet.{u}} {vr' : Fin k' → ZFSet.{u}}
    (h : node c vr = node c' vr') :
    c = c' ∧ (List.ofFn fun f => numInv (vr f)) = List.ofFn fun f => numInv (vr' f) := by
  have h1 := SetModel.numeral_injective h
  have h2 := Nat.pair_eq_pair.mp h1
  exact ⟨h2.1, Encodable.encode_injective h2.2⟩

variable {ι : IndSig}

variable (ι) in
/-- Well-founded trees of a sort. -/
inductive WT : Fin ι.nsorts → ZFSet.{u} → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
      (h : ∀ f, WT ((ι.ctors s c).recursiveTarget f) (vr f)) : WT s (node c.val vr)

theorem WT.numeral {s : Fin ι.nsorts} {z : ZFSet.{u}} (h : WT ι s z) : ∃ n, z = SetModel.numeral n := by
  cases h with
  | mk s c vr _ => exact ⟨_, rfl⟩

/-- Two trees with the same code at a sort have the same constructor and children. -/
theorem node_inj_WT {s : Fin ι.nsorts} {c c' : Fin (ι.nctors s)}
    {vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}} {vr' : Fin (ι.ctors s c').nrecFields → ZFSet.{u}}
    (hw : ∀ f, WT ι ((ι.ctors s c).recursiveTarget f) (vr f))
    (hw' : ∀ f, WT ι ((ι.ctors s c').recursiveTarget f) (vr' f))
    (h : node c.val vr = node c'.val vr') : c = c' ∧ HEq vr vr' := by
  obtain ⟨h1, h2⟩ := node_inj h
  have hc : c = c' := Fin.ext h1
  subst hc
  refine ⟨rfl, heq_of_eq (funext fun f => ?_)⟩
  have e' : numInv (vr f) = numInv (vr' f) :=
    congrFun (List.ofFn_injective h2) f
  obtain ⟨n, hn⟩ := (hw f).numeral
  obtain ⟨n', hn'⟩ := (hw' f).numeral
  rw [hn, hn', numInv_numeral, numInv_numeral] at e'
  rw [hn, hn', e']

/-- The carrier of a sort. -/
noncomputable def wcar (s : Fin ι.nsorts) : ZFSet.{u} := Lam.sep (WT ι s)

theorem mem_wcar {s : Fin ι.nsorts} {z : ZFSet.{u}} : z ∈ wcar s ↔ WT ι s z := by
  unfold wcar
  rw [mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨n, rfl⟩ := h.numeral
  exact mem_range.mpr ⟨n, rfl⟩

theorem wcar_mem (s : Fin ι.nsorts) (k : Nat) : wcar.{u} (ι := ι) s ∈ U_ k :=
  sep_mem_type (Lam_mem_type k)

variable (ι) in
/-- The graph of the recursor. -/
inductive RecG (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) :
    Fin ι.nsorts → ZFSet.{u} → ZFSet.{u} → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
      (hw : ∀ f, WT ι ((ι.ctors s c).recursiveTarget f) (vr f))
      (h : ∀ f, RecG vmins ((ι.ctors s c).recursiveTarget f) (vr f) (rs f)) :
      RecG vmins s (node c.val vr) (Aczel.apps (Aczel.apps (vmins s c) vr) rs)

theorem recG_total (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) {s : Fin ι.nsorts}
    {z : ZFSet.{u}} (h : WT ι s z) : ∃ r, RecG ι vmins s z r := by
  induction h with
  | mk s c vr hw ih =>
    choose rs hrs using ih
    exact ⟨_, .mk s c vr rs hw hrs⟩

theorem recG_inv {vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}} {s : Fin ι.nsorts}
    {z r : ZFSet.{u}} (h : RecG ι vmins s z r) :
    ∃ (c : Fin (ι.nctors s)) (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u}),
      (∀ f, WT ι ((ι.ctors s c).recursiveTarget f) (vr f)) ∧
      (∀ f, RecG ι vmins ((ι.ctors s c).recursiveTarget f) (vr f) (rs f)) ∧
      z = node c.val vr ∧ r = Aczel.apps (Aczel.apps (vmins s c) vr) rs := by
  cases h with
  | mk s c vr rs hw h => exact ⟨c, vr, rs, hw, h, rfl, rfl⟩

theorem recG_unique (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) {s : Fin ι.nsorts}
    {z r r' : ZFSet.{u}} (h : RecG ι vmins s z r) : RecG ι vmins s z r' → r = r' := by
  induction h generalizing r' with
  | mk s c vr rs hw h ih =>
    intro h'
    obtain ⟨c', vr', rs', hw', h'', hz, hr⟩ := recG_inv h'
    obtain ⟨hc, hv⟩ := node_inj_WT hw hw' hz
    subst hc
    cases hv
    subst hr
    have : rs = rs' := funext fun f => ih f (h'' f)
    rw [this]


/-! ### Values through a `∀` over a telescope (value-level analogue of `GArgs`) -/

section ZTele

variable {ζ : Sigs} (E : Env ζ) {ζ₁ : Sigs} (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) {a : Nat}
  (γ : Fin a → ZFSet.{u})

/-- Values of the entries of a telescope at base values `γ`. -/
inductive ZArgs : {k : Nat} → Ctx ζ₁ 0 a (a + k) → (Fin k → ZFSet.{u}) → Prop
  | nil (vs : Fin 0 → ZFSet.{u}) : ZArgs .nil vs
  | snoc {k : Nat} {Δ : Ctx ζ₁ 0 a (a + k)} {A : Expr ζ₁ 0 (a + k)} {vs : Fin k → ZFSet.{u}}
      {x : ZFSet.{u}} :
      ZArgs Δ vs → x ∈ fst (zden (canZ E) ε₁ ![] (Fin.append γ vs) A) →
      ZArgs (Δ.snoc A) (Fin.snoc vs x)

variable {E ε₁ γ}

/-- **Values through a `∀` over a telescope.** -/
theorem z_teleApps {k : Nat} {Δ : Ctx ζ₁ 0 a (a + k)} {vs : Fin k → ZFSet.{u}}
    (hargs : ZArgs E ε₁ γ Δ vs) :
    ∀ (B : Expr ζ₁ 0 (a + k)) (f : ZFSet.{u}),
      f ∈ fst (zden (canZ E) ε₁ ![] γ (Ctx.pi B Δ)) →
      Aczel.apps f vs ∈ fst (zden (canZ E) ε₁ ![] (Fin.append γ vs) B) := by
  induction hargs with
  | nil vs =>
    intro B f hf
    have e1 : (Fin.append γ vs : Fin (a + 0) → ZFSet.{u}) = γ := by
      funext v; exact Fin.append_left γ vs v
    rw [e1, Aczel.apps_of_zero rfl]
    exact hf
  | @snoc k Δ A vs x _ hx ih =>
    intro B f hf
    have h := ih (.forallE A B) f hf
    change Aczel.apps f vs ∈ fst (cpi E _ _) at h
    rw [cpi, fst_mkCodeC] at h
    have h2 := aczel_app_mem_pi' h hx
    rw [append_snoc_val, Aczel.apps_snoc]
    exact h2

variable (E ε₁ γ) in
/-- Values in a telescope of independent types. -/
theorem zargs_ofTypes :
    ∀ {k : Nat} (ts : Fin k → Expr ζ₁ 0 a) (vs : Fin k → ZFSet.{u}),
      (∀ i, vs i ∈ fst (zden (canZ E) ε₁ ![] γ (ts i))) →
      ZArgs E ε₁ γ (Ctx.ofTypes ts) vs
  | 0, _, vs, _ => .nil vs
  | k + 1, ts, vs, hv => by
    have e1 : vs = Fin.snoc (fun i : Fin k => vs i.castSucc) (vs (Fin.last k)) :=
      (Fin.snoc_init_self vs).symm
    have hcode : zden (canZ E) ε₁ ![] (Fin.append γ fun i : Fin k => vs i.castSucc)
        ((ts (Fin.last k)).wkN k) = zden (canZ E) ε₁ ![] γ (ts (Fin.last k)) := by
      rw [zden_wkN']
      congr 1
      funext v
      exact Fin.append_left _ _ v
    rw [e1]
    exact .snoc (zargs_ofTypes (fun i => ts i.castSucc) _ (fun i => hv _))
      (by erw [hcode]; exact hv _)

end ZTele

/-! ### The recursor as a function -/

open Classical in
/-- The value of the recursor at a code: the unique `r` with `RecG s z r` (`∅` off the carrier). -/
noncomputable def recv (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) (s : Fin ι.nsorts)
    (z : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ r, RecG ι vmins s z r then h.choose else ∅

theorem recv_spec (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) {s : Fin ι.nsorts}
    {z : ZFSet.{u}} (h : WT ι s z) : RecG ι vmins s z (recv vmins s z) := by
  have h' := recG_total vmins h
  unfold recv
  rw [dif_pos h']
  exact h'.choose_spec

/-- **The recursor equation** at a constructor code. -/
theorem recv_node (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u}) {s : Fin ι.nsorts}
    (c : Fin (ι.nctors s)) (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (hw : ∀ f, WT ι ((ι.ctors s c).recursiveTarget f) (vr f)) :
    recv vmins s (node c.val vr) =
      Aczel.apps (Aczel.apps (vmins s c) vr) fun f => recv vmins ((ι.ctors s c).recursiveTarget f) (vr f) := by
  have h1 : RecG ι vmins s (node c.val vr) _ :=
    .mk s c vr (fun f => recv vmins ((ι.ctors s c).recursiveTarget f) (vr f)) hw
      (fun f => recv_spec vmins (hw f))
  exact recG_unique vmins (recv_spec vmins (.mk s c vr hw)) h1

/-! ### The glued relation and the atoms -/

variable {ζ : Sigs} (E : Env ζ)

/-- The relation of a sort of a `NatBlock` (the glued relation, with the recursive fields again
related, and without the atoms). -/
inductive NRel (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) :
    Fin ι.nsorts → ZFSet.{u} → CR ζ → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
      (T t : Expr ζ 0 0) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
      (hty : E[.nil] ⊢ t : T)
      (hT : E[.nil] ⊢ T ≡ .ind ηr s ls ps₀ (((E.get ηr).block.ctors s c).targetIndex ls ps₀ fds₀) typ)
      (ht : E[.nil] ⊢ t ≡ .ctor ηr s c ls ps₀ fds₀ rfds₀ : T)
      (hw : ∀ f, WT ι ((ι.ctors s c).recursiveTarget f) (vrec f))
      (hr : ∀ f, NRel ηr ls ((ι.ctors s c).recursiveTarget f) (vrec f)
        (((E.get ηr).block.ctors s c).recursiveFieldExpr ηr ls ps₀ fds₀ f, rfds₀ f)) :
      NRel ηr ls s (node c.val vrec) (T, t)

theorem sat_NRel (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (s : Fin ι.nsorts) :
    SatP.{u} E (fun z r => NRel E ηr ls s z r) := by
  intro x T t h
  cases h with
  | mk s c vrec T t ps₀ fds₀ rfds₀ hty hT ht hw hr =>
    refine ⟨hty, fun T' t' hTT' htt' => ?_⟩
    exact .mk s c vrec T' t' ps₀ fds₀ rfds₀ (TypeEq.conv hTT' htt'.right) (hTT'.symm.trans hT)
      (TypeEq.conv hTT' (htt'.symm.trans ht)) hw hr

/-- The code of a sort of a `NatBlock`. -/
noncomputable def natCode (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (s : Fin ι.nsorts) : ZFSet.{u} :=
  mkCodeC (wcar s) (fun z r => NRel E ηr ls s z r)

/-- **The atoms of a `NatBlock` head** `η` of a prefix, with image `ηr` in `E`. -/
structure CanNatAtoms {ζ₁ : Sigs} (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) (η : Head ζ₁ (.inductive ι))
    (ηr : Head ζ (.inductive ι)) : Prop where
  ind : ∀ s ls vps vis, ε₁ (.ind η s ls vps vis) = natCode E ηr ls s
  ctor : ∀ s c ls vps vfds vrec, ε₁ (.ctor η s c ls vps vfds vrec) = node c.val vrec
  recr : ∀ s ls l vps vms vmins vis vmaj, ε₁ (.recr η s ls l vps vms vmins vis vmaj) = recv vmins s vmaj

section Rules

variable {E} {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive ι)}
  {ηr : Head ζ (.inductive ι)} (A : CanNatAtoms E ε₁ η ηr) (hN : NatBlock (E₁.get η).block)
  (ls : Fin ι.nlevels → Level 0)
include A hN

omit hN in
theorem nat_mem_ind {s : Fin ι.nsorts} {vps vis} {z : ZFSet.{u}} :
    z ∈ fst (ε₁ (.ind η s ls vps vis)) ↔ WT ι s z := by
  rw [A.ind, natCode, fst_mkCodeC, mem_wcar]

theorem nat_mem_recField {n : Nat} (γ : Fin n → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (σ : Subst ζ₁ 0 (ι.nparams + (ι.ctors s c).nfields) n) {z : ZFSet.{u}} :
    z ∈ fst (zden (canZ E) ε₁ ![] γ
      ((((E₁.get η).block.ctors s c).recursive f).instantiatedType η ls ps σ)) ↔
      WT ι ((ι.ctors s c).recursiveTarget f) z := by
  obtain ⟨vis, e⟩ := NaturalModel.Asm.IndB.zden_instantiatedType_arity0 (Z := canZ E) (ε := ε₁)
    (((E₁.get η).block.ctors s c).recursive f) (hN.arity0 s c f) η ls ps σ γ
  rw [e, nat_mem_ind A ls]

/-- **A minor premise applied to the recursive fields and to values of the induction
hypotheses** lies in the motive at the constructor code. -/
theorem nat_minor_app {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {vm : ZFSet.{u}}
    (h : vm ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c)))
    (vr rs : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (hw : ∀ f, WT ι ((ι.ctors s c).recursiveTarget f) (vr f))
    (hrs : ∀ f, rs f ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms ((ι.ctors s c).recursiveTarget f)))
      (vr f))) :
    Aczel.apps (Aczel.apps vm vr) rs ∈
      fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms s)) (node c.val vr)) := by
  rw [caseFnType_eq_pi3] at h
  have h1 := zpi_mem_zero _ (hN.noFields s c) _ δ (fun _ => ∅) h
  have G2 : ZArgs E ε₁ (Fin.append δ fun _ => ∅)
      (((E₁.get η).block.ctors s c).recursiveFieldTele η ls
        (fun i => (ps i).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0)) vr := by
    unfold Ctor.recursiveFieldTele Ctor.recursiveFieldTeleAux
    refine zargs_ofTypes E ε₁ _ _ _ fun f => ?_
    obtain ⟨vis, e⟩ := NaturalModel.Asm.IndB.zden_instantiatedType_arity0 (Z := canZ E) (ε := ε₁)
      (((E₁.get η).block.ctors s c).recursive (f.castLE le_rfl)) (hN.arity0 s c _) η ls
      (fun i => (ps i).wkN (ι.ctors s c).nfields) _ _
    rw [e, nat_mem_ind A ls, Fin.castLE_refl]
    exact hw f
  have h2 := z_teleApps G2 _ _ h1
  have G3 : ZArgs E ε₁ (Fin.append (Fin.append δ fun _ => ∅) vr)
      (((E₁.get η).block.ctors s c).ihTele ls ps ms) rs := by
    unfold Ctor.ihTele
    refine zargs_ofTypes E ε₁ _ _ _ fun f => ?_
    unfold Ctor.ihType Ctor.ihTypeWith
    rw [zden_ihType_arity0 ε₁ ls (hN.noIdx _) _ (hN.arity0 s c f)]
    rw [zden_wkN', zden_wkN']
    have e1 : (fun base : Fin n => Fin.append (Fin.append δ fun _ : Fin (ι.ctors s c).nfields => (∅ : ZFSet.{u})) vr
        ((base.castAdd (ι.ctors s c).nfields).castAdd (ι.ctors s c).nrecFields)) = δ := by
      funext b; simp
    have e2 : zden (canZ E) ε₁ ![] (Fin.append (Fin.append δ fun _ : Fin (ι.ctors s c).nfields => (∅ : ZFSet.{u})) vr)
        ((ι.ctors s c).fieldRecursive f) = vr f := by
      simp [CtorSig.fieldRecursive, zden]
    rw [e1, e2]
    exact hrs f
  have h3 := z_teleApps G3 _ _ h2
  rw [zden_caseTypeX, A.ctor, Aczel.apps_of_zero (hN.noIdx s)] at h3
  exact h3

/-- **The recursor lies in the motive**, by induction on well-founded trees. -/
theorem recv_mem {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n)
    (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    (hmins : ∀ s c, vmins s c ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c)))
    {s : Fin ι.nsorts} {z : ZFSet.{u}} (hz : WT ι s z) :
    recv vmins s z ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms s)) z) := by
  induction hz with
  | mk s c vr hw ih =>
    rw [recv_node vmins c vr hw]
    exact nat_minor_app A hN ls δ ps ms s c (hmins s c) vr _ hw ih

omit A hN in
theorem wt_inv {s : Fin ι.nsorts} {z : ZFSet.{u}} (h : WT ι s z) :
    ∃ (c : Fin (ι.nctors s)) (vr : Fin (ι.ctors s c).nrecFields → ZFSet.{u}),
      (∀ f, WT ι ((ι.ctors s c).recursiveTarget f) (vr f)) ∧ z = node c.val vr := by
  cases h with
  | mk s c vr hw => exact ⟨c, vr, hw, rfl⟩

/-- **The rules of a `NatBlock` in the glued model.** -/
theorem zindValR_nat : ZIndValR (canZ E) ε₁ ![] (E₁.get η).block η ls where
  ind := by
    intro s vps vis _ _
    show ε₁ _ ∈ fst (csort E _)
    rw [A.ind, csort, fst_mkCodeC]
    rcases Nat.eq_zero_or_eq_succ_pred ((E₁.get η).block.level{ls}.eval ![]) with h0 | hk
    · exact absurd h0 (hN.large ls)
    · rw [hk]
      exact mkCodeC_mem E (wcar_mem s _) (sat_NRel E ηr ls s)
  ctor := by
    intro s c vps vfds vrec _ _ hrec
    show ε₁ _ ∈ fst (ε₁ _)
    rw [A.ctor, nat_mem_ind A ls]
    refine .mk s c vrec fun f => ?_
    exact (nat_mem_recField A hN ls _ _ _ _ _ _).mp (hrec f)
  recr := by
    intro s l vps vms vmins vis vmaj _ _ _ hmins _ hmaj
    change vmaj ∈ fst (ε₁ _) at hmaj
    rw [nat_mem_ind A ls] at hmaj
    show ε₁ _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((rm ι s s).apps (ri ι s))) _)
    rw [A.recr, zden_apps', Aczel.apps_of_zero (hN.noIdx s), rj_zden]
    exact recv_mem A hN ls _ _ _ _ (fun s' c => hmins s' c) hmaj
  iota := by
    intro s c l vps vms vmins vfds vrec _ _ _ hmins _ hrec
    have hw : ∀ f, WT ι ((ι.ctors s c).recursiveTarget f) (vrec f) := fun f => by
      exact (nat_mem_recField A hN ls _ _ _ _ _ _).mp (hrec f)
    set V : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u} := fun a b => vmins (mi a b) with hV
    have e3 : (fun a b => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qmn ι s c a b)) = V :=
      funext fun a => funext fun b => qmn_zden _ _ _ _ _ a b
    have e5 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qr ι s c p)) = vrec :=
      funext fun p => qr_zden _ _ _ _ _ p
    have hval : zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        ((E₁.get η).block.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        recv V s (node c.val vrec) := by
      show ε₁ (.recr η s ls l _ _ _ _ (ε₁ (.ctor η s c ls _ _ _))) = _
      rw [A.ctor, A.recr, e3, e5]
    have hpack := fun f => arity0_pack η ls (((E₁.get η).block.ctors s c).recursive f) (hN.arity0 s c f)
    choose IX _ _ hIXc using hpack
    have e6 : (fun f => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        (Inductive.iotaIHs (E₁.get η).block η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c)
          (qr ι s c) f)) = fun f => recv V ((ι.ctors s c).recursiveTarget f) (vrec f) := by
      funext f
      unfold Inductive.iotaIHs
      rw [hIXc]
      show ε₁ (.recr η _ ls l _ _ _ _ _) = _
      rw [A.recr, e3, qr_zden]
    refine ⟨?_, ?_⟩
    · rw [hval, recv_node V c vrec hw]
      unfold Inductive.iotaRhs
      rw [zden_apps', zden_apps', zden_apps', Aczel.apps_of_zero (hN.noFields s c), e5, e6, qmn_zden]
    · rw [hval]
      show _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((qm ι s c s).apps _)) (ε₁ (.ctor η s c ls _ _ _)))
      rw [zden_apps', Aczel.apps_of_zero (hN.noIdx s), A.ctor, e5]
      exact recv_mem A hN ls _ _ _ V (fun s' c' => hmins s' c') (.mk s c vrec hw)
  etaStruct := by
    intro n γ s c ps is maj h _ hmaj
    have hm := hmaj.mem
    change zden (canZ E) ε₁ ![] γ maj ∈ fst (ε₁ _) at hm
    rw [nat_mem_ind A ls] at hm
    obtain ⟨c', vr', -, hc'⟩ := wt_inv hm
    have e : c' = c := h.ctor_unique c'
    subst e
    have hval : zden (canZ E) ε₁ ![] γ (h.rebuildTerm η ls ps maj) = node c'.val vr' := by
      show ε₁ (.ctor η s c' ls _ _ _) = _
      rw [A.ctor]
      congr 1
      funext f
      exact (h.no_recursive.false f).elim
    refine ⟨by rw [hval, hc'], ?_⟩
    rw [hval]
    show _ ∈ fst (ε₁ _)
    rw [nat_mem_ind A ls]
    exact .mk s c' vr' fun f => (h.no_recursive.false f).elim

theorem zindRules_nat : ZIndRules (canZ E) ε₁ ![] (E₁.get η).block η ls :=
  (zindValR_iff_rules _ η ls).mp (zindValR_nat A hN ls)

end Rules

end NaturalModel.Can
