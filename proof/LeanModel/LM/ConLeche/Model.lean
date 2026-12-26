import LM.Interface
import LM.ConLeche.Closure
import ConLeche.SetModel.Ops
import ConLeche.SetTheory.Derive.LfpFam
import ConLeche.SetTheory.Derive.Sigma
import ConLeche.SetTheory.Derive.Quot

/-!
# con-leche's set model as an `LM.LeanModel`

For any `SetTheory V` instance of con-leche (`ConLeche/SetTheory/Core.lean`: ZF⁻ and an ω-chain of
Grothendieck universes), `conlecheModel V` is a model of the structural interface
`LM.LeanModel`. Its codes and formers are con-leche's:

* codes of level `ℓ` are the members of con-leche's universe `univ ℓ` (`Sort ℓ`: the truth values
  at `0`, the types of the Grothendieck universe `tg ℓ` above), decoded to their members;
* `univ ℓ` is con-leche's `univ ℓ`; `Π` is con-leche's two-regime function space `piV`, with
  application `app` and abstraction `lamV` (`β`: `app` of a `lamV` at a member of the domain is the body; `η`: `lamV_eta`);
* `Ω` is con-leche's truth values: a code of level `0` is determined by whether the proof point
  `pt` is a member (`prop_ext`); `pt` and con-leche's encodings of types stay inside the model.

The universe chain is the parameter: `Small k X` says that `X` is in bijection with the members of
a member of con-leche's Grothendieck universe `tg (k + 1)` (`SmallAt`). Level `k + 1` of the
interface is con-leche's `Sort (k + 1)`, so the choice of `Small` aligns the levels, for
any `SetTheory` instance. Its closure under
subobjects, `Σ`, `Π`, `1` and `ℕ` is the universe's closure under separation, `sigmaPairs`, `piSet`
and `ω` (`closure`); closure under indexed W-types follows (`LM.CL.Closure.iw`). A small type has
a code of level `k + 1`: the image of its set under `y ↦ (∅, y)`, a strict set (`encode`).

`Σ` is con-leche's `sigmaSet` (pairs `kpair`), quotients con-leche's `quotSet` (tagged equivalence
classes; the truth value of inhabitation at level `0`), truncation and equality the truth values
of `Nonempty` and `=` (`truthVal`), and W-types the fibres of con-leche's least fixed point
`lfpFamIn` of the polynomial functor on families of sets, whose members are tagged pairs of a
shape and a graph (`sup_val`). Finite enumerations are the codes of `Fin n` (through the chain).
-/

namespace LM.CL

open _root_.ConLeche _root_.ConLeche.SetTheory _root_.ConLeche.SetModel
open Metalean.StructSemantics (IW)
open scoped Classical

universe u

variable (V : Type u) [_root_.ConLeche.SetTheory V]

/-- The members of a set, as a type. -/
abbrev Elt (s : V) : Type u := {y : V // y ∈ˢ s}

/-- `X` is in bijection with the members of a member of the Grothendieck universe `tg n`. -/
def SmallAt (n : Nat) (X : Type u) : Prop := ∃ s : V, s ∈ˢ (tg n : V) ∧ Nonempty (Elt V s ≃ X)

variable {V}

section Closure

variable {n : Nat} (hn : n ≠ 0)
include hn

theorem smallAt_ofInjective {X Y : Type u} (f : X → Y) (hf : Function.Injective f)
    (h : SmallAt V n Y) : SmallAt V n X := by
  obtain ⟨s, hs, ⟨e⟩⟩ := h
  refine ⟨sep s fun y => ∃ x, (e.symm (f x)).1 = y, (tg_isTGUniverse hn).sep_mem hs, ⟨?_⟩⟩
  refine (Equiv.ofBijective (fun x : X => (⟨(e.symm (f x)).1,
    mem_sep.mpr ⟨(e.symm (f x)).2, x, rfl⟩⟩ : Elt V _)) ⟨?_, ?_⟩).symm
  · intro x x' h
    simp only [Subtype.mk.injEq] at h
    exact hf (e.symm.injective (Subtype.ext h))
  · rintro ⟨y, hy⟩
    obtain ⟨-, x, rfl⟩ := mem_sep.mp hy
    exact ⟨x, rfl⟩

/-- The fibre over a member of `s`, junk (`∅`) off `s`. -/
noncomputable def fibOf {s : V} {X : Type u} (e : Elt V s ≃ X) (t : X → V) (y : V) : V :=
  if h : y ∈ˢ s then t (e ⟨y, h⟩) else empty

omit hn in
theorem fibOf_symm {s : V} {X : Type u} (e : Elt V s ≃ X) (t : X → V) (x : X) :
    fibOf e t (e.symm x).1 = t x := by
  unfold fibOf
  rw [dite_eq_left (e.symm x).2]
  simp

omit hn in
theorem fibOf_mem {s : V} {X : Type u} (e : Elt V s ≃ X) (t : X → V) {y : V} (hy : y ∈ˢ s) :
    fibOf e t y = t (e ⟨y, hy⟩) := by
  unfold fibOf; rw [dite_eq_left hy]

theorem smallAt_sigma {X : Type u} {Y : X → Type u} (hX : SmallAt V n X)
    (hY : ∀ x, SmallAt V n (Y x)) : SmallAt V n (Σ x, Y x) := by
  obtain ⟨s, hs, ⟨e⟩⟩ := hX
  choose t ht et using hY
  have ex : ∀ x, Elt V (t x) ≃ Y x := fun x => Classical.choice (et x)
  refine ⟨sigmaPairs s (fibOf e t), (tg_isTGUniverse hn).sigmaPairs_mem hs fun y hy => by
    rw [fibOf_mem e t hy]; exact ht _, ⟨?_⟩⟩
  refine (Equiv.ofBijective (fun p : Σ x, Y x => (⟨kpair (e.symm p.1).1 ((ex p.1).symm p.2).1,
    mem_sigmaPairs.mpr ⟨_, (e.symm p.1).2, _, by rw [fibOf_symm]; exact ((ex p.1).symm p.2).2,
      rfl⟩⟩ : Elt V _)) ⟨?_, ?_⟩).symm
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h' := kpair_inj (congrArg Subtype.val h)
    have hx : x = x' := e.symm.injective (Subtype.ext h'.1)
    subst hx
    have hy : y = y' := (ex x).symm.injective (Subtype.ext h'.2)
    subst hy
    rfl
  · rintro ⟨p, hp⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sigmaPairs.mp hp
    rw [fibOf_mem e t ha] at hb
    refine ⟨⟨e ⟨a, ha⟩, ex _ ⟨b, hb⟩⟩, Subtype.ext ?_⟩
    dsimp only
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem smallAt_pi {X : Type u} {Y : X → Type u} (hX : SmallAt V n X)
    (hY : ∀ x, SmallAt V n (Y x)) : SmallAt V n (∀ x, Y x) := by
  obtain ⟨s, hs, ⟨e⟩⟩ := hX
  choose t ht et using hY
  have ex : ∀ x, Elt V (t x) ≃ Y x := fun x => Classical.choice (et x)
  refine ⟨piSet s (fibOf e t), (tg_isTGUniverse hn).piSet_mem hs fun y hy => by
    rw [fibOf_mem e t hy]; exact ht _, ⟨?_⟩⟩
  let G : (∀ x, Y x) → V → V := fun g y =>
    if h : y ∈ˢ s then ((ex (e ⟨y, h⟩)).symm (g (e ⟨y, h⟩))).1 else empty
  have hG : ∀ g y (h : y ∈ˢ s), G g y = ((ex (e ⟨y, h⟩)).symm (g (e ⟨y, h⟩))).1 :=
    fun g y h => dite_eq_left h
  refine (Equiv.ofBijective (fun g => (⟨graph (G g) s, graph_mem_piSet fun y hy => by
    rw [hG g y hy, fibOf_mem e t hy]; exact ((ex _).symm _).2⟩ : Elt V _)) ⟨?_, ?_⟩).symm
  · intro g g' h
    have key : ∀ y : Elt V s, g (e y) = g' (e y) := by
      rintro ⟨y, hy⟩
      have h1 := congrArg (fun f => app f y) (Subtype.ext_iff.mp h)
      simp only [app_graph hy, hG _ _ hy] at h1
      exact (ex _).symm.injective (Subtype.ext h1)
    funext x
    have := key (e.symm x)
    rwa [Equiv.apply_symm_apply] at this
  · rintro ⟨f, hf⟩
    have hmem : ∀ x, app f (e.symm x).1 ∈ˢ t x := fun x => by
      have := app_mem_of_mem_piSet hf (e.symm x).2
      rwa [fibOf_symm] at this
    refine ⟨fun x => ex x ⟨_, hmem x⟩, Subtype.ext ?_⟩
    show graph _ s = f
    refine Eq.trans (graph_congr fun y hy => ?_) (eq_graph_app_of_mem_piSet hf)
    simp only [hG _ _ hy, Equiv.symm_apply_apply]

omit hn in
theorem smallAt_punit : SmallAt V n PUnit :=
  ⟨unitSet, unitSet_mem_tg n, ⟨(Equiv.ofBijective
    (fun _ : PUnit.{u + 1} => (⟨pt, pt_mem_unitSet⟩ : Elt V unitSet))
    ⟨fun _ _ _ => rfl, fun ⟨_, hy⟩ => ⟨PUnit.unit,
      Subtype.ext (mem_unitSet_iff.mp hy).symm⟩⟩).symm⟩⟩

theorem smallAt_nat : SmallAt V n (ULift Nat) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨omega, omega_mem_tg_succ m, ⟨(Equiv.ofBijective (fun k : ULift Nat =>
    (⟨vnat k.down, vnat_mem_omega _⟩ : Elt V omega)) ⟨?_, ?_⟩).symm⟩⟩
  · rintro ⟨k⟩ ⟨l⟩ h
    exact congrArg ULift.up (vnat_inj (congrArg Subtype.val h))
  · rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hy
    exact ⟨⟨k⟩, rfl⟩

/-- **The closure properties of the universe `tg n`** (`n ≠ 0`). -/
theorem closure : Closure (SmallAt V n) where
  ofInjective := smallAt_ofInjective hn
  sigma := smallAt_sigma hn
  pi := smallAt_pi hn
  punit := smallAt_punit
  nat := smallAt_nat hn

/-- The code of a set of `tg n`: its image under `y ↦ (∅, y)`, a strict set, hence a type. -/
noncomputable def encode (s : V) : V := image (fun y => kpair empty y) s

theorem encode_mem_univ {s : V} (hs : s ∈ˢ (tg n : V)) : encode s ∈ˢ (univ n : V) := by
  have hU := tg_isTGUniverse (V := V) hn
  refine mem_univ_of_tg_strict (hU.image_mem hs fun y hy =>
    hU.kpair_mem hs (empty_mem_tg n) (hU.transitive hs hy)) ?_
  refine strict_of_kpairs fun z hz => ?_
  obtain ⟨y, -, rfl⟩ := mem_image.mp hz
  exact ⟨_, _, rfl⟩

omit hn in
/-- The members of `encode s` are those of `s`. -/
noncomputable def encodeEquiv (s : V) : Elt V (encode s) ≃ Elt V s :=
  (Equiv.ofBijective (fun y : Elt V s => (⟨kpair empty y.1, mem_image.mpr ⟨y.1, y.2, rfl⟩⟩ :
    Elt V (encode s))) ⟨fun y y' h => Subtype.ext (kpair_inj (congrArg Subtype.val h)).2,
      by rintro ⟨z, hz⟩; obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; exact ⟨⟨y, hy⟩, rfl⟩⟩).symm

end Closure

/-! ## The model -/

/-- Codes of level `ℓ`: the members of con-leche's `Sort ℓ`. -/
abbrev U (ℓ : Nat) : Type u := {A : V // A ∈ˢ (univ ℓ : V)}

/-- Decoding: the members. -/
abbrev El {ℓ : Nat} (A : U (V := V) ℓ) : Type u := Elt V A.1

/-- The fibre of a family of codes, junk off the domain. -/
noncomputable def piFib {ℓ ℓ' : Nat} (A : U (V := V) ℓ) (B : El A → U (V := V) ℓ') (y : V) : V :=
  if h : y ∈ˢ A.1 then (B ⟨y, h⟩).1 else empty

theorem piFib_mem {ℓ ℓ' : Nat} (A : U (V := V) ℓ) (B : El A → U (V := V) ℓ') {y : V}
    (h : y ∈ˢ A.1) : piFib A B y = (B ⟨y, h⟩).1 := dite_eq_left h

/-- `Π`: con-leche's `piV`. -/
noncomputable def pi {ℓ ℓ' : Nat} (A : U (V := V) ℓ) (B : El A → U (V := V) ℓ') :
    U (V := V) (Nat.imax ℓ ℓ') :=
  ⟨piV A.1 (piFib A B), by
    have := piV_mem_univ (V := V) (u := ℓ) (v := ℓ') A.2 (B := piFib A B) fun y hy => by
      rw [piFib_mem A B hy]; exact (B _).2
    unfold Nat.imax; exact this⟩

/-- `Π` decodes to dependent functions: application and abstraction (`β`, `η`). -/
noncomputable def piEquiv {ℓ ℓ' : Nat} (A : U (V := V) ℓ) (B : El A → U (V := V) ℓ') :
    El (pi A B) ≃ ∀ x, El (B x) where
  toFun f x := ⟨app f.1 x.1, by
    have := app_mem_piV f.2 x.2; rwa [piFib_mem A B x.2] at this⟩
  invFun g := ⟨lamV A.1 fun y => if h : y ∈ˢ A.1 then (g ⟨y, h⟩).1 else empty,
    lamV_mem (fun y hy => by rw [dite_eq_left hy, piFib_mem A B hy]; exact (g _).2)
      (fun y hy => by rw [piFib_mem A B hy]; exact IsTy_of_mem_univ (B _).2)⟩
  left_inv f := by
    apply Subtype.ext
    show lamV _ _ = f.1
    rw [lamV_congr (F' := fun y => app f.1 y) fun y hy => by rw [dite_eq_left hy]]
    exact lamV_eta f.2 fun y hy => by rw [piFib_mem A B hy]; exact IsTy_of_mem_univ (B _).2
  right_inv g := by
    funext x
    apply Subtype.ext
    show app (lamV _ _) x.1 = (g x).1
    rw [app_lamV x.2, dite_eq_left x.2]

/-- The truth value of a proposition, as a code of level `0`. -/
noncomputable def propCode (p : Prop) : U (V := V) 0 := ⟨truthVal p, truthVal_mem_univ_all p 0⟩

theorem nonempty_propCode (p : Prop) : Nonempty (El (propCode (V := V) p)) ↔ p :=
  ⟨fun ⟨y⟩ => of_mem_truthVal y.2, fun h => ⟨⟨pt, pt_mem_truthVal h⟩⟩⟩

theorem prop_subsingleton (p : U (V := V) 0) : Subsingleton (El p) :=
  ⟨fun a b => Subtype.ext ((mem_univ_zero p.2 a.2).trans (mem_univ_zero p.2 b.2).symm)⟩

/-- `Ω`: a code of level `0` is its truth value, `pt ∈ p`. -/
noncomputable def omegaEquiv : U (V := V) 0 ≃ ULift.{u} Prop where
  toFun p := ⟨(pt : V) ∈ˢ p.1⟩
  invFun q := propCode q.down
  left_inv p := Subtype.ext (prop_ext (truthVal_mem_univ_all _ 0) p.2
    (fun h => of_mem_truthVal h) (fun h => pt_mem_truthVal h))
  right_inv q := by
    cases q with
    | up q => exact congrArg ULift.up (propext ⟨of_mem_truthVal, pt_mem_truthVal⟩)

theorem omega_spec (p : U (V := V) 0) : Nonempty (El p) ↔ ((omegaEquiv p).down : Prop) :=
  ⟨fun ⟨y⟩ => by
    have h := mem_univ_zero p.2 y.2
    show (pt : V) ∈ˢ p.1
    rw [← h]; exact y.2, fun h => ⟨⟨pt, h⟩⟩⟩

/-! ### The chain -/

variable (V) in
/-- **The universe chain**: `Small k X` iff `X` is in bijection with the members of a member of
con-leche's Grothendieck universe `tg (k + 1)`. -/
def Small (k : Nat) (X : Type u) : Prop := SmallAt V (k + 1) X

theorem closureK (k : Nat) : Closure (Small V k) := closure (Nat.succ_ne_zero k)

theorem small_el {ℓ k : Nat} (h : ℓ ≤ k + 1) (A : U (V := V) ℓ) : Small V k (El A) :=
  ⟨A.1, tg_mono h _ (mem_tg_of_mem_univ A.2), ⟨Equiv.refl _⟩⟩

/-- The code of a small type. -/
noncomputable def code {k : Nat} {X : Type u} (h : Small V k X) : U (V := V) (k + 1) :=
  ⟨encode (Classical.choose h), encode_mem_univ (Nat.succ_ne_zero k) (Classical.choose_spec h).1⟩

noncomputable def codeEquiv {k : Nat} {X : Type u} (h : Small V k X) : El (code h) ≃ X :=
  (encodeEquiv _).trans (Classical.choice (Classical.choose_spec h).2)

/-! ### `Σ`, quotients -/

theorem sigmaSet_pos {w : Nat} (hw : w ≠ 0) (A : V) (B : V → V) :
    sigmaSet w A B = sigmaPairs A B := by
  unfold sigmaSet; exact ite_eq_right hw

/-- `Σ`: con-leche's `sigmaSet` (above `Prop`, the set of pairs `sigmaPairs`). -/
noncomputable def sig {ℓ ℓ' : Nat} (A : U (V := V) ℓ) (B : El A → U (V := V) ℓ') :
    U (V := V) (max 1 (max ℓ ℓ')) :=
  ⟨sigmaSet (max 1 (max ℓ ℓ')) A.1 (piFib A B), by
    have hw : max 1 (max ℓ ℓ') ≠ 0 := by omega
    have hU := tg_isTGUniverse (V := V) hw
    rw [sigmaSet_pos hw]
    exact mem_univ_of_tg_strict (hU.sigmaPairs_mem (B := piFib A B)
      (tg_mono (by omega) _ (mem_tg_of_mem_univ A.2)) fun x hx => by
        rw [piFib_mem A B hx]; exact tg_mono (by omega) _ (mem_tg_of_mem_univ (B _).2))
      strict_sigmaPairs⟩

theorem mem_sig {ℓ ℓ' : Nat} (A : U (V := V) ℓ) (B : El A → U (V := V) ℓ') {y : V} :
    y ∈ˢ (sig A B).1 ↔ y ∈ˢ sigmaPairs A.1 (piFib A B) := by
  show y ∈ˢ sigmaSet _ _ _ ↔ _
  rw [sigmaSet_pos (by omega)]

/-- The pairing map into `Σ`. -/
noncomputable def sigPair {ℓ ℓ' : Nat} (A : U (V := V) ℓ) (B : El A → U (V := V) ℓ')
    (p : Σ x, El (B x)) : El (sig A B) :=
  ⟨kpair p.1.1 p.2.1, (mem_sig A B).mpr
    (mem_sigmaPairs.mpr ⟨_, p.1.2, _, by rw [piFib_mem A B p.1.2]; exact p.2.2, rfl⟩)⟩

theorem sigPair_bijective {ℓ ℓ' : Nat} (A : U (V := V) ℓ) (B : El A → U (V := V) ℓ') :
    Function.Bijective (sigPair A B) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h' := kpair_inj (congrArg Subtype.val h)
    have hx : x = x' := Subtype.ext h'.1
    subst hx
    have hy : y = y' := Subtype.ext h'.2
    subst hy
    rfl
  · rintro ⟨q, hq⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sigmaPairs.mp ((mem_sig A B).mp hq)
    rw [piFib_mem A B ha] at hb
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩

/-- `Σ` decodes to dependent pairs: con-leche's pairs `kpair`. -/
noncomputable def sigEquiv {ℓ ℓ' : Nat} (A : U (V := V) ℓ) (B : El A → U (V := V) ℓ') :
    El (sig A B) ≃ Σ x, El (B x) :=
  (Equiv.ofBijective _ (sigPair_bijective A B)).symm

/-- The relation as a set: the graph of the graph of its truth values. -/
noncomputable def relSet {ℓ : Nat} (A : U (V := V) ℓ) (r : El A → El A → U (V := V) 0) : V :=
  graph (fun a => graph (fun b => if h : a ∈ˢ A.1 ∧ b ∈ˢ A.1 then (r ⟨a, h.1⟩ ⟨b, h.2⟩).1
    else empty) A.1) A.1

theorem app_relSet {ℓ : Nat} (A : U (V := V) ℓ) (r : El A → El A → U (V := V) 0) (a b : El A) :
    app (app (relSet A r) a.1) b.1 = (r a b).1 := by
  unfold relSet
  rw [app_graph a.2, app_graph b.2, dite_eq_left ⟨a.2, b.2⟩]

/-- **Quotients**: con-leche's `quotSet` (the truth value of inhabitation at level `0`, the
tagged equivalence classes above). -/
noncomputable def quot {ℓ : Nat} (A : U (V := V) ℓ) (r : El A → El A → U (V := V) 0) :
    U (V := V) ℓ :=
  ⟨quotSet ℓ A.1 (relSet A r), quotSet_mem_univ A.2⟩

/-- The class map. -/
noncomputable def quotMk {ℓ : Nat} (A : U (V := V) ℓ) (r : El A → El A → U (V := V) 0) :
    Quot (fun a b => Nonempty (El (r a b))) → El (quot A r) :=
  Quot.lift (fun a => ⟨quotClass ℓ A.1 (relSet A r) a.1, quotClass_mem a.2⟩)
    fun a b ⟨w⟩ => Subtype.ext (quotSound a.2 b.2 (by rw [app_relSet]; exact w.2))

theorem quotRel_mem {ℓ : Nat} (A : U (V := V) ℓ) {R a b : V} (h : QuotRel A.1 R a b) :
    a ∈ˢ A.1 ∧ b ∈ˢ A.1 := by
  induction h with
  | base ha hb _ => exact ⟨ha, hb⟩
  | refl ha => exact ⟨ha, ha⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

theorem quot_of_quotRel {ℓ : Nat} (A : U (V := V) ℓ) (r : El A → El A → U (V := V) 0) {a b : V}
    (h : QuotRel A.1 (relSet A r) a b) (ha : a ∈ˢ A.1) (hb : b ∈ˢ A.1) :
    Quot.mk (fun a b => Nonempty (El (r a b))) ⟨a, ha⟩ = Quot.mk _ ⟨b, hb⟩ := by
  induction h with
  | base ha hb hw =>
    obtain ⟨w, hw⟩ := hw
    rw [app_relSet A r ⟨_, ha⟩ ⟨_, hb⟩] at hw
    exact Quot.sound ⟨⟨w, hw⟩⟩
  | refl _ => rfl
  | symm h ih => exact (ih hb ha).symm
  | trans h₁ _ ih₁ ih₂ =>
    have hm := (quotRel_mem A h₁).2
    exact (ih₁ ha hm).trans (ih₂ hm hb)

theorem quotMk_bijective {ℓ : Nat} (A : U (V := V) ℓ) (r : El A → El A → U (V := V) 0) :
    Function.Bijective (quotMk A r) := by
  refine ⟨fun q q' h => ?_, fun y => ?_⟩
  · induction q using Quot.ind with
    | mk a =>
      induction q' using Quot.ind with
      | mk b =>
        by_cases hℓ : ℓ = 0
        · subst hℓ
          exact congrArg (Quot.mk _) ((prop_subsingleton A).elim a b)
        · have h1 := congrArg Subtype.val h
          change quotClass ℓ A.1 (relSet A r) a.1 = quotClass ℓ A.1 (relSet A r) b.1 at h1
          unfold quotClass at h1
          rw [ite_eq_right hℓ, ite_eq_right hℓ] at h1
          exact quot_of_quotRel A r (rel_of_qclass_eq a.2 b.2 (kpair_inj h1).2) a.2 b.2
  · obtain ⟨a, ha, hq⟩ := quotClass_surj y.2
    exact ⟨Quot.mk _ ⟨a, ha⟩, Subtype.ext hq.symm⟩

noncomputable def quotEquiv {ℓ : Nat} (A : U (V := V) ℓ) (r : El A → El A → U (V := V) 0) :
    El (quot A r) ≃ Quot fun a b => Nonempty (El (r a b)) :=
  (Equiv.ofBijective _ (quotMk_bijective A r)).symm

/-! ### W-types: con-leche's least fixed points

The W-type of a polynomial `P` at level `k + 1` is the fibre of con-leche's least pre-fixed family
`lfpFamIn (tg (k + 1)) I F` (`ConLeche/SetTheory/Derive/LfpFam.lean`) of the polynomial functor
`F X i = Σ a ∈ A i, Π b ∈ B i a, X (src i a b)` on families of sets over the index set `I`
(`wStep`, as a set-level graph `wOp`): its members are con-leche's tagged pairs `(a, f)` of a shape
and a graph. A closed family exists because the Lean W-type is small (`Closure.iw`): the
encodings of its trees (`enc`) form one (`exists_closed`). The encoding is a bijection from the Lean
W-type onto the least fibre (`enc_mem_wFam`, `enc_injective`, by leastness, and
`enc_surjective`, by con-leche's induction principle `lfpFamIn_induction`). -/

section Lfp

variable {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : U (V := V) ℓ) => El A) k)

/-- The Lean W-type of the decoded polynomial. -/
abbrev IWP (i : El P.I) : Type u := IW (fun i => El (P.A i)) (fun i a => El (P.B i a)) P.src i

/-- Shapes at an index, junk off the index set. -/
noncomputable def shS (i : V) : V := if hi : i ∈ˢ P.I.1 then (P.A ⟨i, hi⟩).1 else empty

/-- Positions of a shape, junk off the shapes. -/
noncomputable def posS (i a : V) : V :=
  if hi : i ∈ˢ P.I.1 then
    (if ha : a ∈ˢ (P.A ⟨i, hi⟩).1 then (P.B ⟨i, hi⟩ ⟨a, ha⟩).1 else empty)
  else empty

/-- The index of a child, junk off the positions. -/
noncomputable def srcS (i a b : V) : V :=
  if hi : i ∈ˢ P.I.1 then
    (if ha : a ∈ˢ (P.A ⟨i, hi⟩).1 then
      (if hb : b ∈ˢ (P.B ⟨i, hi⟩ ⟨a, ha⟩).1 then (P.src ⟨i, hi⟩ ⟨a, ha⟩ ⟨b, hb⟩).1 else empty)
    else empty)
  else empty

theorem shS_eq (i : El P.I) : shS P i.1 = (P.A i).1 := dite_eq_left i.2

theorem posS_eq (i : El P.I) (a : El (P.A i)) : posS P i.1 a.1 = (P.B i a).1 := by
  unfold posS; rw [dite_eq_left i.2, dite_eq_left a.2]

theorem srcS_eq (i : El P.I) (a : El (P.A i)) (b : El (P.B i a)) :
    srcS P i.1 a.1 b.1 = (P.src i a b).1 := by
  unfold srcS; rw [dite_eq_left i.2, dite_eq_left a.2, dite_eq_left b.2]

/-- **The polynomial functor on families of sets**: tagged pairs of a shape and a graph into the
family at the children. -/
noncomputable def wStep (X i : V) : V :=
  sigmaPairs (shS P i) fun a => piSet (posS P i a) fun b => app X (srcS P i a b)

/-- The functor as a set: its graph on the families with fibres in `tg (k + 1)`. -/
noncomputable def wOp : V :=
  graph (fun X => famOf (wStep P X) P.I.1) (famSpaceIn (tg (k + 1)) P.I.1)

/-- **The W-type family**: con-leche's least pre-fixed family of the functor. -/
noncomputable def wFam : V := lfpFamIn (tg (k + 1)) P.I.1 (wOp P)

theorem app_app_wOp {X : V} (hX : X ∈ˢ famSpaceIn (tg (k + 1)) P.I.1) {j : V} (hj : j ∈ˢ P.I.1) :
    app (app (wOp P) X) j = wStep P X j := by
  unfold wOp; rw [app_graph hX, app_famOf hj]

theorem wDrop : DropClosed (tg (k + 1) : V) := (subsetClosed_tg (k + 1)).dropClosed

theorem wEmpty : (empty : V) ∈ˢ (tg (k + 1) : V) := empty_mem_tg (k + 1)

theorem shS_mem_tg {j : V} (hj : j ∈ˢ P.I.1) : shS P j ∈ˢ (tg (k + 1) : V) := by
  rw [shS_eq P ⟨j, hj⟩]
  exact tg_mono P.hA _ (mem_tg_of_mem_univ (P.A _).2)

theorem posS_mem_tg {j a : V} (hj : j ∈ˢ P.I.1) (ha : a ∈ˢ shS P j) :
    posS P j a ∈ˢ (tg (k + 1) : V) := by
  rw [shS_eq P ⟨j, hj⟩] at ha
  rw [posS_eq P ⟨j, hj⟩ ⟨a, ha⟩]
  exact tg_mono P.hB _ (mem_tg_of_mem_univ (P.B _ _).2)

theorem srcS_mem {j a b : V} (hj : j ∈ˢ P.I.1) (ha : a ∈ˢ shS P j) (hb : b ∈ˢ posS P j a) :
    srcS P j a b ∈ˢ P.I.1 := by
  rw [shS_eq P ⟨j, hj⟩] at ha
  rw [posS_eq P ⟨j, hj⟩ ⟨a, ha⟩] at hb
  rw [srcS_eq P ⟨j, hj⟩ ⟨a, ha⟩ ⟨b, hb⟩]
  exact (P.src _ _ _).2

omit [_root_.ConLeche.SetTheory V] in
theorem piSet_mono' {V : Type u} [_root_.ConLeche.SetTheory V] {A f : V} {B B' : V → V}
    (hf : f ∈ˢ piSet A B) (h : ∀ x, x ∈ˢ A → B x ⊆ˢ B' x) : f ∈ˢ piSet A B' := by
  rw [mem_piSet] at hf ⊢
  refine ⟨fun p hp => ?_, hf.2⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sigmaPairs.mp (hf.1 p hp)
  exact mem_sigmaPairs.mpr ⟨x, hx, y, h x hx y hy, rfl⟩

theorem wOp_mono : MonoFamIn (tg (k + 1)) P.I.1 (wOp P) := by
  intro X Y hX hY hXY j hj x hx
  rw [app_app_wOp P hX hj] at hx
  rw [app_app_wOp P hY hj]
  obtain ⟨a, ha, g, hg, rfl⟩ := mem_sigmaPairs.mp hx
  exact mem_sigmaPairs.mpr ⟨a, ha, g,
    piSet_mono' hg fun b hb => hXY _ (srcS_mem P hj ha hb), rfl⟩

theorem wOp_maps : MapsFamIn (tg (k + 1)) P.I.1 (wOp P) := by
  intro X hX
  have hU := tg_isTGUniverse (V := V) (Nat.succ_ne_zero k)
  unfold wOp
  rw [app_graph hX]
  exact famOf_mem_famSpaceIn fun j hj => hU.sigmaPairs_mem (shS_mem_tg P hj) fun a ha =>
    hU.piSet_mem (posS_mem_tg P hj ha) fun b hb => famSpaceIn_app hX (srcS_mem P hj ha hb)

/-- The encoding of a tree: the tagged pair of its shape and the graph of its subtrees. -/
noncomputable def enc : {i : El P.I} → IWP P i → V
  | _, .sup i a f =>
    kpair a.1 (graph (fun b => if hb : b ∈ˢ (P.B i a).1 then enc (f ⟨b, hb⟩) else empty) (P.B i a).1)

theorem enc_sup {i : El P.I} (a : El (P.A i)) (f : (b : El (P.B i a)) → IWP P (P.src i a b)) :
    enc P (.sup i a f) =
      kpair a.1 (graph (fun b => if hb : b ∈ˢ (P.B i a).1 then enc P (f ⟨b, hb⟩) else empty)
        (P.B i a).1) := by
  rw [enc]

theorem enc_mem_tg {i : El P.I} (t : IWP P i) : enc P t ∈ˢ (tg (k + 1) : V) := by
  have hU := tg_isTGUniverse (V := V) (Nat.succ_ne_zero k)
  induction t with
  | sup i a f ih =>
    have hA : (P.A i).1 ∈ˢ (tg (k + 1) : V) := tg_mono P.hA _ (mem_tg_of_mem_univ (P.A i).2)
    have hB : (P.B i a).1 ∈ˢ (tg (k + 1) : V) := tg_mono P.hB _ (mem_tg_of_mem_univ (P.B i a).2)
    rw [enc_sup]
    refine hU.kpair_mem hA (hU.transitive hA a.2) (hU.transitive (hU.piSet_mem hB
      (B := fun b => sing (if hb : b ∈ˢ (P.B i a).1 then enc P (f ⟨b, hb⟩) else empty))
      fun b hb => hU.sing_mem hA ?_) (graph_mem_piSet fun b _ => mem_sing.mpr rfl))
    rw [dite_eq_left hb]
    exact ih _

/-- Every member of the functor's fibre at a family of encodings is an encoding. -/
theorem wStep_enc (X : V) (hX : ∀ (j : El P.I) y, y ∈ˢ app X j.1 → ∃ t : IWP P j, enc P t = y)
    (j : El P.I) {x : V} (hx : x ∈ˢ wStep P X j.1) : ∃ t : IWP P j, enc P t = x := by
  obtain ⟨a, ha, g, hg, rfl⟩ := mem_sigmaPairs.mp hx
  rw [shS_eq] at ha
  have hpos : posS P j.1 a = (P.B j ⟨a, ha⟩).1 := posS_eq P j ⟨a, ha⟩
  rw [hpos] at hg
  have hval : ∀ b : El (P.B j ⟨a, ha⟩), ∃ t : IWP P (P.src j ⟨a, ha⟩ b), enc P t = app g b.1 := by
    intro b
    have h1 := app_mem_of_mem_piSet hg b.2
    have hs : srcS P j.1 a b.1 = (P.src j ⟨a, ha⟩ b).1 := srcS_eq P j ⟨a, ha⟩ b
    rw [hs] at h1
    exact hX _ _ h1
  choose t ht using hval
  refine ⟨.sup j ⟨a, ha⟩ t, ?_⟩
  rw [enc_sup]
  congr 1
  rw [← eq_graph_app_of_mem_piSet hg]
  refine graph_congr fun b hb => ?_
  rw [dite_eq_left hb, ht ⟨b, hb⟩]

/-- **A closed family exists**: the encodings of the trees, a set of `tg (k + 1)` at each index
because the Lean W-type is small. -/
theorem exists_closed : ∃ L, IsClosedFamIn (tg (k + 1)) P.I.1 (wOp P) L := by
  have hU := tg_isTGUniverse (V := V) (Nat.succ_ne_zero k)
  have hsm : ∀ j : El P.I, SmallAt V (k + 1) (IWP P j) := fun j =>
    (closureK k).iw (A := fun i => El (P.A i)) (B := fun i a => El (P.B i a)) (src := P.src)
      (fun _ => small_el P.hA _) (fun _ _ => small_el P.hB _) j
  choose s hs he using hsm
  have e : ∀ j, Elt V (s j) ≃ IWP P j := fun j => Classical.choice (he j)
  let Lf : V → V := fun j => if hj : j ∈ˢ P.I.1 then
    image (fun y => if hy : y ∈ˢ s ⟨j, hj⟩ then enc P (e ⟨j, hj⟩ ⟨y, hy⟩) else empty) (s ⟨j, hj⟩)
    else empty
  have hLf : ∀ (j : El P.I) x, x ∈ˢ Lf j.1 ↔ ∃ t : IWP P j, enc P t = x := by
    intro j x
    simp only [Lf, dite_eq_left j.2]
    rw [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e ⟨j.1, j.2⟩ ⟨y, hy⟩, by rw [dite_eq_left hy]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨((e j).symm t).1, ((e j).symm t).2, ?_⟩
      rw [dite_eq_left ((e j).symm t).2]
      simp
  have hLmem : famOf Lf P.I.1 ∈ˢ famSpaceIn (tg (k + 1)) P.I.1 := by
    refine famOf_mem_famSpaceIn fun j hj => ?_
    show Lf j ∈ˢ _
    simp only [Lf, dite_eq_left hj]
    exact hU.image_mem (hs _) fun y hy => by rw [dite_eq_left hy]; exact enc_mem_tg P _
  refine ⟨famOf Lf P.I.1, hLmem, fun j hj x hx => ?_⟩
  rw [app_app_wOp P hLmem hj] at hx
  rw [app_famOf hj]
  exact (hLf ⟨j, hj⟩ x).mpr (wStep_enc P (famOf Lf P.I.1)
    (fun j' y hy => by rw [app_famOf j'.2] at hy; exact (hLf j' y).mp hy) ⟨j, hj⟩ hx)

theorem enc_mem_wFam {i : El P.I} (t : IWP P i) : enc P t ∈ˢ app (wFam P) i.1 := by
  induction t with
  | sup i a f ih =>
    refine lfpFamIn_closed (wDrop (k := k)) (wEmpty (k := k)) (exists_closed P) (wOp_mono P)
      (wOp_maps P) i.1 i.2 _ ?_
    rw [app_app_wOp P (lfpFamIn_mem (wEmpty (k := k)) _ _) i.2, enc_sup]
    refine mem_sigmaPairs.mpr ⟨a.1, by rw [shS_eq]; exact a.2, _, ?_, rfl⟩
    rw [posS_eq P i a]
    refine graph_mem_piSet fun b hb => ?_
    rw [dite_eq_left hb, srcS_eq P i a ⟨b, hb⟩]
    exact ih _

theorem enc_injective {i : El P.I} (t t' : IWP P i) (h : enc P t = enc P t') : t = t' := by
  induction t with
  | sup i a f ih =>
    cases t' with
    | sup _ a' f' =>
      rw [enc_sup, enc_sup] at h
      obtain ⟨h1, h2⟩ := kpair_inj h
      have ha : a = a' := Subtype.ext h1
      subst ha
      have hf : ∀ b, f b = f' b := fun b => ih b (f' b) (by
        have := congrArg (fun g => app g b.1) h2
        rw [app_graph b.2, app_graph b.2, dite_eq_left b.2, dite_eq_left b.2] at this
        exact this)
      rw [funext hf]

theorem enc_surjective (i : El P.I) {x : V} (hx : x ∈ˢ app (wFam P) i.1) :
    ∃ t : IWP P i, enc P t = x := by
  have key := lfpFamIn_induction (wDrop (k := k)) (wEmpty (k := k)) (exists_closed P)
    (wOp_mono P) (wOp_maps P)
    (fun j x => ∀ hj : j ∈ˢ P.I.1, ∃ t : IWP P ⟨j, hj⟩, enc P t = x) ?_ i.1 i.2 x hx
  · exact key i.2
  intro j hj x hx hj'
  have hS : sepFamIn (tg (k + 1)) P.I.1 (wOp P)
      (fun j x => ∀ hj : j ∈ˢ P.I.1, ∃ t : IWP P ⟨j, hj⟩, enc P t = x) ∈ˢ
        famSpaceIn (tg (k + 1)) P.I.1 :=
    famOf_mem_famSpaceIn fun _ _ => dropTo_mem (wEmpty (k := k)) _
  rw [app_app_wOp P hS hj] at hx
  exact wStep_enc P (sepFamIn (tg (k + 1)) P.I.1 (wOp P)
      (fun j x => ∀ hj : j ∈ˢ P.I.1, ∃ t : IWP P ⟨j, hj⟩, enc P t = x))
    (fun j' y hy => (mem_app_sepFamIn_imp j'.2 hy).2 j'.2) ⟨j, hj'⟩ hx

theorem wFam_mem_univ (i : El P.I) : app (wFam P) i.1 ∈ˢ (univ (k + 1) : V) := by
  refine mem_univ_of_tg_strict (famSpaceIn_app (lfpFamIn_mem (wEmpty (k := k)) _ _) i.2)
    (strict_of_kpairs fun z hz => ?_)
  obtain ⟨t, rfl⟩ := enc_surjective P i hz
  cases t with
  | sup _ a f => exact ⟨_, _, enc_sup P a f⟩

end Lfp

/-- **W-types**: the fibre of con-leche's least fixed point at the index. -/
noncomputable def W {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : U (V := V) ℓ) => El A) k)
    (i : El P.I) : U (V := V) (k + 1) :=
  ⟨app (wFam P) i.1, wFam_mem_univ P i⟩

/-- Its members are the encodings of the trees of the Lean W-type, bijectively. -/
noncomputable def wEquiv {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : U (V := V) ℓ) => El A) k)
    (i : El P.I) : El (W P i) ≃ IW (fun i => El (P.A i)) (fun i a => El (P.B i a)) P.src i :=
  (Equiv.ofBijective (fun t : IWP P i => (⟨enc P t, enc_mem_wFam P t⟩ : El (W P i)))
    ⟨fun t t' h => enc_injective P t t' (congrArg Subtype.val h),
      fun x => let ⟨t, ht⟩ := enc_surjective P i x.2; ⟨t, Subtype.ext ht⟩⟩).symm

theorem enc_wEquiv {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : U (V := V) ℓ) => El A) k)
    {i : El P.I} (x : El (W P i)) : enc P (wEquiv P i x) = x.1 :=
  congrArg Subtype.val ((wEquiv P i).symm_apply_apply x)

noncomputable def sup {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : U (V := V) ℓ) => El A) k)
    {i : El P.I} (a : El (P.A i)) (f : (b : El (P.B i a)) → El (W P (P.src i a b))) :
    El (W P i) :=
  (wEquiv P i).symm (.sup i a fun b => wEquiv P _ (f b))

/-- **The constructor is con-leche's tagged pair**: the shape and the graph of the subtrees. -/
theorem sup_val {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : U (V := V) ℓ) => El A) k)
    {i : El P.I} (a : El (P.A i)) (f : (b : El (P.B i a)) → El (W P (P.src i a b))) :
    (sup P a f).1 = kpair a.1
      (graph (fun b => if hb : b ∈ˢ (P.B i a).1 then (f ⟨b, hb⟩).1 else empty) (P.B i a).1) := by
  show enc P (IW.sup i a fun b => wEquiv P _ (f b)) = _
  rw [enc_sup]
  congr 1
  refine graph_congr fun b hb => ?_
  rw [dite_eq_left hb, dite_eq_left hb, enc_wEquiv]

theorem sup_good {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : U (V := V) ℓ) => El A) k) :
    IPFunctor.W.IsGood (P := P.toIPF) (X := fun i => El (W P i)) (sup P) where
  inj := by
    intro i a a' f f' h
    have h' := (wEquiv P i).symm.injective h
    injection h' with _ h2 h3
    subst h2
    refine ⟨rfl, heq_of_eq (funext fun b => ?_)⟩
    exact (wEquiv P _).injective (congrFun (eq_of_heq h3) b)
  ind := by
    intro C hC
    have key : ∀ i (w : IW (fun i => El (P.A i)) (fun i a => El (P.B i a)) P.src i),
        C i ((wEquiv P i).symm w) := by
      intro i w
      induction w with
      | sup i a g ih =>
        have hg : (fun b => wEquiv P (P.src i a b) ((wEquiv P (P.src i a b)).symm (g b))) = g :=
          funext fun b => Equiv.apply_symm_apply _ _
        have h := hC i a (fun b => (wEquiv P _).symm (g b)) ih
        have e : sup P a (fun b => (wEquiv P _).symm (g b)) = (wEquiv P i).symm (.sup i a g) :=
          congrArg (fun f => (wEquiv P i).symm (IW.sup (A := fun i => El (P.A i))
            (B := fun i a => El (P.B i a)) (src := P.src) i a f)) hg
        exact e ▸ h
    intro i x
    have := key i (wEquiv P i x)
    exact (congrArg (C i) ((wEquiv P i).symm_apply_apply x)).mp this

variable (V) in
/-- **con-leche's set model as a `LeanModel`**, for any `SetTheory` instance. -/
noncomputable def conlecheModel : LeanModel.{u} where
  U := U (V := V)
  El := El
  univ ℓ := ⟨univ ℓ, univ_mem_univ ℓ⟩
  univEquiv _ := Equiv.refl _
  pi := pi
  piEquiv := piEquiv
  prop_subsingleton := prop_subsingleton
  sig := sig
  sigEquiv := sigEquiv
  trunc A := propCode (Nonempty (El A))
  trunc_iff _ := nonempty_propCode _
  eq _ a b := propCode (a = b)
  eq_iff _ _ _ := nonempty_propCode _
  quot := quot
  quotEquiv := quotEquiv
  fin n := code ((closureK 0).fin n)
  finEquiv _ := (codeEquiv _).trans Equiv.ulift
  W := W
  sup := sup
  sup_good := sup_good
  omega := omegaEquiv
  omega_spec := omega_spec
  Small := Small V
  small_el := small_el
  small_ofInjective f hf h := (closureK _).ofInjective f hf h
  small_sigma hX hY := (closureK _).sigma hX hY
  small_punit k := (closureK k).punit
  small_fin k n := (closureK k).fin n
  small_iw hA hB x := (closureK _).iw hA hB x
  code := code
  codeEquiv := codeEquiv

end LM.CL
