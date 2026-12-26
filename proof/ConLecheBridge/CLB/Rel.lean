import ConLecheBridge.Carneiro
import ConLeche.IsModel
import MetaleanExt.Compat.OldSet.SetSemantics.Soundness
import MetaleanExt.Compat.SetTheory.ZFC.Truth

/-!
# The semantic layer of the displayed model

The bridge relates Metalean's set model (Mathlib's `ZFSet`, Aczel's encoding of functions) and
con-leche's (any `[ConLeche.SetTheory V]`, Kuratowski pair graphs with the regime read off the
values). This module is the semantic half of the displayed model over the product of the two
semantics: for each type former, the relation between the two interpretations, and its laws.

A relation between the two interpretations of a type is a `Rel V := ZFSet → V → Prop`. The types
of the pilot are interpreted by **correspondences** (`Corr X Y R`): `R` relates members of `X` to
members of `Y`, and is total, surjective, functional and injective. The relation must be
one-to-one, not only a logical relation: a proposition `∀ x : A, P x` has the same truth value in
both models only if every member of either domain has a partner in the other (totality, both
ways), and the function a Π relation assigns to a related function is determined only if the
domain relation is functional (Anand–Morrisett's `IsoRel`, LFMTP 2018, for the same reason:
propositions must be interpreted uniformly).

* `Corr.truth`: Prop, `∅ ~ ∅` and `{∅} ~ {pt}` (`truthRel`);
* `Corr.proofs`: the proofs of related propositions (`∅ ~ pt`);
* `Corr.pi`: the dependent function space of a correspondence and a family of correspondences,
  the empty domain included (`piRel`); `piRel_lam`, `piRel_app` are its introduction and
  elimination, `ml_app_lam` and the β law of `lamV` its β, `ml_eta`/`lamV_eta` its η;
* `Corr.nat`: numerals against numerals.
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type v} [ConLeche.SetTheory V]

/-- A relation between a Metalean value and a con-leche value. -/
abbrev Rel (V : Type v) := ZFSet.{u} → V → Prop

/-- **A correspondence** between the members of `X` (Metalean) and of `Y` (con-leche). -/
structure Corr (X : ZFSet.{u}) (Y : V) (R : Rel.{u} V) : Prop where
  dom : ∀ {x y}, R x y → x ∈ X ∧ y ∈ˢ Y
  total : ∀ x, x ∈ X → ∃ y, R x y
  surj : ∀ y, y ∈ˢ Y → ∃ x, R x y
  func : ∀ {x y y'}, R x y → R x y' → y = y'
  inj : ∀ {x x' y}, R x y → R x' y → x = x'

/-! ## Metalean's function spaces -/

theorem ml_app_mem_pi {a f x : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}}
    (hf : f ∈ ZFSet.Aczel.pi a B) (hx : x ∈ a) : ZFSet.Aczel.app f x ∈ B x := by
  exact ZFSet.Aczel.app_mem hf hx

theorem ml_lam_mem_pi {a : ZFSet.{u}} {g B : ZFSet.{u} → ZFSet.{u}}
    (hg : ∀ x ∈ a, g x ∈ B x) : ZFSet.Aczel.lam a g ∈ ZFSet.Aczel.pi a B :=
  ZFSet.Aczel.lam_mem_pi hg

theorem ml_eta {a f : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} (hf : f ∈ ZFSet.Aczel.pi a B) :
    ZFSet.Aczel.lam a (ZFSet.Aczel.app f) = f :=
  ZFSet.Aczel.lam_app hf

theorem ml_app_lam {a x : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}} (hx : x ∈ a) :
    ZFSet.Aczel.app (ZFSet.Aczel.lam a g) x = g x :=
  ZFSet.Aczel.app_lam hx

/-! ## Prop -/

/-- con-leche's true proposition. -/
noncomputable abbrev clTrue : V := unitSet

/-- **Prop**: the two models' propositions, by truth value. -/
def truthRel : Rel.{u} V := fun p q =>
  (p = ZFSet.falsum ∧ q = (empty : V)) ∨ (p = ZFSet.verum ∧ q = (unitSet : V))

theorem empty_mem_univZero' : (empty : V) ∈ˢ (univZero : V) :=
  mem_univZero.mpr (empty_subset _)

theorem unitSet_mem_univZero' : (unitSet : V) ∈ˢ (univZero : V) :=
  mem_univZero.mpr (Subset.refl _)

theorem unitSet_ne_empty : (unitSet : V) ≠ empty := by
  intro h
  have : (pt : V) ∈ˢ (unitSet : V) := mem_unitSet_iff.mpr rfl
  rw [h] at this
  exact not_mem_empty _ this

theorem univZero_cases {T : V} (h : T ∈ˢ (univZero : V)) : T = empty ∨ T = unitSet := by
  by_cases hp : (pt : V) ∈ˢ T
  · exact Or.inr (univZero_ext h unitSet_mem_univZero' (fun _ => mem_unitSet_iff.mpr rfl)
      (fun _ => hp))
  · exact Or.inl (univZero_ext h empty_mem_univZero' (fun h' => absurd h' hp)
      (fun h' => absurd h' (not_mem_empty _)))

theorem Corr.truth : Corr ZFSet.truth (univZero : V) truthRel := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨ZFSet.falsum_mem_truth, empty_mem_univZero'⟩
    · exact ⟨by simp, unitSet_mem_univZero'⟩
  · intro x hx
    rcases ZFSet.mem_truth.mp hx with rfl | rfl
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩
  · intro y hy
    rcases univZero_cases hy with rfl | rfl
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩
  · rintro x y y' (⟨rfl, rfl⟩ | ⟨h, rfl⟩) (⟨h', rfl⟩ | ⟨h', rfl⟩)
    · rfl
    · exact absurd h' ZFSet.falsum_ne_verum
    · exact absurd (h'.symm.trans h) ZFSet.falsum_ne_verum
    · rfl
  · rintro x x' y (⟨rfl, rfl⟩ | ⟨rfl, h⟩) (⟨rfl, h'⟩ | ⟨rfl, h'⟩)
    · rfl
    · exact absurd h' (Ne.symm unitSet_ne_empty)
    · exact absurd (h.symm.trans h') unitSet_ne_empty
    · rfl

/-- **The proofs of related propositions**: membership on both sides; every proof is related to
every proof (Metalean's proof is `∅`, con-leche's is `pt`). -/
def proofRel (p : ZFSet.{u}) (q : V) : Rel.{u} V := fun a b => a ∈ p ∧ b ∈ˢ q

theorem Corr.proofs {p : ZFSet.{u}} {q : V} (h : truthRel p q) : Corr p q (proofRel p q) := by
  refine ⟨fun h => h, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · simp at hx
    · exact ⟨pt, hx, mem_unitSet_iff.mpr rfl⟩
  · intro y hy
    rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact absurd hy (not_mem_empty _)
    · exact ⟨ZFSet.proof, by simp, hy⟩
  · intro x y y' hy hy'
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hy.2 (not_mem_empty _)
    · exact (mem_unitSet_iff.mp hy.2).trans (mem_unitSet_iff.mp hy'.2).symm
  · intro x x' y hx hx'
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd hx.1 (by simp)
    · exact (ZFSet.mem_verum.mp hx.1).trans (ZFSet.mem_verum.mp hx'.1).symm

/-! ## Π -/

/-- **The relational dependent function space**: related functions send related arguments to
related values. Over an empty domain every pair of members is related. -/
def piRel (X : ZFSet.{u}) (Y : V) (Bm : ZFSet.{u} → ZFSet.{u}) (Bc : V → V)
    (RA : Rel.{u} V) (RB : ZFSet.{u} → V → Rel.{u} V) : Rel.{u} V := fun f g =>
  f ∈ ZFSet.Aczel.pi X Bm ∧ g ∈ˢ piV Y Bc ∧
    ∀ x y, RA x y → RB x y (ZFSet.Aczel.app f x) (SetTheory.app g y)

section Pi

variable {X : ZFSet.{u}} {Y : V} {Bm : ZFSet.{u} → ZFSet.{u}} {Bc : V → V}
  {RA : Rel.{u} V} {RB : ZFSet.{u} → V → Rel.{u} V}

/-- **λ**: abstractions whose bodies send related arguments to related values are related. -/
theorem piRel_lam {gm : ZFSet.{u} → ZFSet.{u}} {gc : V → V}
    (hA : ∀ {x y}, RA x y → x ∈ X ∧ y ∈ˢ Y)
    (hBty : ∀ y, y ∈ˢ Y → IsTy (Bc y))
    (hm : ∀ x ∈ X, gm x ∈ Bm x) (hc : ∀ y, y ∈ˢ Y → gc y ∈ˢ Bc y)
    (hrel : ∀ x y, RA x y → RB x y (gm x) (gc y)) :
    piRel X Y Bm Bc RA RB (ZFSet.Aczel.lam X gm) (lamV Y gc) := by
  refine ⟨ml_lam_mem_pi hm, lamV_mem hc hBty, fun x y hxy => ?_⟩
  rw [ml_app_lam (hA hxy).1, app_lamV (hA hxy).2]
  exact hrel x y hxy

/-- **Application**: related functions at related arguments give related values. -/
theorem piRel_app {f : ZFSet.{u}} {g : V} {x : ZFSet.{u}} {y : V}
    (hf : piRel X Y Bm Bc RA RB f g) (hxy : RA x y) :
    RB x y (ZFSet.Aczel.app f x) (SetTheory.app g y) :=
  hf.2.2 x y hxy

/-- **The empty domain**: over empty domains on both sides, the members of the function spaces
are related (both are the singleton of the empty abstraction, resp. `{pt}`). -/
theorem piRel_empty {f : ZFSet.{u}} {g : V}
    (hA : ∀ {x y}, RA x y → x ∈ X ∧ y ∈ˢ Y) (hX : ∀ x, x ∉ X)
    (hf : f ∈ ZFSet.Aczel.pi X Bm) (hg : g ∈ˢ piV Y Bc) : piRel X Y Bm Bc RA RB f g :=
  ⟨hf, hg, fun x _ h => absurd (hA h).1 (hX x)⟩

/-- **Π of correspondences is a correspondence**: the relational dependent function space of a
correspondence `RA` and a family of correspondences `RB x y` (over related `x`, `y`) is one, for
every regime: an empty domain, propositional fibres (both sides are then truth values) and type
fibres alike. The con-leche fibres must be types (`IsTy`), as `piV`'s η needs. -/
theorem Corr.pi (hA : Corr X Y RA) (hB : ∀ x y, RA x y → Corr (Bm x) (Bc y) (RB x y))
    (hBty : ∀ y, y ∈ˢ Y → IsTy (Bc y)) :
    Corr (ZFSet.Aczel.pi X Bm) (piV Y Bc) (piRel X Y Bm Bc RA RB) := by
  have : Nonempty V := ⟨empty⟩
  refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro f hf
    let pre : V → ZFSet.{u} := fun y => Classical.epsilon fun x => RA x y
    have hpre : ∀ y, y ∈ˢ Y → RA (pre y) y := fun y hy =>
      Classical.epsilon_spec (hA.surj y hy)
    let gc : V → V := fun y =>
      Classical.epsilon fun b => RB (pre y) y (ZFSet.Aczel.app f (pre y)) b
    have hgc : ∀ y, y ∈ˢ Y → RB (pre y) y (ZFSet.Aczel.app f (pre y)) (gc y) := fun y hy =>
      Classical.epsilon_spec ((hB _ _ (hpre y hy)).total _
        (ml_app_mem_pi hf (hA.dom (hpre y hy)).1))
    refine ⟨lamV Y gc, hf, lamV_mem (fun y hy => ((hB _ _ (hpre y hy)).dom (hgc y hy)).2) hBty,
      fun x y hxy => ?_⟩
    have hy := (hA.dom hxy).2
    rw [app_lamV hy]
    have hx : pre y = x := hA.inj (hpre y hy) hxy
    have h := hgc y hy
    rw [hx] at h
    exact h
  · intro g hg
    let post : ZFSet.{u} → V := fun x => Classical.epsilon fun y => RA x y
    have hpost : ∀ x ∈ X, RA x (post x) := fun x hx =>
      Classical.epsilon_spec (hA.total x hx)
    let gm : ZFSet.{u} → ZFSet.{u} := fun x =>
      Classical.epsilon fun a => RB x (post x) a (SetTheory.app g (post x))
    have hgm : ∀ x ∈ X, RB x (post x) (gm x) (SetTheory.app g (post x)) := fun x hx =>
      Classical.epsilon_spec ((hB _ _ (hpost x hx)).surj _
        (app_mem_piV hg (hA.dom (hpost x hx)).2))
    refine ⟨ZFSet.Aczel.lam X gm,
      ml_lam_mem_pi (fun x hx => ((hB _ _ (hpost x hx)).dom (hgm x hx)).1), hg,
      fun x y hxy => ?_⟩
    have hx := (hA.dom hxy).1
    rw [ml_app_lam hx]
    have hy : post x = y := hA.func (hpost x hx) hxy
    have h := hgm x hx
    rw [hy] at h
    exact h
  · intro f g g' hg hg'
    rw [← lamV_eta hg.2.1 hBty, ← lamV_eta hg'.2.1 hBty]
    refine lamV_congr fun y hy => ?_
    obtain ⟨x, hxy⟩ := hA.surj y hy
    exact (hB x y hxy).func (hg.2.2 x y hxy) (hg'.2.2 x y hxy)
  · intro f f' g hf hf'
    rw [← ml_eta hf.1, ← ml_eta hf'.1]
    refine ZFSet.Aczel.lam_congr fun x hx => ?_
    obtain ⟨y, hxy⟩ := hA.total x hx
    exact (hB x y hxy).inj (hf.2.2 x y hxy) (hf'.2.2 x y hxy)

end Pi

/-! ## Nat -/

/-- **Nat**: a Metalean numeral against the con-leche numeral of the same number. `zm n` is the
denotation of Metalean's `natLitM ηNat n`, `zc n` con-leche's `natLitVal model n`. -/
def natRel (zm : Nat → ZFSet.{u}) (zc : Nat → V) : Rel.{u} V := fun a b => ∃ n, a = zm n ∧ b = zc n

/-- The two models' `Nat` as sets of numerals: each is the injective image of its numerals. -/
structure NatModel (X : ZFSet.{u}) (Y : V) (zm : Nat → ZFSet.{u}) (zc : Nat → V) : Prop where
  memm : ∀ x, x ∈ X ↔ ∃ n, x = zm n
  memc : ∀ y, y ∈ˢ Y ↔ ∃ n, y = zc n
  injm : Function.Injective zm
  injc : Function.Injective zc

theorem Corr.nat {X : ZFSet.{u}} {Y : V} {zm : Nat → ZFSet.{u}} {zc : Nat → V}
    (h : NatModel X Y zm zc) : Corr X Y (natRel zm zc) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨n, rfl, rfl⟩
    exact ⟨(h.memm _).mpr ⟨n, rfl⟩, (h.memc _).mpr ⟨n, rfl⟩⟩
  · intro x hx
    obtain ⟨n, rfl⟩ := (h.memm x).mp hx
    exact ⟨zc n, n, rfl, rfl⟩
  · intro y hy
    obtain ⟨n, rfl⟩ := (h.memc y).mp hy
    exact ⟨zm n, n, rfl, rfl⟩
  · rintro x y y' ⟨n, rfl, rfl⟩ ⟨n', hn, rfl⟩
    rw [h.injm hn]
  · rintro x x' y ⟨n, rfl, rfl⟩ ⟨n', rfl, hn⟩
    rw [h.injc hn]

omit [ConLeche.SetTheory V] in
/-- **A numeral is related to the numeral of the same number.** -/
theorem natRel_numeral (zm : Nat → ZFSet.{u}) (zc : Nat → V) (n : Nat) :
    natRel zm zc (zm n) (zc n) := ⟨n, rfl, rfl⟩

omit [ConLeche.SetTheory V] in
/-- **The relation at `Nat` determines the con-leche value**: related to the Metalean numeral
`zm n`, a con-leche value is `zc n`. -/
theorem natRel_eq {zm : Nat → ZFSet.{u}} {zc : Nat → V} (hinj : Function.Injective zm)
    {n : Nat} {b : V} (h : natRel zm zc (zm n) b) : b = zc n := by
  obtain ⟨k, hk, rfl⟩ := h
  rw [hinj hk]

omit [ConLeche.SetTheory V] in
/-- **The recursor**: two sequences computed by the same primitive recursion from related minor
premises are related numeral by numeral, at a relational motive `RM`. The zero case and the
successor case are the recursor's ι rules on both sides. -/
theorem natRec_rel {RM : Nat → Rel.{u} V}
    {rm : Nat → ZFSet.{u}} {rc : Nat → V} {sm : Nat → ZFSet.{u} → ZFSet.{u}} {sc : Nat → V → V}
    (hz : RM 0 (rm 0) (rc 0))
    (hs : ∀ n a b, RM n a b → RM (n + 1) (sm n a) (sc n b))
    (hrm : ∀ n, rm (n + 1) = sm n (rm n)) (hrc : ∀ n, rc (n + 1) = sc n (rc n)) :
    ∀ n, RM n (rm n) (rc n)
  | 0 => hz
  | n + 1 => by rw [hrm, hrc]; exact hs n _ _ (natRec_rel hz hs hrm hrc n)

/-! ## A structure with two fields -/

/-- The two models' interpretation of a two-field structure `S := mk (a : A) (b : B)`, fields
independent: the constructor on both sides, its projections, and the type as the constructor's
image (η). -/
structure StructModel (XA XB XS : ZFSet.{u}) (YA YB YS : V)
    (mkm : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (p₁m p₂m : ZFSet.{u} → ZFSet.{u})
    (mkc : V → V → V) (p₁c p₂c : V → V) : Prop where
  memm : ∀ s, s ∈ XS ↔ ∃ a ∈ XA, ∃ b ∈ XB, s = mkm a b
  memc : ∀ t, t ∈ˢ YS ↔ ∃ a, a ∈ˢ YA ∧ ∃ b, b ∈ˢ YB ∧ t = mkc a b
  proj₁m : ∀ a ∈ XA, ∀ b ∈ XB, p₁m (mkm a b) = a
  proj₂m : ∀ a ∈ XA, ∀ b ∈ XB, p₂m (mkm a b) = b
  proj₁c : ∀ a, a ∈ˢ YA → ∀ b, b ∈ˢ YB → p₁c (mkc a b) = a
  proj₂c : ∀ a, a ∈ˢ YA → ∀ b, b ∈ˢ YB → p₂c (mkc a b) = b

/-- **Structures, fieldwise**: related constructor applications of related fields. -/
def structRel (mkm : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (mkc : V → V → V)
    (RA RB : Rel.{u} V) : Rel.{u} V := fun s t =>
  ∃ a a' b b', RA a a' ∧ RB b b' ∧ s = mkm a b ∧ t = mkc a' b'

section Struct

variable {XA XB XS : ZFSet.{u}} {YA YB YS : V}
  {mkm : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {p₁m p₂m : ZFSet.{u} → ZFSet.{u}}
  {mkc : V → V → V} {p₁c p₂c : V → V} {RA RB : Rel.{u} V}

omit [ConLeche.SetTheory V] in
theorem structRel_mk {a b : ZFSet.{u}} {a' b' : V} (ha : RA a a') (hb : RB b b') :
    structRel mkm mkc RA RB (mkm a b) (mkc a' b') := ⟨a, a', b, b', ha, hb, rfl, rfl⟩

theorem structRel_proj₁ (h : StructModel XA XB XS YA YB YS mkm p₁m p₂m mkc p₁c p₂c)
    (hA : Corr XA YA RA) (hB : Corr XB YB RB)
    {s : ZFSet.{u}} {t : V} (hst : structRel mkm mkc RA RB s t) : RA (p₁m s) (p₁c t) := by
  obtain ⟨a, a', b, b', ha, hb, rfl, rfl⟩ := hst
  rw [h.proj₁m a (hA.dom ha).1 b (hB.dom hb).1, h.proj₁c a' (hA.dom ha).2 b' (hB.dom hb).2]
  exact ha

theorem structRel_proj₂ (h : StructModel XA XB XS YA YB YS mkm p₁m p₂m mkc p₁c p₂c)
    (hA : Corr XA YA RA) (hB : Corr XB YB RB)
    {s : ZFSet.{u}} {t : V} (hst : structRel mkm mkc RA RB s t) : RB (p₂m s) (p₂c t) := by
  obtain ⟨a, a', b, b', ha, hb, rfl, rfl⟩ := hst
  rw [h.proj₂m a (hA.dom ha).1 b (hB.dom hb).1, h.proj₂c a' (hA.dom ha).2 b' (hB.dom hb).2]
  exact hb

/-- **η for the structure**, on both sides: a member is the constructor of its projections. -/
theorem struct_eta (h : StructModel XA XB XS YA YB YS mkm p₁m p₂m mkc p₁c p₂c)
    {s : ZFSet.{u}} {t : V} (hs : s ∈ XS) (ht : t ∈ˢ YS) :
    mkm (p₁m s) (p₂m s) = s ∧ mkc (p₁c t) (p₂c t) = t := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (h.memm s).mp hs
  obtain ⟨a', ha', b', hb', rfl⟩ := (h.memc t).mp ht
  exact ⟨by rw [h.proj₁m a ha b hb, h.proj₂m a ha b hb],
    by rw [h.proj₁c a' ha' b' hb', h.proj₂c a' ha' b' hb']⟩

theorem Corr.struct (h : StructModel XA XB XS YA YB YS mkm p₁m p₂m mkc p₁c p₂c)
    (hA : Corr XA YA RA) (hB : Corr XB YB RB) : Corr XS YS (structRel mkm mkc RA RB) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro s t ⟨a, a', b, b', ha, hb, rfl, rfl⟩
    exact ⟨(h.memm _).mpr ⟨a, (hA.dom ha).1, b, (hB.dom hb).1, rfl⟩,
      (h.memc _).mpr ⟨a', (hA.dom ha).2, b', (hB.dom hb).2, rfl⟩⟩
  · intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := (h.memm s).mp hs
    obtain ⟨a', ha'⟩ := hA.total a ha
    obtain ⟨b', hb'⟩ := hB.total b hb
    exact ⟨_, structRel_mk ha' hb'⟩
  · intro t ht
    obtain ⟨a', ha, b', hb, rfl⟩ := (h.memc t).mp ht
    obtain ⟨a, ha'⟩ := hA.surj a' ha
    obtain ⟨b, hb'⟩ := hB.surj b' hb
    exact ⟨_, structRel_mk ha' hb'⟩
  · rintro s t t' ⟨a, a', b, b', ha, hb, rfl, rfl⟩ ⟨c, c', d, d', hc, hd, hs, rfl⟩
    have hac : a = c := by
      simpa [h.proj₁m a (hA.dom ha).1 b (hB.dom hb).1, h.proj₁m c (hA.dom hc).1 d (hB.dom hd).1]
        using congrArg p₁m hs
    have hbd : b = d := by
      simpa [h.proj₂m a (hA.dom ha).1 b (hB.dom hb).1, h.proj₂m c (hA.dom hc).1 d (hB.dom hd).1]
        using congrArg p₂m hs
    subst hac hbd
    rw [hA.func ha hc, hB.func hb hd]
  · rintro s s' t ⟨a, a', b, b', ha, hb, rfl, rfl⟩ ⟨c, c', d, d', hc, hd, rfl, ht⟩
    have hac : a' = c' := by
      simpa [h.proj₁c a' (hA.dom ha).2 b' (hB.dom hb).2, h.proj₁c c' (hA.dom hc).2 d' (hB.dom hd).2]
        using congrArg p₁c ht
    have hbd : b' = d' := by
      simpa [h.proj₂c a' (hA.dom ha).2 b' (hB.dom hb).2, h.proj₂c c' (hA.dom hc).2 d' (hB.dom hd).2]
        using congrArg p₂c ht
    subst hac hbd
    rw [hA.inj ha hc, hB.inj hb hd]

end Struct

end CLB
