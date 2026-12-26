import Asm.AppStr

/-!
# Assemblies over an application structure, applicative morphisms, induced functors

* `Asm A`: a type `X` with a realizer relation `R : X → A.V → Prop`, every element realised.
* `Tracks X Y rs f`: the realizer sequence `rs` tracks `f : X → Y` (every realizer of `x` is
  carried by `appSeq rs` to some realizer of `f x`). `Hom X Y`: maps with a tracking sequence;
  identity (`[]`) and composition (concatenation, `AppStr.appSeq_append`) give a category
  (`Hom.id_comp`, `Hom.comp_id`, `Hom.comp_assoc`).
* `Realizes X Y f v := Tracks X Y [v] f`: `v` realises the map `f` (Kleene).
* `AppMor A B`: an applicative morphism in Longley's sense, as a relation `γ` with the
  compatibility with application (`compat`). It is total on its domain `Dom` (the values with a
  `γ`-image), and `Dom` is closed under application (`dom_app`). A Boolean side condition on the
  program, as in `Pass.check`, is a hypothesis of the construction of an instance.
* `AppMor.asm`: the induced functor on the assemblies covered by `γ` (`Covered`: every element
  has a realizer in `Dom`), the realizers of `γ.asm X` being the `γ`-images of the realizers of
  `X`; on maps tracked by sequences in `Dom` (`AppMor.asmHom`). Functoriality: `asmHom_id`,
  `asmHom_comp`.
* `AppMor.comp`: relational composition; `comp_asm`: `(g.comp f).asm X = g.asm (f.asm X)` (an
  equality: the realizer relations agree by `propext`); `comp_asmHom_f`: the two functors give maps
  with the same underlying function.
* `AppMor.asm_realizes`: `γ` carries realizers of maps to realizers of maps (lax preservation of
  the Kleene exponential).
-/

universe u v w

/-- Two lists related pointwise (as `List.Forall₂`, which needs no import here). -/
inductive Pointwise {α : Type u} {β : Type v} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pointwise R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Pointwise R as bs → Pointwise R (a :: as) (b :: bs)

/-- An assembly over `A`. -/
structure Asm (A : AppStr.{u}) where
  /-- The carrier. -/
  X : Type w
  /-- The realizer relation. -/
  R : X → A.V → Prop
  /-- Every element is realised. -/
  total : ∀ x, ∃ a, R x a

namespace Asm

variable {A : AppStr.{u}}

/-- The realizer sequence `rs` tracks `f`. -/
def Tracks (X Y : Asm.{u, w} A) (rs : List A.V) (f : X.X → Y.X) : Prop :=
  ∀ x a, X.R x a → ∃ b, A.appSeq rs a b ∧ Y.R (f x) b

/-- `v` realises the map `f` (Kleene realizability of functions). -/
def Realizes (X Y : Asm.{u, w} A) (f : X.X → Y.X) (v : A.V) : Prop := Tracks X Y [v] f

theorem realizes_iff {X Y : Asm.{u, w} A} {f : X.X → Y.X} {v : A.V} :
    Realizes X Y f v ↔ ∀ x a, X.R x a → ∃ b, A.app v a b ∧ Y.R (f x) b := by
  unfold Realizes Tracks
  simp only [AppStr.appSeq_singleton]

/-- Tracked maps. -/
structure Hom (X Y : Asm.{u, w} A) where
  /-- The function. -/
  f : X.X → Y.X
  /-- A tracking sequence exists. -/
  tracked : ∃ rs, Tracks X Y rs f

@[ext] theorem Hom.ext {X Y : Asm.{u, w} A} {h k : Hom X Y} (e : h.f = k.f) : h = k := by
  cases h; cases k; cases e; rfl

theorem tracks_id (X : Asm.{u, w} A) : Tracks X X [] id :=
  fun _ a h => ⟨a, rfl, h⟩

theorem tracks_comp {X Y Z : Asm.{u, w} A} {rs ss : List A.V} {f : X.X → Y.X} {g : Y.X → Z.X}
    (hf : Tracks X Y rs f) (hg : Tracks Y Z ss g) : Tracks X Z (rs ++ ss) (g ∘ f) := by
  intro x a ha
  obtain ⟨b, hb, hb'⟩ := hf x a ha
  obtain ⟨c, hc, hc'⟩ := hg (f x) b hb'
  exact ⟨c, AppStr.appSeq_append.mpr ⟨b, hb, hc⟩, hc'⟩

/-- The identity. -/
def Hom.id (X : Asm.{u, w} A) : Hom X X := ⟨_root_.id, [], tracks_id X⟩

/-- Composition. -/
def Hom.comp {X Y Z : Asm.{u, w} A} (h : Hom X Y) (k : Hom Y Z) : Hom X Z :=
  ⟨k.f ∘ h.f, by
    obtain ⟨rs, hr⟩ := h.tracked
    obtain ⟨ss, hs⟩ := k.tracked
    exact ⟨rs ++ ss, tracks_comp hr hs⟩⟩

theorem Hom.id_comp {X Y : Asm.{u, w} A} (h : Hom X Y) : (Hom.id X).comp h = h := Hom.ext rfl
theorem Hom.comp_id {X Y : Asm.{u, w} A} (h : Hom X Y) : h.comp (Hom.id Y) = h := Hom.ext rfl
theorem Hom.comp_assoc {X Y Z T : Asm.{u, w} A} (h : Hom X Y) (k : Hom Y Z) (l : Hom Z T) :
    (h.comp k).comp l = h.comp (k.comp l) := Hom.ext rfl

/-- A realised map is tracked. -/
def Hom.ofRealizes {X Y : Asm.{u, w} A} (f : X.X → Y.X) (v : A.V) (h : Realizes X Y f v) :
    Hom X Y := ⟨f, [v], h⟩

end Asm

/-- **Applicative morphisms**: a relation between values compatible with application. -/
structure AppMor (A : AppStr.{u}) (B : AppStr.{v}) where
  /-- `γ a b`: `b` represents `a`. -/
  γ : A.V → B.V → Prop
  /-- Compatibility with application. -/
  compat : ∀ {f f' a a' r}, γ f f' → γ a a' → A.app f a r → ∃ r', B.app f' a' r' ∧ γ r r'

namespace AppMor

variable {A : AppStr.{u}} {B : AppStr.{v}} {C : AppStr.{w}}

/-- The values on which `γ` is defined: the morphism is total there. -/
def Dom (m : AppMor A B) (a : A.V) : Prop := ∃ b, m.γ a b

/-- `Dom` is closed under application. -/
theorem dom_app (m : AppMor A B) {f a r : A.V} (hf : m.Dom f) (ha : m.Dom a) (h : A.app f a r) :
    m.Dom r := by
  obtain ⟨f', hf'⟩ := hf
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨r', -, hr⟩ := m.compat hf' ha' h
  exact ⟨r', hr⟩

/-- Compatibility with sequences of applications. -/
theorem compat_seq (m : AppMor A B) : ∀ {rs : List A.V} {rs' : List B.V} {a r : A.V}
    {a' : B.V}, Pointwise m.γ rs rs' → m.γ a a' → A.appSeq rs a r →
    ∃ r', B.appSeq rs' a' r' ∧ m.γ r r'
  | [], [], _, _, a', .nil, ha, h => by
    cases h
    exact ⟨a', rfl, ha⟩
  | _ :: _, _ :: _, _, _, _, .cons hr hrs, ha, ⟨_, h1, h2⟩ => by
    obtain ⟨w', h1', hw⟩ := m.compat hr ha h1
    obtain ⟨r', h2', hr'⟩ := compat_seq m hrs hw h2
    exact ⟨r', ⟨w', h1', h2'⟩, hr'⟩

/-- The identity morphism. -/
def id (A : AppStr.{u}) : AppMor A A where
  γ a b := a = b
  compat := by
    rintro f f' a a' r rfl rfl h
    exact ⟨r, h, rfl⟩

/-- Composition of applicative morphisms (relational composition). -/
def comp (m : AppMor A B) (n : AppMor B C) : AppMor A C where
  γ a c := ∃ b, m.γ a b ∧ n.γ b c
  compat := by
    rintro f f'' a a'' r ⟨f', hf, hf'⟩ ⟨a', ha, ha'⟩ h
    obtain ⟨r', h', hr⟩ := m.compat hf ha h
    obtain ⟨r'', h'', hr'⟩ := n.compat hf' ha' h'
    exact ⟨r'', h'', r', hr, hr'⟩

/-! ## The induced functor -/

/-- The assemblies covered by `γ`: every element has a realizer in `Dom`. -/
def Covered (m : AppMor A B) (X : Asm.{u, w} A) : Prop := ∀ x, ∃ a, X.R x a ∧ m.Dom a

/-- **The image of an assembly**: the same carrier; the realizers are the `γ`-images of the
realizers. -/
def asm (m : AppMor A B) (X : Asm.{u, w} A) (hX : m.Covered X) : Asm.{v, w} B where
  X := X.X
  R x b := ∃ a, X.R x a ∧ m.γ a b
  total x := by
    obtain ⟨a, ha, b, hb⟩ := hX x
    exact ⟨b, a, ha, hb⟩

/-- A tracking sequence in `Dom` is carried to a tracking sequence of the image. -/
theorem tracks_asm (m : AppMor A B) {X Y : Asm.{u, w} A} (hX : m.Covered X) (hY : m.Covered Y)
    {rs : List A.V} {rs' : List B.V} {f : X.X → Y.X} (hr : Pointwise m.γ rs rs')
    (h : Asm.Tracks X Y rs f) : Asm.Tracks (m.asm X hX) (m.asm Y hY) rs' f := by
  rintro x b ⟨a, ha, hab⟩
  obtain ⟨c, hc, hc'⟩ := h x a ha
  obtain ⟨c', hc1, hc2⟩ := m.compat_seq hr hab hc
  exact ⟨c', hc1, c, hc', hc2⟩

theorem forall₂_of_dom (m : AppMor A B) : ∀ {rs : List A.V}, (∀ r ∈ rs, m.Dom r) →
    ∃ rs', Pointwise m.γ rs rs'
  | [], _ => ⟨[], .nil⟩
  | r :: rs, h => by
    obtain ⟨r', hr⟩ := h r (List.mem_cons_self ..)
    obtain ⟨rs', hrs⟩ := forall₂_of_dom m (rs := rs) fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨r' :: rs', .cons hr hrs⟩

/-- The maps tracked by a sequence in `Dom`. -/
def DomTracked (m : AppMor A B) {X Y : Asm.{u, w} A} (h : Asm.Hom X Y) : Prop :=
  ∃ rs, (∀ r ∈ rs, m.Dom r) ∧ Asm.Tracks X Y rs h.f

/-- **The functor on maps.** -/
def asmHom (m : AppMor A B) {X Y : Asm.{u, w} A} (hX : m.Covered X) (hY : m.Covered Y)
    (h : Asm.Hom X Y) (hh : m.DomTracked h) : Asm.Hom (m.asm X hX) (m.asm Y hY) :=
  ⟨h.f, by
    obtain ⟨rs, hd, ht⟩ := hh
    obtain ⟨rs', hr⟩ := m.forall₂_of_dom hd
    exact ⟨rs', m.tracks_asm hX hY hr ht⟩⟩

theorem domTracked_id (m : AppMor A B) (X : Asm.{u, w} A) : m.DomTracked (Asm.Hom.id X) :=
  ⟨[], by simp, Asm.tracks_id X⟩

theorem domTracked_comp (m : AppMor A B) {X Y Z : Asm.{u, w} A} {h : Asm.Hom X Y}
    {k : Asm.Hom Y Z} (hh : m.DomTracked h) (hk : m.DomTracked k) : m.DomTracked (h.comp k) := by
  obtain ⟨rs, hd, ht⟩ := hh
  obtain ⟨ss, hd', ht'⟩ := hk
  refine ⟨rs ++ ss, fun r hr => ?_, Asm.tracks_comp (Y := Y) (f := h.f) (g := k.f) ht ht'⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact hd r hr
  · exact hd' r hr

/-- Functoriality: identities. -/
theorem asmHom_id (m : AppMor A B) (X : Asm.{u, w} A) (hX : m.Covered X) :
    m.asmHom hX hX (Asm.Hom.id X) (m.domTracked_id X) = Asm.Hom.id (m.asm X hX) :=
  Asm.Hom.ext rfl

/-- Functoriality: composition. -/
theorem asmHom_comp (m : AppMor A B) {X Y Z : Asm.{u, w} A} (hX : m.Covered X)
    (hY : m.Covered Y) (hZ : m.Covered Z) (h : Asm.Hom X Y) (k : Asm.Hom Y Z)
    (hh : m.DomTracked h) (hk : m.DomTracked k) :
    m.asmHom hX hZ (h.comp k) (m.domTracked_comp hh hk) =
      (m.asmHom hX hY h hh).comp (m.asmHom hY hZ k hk) :=
  Asm.Hom.ext rfl

/-- **Realizers of maps are carried to realizers of maps** (the Kleene exponential is preserved
laxly). -/
theorem asm_realizes (m : AppMor A B) {X Y : Asm.{u, w} A} (hX : m.Covered X) (hY : m.Covered Y)
    {f : X.X → Y.X} {v : A.V} {v' : B.V} (hv : m.γ v v') (h : Asm.Realizes X Y f v) :
    Asm.Realizes (m.asm X hX) (m.asm Y hY) f v' :=
  m.tracks_asm hX hY (.cons hv .nil) h

/-! ## Composition of morphisms and of the induced functors -/

theorem covered_comp (m : AppMor A B) (n : AppMor B C) {X : Asm.{u, w} A}
    (hX : (m.comp n).Covered X) : m.Covered X := by
  intro x
  obtain ⟨a, ha, c, b, hb, -⟩ := hX x
  exact ⟨a, ha, b, hb⟩

theorem covered_comp_asm (m : AppMor A B) (n : AppMor B C) {X : Asm.{u, w} A}
    (hX : (m.comp n).Covered X) : n.Covered (m.asm X (covered_comp m n hX)) := by
  intro x
  obtain ⟨a, ha, c, b, hb, hc⟩ := hX x
  exact ⟨b, ⟨a, ha, hb⟩, c, hc⟩

/-- **`(n ∘ m).asm = n.asm ∘ m.asm`** on objects (an equality). -/
theorem comp_asm (m : AppMor A B) (n : AppMor B C) (X : Asm.{u, w} A)
    (hX : (m.comp n).Covered X) :
    (m.comp n).asm X hX = n.asm (m.asm X (covered_comp m n hX)) (covered_comp_asm m n hX) := by
  unfold asm
  congr
  funext x c
  apply propext
  constructor
  · rintro ⟨a, ha, b, hb, hc⟩
    exact ⟨b, ⟨a, ha, hb⟩, hc⟩
  · rintro ⟨b, ⟨a, ha, hb⟩, hc⟩
    exact ⟨a, ha, b, hb, hc⟩

/-- `(n ∘ m).asmHom` and `n.asmHom ∘ m.asmHom` have the same underlying function (the carriers
and functions are unchanged by both). -/
theorem comp_asmHom_f (m : AppMor A B) (n : AppMor B C) {X Y : Asm.{u, w} A}
    (hX : (m.comp n).Covered X) (hY : (m.comp n).Covered Y) (h : Asm.Hom X Y)
    (hh : (m.comp n).DomTracked h) (hh' : m.DomTracked h)
    (hh'' : n.DomTracked (m.asmHom (covered_comp m n hX) (covered_comp m n hY) h hh')) :
    ((m.comp n).asmHom hX hY h hh).f =
      (n.asmHom (covered_comp_asm m n hX) (covered_comp_asm m n hY)
        (m.asmHom (covered_comp m n hX) (covered_comp m n hY) h hh') hh'').f := rfl

/-- `id.asm X = X`. -/
theorem id_asm (X : Asm.{u, w} A) (hX : (AppMor.id A).Covered X) : (AppMor.id A).asm X hX = X := by
  cases X with
  | mk X R t =>
    unfold asm
    congr
    funext x b
    apply propext
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro h; exact ⟨b, h, rfl⟩

theorem id_covered (X : Asm.{u, w} A) : (AppMor.id A).Covered X := by
  intro x
  obtain ⟨a, ha⟩ := X.total x
  exact ⟨a, ha, a, rfl⟩

end AppMor
