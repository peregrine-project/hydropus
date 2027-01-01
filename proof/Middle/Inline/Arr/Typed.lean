import PureVeir.Proof.ArrFront.USz

/-!
# The flow check with the type of each opaque object

A value of a primitive type is an opaque object `.pap o us` of the counted program: `o` is the tag of the type and `us` is its contents. **`Rep`** is
what the theorems know of the type: its tag, whether the contents are values of the program or numbers below a bound, and the structures that Lean's
definition has around the list of the contents. The flow check of pure-veir has one abstract value `It.arr g y` for all these types, the object that
the `let` of `y` in `g` returns. So its table does not tell an array from a byte array, and code on lists that gets an object of the other type need
not be stuck.

`Sites` gives each such `let` the tag of its result, and has the representations by their tags. `VT` is the predicate `VOK` of pure-veir with this
information. That a primitive returns an object of the tag of its site is an obligation of its record (`PrimSig.typed`, `Entry.lean`).

Nothing here names a type.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl
open PureVeir.Proof.RcRlink (Tags KOK)

namespace Middle.Inline.Arr

/-- **The representation of a primitive type** as an object of the run-time system. -/
structure Rep where
  /-- the tag of the opaque objects -/
  tag : Name
  /-- The contents are numbers below this bound; `none`: they are values of the program, and the object owns them. -/
  raw : Option Nat
  /-- Lean's definition is a list in these structures with one field, the outermost first. -/
  nest : List Name
  deriving DecidableEq, Repr

/-- The representation with the tag `o`. -/
def repAt (l : List Rep) (o : Name) : Rep := (l.find? (·.tag == o)).getD ⟨o, none, .nil⟩

/-- The list has the representation `r` for its tag. -/
class Knows (l : List Rep) (r : Rep) : Prop where
  eq : repAt l r.tag = r

theorem knows_iff {l : List Rep} {r : Rep} : Knows l r ↔ repAt l r.tag = r := ⟨fun h => h.eq, fun h => ⟨h⟩⟩
instance (l : List Rep) (r : Rep) : Decidable (Knows l r) := decidable_of_iff _ knows_iff.symm

/-- The representations, and the tag of the opaque object that the `let` of a variable in a function returns. -/
structure Sites where
  reps : List Rep
  tag : Name → FVarId → Name

mutual
/-- **The value is one of the set, and each opaque object in it has the type of its site.** -/
inductive VT (P : IProg) (A : Tab) (s : Sites) : List It → IVal → Prop
  | erased (S : List It) : VT P A s S .erased
  | str (S : List It) (t : String) : VT P A s S (.str t)
  | num (S : List It) (n : Nat) : It.num ∈ S → VT P A s S (.num n)
  | ctor (S : List It) (ci : CtorInfo) (os : List IVal) (g : Name) (as : List (Option FVarId)) :
      It.obj g ci.cidx ci.size as ∈ S → seqCtor ci.name = false → os.length = as.length →
      (∀ (i : Nat) (o : IVal), os[i]? = some o → as[i]? = some none → o = .erased) →
      (∀ (i : Nat) (o : IVal) (z : FVarId), os[i]? = some o → as[i]? = some (some z) →
        VT P A s (A (.var g z)) o) → VT P A s S (.ctor ci os [])
  | opq (S : List It) (g : Name) (y : FVarId) (o : Name) (us : List IVal) : It.arr g y ∈ S → s.tag g y = o → opN o = true →
      ((repAt s.reps o).raw = none → ∀ u ∈ us, VT P A s (A (.elt g y)) u) →
      (∀ m, (repAt s.reps o).raw = some m → ∀ u ∈ us, ∃ n, u = .num n ∧ n < m) → VT P A s S (.pap o us)
  | pap (S : List It) (j g : Name) (us : List IVal) (ar : Nat) : It.clo j us.length ∈ S → opN g = false →
      instB A j = true → fnOf A j = g → P.arity? g = some ar → us.length < ar →
      (∀ (i : Nat) (o : IVal) (z : FVarId), us[i]? = some o → (RcRlink.prms P g)[i]? = some z →
        VT P A s (A (.var j z)) o) → VT P A s S (.pap g us)
  | jp (S : List It) (g : Name) (ρ : List (FVarId × IVal)) (ps : List FVarId) (b : Code .impure)
      (K : Tags) : It.jps g ps ∈ S → ET P A s g ρ → KOK K ρ → (∀ q ∈ K, q.1 ∉ ps) → COK P A g K b →
      VT P A s S (.jp ρ ps b)

/-- Each variable of the environment has a value of its set. -/
inductive ET (P : IProg) (A : Tab) (s : Sites) : Name → List (FVarId × IVal) → Prop
  | nil (g : Name) : ET P A s g []
  | cons (g : Name) (y : FVarId) (v : IVal) (ρ : List (FVarId × IVal)) : VT P A s (A (.var g y)) v →
      ET P A s g ρ → ET P A s g ((y, v) :: ρ)
end

/-- The values are in the sets of the parameters. -/
def PT (P : IProg) (A : Tab) (s : Sites) (g : Name) (ps : List FVarId) (vs : List IVal) : Prop :=
  ∀ (i : Nat) (o : IVal) (z : FVarId), vs[i]? = some o → ps[i]? = some z → VT P A s (A (.var g z)) o

variable {P : IProg} {A : Tab} {s : Sites}

theorem VT.mono {S S' : List It} {v : IVal} (h : VT P A s S v) (hs : ∀ i ∈ S, i ∈ S') : VT P A s S' v := by
  cases h with
  | erased => exact .erased _
  | str => exact .str _ _
  | num _ _ h => exact .num _ _ (hs _ h)
  | ctor _ _ _ g as h h0 h1 h2 h3 => exact .ctor _ _ _ g as (hs _ h) h0 h1 h2 h3
  | opq _ g y _ _ h h0 h1 h2 h3 => exact .opq _ g y _ _ (hs _ h) h0 h1 h2 h3
  | pap _ j _ _ ar h h0 i1 i2 h1 h2 h3 => exact .pap _ j _ _ ar (hs _ h) h0 i1 i2 h1 h2 h3
  | jp _ g _ _ _ K h h1 h2 h3 h4 => exact .jp _ g _ _ _ K (hs _ h) h1 h2 h3 h4

theorem ET.look {g : Name} : ∀ {ρ : IEnv}, ET P A s g ρ → ∀ {x : FVarId} {v : IVal}, ρ.find? x = some v →
    VT P A s (A (.var g x)) v
  | [], _, _, _, h => by cases h
  | (y, u) :: ρ, h, x, v, hv => by
    cases h with
    | cons _ _ _ _ h1 h2 =>
      rw [IEnv.find?_cons] at hv
      by_cases hy : (y == x) = true
      · simp only [hy, ite_true, Option.some.injEq] at hv
        subst hv; rw [← beq_iff_eq.1 hy]; exact h1
      · simp only [hy] at hv; exact ET.look h2 hv

theorem ET.arg {g : Name} {ρ : IEnv} (h : ET P A s g ρ) {a : Arg .impure} {v : IVal}
    (hv : argVal ρ a = .ok v) : VT P A s (argS A g a) v := by
  cases a with
  | erased => simp only [argVal] at hv; cases hv; exact .erased _
  | fvar x => simp only [argVal] at hv; exact h.look (ofOption_ok hv)
  | type => simp only [argVal] at hv; cases hv; exact .erased _

theorem ET.args {g : Name} {ρ : IEnv} (h : ET P A s g ρ) : ∀ {as : List (Arg .impure)} {vs : List IVal},
    as.mapM (argVal ρ) = .ok vs → ListRel (VT P A s) (as.map (argS A g)) vs
  | [], vs, hv => by simp only [List.mapM_nil] at hv; cases hv; exact .nil
  | a :: as, vs, hv => by
    rw [List.mapM_cons] at hv
    obtain ⟨u, hu, hv⟩ := bind_ok_inv hv
    obtain ⟨us, hus, hv⟩ := bind_ok_inv hv
    cases hv
    exact .cons (h.arg hu) (ET.args h hus)

theorem pt_nil {g : Name} {vs : List IVal} : PT P A s g [] vs := fun i o z _ h => by simp at h

theorem PT.cons {g : Name} {p : FVarId} {ps : List FVarId} {v : IVal} {vs : List IVal}
    (h : VT P A s (A (.var g p)) v) (hr : PT P A s g ps vs) : PT P A s g (p :: ps) (v :: vs) := by
  intro i o z h1 h2
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2; exact h
  | succ i => exact hr i o z (by simpa using h1) (by simpa using h2)

theorem flowT {g : Name} : ∀ {ps : List FVarId} {Ss : List (List It)} {vs : List IVal},
    ListRel (VT P A s) Ss vs → Holds A (flow g ps Ss) → PT P A s g ps vs
  | [], _, _, _, _ => pt_nil
  | _ :: _, [], [], .nil, _ => fun i o z h _ => by simp at h
  | p :: ps, S :: Ss, v :: vs, .cons h hr, hh => by
    simp only [flow] at hh
    exact .cons (h.mono hh.left.sub) (flowT hr hh.right)

theorem PT.app {g : Name} : ∀ {us vs : List IVal} {ps : List FVarId}, PT P A s g ps us →
    PT P A s g (ps.drop us.length) vs → PT P A s g ps (us ++ vs)
  | [], _, _, _, h => by simpa using h
  | u :: us, vs, [], _, _ => pt_nil
  | u :: us, vs, p :: ps, h, h' => by
    refine PT.cons (h 0 u p rfl rfl) (PT.app (fun i o z h1 h2 => ?_) (by simpa using h'))
    exact h (i + 1) o z (by simpa using h1) (by simpa using h2)

theorem PT.take {g : Name} {ps : List FVarId} {vs : List IVal} (h : PT P A s g ps vs) (n : Nat) :
    PT P A s g ps (vs.take n) := by
  intro i o z h1 h2
  refine h i o z ?_ h2
  rw [List.getElem?_take] at h1
  split at h1
  · exact h1
  · cases h1

theorem PT.bind {g : Name} : ∀ {ps : List FVarId} {vs : List IVal} {ρ : IEnv}, PT P A s g ps vs →
    ET P A s g ρ → ET P A s g (bindParams ρ ps vs)
  | [], vs, ρ, _, h => by simpa [bindParams] using h
  | p :: ps, [], ρ, _, h => by simpa [bindParams] using h
  | p :: ps, v :: vs, ρ, hp, h => by
    rw [Impure.bindParams_cons]
    exact PT.bind (fun i o z h1 h2 => hp (i + 1) o z (by simpa using h1) (by simpa using h2))
      (.cons g p v ρ (hp 0 v p rfl rfl) h)

/-! ## The contents of an opaque object -/

/-- The contents of an object whose type owns values have the types of their site. -/
theorem VT.elems {r : Rep} [hk : Knows s.reps r] (hr : r.raw = none) (ho : opN r.tag = true) {S : List It} {us : List IVal}
    (h : VT P A s S (.pap r.tag us)) : ∃ g y, It.arr g y ∈ S ∧ ∀ u ∈ us, VT P A s (A (.elt g y)) u := by
  cases h with
  | opq _ g y _ _ h _ _ h1 _ => exact ⟨g, y, h, h1 (by rw [hk.eq]; exact hr)⟩
  | pap _ _ _ _ _ _ h0 => rw [ho] at h0; cases h0

/-- The contents of an object with numbers. -/
theorem VT.nums {r : Rep} [hk : Knows s.reps r] {m : Nat} (hr : r.raw = some m) (ho : opN r.tag = true) {S : List It} {us : List IVal}
    (h : VT P A s S (.pap r.tag us)) : ∀ u ∈ us, ∃ n, u = .num n ∧ n < m := by
  cases h with
  | opq _ _ _ _ _ _ _ _ _ h1 => exact h1 m (by rw [hk.eq]; exact hr)
  | pap _ _ _ _ _ _ h0 => rw [ho] at h0; cases h0

/-- An object of a type that owns values. -/
theorem VT.ofElems {r : Rep} [hk : Knows s.reps r] (hr : r.raw = none) (ho : opN r.tag = true) {S : List It} {us : List IVal} {g : Name} {y : FVarId}
    (h : It.arr g y ∈ S) (hs : s.tag g y = r.tag) (hu : ∀ u ∈ us, VT P A s (A (.elt g y)) u) : VT P A s S (.pap r.tag us) :=
  .opq _ g y _ _ h hs ho (fun _ => hu) fun m hm => by rw [hk.eq, hr] at hm; cases hm

/-- An object of a type with numbers. -/
theorem VT.ofNums {r : Rep} [hk : Knows s.reps r] {m : Nat} (hr : r.raw = some m) (ho : opN r.tag = true) {S : List It} {us : List IVal} {g : Name}
    {y : FVarId} (h : It.arr g y ∈ S) (hs : s.tag g y = r.tag) (hu : ∀ u ∈ us, ∃ n, u = .num n ∧ n < m) : VT P A s S (.pap r.tag us) :=
  .opq _ g y _ _ h hs ho (fun hm => by rw [hk.eq, hr] at hm; cases hm) fun m' hm => by
    rw [hk.eq, hr] at hm; cases hm; exact hu

theorem eltsT {t : Tg} {S : List It} (h : Holds A (eltsG A t S)) {g : Name} {y : FVarId} (hg : It.arr g y ∈ S)
    {us : List IVal} (hu : ∀ o ∈ us, VT P A s (A (.elt g y)) o) : ∀ o ∈ us, VT P A s (A t) o :=
  fun o ho => (hu o ho).mono (Holds.sub (Holds.flat h hg))

theorem listRel_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, ListRel R l l' → ∀ b ∈ l', ∃ a, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons h hr, _, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, h⟩
    · exact listRel_mem hr _ hb

end Middle.Inline.Arr
