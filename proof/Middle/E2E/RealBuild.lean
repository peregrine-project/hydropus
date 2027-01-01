import Middle.E2E.RealTypedCmd

/-!
# A client that builds words with objects in their fields

`Builds` (the premise of `clientRuns_of_clientB`) has rules for a word without an object and for one constructor whose fields have no objects. The word of a
pair or of a list has the value of `□` in the slots of its parameters. This value is a closure, so an object. Here are the rules for all such words.

* `Puts bld v B`: from a world with the references `T`, the builder `bld` returns a representation of `v` and the world has one more reference to it.
  `PutsL`: the same for a list of values.
* `Puts.box`, `Puts.pap`, `Puts.ctor`: a word without an object, a closure without arguments, and a constructor with any fields.
* `Puts.builds`: `Puts` gives `Builds`.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

namespace KleeneReal
open Lean.Compiler.LCNF (Decl CtorInfo)
open Veir (MemoryState Interp)
open PureVeir.Impure (IVal)
open PureVeir.WeakForm (Bld Builds BoxOf CW boxB)
open PureVeir.Proof
open PureVeir.Proof.RcMain.Free (NumM LiveB)
open PureVeir.Compiler (ctorBytes ctorHasFields cloTag cloObjOff)
open PureVeir.Compiler.RC (initWord)

/-- Store the word with the count 1. -/
def initB (tag other size : ℕ) (r : MemoryState × Veir.Data.Pointer) : Interp (MemoryState × ℕ) := do
  let m ← r.1.llvmStore (ptrAt r.2.address.toNat) (.int 64 (.val (BitVec.ofNat 64 (initWord tag other size))))
  .ok (m, r.2.address.toNat)

/-- The pointers with the given addresses. -/
def ptrs (xs : List ℕ) : List Veir.Data.Pointer := xs.map fun p => ⟨UInt64.ofNat p⟩

/-- A builder of several words. -/
abbrev BldL : Type := MemoryState → Interp (MemoryState × List ℕ)

def nilL : BldL := fun m => .ok (m, .nil)

def consL (b : Bld) (bs : BldL) : BldL := fun m => do
  let r ← b m
  let r' ← bs r.1
  .ok (r'.1, r.2 :: r'.2)

/-- Build the fields, then the constructor. -/
def ctorT (i : CtorInfo) (bs : BldL) : Bld := fun m => do
  let r ← bs m
  let r' ← allocCtor r.1 i (ptrs r.2)
  initB i.cidx i.size (ctorBytes i.size i.usize i.ssize) r'

/-- The closure of the function `f` without arguments. -/
def papT (ds : List (Decl .impure)) (f : Lean.Name) : Bld := fun m => do
  let r ← allocPap m ((RcMain.Free.rtF ds).cloSym f) ((RcMain.Free.rtF ds).arity f) .nil
  initB cloTag 0 (cloObjOff 0) r

variable [NumM] {ds : List (Decl .impure)} {Cs : List Lean.Name}

/-- **The builder puts a word of `v` on the references**, at most at the cost `B`. -/
def Puts [LiveB] (ds : List (Decl .impure)) (Cs : List Lean.Name) (bld : Bld) (v : IVal) (B : ℕ) : Prop :=
  ∀ (w : CW) {k x : ℕ} {m' : MemoryState}, w.b = B + k → bld w.m = .ok (m', x) →
    GPres w.m m' ∧ ∃ w' : CW, w'.m = m' ∧ Extends w.view w'.view ∧ w'.T = x :: w.T ∧ w'.b = k ∧ PureVeir.WeakForm.CVal ds Cs w' v x

/-- The same for the words of the values `vs`. -/
def PutsL [LiveB] (ds : List (Decl .impure)) (Cs : List Lean.Name) (bs : BldL) (vs : List IVal) (B : ℕ) : Prop :=
  ∀ (w : CW) {k : ℕ} {xs : List ℕ} {m' : MemoryState}, w.b = B + k → bs w.m = .ok (m', xs) →
    GPres w.m m' ∧ ∃ w' : CW, w'.m = m' ∧ Extends w.view w'.view ∧ w'.T.Perm (xs ++ w.T) ∧ w'.b = k ∧
      List.Forall₂ (PureVeir.WeakForm.CVal ds Cs w') vs xs

omit [NumM] in
theorem gpres_trans {m m' m'' : MemoryState} (h : GPres m m') (h' : GPres m' m'') : GPres m m'' := by
  refine ⟨h'.1.trans h.1, fun i o ho => ?_⟩
  obtain ⟨o', h1, h2, h3⟩ := h.2 i o ho
  obtain ⟨o'', h4, h5, h6⟩ := h'.2 i o' h1
  exact ⟨o'', h4, h5.trans h2, h6.trans h3⟩

omit [NumM] in
theorem gpres_new {m m' : MemoryState} {e : CEnt} (h : NewObj m m' e) : GPres m m' := by
  refine ⟨h.globals, fun i o ho => ⟨o, ?_, rfl, rfl⟩⟩
  obtain ⟨o', h1, -⟩ := h.objects
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 ho
  rw [h1, Array.getElem?_push_lt hi]

/-- The references in another order. -/
theorem cw_perm [LiveB] (w : CW) {T : List ℕ} (h : w.T.Perm T) : ∃ w' : CW, w'.m = w.m ∧ w'.view = w.view ∧ w'.T = T ∧ w'.b = w.b := by
  obtain ⟨U, G, D, h1, h2, h3, h4, h5, h6⟩ := w.ok
  refine ⟨⟨w.view, w.m, T, w.b, U, G, D, h1, h2, h3, h4.perm h, h5.perm h, ?_⟩, rfl, rfl, rfl, rfl⟩
  simpa [RcMain.Free.total, h.length_eq] using h6

theorem cval_congr [LiveB] {w w' : CW} (h : w'.view = w.view) {v : IVal} {p : ℕ} (hv : PureVeir.WeakForm.CVal ds Cs w v p) :
    PureVeir.WeakForm.CVal ds Cs w' v p := ⟨hv.1, hv.2.1, by rw [h]; exact hv.2.2⟩

/-- **`Puts` gives `Builds`**, the premise on the client. -/
theorem Puts.builds [LiveB] {bld : Bld} {v : IVal} {B : ℕ} (h : Puts ds Cs bld v B) : Builds ds Cs bld v B := by
  intro w c k x Tx m' hT hb hr
  obtain ⟨h1, w', rfl, h3, h4, h5, h6⟩ := h w hb hr
  obtain ⟨w'', e1, e2, e3, e4⟩ := cw_perm w' (T := c :: x :: Tx) (by rw [h4, hT]; exact .swap _ _ _)
  exact ⟨h1, w'', e1, by rw [e2]; exact h3, e3, e4.trans h5, cval_congr e2 h6⟩

theorem PutsL.nil [LiveB] : PutsL ds Cs nilL .nil 0 := by
  intro w k xs m' hb hr
  cases hr
  exact ⟨GPres.refl _, w, rfl, Extends.refl _, .refl _, by omega, .nil⟩

theorem PutsL.cons [LiveB] {b : Bld} {bs : BldL} {v : IVal} {vs : List IVal} {B B' : ℕ} (h : Puts ds Cs b v B) (h' : PutsL ds Cs bs vs B') :
    PutsL ds Cs (consL b bs) (v :: vs) (B + B') := by
  intro w k xs m' hb hr
  obtain ⟨⟨m₁, x⟩, e1, hr⟩ := Interp.bind_eq_ok hr
  obtain ⟨⟨m₂, ys⟩, e2, hr⟩ := Interp.bind_eq_ok hr
  cases hr
  obtain ⟨g1, w₁, rfl, x1, t1, b1, c1⟩ := h w (k := B' + k) (by omega) e1
  obtain ⟨g2, w₂, rfl, x2, t2, b2, c2⟩ := h' w₁ b1 e2
  refine ⟨gpres_trans g1 g2, w₂, rfl, x1.trans x2, ?_, b2, .cons (c1.later x2) c2⟩
  rw [t1] at t2
  exact t2.trans List.perm_middle

/-- A word without an object. -/
theorem Puts.box [LiveB] {v : IVal} {x : ℕ} (h : BoxOf ds Cs v x) : Puts ds Cs (boxB x) v 1 := by
  intro w k x' m' hb hr
  cases hr
  obtain ⟨U, G, D, h1, h2, h3, h4, h5, h6⟩ := w.ok
  refine ⟨GPres.refl _, ⟨w.view, w.m, x :: w.T, k, U, G, D, h1, h2, h3, h4.cons_odd h.odd, h5.cons (.inl h.odd), ?_⟩, rfl, Extends.refl _, rfl, rfl,
    h.val, h.lt, h.rep _⟩
  simp only [RcMain.Free.total, List.length_cons] at h6 ⊢
  omega

/-- **A closure without arguments.** -/
theorem Puts.pap [LiveB] {f : Lean.Name} (hf : f ∈ Cs) (ha : 0 < RcMain.arC ds f) (ha' : RcMain.arC ds f < 2 ^ 16) :
    Puts ds Cs (papT ds f) (.pap f .nil) 1 := by
  intro w k x m' hb hr
  obtain ⟨⟨m₁, P⟩, e1, hr⟩ := Interp.bind_eq_ok hr
  obtain ⟨m₂, e2, hr⟩ := Interp.bind_eq_ok hr
  cases hr
  obtain ⟨U, G, D, h1, h2, h3, h4, h5, h6⟩ := w.ok
  have hv : CountViewD (U.map CEnt.a) D { w.view with heapLimit := w.m.heapLimit } w.m := ⟨h1.1, h1.2, h1.3, h1.4⟩
  obtain ⟨v', c1, c2, c3, c4, c5, -, -⟩ := papInit_view (R := RcMain.Free.rtF ds) (us := .nil) (qs := .nil) hv rfl h2
    (fun fp hfp => globalAt_of_globalsOK (h3.heapLimit _) hfp) ha' rfl (by simp) (fun k h => absurd h (by simp)) ha e1 e2
  obtain ⟨d1, d2, d3⟩ := RcMain.Free.CHeapX.allocClo (qs := .nil) h4 h5 e1 (by simp) e2
  have hx := (PureVeir.WeakForm.extends_heapLimit w.view w.m.heapLimit).trans c3
  refine ⟨gpres_new c5, ⟨v', m', P.address.toNat :: w.T, k, cloEnt w.m .nil P :: U, _, _, c1, c2, h3.ext hx, d1, d2, ?_⟩, rfl, hx, rfl, rfl,
    .pap _ _ hf ha (by simp), P.address.toNat_lt, c4⟩
  rw [d3]
  simp only [List.map_nil, List.nil_append]
  grind

omit [NumM] in
theorem ptrs_addr {xs : List ℕ} (h : ∀ x ∈ xs, x < 2 ^ 64) : (ptrs xs).map (fun x => x.address.toNat) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [ptrs, List.map_cons, List.map_map] at h2 ⊢
    rw [h2, UInt64.toNat_ofNat_of_lt' h1]

/-- **A constructor with any fields.** -/
theorem Puts.ctor [LiveB] {i : CtorInfo} {bs : BldL} {vs : List IVal} {B : ℕ} (h : PutsL ds Cs bs vs B) (hs : vs.length = i.size) (h0 : 0 < i.size)
    (hc : i.cidx < 245) (hs' : i.size < 256) (hu : i.usize = 0) (hss : i.ssize = 0) : Puts ds Cs (ctorT i bs) (.ctor i vs .nil) (B + 1) := by
  intro w k x m' hb hr
  obtain ⟨⟨m₀, xs⟩, e0, hr⟩ := Interp.bind_eq_ok hr
  obtain ⟨⟨m₁, P⟩, e1, hr⟩ := Interp.bind_eq_ok hr
  obtain ⟨m₂, e2, hr⟩ := Interp.bind_eq_ok hr
  cases hr
  obtain ⟨g1, w₀, rfl, x1, t1, b1, hvs⟩ := h w (k := 1 + k) (by omega) e0
  obtain ⟨w₁, y1, y2, y3, y4⟩ := cw_perm w₀ t1
  obtain ⟨U, G, D, h1, h2, h3, h4, h5, h6⟩ := w₁.ok
  rw [y1] at h1 h4
  rw [y2] at h1 h2 h3
  rw [y3] at h4 h5 h6
  have hl := hvs.length_eq
  have hlt : ∀ x ∈ xs, x < 2 ^ 64 := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ((List.forall₂_iff_get.1 hvs).2 j (by omega) hj).2.1
  have hq : (ptrs xs).length = i.size := by simp [ptrs]; omega
  have hby : ctorBytes i.size i.usize i.ssize < 2 ^ 64 := by rw [hu, hss]; simp only [ctorBytes]; omega
  obtain ⟨V, hx0, hv, hV, hV'⟩ : ∃ V, Extends w₀.view V ∧ CountViewD (U.map CEnt.a) D V w₀.m ∧ HeapInv V ∧ V.heapLimit = w₀.m.heapLimit :=
    ⟨_, PureVeir.WeakForm.extends_heapLimit w₀.view w₀.m.heapLimit, ⟨h1.1, h1.2, h1.3, h1.4⟩, h2, rfl⟩
  obtain ⟨v', c1, c2, -⟩ := allocCtor_view hv hV' e1 hq hby
  obtain ⟨-, f2, -, f4, -, f6, -⟩ := allocCtor_facts c1 hq (by omega) hs' hby hu hss
  have hfl : ctorHasFields i = true := by simp [ctorHasFields]; omega
  obtain ⟨s1, s2, s3⟩ := alloc_ctor_spec (R := RcMain.Free.rtF ds) (vs := vs) hV (by omega) hs' hby hs hq (fun j j1 j2 => by
    have j3 : j < xs.length := by omega
    have := ((List.forall₂_iff_get.1 hvs).2 j j1 j3)
    have e : (ptrs xs)[j].address.toNat = xs[j] := by simp [ptrs, UInt64.toNat_ofNat_of_lt' (hlt _ (List.getElem_mem j3))]
    rw [e]
    exact RObj_mono_ext hx0 _ _ this.2.2) c1 hfl (fun _ _ => rfl)
  obtain ⟨n1, n2, -, n4⟩ := ctorInit_facts e1 hq hc hs' hu hss e2
  have hx := hx0.trans s1
  have hws : (ctorEnt w₀.m i (ptrs xs) P).ws = xs := ptrs_addr hlt
  obtain ⟨d1, d2, d3⟩ := RcMain.Free.CHeapX.alloc h4 h5 n1 hws n2 (fun _ => f4)
  refine ⟨gpres_trans g1 (gpres_new n1), ⟨v', m', P.address.toNat :: w.T, k, ctorEnt w₀.m i (ptrs xs) P :: U, _, _,
    c2.init (by omega) hs' (by show P.address.toNat + 8 ≤ _; omega) f6 e2, s2, h3.ext hx, d1, d2, ?_⟩, rfl, x1.trans hx, rfl, rfl, .ctor _ _ _ hc fun v hv => ?_, P.address.toNat_lt, s3⟩
  · have : (ctorEnt w₀.m i (ptrs xs) P).a = P.address.toNat := rfl
    rw [this] at d3
    rw [d3]
    omega
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact ((List.forall₂_iff_get.1 hvs).2 j hj (by omega)).1

end KleeneReal
