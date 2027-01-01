import Hydropus.IO.Returns

/-!
# Types of data for arguments and results, and their values in each layer and in memory

* `Ty.rep`: the value of an element for an algebra `Alg`, which says what a number and a constructor are. **Each layer is one algebra**: the values of
  λpure (`valA`), and the words of a memory (`memA`). `Ty.rep_rel`: the one induction, for a relation between two algebras.
* **`Ty.Holds m x p`: the word `p` represents `x` in the memory `m`.** It says nothing about the counts of references, so cells may be shared.
  pure-veir's `RObj` is a statement about a memory without counts: it is false for each cell with a count (`HeaderAt.count_zero`).
* The smallest cases that could refute it: `box_eq` (two numbers with one tagged word), `holds_inj` (a word represents at most one element), and
  `holds_pair` (two fields may share a cell).
* `StD.holds`: the values that a driver holds are represented in the memory of the machine. `holds_mr`: the passes on the module keep `Holds`.
-/

set_option autoImplicit false

open Lean EraseProof PureVeir.Proof PureVeir.Proof.RcMain
open LcnfProof.PassB (ctorInfo)

namespace Hydropus.IO

/-! ## The layers -/

/-- **The λpure values with the tags, the sizes and the fields of the element**, with any name of the type: the passes may use an object of another type in
place of a copy with the same tag and fields (`Middle.Inline.Hyd.Same`), so the name in the result is not that of the source. -/
def shapeA : Alg (PureVeir.Impure.IVal → Prop) where
  num n v := v = .num n
  con _ c Xs v := ∃ i os, v = .ctor i os .nil ∧ i.cidx = c ∧ i.size = Xs.length ∧ List.Forall₂ (fun X o => X o) Xs os

theorem shape_val (ids : Name → InductiveId) (a : Ty) (x : a.El) : a.rep shapeA x (a.rep (valA ids) x) :=
  Ty.rep_rel (G := shapeA) (G' := valA ids) (R := fun X v => X v) (fun _ => rfl) (fun _ _ _ _ _ h => ⟨_, _, rfl, rfl, h.length_eq.symm, h⟩) a x

/-- **A cell of the memory**: a live heap object at the even address `p` with the constructor `c` in byte 7, the number of its fields in byte 6, and the
words `ps` of the fields. Bytes 0 to 5 have the count of references, about which nothing is said. -/
structure Cell (m : Veir.MemoryState) (c : ℕ) (ps : List ℕ) (p : ℕ) : Prop where
  even : p % 2 = 0
  live : HeapHolds m p (8 + 8 * ps.length)
  tag : BytesVal m (p + 7) 1 c
  size : BytesVal m (p + 6) 1 ps.length
  fields : ∀ (k : ℕ) (h : k < ps.length), BytesVal m (p + 8 + 8 * k) 8 ps[k]

/-- The words of a memory: a number is a tagged word or a number object, a constructor without fields is a tagged word, and one with fields a cell. -/
def memA (m : Veir.MemoryState) : Alg (ℕ → Prop) where
  num n p := NatObj Free.cntRep m p n
  con _ c xs p := xs = .nil ∧ p = 2 * c + 1 ∨ xs ≠ .nil ∧ ∃ ps, Cell m c ps p ∧ List.Forall₂ (fun X q => X q) xs ps

/-- **The word `p` represents the element `x` in the memory `m`.** -/
def Ty.Holds (m : Veir.MemoryState) (a : Ty) (x : a.El) (p : ℕ) : Prop := a.rep (memA m) x p

/-! ## What the representation says in memory -/

section
variable {m : Veir.MemoryState}

/-- A number below `2^63` is its tagged word, and a number above is a number object. -/
theorem holds_nat {n p : ℕ} : Ty.nat.Holds m n p ↔ n < 2 ^ 63 ∧ p = 2 * n + 1 ∨ 2 ^ 63 ≤ n ∧ Free.cntRep.At m p n := Iff.rfl

/-- **A pair**: a cell with the two words. Nothing says that the two are different, so the components may share cells. -/
theorem holds_pair {a b : Ty} {x : a.El} {y : b.El} {p : ℕ} :
    (Ty.prod a b).Holds m (x, y) p ↔ ∃ q r, Cell m 0 (.cons q (.cons r .nil)) p ∧ a.Holds m x q ∧ b.Holds m y r := by
  simp only [Ty.Holds, Ty.rep, memA, reduceCtorEq, false_and, false_or, ne_eq, not_false_iff, true_and, List.forall₂_cons_left_iff, List.forall₂_nil_left_iff]
  grind

/-! ## The smallest cases that could refute the relation -/

/-- **Two numbers with the same tagged word**: the word of `n` is that of `n + 2^63`. -/
theorem box_eq (n : ℕ) : box (n + 2 ^ 63) = box n := by
  have : UInt64.ofNat (2 * (n + 2 ^ 63) + 1) = UInt64.ofNat (2 * n + 1) := UInt64.toNat_inj.1 (by simp; omega)
  simp only [box, this]

theorem Cell.unique {c c' p : ℕ} {ps ps' : List ℕ} (h : Cell m c ps p) (h' : Cell m c' ps' p) : c = c' ∧ ps = ps' := by
  have hl := h.size.byte_unique h'.size
  exact ⟨h.tag.byte_unique h'.tag, List.ext_getElem hl fun k h1 h2 => Arena.bytesVal_unique (h.fields k h1) (h'.fields k h2)⟩

theorem con_inj {T T' : Name} {c c' p : ℕ} {xs ys : List (ℕ → Prop)} : (memA m).con T c xs p → (memA m).con T' c' ys p →
    c = c' ∧ ∃ qs, List.Forall₂ (fun X q => X q) xs qs ∧ List.Forall₂ (fun X q => X q) ys qs
  | .inl ⟨h1, h2⟩, .inl ⟨h3, h4⟩ => ⟨by omega, .nil, h1 ▸ .nil, h3 ▸ .nil⟩
  | .inl ⟨_, h⟩, .inr ⟨_, _, h', _⟩ => absurd h'.even (by omega)
  | .inr ⟨_, _, h', _⟩, .inl ⟨_, h⟩ => absurd h'.even (by omega)
  | .inr ⟨_, _, h1, h2⟩, .inr ⟨_, _, h3, h4⟩ => ⟨(h1.unique h3).1, _, h2, (h1.unique h3).2 ▸ h4⟩

/-- **A word of a memory represents at most one element**, for lists and pairs of large numbers too. So a list of `n` and a list of `n + 2^63` have
different representations, although the tagged words of the two numbers are equal. -/
theorem holds_inj : ∀ (a : Ty) {x y : a.El} {p : ℕ}, a.Holds m x p → a.Holds m y p → x = y
  | .nat, _, _, _, h, h' => Free.natObj_cntRep_unique h h'
  | .bool, x, y, _, h, h' => by have := (con_inj h h').1; cases x <;> cases y <;> simp_all
  | .prod a b, _, _, _, h, h' => match con_inj h h' with
    | ⟨_, _, .cons h1 (.cons h2 _), .cons h3 (.cons h4 _)⟩ => Prod.ext (holds_inj a h1 h3) (holds_inj b h2 h4)
  | .sum a _, .inl _, .inl _, _, h, h' => match con_inj h h' with | ⟨_, _, .cons h1 _, .cons h2 _⟩ => congrArg _ (holds_inj a h1 h2)
  | .sum _ b, .inr _, .inr _, _, h, h' => match con_inj h h' with | ⟨_, _, .cons h1 _, .cons h2 _⟩ => congrArg _ (holds_inj b h1 h2)
  | .sum .., .inl _, .inr _, _, h, h' => absurd (con_inj h h').1 (by decide)
  | .sum .., .inr _, .inl _, _, h, h' => absurd (con_inj h h').1 (by decide)
  | .option _, none, none, _, _, _ => rfl
  | .option a, some _, some _, _, h, h' => match con_inj h h' with | ⟨_, _, .cons h1 _, .cons h2 _⟩ => congrArg _ (holds_inj a h1 h2)
  | .option _, none, some _, _, h, h' => absurd (con_inj h h').1 (by decide)
  | .option _, some _, none, _, h, h' => absurd (con_inj h h').1 (by decide)
  | .list a, x, y, p, h, h' => by
    induction x generalizing y p with
    | nil => cases y with
      | nil => rfl
      | cons => exact absurd (con_inj h h').1 (by decide)
    | cons x l ih => cases y with
      | nil => exact absurd (con_inj h h').1 (by decide)
      | cons y l' => match con_inj h h' with
        | ⟨_, _, .cons h1 (.cons h2 _), .cons h3 (.cons h4 _)⟩ => rw [holds_inj a h1 h3, ih _ _ h2 h4]
end

/-! ## From the values that a driver holds to the memory of the machine -/

/-- **The passes on the module keep the representation**: they change only the memory of ended stack frames. -/
theorem holds_mr {φ : ℕ → ℕ} {m₁ m₂ : Veir.MemoryState} (h : Loop.MR φ m₁ m₂) (a : Ty) (x : a.El) {p : ℕ} : a.Holds m₂ x p → a.Holds m₁ x p := by
  refine Ty.rep_rel (R := fun X Y : ℕ → Prop => ∀ p, X p → Y p) (fun n p hp => h.natObj hp) (fun T c xs ys hT hr p hp => ?_) a x p
  rcases hp with ⟨rfl, hp⟩ | ⟨hne, ps, hc, hf⟩
  · cases hr; exact .inl ⟨rfl, hp⟩
  · refine .inr ⟨fun e => hne (by subst e; cases hr; rfl), ps, ⟨hc.even, h.heapHolds hc.live, h.bytesVal hc.tag, h.bytesVal hc.size,
      fun k hk => h.bytesVal (hc.fields k hk)⟩, ?_⟩
    clear hc hne hT
    induction hr generalizing ps with
    | nil => cases hf; exact .nil
    | cons h1 _ ih => cases hf with | cons h2 h3 => exact .cons (h1 _ h2) (ih _ h3)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
set_option linter.concreteInstances false

/-- **The values that a driver holds are represented in the memory of the machine**, with whatever counts. The program `dr` with counts may have
other names of constructors than the program `ds` without them; `VS` relates the two values. -/
theorem StD.holds [Free.LiveB] {R : RtCtx} [NoKinds R] [Free.Reu.CntR R] {Cs : List Name} {ar : Name → ℕ} {U G : List CEnt} {D : List ℕ}
    {m₀ m : Veir.MemoryState} {T : List (PureVeir.Impure.IVal × ℕ)} (h : StD R Cs ar U G D m₀ m T)
    {ds dr : List (Compiler.LCNF.Decl .impure)} {ss : List Live.Reu.Sk} (a : Ty) (x : a.El) {w v : PureVeir.Impure.IVal} {p : ℕ}
    (hw : a.rep shapeA x w) (hv : RcRlink.VS ds dr ss w v) (hq : (v, p) ∈ T) : a.Holds m x p := by
  obtain ⟨hp, -, hC⟩ := h.vals _ hq
  refine Ty.rep_rel (G := shapeA) (R := fun (W : _ → Prop) (X : ℕ → Prop) => ∀ u v p, W u → RcRlink.VS ds dr ss u v → Live.Reu.CValP Cs ar v →
    (p % 2 = 1 ∨ p ∈ G.map CEnt.a) → RObj R m₀ v p → X p) (fun n u v p hw hv _ hu hp => ?_)
    (fun T c xs ys _ hr u v p hw hv hC hu hp => ?_) a x w v p hw hv hC
    (h.clos p (List.mem_append_left _ (List.mem_map.2 ⟨_, hq, rfl⟩))) hp
  · cases (show u = .num n from hw)
    cases hv
    rw [RObj.eq_2, Free.Reu.CntR.nat] at hp
    exact h.heap.noTok.natObj h.view hu hp
  · obtain ⟨i₀, os, rfl, hc₀, hs₀, hw⟩ := hw
    cases hv with
    | ctor _ i _ vs hc' hs hl' hf =>
    cases hC with
    | ctor _ _ _ hu1 hu2 hC =>
    replace hc' : i.cidx = c := hc'.trans hc₀
    replace hs : i.size = xs.length := hs.trans hs₀
    have hwl := hw.length_eq
    rw [RObj_ctorN] at hp
    rcases hp with ⟨h0, -, -, -, -, -, hp⟩ | ⟨h1, h2, -, h3, -, h4⟩
    · cases List.length_eq_zero_iff.1 (hs.symm.trans h0); cases hr; exact .inl ⟨rfl, hc' ▸ hp⟩
    · have hx : xs ≠ .nil := by rintro rfl; simp [PureVeir.Compiler.ctorHasFields, hs, hu1, hu2] at h4
      have hev := h1.2.2.2
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (hu.resolve_left (by omega))
      have hd := h.heap.toCHeapX.udisj
      have hU := h.heap.toCHeapX.sub e he
      have hO := (h.heap.toCHeapX.obj e he).cObj_of_header h.view hd hU h1 (by omega)
      have hl : e.ws.length = xs.length := (hO.len_eq h.view hd.toOld hU h1).trans hs
      refine .inr ⟨fun e => hx (by subst e; cases hr; rfl), e.ws, ⟨hev, hO.obj.heapHolds (Nat.le_refl _) (Nat.add_le_add_left hO.size _),
        hc' ▸ (h.heap.toCHeapX.obj e he).tag_of_header h.view hd hU h1, hO.other, hO.fields⟩, ?_⟩
      rw [RFields_iff] at h3
      refine List.forall₂_iff_get.2 ⟨hr.length_eq.symm.trans hl.symm, fun k k1 k2 => ?_⟩
      have k3 : k < vs.length := by omega
      have k4 : k < xs.length := by omega
      obtain ⟨q, h5, h6⟩ := h3 k k3
      have h7 : q = e.ws[k] := hO.field_view h.view hd.toOld hU k2 h5
      subst h7
      exact (List.forall₂_iff_get.1 hr).2 k k4 k1 _ _ _ ((List.forall₂_iff_get.1 hw).2 k k4 (hwl ▸ k4))
        (hf k _ _ (List.getElem?_eq_getElem (hwl ▸ k4)) (List.getElem?_eq_getElem k3)) (hC _ (List.getElem_mem k3))
        (h.clos _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, List.getElem_mem k2⟩))) h6

end Hydropus.IO
