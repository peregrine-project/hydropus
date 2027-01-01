import NaturalModel.Er.Gen.KleeneSub
import NaturalModel.Er.Gen.KleeneNat
import NaturalModel.Er.Gen.SlotsOf

/-!
# Types of data built from `Nat`, `Bool`, `List`, pairs and subtypes, with one realizer for each element

* `DTy X`: the types whose Lean type is `X`, with the realizers `DTy.re` and the canonical realizer `DTy.box`.
* `DTy.ok`: each of them is a type of data (`Data.OK`), if the program declares its constructors in the standard form and decides the predicates of the
  subtypes (`DTy.Dec`).
* `DTy.exact`: **a realizer with `□` in the marked slots is the canonical one.** Without the condition on slots this is false for `List` and
  `Subtype` (`DTy.not_exact`, `DTy.not_exact_sub`).
* `exact_fn`: a program that realizes `f : A → B` and passes the check of slots realizes `f` for the canonical realizers.
* `finRe`, `fin_not_exact`: for `Fin` the condition on slots is not sufficient: its parameter is a number, so the slot has no mark.
-/

set_option autoImplicit false

namespace KleeneReal
universe u
open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Head Defeq IndSig Inductive)
open EraseProof.Test.NVL (nSig nBlock mN mN_typed)
open EraseProof.Test.NV1 (bSig bBlock mB)
open EraseProof.Test.NVS (ppSig)
open EraseProof.Test.NVQP (prBlock)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.SetModel.Real (RParams Ev)

/-! ## The types -/

/-- A predicate of the source: the term `p : A → Prop`, and constants `dec : A → Prop`, `yes : ∀ x, dec x → p x` and `no : ∀ x, p x → dec x`. The
program computes `dec x` to `∀ P : Prop, P → P` or to `∀ P : Prop, P`. -/
structure SubSpec where
  p : Lean.Expr
  dec : Name
  yes : Name
  no : Name

/-- **The types of data** with the Lean type `X`. A subtype has the Lean predicate `Q` and an element. -/
inductive DTy : Type → Type 1
  | nat : DTy ℕ
  | bool : DTy Bool
  | list {X : Type} (a : DTy X) : DTy (List X)
  | prod {X Y : Type} (a : DTy X) (b : DTy Y) : DTy (X × Y)
  | sub {X : Type} (a : DTy X) (s : SubSpec) (Q : X → Prop) (x0 : {x // Q x}) : DTy {x // Q x}

def DTy.dflt : {X : Type} → DTy X → X
  | _, .nat => 0
  | _, .bool => false
  | _, .list _ => .nil
  | _, .prod a b => (a.dflt, b.dflt)
  | _, .sub _ _ _ x0 => x0

/-- The inductive types that occur. -/
def DTy.heads : {X : Type} → DTy X → List Name
  | _, .nat => ``Nat :: .nil
  | _, .bool => ``Bool :: .nil
  | _, .list a => ``List :: a.heads
  | _, .prod a b => ``Prod :: (a.heads ++ b.heads)
  | _, .sub a _ _ _ => ``Subtype :: a.heads

/-- The constructors of the inductive types that occur, in order: the name, the emitted order of the fields, and the marks of all
arguments. -/
def ctorsOf (T : Name) : List (Name × List Nat × List Bool) :=
  if T = ``Nat then (``Nat.zero, .nil, .nil) :: (``Nat.succ, 0 :: .nil, false :: .nil) :: .nil
  else if T = ``Bool then (``Bool.false, .nil, .nil) :: (``Bool.true, .nil, .nil) :: .nil
  else if T = ``List then (``List.nil, .nil, true :: .nil) :: (``List.cons, 0 :: 1 :: .nil, true :: false :: false :: .nil) :: .nil
  else if T = ``Prod then (``Prod.mk, 0 :: 1 :: .nil, true :: true :: false :: false :: .nil) :: .nil
  else if T = ``Subtype then (``Subtype.mk, 0 :: 1 :: .nil, true :: true :: false :: true :: .nil) :: .nil
  else .nil

section re
variable (ids : Name → InductiveId)

/-- The realizers, with the emitted names `ids` of the inductive types. The parameters of constructors and the proofs are open. -/
def DTy.re : {X : Type} → DTy X → X → LBTerm → Prop
  | _, .nat => fun k w => w = numLB (ids ``Nat) k
  | _, .bool => boolRe ⟨ids ``Bool, 0, 0, .nil⟩ ⟨ids ``Bool, 1, 0, .nil⟩
  | _, .list a => listRe a.re ⟨ids ``List, 0, 1, .nil⟩ ⟨ids ``List, 1, 1, 0 :: 1 :: .nil⟩
  | _, .prod a b => prodRe a.re b.re ⟨ids ``Prod, 0, 2, 0 :: 1 :: .nil⟩
  | _, .sub a _ _ _ => subRe a.re ⟨ids ``Subtype, 0, 2, 0 :: 1 :: .nil⟩

def listBox {Y : Type} (i : InductiveId) (bx : Y → LBTerm) : List Y → LBTerm
  | .nil => .app (.construct i 0 .nil) .box
  | .cons y l => .app (.app (.app (.construct i 1 .nil) .box) (bx y)) (listBox i bx l)

/-- **The canonical realizer**: the parameters and the proofs are `□`. -/
def DTy.box : {X : Type} → DTy X → X → LBTerm
  | _, .nat => numLB (ids ``Nat)
  | _, .bool => fun b => .construct (ids ``Bool) b.toNat .nil
  | _, .list a => listBox (ids ``List) a.box
  | _, .prod a b => fun p => .app (.app (.app (.app (.construct (ids ``Prod) 0 .nil) .box) .box) (a.box p.1)) (b.box p.2)
  | _, .sub a _ _ _ => fun x => .app (.app (.app (.app (.construct (ids ``Subtype) 0 .nil) .box) .box) (a.box x.1)) .box

theorem DTy.re_box : ∀ {X : Type} (a : DTy X) (x : X), a.re ids x (a.box ids x)
  | _, .nat, _ => rfl
  | _, .bool, false => ⟨.nil, rfl, rfl⟩
  | _, .bool, true => ⟨.nil, rfl, rfl⟩
  | _, .list a, l => by
    show listRe _ _ _ l (listBox _ _ l)
    induction l with
    | nil => exact ⟨.box :: .nil, rfl, rfl⟩
    | cons y l ih => exact ⟨.box :: .nil, _, _, rfl, rfl, a.re_box y, ih⟩
  | _, .prod a b, p => ⟨.box :: .box :: .nil, _, _, rfl, rfl, a.re_box p.1, b.re_box p.2⟩
  | _, .sub a _ _ _, x => ⟨.box :: .box :: .nil, _, _, rfl, rfl, a.re_box x.1⟩

/-- **Without the condition on slots there are several realizers**: `List.nil` with any term in the slot of the parameter. -/
theorem DTy.re_two {X : Type} (a : DTy X) (t : LBTerm) : (DTy.list a).re ids .nil (.app (.construct (ids ``List) 0 .nil) t) := ⟨t :: .nil, rfl, rfl⟩

/-- So exactness without the condition on slots is false for lists. -/
theorem DTy.not_exact {X : Type} (a : DTy X) : ¬ ∀ (x : List X) (w : LBTerm), (DTy.list a).re ids x w → w = (DTy.list a).box ids x := fun h => by
  have := h .nil _ (DTy.re_two ids a (.bvar 0))
  simp [DTy.box, listBox] at this

/-- It is false for a subtype too, by the slot of the proof alone. -/
theorem DTy.not_exact_sub {X : Type} (a : DTy X) (s : SubSpec) (Q : X → Prop) (x0 : {x // Q x}) :
    ¬ ∀ (x : {x // Q x}) (w : LBTerm), (DTy.sub a s Q x0).re ids x w → w = (DTy.sub a s Q x0).box ids x := fun h => by
  have := h x0 _ ⟨.box :: .box :: .nil, _, .bvar 0, rfl, rfl, a.re_box ids x0.1⟩
  simp [DTy.box, ctorTerm, mkApps] at this

/-- The marks `F` have the parameters of the constructors of `T`. -/
def MarksAt (F : SlotFlags) (T : Name) : Prop := ∀ (j : ℕ) c, (ctorsOf T)[j]? = some c → F (ids T) j = c.2.2

variable {ids} {F : SlotFlags}

theorem isBoxT_eq {t : LBTerm} (h : isBoxT t = true) : t = .box := by cases t <;> simp [isBoxT] at h; rfl

/-- **A realizer with `□` in the marked slots is the canonical one.** -/
theorem DTy.exact : ∀ {X : Type} (a : DTy X), (∀ T ∈ a.heads, MarksAt ids F T) → ∀ (x : X) (w : LBTerm), a.re ids x w → slotsB F w .nil = true →
    w = a.box ids x
  | _, .nat, _, _, _, h, _ => h
  | _, .bool, _, false, _, ⟨tps, h1, h2⟩, _ => by obtain rfl := List.length_eq_zero_iff.1 h1; exact h2
  | _, .bool, _, true, _, ⟨tps, h1, h2⟩, _ => by obtain rfl := List.length_eq_zero_iff.1 h1; exact h2
  | _, .list a, hF, l, w, h, hs => by
    have h0 := hF ``List (by simp [DTy.heads]) 0 _ rfl
    have h1 := hF ``List (by simp [DTy.heads]) 1 _ rfl
    have ih := a.exact fun T hT => hF T (by simp [DTy.heads, hT])
    change listRe _ _ _ l w at h
    show w = listBox _ _ l
    induction l generalizing w with
    | nil =>
      obtain ⟨tps, h2, rfl⟩ := h
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 h2
      have hs := (slotsB_mkApps (as := p :: .nil).1 hs).1
      simp only [slotsB, h0] at hs
      simp [marksB] at hs
      rw [isBoxT_eq hs]; rfl
    | cons y l ihl =>
      obtain ⟨tps, x, z, h2, rfl, h3, h4⟩ := h
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 h2
      obtain ⟨hs, hs'⟩ := slotsB_mkApps (as := p :: x :: z :: .nil).1 hs
      simp only [slotsB, h1] at hs
      simp [marksB] at hs
      obtain rfl := isBoxT_eq hs
      obtain rfl := ih _ _ h3 (hs' _ (by simp))
      obtain rfl := ihl _ (hs' _ (by simp)) h4
      rfl
  | _, .prod a b, hF, p, w, h, hs => by
    obtain ⟨tps, x, y, h2, h3, h4, h5⟩ : prodRe _ _ _ p w := h
    have h0 := hF ``Prod (by simp [DTy.heads]) 0 _ rfl
    subst h3
    obtain ⟨q, r, rfl⟩ := List.length_eq_two.1 h2
    obtain ⟨hs, hs'⟩ := slotsB_mkApps (as := q :: r :: x :: y :: .nil).1 hs
    simp only [slotsB, h0] at hs
    simp [marksB] at hs
    obtain rfl := isBoxT_eq hs.1
    obtain rfl := isBoxT_eq hs.2
    obtain rfl := a.exact (fun T hT => hF T (by simp [DTy.heads, hT])) _ _ h4 (hs' _ (by simp))
    obtain rfl := b.exact (fun T hT => hF T (by simp [DTy.heads, hT])) _ _ h5 (hs' _ (by simp))
    rfl
  | _, .sub a _ _ _, hF, p, w, h, hs => by
    obtain ⟨tps, x, y, h2, h3, h4⟩ : subRe _ _ p w := h
    have h0 := hF ``Subtype (by simp [DTy.heads]) 0 _ rfl
    subst h3
    obtain ⟨q, r, rfl⟩ := List.length_eq_two.1 h2
    obtain ⟨hs, hs'⟩ := slotsB_mkApps (as := q :: r :: x :: y :: .nil).1 hs
    simp only [slotsB, h0] at hs
    simp [marksB] at hs
    obtain rfl := isBoxT_eq hs.1
    obtain rfl := isBoxT_eq hs.2.1
    obtain rfl := isBoxT_eq hs.2.2
    obtain rfl := a.exact (fun T hT => hF T (by simp [DTy.heads, hT])) _ _ h4 (hs' _ (by simp))
    rfl

/-- The canonical realizer has `□` in the marked slots. -/
theorem DTy.slots_box : ∀ {X : Type} (a : DTy X), (∀ T ∈ a.heads, MarksAt ids F T) → ∀ x : X, slotsB F (a.box ids x) .nil = true
  | _, .nat, hF, k => by
    have h0 := hF ``Nat (by simp [DTy.heads]) 0 _ rfl
    have h1 := hF ``Nat (by simp [DTy.heads]) 1 _ rfl
    show slotsB F (numLB _ k) .nil = true
    induction k with
    | zero => simp [numLB, slotsB, h0, marksB]
    | succ k ih => simp [numLB, slotsB, h1, marksB, ih]
  | _, .bool, hF, false => by have h0 := hF ``Bool (by simp [DTy.heads]) 0 _ rfl; simp [DTy.box, slotsB, h0, marksB]
  | _, .bool, hF, true => by have h0 := hF ``Bool (by simp [DTy.heads]) 1 _ rfl; simp [DTy.box, slotsB, h0, marksB]
  | _, .list a, hF, l => by
    have h0 := hF ``List (by simp [DTy.heads]) 0 _ rfl
    have h1 := hF ``List (by simp [DTy.heads]) 1 _ rfl
    have ih := a.slots_box fun T hT => hF T (by simp [DTy.heads, hT])
    show slotsB F (listBox _ _ l) .nil = true
    induction l with
    | nil => simp [listBox, slotsB, h0, marksB, isBoxT]
    | cons y l ihl => simp [listBox, slotsB, h1, marksB, isBoxT, ih, ihl]
  | _, .prod a b, hF, p => by
    have h0 := hF ``Prod (by simp [DTy.heads]) 0 _ rfl
    have h1 := a.slots_box fun T hT => hF T (by simp [DTy.heads, hT])
    have h2 := b.slots_box fun T hT => hF T (by simp [DTy.heads, hT])
    simp [DTy.box, slotsB, h0, marksB, isBoxT, h1, h2]
  | _, .sub a _ _ _, hF, p => by
    have h0 := hF ``Subtype (by simp [DTy.heads]) 0 _ rfl
    have h1 := a.slots_box fun T hT => hF T (by simp [DTy.heads, hT])
    simp [DTy.box, slotsB, h0, marksB, isBoxT, h1]

theorem DTy.box_inj : ∀ {X : Type} (a : DTy X) (x y : X), a.box ids x = a.box ids y → x = y
  | _, .nat, _, _, h => numLB_inj h
  | _, .bool, x, y, h => by cases x <;> cases y <;> simp [DTy.box] at h <;> rfl
  | _, .list a, x, y, h => by
    change listBox _ _ x = listBox _ _ y at h
    induction x generalizing y with
    | nil => cases y <;> simp [listBox] at h; rfl
    | cons b l ih =>
      cases y with
      | nil => simp [listBox] at h
      | cons c l' =>
        simp only [listBox, LBTerm.app.injEq, true_and] at h
        rw [a.box_inj _ _ h.1, ih _ h.2]
  | _, .prod a b, x, y, h => by
    simp only [DTy.box, LBTerm.app.injEq, true_and] at h
    exact Prod.ext (a.box_inj _ _ h.1) (b.box_inj _ _ h.2)
  | _, .sub a _ _ _, x, y, h => by
    simp only [DTy.box, LBTerm.app.injEq, true_and, and_true] at h
    exact Subtype.ext (a.box_inj _ _ h)

/-- **From realizers with open parameters to the canonical ones**, for a function between types of data. The program passes the check of the slots,
so its results do, since evaluation keeps them. -/
theorem exact_fn {ι : Type} {X : ι → Type} {ts : ∀ i, DTy (X i)} (hF : ∀ i, ∀ T ∈ (ts i).heads, MarksAt ids F T) {ρ : RParams}
    (hfl : ρ.fl = defaultFlags) (hpl : NaturalModel.SetModel.Real.Plain ρ) {tb : LBTerm} (hl : slotsEnv F ρ.lenv = true)
    (ht : slotsB F tb .nil = true) {i j : ι} {f : X i → X j} (h : CompR ρ (Rz ρ (X := X) (fun i => (ts i).re ids) (.arr (.data i) (.data j)) f) tb) :
    CompR ρ (Rz ρ (X := X) (fun i x w => w = (ts i).box ids x) (.arr (.data i) (.data j)) f) tb := by
  have hev : ∀ {t v}, Ev ρ t v → slotsB F t .nil = true → slotsB F v .nil = true := fun h h' => by
    rw [NaturalModel.SetModel.Real.Plain.ev hpl, hfl] at h
    exact (slots_eval hl rfl h).2 _ h'
  refine ⟨h.1, fun r hr => ⟨(h.2 r hr).1, (h.2 r hr).2.1, fun x v hv hx => ?_⟩⟩
  subst hx
  have C := (h.2 r hr).2.2 x _ hv ((ts i).re_box ids x)
  refine ⟨C.1, fun s hs => ⟨(C.2 s hs).1, ?_⟩⟩
  refine (ts j).exact (hF j) _ _ (C.2 s hs).2 (hev hs ?_)
  simp only [slotsB, Bool.and_eq_true]
  exact ⟨slotsB_any (hev hr ht) _, (ts i).slots_box (hF i) x⟩

/-! ### `Fin`: the parameter is a number -/

/-- The realizers of `Fin n`, with the emitted constructor `i`: the slots of the parameter `n` and of the proof are open. -/
def finRe (i iN : InductiveId) {n : ℕ} (x : Fin n) (w : LBTerm) : Prop :=
  ∃ p q : LBTerm, w = .app (.app (.app (.construct i 0 .nil) p) (numLB iN x)) q

/-- **For `Fin` the condition on slots is not sufficient.** The marks of `Fin.mk` are those that the declared types give: `n : Nat` and `val : Nat` have
none, the proof has one. An element has two realizers that satisfy the condition: they differ in the slot of `n`. -/
theorem fin_not_exact (i iN : InductiveId) (hi : i ≠ iN) {n : ℕ} (x : Fin n) :
    ∃ (F : SlotFlags) (w w' : LBTerm), F i 0 = false :: false :: true :: .nil ∧ finRe i iN x w ∧ finRe i iN x w' ∧ slotsB F w .nil = true ∧
      slotsB F w' .nil = true ∧ w ≠ w' := by
  let F : SlotFlags := fun j c => if j = i then false :: false :: true :: .nil else .nil
  have hn : ∀ k, slotsB F (numLB iN k) .nil = true := fun k => by
    induction k with
    | zero => simp [numLB, slotsB, F, hi.symm, marksB]
    | succ k ih => simp [numLB, slotsB, F, hi.symm, marksB, ih]
  refine ⟨F, _, _, by simp [F], ⟨.box, .box, rfl⟩, ⟨numLB iN n, .box, rfl⟩, ?_, ?_, ?_⟩
  · simp [slotsB, F, marksB, isBoxT, hn]
  · simp [slotsB, F, marksB, isBoxT, hn]
  · intro h
    simp only [LBTerm.app.injEq, true_and, and_true] at h
    cases n <;> simp [numLB] at h

/-- With the slot of `n` fixed, an element of `Fin n` has one realizer that satisfies the condition. -/
theorem fin_exact {F : SlotFlags} {i iN : InductiveId} (hF : F i 0 = false :: false :: true :: .nil) {n : ℕ} {x : Fin n} {p v q : LBTerm}
    (h : finRe i iN x (.app (.app (.app (.construct i 0 .nil) p) v) q)) (hs : slotsB F (.app (.app (.app (.construct i 0 .nil) p) v) q) .nil = true) :
    v = numLB iN x ∧ q = .box := by
  obtain ⟨p', q', h⟩ := h
  simp only [LBTerm.app.injEq, true_and] at h
  refine ⟨h.1.2, isBoxT_eq ?_⟩
  simp [slotsB, hF, marksB] at hs
  simp [hs]

end re

/-! ## The types in an environment -/

section env
variable {ζ : Sigs}

/-- The translations of the constants of a predicate. -/
structure SubHd (ζ : Sigs) where
  p : Metalean.Expr ζ 0 0
  dec : Metalean.Expr ζ 0 0
  yes : Metalean.Expr ζ 0 0
  no : Metalean.Expr ζ 0 0

/-- The heads of the inductive types that occur. -/
@[reducible] def DTy.Hd (ζ : Sigs) : {X : Type} → DTy X → Type
  | _, .nat => Head ζ (.inductive nSig)
  | _, .bool => Head ζ (.inductive bSig)
  | _, .list a => Head ζ (.inductive lSig) × a.Hd ζ
  | _, .prod a b => Head ζ (.inductive ppSig) × a.Hd ζ × b.Hd ζ
  | _, .sub a _ _ _ => Head ζ (.inductive subSig) × a.Hd ζ × SubHd ζ

/-- The inductive type `T` is the sort `s` of the block `η`, which is `blk`, and the environment binds its constructors in the order of `ctorsOf`. -/
structure HeadAt (E : Env ζ) (B : Binds ζ) (T : Name) {sg : IndSig} (blk : Inductive ζ sg) (η : Head ζ (.inductive sg)) (s : Fin sg.nsorts) :
    Prop where
  ind : B T = some (.ind η s)
  block : (E.get η).block = blk
  ctor : ∀ (j : Fin (sg.nctors s)) c, (ctorsOf T)[j.val]? = some c → B c.1 = some (.ctor η s j c.2.1)

/-- The type of data. -/
def DTy.data (ids : Name → InductiveId) : {X : Type} → (a : DTy X) → a.Hd ζ → Data ζ X
  | _, .nat, η => natData η (ids ``Nat)
  | _, .bool, η => ⟨mB η, boolLit η, boolRe ⟨ids ``Bool, 0, 0, .nil⟩ ⟨ids ``Bool, 1, 0, .nil⟩⟩
  | _, .list a, h => ⟨listT (a.data ids h.2) h.1, listLit (a.data ids h.2) h.1,
      listRe (a.data ids h.2).re ⟨ids ``List, 0, 1, .nil⟩ ⟨ids ``List, 1, 1, 0 :: 1 :: .nil⟩⟩
  | _, .prod a b, h => ⟨prodT (a.data ids h.2.1) (b.data ids h.2.2) h.1, prodLit (a.data ids h.2.1) (b.data ids h.2.2) h.1,
      prodRe (a.data ids h.2.1).re (b.data ids h.2.2).re ⟨ids ``Prod, 0, 2, 0 :: 1 :: .nil⟩⟩
  | _, .sub a _ _ _, h => ⟨subT (a.data ids h.2.1) h.1 h.2.2.p,
      subLit (a.data ids h.2.1) h.1 h.2.2.p fun y => .app (.app h.2.2.yes ((a.data ids h.2.1).lit y)) verumI,
      subRe (a.data ids h.2.1).re ⟨ids ``Subtype, 0, 2, 0 :: 1 :: .nil⟩⟩

theorem DTy.data_re {ids : Name → InductiveId} : ∀ {X : Type} (a : DTy X) (h : a.Hd ζ), (a.data ids h).re = a.re ids
  | _, .nat, _ => rfl
  | _, .bool, _ => rfl
  | _, .list a, h => by simp only [DTy.data, DTy.re, a.data_re]
  | _, .prod a b, h => by simp only [DTy.data, DTy.re, a.data_re, b.data_re]
  | _, .sub a _ _ _, h => by simp only [DTy.data, DTy.re, a.data_re]

/-- The environment binds `c` to a constant. -/
def cstB (B : Binds ζ) (c : Name) : Bool := match B c with
  | some (.const _) => true
  | _ => false

/-- `k` are the translations of the constants of `s`, at their types over the type `T`. -/
structure SubAt (E : Env ζ) (B : Binds ζ) (s : SubSpec) (T : Metalean.Expr ζ 0 0) (k : SubHd ζ) : Prop where
  p : TrM E B .nil .nil .nil s.p k.p
  dec : TrM E B .nil .nil .nil (.const s.dec .nil) k.dec
  yes : TrM E B .nil .nil .nil (.const s.yes .nil) k.yes
  no : TrM E B .nil .nil .nil (.const s.no .nil) k.no
  p_ty : E[.nil] ⊢ k.p : .forallE T (.sort .zero)
  dec_ty : E[.nil] ⊢ k.dec : .forallE T (.sort .zero)
  yes_ty : E[.nil] ⊢ k.yes : impTy T k.dec k.p
  no_ty : E[.nil] ⊢ k.no : impTy T k.p k.dec
  cst : (cstB B s.dec && cstB B s.yes) = true

/-- The environment has the blocks of the kernel at these heads, and the constants of the predicates. -/
def DTy.At (ids : Name → InductiveId) (E : Env ζ) (B : Binds ζ) : {X : Type} → (a : DTy X) → a.Hd ζ → Prop
  | _, .nat, η => HeadAt E B ``Nat nBlock η 0
  | _, .bool, η => HeadAt E B ``Bool bBlock η 0
  | _, .list a, h => HeadAt E B ``List lBlock h.1 0 ∧ a.At ids E B h.2
  | _, .prod a b, h => HeadAt E B ``Prod prBlock h.1 0 ∧ a.At ids E B h.2.1 ∧ b.At ids E B h.2.2
  | _, .sub a s _ _, h => HeadAt E B ``Subtype subBlock h.1 0 ∧ a.At ids E B h.2.1 ∧ SubAt E B s (a.data ids h.2.1).T h.2.2

/-- **The source decides the predicates of the subtypes**, as their Lean predicates. -/
def DTy.Dec (ids : Name → InductiveId) (E : Env ζ) : {X : Type} → (a : DTy X) → a.Hd ζ → Prop
  | _, .nat, _ => True
  | _, .bool, _ => True
  | _, .list a, h => a.Dec ids E h.2
  | _, .prod a b, h => a.Dec ids E h.2.1 ∧ b.Dec ids E h.2.2
  | _, .sub a _ Q _, h => a.Dec ids E h.2.1 ∧
      (∀ y, Q y → E[.nil] ⊢ .app h.2.2.dec ((a.data ids h.2.1).lit y) ≡ verum : .sort .zero) ∧
      ∀ y, ¬ Q y → E[.nil] ⊢ .app h.2.2.dec ((a.data ids h.2.1).lit y) ≡ falsum : .sort .zero

variable {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- The block of `T` has the emitted names `ids T` with the constructors `ctorsOf T`, and λ□ declares it. -/
def Named (B : Binds ζ) (N : Names ζ) (A : AllowG ζ) (ids : Name → InductiveId) (T : Name) : Prop :=
  ∀ {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}, B T = some (.ind η s) →
    (∀ z, A.cas η z) ∧ (∀ z, A.ctor η z) ∧ ∀ (j : ℕ) c, (ctorsOf T)[j]? = some c → N.ctor η s.val j = ⟨ids T, j, ι.nparams, c.2.1⟩

/-- **Each type of `DTy` is a type of data.** -/
theorem DTy.ok (hE : EnvWF E) {N : Names ζ} {A : AllowG ζ} {ids : Name → InductiveId} : ∀ {X : Type} (a : DTy X) (h : a.Hd ζ), a.At ids E B h →
    a.Dec ids E h → (∀ T ∈ a.heads, Named B N A ids T) → (a.data ids h).OK.{u} E N A
  | _, .nat, η, hat, _, hn => by
    obtain ⟨h1, h2, h3⟩ := hn _ (by simp [DTy.heads]) hat.1
    exact natData_ok hE hat.2 (h3 0 _ rfl) (h3 1 _ rfl) h1 h2
  | _, .bool, η, hat, _, hn => by
    obtain ⟨h1, h2, h3⟩ := hn _ (by simp [DTy.heads]) hat.1
    exact boolData_ok hE hat.2 h1 h2 (h3 0 _ rfl) (h3 1 _ rfl) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | _, .list a, h, hat, hd, hn => by
    obtain ⟨h1, h2, h3⟩ := hn _ (by simp [DTy.heads]) hat.1.1
    exact listData_ok _ _ hE hat.1.2 (a.ok hE h.2 hat.2 hd fun T hT => hn T (by simp [DTy.heads, hT])) h1 h2 (h3 0 _ rfl) (h3 1 _ rfl)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | _, .prod a b, h, hat, hd, hn => by
    obtain ⟨h1, h2, h3⟩ := hn _ (by simp [DTy.heads]) hat.1.1
    exact prodData_ok _ _ _ hE hat.1.2 (a.ok hE h.2.1 hat.2.1 hd.1 fun T hT => hn T (by simp [DTy.heads, hT]))
      (b.ok hE h.2.2 hat.2.2 hd.2 fun T hT => hn T (by simp [DTy.heads, hT])) (a.dflt, b.dflt) h1 h2 (h3 0 _ rfl) rfl
  | _, .sub a s Q x0, h, hat, hd, hn => by
    obtain ⟨h1, h2, h3⟩ := hn _ (by simp [DTy.heads]) hat.1.1
    have ha := a.ok hE h.2.1 hat.2.1 hd.1 fun T hT => hn T (by simp [DTy.heads, hT])
    exact subData_ok _ _ _ hE hat.1.2 ha hat.2.2.p_ty (fun y hy => sub_yes hat.2.2.yes_ty (ha.lit y) (hd.2.1 y hy))
      (fun y hy => sub_no hat.2.2.no_ty (ha.lit y) (hd.2.2 y hy)) x0 h1 h2 (h3 0 _ rfl) rfl

end env
end KleeneReal
