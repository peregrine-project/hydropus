import Middle.Inline.Arr.Cut

/-!
# The functions on lists: their trees and what they compute

The trees (`T`) of the functions on lists that stand for the array functions, as the front compiles them, and a theorem for each: what it returns.
`Ns` has the names that the front chose: the closure for an erased argument, and the constructors. The constructors have no type parameters: the front
removes them (`dpProgK`).

Every function reads its number and its list. So a call with an erased value or a string at such a place does not return (`Inert`).
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront

namespace Middle.Inline.Arr

/-- The names of the front: the closure of `box`, and the constructors of `[]` and `::`, of `false` and `true`, and of the structures with one field that
the primitive types are in Lean (`tys`). `reps` are the representations of the primitive types. -/
structure Ns where
  reps : List Rep
  tys : List (Name × CtorInfo)
  bx : Name
  cn : CtorInfo
  cc : CtorInfo
  cf : CtorInfo
  ct : CtorInfo
  deriving DecidableEq

/-- The tags of the constructors. -/
def Ns.ok (N : Ns) : Prop := N.cn.cidx = 0 ∧ N.cc.cidx = 1 ∧ N.cf.cidx = 0 ∧ N.ct.cidx = 1

instance (N : Ns) : Decidable N.ok := inferInstanceAs (Decidable (_ ∧ _))

/-! ## The values -/

/-- A list. -/
def Ns.L (N : Ns) : List IVal → IVal
  | [] => .ctor N.cn [] []
  | u :: us => .ctor N.cc [u, N.L us] []

/-- The constructor of the structure `t`. -/
def Ns.c (N : Ns) (t : Name) : CtorInfo := (N.tys.lookup t).getD { name := t, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- The value `v` in the structures `ts`, the outermost first. -/
def Ns.wrap (N : Ns) (ts : List Name) (v : IVal) : IVal := ts.foldr (fun t v => .ctor (N.c t) [v] []) v

/-- **The values of the primitive types in the program with Lean's definitions**: the list of the contents in the structures of the type. -/
def Ns.enc (N : Ns) : Enc where
  obj o us := N.wrap (repAt N.reps o).nest (N.L us)
  ctor o us := by
    cases (repAt N.reps o).nest with
    | nil => cases us <;> exact ⟨_, _, _, rfl⟩
    | cons t ts => exact ⟨_, _, _, rfl⟩

/-- An object with the representation `r` in the program with Lean's definitions. -/
theorem psi_rep (N : Ns) (r : Rep) [h : Knows N.reps r] (ho : opN r.tag = true) (us : List IVal) :
    psi N.enc (.pap r.tag us) = N.wrap r.nest (N.L (us.map (psi N.enc))) := by
  rw [psi_opq _ ho]; simp only [Ns.enc, h.eq]

/-! ### Arrays -/

/-- **The representation of `Array`**: the object owns its elements. -/
def arrR : Rep := ⟨arrN, none, [``Array]⟩

abbrev Ns.ca (N : Ns) : CtorInfo := N.c ``Array
/-- An array of the program with lists. -/
def Ns.A (N : Ns) (us : List IVal) : IVal := .ctor N.ca [N.L us] []

theorem psi_A (N : Ns) [Knows N.reps arrR] (us : List IVal) : psi N.enc (.pap arrN us) = N.A (us.map (psi N.enc)) :=
  psi_rep N arrR opN_arr us

/-! ## The trees

The variables of a tree are first the parameters, in the order given in the comment, then the `let`s. `h` is the function itself. -/

section
variable (N : Ns) (h : Name)
open Ar (v)

/-- `match x with | 0 => B | n + 1 => A`. The front compares twice. `l` is the number of variables; the branches have 3 more. -/
def ncase (l : Nat) (x : Ar) (A B : T) : T :=
  .bind (.nat 0) <| .bind (.call ``Nat.beq [x, v l]) <| .ite (v (l + 1))
    (.bind (.ctor N.cf []) (.ite (v (l + 2)) A B)) (.bind (.ctor N.ct []) (.ite (v (l + 2)) A B))

/-- `l ++ [x]`: list, element. -/
def tSnoc : T := .ite (v 0)
  (.bind (.ctor N.cc [v 1, v 0]) <| .ret (v 2))
  (.bind (.proj 0 (v 0)) <| .bind (.proj 1 (v 0)) <| .bind (.call h [v 3, v 1]) <| .bind (.ctor N.cc [v 2, v 4]) <| .ret (v 5))

/-- The length: list. -/
def tLen : T := .ite (v 0) (.bind (.nat 0) <| .ret (v 1))
  (.bind (.proj 1 (v 0)) <| .bind (.call h [v 1]) <| .bind (.nat 1) <| .bind (.call ``Nat.add [v 2, v 3]) <| .ret (v 4))

/-- The element: number, list. Out of bounds it does not return. -/
def tGetI : T := ncase N 2 (v 0)
  (.bind (.nat 1) <| .bind (.call ``Nat.sub [v 0, v 5]) <| .ite (v 1)
    (.bind (.nat 1) <| .bind (.call ``Nat.add [v 6, v 7]) <| .bind (.pap N.bx []) <| .bind (.call h [v 8, v 1]) <| .ret (v 10))
    (.bind (.proj 1 (v 1)) <| .bind (.pap N.bx []) <| .bind (.call h [v 6, v 7]) <| .ret (v 9)))
  (.ite (v 1) (.bind (.nat 0) <| .bind (.pap N.bx []) <| .bind (.call h [v 5, v 1]) <| .ret (v 7))
    (.bind (.proj 0 (v 1)) <| .ret (v 5)))

/-- A new element at a position: number, element, list. -/
def tSet : T := ncase N 3 (v 0)
  (.bind (.nat 1) <| .bind (.call ``Nat.sub [v 0, v 6]) <| .ite (v 2) (.ret (v 2)) <|
    .bind (.proj 0 (v 2)) <| .bind (.proj 1 (v 2)) <| .bind (.call h [v 7, v 1, v 9]) <| .bind (.ctor N.cc [v 8, v 10]) <| .ret (v 11))
  (.ite (v 2) (.ret (v 2)) (.bind (.proj 1 (v 2)) <| .bind (.ctor N.cc [v 1, v 6]) <| .ret (v 7)))

/-- Without the last element: list. -/
def tPop : T := .ite (v 0) (.ret (v 0))
  (.bind (.proj 0 (v 0)) <| .bind (.proj 1 (v 0)) <| .ite (v 2) (.ret (v 2)) <| .bind (.call h [v 2]) <|
    .bind (.ctor N.cc [v 1, v 3]) <| .ret (v 4))

/-- `n` times the element: number, element. -/
def tRep : T := ncase N 2 (v 0)
  (.bind (.nat 1) <| .bind (.call ``Nat.sub [v 0, v 5]) <| .bind (.call h [v 6, v 1]) <|
    .bind (.ctor N.cc [v 1, v 7]) <| .ret (v 8))
  (.bind (.ctor N.cn []) <| .ret (v 5))

/-- `l ++ l'`: the two lists. -/
def tApp : T := .ite (v 0) (.ret (v 1))
  (.bind (.proj 0 (v 0)) <| .bind (.proj 1 (v 0)) <| .bind (.call h [v 3, v 1]) <| .bind (.ctor N.cc [v 2, v 4]) <| .ret (v 5))

/-- The first elements: number, list. -/
def tTake : T := ncase N 2 (v 0)
  (.bind (.nat 1) <| .bind (.call ``Nat.sub [v 0, v 5]) <| .ite (v 1) (.ret (v 1)) <|
    .bind (.proj 0 (v 1)) <| .bind (.proj 1 (v 1)) <| .bind (.call h [v 6, v 8]) <| .bind (.ctor N.cc [v 7, v 9]) <| .ret (v 10))
  (.bind (.ctor N.cn []) <| .ret (v 5))

/-! The array functions; `h` is the function on lists that they call. -/

/-- array, element -/
def oPush : T := .bind (.proj 0 (v 0)) <| .bind (.call h [v 2, v 1]) <| .bind (.ctor N.ca [v 3]) <| .ret (v 4)
/-- array -/
def oSize : T := .bind (.proj 0 (v 0)) <| .bind (.call h [v 1]) <| .ret (v 2)
/-- instance of `Inhabited`, array, number; `h` drops elements -/
def oGetD : T := .bind (.proj 0 (v 0)) <| .bind (.proj 0 (v 1)) <| .bind (.call h [v 2, v 4]) <|
  .ite (v 5) (.ret (v 3)) (.bind (.proj 0 (v 5)) <| .ret (v 6))
/-- default value, array, number; `h` drops elements -/
def oGetV : T := .bind (.proj 0 (v 1)) <| .bind (.call h [v 2, v 3]) <| .ite (v 4) (.ret (v 0)) (.bind (.proj 0 (v 4)) <| .ret (v 5))
/-- array, number -/
def oGetI : T := .bind (.proj 0 (v 0)) <| .bind (.pap N.bx []) <| .bind (.call h [v 1, v 2]) <| .ret (v 4)
/-- array, number, element -/
def oSet : T := .bind (.proj 0 (v 0)) <| .bind (.call h [v 1, v 2, v 3]) <| .bind (.ctor N.ca [v 4]) <| .ret (v 5)
/-- array -/
def oPop : T := .bind (.proj 0 (v 0)) <| .bind (.call h [v 1]) <| .bind (.ctor N.ca [v 2]) <| .ret (v 3)
/-- number, element -/
def oRep : T := .bind (.call h [v 0, v 1]) <| .bind (.ctor N.ca [v 2]) <| .ret (v 3)
def oEmpty : T := .bind (.ctor N.cn []) <| .bind (.ctor N.ca [v 0]) <| .ret (v 1)

/-! `getInternal` of the front `.kernel`: the first element of the list without its first elements. -/

/-- The list without its first elements: number, list. -/
def tDrop : T := ncase N 2 (v 0)
  (.bind (.nat 1) <| .bind (.call ``Nat.sub [v 0, v 5]) <| .ite (v 1) (.ret (v 1)) <|
    .bind (.proj 1 (v 1)) <| .bind (.call h [v 6, v 7]) <| .ret (v 8))
  (.ret (v 1))
/-- The first element: list. A case is a closure that waits for the proof: `k₀` for `[]`, `k₁` for the element. -/
def tHead (k₀ k₁ : Name) : T := .ite (v 0)
  (.bind (.pap k₀ []) <| .bind (.pap N.bx []) <| .bind (.call k₀ []) <| .ret (v 3))
  (.bind (.proj 0 (v 0)) <| .bind (.pap k₁ [v 1]) <| .bind (.pap N.bx []) <| .bind (.call k₁ [v 1]) <| .ret (v 4))
/-- The case that cannot happen: `f` does not return. -/
def tStop (f : Name) : T := .bind (.nat 0) <| .bind (.pap N.bx []) <| .bind (.call f [v 0]) <| .ret (v 2)
/-- `f` calls itself with the next number. -/
def tLoop (f : Name) : T := .bind (.nat 1) <| .bind (.call ``Nat.add [v 0, v 1]) <| .bind (.pap N.bx []) <| .bind (.call f [v 2]) <| .ret (v 4)
/-- array, number; `dr` drops elements, `hd` takes the first. -/
def oGetK (dr hd : Name) : T := .bind (.proj 0 (v 0)) <| .bind (.call dr [v 1, v 2]) <| .bind (.pap N.bx []) <| .bind (.call hd [v 3]) <| .ret (v 5)
end

/-! ## The builtins on numbers -/

/-- The builtins on numbers that the trees use. -/
def numOps : List Name := [``Nat.beq, ``Nat.sub, ``Nat.add, ``Nat.mod]

theorem numOps_natC : ∀ g ∈ numOps, g ∈ natPrimsC := by decide

/-- The program has these builtins, with their arguments in the usual order. -/
def natOK (P : IProg) (ord : Ord) : Prop := ∀ g ∈ numOps, P.decl? g = none ∧ ord.get g = none

variable {P : IProg} {ord : Ord} {N : Ns}

theorem nat_call {qs : List (Decl .impure)} (hN : natOK (progC qs) ord) {g : Name} (hg : g ∈ numOps) {n : Nat}
    {vs : List IVal} {w : IVal} (h : CallV (progC qs) ord n g vs w) : ∃ ar q, impurePrims false g = some (ar, q) ∧ q vs = some w := by
  obtain ⟨m, us, -, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := hN g hg
  simp only [view, h4, Option.some.injEq] at h2
  subst h2
  have hc := numOps_natC g hg
  cases m with
  | zero => simp [callDecl] at h1
  | succ m =>
  rw [callDecl_succ, h3] at h1
  simp only [progC, hc, ite_true] at h1
  split at h1
  · rename_i ar q hq
    split at h1
    · exact ⟨ar, q, hq, ofOption_ok h1⟩
    · cases h1
  · cases h1

variable {qs : List (Decl .impure)}

/-- A builtin on two numbers, as the table of λpure makes it. -/
def natF (f : Nat → Nat → Val) : Nat × (List IVal → Option IVal) :=
  ofMono ((nat2 f).1, fun vs => ((nat2 f).2 vs).map fun | .ctor ``Decidable.intro [_, b, _] => b | v => v)

theorem beq_eq : impurePrims false ``Nat.beq = some (natF fun a b => boolV (a == b)) := rfl
theorem sub_eq : impurePrims false ``Nat.sub = some (natF fun a b => .nat (a - b)) := rfl
theorem add_eq : impurePrims false ``Nat.add = some (natF fun a b => .nat (a + b)) := rfl

theorem natF_num {f : Nat → Nat → Val} {u : IVal} {k : Nat} {w : IVal} (h : (natF f).2 [u, .num k] = some w) : ∃ a, u = .num a := by
  cases u with
  | num a => exact ⟨a, rfl⟩
  | ctor i os sc =>
    cases hv : toMono? (.ctor i os sc) with
    | none => simp [natF, ofMono, hv] at h
    | some v =>
      have : ∃ c l, v = .ctor c l := by
        unfold toMono? at hv
        split at hv
        · cases ‹IVal.ctor i os sc = _›
        · cases ‹IVal.ctor i os sc = _›
        · cases ‹IVal.ctor i os sc = _›
        · split at hv
          · cases hv; exact ⟨_, _, rfl⟩
          · cases hv
        · cases hv
      obtain ⟨c, l, rfl⟩ := this
      have hk : toMono? (.num k) = some (.nat k) := rfl
      simp [natF, ofMono, hv, nat2, hk] at h
  | _ => simp [natF, ofMono, toMono?, nat2] at h

theorem beq_call (hN : natOK (progC qs) ord) {n k : Nat} {u w : IVal} (h : CallV (progC qs) ord n ``Nat.beq [u, .num k] w) :
    ∃ a, u = .num a ∧ tagOf w = some (if a = k then 1 else 0) := by
  obtain ⟨ar, q, h1, h2⟩ := nat_call hN (by decide) h
  cases beq_eq.symm.trans h1
  obtain ⟨a, rfl⟩ := natF_num h2
  refine ⟨a, rfl, ?_⟩
  by_cases hk : a = k
  · simp [toMono?, nat2, boolV, ofMono?, hk] at h2; subst h2; simp [tagOf, hk]
  · simp [toMono?, nat2, boolV, ofMono?, hk] at h2; subst h2; simp [tagOf, hk]

theorem sub_call (hN : natOK (progC qs) ord) {n a k : Nat} {w : IVal} (h : CallV (progC qs) ord n ``Nat.sub [.num a, .num k] w) :
    w = .num (a - k) := by
  obtain ⟨ar, q, h1, h2⟩ := nat_call hN (by decide) h
  cases sub_eq.symm.trans h1
  simpa [natF, ofMono, toMono?, nat2, ofMono?] using h2.symm

theorem add_call (hN : natOK (progC qs) ord) {n a k : Nat} {w : IVal} (h : CallV (progC qs) ord n ``Nat.add [.num a, .num k] w) :
    w = .num (a + k) := by
  obtain ⟨ar, q, h1, h2⟩ := nat_call hN (by decide) h
  cases add_eq.symm.trans h1
  simpa [natF, ofMono, toMono?, nat2, ofMono?] using h2.symm

theorem mod_eq : impurePrims false ``Nat.mod = some (natF fun a b => .nat (a % b)) := rfl

/-- The remainder. Its argument is a number, or the call does not return. -/
theorem mod_call (hN : natOK (progC qs) ord) {n k : Nat} {u w : IVal} (h : CallV (progC qs) ord n ``Nat.mod [u, .num k] w) :
    ∃ a, u = .num a ∧ w = .num (a % k) := by
  obtain ⟨ar, q, h1, h2⟩ := nat_call hN (by decide) h
  cases mod_eq.symm.trans h1
  obtain ⟨a, rfl⟩ := natF_num h2
  exact ⟨a, rfl, by simpa [natF, ofMono, toMono?, nat2, ofMono?] using h2.symm⟩

/-- The case distinction on a number. -/
theorem ncase_sem (hN : natOK (progC qs) ord) (hO : N.ok) {n : Nat} {vs : List IVal} {x : Ar} {A B : T} {u w : IVal}
    (hx : x.val vs = some u) (h : (ncase N vs.length x A B).Sem (CallV (progC qs) ord n) vs w) :
    ∃ a b c k, u = .num k ∧ ((k = 0 ∧ B.Sem (CallV (progC qs) ord n) (vs ++ [a, b, c]) w) ∨
      (k ≠ 0 ∧ A.Sem (CallV (progC qs) ord n) (vs ++ [a, b, c]) w)) := by
  obtain ⟨hn, hc, hf, ht⟩ := hO
  obtain ⟨a, rfl, b, ⟨us, h1, h2⟩, d, h3, h4⟩ := h
  have hx' := Ar.val_app hx [.num 0]
  rw [List.mapM_cons, hx'] at h1
  simp [Ar.val] at h1
  subst h1
  obtain ⟨k, rfl, h5⟩ := beq_call hN h2
  simp [Ar.val] at h3
  subst h3
  rcases h4 with ⟨h6, c, h7, d', h8, h9⟩ | ⟨h6, c, h7, d', h8, h9⟩
  · rw [h5] at h6
    have hk : k ≠ 0 := by intro hk; simp [hk] at h6
    obtain ⟨us, h10, rfl⟩ := h7
    simp [Ar.val] at h8
    subst h8
    refine ⟨.num 0, b, .ctor N.cf us [], k, rfl, .inr ⟨hk, ?_⟩⟩
    rcases h9 with h9 | h9
    · simpa using h9.2
    · simp [tagOf, hf] at h9
  · rw [h5] at h6
    have hk : k = 0 := by
      by_cases hk : k = 0
      · exact hk
      · simp [hk] at h6
    obtain ⟨us, h10, rfl⟩ := h7
    simp [Ar.val] at h8
    subst h8
    refine ⟨.num 0, b, .ctor N.ct us [], k, rfl, .inl ⟨hk, ?_⟩⟩
    rcases h9 with h9 | h9
    · simp [tagOf, ht] at h9
    · simpa using h9.2

/-! ## The functions on lists -/

theorem tag_nil (hO : N.ok) : tagOf (N.L []) = some 0 := by simp [Ns.L, tagOf, hO.1]
theorem tag_cons (hO : N.ok) (u : IVal) (us : List IVal) : tagOf (N.L (u :: us)) = some 1 := by simp [Ns.L, tagOf, hO.2.1]

@[simp] theorem fld_hd (u : IVal) (us : List IVal) : fld 0 (N.L (u :: us)) = some u := rfl
@[simp] theorem fld_tl (u : IVal) (us : List IVal) : fld 1 (N.L (u :: us)) = some (N.L us) := rfl

theorem snoc_ok (hO : N.ok) {fuel : Nat} {h : Name} (ht : treeO P ord fuel h = some (tSnoc N h)) : ∀ (n : Nat) (us : List IVal) (x w : IVal),
    CallV P ord n h [N.L us, x] w → w = N.L (us ++ [x]) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro us x w hc
  obtain ⟨m, hm, hs⟩ := cut_run ht hc
  cases us with
  | nil =>
    simp [tSnoc, T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs
    rw [← hs]; rfl
  | cons u us =>
    simp [tSnoc, T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
    obtain ⟨r, h1, h2⟩ := hs
    rw [← h2, ih m hm us x r h1]; rfl

theorem app_ok (hO : N.ok) {fuel : Nat} {h : Name} (ht : treeO P ord fuel h = some (tApp N h)) : ∀ (n : Nat) (us vs : List IVal) (w : IVal),
    CallV P ord n h [N.L us, N.L vs] w → w = N.L (us ++ vs) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro us vs w hc
  obtain ⟨m, hm, hs⟩ := cut_run ht hc
  cases us with
  | nil =>
    simp [tApp, T.Sem, Ar.val, tag_nil hO] at hs
    rw [← hs]; rfl
  | cons u us =>
    simp [tApp, T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
    obtain ⟨r, h1, h2⟩ := hs
    rw [← h2, ih m hm us vs r h1]; rfl

theorem take_ok (hN : natOK (progC qs) ord) (hO : N.ok) {fuel : Nat} {h : Name} (ht : treeO (progC qs) ord fuel h = some (tTake N h)) :
    ∀ (n : Nat) (u : IVal) (us : List IVal) (w : IVal), CallV (progC qs) ord n h [u, N.L us] w → ∃ k, u = .num k ∧ w = N.L (us.take k) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro u us w hc
  obtain ⟨m, hm, hs⟩ := cut_run ht hc
  obtain ⟨a, b, c, k, rfl, hs⟩ := ncase_sem hN hO (vs := [u, N.L us]) rfl hs
  refine ⟨k, rfl, ?_⟩
  rcases hs with ⟨rfl, hs⟩ | ⟨hk, hs⟩
  · simp [T.Sem, Op.Sem, Ar.val] at hs
    rw [← hs]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    cases us with
    | nil => simp [T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs; simp [hs]
    | cons u us =>
      simp [T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
      obtain ⟨r, h1, r', h2, h3⟩ := hs
      cases sub_call hN h1
      obtain ⟨k', h4, h5⟩ := ih m hm _ _ _ h2
      cases h4
      rw [← h3, h5]; rfl

theorem len_ok (hN : natOK (progC qs) ord) (hO : N.ok) {fuel : Nat} {h : Name} (ht : treeO (progC qs) ord fuel h = some (tLen h)) :
    ∀ (n : Nat) (us : List IVal) (w : IVal), CallV (progC qs) ord n h [N.L us] w → w = .num us.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro us w hc
  obtain ⟨m, hm, hs⟩ := cut_run ht hc
  cases us with
  | nil =>
    simp [tLen, T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs
    rw [← hs]; rfl
  | cons u us =>
    simp [tLen, T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
    obtain ⟨r, h1, h2⟩ := hs
    rw [ih m hm us r h1] at h2
    rw [add_call hN h2]; rfl

/-- A list without its first `k` elements is empty and there is no element `k`, or it begins with the element `k`. -/
theorem drop_cases (us : List IVal) (k : Nat) : (us.drop k = [] ∧ us[k]? = none) ∨ ∃ u l, us.drop k = u :: l ∧ us[k]? = some u := by
  have h : us[k]? = (us.drop k)[0]? := by rw [List.getElem?_drop, Nat.add_zero]
  rw [h]
  cases us.drop k with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons u l => exact .inr ⟨u, l, rfl, rfl⟩

theorem getI_ok (hN : natOK (progC qs) ord) (hO : N.ok) {fuel : Nat} {h : Name} (ht : treeO (progC qs) ord fuel h = some (tGetI N h)) :
    ∀ (n : Nat) (u : IVal) (us : List IVal) (w : IVal), CallV (progC qs) ord n h [u, N.L us] w → ∃ k, u = .num k ∧ us[k]? = some w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro u us w hc
  obtain ⟨m, hm, hs⟩ := cut_run ht hc
  obtain ⟨a, b, c, k, rfl, hs⟩ := ncase_sem hN hO (vs := [u, N.L us]) rfl hs
  refine ⟨k, rfl, ?_⟩
  rcases hs with ⟨rfl, hs⟩ | ⟨hk, hs⟩
  · cases us with
    | nil =>
      simp [T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs
      obtain ⟨k', h3, h4⟩ := ih m hm _ _ _ hs
      simp at h4
    | cons u us =>
      simp [T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
      simp [hs]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    cases us with
    | nil =>
      simp [T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs
      obtain ⟨r, -, r', -, h2⟩ := hs
      obtain ⟨k', h3, h4⟩ := ih m hm _ _ _ h2
      simp at h4
    | cons u us =>
      simp [T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
      obtain ⟨r, h1, h2⟩ := hs
      cases sub_call hN h1
      obtain ⟨k', h3, h4⟩ := ih m hm _ _ _ h2
      cases h3; simpa using h4

theorem drop_ok (hN : natOK (progC qs) ord) (hO : N.ok) {fuel : Nat} {h : Name} (ht : treeO (progC qs) ord fuel h = some (tDrop N h)) :
    ∀ (n : Nat) (u : IVal) (us : List IVal) (w : IVal), CallV (progC qs) ord n h [u, N.L us] w → ∃ k, u = .num k ∧ w = N.L (us.drop k) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro u us w hc
  obtain ⟨m, hm, hs⟩ := cut_run ht hc
  obtain ⟨a, b, c, k, rfl, hs⟩ := ncase_sem hN hO (vs := [u, N.L us]) rfl hs
  refine ⟨k, rfl, ?_⟩
  rcases hs with ⟨rfl, hs⟩ | ⟨hk, hs⟩
  · simp [T.Sem, Ar.val] at hs
    simp [hs]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    cases us with
    | nil => simp [T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs; simp [hs]
    | cons u us =>
      simp [T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
      obtain ⟨r, h1, h2⟩ := hs
      cases sub_call hN h1
      obtain ⟨k', h3, h4⟩ := ih m hm _ _ _ h2
      cases h3; simpa using h4

theorem loop_ok {fuel : Nat} {f : Name} (hf : treeO P ord fuel f = some (tLoop N f)) : ∀ (n : Nat) (u w : IVal), ¬ CallV P ord n f [u] w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro u w hc
  obtain ⟨m, hm, hs⟩ := cut_run hf hc
  simp [tLoop, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨r, -, hs⟩ := hs
  exact ih m hm _ _ hs

theorem head_ok (hO : N.ok) {fuel : Nat} {h k₀ k₁ f : Name} (ht : treeO P ord fuel h = some (tHead N k₀ k₁))
    (h0 : treeO P ord fuel k₀ = some (tStop N f)) (hf : treeO P ord fuel f = some (tLoop N f)) (h1 : treeO P ord fuel k₁ = some (.ret (.v 0)))
    {n : Nat} {us : List IVal} {w : IVal} (hc : CallV P ord n h [N.L us] w) : us[0]? = some w := by
  obtain ⟨m, -, hs⟩ := cut_run ht hc
  cases us with
  | nil =>
    simp [tHead, T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs
    obtain ⟨m', -, hs⟩ := cut_run h0 hs
    simp [tStop, T.Sem, Op.Sem, Ar.val] at hs
    exact (loop_ok hf _ _ _ hs).elim
  | cons u us =>
    simp [tHead, T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
    obtain ⟨m', -, hs⟩ := cut_run h1 hs
    simpa [T.Sem, Ar.val] using hs

theorem set_ok (hN : natOK (progC qs) ord) (hO : N.ok) {fuel : Nat} {h : Name} (ht : treeO (progC qs) ord fuel h = some (tSet N h)) :
    ∀ (n : Nat) (u x : IVal) (us : List IVal) (w : IVal), CallV (progC qs) ord n h [u, x, N.L us] w → ∃ k, u = .num k ∧ w = N.L (us.set k x) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro u x us w hc
  obtain ⟨m, hm, hs⟩ := cut_run ht hc
  obtain ⟨a, b, c, k, rfl, hs⟩ := ncase_sem hN hO (vs := [u, x, N.L us]) rfl hs
  refine ⟨k, rfl, ?_⟩
  rcases hs with ⟨rfl, hs⟩ | ⟨hk, hs⟩
  · cases us with
    | nil => simp [T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs; simp [hs]
    | cons u us =>
      simp [T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
      rw [← hs]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    cases us with
    | nil => simp [T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs; simp [hs]
    | cons u us =>
      simp [T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
      obtain ⟨r, h1, r', h2, h3⟩ := hs
      cases sub_call hN h1
      obtain ⟨k', h4, h5⟩ := ih m hm _ _ _ _ h2
      cases h4
      rw [← h3, h5]; rfl

theorem pop_ok (hO : N.ok) {fuel : Nat} {h : Name} (ht : treeO P ord fuel h = some (tPop N h)) : ∀ (n : Nat) (us : List IVal) (w : IVal),
    CallV P ord n h [N.L us] w → w = N.L us.dropLast := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro us w hc
  obtain ⟨m, hm, hs⟩ := cut_run ht hc
  cases us with
  | nil => simp [tPop, T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs; simp [hs]
  | cons u us =>
    simp [tPop, T.Sem, Op.Sem, Ar.val, tag_cons hO] at hs
    cases us with
    | nil => simp [tag_nil hO] at hs; simp [hs]
    | cons u' us =>
      simp [tag_cons hO] at hs
      obtain ⟨r, h1, h2⟩ := hs
      rw [← h2, ih m hm _ r h1]; rfl

theorem rep_ok (hN : natOK (progC qs) ord) (hO : N.ok) {fuel : Nat} {h : Name} (ht : treeO (progC qs) ord fuel h = some (tRep N h)) :
    ∀ (n : Nat) (u x : IVal) (w : IVal), CallV (progC qs) ord n h [u, x] w → ∃ k, u = .num k ∧ w = N.L (List.replicate k x) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro u x w hc
  obtain ⟨m, hm, hs⟩ := cut_run ht hc
  obtain ⟨a, b, c, k, rfl, hs⟩ := ncase_sem hN hO (vs := [u, x]) rfl hs
  refine ⟨k, rfl, ?_⟩
  rcases hs with ⟨rfl, hs⟩ | ⟨hk, hs⟩
  · simp [T.Sem, Op.Sem, Ar.val] at hs
    rw [← hs]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [T.Sem, Op.Sem, Ar.val] at hs
    obtain ⟨r, h1, r', h2, h3⟩ := hs
    cases sub_call hN h1
    obtain ⟨k', h4, h5⟩ := ih m hm _ _ _ h2
    cases h4
    rw [← h3, h5]; rfl

end Middle.Inline.Arr
