import Middle.Inline.Accept.Avail

/-!
# The pass for the jumps applies to a function with inlined `pg_dec`

**`loopOK_inline`**: the check `loopOK` of the pass `loopFn` holds for `inlineDec f` if it holds for `f`, the names of `f` are not those of the inliner
(`inlOK`), and the two passes commute at `f`. The gate of the module for small numbers asks this check after the inliner, the class of λpure programs gives it
before the inliner.
-/

open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Loop

namespace Middle.Inline.Accept

/-! ## The equations of the inliner -/

theorem split_nil (t : MTerm) (k : Nat) (l : String) (as : List MArg) (acc : List MOp) :
    splitDec t k l as acc List.nil = (k, List.cons (mkBlock l as acc.reverse t) List.nil) := rfl

theorem split_other (t : MTerm) (k : Nat) (l : String) (as : List MArg) (acc : List MOp) {o : MOp} (os : List MOp) (h : decRes1 o = none) :
    splitDec t k l as acc (List.cons o os) = splitDec t k l as (List.cons o acc) os := by
  unfold decRes1 at h
  split at h
  · cases h
  · rename_i hne
    rw [splitDec]
    exact fun r p e => hne r p e

/-- The operations before the test of the last bit. -/
def opsT (n p : String) : List MOp :=
  List.cons (.cast (n ++ "i") "ptrtoint" .ptr (.i 64) p) (List.cons (.const (n ++ "c1") (.i 64) 1)
    (List.cons (.binop (n ++ "lo") "and" (.i 64) (n ++ "i") (n ++ "c1")) (List.cons (.icmp (n ++ "s") 0 (.i 64) (n ++ "lo") (n ++ "c1")) List.nil)))

def opsO (n p : String) : List MOp :=
  List.cons (.load (n ++ "rc") (.i 32) p) (List.cons (.const (n ++ "o32") (.i 32) 1)
    (List.cons (.icmp (n ++ "gt") 6 (.i 32) (n ++ "o32") (n ++ "rc")) List.nil))

def opsD (n p : String) : List MOp :=
  List.cons (.binop (n ++ "rc1") "sub" (.i 32) (n ++ "rc") (n ++ "o32")) (List.cons (.store (n ++ "rc1") (.i 32) p) List.nil)

def opsL (n : String) : List MOp := List.cons (.icmp (n ++ "one") 0 (.i 32) (n ++ "rc") (n ++ "o32")) List.nil

def opsS (r p : String) : List MOp := List.cons (.call r .ptr "pg_dec" (List.cons (p, .ptr) List.nil)) List.nil

/-- The five blocks before the rest. -/
def bT (n p l : String) (as : List MArg) (acc : List MOp) : MBlock :=
  mkBlock l as (acc.reverse ++ opsT n p) (.condBr (n ++ "s") (n ++ "done") List.nil (n ++ "obj") List.nil)
def bO (n p : String) : MBlock := mkBlock (n ++ "obj") List.nil (opsO n p) (.condBr (n ++ "gt") (n ++ "decr") List.nil (n ++ "low") List.nil)
def bD (n p : String) : MBlock := mkBlock (n ++ "decr") List.nil (opsD n p) (.br (n ++ "done") List.nil)
def bL (n : String) : MBlock := mkBlock (n ++ "low") List.nil (opsL n) (.condBr (n ++ "one") (n ++ "slow") List.nil (n ++ "done") List.nil)
def bS (n r p : String) : MBlock := mkBlock (n ++ "slow") List.nil (opsS r p) (.br (n ++ "done") List.nil)

theorem split_dec (t : MTerm) (k : Nat) (l : String) (as : List MArg) (acc : List MOp) (r p : String) (os : List MOp) :
    (splitDec t k l as acc (List.cons (.call r .ptr "pg_dec" (List.cons (p, .ptr) List.nil)) os)).2 =
      List.cons (bT (decPre k) p l as acc) (List.cons (bO (decPre k) p) (List.cons (bD (decPre k) p) (List.cons (bL (decPre k))
        (List.cons (bS (decPre k) r p) (splitDec t (k + 1) (decPre k ++ "done") List.nil List.nil os).2)))) := rfl

theorem decRes1_some {o : MOp} {r : String} (h : decRes1 o = some r) : ∃ p, o = .call r .ptr "pg_dec" (List.cons (p, .ptr) List.nil) := by
  unfold decRes1 at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-! ## The scan -/

theorem scanO_append {os os' : List MOp} : ∀ {a c : List String}, scanO a os = some c → scanO a (os ++ os') = scanO c os' := by
  induction os with
  | nil => intro a c h; cases h; rfl
  | cons o os ih =>
    intro a c h
    rw [List.cons_append, scanO_cons]
    rw [scanO_cons] at h
    split at h
    · rename_i ho
      rw [ite_eq_left ho]
      exact ih h
    · cases h

/-- One operation whose reads are set. -/
theorem scanO_one {a : List String} {o : MOp} {os : List MOp} (h : ∀ x ∈ PureVeir.Proof.opReads o, x ∈ a) (hal : isAlloca o = false) :
    scanO a (List.cons o os) = scanO ((opWrites o).toList ++ a) os := by
  rw [scanO_cons, ite_eq_left]
  rw [Bool.and_eq_true]
  exact ⟨List.all_eq_true.2 fun x hx => by simpa using h x hx, by simp [hal]⟩

theorem scan_T {n p : String} {c : List String} (hp : p ∈ c) : ∃ c4, scanO c (opsT n p) = some c4 ∧ (∀ x ∈ c, x ∈ c4) ∧ n ++ "s" ∈ c4 := by
  refine ⟨List.cons (n ++ "s") (List.cons (n ++ "lo") (List.cons (n ++ "c1") (List.cons (n ++ "i") c))), ?_, ?_, ?_⟩
  · unfold opsT
    rw [scanO_one (by simp [PureVeir.Proof.opReads, hp]) rfl, scanO_one (by simp [PureVeir.Proof.opReads]) rfl,
      scanO_one (by simp [PureVeir.Proof.opReads, opWrites]) rfl, scanO_one (by simp [PureVeir.Proof.opReads, opWrites]) rfl]
    rfl
  · intro x hx; simp [hx]
  · simp

theorem scan_O {n p : String} {c : List String} (hp : p ∈ c) : ∃ c5, scanO c (opsO n p) = some c5 ∧ (∀ x ∈ c, x ∈ c5) ∧ n ++ "gt" ∈ c5 ∧
    n ++ "rc" ∈ c5 ∧ n ++ "o32" ∈ c5 := by
  refine ⟨List.cons (n ++ "gt") (List.cons (n ++ "o32") (List.cons (n ++ "rc") c)), ?_, ?_, ?_, ?_, ?_⟩
  · unfold opsO
    rw [scanO_one (by simp [PureVeir.Proof.opReads, hp]) rfl, scanO_one (by simp [PureVeir.Proof.opReads]) rfl,
      scanO_one (by simp [PureVeir.Proof.opReads, opWrites]) rfl]
    rfl
  · intro x hx; simp [hx]
  · simp
  · simp
  · simp

theorem scan_D {n p : String} {c : List String} (hp : p ∈ c) (h1 : n ++ "rc" ∈ c) (h2 : n ++ "o32" ∈ c) :
    ∃ c6, scanO c (opsD n p) = some c6 ∧ ∀ x ∈ c, x ∈ c6 := by
  refine ⟨List.cons (n ++ "rc1") c, ?_, ?_⟩
  · unfold opsD
    rw [scanO_one (by simp [PureVeir.Proof.opReads, h1, h2]) rfl, scanO_one (by simp [PureVeir.Proof.opReads, opWrites, hp]) rfl]
    rfl
  · intro x hx; simp [hx]

theorem scan_L {n : String} {c : List String} (h1 : n ++ "rc" ∈ c) (h2 : n ++ "o32" ∈ c) :
    ∃ c6, scanO c (opsL n) = some c6 ∧ (∀ x ∈ c, x ∈ c6) ∧ n ++ "one" ∈ c6 := by
  refine ⟨List.cons (n ++ "one") c, ?_, ?_, ?_⟩
  · unfold opsL
    rw [scanO_one (by simp [PureVeir.Proof.opReads, h1, h2]) rfl]
    rfl
  · intro x hx; simp [hx]
  · simp

theorem scan_S {r p : String} {c : List String} (hp : p ∈ c) : ∃ c6, scanO c (opsS r p) = some c6 ∧ ∀ x ∈ c, x ∈ c6 := by
  refine ⟨List.cons r c, ?_, ?_⟩
  · unfold opsS
    rw [scanO_one (by simp [PureVeir.Proof.opReads, hp]) rfl]
    rfl
  · intro x hx; simp [hx]

/-! ## One block -/

theorem fresh_pre (k : Nat) (t : String) : FreshS (decPre k ++ t) := ⟨k, t, rfl⟩

/-- **The blocks that the inliner makes of one block pass the check**, with a table for them. `D`: the results of the calls that the inliner replaces. -/
theorem split_valid (t : MTerm) (D : List String) : ∀ (os : List MOp) (k : Nat) (l : String) (as : List MArg) (acc : List MOp)
    (v c w w' : List String), scanO (as.map (·.1) ++ v) acc.reverse = some c → (∀ x ∈ w, x ∉ D → x ∈ c) → scanO w os = some w' →
    (∀ o ∈ os, ∀ s ∈ PureVeir.Proof.opReads o, s ∉ D) → (∀ o ∈ os, ∀ r, decRes1 o = some r → r ∈ D) →
    (∀ s ∈ termReads t, s ∈ w' ∧ s ∉ D) →
    ∃ L : List (MBlock × List String), L.map (·.1) = (splitDec t k l as acc os).2 ∧
      (∃ q ∈ L, q.1.label = l ∧ q.2 = v) ∧ (∀ q ∈ L, FreshS q.1.label ∨ (q.1.label = l ∧ q.2 = v)) ∧
      ∀ V : String → Option (List String), (∀ q ∈ L, V q.1.label = some q.2) →
        (∀ m ∈ termTargets t, ∃ al, V m = some al ∧ ∀ s ∈ al, s ∈ w' ∧ s ∉ D) → ∀ q ∈ L, BlockV V q.1 q.2 := by
  intro os
  induction os with
  | nil =>
    intro k l as acc v c w w' hc hw hs _ _ ht
    cases hs
    refine ⟨List.cons (mkBlock l as acc.reverse t, v) List.nil, by rw [split_nil]; rfl, ⟨_, List.mem_cons_self, rfl, rfl⟩, ?_, ?_⟩
    · intro q hq
      obtain rfl : q = _ := by simpa using hq
      exact .inr ⟨rfl, rfl⟩
    · intro V _ hT q hq
      obtain rfl : q = _ := by simpa using hq
      refine ⟨c, by simpa [mkBlock, argN] using hc, fun s hs => hw s (ht s hs).1 (ht s hs).2, fun m hm => ?_⟩
      obtain ⟨al, h1, h2⟩ := hT m hm
      exact ⟨al, h1, fun s hs => hw s (h2 s hs).1 (h2 s hs).2⟩
  | cons o os ih =>
    intro k l as acc v c w w' hc hw hs hr hD ht
    rw [scanO_cons] at hs
    split at hs
    · rename_i ho
      rw [Bool.and_eq_true] at ho
      have hro : ∀ s ∈ PureVeir.Proof.opReads o, s ∈ c := fun s hs' =>
        hw s (by simpa using List.all_eq_true.1 ho.1 s hs') (hr o List.mem_cons_self s hs')
      have hr' : ∀ o' ∈ os, ∀ s ∈ PureVeir.Proof.opReads o', s ∉ D := fun o' h => hr o' (List.mem_cons_of_mem _ h)
      have hD' : ∀ o' ∈ os, ∀ r, decRes1 o' = some r → r ∈ D := fun o' h => hD o' (List.mem_cons_of_mem _ h)
      cases hd : decRes1 o with
      | none =>
        rw [split_other _ _ _ _ _ _ hd]
        refine ih k l as (List.cons o acc) v ((opWrites o).toList ++ c) _ w' ?_ ?_ hs hr' hD' ht
        · rw [List.reverse_cons, scanO_append hc, scanO_one hro (by simpa using ho.2), scanO_nil]
        · intro x hx hxD
          rcases List.mem_append.1 hx with hx | hx
          · exact List.mem_append_left _ hx
          · exact List.mem_append_right _ (hw x hx hxD)
      | some r =>
        obtain ⟨p, rfl⟩ := decRes1_some hd
        have hrD := hD _ List.mem_cons_self r hd
        have hp : p ∈ c := hro p (by simp [PureVeir.Proof.opReads])
        rw [split_dec]
        generalize hn : decPre k = n
        have fr : ∀ s, FreshS (n ++ s) := fun s => hn ▸ fresh_pre k s
        obtain ⟨c4, h4, m4, s4⟩ := scan_T (n := n) hp
        obtain ⟨c5, h5, m5, g5, r5, o5⟩ := scan_O (n := n) (m4 p hp)
        obtain ⟨c6, h6, m6⟩ := scan_D (m5 p (m4 p hp)) r5 o5
        obtain ⟨c7, h7, m7, o7⟩ := scan_L r5 o5
        obtain ⟨c8, h8, m8⟩ := scan_S (r := r) (m7 p (m5 p (m4 p hp)))
        obtain ⟨L, hL1, hL2, hL3, hL4⟩ := ih (k + 1) (n ++ "done") List.nil List.nil c4 c4 _ w' rfl (by
          intro x hx hxD
          rcases List.mem_append.1 hx with hx | hx
          · obtain rfl : x = r := by simpa [opWrites] using hx
            exact absurd hrD hxD
          · exact m4 x (hw x hx hxD)) hs hr' hD' ht
        refine ⟨List.cons (bT n p l as acc, v) (List.cons (bO n p, c4) (List.cons (bD n p, c5) (List.cons (bL n, c5) (List.cons (bS n r p, c7) L)))),
          by simp [hL1], ⟨_, List.mem_cons_self, rfl, rfl⟩, ?_, ?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | hq
          · exact .inr ⟨rfl, rfl⟩
          · exact .inl (fr _)
          · exact .inl (fr _)
          · exact .inl (fr _)
          · exact .inl (fr _)
          · rcases hL3 q hq with h | h
            · exact .inl h
            · exact .inl (h.1 ▸ fr _)
        · intro V hV hT q hq
          simp only [List.mem_cons, forall_eq_or_imp] at hV
          obtain ⟨-, vO, vD, vL, vS, vR⟩ := hV
          have vdone : V (n ++ "done") = some c4 := by
            obtain ⟨q', h1, h2, h3⟩ := hL2
            rw [← h2, ← h3]; exact vR q' h1
          have two : ∀ {a b : String} {P : String → Prop}, P a → P b → ∀ m ∈ List.cons a (List.cons b List.nil), P m := by
            intro a b P ha hb m hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · exact ha
            · exact hb
          have one : ∀ {a : String} {P : String → Prop}, P a → ∀ m ∈ List.cons a List.nil, P m := by
            intro a P ha m hm
            obtain rfl : m = a := by simpa using hm
            exact ha
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | hq
          · exact ⟨c4, (scanO_append hc).trans h4, by simpa [bT, mkBlock, termReads] using s4,
              two ⟨c4, vdone, fun _ h => h⟩ ⟨c4, vO, fun _ h => h⟩⟩
          · exact ⟨c5, h5, by simpa [bO, mkBlock, termReads] using g5, two ⟨c5, vD, fun _ h => h⟩ ⟨c5, vL, fun _ h => h⟩⟩
          · exact ⟨c6, h6, by simp [bD, mkBlock, termReads], one ⟨c4, vdone, fun x h => m6 x (m5 x h)⟩⟩
          · exact ⟨c7, h7, by simpa [bL, mkBlock, termReads] using o7,
              two ⟨c7, vS, fun _ h => h⟩ ⟨c4, vdone, fun x h => m7 x (m5 x h)⟩⟩
          · exact ⟨c8, h8, by simp [bS, mkBlock, termReads], one ⟨c4, vdone, fun x h => m8 x (m7 x (m5 x h))⟩⟩
          · exact hL4 V vR hT q hq
    · cases hs

/-- The labels, parameters, targets and written names of the blocks that the inliner makes of one block. -/
theorem split_names (t : MTerm) : ∀ (os : List MOp) (k : Nat) (l : String) (as : List MArg) (acc : List MOp),
    ∀ q ∈ (splitDec t k l as acc os).2, (q.label = l ∨ FreshS q.label) ∧ (q.args = as ∨ q.args = List.nil) ∧
      (∀ m ∈ termTargets q.term, m ∈ termTargets t ∨ FreshS m) ∧
      ∀ x ∈ wr q.ops.toList, x ∈ wr acc.reverse ∨ x ∈ wr os ∨ FreshS x := by
  intro os
  induction os with
  | nil =>
    intro k l as acc q hq
    rw [split_nil] at hq
    obtain rfl : q = _ := by simpa using hq
    exact ⟨.inl rfl, .inl rfl, fun m h => .inl h, fun x h => .inl (by simpa [mkBlock] using h)⟩
  | cons o os ih =>
    intro k l as acc q hq
    cases hd : decRes1 o with
    | none =>
      rw [split_other _ _ _ _ _ _ hd] at hq
      obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ q hq
      refine ⟨h1, h2, h3, fun x hx => ?_⟩
      rcases h4 x hx with h | h | h
      · simp only [wr, List.reverse_cons, List.flatMap_append, List.mem_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h ⊢
        rcases h with h | h
        · exact .inl h
        · exact .inr (.inl (.inl h))
      · refine .inr (.inl ?_)
        simp only [wr, List.flatMap_cons, List.mem_append] at h ⊢
        exact .inr h
      · exact .inr (.inr h)
    | some r =>
      obtain ⟨p, rfl⟩ := decRes1_some hd
      rw [split_dec] at hq
      generalize hn : decPre k = n at hq
      have fr : ∀ s, FreshS (n ++ s) := fun s => hn ▸ fresh_pre k s
      have hrw : r ∈ wr (List.cons (MOp.call r .ptr "pg_dec" (List.cons (p, .ptr) List.nil)) os) := by simp [wr, opWrites]
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | hq
      · refine ⟨.inl rfl, .inl rfl, fun m hm => .inr ?_, fun x hx => ?_⟩
        · simp only [bT, mkBlock, termTargets, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> exact fr _
        · simp only [bT, mkBlock, wr, List.flatMap_append, List.mem_append] at hx
          rcases hx with hx | hx
          · exact .inl hx
          · simp only [opsT, List.flatMap_cons, List.flatMap_nil, opWrites, Option.toList, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> exact .inr (.inr (fr _))
      · refine ⟨.inr (fr _), .inr rfl, fun m hm => .inr ?_, fun x hx => ?_⟩
        · simp only [bO, mkBlock, termTargets, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> exact fr _
        · simp only [bO, mkBlock, wr, opsO, List.flatMap_cons, List.flatMap_nil, opWrites, Option.toList, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact .inr (.inr (fr _))
      · refine ⟨.inr (fr _), .inr rfl, fun m hm => .inr ?_, fun x hx => ?_⟩
        · simp only [bD, mkBlock, termTargets, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl; exact fr _
        · simp only [bD, mkBlock, wr, opsD, List.flatMap_cons, List.flatMap_nil, opWrites, Option.toList, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl; exact .inr (.inr (fr _))
      · refine ⟨.inr (fr _), .inr rfl, fun m hm => .inr ?_, fun x hx => ?_⟩
        · simp only [bL, mkBlock, termTargets, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> exact fr _
        · simp only [bL, mkBlock, wr, opsL, List.flatMap_cons, List.flatMap_nil, opWrites, Option.toList, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl; exact .inr (.inr (fr _))
      · refine ⟨.inr (fr _), .inr rfl, fun m hm => .inr ?_, fun x hx => ?_⟩
        · simp only [bS, mkBlock, termTargets, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl; exact fr _
        · simp only [bS, mkBlock, wr, opsS, List.flatMap_cons, List.flatMap_nil, opWrites, Option.toList, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl; exact .inr (.inl hrw)
      · obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ q hq
        refine ⟨.inr ?_, .inr ?_, h3, fun x hx => ?_⟩
        · rcases h1 with h | h
          · exact h ▸ fr _
          · exact h
        · rcases h2 with h | h <;> exact h
        · rcases h4 x hx with h | h | h
          · simp [wr] at h
          · refine .inr (.inl ?_)
            simp only [wr, List.flatMap_cons, List.mem_append] at h ⊢
            exact .inr h
          · exact .inr (.inr h)

/-- The first block keeps its label and its parameters. -/
theorem split_head (t : MTerm) : ∀ (os : List MOp) (k : Nat) (l : String) (as : List MArg) (acc : List MOp),
    ∃ q qs, (splitDec t k l as acc os).2 = List.cons q qs ∧ q.label = l ∧ q.args = as := by
  intro os
  induction os with
  | nil => intro k l as acc; exact ⟨_, _, by rw [split_nil], rfl, rfl⟩
  | cons o os ih =>
    intro k l as acc
    cases hd : decRes1 o with
    | none => rw [split_other _ _ _ _ _ _ hd]; exact ih _ _ _ _
    | some r =>
      obtain ⟨p, rfl⟩ := decRes1_some hd
      exact ⟨_, _, split_dec _ _ _ _ _ _ _ _, rfl, rfl⟩

/-! ## A function -/

theorem freshB_of {s : String} (h : FreshS s) : freshB s = true := by
  obtain ⟨k, t, rfl⟩ := h
  have e : (decPre k ++ t).toList = List.cons 'r' (List.cons 'c' (List.cons 'd' ((toString k ++ "_").toList ++ t.toList))) := by
    have e1 : decPre k = "rcd" ++ (toString k ++ "_") := by
      show ("rcd" ++ toString k) ++ "_" = _
      rw [String.append_assoc]
    rw [e1, String.toList_append, String.toList_append]
    rfl
  unfold freshB
  rw [e]
  rfl

theorem fold_append (bs : List MBlock) : ∀ (k : Nat) (acc : List MBlock),
    (bs.foldl inlStep (k, acc)).2 = acc ++ (bs.foldl inlStep (k, List.nil)).2 := by
  induction bs with
  | nil => intro k acc; simp
  | cons b bs ih =>
    intro k acc
    rw [List.foldl_cons, List.foldl_cons]
    unfold inlStep
    dsimp only
    have h1 := ih (splitDec b.term k b.label b.args List.nil b.ops.toList).1 (acc ++ (splitDec b.term k b.label b.args List.nil b.ops.toList).2)
    have h2 := ih (splitDec b.term k b.label b.args List.nil b.ops.toList).1 (List.nil ++ (splitDec b.term k b.label b.args List.nil b.ops.toList).2)
    unfold inlStep at h1 h2
    rw [h1, h2, List.nil_append, List.append_assoc]

theorem fold_cons (b : MBlock) (bs : List MBlock) (k : Nat) : ((List.cons b bs).foldl inlStep (k, List.nil)).2 =
    (splitDec b.term k b.label b.args List.nil b.ops.toList).2 ++
      (bs.foldl inlStep ((splitDec b.term k b.label b.args List.nil b.ops.toList).1, List.nil)).2 := by
  rw [List.foldl_cons]
  show (bs.foldl inlStep ((splitDec b.term k b.label b.args List.nil b.ops.toList).1,
    List.nil ++ (splitDec b.term k b.label b.args List.nil b.ops.toList).2)).2 = _
  rw [fold_append, List.nil_append]

/-- Each block of the inlined function comes from one block. -/
theorem fold_mem (bs : List MBlock) : ∀ (k : Nat), ∀ q ∈ (bs.foldl inlStep (k, List.nil)).2,
    ∃ b ∈ bs, ∃ k', q ∈ (splitDec b.term k' b.label b.args List.nil b.ops.toList).2 := by
  induction bs with
  | nil => intro k q hq; cases hq
  | cons b bs ih =>
    intro k q hq
    rw [fold_cons] at hq
    rcases List.mem_append.1 hq with hq | hq
    · exact ⟨b, List.mem_cons_self, k, hq⟩
    · obtain ⟨b', hb', k', h⟩ := ih _ q hq
      exact ⟨b', List.mem_cons_of_mem _ hb', k', h⟩

/-- The names without those of `D`. -/
def cutD (D : List String) (o : Option (List String)) : Option (List String) := o.map fun al => al.filter fun s => !D.contains s

/-- The blocks of the inlined function with their entries. -/
theorem fold_valid {A : Avail} {D : List String} (bs : List MBlock) (hA : ∀ b ∈ bs, blockOK A b = true)
    (hr : ∀ b ∈ bs, ∀ o ∈ b.ops.toList, ∀ s ∈ PureVeir.Proof.opReads o, s ∉ D) (hD : ∀ b ∈ bs, ∀ o ∈ b.ops.toList, ∀ r, decRes1 o = some r → r ∈ D)
    (ht : ∀ b ∈ bs, ∀ s ∈ termReads b.term, s ∉ D) : ∀ k : Nat,
    ∃ L : List (MBlock × Option (List String)), L.map (·.1) = (bs.foldl inlStep (k, List.nil)).2 ∧
      (∀ q ∈ L, FreshS q.1.label ∨ q.2 = cutD D (A.at q.1.label)) ∧
      ∀ V : String → Option (List String), (∀ q ∈ L, V q.1.label = q.2) →
        (∀ b ∈ bs, ∀ m ∈ termTargets b.term, V m = cutD D (A.at m)) → ∀ q ∈ L, ∀ v, q.2 = some v → BlockV V q.1 v := by
  induction bs with
  | nil => intro k; exact ⟨List.nil, rfl, fun q hq => (by cases hq), fun _ _ _ q hq => (by cases hq)⟩
  | cons b bs ih =>
    intro k
    have hb : b ∈ List.cons b bs := List.mem_cons_self
    obtain ⟨L, h1, h2, h3⟩ := ih (fun b h => hA b (List.mem_cons_of_mem _ h)) (fun b h => hr b (List.mem_cons_of_mem _ h))
      (fun b h => hD b (List.mem_cons_of_mem _ h)) (fun b h => ht b (List.mem_cons_of_mem _ h))
      (splitDec b.term k b.label b.args List.nil b.ops.toList).1
    have hrest : ∀ V : String → Option (List String), (∀ m ∈ termTargets b.term, V m = cutD D (A.at m)) ∧
        (∀ b' ∈ bs, ∀ m ∈ termTargets b'.term, V m = cutD D (A.at m)) ↔
        ∀ b' ∈ List.cons b bs, ∀ m ∈ termTargets b'.term, V m = cutD D (A.at m) := by
      intro V; simp only [List.mem_cons, forall_eq_or_imp]
    cases hav : A.at b.label with
    | none =>
      refine ⟨((splitDec b.term k b.label b.args List.nil b.ops.toList).2.map fun q => (q, none)) ++ L, ?_, ?_, ?_⟩
      · rw [fold_cons, List.map_append, h1, List.map_map]
        congr 1
        exact List.map_id _
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          rcases (split_names _ _ _ _ _ _ q' hq').1 with h | h
          · refine .inr ?_
            show none = cutD D (A.at q'.label)
            rw [h, hav]; rfl
          · exact .inl h
        · exact h2 q hq
      · intro V hV hT q hq v hv
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          cases hv
        · exact h3 V (fun q hq => hV q (List.mem_append_right _ hq)) ((hrest V).2 hT).2 q hq v hv
    | some av =>
      obtain ⟨w', hw, hwr, hwt⟩ := blockOK_iff (hA b hb) hav
      obtain ⟨L', g1, -, g3, g4⟩ := split_valid b.term D b.ops.toList k b.label b.args List.nil (av.filter fun s => !D.contains s)
        (b.args.map (·.1) ++ av.filter fun s => !D.contains s) (b.args.map (·.1) ++ av) w' rfl (by
          intro x hx hxD
          rcases List.mem_append.1 hx with hx | hx
          · exact List.mem_append_left _ hx
          · exact List.mem_append_right _ (List.mem_filter.2 ⟨hx, by simp [hxD]⟩)) hw (hr b hb) (hD b hb) fun s hs => ⟨hwr s hs, ht b hb s hs⟩
      refine ⟨(L'.map fun q => (q.1, some q.2)) ++ L, ?_, ?_, ?_⟩
      · rw [fold_cons, List.map_append, h1, List.map_map, ← g1]
        rfl
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          rcases g3 q' hq' with h | ⟨h, h'⟩
          · exact .inl h
          · refine .inr ?_
            show some q'.2 = cutD D (A.at q'.1.label)
            rw [h, hav, h']; rfl
        · exact h2 q hq
      · intro V hV hT q hq v hv
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          cases hv
          refine g4 V (fun q hq => hV (q.1, some q.2) (List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩))) (fun m hm => ?_) q' hq'
          obtain ⟨al, ha, has⟩ := hwt m hm
          refine ⟨al.filter fun s => !D.contains s, ?_, fun s hs => ?_⟩
          · rw [((hrest V).2 hT).1 m hm, ha]; rfl
          · obtain ⟨hs1, hs2⟩ := List.mem_filter.1 hs
            exact ⟨has s hs1, by simpa using hs2⟩
        · exact h3 V (fun q hq => hV q (List.mem_append_right _ hq)) ((hrest V).2 hT).2 q hq v hv

/-- The names of the parameters of the new entry block are not those of the inliner. -/
theorem fresh_ls {as : List MArg} {x : String} (h : FreshS x) : x ∉ (loopArgs as).map (·.1) := by
  intro hx
  have h1 := freshB_of h
  simp only [loopArgs, List.map_map, List.mem_map] at hx
  obtain ⟨⟨a, i⟩, -, rfl⟩ := hx
  have e : ("ls" ++ toString i).toList = List.cons 'l' (List.cons 's' (toString i).toList) := by rw [String.toList_append]; rfl
  have h2 : freshB ("ls" ++ toString i) = true := h1
  unfold freshB at h2
  rw [e] at h2
  cases h3 : (toString i).toList with
  | nil => rw [h3] at h2; exact absurd h2 (by decide)
  | cons c cs =>
    rw [h3] at h2
    simp only [List.take, beq_iff_eq, List.cons.injEq] at h2
    exact absurd h2.1 (by decide)

theorem fresh_start {x : String} (h : FreshS x) : x ≠ loopStart := by
  rintro rfl
  exact absurd (freshB_of h) (by decide)

/-- **`startOK` holds after the inliner.** -/
theorem startOK_inline {b : MBlock} {bs : List MBlock} (h : startOK (List.cons b bs) = true) (k : Nat) :
    startOK ((List.cons b bs).foldl inlStep (k, List.nil)).2 = true := by
  obtain ⟨q, qs, hq, -, ha⟩ := split_head b.term b.ops.toList k b.label b.args List.nil
  have hmem := fold_mem (List.cons b bs) k
  rw [fold_cons, hq, List.cons_append] at hmem ⊢
  unfold startOK at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rw [ha]
  refine ⟨h.1, List.all_eq_true.2 fun c hc => ?_⟩
  obtain ⟨b', hb', k', hc'⟩ := hmem c hc
  obtain ⟨n1, n2, n3, n4⟩ := split_names _ _ _ _ _ _ c hc'
  have h' := List.all_eq_true.1 h.2 b' hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h' ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rcases n1 with e | e
    · rw [e]; exact h1
    · exact fresh_start e
  · intro hm
    rcases n3 _ hm with e | e
    · exact h2 e
    · exact fresh_start e rfl
  · rcases n2 with e | e
    · rw [e]; exact h3
    · rw [e]; rfl
  · refine List.all_eq_true.2 fun o ho => List.all_eq_true.2 fun x hx => decide_eq_true ?_
    have hxw : x ∈ wr c.ops.toList := List.mem_flatMap.2 ⟨o, ho, hx⟩
    rcases n4 x hxw with e | e | e
    · simp [wr] at e
    · obtain ⟨o', ho', hx'⟩ := List.mem_flatMap.1 e
      exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h4 o' ho') x hx')
    · exact fresh_ls e

/-- **The check of the pass for the jumps holds after the inliner.** -/
theorem loopOK_inline {f : MFunc} (h : loopOK f = true) (hi : inlOK f = true) (hc : loopFn (inlineDec f) = inlineDec (loopFn f)) :
    loopOK (inlineDec f) = true := by
  unfold loopOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have h := of_decide_eq_true h
    rw [h] at hc
    unfold loopOK
    rw [decide_eq_true hc, Bool.true_or]
  · unfold inlOK at hi
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨⟨hn, hrd⟩, htg⟩, hlb⟩, hnd⟩ := hi
    have eb := inlineDec_blocks_eq f hn
    rw [Bool.and_eq_true] at h
    cases hbs : f.blocks with
    | nil =>
      rw [hbs] at eb
      unfold loopOK
      rw [eb]
      exact Bool.or_true _
    | cons b bs =>
      rw [hbs] at h eb
      have hrdN : ∀ b' ∈ List.cons b bs, ∀ s, s ∈ b'.ops.toList.flatMap PureVeir.Proof.opReads ++ termReads b'.term → s ∉ fnDecRes f := by
        intro b' hb' s hs
        have h1 := List.all_eq_true.1 hrd s (by
          unfold fnReads
          rw [hbs]
          exact List.mem_flatMap.2 ⟨b', hb', hs⟩)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        simpa using h1.2
      have hav := h.2
      unfold availB at hav
      rw [Bool.and_eq_true] at hav
      have hent : (availF (List.cons b bs)).at b.label = some List.nil := of_decide_eq_true hav.1
      obtain ⟨L, hL1, hL2, hL3⟩ := fold_valid (A := availF (List.cons b bs)) (D := fnDecRes f) (List.cons b bs)
        (fun b' hb' => List.all_eq_true.1 hav.2 b' hb')
        (fun b' hb' o ho s hs => hrdN b' hb' s (List.mem_append_left _ (List.mem_flatMap.2 ⟨o, ho, hs⟩)))
        (fun b' hb' o ho r hr => by
          unfold fnDecRes
          rw [hbs]
          exact List.mem_flatMap.2 ⟨b', hb', List.mem_filterMap.2 ⟨o, ho, hr⟩⟩)
        (fun b' hb' s hs => hrdN b' hb' s (List.mem_append_right _ hs)) 0
      -- the table: the entries of `L`, and the old ones for the other labels
      let V : String → Option (List String) := fun l =>
        match L.find? (·.1.label == l) with
        | some q => q.2
        | none => cutD (fnDecRes f) ((availF (List.cons b bs)).at l)
      have hVold : ∀ l, freshB l = false → V l = cutD (fnDecRes f) ((availF (List.cons b bs)).at l) := by
        intro l hl
        show (match L.find? (·.1.label == l) with
          | some q => q.2
          | none => cutD (fnDecRes f) ((availF (List.cons b bs)).at l)) = _
        split
        · rename_i q hq
          have e : q.1.label = l := by simpa using List.find?_some hq
          rcases hL2 q (List.mem_of_find?_eq_some hq) with h' | h'
          · rw [e] at h'
            rw [freshB_of h'] at hl
            cases hl
          · rw [h', e]
        · rfl
      have hnd' : (L.map (·.1.label)).Nodup := by
        rw [eb, ← hL1, List.map_map] at hnd
        exact hnd
      have hVL : ∀ q ∈ L, V q.1.label = q.2 := by
        have key : ∀ (L : List (MBlock × Option (List String))), (L.map (·.1.label)).Nodup → ∀ q ∈ L, L.find? (·.1.label == q.1.label) = some q := by
          intro L
          induction L with
          | nil => intro _ q hq; cases hq
          | cons p L ih =>
            intro hn q hq
            rw [List.map_cons, List.nodup_cons] at hn
            rcases List.mem_cons.1 hq with rfl | hq
            · simp
            · have hne : (p.1.label == q.1.label) = false := by
                rw [beq_eq_false_iff_ne]
                intro e
                exact hn.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
              rw [List.find?_cons, hne]
              exact ih hn.2 q hq
        intro q hq
        show (match L.find? (·.1.label == q.1.label) with
          | some q => q.2
          | none => cutD (fnDecRes f) ((availF (List.cons b bs)).at q.1.label)) = _
        rw [key L hnd' q hq]
      have hval := hL3 V hVL fun b' hb' m hm => hVold m (by
        have h1 := List.all_eq_true.1 htg m (by
          unfold fnTargets
          rw [hbs]
          exact List.mem_flatMap.2 ⟨b', hb', hm⟩)
        simpa using h1)
      obtain ⟨q, qs, hq, hql, -⟩ := split_head b.term b.ops.toList 0 b.label b.args List.nil
      have hbl : (inlineDec f).blocks = List.cons q (qs ++
          (bs.foldl inlStep ((splitDec b.term 0 b.label b.args List.nil b.ops.toList).1, List.nil)).2) := by
        rw [eb, fold_cons, hq, List.cons_append]
      have hst : startOK (inlineDec f).blocks = true := by rw [eb]; exact startOK_inline h.1 0
      have hbf : freshB b.label = false := by
        have h1 := List.all_eq_true.1 hlb b (by rw [hbs]; exact List.mem_cons_self)
        simpa using h1
      have hall : ∀ c ∈ (inlineDec f).blocks, ∀ v, V c.label = some v → BlockV V c v := by
        intro c hc v hv
        rw [eb, ← hL1] at hc
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
        exact hval p hp v ((hVL p hp).symm.trans hv)
      unfold loopOK
      rw [hst]
      rw [hbl] at hall ⊢
      have := availB_of_valid (V := V) (b₀ := q) (by rw [hql, hVold _ hbf, hent]; rfl) hall
      rw [this]
      exact Bool.or_true _

end Middle.Inline.Accept
