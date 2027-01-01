import Middle.Inline.Arr.Prim

/-!
# The signatures of the builtins for byte arrays

`bytR`: the contents are numbers below 256, and Lean's definition is a structure with an array. `sigB b` for each builtin `b` of `bytNames`
(pure-veir): the obligation is that an operation stores bytes (`bytSem_lt`).
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl

namespace Middle.Inline.Arr

/-- **The representation of `ByteArray`.** -/
def bytR : Rep := ⟨bytN, some 256, [``ByteArray, ``Array]⟩

/-- The kinds of the arguments. -/
def bytKinds : Name → List Kd
  | ``ByteArray.size => [.opq bytR]
  | ``ByteArray.get! => [.opq bytR, .num]
  | ``ByteArray.set! => [.opq bytR, .num, .num]
  | ``ByteArray.push => [.opq bytR, .num]
  | ``ByteArray.emptyWithCapacity => [.num]
  | ``ByteArray.append => [.opq bytR, .opq bytR]
  | ``ByteArray.extract => [.opq bytR, .num, .num]
  | ``ByteArray.decEq => [.opq bytR, .opq bytR]
  | _ => []

variable {P : IProg} {A : Tab} {s : Sites}

theorem bytO_inj {bs cs : List Nat} (h : bytO bs = bytO cs) : bs = cs := by simpa [opqB?_bytO] using congrArg opqB? h

/-- The contents of a byte array are bytes. -/
theorem VT.bytes [Knows s.reps bytR] {S : List It} {bs : List Nat} (h : VT P A s S (bytO bs)) : ∀ b ∈ bs, b < 256 := by
  intro b hb
  obtain ⟨n, h1, h2⟩ := VT.nums (r := bytR) (m := 256) rfl opN_byt (us := bs.map .num) h _ (List.mem_map_of_mem hb)
  cases h1; exact h2

/-- **The operations on byte arrays store bytes**: a byte array that one returns has numbers below 256, if its arguments have. -/
theorem bytSem_lt {f : Name} {ar : Nat} {g : List IVal → Option IVal} (h : bytSem opqB? bytO f = some (ar, g)) {vs : List IVal}
    (hv : ∀ v ∈ vs, ∀ bs, v = bytO bs → ∀ b ∈ bs, b < 256) {bs : List Nat} (hw : g vs = some (bytO bs)) : ∀ b ∈ bs, b < 256 := by
  unfold bytSem at h
  split at h <;> first | (cases h; done) | skip
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only at hw
    split at hw <;> first | (cases hw; done) | skip
  -- `size`, `get!`
  · obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hw; cases hx
  · obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hw; cases hx
  -- `set!`
  · obtain ⟨x, h1, hx⟩ := Option.map_eq_some_iff.1 hw
    cases bytO_inj hx
    intro b hb
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact hv _ (by simp) x (opqB?_some h1) b hb
    · exact Nat.mod_lt _ (by decide)
  -- `push`
  · obtain ⟨x, h1, hx⟩ := Option.map_eq_some_iff.1 hw
    cases bytO_inj hx
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hv _ (by simp) x (opqB?_some h1) b hb
    · cases List.mem_singleton.1 hb; exact Nat.mod_lt _ (by decide)
  -- `emptyWithCapacity`
  · cases bytO_inj (Option.some.inj hw); intro b hb; cases hb
  -- `append`
  · obtain ⟨x, h1, hw⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨y, h2, hx⟩ := Option.map_eq_some_iff.1 hw
    cases bytO_inj hx
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hv _ (by simp) x (opqB?_some h1) b hb
    · exact hv _ (by simp) y (opqB?_some h2) b hb
  -- `extract`
  · obtain ⟨x, h1, hx⟩ := Option.map_eq_some_iff.1 hw
    cases bytO_inj hx
    intro b hb
    exact hv _ (by simp) x (opqB?_some h1) b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
  -- `decEq`
  · obtain ⟨x, -, hw⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨y, -, hx⟩ := Option.map_eq_some_iff.1 hw
    simp only [boolI] at hx; cases hx

/-- **The result is typed.** -/
theorem byt_typed {b : Name} (hn : b ∈ bytNames) {f : Name} {y : FVarId} {Ss : List (List It)} {vs : List IVal} {w : IVal} [Knows s.reps bytR]
    (hv : ListRel (VT P A s) Ss vs) (hg : Holds A (arrG A f y b Ss)) (hs : ∀ o, (if bytRes b then some bytN else none) = some o → s.tag f y = o)
    (h : arrO b vs = some w) : VT P A s (A (.var f y)) w := by
  rw [arrO_byt hn] at h
  obtain ⟨⟨ar, g⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have h5 := arrG_byt (A := A) (f := f) (y := y) hn Ss ▸ hg
  have h6 := h5 _ List.mem_cons_self
  have h7 := (bytSem_shape h1 h2).2
  cases hb : bytRes b with
  | true =>
    simp only [hb, ite_true] at h6 h7 hs
    obtain ⟨bs, rfl⟩ := h7
    refine .ofNums (r := bytR) (m := 256) rfl opN_byt (us := bs.map .num) h6 (hs _ rfl) fun u hu => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hu
    refine ⟨c, rfl, bytSem_lt h1 (fun v hm bs' hb' => ?_) h2 c hc⟩
    subst hb'
    obtain ⟨S, hS⟩ := listRel_mem hv _ hm
    exact hS.bytes
  | false =>
    simp only [hb] at h6 h7
    obtain ⟨n, rfl⟩ := h7; exact .num _ n h6

theorem bytNames_isA : ∀ b ∈ bytNames, isA b = true := by decide

/-- **The signature of a builtin for byte arrays.** -/
def sigB (b : Name) (hb : b ∈ bytNames := by decide) : PrimSig where
  b := b
  kinds := bytKinds b
  res := if bytRes b then some bytN else none
  uses := [bytR]
  isA := bytNames_isA b hb
  typed hu hv hg hs h := by
    haveI := hu bytR List.mem_cons_self
    exact byt_typed hb hv hg hs h

/-! ## The object of Lean's definition -/

abbrev Ns.cb (N : Ns) : CtorInfo := N.c ``ByteArray
/-- A byte array of the program with lists: a structure with an array. -/
def Ns.B (N : Ns) (us : List IVal) : IVal := .ctor N.cb [N.A us] []

theorem psi_B (N : Ns) [Knows N.reps bytR] (bs : List Nat) : psi N.enc (bytO bs) = N.B (bs.map .num) := by
  have h := psi_rep N bytR opN_byt (bs.map .num)
  rw [List.map_map, show (psi N.enc ∘ IVal.num) = IVal.num from funext fun n => psi_num _ n] at h
  exact h

end Middle.Inline.Arr
