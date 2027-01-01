import Middle.Inline.Arr.Table
import Middle.Inline.Arr.SigB

/-!
# Byte arrays as an instance of the interface

A byte array is a structure with an array of numbers. The functions on lists are those of the arrays; `tEq` is the comparison. The trees are those of
the functions of `ImplB.lean`. `pBSize`, …: the records of the operations; that of the type is `bytT` (`RecB.lean`).
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl

namespace Middle.Inline.Arr

/-! ## The trees -/

section
variable (N : Ns)
open Ar (v)

/-- The comparison of two lists of numbers, as a number. `r` is `UInt8.toNat`. The front compares twice, as in `ncase`. -/
def tEq (r h : Name) : T := .ite (v 0)
  (.ite (v 1) (.bind (.nat 1) <| .ret (v 2)) (.bind (.nat 0) <| .ret (v 2)))
  (.bind (.proj 0 (v 0)) <| .bind (.proj 1 (v 0)) <| .ite (v 1) (.bind (.nat 0) <| .ret (v 4)) <|
    .bind (.proj 0 (v 1)) <| .bind (.proj 1 (v 1)) <| .bind (.call r [v 2]) <| .bind (.call r [v 4]) <| .bind (.call ``Nat.beq [v 6, v 7]) <|
      .ite (v 8) (.bind (.ctor N.cf []) (.ite (v 9) A B)) (.bind (.ctor N.ct []) (.ite (v 9) A B)))
where
  A : T := .bind (.nat 0) <| .ret (v 10)
  B : T := .bind (.call h [v 3, v 5]) <| .ret (v 10)

/-- byte array -/
def bSize (h : Name) : T := .bind (.proj 0 (v 0)) <| .bind (.proj 0 (v 1)) <| .bind (.call h [v 2]) <| .ret (v 3)
/-- byte array, number; `h` drops elements, `r` is a function on one number -/
def bGet (h r : Name) : T := .bind (.proj 0 (v 0)) <| .bind (.proj 0 (v 2)) <| .bind (.call h [v 1, v 3]) <|
  .ite (v 4) (.bind (.nat 0) <| .bind (.call r [v 5]) <| .ret (v 6)) (.bind (.proj 0 (v 4)) <| .ret (v 5))
/-- byte array, byte; `r` is the remainder by 256 -/
def bPush (r h : Name) : T := .bind (.proj 0 (v 0)) <| .bind (.proj 0 (v 2)) <| .bind (.call r [v 1]) <|
  .bind (.call h [v 3, v 4]) <| .bind (.ctor N.ca [v 5]) <| .bind (.ctor N.cb [v 6]) <| .ret (v 7)
/-- byte array, number, byte; `r` is the remainder by 256 -/
def bSet (r h : Name) : T := .bind (.proj 0 (v 0)) <| .bind (.proj 0 (v 3)) <| .bind (.call r [v 2]) <|
  .bind (.call h [v 1, v 5, v 4]) <| .bind (.ctor N.ca [v 6]) <| .bind (.ctor N.cb [v 7]) <| .ret (v 8)
def bEmpty : T := .bind (.ctor N.cn []) <| .bind (.ctor N.ca [v 0]) <| .bind (.ctor N.cb [v 1]) <| .ret (v 2)
/-- byte array, byte array -/
def bApp (h : Name) : T := .bind (.proj 0 (v 0)) <| .bind (.proj 0 (v 2)) <| .bind (.proj 0 (v 1)) <| .bind (.proj 0 (v 4)) <|
  .bind (.call h [v 3, v 5]) <| .bind (.ctor N.ca [v 6]) <| .bind (.ctor N.cb [v 7]) <| .ret (v 8)
/-- byte array, start, end; `tk` takes elements, `dr` drops them -/
def bExt (dr tk : Name) : T := .bind (.proj 0 (v 0)) <| .bind (.proj 0 (v 3)) <| .bind (.call ``Nat.sub [v 2, v 1]) <|
  .bind (.call dr [v 1, v 4]) <| .bind (.call tk [v 5, v 6]) <| .bind (.ctor N.ca [v 7]) <| .bind (.ctor N.cb [v 8]) <| .ret (v 9)
/-- byte array, byte array -/
def bEq (h : Name) : T := .bind (.proj 0 (v 0)) <| .bind (.proj 0 (v 2)) <| .bind (.proj 0 (v 1)) <| .bind (.proj 0 (v 4)) <|
  .bind (.call h [v 3, v 5]) <| .ret (v 6)
end

/-! ## What they compute -/

variable {qs : List (Decl .impure)} {ord : Ord} {N : Ns} {fuel : Nat} {g h : Name}

/-- The function `g` computes the entry `e` for a builtin of byte arrays. -/
abbrev ListB (N : Ns) (qs : List (Decl .impure)) (g : Name) (e : Ent) : Prop := ListOK N.enc (progC qs) (bytKinds e.b) g e

variable [Knows N.reps bytR]

/-- Values that are numbers below a bound are the images of these. -/
theorem nums_of {m : Nat} : ∀ {us : List IVal}, (∀ u ∈ us, ∃ n, u = .num n ∧ n < m) → ∃ bs : List Nat, us = bs.map .num ∧ ∀ b ∈ bs, b < m
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | u :: us, h => by
    obtain ⟨n, rfl, hn⟩ := h _ List.mem_cons_self
    obtain ⟨bs, rfl, hb⟩ := nums_of fun u hu => h u (List.mem_cons_of_mem _ hu)
    exact ⟨n :: bs, rfl, fun b hm => (List.mem_cons.1 hm).elim (· ▸ hn) (hb b)⟩

/-- An argument that is a byte array: its object has an array of numbers as its field, or the code is stuck. -/
theorem byt_fld {v : IVal} (hk : (Kd.opq bytR).ok v) {u : IVal} (hf : fld 0 (psi N.enc v) = some u) :
    ∃ bs : List Nat, v = bytO bs ∧ u = N.A (bs.map .num) ∧ ∀ b ∈ bs, b < 256 := by
  rcases hk with ⟨us, rfl, hu⟩ | rfl | ⟨s, rfl⟩
  · obtain ⟨bs, rfl, hb⟩ := nums_of (hu 256 rfl)
    rw [show IVal.pap bytR.tag (bs.map .num) = bytO bs from rfl, psi_B] at hf
    cases hf; exact ⟨bs, rfl, rfl, hb⟩
  · simp [fld] at hf
  · simp [fld] at hf

omit [Knows N.reps bytR] in
@[simp] theorem fld_A (us : List IVal) : fld 0 (N.A us) = some (N.L us) := rfl

theorem encB_eq (bs : List Nat) : IVal.ctor N.cb [.ctor N.ca [N.L (bs.map .num)] []] [] = psi N.enc (bytO bs) := by
  rw [psi_B]; rfl

/-- The meaning of an operation on opaque byte arrays. -/
theorem arrL_byt {b : Name} (hb : b ∈ bytNames) (vs : List IVal) : arrL none b vs = (bytSem opqB? bytO b).bind fun p => p.2 vs := arrO_byt hb vs

omit [Knows N.reps bytR] in
/-- **The comparison.** It compares the numbers of the bytes, so it needs that the contents are bytes. -/
theorem eq_ok (hN : natOK (progC qs) ord) (hO : N.ok) {r : Name} {ms : List Nat} (hr : uf (progC qs) ord fuel ufDepth r = some ms)
    (hm : idU ms = true) (ht : treeO (progC qs) ord fuel h = some (tEq N r h)) :
    ∀ (n : Nat) (bs cs : List Nat) (w : IVal), (∀ b ∈ bs, b < 256) → (∀ b ∈ cs, b < 256) →
      CallV (progC qs) ord n h [N.L (bs.map .num), N.L (cs.map .num)] w → w = boolI (bs == cs) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro bs cs w hb hc' hc
  obtain ⟨m, hm', hs⟩ := cut_run ht hc
  cases bs with
  | nil => cases cs with
    | nil => simp [tEq, T.Sem, Op.Sem, Ar.val, tag_nil hO] at hs; simp [hs, boolI]
    | cons c cs => simp [tEq, T.Sem, Op.Sem, Ar.val, tag_nil hO, tag_cons hO] at hs; simp [hs, boolI]
  | cons b bs => cases cs with
    | nil => simp [tEq, T.Sem, Op.Sem, Ar.val, tag_nil hO, tag_cons hO] at hs; simp [hs, boolI]
    | cons c cs =>
      have hf : tagOf (.ctor N.cf [] []) = some 0 := by simp [tagOf, hO.2.2.1]
      have ht : tagOf (.ctor N.ct [] []) = some 1 := by simp [tagOf, hO.2.2.2]
      simp [tEq, tEq.A, tEq.B, T.Sem, Op.Sem, Ar.val, tag_cons hO, hf, ht] at hs
      obtain ⟨x, h1, y, h2, z, h3, h4⟩ := hs
      have h5 := (uf_ok hN _ hr h1).num
      have h6 := (uf_ok hN _ hr h2).num
      rw [mods_idU hm (hb b List.mem_cons_self)] at h5
      rw [mods_idU hm (hc' c List.mem_cons_self)] at h6
      subst h5 h6
      obtain ⟨a, h7, h8⟩ := beq_call hN h3
      cases h7
      rw [h8] at h4
      by_cases hbc : b = c
      · subst hbc
        simp at h4
        simpa using ih m hm' bs cs w (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (fun x hx => hc' x (List.mem_cons_of_mem _ hx)) h4
      · simp [hbc] at h4
        simp [h4, hbc, boolI]

theorem bsize_list (hN : natOK (progC qs) ord) (hO : N.ok) {i : Nat} (ho : ord.get g = some [i]) (h1 : treeO (progC qs) ord fuel g = some (bSize h))
    (h2 : treeO (progC qs) ord fuel h = some (tLen h)) : ListB N qs g ⟨``ByteArray.size, [some i], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, bytKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons ka hk =>
  simp [bSize, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, u', h4, h5⟩ := hs
  obtain ⟨bs, h6, rfl, hba⟩ := byt_fld ka h3
  cases h4
  rw [h6, len_ok hN hO h2 _ _ _ h5, arrL_byt (by decide)]
  exact ⟨.num bs.length, by simp [bytSem, opqB?_bytO], by simp⟩

theorem bget_list (hN : natOK (progC qs) ord) (hO : N.ok) {r : Name} {ms : List Nat} (hr' : uf (progC qs) ord fuel ufDepth r = some ms)
    {i j : Nat} (ho : ord.get g = some [i, j]) (h1 : treeO (progC qs) ord fuel g = some (bGet h r))
    (h2 : treeO (progC qs) ord fuel h = some (tDrop N h)) : ListB N qs g ⟨``ByteArray.get!, [some i, some j], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, bytKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons ka hk =>
  simp [bGet, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, u', h4, z, h5, hw⟩ := hs
  obtain ⟨bs, h6, rfl, hba⟩ := byt_fld ka h3
  cases h4
  obtain ⟨k, h7, rfl⟩ := drop_ok hN hO h2 _ _ _ _ h5
  rw [h6, num_psi h7, arrL_byt (by decide)]
  refine ⟨.num (bs[k]?.getD 0), by simp [bytSem, opqB?_bytO], ?_⟩
  rcases drop_cases (bs.map .num) k with ⟨h10, h11⟩ | ⟨u, l, h10, h11⟩
  · rw [h10] at hw
    simp [tag_nil hO] at hw
    rw [List.getElem?_map, Option.map_eq_none_iff] at h11
    cases (uf_ok hN _ hr' hw).num
    simp [h11, mods_zero]
  · rw [h10] at hw
    simp [tag_cons hO] at hw
    rw [List.getElem?_map] at h11
    obtain ⟨u', h12, rfl⟩ := Option.map_eq_some_iff.1 h11
    simp [h12, ← hw]

theorem bpush_list (hN : natOK (progC qs) ord) (hO : N.ok) {r₀ : Name} {ms : List Nat} (hr' : uf (progC qs) ord fuel ufDepth r₀ = some ms)
    (hm : red8 ms = true) {i j : Nat} (ho : ord.get g = some [i, j]) (h1 : treeO (progC qs) ord fuel g = some (bPush N r₀ h))
    (h2 : treeO (progC qs) ord fuel h = some (tSnoc N h)) : ListB N qs g ⟨``ByteArray.push, [some i, some j], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, bytKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons ka hk =>
  simp [bPush, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, u', h4, r, h5, r', h6, rfl⟩ := hs
  obtain ⟨bs, h7, rfl, hba⟩ := byt_fld ka h3
  cases h4
  obtain ⟨b, h8, rfl⟩ := (uf_ok hN _ hr' h5).red8 hm
  rw [h7, num_psi h8, snoc_ok hO h2 _ _ _ _ h6, arrL_byt (by decide)]
  exact ⟨bytO (bs ++ [b % 256]), by simp [bytSem, opqB?_bytO], by rw [← encB_eq]; simp⟩

theorem bset_list (hN : natOK (progC qs) ord) (hO : N.ok) {r₀ : Name} {ms : List Nat} (hr' : uf (progC qs) ord fuel ufDepth r₀ = some ms)
    (hm : red8 ms = true) {i j l : Nat} (ho : ord.get g = some [i, j, l])
    (h1 : treeO (progC qs) ord fuel g = some (bSet N r₀ h)) (h2 : treeO (progC qs) ord fuel h = some (tSet N h)) :
    ListB N qs g ⟨``ByteArray.set!, [some i, some j, some l], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, bytKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons ka hk =>
  simp [bSet, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, u', h4, r, h5, r', h6, rfl⟩ := hs
  obtain ⟨bs, h7, rfl, hba⟩ := byt_fld ka h3
  cases h4
  obtain ⟨b, h8, rfl⟩ := (uf_ok hN _ hr' h5).red8 hm
  obtain ⟨k, h9, rfl⟩ := set_ok hN hO h2 _ _ _ _ _ h6
  rw [h7, num_psi h8, num_psi h9, arrL_byt (by decide)]
  exact ⟨bytO (bs.set k (b % 256)), by simp [bytSem, opqB?_bytO], by rw [← encB_eq, List.map_set]⟩

theorem bempty_list (ho : ord.get g = some []) (h1 : treeO (progC qs) ord fuel g = some (bEmpty N)) :
    ListB N qs g ⟨``ByteArray.emptyWithCapacity, [none], none⟩ := by
  intro n vs w _ hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.args, List.map_cons, List.map_nil]
  simp [bEmpty, T.Sem, Op.Sem, Ar.val] at hs
  subst hs
  rw [arrL_byt (by decide)]
  exact ⟨bytO [], by simp [bytSem, pick], by rw [← encB_eq]; rfl⟩

theorem bapp_list (hO : N.ok) {i j : Nat} (ho : ord.get g = some [i, j]) (h1 : treeO (progC qs) ord fuel g = some (bApp N h))
    (h2 : treeO (progC qs) ord fuel h = some (tApp N h)) : ListB N qs g ⟨``ByteArray.append, [some i, some j], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, bytKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons ka hk => cases hk with | cons kb hk =>
  simp [bApp, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, u', h4, x, h5, x', h6, r, h7, rfl⟩ := hs
  obtain ⟨bs, h8, rfl, hba⟩ := byt_fld ka h3
  obtain ⟨cs, h9, rfl, hbb⟩ := byt_fld kb h5
  cases h4; cases h6
  rw [h8, h9, app_ok hO h2 _ _ _ _ h7, arrL_byt (by decide)]
  exact ⟨bytO (bs ++ cs), by simp [bytSem, opqB?_bytO], by rw [← encB_eq, List.map_append]⟩

/-- A builtin on two numbers returns only for two numbers. -/
theorem natF_two {f : Nat → Nat → Val} {k : Nat} {u w : IVal} (h : (natF f).2 [.num k, u] = some w) : ∃ a, u = .num a := by
  cases u with
  | num a => exact ⟨a, rfl⟩
  | ctor i os sc =>
    have h0 : toMono? (.num k) = some (.nat k) := rfl
    cases hv : toMono? (.ctor i os sc) with
    | none => simp [natF, ofMono, hv, h0] at h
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

theorem bext_list (hN : natOK (progC qs) ord) (hO : N.ok) {dr tk : Name} {i j l : Nat} (ho : ord.get g = some [i, j, l])
    (h1 : treeO (progC qs) ord fuel g = some (bExt N dr tk)) (h2 : treeO (progC qs) ord fuel dr = some (tDrop N dr))
    (h3 : treeO (progC qs) ord fuel tk = some (tTake N tk)) : ListB N qs g ⟨``ByteArray.extract, [some i, some j, some l], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, bytKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons ka hk =>
  simp [bExt, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h4, u', h5, r, h6, x, h7, y, h8, rfl⟩ := hs
  obtain ⟨bs, h9, rfl, hba⟩ := byt_fld ka h4
  cases h5
  obtain ⟨a, h10, rfl⟩ := drop_ok hN hO h2 _ _ _ _ h7
  rw [h10] at h6
  obtain ⟨c, h11⟩ : ∃ c, psi N.enc (pick vs (some l)) = .num c := by
    obtain ⟨ar, q, h12, h13⟩ := nat_call hN (by decide) h6
    cases sub_eq.symm.trans h12
    exact natF_num h13
  rw [h11] at h6
  cases sub_call hN h6
  obtain ⟨k, h12, rfl⟩ := take_ok hN hO h3 _ _ _ _ h8
  cases h12
  rw [h9, num_psi h10, num_psi h11, arrL_byt (by decide)]
  exact ⟨bytO ((bs.drop a).take (c - a)), by simp [bytSem, opqB?_bytO], by rw [← encB_eq, List.map_take, List.map_drop]⟩

theorem beq_list (hN : natOK (progC qs) ord) (hO : N.ok) {r₀ : Name} {ms : List Nat} (hr' : uf (progC qs) ord fuel ufDepth r₀ = some ms)
    (hm : idU ms = true) {i j : Nat} (ho : ord.get g = some [i, j]) (h1 : treeO (progC qs) ord fuel g = some (bEq h))
    (h2 : treeO (progC qs) ord fuel h = some (tEq N r₀ h)) : ListB N qs g ⟨``ByteArray.decEq, [some i, some j], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, bytKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons ka hk => cases hk with | cons kb hk =>
  simp [bEq, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, u', h4, x, h5, x', h6, h7⟩ := hs
  obtain ⟨bs, h8, rfl, hba⟩ := byt_fld ka h3
  obtain ⟨cs, h9, rfl, hbb⟩ := byt_fld kb h5
  cases h4; cases h6
  rw [h8, h9, eq_ok hN hO hr' hm h2 _ _ _ _ hba hbb h7, arrL_byt (by decide)]
  exact ⟨boolI (bs == cs), by simp [bytSem, opqB?_bytO], by simp [boolI]⟩

/-! ### `size` by the function for arrays

`ByteArray.size a` is `a.data.size` in Lean, and propositions mention it, so the front `.kernel` keeps this definition. -/

/-- byte array; `s` is the size of an array -/
def bSizeK (s : Name) : T := .bind (.proj 0 (.v 0)) <| .bind (.call s [.v 1]) <| .ret (.v 2)

theorem bsizeK_list (hN : natOK (progC qs) ord) (hO : N.ok) {s : Name} {i : Nat} (ho : ord.get g = some [i])
    (h1 : treeO (progC qs) ord fuel g = some (bSizeK s)) (h2 : treeO (progC qs) ord fuel s = some (oSize h))
    (h3 : treeO (progC qs) ord fuel h = some (tLen h)) : ListB N qs g ⟨``ByteArray.size, [some i], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, bytKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons ka hk =>
  simp [bSizeK, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h4, h5⟩ := hs
  obtain ⟨bs, h6, rfl, hba⟩ := byt_fld ka h4
  obtain ⟨m', -, h7⟩ := cut_run h2 h5
  simp [oSize, T.Sem, Op.Sem, Ar.val] at h7
  rw [h6, len_ok hN hO h3 _ _ _ h7, arrL_byt (by decide)]
  exact ⟨.num bs.length, by simp [bytSem, opqB?_bytO], by simp⟩

def pBSizeK (impls : List Name) : PrimOp where
  sig := sigB ``ByteArray.size
  impls := impls
  check P ord fuel N g e := match ord.get g, callsO P ord fuel g with
    | some [i], [s] => match callsO P ord fuel s with
      | [h] => decide (e = ⟨``ByteArray.size, [some i], none⟩) && decide (treeO P ord fuel g = some (bSizeK s)) &&
          decide (treeO P ord fuel s = some (oSize h)) && decide (treeO P ord fuel h = some (tLen h))
      | _ => false
    | _, _ => false
  find P fuel N g := do
    let (ar, t) ← treeD P fuel g
    let [s] := t.calls | none
    let (as, u) ← treeD P fuel s
    let [h] := u.calls | none
    let (ah, _) ← treeD P fuel h
    let oh ← (picks 1 (List.range ah)).find? fun o => treeO P [(h, o)] fuel h == some (tLen h)
    let os ← (picks 1 (List.range as)).find? fun o => treeO P [(s, o), (h, oh)] fuel s == some (oSize h)
    let o ← (picks 1 (List.range ar)).find? fun o => treeO P [(g, o), (s, os), (h, oh)] fuel g == some (bSizeK s)
    return (⟨``ByteArray.size, o.map some, none⟩, [(g, o), (s, os), (h, oh)])
  ok hN hO hu hc := by
    haveI := hu bytR List.mem_cons_self
    split at hc
    · rename_i ho _
      split at hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := hc
        exact bsizeK_list hN hO ho h1 h2 h3
      · cases hc
    · cases hc

/-! ## The records -/

/-- A tree with the first two functions that it calls. -/
def top2 (t : Ns → Name → Name → T) (N : Ns) (hs : List Name) : T := t N (hs.headD .anonymous) (hs.tail.headD .anonymous)

def nBSize : Tmpl := ⟨1, fun | [i] => [some i] | _ => [], top1 fun _ => bSize, [.tree 1 fun _ => tLen], none⟩
def nBGet : Tmpl := ⟨2, fun | [i, j] => [some i, some j] | _ => [], top2 fun _ => bGet, [.tree 2 tDrop, .un fun _ => true], none⟩
def nBPush : Tmpl := ⟨2, fun | [i, j] => [some i, some j] | _ => [], top2 bPush, [.un red8, .tree 2 tSnoc], none⟩
def nBSet : Tmpl := ⟨3, fun | [i, j, l] => [some i, some j, some l] | _ => [], top2 bSet, [.un red8, .tree 3 tSet], none⟩
def nBEmpty : Tmpl := ⟨0, fun _ => [none], fun N _ => bEmpty N, [], none⟩
def nBApp : Tmpl := ⟨2, fun | [i, j] => [some i, some j] | _ => [], top1 bApp, [.tree 2 tApp], none⟩
def nBExt : Tmpl := ⟨3, fun | [i, j, l] => [some i, some j, some l] | _ => [],
  top2 bExt, [.tree 2 tDrop, .tree 2 tTake], none⟩

/-- An operation on byte arrays by its trees. -/
def PrimOp.byt (b : Name) (impls : List Name) (M : Tmpl)
    (ok : ∀ {qs : List (Decl .impure)} {ord : Ord} {fuel : Nat} {N : Ns} {g : Name} {o : List Nat} {hs : List Name} [Knows N.reps bytR],
      natOK (progC qs) ord → N.ok → ord.get g = some o → o.length = M.ar → treeO (progC qs) ord fuel g = some (M.top N hs) →
        auxB (progC qs) ord fuel N M.aux hs = true → ListB N qs g ⟨b, M.args o, M.j⟩) (hb : b ∈ bytNames := by decide) : PrimOp :=
  .ofTmpl (sigB b hb) impls M fun hN hO hu => haveI := hu bytR List.mem_cons_self; ok hN hO

def pBSize (impls : List Name) : PrimOp := .byt ``ByteArray.size impls nBSize fun hN hO ho hl ht ha => by
  obtain ⟨i, rfl⟩ := len_one hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact bsize_list hN hO ho ht h2
def pBGet (impls : List Name) : PrimOp := .byt ``ByteArray.get! impls nBGet fun hN hO ho hl ht ha => by
  obtain ⟨i, j, rfl⟩ := len_two hl; obtain ⟨h, r, rfl, ⟨ms, h3, -⟩, h2⟩ := aux_nu ha; exact bget_list hN hO h3 ho ht h2
def pBPush (impls : List Name) : PrimOp := .byt ``ByteArray.push impls nBPush fun hN hO ho hl ht ha => by
  obtain ⟨i, j, rfl⟩ := len_two hl; obtain ⟨r, h, rfl, ⟨ms, h3, h4⟩, h2⟩ := aux_un ha; exact bpush_list hN hO h3 h4 ho ht h2
def pBSet (impls : List Name) : PrimOp := .byt ``ByteArray.set! impls nBSet fun hN hO ho hl ht ha => by
  obtain ⟨i, j, l, rfl⟩ := len_three hl; obtain ⟨r, h, rfl, ⟨ms, h3, h4⟩, h2⟩ := aux_un ha; exact bset_list hN hO h3 h4 ho ht h2
def pBEmpty (impls : List Name) : PrimOp := .byt ``ByteArray.emptyWithCapacity impls nBEmpty fun _ _ ho hl ht _ => by
  cases List.length_eq_zero_iff.1 hl; exact bempty_list ho ht
def pBApp (impls : List Name) : PrimOp := .byt ``ByteArray.append impls nBApp fun _ hO ho hl ht ha => by
  obtain ⟨i, j, rfl⟩ := len_two hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact bapp_list hO ho ht h2
def pBExt (impls : List Name) : PrimOp := .byt ``ByteArray.extract impls nBExt fun hN hO ho hl ht ha => by
  obtain ⟨i, j, l, rfl⟩ := len_three hl; obtain ⟨h, h', rfl, h2, h3⟩ := aux_two ha; exact bext_list hN hO ho ht h2 h3
/-- The comparison: the function on lists calls a function on one number. -/
def pBEq (impls : List Name) : PrimOp where
  sig := sigB ``ByteArray.decEq
  impls := impls
  check P ord fuel N g e := match ord.get g, callsO P ord fuel g with
    | some [i, j], [h] => match callsO P ord fuel h with
      | r :: _ => decide (e = ⟨``ByteArray.decEq, [some i, some j], none⟩) && decide (treeO P ord fuel g = some (bEq h)) &&
          unB P ord fuel idU r && decide (treeO P ord fuel h = some (tEq N r h))
      | _ => false
    | _, _ => false
  find P fuel N g := do
    let (ar, t) ← treeD P fuel g
    let [h] := t.calls | none
    let (ah, u) ← treeD P fuel h
    let r :: _ := u.calls | none
    let or ← ufOrd P fuel ufDepth r
    let oh ← (picks 2 (List.range ah)).find? fun o => treeO P ((h, o) :: or) fuel h == some (tEq N r h)
    let o ← (picks 2 (List.range ar)).find? fun o => treeO P ((g, o) :: (h, oh) :: or) fuel g == some (bEq h)
    return (⟨``ByteArray.decEq, o.map some, none⟩, (g, o) :: (h, oh) :: or)
  ok hN hO hu hc := by
    haveI := hu bytR List.mem_cons_self
    split at hc
    · rename_i ho _
      split at hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := hc
        obtain ⟨ms, h4, h5⟩ := unB_ok h2
        exact beq_list hN hO h4 h5 ho h1 h3
      · cases hc
    · cases hc

end Middle.Inline.Arr
