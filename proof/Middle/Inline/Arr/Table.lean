import Middle.Inline.Arr.SigA

/-!
# Arrays as an instance of the interface

One theorem for each operation: if the code of `g` and of the function on lists that it calls have the trees of `Lists.lean`, `g` computes the array
function (`ListOK`). `pPush`, …: the records of the operations; that of the type is `arrT` (`RecA.lean`).
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl

namespace Middle.Inline.Arr

variable {qs : List (Decl .impure)} {ord : Ord} {N : Ns} {fuel : Nat} {g h : Name}

/-- The function `g` computes the entry `e` for a builtin of arrays. -/
abbrev ListA (N : Ns) (qs : List (Decl .impure)) (g : Name) (e : Ent) : Prop := ListOK N.enc (progC qs) (arrKinds e.b) g e

theorem num_psi {v : IVal} {k : Nat} (h : psi N.enc v = .num k) : v = .num k := psi_num_inv h

theorem pick_eq {vs : List IVal} {i : Nat} (hi : i < vs.length) : (vs.map (psi N.enc))[i]?.getD .erased = psi N.enc (pick vs (some i)) := by
  simp [pick, hi]

/-- How the proofs start: the parameters that count, and the run of the tree. -/
theorem start {t : T} {o : List Nat} (ht : treeO (progC qs) ord fuel g = some t) (ho : ord.get g = some o) {n : Nat} {vs : List IVal}
    {w : IVal} (hr : callDecl (progC qs) n g (vs.map (psi N.enc)) = .ok w) :
    ∃ m, t.Sem (CallV (progC qs) ord m) (o.map fun i => psi N.enc (pick vs (some i))) w := by
  obtain ⟨h1, h2⟩ := call_view ht ho hr
  have h3 : (o.map fun i => (vs.map (psi N.enc))[i]?.getD .erased) = o.map fun i => psi N.enc (pick vs (some i)) :=
    List.map_congr_left fun i hi => pick_eq (by simpa using h1 i hi)
  rw [h3] at h2
  obtain ⟨m, -, h4⟩ := cut_run ht h2
  exact ⟨m, h4⟩

section
variable [Knows N.reps arrR]

/-- An argument that is an array: its object has the list as its field, or the code is stuck. -/
theorem arr_fld {v : IVal} (hk : (Kd.opq arrR).ok v) {u : IVal} (hf : fld 0 (psi N.enc v) = some u) :
    ∃ us, v = .pap arrN us ∧ u = N.L (us.map (psi N.enc)) := by
  rcases hk with ⟨us, rfl, -⟩ | rfl | ⟨s, rfl⟩
  · rw [show arrR.tag = arrN from rfl, psi_A] at hf
    cases hf; exact ⟨us, rfl, rfl⟩
  · simp [fld] at hf
  · simp [fld] at hf

/-- The object of an array. -/
theorem enc_eq (us : List IVal) : IVal.ctor N.ca [N.L (us.map (psi N.enc))] [] = psi N.enc (.pap arrN us) := by
  rw [psi_A]; rfl

theorem push_list (hO : N.ok) {i j : Nat} (ho : ord.get g = some [i, j]) (h1 : treeO (progC qs) ord fuel g = some (oPush N h))
    (h2 : treeO (progC qs) ord fuel h = some (tSnoc N h)) : ListA N qs g ⟨``Array.push, [none, some i, some j], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, arrKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons _ hk => cases hk with | cons ka hk =>
  simp [oPush, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, r, h4, rfl⟩ := hs
  obtain ⟨us, h5, rfl⟩ := arr_fld ka h3
  rw [h5, snoc_ok hO h2 _ _ _ _ h4]
  exact ⟨.pap arrN (us ++ [pick vs (some j)]), by simp [arrL, arrO, opqOf?], by rw [← enc_eq]; simp⟩

theorem size_list (hN : natOK (progC qs) ord) (hO : N.ok) {i : Nat} (ho : ord.get g = some [i])
    (h1 : treeO (progC qs) ord fuel g = some (oSize h)) (h2 : treeO (progC qs) ord fuel h = some (tLen h)) :
    ListA N qs g ⟨``Array.size, [none, some i], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, arrKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons _ hk => cases hk with | cons ka hk =>
  simp [oSize, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, h4⟩ := hs
  obtain ⟨us, h5, rfl⟩ := arr_fld ka h3
  rw [h5, len_ok hN hO h2 _ _ _ h4]
  exact ⟨.num us.length, by simp [arrL, arrO, opqOf?], by simp⟩

theorem getD_list (hN : natOK (progC qs) ord) (hO : N.ok) {i₀ i j : Nat} (ho : ord.get g = some [i₀, i, j])
    (h1 : treeO (progC qs) ord fuel g = some (oGetD h)) (h2 : treeO (progC qs) ord fuel h = some (tDrop N h)) :
    ListA N qs g ⟨``Array.get!Internal, [none, some i₀, some i, some j], some (1, 0)⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, arrKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons _ hk => cases hk with | cons kd hk => cases hk with | cons ka hk => cases hk with | cons kn hk =>
  simp [oGetD, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨d, h6, u, h3, r, h4, hw⟩ := hs
  obtain ⟨us, h5, rfl⟩ := arr_fld ka h3
  obtain ⟨ci, d', os, h7, h8⟩ : ∃ ci d os, pick vs (some i₀) = .ctor ci os [] ∧ os[0]? = some d := by
    rcases kd with kd | kd | ⟨s, kd⟩
    · exact kd
    · rw [kd] at h6; simp [fld] at h6
    · rw [kd] at h6; simp [fld] at h6
  rw [h7] at h6
  simp [fld, h8] at h6
  subst h6
  obtain ⟨k, h9, rfl⟩ := drop_ok hN hO h2 _ _ _ _ h4
  rw [h5, h7, num_psi h9]
  refine ⟨us[k]?.getD d', by simp [arrL, arrO, opqOf?, h8], ?_⟩
  rcases drop_cases (us.map (psi N.enc)) k with ⟨h10, h11⟩ | ⟨u, l, h10, h11⟩
  · rw [h10] at hw
    simp [tag_nil hO] at hw
    rw [List.getElem?_map, Option.map_eq_none_iff] at h11
    simp [h11, hw]
  · rw [h10] at hw
    simp [tag_cons hO] at hw
    rw [List.getElem?_map] at h11
    obtain ⟨u', h12, rfl⟩ := Option.map_eq_some_iff.1 h11
    simp [h12, hw]

/-- The element, with the default value itself as the first argument (the front `.kernel`). -/
theorem getV_list (hN : natOK (progC qs) ord) (hO : N.ok) {i₀ i j : Nat} (ho : ord.get g = some [i₀, i, j])
    (h1 : treeO (progC qs) ord fuel g = some (oGetV h)) (h2 : treeO (progC qs) ord fuel h = some (tDrop N h)) :
    ListA N qs g ⟨``Array.get!Internal, [none, some i₀, some i, some j], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, arrKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons _ hk => cases hk with | cons _ hk => cases hk with | cons ka hk =>
  simp [oGetV, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, r, h4, hw⟩ := hs
  obtain ⟨us, h5, rfl⟩ := arr_fld ka h3
  obtain ⟨k, h9, rfl⟩ := drop_ok hN hO h2 _ _ _ _ h4
  rw [h5, num_psi h9]
  refine ⟨us[k]?.getD (pick vs (some i₀)), by simp [arrL, arrO, opqOf?], ?_⟩
  rcases drop_cases (us.map (psi N.enc)) k with ⟨h10, h11⟩ | ⟨u, l, h10, h11⟩
  · rw [h10] at hw
    simp [tag_nil hO] at hw
    rw [List.getElem?_map, Option.map_eq_none_iff] at h11
    simp [h11, hw]
  · rw [h10] at hw
    simp [tag_cons hO] at hw
    rw [List.getElem?_map] at h11
    obtain ⟨u', h12, rfl⟩ := Option.map_eq_some_iff.1 h11
    simp [h12, hw]

theorem getI_list (hN : natOK (progC qs) ord) (hO : N.ok) {i j : Nat} (ho : ord.get g = some [i, j])
    (h1 : treeO (progC qs) ord fuel g = some (oGetI N h)) (h2 : treeO (progC qs) ord fuel h = some (tGetI N h)) :
    ListA N qs g ⟨``Array.getInternal, [none, some i, some j, none], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, arrKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons _ hk => cases hk with | cons ka hk =>
  simp [oGetI, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, h4⟩ := hs
  obtain ⟨us, h5, rfl⟩ := arr_fld ka h3
  obtain ⟨k, h6, h7⟩ := getI_ok hN hO h2 _ _ _ _ h4
  rw [h5, num_psi h6]
  rw [List.getElem?_map] at h7
  obtain ⟨w', h8, rfl⟩ := Option.map_eq_some_iff.1 h7
  exact ⟨w', by simp [arrL, arrO, opqOf?, h8], rfl⟩

/-- The code of both functions that write: `b` is `Array.set` or `Array.set!`. -/
theorem set_aux (hN : natOK (progC qs) ord) (hO : N.ok) {i j l : Nat} (ho : ord.get g = some [i, j, l])
    (h1 : treeO (progC qs) ord fuel g = some (oSet N h)) (h2 : treeO (progC qs) ord fuel h = some (tSet N h)) {n : Nat} {vs : List IVal}
    {w : IVal} (ka : (Kd.opq arrR).ok (pick vs (some i))) (hr : callDecl (progC qs) n g (vs.map (psi N.enc)) = .ok w) :
    ∃ us k, pick vs (some i) = .pap arrN us ∧ pick vs (some j) = .num k ∧ w = psi N.enc (.pap arrN (us.set k (pick vs (some l)))) := by
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp [oSet, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, r, h4, rfl⟩ := hs
  obtain ⟨us, h5, rfl⟩ := arr_fld ka h3
  obtain ⟨k, h6, rfl⟩ := set_ok hN hO h2 _ _ _ _ _ h4
  exact ⟨us, k, h5, num_psi h6, by rw [← enc_eq, List.map_set]⟩

theorem set_list (hN : natOK (progC qs) ord) (hO : N.ok) {i j l : Nat} (ho : ord.get g = some [i, j, l])
    (h1 : treeO (progC qs) ord fuel g = some (oSet N h)) (h2 : treeO (progC qs) ord fuel h = some (tSet N h)) :
    ListA N qs g ⟨``Array.set!, [none, some i, some j, some l], none⟩ := by
  intro n vs w hk hr
  simp only [Ent.kinds, arrKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons _ hk => cases hk with | cons ka hk =>
  obtain ⟨us, k, h3, h4, rfl⟩ := set_aux hN hO ho h1 h2 ka hr
  exact ⟨_, by simp [arrL, arrO, opqOf?, h3, h4], rfl⟩

theorem setI_list (hN : natOK (progC qs) ord) (hO : N.ok) {i j l : Nat} (ho : ord.get g = some [i, j, l])
    (h1 : treeO (progC qs) ord fuel g = some (oSet N h)) (h2 : treeO (progC qs) ord fuel h = some (tSet N h)) :
    ListA N qs g ⟨``Array.set, [none, some i, some j, some l, none], none⟩ := by
  intro n vs w hk hr
  simp only [Ent.kinds, arrKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons _ hk => cases hk with | cons ka hk =>
  obtain ⟨us, k, h3, h4, rfl⟩ := set_aux hN hO ho h1 h2 ka hr
  exact ⟨_, by simp [arrL, arrO, opqOf?, h3, h4], rfl⟩

theorem pop_list (hO : N.ok) {i : Nat} (ho : ord.get g = some [i]) (h1 : treeO (progC qs) ord fuel g = some (oPop N h))
    (h2 : treeO (progC qs) ord fuel h = some (tPop N h)) : ListA N qs g ⟨``Array.pop, [none, some i], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, arrKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons _ hk => cases hk with | cons ka hk =>
  simp [oPop, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h3, r, h4, rfl⟩ := hs
  obtain ⟨us, h5, rfl⟩ := arr_fld ka h3
  rw [h5, pop_ok hO h2 _ _ _ h4]
  exact ⟨.pap arrN us.dropLast, by simp [arrL, arrO, opqOf?], by rw [← enc_eq, List.map_dropLast]⟩

theorem rep_list (hN : natOK (progC qs) ord) (hO : N.ok) {i j : Nat} (ho : ord.get g = some [i, j])
    (h1 : treeO (progC qs) ord fuel g = some (oRep N h)) (h2 : treeO (progC qs) ord fuel h = some (tRep N h)) :
    ListA N qs g ⟨``Array.replicate, [none, some i, some j], none⟩ := by
  intro n vs w _ hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.args, List.map_cons, List.map_nil]
  simp [oRep, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨r, h4, rfl⟩ := hs
  obtain ⟨k, h6, rfl⟩ := rep_ok hN hO h2 _ _ _ _ h4
  rw [num_psi h6]
  exact ⟨.pap arrN (List.replicate k (pick vs (some j))), by simp [arrL, arrO], by rw [← enc_eq, List.map_replicate]⟩

theorem empty_list {b : Name} (hb : b = ``Array.mkEmpty ∨ b = ``Array.emptyWithCapacity) (ho : ord.get g = some [])
    (h1 : treeO (progC qs) ord fuel g = some (oEmpty N)) : ListA N qs g ⟨b, [none, none], none⟩ := by
  intro n vs w _ hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.args, List.map_cons, List.map_nil]
  simp [oEmpty, T.Sem, Op.Sem, Ar.val] at hs
  subst hs
  refine ⟨.pap arrN [], ?_, by rw [← enc_eq]; rfl⟩
  rcases hb with rfl | rfl <;> simp [arrL, arrO]

theorem getK_list (hN : natOK (progC qs) ord) (hO : N.ok) {dr hd k₀ k₁ f : Name} {i j : Nat} (ho : ord.get g = some [i, j])
    (h1 : treeO (progC qs) ord fuel g = some (oGetK N dr hd)) (h2 : treeO (progC qs) ord fuel dr = some (tDrop N dr))
    (h3 : treeO (progC qs) ord fuel hd = some (tHead N k₀ k₁)) (h4 : treeO (progC qs) ord fuel k₀ = some (tStop N f))
    (h5 : treeO (progC qs) ord fuel f = some (tLoop N f)) (h6 : treeO (progC qs) ord fuel k₁ = some (.ret (.v 0))) :
    ListA N qs g ⟨``Array.getInternal, [none, some i, some j, none], none⟩ := by
  intro n vs w hk hr
  obtain ⟨m, hs⟩ := start h1 ho hr
  simp only [Ent.kinds, arrKinds, Ent.args, List.map_cons, List.map_nil] at hk ⊢
  cases hk with | cons _ hk => cases hk with | cons ka hk =>
  simp [oGetK, T.Sem, Op.Sem, Ar.val] at hs
  obtain ⟨u, h7, r, h8, h9⟩ := hs
  obtain ⟨us, h10, rfl⟩ := arr_fld ka h7
  obtain ⟨k, h11, rfl⟩ := drop_ok hN hO h2 _ _ _ _ h8
  have h12 := head_ok hO h3 h4 h5 h6 h9
  rw [h10, num_psi h11]
  rw [List.getElem?_drop, Nat.add_zero, List.getElem?_map] at h12
  obtain ⟨w', h13, rfl⟩ := Option.map_eq_some_iff.1 h12
  exact ⟨w', by simp [arrL, arrO, opqOf?, h13], rfl⟩

end

/-! ## The records -/

theorem unB_ok {P : IProg} {p : List Nat → Bool} (h' : unB P ord fuel p h = true) : ∃ ms, uf P ord fuel ufDepth h = some ms ∧ p ms = true :=
  (Option.any_eq_true_iff_get _ _).1 h' |>.elim fun h1 h2 => ⟨_, (Option.some_get h1).symm, h2⟩

/-- A function on one number, and a function with a tree. -/
theorem aux_un {p : List Nat → Bool} {k : Nat} {t : Ns → Name → T} {P : IProg} {hs : List Name}
    (h : auxB P ord fuel N [.un p, .tree k t] hs = true) :
    ∃ r h, hs = [r, h] ∧ (∃ ms, uf P ord fuel ufDepth r = some ms ∧ p ms = true) ∧ treeO P ord fuel h = some (t N h) := by
  match hs, h with
  | [r, h], h' => simp only [auxB, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h'; exact ⟨r, h, rfl, unB_ok h'.1, h'.2⟩
  | [], h' => cases h'
  | [_], h' => simp [auxB] at h'
  | _ :: _ :: _ :: _, h' => simp [auxB] at h'

/-- A function with a tree, and a function on one number. -/
theorem aux_nu {p : List Nat → Bool} {k : Nat} {t : Ns → Name → T} {P : IProg} {hs : List Name}
    (h : auxB P ord fuel N [.tree k t, .un p] hs = true) :
    ∃ h r, hs = [h, r] ∧ (∃ ms, uf P ord fuel ufDepth r = some ms ∧ p ms = true) ∧ treeO P ord fuel h = some (t N h) := by
  match hs, h with
  | [h, r], h' => simp only [auxB, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h'; exact ⟨h, r, rfl, unB_ok h'.2, h'.1⟩
  | [], h' => cases h'
  | [_], h' => simp [auxB] at h'
  | _ :: _ :: _ :: _, h' => simp [auxB] at h'

theorem aux_one {k : Nat} {t : Ns → Name → T} {P : IProg} {hs : List Name} (h : auxB P ord fuel N [.tree k t] hs = true) :
    ∃ h, hs = [h] ∧ treeO P ord fuel h = some (t N h) := by
  match hs, h with
  | [h], h' => simp only [auxB, Bool.and_true, decide_eq_true_eq] at h'; exact ⟨h, rfl, h'⟩
  | [], h' => cases h'
  | _ :: _ :: _, h' => simp [auxB] at h'

theorem aux_two {k k' : Nat} {t t' : Ns → Name → T} {P : IProg} {hs : List Name} (h : auxB P ord fuel N [.tree k t, .tree k' t'] hs = true) :
    ∃ h h', hs = [h, h'] ∧ treeO P ord fuel h = some (t N h) ∧ treeO P ord fuel h' = some (t' N h') := by
  match hs, h with
  | [h, h'], h'' => simp only [auxB, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h''; exact ⟨h, h', rfl, h''⟩
  | [], h' => cases h'
  | [_], h' => simp [auxB] at h'
  | _ :: _ :: _ :: _, h' => simp [auxB] at h'

/-- A tree with the first function that it calls. -/
def top1 (t : Ns → Name → T) (N : Ns) (hs : List Name) : T := t N (hs.headD .anonymous)

def mPush : Tmpl := ⟨2, fun | [i, j] => [none, some i, some j] | _ => [], top1 oPush, [.tree 2 tSnoc], none⟩
def mSize : Tmpl := ⟨1, fun | [i] => [none, some i] | _ => [], top1 fun _ => oSize, [.tree 1 fun _ => tLen], none⟩
def mGetD : Tmpl := ⟨3, fun | [i₀, i, j] => [none, some i₀, some i, some j] | _ => [], top1 fun _ => oGetD, [.tree 2 tDrop], some (1, 0)⟩
def mGetV : Tmpl := ⟨3, fun | [i₀, i, j] => [none, some i₀, some i, some j] | _ => [], top1 fun _ => oGetV, [.tree 2 tDrop], none⟩
def mGetI : Tmpl := ⟨2, fun | [i, j] => [none, some i, some j, none] | _ => [], top1 oGetI, [.tree 2 tGetI], none⟩
def mSetB : Tmpl := ⟨3, fun | [i, j, l] => [none, some i, some j, some l] | _ => [], top1 oSet, [.tree 3 tSet], none⟩
def mSet : Tmpl := ⟨3, fun | [i, j, l] => [none, some i, some j, some l, none] | _ => [], top1 oSet, [.tree 3 tSet], none⟩
def mPop : Tmpl := ⟨1, fun | [i] => [none, some i] | _ => [], top1 oPop, [.tree 1 tPop], none⟩
def mRep : Tmpl := ⟨2, fun | [i, j] => [none, some i, some j] | _ => [], top1 oRep, [.tree 2 tRep], none⟩
def mEmpty : Tmpl := ⟨0, fun _ => [none, none], fun N _ => oEmpty N, [], none⟩

theorem len_one {o : List Nat} (h : o.length = 1) : ∃ i, o = [i] := List.length_eq_one_iff.1 h
theorem len_two {o : List Nat} (h : o.length = 2) : ∃ i j, o = [i, j] := by
  match o, h with | [i, j], _ => exact ⟨i, j, rfl⟩
theorem len_three {o : List Nat} (h : o.length = 3) : ∃ i j l, o = [i, j, l] := by
  match o, h with | [i, j, l], _ => exact ⟨i, j, l, rfl⟩

/-- An operation on arrays by its trees. -/
def PrimOp.arr (b : Name) (impls : List Name) (M : Tmpl)
    (ok : ∀ {qs : List (Decl .impure)} {ord : Ord} {fuel : Nat} {N : Ns} {g : Name} {o : List Nat} {hs : List Name} [Knows N.reps arrR],
      natOK (progC qs) ord → N.ok → ord.get g = some o → o.length = M.ar → treeO (progC qs) ord fuel g = some (M.top N hs) →
        auxB (progC qs) ord fuel N M.aux hs = true → ListA N qs g ⟨b, M.args o, M.j⟩) (hb : b ∈ arrNames := by decide) : PrimOp :=
  .ofTmpl (sigA b hb) impls M fun hN hO hu => haveI := hu arrR List.mem_cons_self; ok hN hO

def pPush (impls : List Name) : PrimOp := .arr ``Array.push impls mPush fun _ hO ho hl ht ha => by
  obtain ⟨i, j, rfl⟩ := len_two hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact push_list hO ho ht h2
def pSize (impls : List Name) : PrimOp := .arr ``Array.size impls mSize fun hN hO ho hl ht ha => by
  obtain ⟨i, rfl⟩ := len_one hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact size_list hN hO ho ht h2
def pGetD (impls : List Name) : PrimOp := .arr ``Array.get!Internal impls mGetD fun hN hO ho hl ht ha => by
  obtain ⟨i₀, i, j, rfl⟩ := len_three hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact getD_list hN hO ho ht h2
def pGetV (impls : List Name) : PrimOp := .arr ``Array.get!Internal impls mGetV fun hN hO ho hl ht ha => by
  obtain ⟨i₀, i, j, rfl⟩ := len_three hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact getV_list hN hO ho ht h2
def pGetI (impls : List Name) : PrimOp := .arr ``Array.getInternal impls mGetI fun hN hO ho hl ht ha => by
  obtain ⟨i, j, rfl⟩ := len_two hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact getI_list hN hO ho ht h2
def pSetB (impls : List Name) : PrimOp := .arr ``Array.set! impls mSetB fun hN hO ho hl ht ha => by
  obtain ⟨i, j, l, rfl⟩ := len_three hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact set_list hN hO ho ht h2
def pSet (impls : List Name) : PrimOp := .arr ``Array.set impls mSet fun hN hO ho hl ht ha => by
  obtain ⟨i, j, l, rfl⟩ := len_three hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact setI_list hN hO ho ht h2
def pPop (impls : List Name) : PrimOp := .arr ``Array.pop impls mPop fun _ hO ho hl ht ha => by
  obtain ⟨i, rfl⟩ := len_one hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact pop_list hO ho ht h2
def pRep (impls : List Name) : PrimOp := .arr ``Array.replicate impls mRep fun hN hO ho hl ht ha => by
  obtain ⟨i, j, rfl⟩ := len_two hl; obtain ⟨h, rfl, h2⟩ := aux_one ha; exact rep_list hN hO ho ht h2
def pEmpty (impls : List Name) : PrimOp := .arr ``Array.mkEmpty impls mEmpty fun _ _ ho hl ht _ => by
  cases List.length_eq_zero_iff.1 hl; exact empty_list (.inl rfl) ho ht

/-! ### `getInternal` of the front `.kernel`: the functions that it calls call others -/

def callsO (P : IProg) (ord : Ord) (fuel : Nat) (g : Name) : List Name := ((treeO P ord fuel g).map T.calls).getD []

def entK (P : IProg) (ord : Ord) (fuel : Nat) (N : Ns) (g : Name) (e : Ent) : Bool :=
  match ord.get g, callsO P ord fuel g with
  | some [i, j], [dr, hd] => match callsO P ord fuel hd with
    | [k₀, k₁] => match callsO P ord fuel k₀ with
      | [f] => decide (e = ⟨``Array.getInternal, [none, some i, some j, none], none⟩) &&
          decide (treeO P ord fuel g = some (oGetK N dr hd)) && decide (treeO P ord fuel dr = some (tDrop N dr)) &&
          decide (treeO P ord fuel hd = some (tHead N k₀ k₁)) && decide (treeO P ord fuel k₀ = some (tStop N f)) &&
          decide (treeO P ord fuel f = some (tLoop N f)) && decide (treeO P ord fuel k₁ = some (.ret (.v 0)))
      | _ => false
    | _ => false
  | _, _ => false

theorem entK_ok [Knows N.reps arrR] (hN : natOK (progC qs) ord) (hO : N.ok) {e : Ent} (hc : entK (progC qs) ord fuel N g e = true) :
    ListOK N.enc (progC qs) (arrKinds ``Array.getInternal) g e := by
  unfold entK at hc
  split at hc
  · rename_i ho _
    split at hc
    · split at hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hc
        exact getK_list hN hO ho h3 h4 h5 h6 h7 h8
      · cases hc
    · cases hc
  · cases hc

/-- The search for `entK`. -/
def findK (P : IProg) (fuel : Nat) (N : Ns) (g : Name) : Option (Ent × Ord) := do
  let calls (h : Name) : Option (Nat × List Name) := (treeD P fuel h).map fun q => (q.1, q.2.calls)
  let (ar, [dr, hd]) ← calls g | none
  let (ad, _) ← calls dr
  let (ah, [k₀, k₁]) ← calls hd | none
  let (_, [f]) ← calls k₀ | none
  let (a₁, _) ← calls k₁
  let od ← (picks 2 (List.range ad)).find? fun o => treeO P [(dr, o)] fuel dr == some (tDrop N dr)
  let o₁ ← (picks 1 (List.range a₁)).find? fun o => treeO P [(k₁, o)] fuel k₁ == some (.ret (.v 0))
  let (af, _) ← calls f
  let of ← (picks 1 (List.range af)).find? fun o => treeO P [(f, o)] fuel f == some (tLoop N f)
  let ks : Ord := [(k₀, []), (f, of), (k₁, o₁)]
  let oh ← (picks 1 (List.range ah)).find? fun o => treeO P ((hd, o) :: ks) fuel hd == some (tHead N k₀ k₁)
  let hs : Ord := (dr, od) :: (hd, oh) :: ks
  let o ← (picks 2 (List.range ar)).find? fun o => treeO P ((g, o) :: hs) fuel g == some (oGetK N dr hd)
  let [i, j] := o | none
  return (⟨``Array.getInternal, [none, some i, some j, none], none⟩, (g, o) :: hs)

def pGetK (impls : List Name) : PrimOp where
  sig := sigA ``Array.getInternal
  impls := impls
  check := entK
  find := findK
  ok hN hO hu h := haveI := hu arrR List.mem_cons_self; entK_ok hN hO h

end Middle.Inline.Arr
