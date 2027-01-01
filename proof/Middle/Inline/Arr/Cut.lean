import Middle.Inline.Arr.Tree

/-!
# The parameters of a tree in a chosen order

Pass B orders the parameters of a function by its captured variables, so the order differs between functions with the same text; and it passes types
and proofs that the function does not use. `ord g` gives, for a function `g`, the positions of the parameters that count, in the order of the template.

* `T.cut`: the tree with these parameters only; calls are changed in the same way. It fails if the tree reads another parameter.
* `CallV`: a call, with the arguments in the chosen order.
* **`cut_run`**: a call returns what the changed tree allows.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

namespace Middle.Inline.Arr

/-- The positions of the parameters that count. A function without an entry keeps its parameters. -/
abbrev Ord := List (Name × List Nat)

def Ord.get (ord : Ord) (g : Name) : Option (List Nat) := (ord.find? (·.1 == g)).map (·.2)

/-- The members of `l` at the positions `o`. -/
def sel {α : Type} (o : List Nat) (l : List α) : Option (List α) := o.mapM (l[·]?)

def Ar.cut (ar : Nat) (o : List Nat) : Ar → Option Ar
  | .er => some .er
  | .v k => if k < ar then (o.findIdx? (· == k)).map .v else some (.v (k - ar + o.length))

def cutCall (ord : Ord) (g : Name) (as : List Ar) : Option (List Ar) :=
  match ord.get g with
  | some o => sel o as
  | none => some as

def Op.cut (ord : Ord) (ar : Nat) (o : List Nat) : Op → Option Op
  | .nat n => some (.nat n)
  | .ctor i as => (as.mapM (Ar.cut ar o)).map (.ctor i)
  | .proj i x => (x.cut ar o).map (.proj i)
  | .call g as => (cutCall ord g as).bind fun bs => (bs.mapM (Ar.cut ar o)).map (.call g)
  | .pap g as => (as.mapM (Ar.cut ar o)).map (.pap g)

def T.cut (ord : Ord) (ar : Nat) (o : List Nat) : T → Option T
  | .no => some .no
  | .ret x => (x.cut ar o).map .ret
  | .bind q k => (q.cut ord ar o).bind fun q' => (k.cut ord ar o).map (.bind q')
  | .ite x t₀ t₁ => (x.cut ar o).bind fun x' => (t₀.cut ord ar o).bind fun u₀ => (t₁.cut ord ar o).map (.ite x' u₀)

/-- **The tree of `g` in the order `ord`.** -/
def treeO (P : IProg) (ord : Ord) (fuel : Nat) (g : Name) : Option T :=
  (ord.get g).bind fun o => (treeD P fuel g).bind fun q => if o.all (decide <| · < q.1) then q.2.cut ord q.1 o else none

/-- What the arguments of `g` are in the chosen order. -/
def view (ord : Ord) (g : Name) (us : List IVal) : Option (List IVal) :=
  match ord.get g with
  | some o => sel o us
  | none => some us

/-- **A call of `g` with less fuel than `n`**, with the arguments `vs` in the chosen order, returns `w`. -/
def CallV (P : IProg) (ord : Ord) (n : Nat) (g : Name) (vs : List IVal) (w : IVal) : Prop :=
  ∃ m us, m < n ∧ callDecl P m g us = .ok w ∧ view ord g us = some vs

/-! ## Lists of options -/

theorem mapM_some_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    l.length = r.length ∧ ∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, r[i]? = some b ∧ f a = some b
  | [], r, h => by simp only [List.mapM_nil] at h; cases h; exact ⟨rfl, fun i a h => by simp at h⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨h3, h4⟩ := mapM_some_get h2
    refine ⟨by simp [h3], fun i x hi => ?_⟩
    cases i with
    | zero => cases hi; exact ⟨b, rfl, h1⟩
    | succ i => exact h4 i x hi

/-- Members at positions, and a map. -/
theorem sel_mapM {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r) : ∀ {o : List Nat} {l' : List α},
    sel o l = some l' → ∃ r', sel o r = some r' ∧ l'.mapM f = some r'
  | [], l', hs => by simp only [sel, List.mapM_nil] at hs; cases hs; exact ⟨[], rfl, rfl⟩
  | k :: o, l', hs => by
    unfold sel at hs
    rw [List.mapM_cons] at hs
    obtain ⟨a, h1, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨l₁, h2, hs⟩ := Option.bind_eq_some_iff.1 hs
    cases hs
    obtain ⟨r', h3, h4⟩ := sel_mapM h (o := o) h2
    obtain ⟨b, h5, h6⟩ := (mapM_some_get h).2 k a h1
    refine ⟨b :: r', ?_, by rw [List.mapM_cons, h6, h4]; rfl⟩
    unfold sel at h3 ⊢
    rw [List.mapM_cons, h5, h3]; rfl

theorem sel_length {α : Type} {o : List Nat} {l l' : List α} (h : sel o l = some l') : l'.length = o.length := (mapM_some_get h).1.symm

/-! ## The changed tree -/

variable {ord : Ord} {ar : Nat} {o : List Nat} {ps ps' : List IVal}

theorem Ar.cut_val (hl : ps.length = ar) (ho : sel o ps = some ps') {ls : List IVal} {x x' : Ar} (h : x.cut ar o = some x') {u : IVal}
    (hu : x.val (ps ++ ls) = some u) : x'.val (ps' ++ ls) = some u := by
  cases x with
  | er => simp only [Ar.cut] at h; cases h; exact hu
  | v k =>
    simp only [Ar.cut] at h
    simp only [Ar.val] at hu
    split at h
    · rename_i hk
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
      have h3 : o[i]? = some k := by rw [List.getElem?_eq_getElem h1]; simpa using h2
      obtain ⟨b, h4, h5⟩ := (mapM_some_get ho).2 i k h3
      rw [List.getElem?_append_left (by omega)] at hu
      simp only [Ar.val]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h4).1, h4]
      exact h5.symm.trans hu
    · cases h
      simp only [Ar.val]
      have := sel_length ho
      rw [List.getElem?_append_right (by omega)] at hu ⊢
      rw [← hu]; congr 1; omega

theorem args_cut (hl : ps.length = ar) (ho : sel o ps = some ps') {ls : List IVal} : ∀ {as as' : List Ar} {us : List IVal},
    as.mapM (Ar.cut ar o) = some as' → as.mapM (Ar.val (ps ++ ls)) = some us → as'.mapM (Ar.val (ps' ++ ls)) = some us
  | [], as', us, h, hu => by simp only [List.mapM_nil] at h hu; cases h; cases hu; rfl
  | x :: as, as', us, h, hu => by
    rw [List.mapM_cons] at h hu
    obtain ⟨x', h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as₁, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, h3, hu⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨us₁, h4, hu⟩ := Option.bind_eq_some_iff.1 hu
    cases h; cases hu
    rw [List.mapM_cons, Ar.cut_val hl ho h1 h3, args_cut hl ho h2 h4]; rfl

variable {C C' : Name → List IVal → IVal → Prop}

theorem Op.cut_sem (hC : ∀ g us w vs, C g us w → view ord g us = some vs → C' g vs w) (hl : ps.length = ar) (ho : sel o ps = some ps')
    {ls : List IVal} {q q' : Op} (h : q.cut ord ar o = some q') {u : IVal} (hu : q.Sem C (ps ++ ls) u) : q'.Sem C' (ps' ++ ls) u := by
  cases q with
  | nat n => cases h; exact hu
  | ctor i as =>
    obtain ⟨as', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨us, h2, h3⟩ := hu
    exact ⟨us, args_cut hl ho h1 h2, h3⟩
  | proj i x =>
    obtain ⟨x', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨v, h2, h3⟩ := hu
    exact ⟨v, Ar.cut_val hl ho h1 h2, h3⟩
  | call g as =>
    obtain ⟨bs, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as', h2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨us, h3, h4⟩ := hu
    unfold cutCall at h1
    split at h1
    · rename_i o' ho'
      obtain ⟨us', h5, h6⟩ := sel_mapM h3 h1
      exact ⟨us', args_cut hl ho h2 h6, hC g us u us' h4 (by simp only [view, ho']; exact h5)⟩
    · rename_i ho'
      cases h1
      exact ⟨us, args_cut hl ho h2 h3, hC g us u us h4 (by simp only [view, ho'])⟩
  | pap g as =>
    obtain ⟨as', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨us, h2, h3⟩ := hu
    exact ⟨us, args_cut hl ho h1 h2, h3⟩

theorem T.cut_sem (hC : ∀ g us w vs, C g us w → view ord g us = some vs → C' g vs w) (hl : ps.length = ar) (ho : sel o ps = some ps') :
    ∀ {t t' : T} {ls : List IVal} {w : IVal}, t.cut ord ar o = some t' → t.Sem C (ps ++ ls) w → t'.Sem C' (ps' ++ ls) w
  | .no, _, _, _, _, hu => hu.elim
  | .ret x, t', ls, w, h, hu => by
    obtain ⟨x', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Ar.cut_val hl ho h1 hu
  | .bind q k, t', ls, w, h, hu => by
    obtain ⟨q', h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k', h2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨u, h3, h4⟩ := hu
    refine ⟨u, Op.cut_sem hC hl ho h1 h3, ?_⟩
    rw [List.append_assoc] at h4 ⊢
    exact T.cut_sem hC hl ho h2 h4
  | .ite x t₀ t₁, t', ls, w, h, hu => by
    obtain ⟨x', h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u₀, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u₁, h3, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨u, h4, h5⟩ := hu
    exact ⟨u, Ar.cut_val hl ho h1 h4, h5.imp (fun h => ⟨h.1, T.cut_sem hC hl ho h2 h.2⟩) fun h => ⟨h.1, T.cut_sem hC hl ho h3 h.2⟩⟩

/-- Members at positions of the list. -/
theorem sel_some {us : List IVal} : ∀ {o : List Nat}, (∀ i ∈ o, i < us.length) → sel o us = some (o.map fun i => us[i]?.getD .erased)
  | [], _ => rfl
  | i :: o, h => by
    have h1 := sel_some (us := us) (o := o) fun j hj => h j (List.mem_cons_of_mem _ hj)
    have h2 := h i List.mem_cons_self
    unfold sel at h1 ⊢
    rw [List.mapM_cons, h1, List.getElem?_eq_getElem h2]; simp [List.getElem?_eq_getElem h2]

/-- A call that returns, in the chosen order. -/
theorem call_view {P : IProg} {fuel : Nat} {g : Name} {t : T} (h : treeO P ord fuel g = some t) (ho : ord.get g = some o) {n : Nat}
    {us : List IVal} {w : IVal} (hc : callDecl P n g us = .ok w) :
    (∀ i ∈ o, i < us.length) ∧ CallV P ord (n + 1) g (o.map fun i => us[i]?.getD .erased) w := by
  obtain ⟨o', h1, h⟩ := Option.bind_eq_some_iff.1 h
  cases ho.symm.trans h1
  obtain ⟨⟨ar, t'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  have h3 : ∀ i ∈ o, i < us.length := by
    split at h
    · rename_i h3
      intro i hi
      rw [(tree_run h2 hc).1]; exact of_decide_eq_true (List.all_eq_true.1 h3 i hi)
    · cases h
  exact ⟨h3, n, us, Nat.lt_succ_self n, hc, by simp only [view, ho]; exact sel_some h3⟩

/-- **A call returns what the tree in the chosen order allows.** -/
theorem cut_run {P : IProg} {fuel : Nat} {g : Name} {t : T} (h : treeO P ord fuel g = some t) {n : Nat} {vs : List IVal} {w : IVal}
    (hc : CallV P ord n g vs w) : ∃ m, m < n ∧ t.Sem (CallV P ord m) vs w := by
  obtain ⟨o, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ar, t'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  replace h : t'.cut ord ar o = some t := by
    split at h
    · exact h
    · cases h
  obtain ⟨m, us, h3, h4, h5⟩ := hc
  simp only [view, h1] at h5
  obtain ⟨h6, h7⟩ := tree_run h2 h4
  have hC : ∀ g us w vs, (∃ k, k < m ∧ callDecl P k g us = .ok w) → view ord g us = some vs → CallV P ord m g vs w :=
    fun g us w vs ⟨k, h8, h9⟩ h10 => ⟨k, us, h8, h9, h10⟩
  have := T.cut_sem (ls := []) hC h6 h5 h (by simpa using h7)
  exact ⟨m, h3, by simpa using this⟩

end Middle.Inline.Arr
