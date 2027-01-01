import LcnfProof.PassBN.WfBC3

/-!
# The symbols of pass B's declarations

The emitter gives the declaration named `n` the symbol `mangle (nameStr n)`, and a companion symbol
with the suffix `._clo`; `S n` is the list of characters of the symbol. This file proves that the
symbols of the names in pass B's output and their companions are distinct (`S_eq_app`). `WNames2.lean`
concludes that the output passes `namesP2` (pure-veir `KnotPrimClo.lean`).

The names (`ShapeN`) fall into eight classes: lifted `λ`s, fixpoint definitions, the anonymous name,
constants (numbered by their position in `lenv`), the entry `mainName`, the global `boxName`,
constructor wrappers, and the wrappers `wname g` that `wrapDs` adds. The first eight characters of the
symbol determine the class (`take8_lam` and the lemmas after it), and within a class the decimal
numbers determine the name (`D_inj`, `D_parse`).

Counterpart: none in CertiRocq (its C names are generated from fresh positive identifiers).
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

/-! ## Decimal digits -/

/-- The decimal digits of `k`. -/
abbrev D (k : Nat) : List Char := Nat.toDigits 10 k

theorem D_digit {k : Nat} {c : Char} (h : c ∈ D k) : c.isDigit = true :=
  Nat.isDigit_of_mem_toDigits (by omega) (by omega) h

theorem D_inj : ∀ {a b : Nat}, D a = D b → a = b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    simp only [D] at h
    rw [Nat.toDigits_eq_ite (b := 10) (by omega), Nat.toDigits_eq_ite (b := 10) (n := b) (by omega)] at h
    by_cases ha : a < 10 <;> by_cases hb : b < 10 <;> simp only [ha, hb, ite_true, ite_false] at h
    · have := congrArg Char.toNat (List.singleton_inj.mp h)
      rw [Nat.toNat_digitChar_of_lt_ten ha, Nat.toNat_digitChar_of_lt_ten hb] at this
      omega
    · have := congrArg List.length h
      simp only [List.length_singleton, List.length_append] at this
      have := Nat.length_toDigits_pos (b := 10) (n := b / 10)
      omega
    · have := congrArg List.length h
      simp only [List.length_singleton, List.length_append] at this
      have := Nat.length_toDigits_pos (b := 10) (n := a / 10)
      omega
    · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      have e1 := ih (a / 10) (by omega) h1
      have := congrArg Char.toNat (List.singleton_inj.mp h2)
      rw [Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by omega)),
        Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by omega))] at this
      omega

theorem dot_not_mem_D (k : Nat) : '.' ∉ D k := fun h => by
  have := D_digit h
  revert this; decide

/-- A list with a separator not in its prefixes splits at the separator. -/
theorem split_sep {x : Char} : ∀ {l1 l2 r1 r2 : List Char}, x ∉ l1 → x ∉ l2 →
    l1 ++ x :: r1 = l2 ++ x :: r2 → l1 = l2 ∧ r1 = r2
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: l2, _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h2
  | c :: l1, [], _, _, h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h1
  | c :: l1, d :: l2, _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨e1, e2⟩ := split_sep (fun hm => h1 (List.mem_cons_of_mem _ hm))
      (fun hm => h2 (List.mem_cons_of_mem _ hm)) h
    exact ⟨by rw [e1], e2⟩

theorem D_parse {a b : Nat} {r1 r2 : List Char} (h : D a ++ '.' :: r1 = D b ++ '.' :: r2) :
    a = b ∧ r1 = r2 :=
  let ⟨e1, e2⟩ := split_sep (dot_not_mem_D a) (dot_not_mem_D b) h
  ⟨D_inj e1, e2⟩

/-- The suffix of the companions. -/
abbrev clo : List Char := "._clo".toList

theorem D_ne_clo (a : Nat) (l : List Char) : D a ≠ l ++ clo := by
  intro h
  have : 'o' ∈ D a := by rw [h]; exact List.mem_append_right _ (by decide)
  have := D_digit this
  revert this; decide

/-! ## `mangleL` -/

theorem mangleL_append (a b : List Char) : mangleL (a ++ b) = mangleL a ++ mangleL b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [mangleL, ih]

theorem mangleL_D (k : Nat) : mangleL (D k) = D k := by
  have : ∀ l : List Char, (∀ c ∈ l, c.isDigit = true) → mangleL l = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro h
      have hc := h c List.mem_cons_self
      have : mangleChar c = [c] := by
        simp only [mangleChar, Char.isAlphanum, hc, Bool.or_true, Bool.true_or, ite_true]
      simp only [mangleL, this, List.singleton_append, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
  exact this _ fun c hc => D_digit hc

theorem mangleL_dot (l : List Char) : mangleL ('.' :: l) = '.' :: mangleL l := by
  simp [mangleL, mangleChar]

/-- The symbol of a name, as a list of characters. -/
def S (n : Name) : List Char := mangleL (nameL n)

theorem mangle_nameStr (n : Name) : mangle (nameStr n) = String.ofList (S n) := by
  rw [mangle, nameStr, String.toList_ofList]; rfl

/-! ## The symbols of the name classes -/

theorem S_numLit (p : Name) (k : Nat) (P : List Char) (hP : mangleL (nameWith compEscL p) = P)
    (hf : (!isInaccessibleL p && !hasMacroScopesL p && !pseudoL (.num p k)) = true)
    (hp : p ≠ .anonymous) :
    S (.num p k) = P ++ '.' :: D k := by
  have hn : (!isInaccessibleL (.num p k) && !hasMacroScopesL (.num p k) && !pseudoL (.num p k)) = true := by
    simpa [isInaccessibleL, hasMacroScopesL] using hf
  simp only [S, nameL, hn, ite_true]
  cases p with
  | anonymous => exact absurd rfl hp
  | _ =>
    simp only [nameWith, mangleL_append, mangleL_dot, Nat.toList_repr, mangleL_D, hP]

theorem S_lam (k : Nat) : S (.num `passB.lam k) = "passB.lam".toList ++ '.' :: D k :=
  S_numLit _ k _ (by decide) (by simp [pseudoL, rootStrL]; decide) (by decide)

theorem S_fix (k : Nat) : S (.num `passB.fix k) = "passB.fix".toList ++ '.' :: D k :=
  S_numLit _ k _ (by decide) (by simp [pseudoL, rootStrL]; decide) (by decide)

theorem nameWith_num (cmp : List Char → List Char) (p : Name) (k : Nat) (hp : p ≠ .anonymous) :
    mangleL (nameWith cmp (.num p k)) = mangleL (nameWith cmp p) ++ '.' :: D k := by
  cases p with
  | anonymous => exact absurd rfl hp
  | _ => simp only [nameWith, mangleL_append, mangleL_dot, Nat.toList_repr, mangleL_D]

theorem nameWith_str (cmp : List Char → List Char) (p : Name) (s : String) (hp : p ≠ .anonymous) :
    mangleL (nameWith cmp (.str p s)) = mangleL (nameWith cmp p) ++ '.' :: mangleL (cmp s.toList) := by
  cases p with
  | anonymous => exact absurd rfl hp
  | _ => simp only [nameWith, mangleL_append, mangleL_dot]

theorem S_ctor (i j c : Nat) :
    S (.num (.num (.num `passB.ctor i) j) c) =
      "passB.ctor".toList ++ '.' :: (D i ++ '.' :: (D j ++ '.' :: D c)) := by
  have hn : (!isInaccessibleL (.num (.num (.num `passB.ctor i) j) c) &&
      !hasMacroScopesL (.num (.num (.num `passB.ctor i) j) c) &&
      !pseudoL (.num (.num (.num `passB.ctor i) j) c)) = true := by
    simp [isInaccessibleL, hasMacroScopesL, pseudoL, rootStrL]
  simp only [S, nameL, hn, ite_true]
  rw [nameWith_num _ _ _ (by simp), nameWith_num _ _ _ (by simp), nameWith_num _ _ _ (by decide)]
  rw [show mangleL (nameWith compEscL `passB.ctor) = "passB.ctor".toList by decide]
  simp

theorem S_const (i : Nat) (id : String) : ∃ E, S (.str (.num `passB.c i) id) =
    "passB.c".toList ++ '.' :: (D i ++ '.' :: E) := by
  have key : ∀ cmp : List Char → List Char, cmp "passB".toList = "passB".toList →
      cmp "c".toList = "c".toList →
      ∃ E, mangleL (nameWith cmp (.str (.num `passB.c i) id)) =
        "passB.c".toList ++ '.' :: (D i ++ '.' :: E) := by
    intro cmp h1 h2
    refine ⟨mangleL (cmp id.toList), ?_⟩
    rw [nameWith_str _ _ _ (by simp), nameWith_num _ _ _ (by decide)]
    simp only [nameWith, h1, h2]
    rw [show mangleL ("passB".toList ++ '.' :: "c".toList) = "passB.c".toList by decide]
    simp
  unfold S nameL
  split
  · exact key compEscL (by decide) (by decide)
  · exact key _root_.id rfl rfl

/-! ## The classes of names -/

/-- The names of pass B's declarations and of `wrapDs`'s wrappers. -/
def ShapeN (lenv : GlobalDeclarations) (n : Name) : Prop :=
  (∃ k, n = .num `passB.lam k) ∨ (∃ k, n = .num `passB.fix k) ∨
  (∃ kn, lenvIdx lenv kn < lenv.length ∧ n = constName lenv kn) ∨ n = mainName ∨ n = boxName ∨
  (∃ i j c, n = .num (.num (.num `passB.ctor i) j) c) ∨ n = .anonymous ∨ ∃ g ∈ goodW, n = wname g

theorem lenvIdx_inj {lenv : GlobalDeclarations} {a b : Kername} (ha : lenvIdx lenv a < lenv.length)
    (h : lenvIdx lenv a = lenvIdx lenv b) (hb : lenvIdx lenv b < lenv.length) : a = b := by
  have h1 : ((lenv[lenvIdx lenv a]'ha).1 == a) = true := List.findIdx_getElem (w := ha)
  have h2 : ((lenv[lenvIdx lenv b]'hb).1 == b) = true := List.findIdx_getElem (w := hb)
  have e : lenv[lenvIdx lenv a]'ha = lenv[lenvIdx lenv b]'hb := by simp only [h]
  rw [e] at h1
  exact (beq_iff_eq.mp h1).symm.trans (beq_iff_eq.mp h2)

theorem lit_lam : "passB.lam".toList = ['p', 'a', 's', 's', 'B', '.', 'l', 'a', 'm'] := by decide
theorem lit_fix : "passB.fix".toList = ['p', 'a', 's', 's', 'B', '.', 'f', 'i', 'x'] := by decide
theorem lit_c : "passB.c".toList = ['p', 'a', 's', 's', 'B', '.', 'c'] := by decide
theorem lit_ctor : "passB.ctor".toList = ['p', 'a', 's', 's', 'B', '.', 'c', 't', 'o', 'r'] := by decide
theorem S_main : S mainName = ['p', 'a', 's', 's', 'B', '.', 'm', 'a', 'i', 'n'] := by decide +kernel
theorem S_box : S boxName = ['p', 'a', 's', 's', 'B', '.', 'b', 'o', 'x'] := by decide +kernel
theorem S_anon : S .anonymous =
    ['$', '5', 'b', '$', 'a', 'n', 'o', 'n', 'y', 'm', 'o', 'u', 's', '$', '5', 'd', '$'] := by
  decide +kernel

theorem S_wname : ∀ g ∈ goodW, (S (wname g)).take 8 = ['p', 'a', 's', 's', 'B', '.', 'n', 'a'] ∧
    8 ≤ (S (wname g)).length := by
  decide +kernel

theorem wname_inj : ∀ g ∈ goodW, ∀ g' ∈ goodW,
    (S (wname g) = S (wname g') → g = g') ∧ S (wname g) ≠ S (wname g') ++ clo := by
  decide +kernel

theorem take8_lam (k : Nat) : (S (.num `passB.lam k)).take 8 = ['p', 'a', 's', 's', 'B', '.', 'l', 'a'] ∧
    8 ≤ (S (.num `passB.lam k)).length := by
  rw [S_lam, lit_lam]; exact ⟨rfl, by simp⟩

theorem take8_fix (k : Nat) : (S (.num `passB.fix k)).take 8 = ['p', 'a', 's', 's', 'B', '.', 'f', 'i'] ∧
    8 ≤ (S (.num `passB.fix k)).length := by
  rw [S_fix, lit_fix]; exact ⟨rfl, by simp⟩

theorem take8_ctor (i j c : Nat) : (S (.num (.num (.num `passB.ctor i) j) c)).take 8 =
    ['p', 'a', 's', 's', 'B', '.', 'c', 't'] ∧ 8 ≤ (S (.num (.num (.num `passB.ctor i) j) c)).length := by
  rw [S_ctor, lit_ctor]; exact ⟨rfl, by simp⟩

theorem take8_const (lenv : GlobalDeclarations) (kn : Kername) : (S (constName lenv kn)).take 8 =
    ['p', 'a', 's', 's', 'B', '.', 'c', '.'] ∧ 8 ≤ (S (constName lenv kn)).length := by
  obtain ⟨E, hE⟩ := S_const (lenvIdx lenv kn) kn.id
  simp only [constName]
  rw [hE, lit_c]
  have := Nat.length_toDigits_pos (b := 10) (n := lenvIdx lenv kn)
  exact ⟨by cases h : D (lenvIdx lenv kn) with
    | nil => simp [h] at this
    | cons d r => simp, by simp⟩

theorem take8_main : (S mainName).take 8 = ['p', 'a', 's', 's', 'B', '.', 'm', 'a'] ∧
    8 ≤ (S mainName).length := by rw [S_main]; decide
theorem take8_box : (S boxName).take 8 = ['p', 'a', 's', 's', 'B', '.', 'b', 'o'] ∧
    8 ≤ (S boxName).length := by rw [S_box]; decide
theorem take8_anon : (S .anonymous).take 8 = ['$', '5', 'b', '$', 'a', 'n', 'o', 'n'] ∧
    8 ≤ (S .anonymous).length := by rw [S_anon]; decide

theorem ShapeN.take8 {lenv : GlobalDeclarations} {n : Name} (h : ShapeN lenv n) : 8 ≤ (S n).length := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨kn, -, rfl⟩ | rfl | rfl | ⟨i, j, c, rfl⟩ | rfl | ⟨g, hg, rfl⟩
  exacts [(take8_lam k).2, (take8_fix k).2, (take8_const lenv kn).2, take8_main.2, take8_box.2,
    (take8_ctor i j c).2, take8_anon.2, (S_wname g hg).2]

theorem L_cases {L : List Char} {a b : Nat} (hL : L = [] ∨ L = clo) (h : D a = D b ++ L) :
    a = b ∧ L = [] := by
  rcases hL with rfl | rfl
  · exact ⟨D_inj (by simpa using h), rfl⟩
  · exact absurd h (D_ne_clo a (D b))

theorem self_app {l L : List Char} (h : l = l ++ L) : L = [] :=
  List.append_cancel_left (h.symm.trans (List.append_nil l).symm)

set_option maxHeartbeats 4000000 in
/-- **The symbols of pass B's names are injective, and no symbol is a companion's.** -/
theorem S_eq_app {lenv : GlobalDeclarations} {n m : Name} {L : List Char} (hn : ShapeN lenv n)
    (hm : ShapeN lenv m) (hL : L = [] ∨ L = clo) (h : S n = S m ++ L) : n = m ∧ L = [] := by
  have h8 : (S n).take 8 = (S m).take 8 := by rw [h, List.take_append_of_le_length hm.take8]
  rcases hn with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨kn, hk, rfl⟩ | rfl | rfl | ⟨i, j, c, rfl⟩ | rfl | ⟨g, hg, rfl⟩ <;>
  rcases hm with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨kn', hk', rfl⟩ | rfl | rfl | ⟨i', j', c', rfl⟩ | rfl |
    ⟨g', hg', rfl⟩ <;>
  first
  | exact ⟨rfl, self_app h⟩
  | (rw [S_lam, S_lam] at h
     simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq, List.cons.injEq,
       true_and] at h
     obtain ⟨rfl, rfl⟩ := L_cases hL h
     exact ⟨rfl, rfl⟩)
  | (rw [S_fix, S_fix] at h
     simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq, List.cons.injEq,
       true_and] at h
     obtain ⟨rfl, rfl⟩ := L_cases hL h
     exact ⟨rfl, rfl⟩)
  | (rw [S_ctor, S_ctor] at h
     simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq, List.cons.injEq,
       true_and] at h
     obtain ⟨e1, h⟩ := D_parse h
     obtain ⟨e2, h⟩ := D_parse h
     obtain ⟨e3, e4⟩ := L_cases hL h
     exact ⟨by rw [e1, e2, e3], e4⟩)
  | (have h0 := h
     obtain ⟨E, hE⟩ := S_const (lenvIdx lenv kn) kn.id
     obtain ⟨E', hE'⟩ := S_const (lenvIdx lenv kn') kn'.id
     simp only [constName] at h
     rw [hE, hE'] at h
     simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq, List.cons.injEq,
       true_and] at h
     obtain ⟨hi, -⟩ := D_parse h
     obtain rfl := lenvIdx_inj hk hi hk'
     exact ⟨rfl, self_app h0⟩)
  | (simp only [(take8_lam _).1, (take8_fix _).1, (take8_const _ _).1, take8_main.1, take8_box.1,
      (take8_ctor _ _ _).1, take8_anon.1] at h8
     first
     | (simp at h8)
     | (rw [(S_wname _ hg).1] at h8; simp at h8)
     | (rw [(S_wname _ hg').1] at h8; simp at h8))
  | (rcases hL with rfl | rfl
     · exact ⟨by rw [(wname_inj g hg g' hg').1 (by simpa using h)], rfl⟩
     · exact absurd h (wname_inj g hg g' hg').2)

end LcnfProof.PassB.N.WfB

namespace LcnfProof.PassB.N.WfB

/-! ## The invariant -/

/-- The names of the declarations of the state are of the classes `ShapeN`. -/
def StN (lenv : GlobalDeclarations) (st : St) : Prop := ∀ d ∈ st.decls.toList, ShapeN lenv d.name

/-- A successful run of `x` keeps `StN` and returns a result satisfying `Q`. -/
structure InvN {α : Type} (lenv : GlobalDeclarations) (Q : α → Prop) (x : M α) : Prop where
  run : ∀ st a st', runM x lenv st = .ok (a, st') → StN lenv st → StN lenv st' ∧ Q a

variable {lenv : GlobalDeclarations}

theorem InvN.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : InvN lenv Q x) (hf : ∀ a, Q a → InvN lenv R (f a)) : InvN lenv R (x >>= f) := by
  refine ⟨fun st b st'' h hs => ?_⟩
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨hs', ha⟩ := hx.run _ _ _ h1 hs
  exact (hf a ha).run _ _ _ h2 hs'

theorem InvN.mono {α : Type} {Q Q' : α → Prop} {x : M α} (hx : InvN lenv Q x)
    (h : ∀ a, Q a → Q' a) : InvN lenv Q' x :=
  ⟨fun st a st' hr hs => let r := hx.run st a st' hr hs; ⟨r.1, h a r.2⟩⟩

theorem InvN.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : InvN lenv Q (Pure.pure a : M α) := by
  refine ⟨fun st b st' hr hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨hs, h⟩

theorem InvN.bindT {α β : Type} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : InvN lenv (fun _ => True) x) (hf : ∀ a, InvN lenv R (f a)) : InvN lenv R (x >>= f) :=
  InvN.bind hx fun a _ => hf a

theorem InvN.throw' {α : Type} {Q : α → Prop} (e : PassBError) :
    InvN lenv Q (MonadExceptOf.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvN.throw {α : Type} {Q : α → Prop} (e : PassBError) :
    InvN lenv Q (MonadExcept.throw e : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem InvN.read : InvN lenv (fun a => a = lenv) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, rfl⟩⟩

theorem InvN.read' : InvN lenv (fun _ => True) (MonadReader.read : M GlobalDeclarations) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvN.freshVar : InvN lenv (fun _ => True) PassB.freshVar :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvN.freshFun (hint : Name) : InvN lenv (fun _ => True) (PassB.freshFun hint) :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvN.freshFunN (hint : Name) :
    InvN lenv (fun f => ∃ k, f = .num hint k) (PassB.freshFun hint) :=
  ⟨fun st _ _ h hs => by cases h; exact ⟨hs, _, rfl⟩⟩

theorem InvN.mapM_all {α β : Type} {P : β → Prop} {f : α → M β} (hf : ∀ a, InvN lenv P (f a)) :
    ∀ l : List α, InvN lenv (fun bs => ∀ b ∈ bs, P b) (l.mapM f)
  | [] => by simpa using (InvN.pure (by simp) : InvN lenv (fun bs : List β => ∀ b ∈ bs, P b) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvN.bind (hf a) fun b hb => InvN.bind (InvN.mapM_all hf l) fun bs hbs =>
      InvN.pure (by simp only [List.mem_cons]; rintro c (rfl | hc); exacts [hb, hbs c hc])

theorem InvN.recordOrigin (f : Name) (o : Origin) :
    InvN lenv (fun _ => True) (PassB.recordOrigin f o) :=
  ⟨fun _ _ _ h hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvN.emitDecl {d : Decl .impure} (hd : ShapeN lenv d.name) :
    InvN lenv (fun _ => True) (PassB.emitDecl d) := by
  refine ⟨fun st _ st' h hs => ?_⟩
  cases h
  refine ⟨fun d' hd' => ?_, trivial⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact hd

theorem InvN.bindV (v : LetValue .impure) : InvN lenv (fun _ => True) (PassB.bindV v) :=
  InvN.bind InvN.freshVar fun _ _ => InvN.pure trivial

theorem InvN.mapM {α β : Type} {f : α → M β} (hf : ∀ a, InvN lenv (fun _ => True) (f a)) :
    ∀ l : List α, InvN lenv (fun bs => bs.length = l.length) (l.mapM f)
  | [] => by simpa using (InvN.pure rfl : InvN lenv (fun bs : List β => bs.length = 0) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvN.bind (hf a) fun _ _ => InvN.bind (InvN.mapM hf l) fun bs hbs =>
      InvN.pure (by simp [hbs])

theorem InvN.forIn {α β : Type} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, InvN lenv (fun _ => True) (f a b)) :
    ∀ (l : List α) (b : β), InvN lenv (fun _ => True) (ForIn.forIn l b f)
  | [], b => by simpa using (InvN.pure trivial : InvN lenv (fun _ : β => True) (Pure.pure b))
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine InvN.bind (hf a b) fun r _ => ?_
    cases r with
    | done b' => exact InvN.pure trivial
    | yield b' => exact InvN.forIn hf l b'

theorem InvN.forIn_mem {α β : Type} {f : α → β → M (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, InvN lenv (fun _ => True) (f a b)) →
      ∀ (b : β), InvN lenv (fun _ => True) (ForIn.forIn l b f)
  | [], _, b => by simpa using (InvN.pure trivial : InvN lenv (fun _ : β => True) (Pure.pure b))
  | a :: l, hf, b => by
    simp only [List.forIn_cons]
    refine InvN.bind (hf a (by simp) b) fun r _ => ?_
    cases r with
    | done b' => exact InvN.pure trivial
    | yield b' => exact InvN.forIn_mem l (fun a' ha' => hf a' (by simp [ha'])) b'

/-- One step of a proof of `InvN` with trivial results. -/
macro "nm_step" : tactic => `(tactic| first
  | exact InvN.pure trivial | exact InvN.freshVar | exact InvN.freshFun _
  | exact InvN.recordOrigin _ _ | exact InvN.read' | exact InvN.throw _ | exact InvN.throw' _
  | exact InvN.bindV _
  | (refine InvN.bindT ?_ fun _ => ?_) | (intro) | split)

theorem InvN.materialize (a : Atom) : InvN lenv (fun _ => True) (PassB.materialize a) := by
  unfold PassB.materialize; repeat nm_step

theorem InvN.mat (p : Ctx × Atom) : InvN lenv (fun _ => True) (PassB.mat p) := by
  unfold PassB.mat; repeat (first | exact InvN.materialize _ | nm_step)

theorem InvN.boxV : InvN lenv (fun _ => True) PassB.boxV := InvN.bindV _

theorem InvN.boxes : ∀ n, InvN lenv (fun _ => True) (PassB.boxes n)
  | 0 => InvN.pure trivial
  | n + 1 => by
    unfold PassB.boxes
    exact InvN.bind InvN.boxV fun _ _ => InvN.bind (InvN.boxes n) fun _ _ => InvN.pure trivial

theorem InvN.lookupAll (Γ : List FVarId) (is : List Nat) :
    InvN lenv (fun _ => True) (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll
  refine InvN.mono (InvN.mapM (fun i => ?_) is) fun _ _ => trivial
  split
  · exact InvN.pure trivial
  · exact InvN.throw' _

theorem InvN.boolConv (s : FVarId) : InvN lenv (fun _ => True) (N.boolConv s) := by
  unfold N.boolConv; dsimp only; repeat nm_step

theorem InvN.natCall (op : NatOp) (xs : List FVarId) : InvN lenv (fun _ => True) (N.natCall op xs) := by
  unfold N.natCall; repeat (first | exact InvN.boolConv _ | exact InvN.boxV | nm_step)

theorem InvN.appGenK {cf ca : M (Ctx × Atom)} (hf : InvN lenv (fun _ => True) cf)
    (ha : InvN lenv (fun _ => True) ca) : InvN lenv (fun _ => True) (N.appGenK cf ca) := by
  unfold N.appGenK; repeat (first | exact hf | exact ha | exact InvN.mat _ | nm_step)

/-- One more argument of a spine. -/
theorem InvN.argSnoc {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)}
    (hs : InvN lenv (fun _ => True) cs) (ha : InvN lenv (fun _ => True) ca) :
    InvN lenv (fun _ => True) (N.argSnoc cs ca) := by
  unfold N.argSnoc
  repeat (first | exact hs | exact ha | exact InvN.mat _ | nm_step)

theorem InvN.appNat (f : LBTerm) {cs : M (Ctx × List FVarId)} {ca cf : M (Ctx × Atom)}
    (hs : InvN lenv (fun _ => True) cs) (ha : InvN lenv (fun _ => True) ca)
    (hf : InvN lenv (fun _ => True) cf) : InvN lenv (fun _ => True) (N.appNat f cs ca cf) := by
  unfold N.appNat
  repeat (first | exact InvN.argSnoc hs ha | exact InvN.natCall _ _ | exact InvN.appGenK hf ha |
    nm_step)

theorem InvN.fixVals (fs : List Name) (qs : List FVarId) :
    InvN lenv (fun _ => True) (PassB.fixVals fs qs) := by
  unfold PassB.fixVals
  dsimp only
  exact InvN.bind (InvN.forIn (fun _ _ => InvN.bind (InvN.bindV _) fun _ _ => InvN.pure trivial) _ _)
    fun _ _ => InvN.pure trivial

theorem InvN.fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name) :
    InvN lenv (fun p => p.1.length = fvs.length) (PassB.fixPrelude n fvs fs) := by
  unfold PassB.fixPrelude
  refine InvN.bind (InvN.mapM (fun _ => InvN.freshVar) fvs) fun qs hqs => ?_
  refine InvN.bind InvN.freshVar fun x _ => ?_
  refine InvN.bind (InvN.fixVals fs qs) fun p _ => ?_
  obtain ⟨cv, ys⟩ := p
  exact InvN.pure hqs


theorem InvN.ctorArityT (ind : InductiveId) (c : Nat) :
    InvN lenv (fun _ => True) (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity
  refine InvN.bind InvN.read fun l _ => ?_
  split
  · exact InvN.pure trivial
  · exact InvN.throw' _

theorem lookupConst_idx {lenv : GlobalDeclarations} {kn : Kername} {cb : ConstantBody}
    (h : lookupConst lenv kn = some cb) : lenvIdx lenv kn < lenv.length := by
  unfold lookupConst at h
  split at h
  · rename_i p d hf
    exact List.findIdx_lt_length_of_exists ⟨_, List.mem_of_find?_eq_some hf,
      List.find?_some (p := fun (x : Kername × GlobalDecl) => x.1 == kn) hf⟩
  · cases h

set_option maxHeartbeats 4000000 in
mutual
theorem compileTerm_nm (Γ : List FVarId) : ∀ t, InvN lenv (fun _ => True) (compileTerm Γ t)
  | .box | .bvar _ | .fvar _ | .prim _ | .const _ | .construct _ _ List.nil
  | .construct _ _ (_ :: _) => by
    simp only [compileTerm]
    repeat (first | exact InvN.boxV | exact InvN.ctorArityT _ _ | nm_step)
  | .lambda na b => by
    simp only [compileTerm]
    split
    · exact InvN.bind (InvN.bindV _) fun _ _ => InvN.pure trivial
    · refine InvN.bind (InvN.lookupAll _ _) fun us _ => ?_
      refine InvN.bind (InvN.freshFunN _) fun f hf => ?_
      obtain ⟨k, rfl⟩ := hf
      refine InvN.bind (InvN.recordOrigin _ _) fun _ _ => ?_
      refine InvN.bind (InvN.mapM (fun _ => InvN.freshVar) _) fun ps _ => ?_
      refine InvN.bind InvN.freshVar fun x _ => ?_
      refine InvN.bind (compileTerm_nm _ b) fun q _ => InvN.bind (InvN.mat q) fun r _ => ?_
      obtain ⟨cb, rv⟩ := r
      refine InvN.bind (InvN.emitDecl (Or.inl ⟨k, rfl⟩)) fun _ _ => ?_
      exact InvN.bind (InvN.bindV _) fun _ _ => InvN.pure trivial
  | .letIn _ b0 b1 => by
    simp only [compileTerm]
    repeat (first | exact compileTerm_nm _ b0 | exact compileTerm_nm _ b1 | exact InvN.mat _ | nm_step)
  | .app f a => by
    rw [compileTerm_app]
    exact InvN.appNat f (compileArgs_nm Γ f) (compileTerm_nm Γ a) (compileTerm_nm Γ f)
  | .proj _ d => by
    simp only [compileTerm]
    repeat (first | exact compileTerm_nm _ d | exact InvN.mat _ | exact InvN.boxV | nm_step)
  | .case (ind, pars) d List.nil => by
    simp only [compileTerm]
    repeat (first | exact compileTerm_nm _ d | exact InvN.mat _ | nm_step)
  | .case (ind, pars) d (List.cons (ns0, f) List.nil) => by
    simp only [compileTerm]
    repeat (first | exact compileTerm_nm _ d | exact compileTerm_nm _ f | exact InvN.mat _ |
      exact InvN.boxes _ | exact compileAlts_nm Γ ind pars _ _ 0 _ | nm_step)
  | .case (ind, pars) d (b1 :: b2 :: brs) => by
    simp only [compileTerm]
    repeat (first | exact compileTerm_nm _ d | exact InvN.mat _ |
      exact compileAlts_nm Γ ind pars _ _ 0 _ | nm_step)
  | .fix defs idx => by
    simp only [compileTerm]
    refine InvN.bind (InvN.lookupAll _ _) fun us _ => ?_
    refine InvN.bind (InvN.mapM_all (fun _ => InvN.freshFunN _) _) fun fs hfs => ?_
    refine InvN.bind (InvN.forIn (fun _ _ => InvN.bind (InvN.recordOrigin _ _) fun _ _ =>
      InvN.pure trivial) _ _) fun _ _ => ?_
    refine InvN.bind (compileFix_nm _ _ fs 0 defs hfs) fun _ _ => ?_
    repeat nm_step
termination_by t => sizeOf t

theorem compileArgs_nm (Γ : List FVarId) : ∀ t, InvN lenv (fun _ => True) (compileArgs Γ t)
  | .app f a => by
    rw [compileArgs_app]; exact InvN.argSnoc (compileArgs_nm Γ f) (compileTerm_nm Γ a)
  | .box | .bvar _ | .fvar _ | .prim _ | .lambda _ _ | .letIn _ _ _ | .const _
  | .construct _ _ _ | .case _ _ _ | .proj _ _ | .fix _ _ => by
    rw [compileArgs_nil Γ (by simp)]; exact InvN.pure trivial
termination_by t => sizeOf t

theorem compileAlts_nm (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId) (c : Nat) :
    ∀ brs, InvN lenv (fun _ => True) (compileAlts Γ ind pars x j c brs)
  | [] => by simp only [compileAlts]; exact InvN.pure trivial
  | (ns, t) :: brs => by
    simp only [compileAlts]
    refine InvN.bind (InvN.mapM (fun _ => InvN.freshVar) _) fun ys _ => ?_
    refine InvN.bind (compileTerm_nm _ t) fun q _ => InvN.bind (InvN.mat q) fun r _ => ?_
    obtain ⟨ct, rv⟩ := r
    exact InvN.bind (compileAlts_nm Γ ind pars x j (c + 1) brs) fun _ _ => InvN.pure trivial
termination_by brs => sizeOf brs

theorem compileFix_nm (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, (∀ f ∈ fs, ∃ k, f = .num `passB.fix k) →
      InvN lenv (fun _ => True) (compileFix n fvs fs i defs)
  | [], _ => by simp only [compileFix]; exact InvN.pure trivial
  | ⟨na, b, ra⟩ :: ds, hfs => by
    have ihr := compileFix_nm n fvs fs (i + 1) ds hfs
    have hname : ShapeN lenv (fs.getD i .anonymous) :=
      getD_prop (P := ShapeN lenv) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
        (fun f hf => let ⟨k, e⟩ := hfs f hf; .inr (.inl ⟨k, e⟩)) i
    cases b
    case lambda nb bb =>
      simp only [compileFix]
      refine InvN.bind (InvN.fixPrelude n fvs fs) fun p _ => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvN.bind (compileTerm_nm _ bb) fun q _ => InvN.bind (InvN.mat q) fun r _ => ?_
      obtain ⟨cb, rv⟩ := r
      exact InvN.bind (InvN.emitDecl hname) fun _ _ => ihr
    all_goals
      simp only [compileFix]
      refine InvN.bind (InvN.fixPrelude n fvs fs) fun p _ => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvN.bind (compileTerm_nm _ _) fun q _ => InvN.bind (InvN.mat q) fun r _ => ?_
      obtain ⟨cb, v⟩ := r
      refine InvN.bind (InvN.bindV _) fun u _ => ?_
      obtain ⟨ca, rv⟩ := u
      exact InvN.bind (InvN.emitDecl hname) fun _ _ => ihr
termination_by defs => sizeOf defs
end


theorem compileProgramM_nm (t : LBTerm) : InvN lenv (fun _ => True) (compileProgramM t) := by
  unfold compileProgramM
  refine InvN.bind InvN.read fun l hl => ?_
  subst l
  refine InvN.bind (InvN.forIn (fun kn _ => ?_) _ _) fun _ _ => ?_
  · split
    · rename_i b hb
      refine InvN.bind (compileTerm_nm List.nil b) fun q _ => InvN.bind (InvN.mat q) fun r _ => ?_
      obtain ⟨c, x⟩ := r
      exact InvN.bind (InvN.emitDecl (.inr (.inr (.inl ⟨kn, lookupConst_idx hb, rfl⟩))))
        fun _ _ => InvN.pure trivial
    · split
      · exact InvN.bind (InvN.throw' (Q := fun _ => True) _) fun _ _ => InvN.pure trivial
      · exact InvN.pure trivial
    · exact InvN.throw' _
  · refine InvN.bind (compileTerm_nm List.nil t) fun q _ => InvN.bind (InvN.mat q) fun r _ => ?_
    obtain ⟨c, x⟩ := r
    refine InvN.bind (InvN.emitDecl (.inr (.inr (.inr (.inl rfl))))) fun _ _ => ?_
    have hbox : InvN lenv (fun d => d.name = boxName) PassB.boxDecl := by
      unfold PassB.boxDecl
      exact InvN.bind InvN.freshVar fun _ _ => InvN.bind (InvN.bindV _) fun _ _ => InvN.pure rfl
    refine InvN.bind hbox fun d hd => InvN.bind (InvN.emitDecl (by
      rw [hd]; exact .inr (.inr (.inr (.inr (.inl rfl)))))) fun _ _ => ?_
    have hw : ∀ ind c, InvN lenv (fun d => ShapeN lenv d.name) (PassB.wrapDecl ind c) := by
      intro ind c
      unfold PassB.wrapDecl
      refine InvN.bind (InvN.ctorArityT _ _) fun _ _ => ?_
      refine InvN.bind (InvN.mapM (fun _ => InvN.freshVar) _) fun _ _ => ?_
      refine InvN.bind (InvN.bindV _) fun _ _ => ?_
      exact InvN.bind InvN.read fun l hl => by
        subst hl
        exact InvN.pure (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))))
    refine InvN.bind (InvN.forIn (fun p _ => ?_) _ _) fun _ _ => InvN.pure trivial
    obtain ⟨kn, d⟩ := p
    dsimp only
    split
    · refine InvN.bind (InvN.forIn (fun q _ => ?_) _ _) fun _ _ => InvN.pure trivial
      obtain ⟨oib, j⟩ := q
      dsimp only
      refine InvN.bind (InvN.forIn (fun c _ => ?_) _ _) fun _ _ => InvN.pure trivial
      refine InvN.bind (InvN.ctorArityT _ _) fun _ _ => ?_
      split
      · exact InvN.bind (hw _ _) fun d hd => InvN.bind (InvN.emitDecl hd) fun _ _ => InvN.pure trivial
      · exact InvN.pure trivial
    · exact InvN.pure trivial

end LcnfProof.PassB.N.WfB
