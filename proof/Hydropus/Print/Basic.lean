import Hydropus.Llvm

/-!
# Parsers on lists of characters, and their lemmas

The few combinators that the readers of the printed module need (`Hydropus/Print/Llvm.lean`, `Hydropus/Print/Mlir.lean`).
A parser takes the text that is left and gives the value and the rest, or `none`. Nothing backtracks except where a
`match` says so.

For each parser there is a lemma of the form `p (print x ++ rest) = some (x, rest)`.
-/

namespace Hydropus.Print

open PureVeir.Compiler

/-- The derived `==` on types decides equality. -/
instance : LawfulBEq MTy where
  rfl := fun {a} => by cases a <;> simp [BEq.beq, instBEqMTy.beq]
  eq_of_beq := fun {a b} h => by cases a <;> cases b <;> simp_all [BEq.beq, instBEqMTy.beq]

/-- A parser. -/
abbrev P (α : Type) := List Char → Option (α × List Char)

/-- Removes a prefix. -/
def strip : List Char → List Char → Option (List Char)
  | [], s => some s
  | c :: cs, d :: s => if c = d then strip cs s else none
  | _ :: _, [] => none

/-- The fixed text `p`. -/
def lit (p : String) (s : List Char) : Option (List Char) := strip p.toList s

/-- The characters of a name: a value, a label or a symbol. This is LLVM's set for unquoted names. -/
def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$' || c == '-'

/-- A name: the longest non-empty run of name characters. -/
def name : P String := fun s =>
  if (s.takeWhile isNameChar).isEmpty then none
  else some (String.ofList (s.takeWhile isNameChar), s.dropWhile isNameChar)

/-- A decimal number. -/
def nat : P Nat := fun s =>
  if (s.takeWhile Char.isDigit).isEmpty then none
  else some (Nat.ofDigitChars 10 (s.takeWhile Char.isDigit) 0, s.dropWhile Char.isDigit)

/-- A decimal number with an optional `-`. -/
def int : P Int := fun s =>
  match s with
  | '-' :: r => (nat r).map fun (n, r) => (-(n : Int), r)
  | _ => (nat s).map fun (n, r) => ((n : Int), r)

/-- `p` as often as it succeeds, at most `fuel.length` times. The callers give the text that is left as the fuel, which costs
nothing to get. -/
def many {α : Type} (p : P α) : List Char → P (List α)
  | [], s => some ([], s)
  | _ :: n, s =>
    match p s with
    | some (x, r) =>
      match many p n r with
      | some (xs, r') => some (x :: xs, r')
      | none => none
    | none => some ([], s)

/-- Items with the separator `sep`, up to and with the closing text `close`. -/
def sepList {α : Type} (item : P α) (sep close : String) (fuel : List Char) : P (List α) := fun s =>
  match lit close s with
  | some r => some ([], r)
  | none =>
    match item s with
    | some (x, r) =>
      match many (fun s => (lit sep s).bind item) fuel r with
      | some (xs, r') => (lit close r').map fun r'' => (x :: xs, r'')
      | none => none
    | none => none

/-! ## Lemmas -/

@[simp] theorem strip_nil (s : List Char) : strip [] s = some s := rfl

@[simp] theorem strip_cons_cons (c d : Char) (cs s : List Char) :
    strip (c :: cs) (d :: s) = if c = d then strip cs s else none := rfl

@[simp] theorem strip_cons_nil (c : Char) (cs : List Char) : strip (c :: cs) [] = none := rfl

theorem strip_append (p s : List Char) : strip p (p ++ s) = some s := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [ih]

/-- The rest does not continue a name. -/
def Delim (r : List Char) : Prop := ∀ c r', r = c :: r' → isNameChar c = false

@[simp] theorem delim_nil : Delim [] := by intro c r' h; cases h

@[simp] theorem delim_cons (c : Char) (r : List Char) : Delim (c :: r) ↔ isNameChar c = false := by
  constructor
  · intro h; exact h c r rfl
  · intro h d r' e; cases e; exact h

/-- A name that the reader takes back: not empty, and only name characters. -/
def symOk (s : String) : Bool := !s.toList.isEmpty && s.toList.all isNameChar

theorem takeWhile_append_stop {α : Type} (p : α → Bool) (l r : List α) (hl : ∀ x ∈ l, p x = true)
    (hr : ∀ c r', r = c :: r' → p c = false) : (l ++ r).takeWhile p = l ∧ (l ++ r).dropWhile p = r := by
  induction l with
  | nil =>
    cases r with
    | nil => simp
    | cons c r => simp [hr c r rfl]
  | cons x l ih =>
    have hx := hl x (by simp)
    have := ih (fun y hy => hl y (by simp [hy]))
    simp [hx, this.1, this.2]

theorem name_append (s : String) (r : List Char) (hs : symOk s = true) (hr : Delim r) :
    name (s.toList ++ r) = some (s, r) := by
  simp only [symOk, Bool.and_eq_true, Bool.not_eq_true'] at hs
  have h := takeWhile_append_stop isNameChar s.toList r (by simpa [List.all_eq_true] using hs.2) hr
  simp [name, h.1, h.2, hs.1]

theorem toDigits_isDigit (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem nat_append (n : Nat) (r : List Char) (hr : ∀ c r', r = c :: r' → c.isDigit = false) :
    nat (Nat.toDigits 10 n ++ r) = some (n, r) := by
  have h := takeWhile_append_stop Char.isDigit _ r (toDigits_isDigit n) hr
  simp [nat, h.1, h.2, Nat.toDigits_ne_nil, Nat.ofDigitChars_toDigits]

theorem isDigit_false_of_delim {r : List Char} (hr : Delim r) : ∀ c r', r = c :: r' → c.isDigit = false := by
  intro c r' h
  have := hr c r' h
  simp only [isNameChar, Bool.or_eq_false_iff, Char.isAlphanum] at this
  exact this.1.1.1.1.2

/-- `toString` of an integer, as characters. -/
def intChars : Int → List Char
  | Int.ofNat m => Nat.toDigits 10 m
  | Int.negSucc m => '-' :: Nat.toDigits 10 (m + 1)

@[simp] theorem toList_toString_int (v : Int) : (toString v).toList = intChars v := by
  cases v <;> simp [toString, Int.repr, intChars]

theorem int_append (v : Int) (r : List Char) (hr : Delim r) : int (intChars v ++ r) = some (v, r) := by
  have hd := isDigit_false_of_delim hr
  cases v with
  | ofNat m =>
    have : ∀ c ∈ (Nat.toDigits 10 m).head?, c ≠ '-' := by
      intro c hc e
      have := toDigits_isDigit m c (List.mem_of_mem_head? hc)
      rw [e] at this; exact absurd this (by decide)
    cases h : Nat.toDigits 10 m with
    | nil => exact absurd h Nat.toDigits_ne_nil
    | cons c cs =>
      have hc : c ≠ '-' := this c (by simp [h])
      have hn := nat_append m r hd
      rw [h] at hn
      simp only [intChars, h, int, List.cons_append]
      split
      · rename_i heq; cases heq; exact absurd rfl hc
      · simp only [List.cons_append] at hn; simp [hn]
  | negSucc m =>
    simp [intChars, int, nat_append (m + 1) r hd]
    rfl

theorem many_flatMap {α β : Type} (p : P α) (pr : β → List Char) (f : β → α) (rest : List Char) :
    ∀ (xs : List β) (fuel : List Char), xs.length ≤ fuel.length →
      (∀ x ∈ xs, ∀ r, p (pr x ++ r) = some (f x, r)) → p rest = none →
      many p fuel (xs.flatMap pr ++ rest) = some (xs.map f, rest) := by
  intro xs
  induction xs with
  | nil =>
    intro fuel _ _ hrest
    cases fuel <;> simp [many, hrest]
  | cons x xs ih =>
    intro fuel hf hx hrest
    cases fuel with
    | nil => simp at hf
    | cons _ fuel =>
      have := ih fuel (by simpa using hf) (fun y hy => hx y (by simp [hy])) hrest
      simp [many, hx x (by simp), this]

/-- `many` where the items need the rest to begin in a certain way. -/
theorem many_flatMap_delim {α β : Type} (p : P α) (pr : β → List Char) (f : β → α) (rest : List Char)
    (D : List Char → Prop) (hpr : ∀ x r, D (pr x ++ r)) (hD : D rest) :
    ∀ (xs : List β) (fuel : List Char), xs.length ≤ fuel.length →
      (∀ x ∈ xs, ∀ r, D r → p (pr x ++ r) = some (f x, r)) → p rest = none →
      many p fuel (xs.flatMap pr ++ rest) = some (xs.map f, rest) := by
  intro xs
  induction xs with
  | nil =>
    intro fuel _ _ hrest
    cases fuel <;> simp [many, hrest]
  | cons x xs ih =>
    intro fuel hf hx hrest
    cases fuel with
    | nil => simp at hf
    | cons _ fuel =>
      have hD' : D (xs.flatMap pr ++ rest) := by
        cases xs with
        | nil => simpa using hD
        | cons y ys => simp only [List.flatMap_cons, List.append_assoc]; exact hpr _ _
      have := ih fuel (by simpa using hf) (fun y hy => hx y (by simp [hy])) hrest
      simp [many, hx x (by simp) _ hD', this]

/-- The items after the first one, each with its separator. -/
def tailChars {β : Type} (sep : String) (pr : β → List Char) (xs : List β) : List Char :=
  xs.flatMap fun x => sep.toList ++ pr x

/-- The text of a list with separators. -/
def sepChars {β : Type} (sep : String) (pr : β → List Char) : List β → List Char
  | [] => []
  | x :: xs => pr x ++ tailChars sep pr xs

theorem toList_intercalate_map {β : Type} (sep : String) (g : β → String) (xs : List β) :
    (sep.intercalate (xs.map g)).toList = sepChars sep (fun x => (g x).toList) xs := by
  rw [String.toList_intercalate]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [sepChars, tailChars, List.intercalate]
    | cons y ys =>
      simp only [List.map_cons, sepChars, tailChars, List.flatMap_cons] at ih ⊢
      simp only [List.intercalate, List.intersperse_cons_cons, List.flatten_cons] at ih ⊢
      rw [ih]; simp

theorem length_le_tailChars {β : Type} (sep : String) (pr : β → List Char) (xs : List β)
    (h : sep.toList ≠ []) : xs.length ≤ (tailChars sep pr xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have : 0 < sep.toList.length := List.length_pos_iff.2 h
    simp only [tailChars, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- A list with separators: the closing text `c :: cs` and the separator `d :: ds` do not continue a name, no item begins
like the closing text, and after the last item the separator is not followed by an item. -/
theorem sepList_append {α β : Type} (item : P α) (pr : β → List Char) (f : β → α) (sep close : String)
    (c d : Char) (cs ds : List Char) (hc : close.toList = c :: cs) (hs : sep.toList = d :: ds)
    (hcn : isNameChar c = false) (hdn : isNameChar d = false) (xs : List β) (rest fuel : List Char)
    (hfuel : xs.length ≤ fuel.length)
    (hx : ∀ x ∈ xs, ∀ r, Delim r → item (pr x ++ r) = some (f x, r))
    (hfirst : ∀ x ∈ xs, ∀ r, lit close (pr x ++ r) = none)
    (hstop : (lit sep (close.toList ++ rest)).bind item = none) :
    sepList item sep close fuel (sepChars sep pr xs ++ (close.toList ++ rest)) = some (xs.map f, rest) := by
  have hclose : lit close (close.toList ++ rest) = some rest := strip_append _ _
  cases xs with
  | nil => simp [sepList, sepChars, hclose]
  | cons x xs =>
    have hD : Delim (close.toList ++ rest) := by simp [hc, hcn]
    have hD' : Delim (tailChars sep pr xs ++ (close.toList ++ rest)) := by
      cases xs with
      | nil => simpa [tailChars] using hD
      | cons y ys => simp [tailChars, hs, hdn]
    have hm := many_flatMap_delim (fun s => (lit sep s).bind item) (fun x => sep.toList ++ pr x) f
      (close.toList ++ rest) Delim (by intro x r; simp [hs, hdn]) hD xs fuel
      (by simp at hfuel; omega)
      (by
        intro y hy r hr
        have : lit sep (sep.toList ++ pr y ++ r) = some (pr y ++ r) := by
          rw [List.append_assoc]; exact strip_append _ _
        simp only [this, Option.bind_some]
        exact hx y (by simp [hy]) r hr)
      hstop
    have h1 := hfirst x (by simp) (tailChars sep pr xs ++ (close.toList ++ rest))
    have h2 := hx x (by simp) _ hD'
    change many _ fuel (tailChars sep pr xs ++ (close.toList ++ rest)) = _ at hm
    simp only [sepList, sepChars, List.append_assoc, h1, h2, hm, hclose, Option.map_some, List.map_cons]

end Hydropus.Print
