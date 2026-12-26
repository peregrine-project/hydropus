import Hydropus.Print.LlvmRead

/-!
# `readLlvm` reads what `llvmText` prints

The lemmas go from the words to the module: one word, one line, a block, a function, the module.
-/

namespace Hydropus.Print

open PureVeir.Compiler

/-! ## Words -/

theorem lit_def (p : String) (s : List Char) : lit p s = strip p.toList s := rfl

@[simp] theorem val_cons (s : String) (r : List Char) (hs : symOk s = true) (hr : Delim r) :
    val ('%' :: (s.toList ++ r)) = some (s, r) := by
  simp [val, lit_def, name_append s r hs hr]

theorem val_ne (c : Char) (r : List Char) (h : c ≠ '%') : val (c :: r) = none := by
  simp [val, lit_def, Ne.symm h]

@[simp] theorem glob_cons (s : String) (r : List Char) (hs : symOk s = true) :
    glob ('@' :: '"' :: (s.toList ++ '"' :: r)) = some (s, r) := by
  have : Delim ('"' :: r) := by simp; decide
  simp [glob, lit_def, name_append s _ hs this]

theorem glob_percent (r : List Char) : glob ('%' :: r) = none := by simp [glob, lit_def]

@[simp] theorem ty_ll (t : MTy) (r : List Char) (hr : Delim r) : ty (t.ll.toList ++ r) = some (t, r) := by
  cases t with
  | ptr => simp [MTy.ll, ty, lit_def]
  | i w =>
    have h := nat_append w r (isDigit_false_of_delim hr)
    simp [MTy.ll, ty, lit_def, toString, h]

theorem ty_ll_head (t : MTy) : ∃ c r, t.ll.toList = c :: r ∧ (c = 'i' ∨ c = 'p') := by
  cases t with
  | ptr => exact ⟨'p', ['t', 'r'], by simp [MTy.ll], Or.inr rfl⟩
  | i w => exact ⟨'i', Nat.toDigits 10 w, by simp [MTy.ll, toString], Or.inl rfl⟩

/-- A number does not begin with a given character that is not a digit. -/
theorem toDigits_head (n : Nat) : ∃ c r, Nat.toDigits 10 n = c :: r ∧ c.isDigit = true := by
  cases h : Nat.toDigits 10 n with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c r => exact ⟨c, r, rfl, toDigits_isDigit n c (by simp [h])⟩

theorem intChars_head (v : Int) : ∃ c r, intChars v = c :: r ∧ (c = '-' ∨ c.isDigit = true) := by
  cases v with
  | ofNat m =>
    obtain ⟨c, r, h, hc⟩ := toDigits_head m
    exact ⟨c, r, h, Or.inr hc⟩
  | negSucc m => exact ⟨'-', _, rfl, Or.inl rfl⟩

theorem val_toDigits (n : Nat) (r : List Char) : val (Nat.toDigits 10 n ++ r) = none := by
  obtain ⟨c, cs, h, hc⟩ := toDigits_head n
  rw [h]; exact val_ne c _ (by intro e; subst e; exact absurd hc (by decide))

theorem val_intChars (v : Int) (r : List Char) : val (intChars v ++ r) = none := by
  obtain ⟨c, cs, h, hc⟩ := intChars_head v
  rw [h]; refine val_ne c _ (fun e => ?_)
  subst e; rcases hc with hc | hc <;> exact absurd hc (by decide)

theorem valOk_symOk {s : String} (h : valOk s = true) : symOk s = true := by
  simp [valOk] at h; exact h.1

/-- The characters of a typed operand. -/
def argChars (a : MArg) : List Char := a.2.ll.toList ++ ' ' :: '%' :: a.1.toList

theorem arg_append (a : MArg) (r : List Char) (ha : symOk a.1 = true) (hr : Delim r) :
    arg (argChars a ++ r) = some (a, r) := by
  have h1 : Delim (' ' :: '%' :: (a.1.toList ++ r)) := by simp; decide
  simp [arg, argChars, ty_ll a.2 _ h1, lit_def, val_cons a.1 r ha hr]

theorem toList_llArgs (args : List MArg) : (llArgs args).toList = sepChars ", " argChars args := by
  rw [llArgs, toList_intercalate_map]
  congr 1
  funext x
  simp [argChars, llv, toString]

theorem args_append (args : List MArg) (rest fuel : List Char) (hfuel : args.length ≤ fuel.length)
    (ha : ∀ a ∈ args, symOk a.1 = true) :
    sepList arg ", " ")" fuel (sepChars ", " argChars args ++ ')' :: rest) = some (args, rest) := by
  have h := sepList_append arg argChars id ", " ")" ')' ',' [] [' '] (by simp) (by simp) (by decide) (by decide)
    args rest fuel hfuel (fun a h r hr => arg_append a r (ha a h) hr)
    (fun a _ r => by
      obtain ⟨c, cs, hc, h⟩ := ty_ll_head a.2
      rcases h with rfl | rfl <;> simp [argChars, hc, lit_def])
    (by simp [lit_def])
  simpa using h

theorem length_le_sepChars {β : Type} (sep : String) (pr : β → List Char) (xs : List β) (hs : sep.toList ≠ [])
    (hp : ∀ x ∈ xs, pr x ≠ []) : xs.length ≤ (sepChars sep pr xs).length := by
  cases xs with
  | nil => simp
  | cons x xs =>
    have := length_le_tailChars sep pr xs hs
    have : 0 < (pr x).length := List.length_pos_iff.2 (hp x (by simp))
    simp only [sepChars, List.length_append, List.length_cons]
    omega

theorem argChars_ne_nil (a : MArg) : argChars a ≠ [] := by simp [argChars]

/-! ## The lines of an operation -/

/-- The characters of a line. -/
def rawText : Raw → List Char
  | .op o => ' ' :: ' ' :: ((llLine o).toList ++ ['\n'])
  | .shr r t a n =>
    ' ' :: ' ' :: ((s!"{llv r} = lshr {t.ll} {llv a}, {n}").toList ++ ['\n'])

/-- The lines of an operation. -/
def rawOf : MOp → List Raw
  | .binop r "intr.umulh" t a b =>
    let w := widthOf t
    [.op (.cast (r ++ ".h.a") "zext" (.i w) (.i (2 * w)) a), .op (.cast (r ++ ".h.b") "zext" (.i w) (.i (2 * w)) b),
      .op (.binop (r ++ ".h.p") "mul" (.i (2 * w)) (r ++ ".h.a") (r ++ ".h.b")),
      .shr (r ++ ".h.s") (.i (2 * w)) (r ++ ".h.p") w,
      .op (.cast r "trunc" (.i (2 * w)) (.i w) (r ++ ".h.s"))]
  | o => [.op o]

/-- A line that the reader takes back. -/
def rawOk : Raw → Bool
  | .op o => opOk o && (match o with | .binop _ op .. => op != "intr.umulh" | _ => true)
  | .shr r _ a _ => valOk r && valOk a

def signedRaw : Raw → Raw
  | .op o => .op (signedConst o)
  | l => l

theorem signedOf_mtyWidth (t : MTy) (v : Int) :
    signedOf (match t with | .i w => w | .ptr => 64) v = signedOf (widthOf t) v := by
  cases t <;> rfl

theorem predicates_icmpName (p : Nat) (h : p ≤ 9) :
    predicates.contains (icmpName p) = true ∧ predicates.idxOf (icmpName p) = p ∧ symOk (icmpName p) = true := by
  match p, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide

theorem opBody_def (r w : String) (rest : List Char) (hr : symOk r = true) (hw : symOk w = true) :
    opBody ('%' :: (r.toList ++ ' ' :: '=' :: ' ' :: (w.toList ++ ' ' :: rest))) = defRest r w rest := by
  have h1 : Delim (' ' :: '=' :: ' ' :: (w.toList ++ ' ' :: rest)) := by simp; decide
  have h2 : Delim (' ' :: rest) := by simp; decide
  simp [opBody, lit_def, val_cons r _ hr h1, name_append w _ hw h2]

syntax "word_delim" : tactic
macro_rules | `(tactic| word_delim) => `(tactic| (simp <;> decide))

theorem delim_nl (r : List Char) : Delim ('\n' :: r) := by word_delim
theorem delim_sp (r : List Char) : Delim (' ' :: r) := by word_delim
theorem delim_comma (r : List Char) : Delim (',' :: r) := by word_delim
theorem delim_paren (r : List Char) : Delim (')' :: r) := by word_delim
theorem delim_open (r : List Char) : Delim ('(' :: r) := by word_delim

/-- The body of a line of an operation is read as the operation. -/
theorem opBody_op (o : MOp) (rest : List Char) (ho : rawOk (.op o) = true) :
    opBody ((llLine o).toList ++ '\n' :: rest) = some (.op (signedConst o), '\n' :: rest) := by
  simp only [rawOk, Bool.and_eq_true] at ho
  obtain ⟨ho, hu⟩ := ho
  have dn := delim_nl rest
  cases o with simp only [llLine]
  | const r t v =>
    simp only [opOk] at ho
    have e : (MOp.const r t v).ll.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: ("add".toList ++ ' ' ::
        (t.ll.toList ++ ' ' :: '0' :: ',' :: ' ' :: (intChars (signedOf (widthOf t) v) ++ '\n' :: rest)))) := by
      cases t <;> simp [MOp.ll, llv, toString, widthOf, ← toList_toString_int]
    rw [e, opBody_def r "add" _ (valOk_symOk ho) (by decide)]
    simp [defRest, addRest, ty_ll t _ (delim_sp _), lit_def, int_append _ _ dn, signedConst]
  | binop r op t a b =>
    simp only [opOk, Bool.and_eq_true, Bool.or_eq_true] at ho
    obtain ⟨⟨⟨hr, ha⟩, hb⟩, hop⟩ := ho
    have hop : binops.contains op = true := by
      rcases hop with h | h
      · exact h
      · simp at hu h; exact absurd h.1 hu
    have hsym : symOk op = true := by
      simp [binops] at hop
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have e : (MOp.binop r op t a b).ll.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: (op.toList ++ ' ' ::
        (t.ll.toList ++ ' ' :: '%' :: (a.toList ++ ',' :: ' ' :: '%' :: (b.toList ++ '\n' :: rest))))) := by
      have : (op == "intr.umulh") = false := by simpa using hu
      simp [MOp.ll, llv, toString, this]
    rw [e, opBody_def r op _ (valOk_symOk hr) hsym]
    simp [binops] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [defRest, binops, addRest, lshrRest, binRest, ty_ll t _ (delim_sp _), lit_def,
        val_cons a _ (valOk_symOk ha) (delim_comma _), val_cons b _ (valOk_symOk hb) dn, signedConst]
  | icmp r p t a b =>
    simp only [opOk, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hr, ha⟩, hb⟩, hp⟩ := ho
    obtain ⟨p1, p2, p3⟩ := predicates_icmpName p hp
    have e : (MOp.icmp r p t a b).ll.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: ("icmp".toList ++ ' ' ::
        ((icmpName p).toList ++ ' ' :: (t.ll.toList ++ ' ' :: '%' :: (a.toList ++ ',' :: ' ' :: '%' :: (b.toList ++ '\n' :: rest)))))) := by
      simp [MOp.ll, llv, toString]
    rw [e, opBody_def r "icmp" _ (valOk_symOk hr) (by decide)]
    simp only [List.contains_iff_mem] at p1
    simp [defRest, icmpRest, name_append _ _ p3 (delim_sp _), ty_ll t _ (delim_sp _), lit_def,
      val_cons a _ (valOk_symOk ha) (delim_comma _), val_cons b _ (valOk_symOk hb) dn, p1, p2, signedConst]
  | cast r op s d a =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨⟨hr, ha⟩, hop⟩ := ho
    have hsym : symOk op = true := by
      simp [casts] at hop; rcases hop with rfl | rfl | rfl | rfl <;> decide
    have e : (MOp.cast r op s d a).ll.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: (op.toList ++ ' ' ::
        (s.ll.toList ++ ' ' :: '%' :: (a.toList ++ ' ' :: 't' :: 'o' :: ' ' :: (d.ll.toList ++ '\n' :: rest))))) := by
      simp [MOp.ll, llv, toString]
    rw [e, opBody_def r op _ (valOk_symOk hr) hsym]
    simp [casts] at hop
    rcases hop with rfl | rfl | rfl | rfl <;>
      simp [defRest, binops, casts, castRest, ty_ll s _ (delim_sp _), lit_def,
        val_cons a _ (valOk_symOk ha) (delim_sp _), ty_ll d _ dn, signedConst]
  | gep r b off =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨⟨⟨hr, hb⟩, _⟩, _⟩ := ho
    have e : (MOp.gep r b off).ll.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: ("getelementptr".toList ++ ' ' ::
        ('i' :: '8' :: ',' :: ' ' :: 'p' :: 't' :: 'r' :: ' ' :: '%' :: (b.toList ++ ',' :: ' ' :: 'i' :: '6' :: '4' :: ' ' ::
          (intChars off ++ '\n' :: rest))))) := by
      simp [MOp.ll, llv, ← toList_toString_int]
      simp [toString]
    rw [e, opBody_def r "getelementptr" _ (valOk_symOk hr) (by decide)]
    simp [defRest, gepRest, lit_def, glob_percent, val_cons b _ (valOk_symOk hb) (delim_comma _),
      val_intChars, int_append _ _ dn, signedConst]
  | gepDyn r b i =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨⟨hr, hb⟩, hi⟩ := ho
    have e : (MOp.gepDyn r b i).ll.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: ("getelementptr".toList ++ ' ' ::
        ('i' :: '8' :: ',' :: ' ' :: 'p' :: 't' :: 'r' :: ' ' :: '%' :: (b.toList ++ ',' :: ' ' :: 'i' :: '6' :: '4' :: ' ' ::
          '%' :: (i.toList ++ '\n' :: rest))))) := by
      simp [MOp.ll, llv, toString]
    rw [e, opBody_def r "getelementptr" _ (valOk_symOk hr) (by decide)]
    simp [defRest, gepRest, lit_def, glob_percent, val_cons b _ (valOk_symOk hb) (delim_comma _),
      val_cons i _ (valOk_symOk hi) dn, signedConst]
  | load r t p =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨hr, hp⟩ := ho
    change opBody ((llLine (.load r t p)).toList ++ '\n' :: rest) = _
    have e : (llLine (.load r t p)).toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: ("load".toList ++ ' ' ::
        (t.ll.toList ++ ',' :: ' ' :: 'p' :: 't' :: 'r' :: ' ' :: '%' :: (p.toList ++
          ',' :: ' ' :: 'a' :: 'l' :: 'i' :: 'g' :: 'n' :: ' ' :: '1' :: '\n' :: rest)))) := by
      simp [llLine, llv, toString]
    rw [e, opBody_def r "load" _ (valOk_symOk hr) (by decide)]
    simp [defRest, loadRest, lit_def, ty_ll t _ (delim_comma _), val_cons p _ (valOk_symOk hp) (delim_comma _), signedConst]
  | store v t p =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨hv, hp⟩ := ho
    change opBody ((llLine (.store v t p)).toList ++ '\n' :: rest) = _
    have e : (llLine (.store v t p)).toList ++ '\n' :: rest = 's' :: 't' :: 'o' :: 'r' :: 'e' :: ' ' ::
        (t.ll.toList ++ ' ' :: '%' :: (v.toList ++ ',' :: ' ' :: 'p' :: 't' :: 'r' :: ' ' :: '%' :: (p.toList ++
          ',' :: ' ' :: 'a' :: 'l' :: 'i' :: 'g' :: 'n' :: ' ' :: '1' :: '\n' :: rest))) := by
      simp [llLine, llv, toString]
    rw [e]
    simp [opBody, storeRest, lit_def, ty_ll t _ (delim_sp _), val_cons v _ (valOk_symOk hv) (delim_comma _),
      val_cons p _ (valOk_symOk hp) (delim_comma _), signedConst]
  | call r t f args =>
    simp only [opOk, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨hr, hf⟩, ha⟩ := ho
    have e : (MOp.call r t f args).ll.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: ("call".toList ++ ' ' ::
        (t.ll.toList ++ ' ' :: '@' :: '"' :: (f.toList ++ '"' :: '(' ::
          (sepChars ", " argChars args ++ ')' :: '\n' :: rest))))) := by
      simp [MOp.ll, llv, llg, toString, toList_llArgs]
    rw [e, opBody_def r "call" _ (valOk_symOk hr) (by decide)]
    have hlen := length_le_sepChars ", " argChars args (by simp) (fun a _ => argChars_ne_nil a)
    simp [defRest, callRest, lit_def, ty_ll t _ (delim_sp _), glob_cons f _ (globOk_symOk hf), signedConst]
    rw [args_append args ('\n' :: rest) _ (by simp only [List.length_append]; omega) (fun a h => valOk_symOk (ha a h))]
    rfl
  | callInd r t f args =>
    simp only [opOk, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨hr, hf⟩, ha⟩ := ho
    have e : (MOp.callInd r t f args).ll.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: ("call".toList ++ ' ' ::
        (t.ll.toList ++ ' ' :: '%' :: (f.toList ++ '(' ::
          (sepChars ", " argChars args ++ ')' :: '\n' :: rest))))) := by
      simp [MOp.ll, llv, toString, toList_llArgs]
    rw [e, opBody_def r "call" _ (valOk_symOk hr) (by decide)]
    have hlen := length_le_sepChars ", " argChars args (by simp) (fun a _ => argChars_ne_nil a)
    simp [defRest, callRest, lit_def, ty_ll t _ (delim_sp _), glob_percent, val_cons f _ (valOk_symOk hf) (delim_open _),
      signedConst]
    rw [args_append args ('\n' :: rest) _ (by simp only [List.length_append]; omega) (fun a h => valOk_symOk (ha a h))]
    rfl
  | addressof r s =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨hr, hs⟩ := ho
    have e : (MOp.addressof r s).ll.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: ("getelementptr".toList ++ ' ' ::
        ('i' :: '8' :: ',' :: ' ' :: 'p' :: 't' :: 'r' :: ' ' :: '@' :: '"' :: (s.toList ++ '"' :: ',' :: ' ' :: 'i' :: '6' :: '4' :: ' ' ::
          '0' :: '\n' :: rest)))) := by
      simp [MOp.ll, llv, llg, toString]
    rw [e, opBody_def r "getelementptr" _ (valOk_symOk hr) (by decide)]
    simp [defRest, gepRest, lit_def, glob_cons s _ (globOk_symOk hs), signedConst]
  | alloca r n =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨hr, hn⟩ := ho
    have e : (MOp.alloca r n).ll.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: ("alloca".toList ++ ' ' ::
        ('i' :: '8' :: ',' :: ' ' :: 'i' :: '6' :: '4' :: ' ' :: '%' :: (n.toList ++
          ',' :: ' ' :: 'a' :: 'l' :: 'i' :: 'g' :: 'n' :: ' ' :: '1' :: '6' :: '\n' :: rest)))) := by
      simp [MOp.ll, llv, toString]
    rw [e, opBody_def r "alloca" _ (valOk_symOk hr) (by decide)]
    simp [defRest, allocaRest, lit_def, val_cons n _ (valOk_symOk hn) (delim_comma _), signedConst]
  | memcpy d s n =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨⟨hd, hs⟩, hn⟩ := ho
    have e : (MOp.memcpy d s n).ll.toList ++ '\n' :: rest = "call void @llvm.memcpy.p0.p0.i64(ptr ".toList ++
        '%' :: (d.toList ++ ',' :: ' ' :: 'p' :: 't' :: 'r' :: ' ' :: '%' :: (s.toList ++
          ',' :: ' ' :: 'i' :: '6' :: '4' :: ' ' :: '%' :: (n.toList ++
          ',' :: ' ' :: 'i' :: '1' :: ' ' :: 'f' :: 'a' :: 'l' :: 's' :: 'e' :: ')' :: '\n' :: rest))) := by
      simp [MOp.ll, llv, toString]
    rw [e]
    simp [opBody, memcpyRest, lit_def, val_cons d _ (valOk_symOk hd) (delim_comma _),
      val_cons s _ (valOk_symOk hs) (delim_comma _), val_cons n _ (valOk_symOk hn) (delim_comma _), signedConst]

theorem opLine_rawText (l : Raw) (rest : List Char) (hl : rawOk l = true) :
    opLine (rawText l ++ rest) = some (signedRaw l, rest) := by
  cases l with
  | op o =>
    have h := opBody_op o rest hl
    simp [opLine, rawText, lit_def, h, signedRaw]
  | shr r t a n =>
    simp only [rawOk, Bool.and_eq_true] at hl
    obtain ⟨hr, ha⟩ := hl
    have e : rawText (.shr r t a n) ++ rest = ' ' :: ' ' :: '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: ("lshr".toList ++ ' ' ::
        (t.ll.toList ++ ' ' :: '%' :: (a.toList ++ ',' :: ' ' :: (Nat.toDigits 10 n ++ '\n' :: rest))))) := by
      simp [rawText, llv, toString]
    have hn := nat_append n ('\n' :: rest) (isDigit_false_of_delim (delim_nl rest))
    have hb := opBody_def r "lshr" (t.ll.toList ++ ' ' :: '%' :: (a.toList ++ ',' :: ' ' ::
      (Nat.toDigits 10 n ++ '\n' :: rest))) (valOk_symOk hr) (by decide)
    have hd : defRest r "lshr" = lshrRest r := by simp [defRest]
    rw [hd] at hb
    have hl : lshrRest r (t.ll.toList ++ ' ' :: '%' :: (a.toList ++ ',' :: ' ' :: (Nat.toDigits 10 n ++ '\n' :: rest)))
        = some (.shr r t a n, '\n' :: rest) := by
      simp [lshrRest, ty_ll t _ (delim_sp _), lit_def, val_cons a _ (valOk_symOk ha) (delim_comma _), val_toDigits, hn]
    have hb' := hb.trans hl
    simp only [String.reduceToList, List.cons_append, List.nil_append] at e hb'
    simp [e, opLine, lit_def, hb', signedRaw]

end Hydropus.Print
