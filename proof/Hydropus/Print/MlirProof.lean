import Hydropus.Print.MlirRead
import Hydropus.Print.LlvmModule

/-!
# `readMlir m.print = some (signedConsts m)`

The theorem `readMlir_print`, for a module `m` with `printableB m`: the condition of `readLlvm_llvmText`.
-/

namespace Hydropus.Print

open PureVeir.Compiler Hydropus.Print.Mlir

/-! ## Words -/

theorem mty_print (t : MTy) (r : List Char) (hr : Delim r) : mty (t.print.toList ++ r) = some (t, r) := by
  cases t with
  | ptr => simp [MTy.print, mty, lit_def]
  | i w =>
    have h := nat_append w r (isDigit_false_of_delim hr)
    simp [MTy.print, mty, lit_def, toString, h]

theorem print_head (t : MTy) : ∃ c r, t.print.toList = c :: r ∧ (c = 'i' ∨ c = '!') := by
  cases t with
  | ptr => exact ⟨'!', "llvm.ptr".toList, by simp [MTy.print], Or.inr rfl⟩
  | i w => exact ⟨'i', Nat.toDigits 10 w, by simp [MTy.print, toString], Or.inl rfl⟩

/-- `%x`. -/
def valChars (x : String) : List Char := '%' :: x.toList

/-- `t`. -/
def tyChars (t : MTy) : List Char := t.print.toList

theorem sepChars_map {α β : Type} (sep : String) (pr : β → List Char) (g : α → β) (l : List α) :
    sepChars sep pr (l.map g) = sepChars sep (fun x => pr (g x)) l := by
  cases l with
  | nil => rfl
  | cons x l => simp [sepChars, tailChars, List.flatMap_map]

theorem length_le_of_ne {β : Type} (sep : String) (pr : β → List Char) (xs : List β) (r : List Char)
    (hs : sep.toList ≠ []) (hp : ∀ x ∈ xs, pr x ≠ []) : xs.length ≤ (sepChars sep pr xs ++ r).length := by
  have := length_le_sepChars sep pr xs hs hp
  simp only [List.length_append]; omega

theorem operands_append (xs : List String) (r : List Char) (h : ∀ x ∈ xs, symOk x = true) :
    operands (sepChars ", " valChars xs ++ ')' :: r) = some (xs, r) := by
  have := sepList_append val valChars id ", " ")" ')' ',' [] [' '] (by simp) (by simp) (by decide) (by decide) xs r _
    (length_le_of_ne ", " valChars xs (')' :: r) (by simp) (fun _ _ => by simp [valChars]))
    (fun x hx r hr => val_cons x r (h x hx) hr) (fun x _ r => by simp [valChars, lit_def]) (by simp [lit_def])
  simpa [operands] using this

theorem types_append (ts : List MTy) (r : List Char) :
    types (sepChars ", " tyChars ts ++ ')' :: r) = some (ts, r) := by
  have := sepList_append mty tyChars id ", " ")" ')' ',' [] [' '] (by simp) (by simp) (by decide) (by decide) ts r _
    (length_le_of_ne ", " tyChars ts (')' :: r) (by simp) (fun t _ => by
      obtain ⟨c, cs, h, _⟩ := print_head t
      simp [tyChars, h]))
    (fun t _ r hr => mty_print t r hr)
    (fun t _ r => by
      obtain ⟨c, cs, h, h'⟩ := print_head t
      rcases h' with rfl | rfl <;> simp [tyChars, h, lit_def])
    (by simp [lit_def])
  simpa [types] using this

theorem signature_append (ts : List MTy) (t : MTy) (r : List Char) (hr : Delim r) :
    signature (sepChars ", " tyChars ts ++ ')' :: ' ' :: '-' :: '>' :: ' ' :: (t.print.toList ++ r))
      = some ((ts, t), r) := by
  simp [signature, types_append, lit_def, mty_print t r hr]

theorem typed_fst_snd (args : List MArg) : typed (args.map (·.1)) (args.map (·.2)) = some args := by
  have h : (args.map (·.1)).zip (args.map (·.2)) = args := by
    induction args with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp [typed, h]

theorem toList_vals (xs : List String) : (plist (xs.map pv)).toList = sepChars ", " valChars xs := by
  rw [plist, toList_intercalate_map]
  congr 1

theorem toList_argVals (args : List MArg) :
    (plist (args.map (pv ·.1))).toList = sepChars ", " valChars (args.map (·.1)) := by
  rw [← toList_vals, List.map_map]; rfl

theorem toList_ptys (ts : List MTy) : (ptys ts).toList = sepChars ", " tyChars ts := by
  rw [ptys, plist, toList_intercalate_map]
  rfl

/-! ## Operations -/

theorem opBody_def' (r w : String) (rest : List Char) (hr : symOk r = true) (hw : symOk w = true) :
    Mlir.opBody ('%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' :: 'l' :: 'v' :: 'm' :: '.' :: (w.toList ++ '"' :: rest)))
      = Mlir.defRest r w rest := by
  have h1 : Delim (' ' :: '=' :: ' ' :: '"' :: 'l' :: 'l' :: 'v' :: 'm' :: '.' :: (w.toList ++ '"' :: rest)) := delim_sp _
  have h2 : Delim ('"' :: rest) := by simp; decide
  simp [Mlir.opBody, lit_def, val_cons r _ hr h1, name_append w _ hw h2]

theorem delim_close (r : List Char) : Delim ('}' :: r) := by word_delim
theorem delim_gt (r : List Char) : Delim ('>' :: r) := by word_delim
theorem delim_brack (r : List Char) : Delim (']' :: r) := by word_delim
theorem delim_colon (r : List Char) : Delim (':' :: r) := by word_delim
theorem delim_quote (r : List Char) : Delim ('"' :: r) := by word_delim

theorem opBody_print (o : MOp) (rest : List Char) (ho : opOk o = true) :
    Mlir.opBody (o.print.toList ++ '\n' :: rest) = some (signedConst o, '\n' :: rest) := by
  have dn := delim_nl rest
  cases o with
  | const r t v =>
    simp only [opOk] at ho
    have e : (MOp.const r t v).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' :: 'l' ::
        'v' :: 'm' :: '.' :: ("mlir.constant".toList ++ '"' :: '(' :: ')' :: ' ' :: '<' :: '{' :: 'v' :: 'a' :: 'l' :: 'u' ::
        'e' :: ' ' :: '=' :: ' ' :: (intChars (signedOf (widthOf t) v) ++ ' ' :: ':' :: ' ' :: (t.print.toList ++
        '}' :: '>' :: ' ' :: ':' :: ' ' :: '(' :: ')' :: ' ' :: '-' :: '>' :: ' ' :: (t.print.toList ++ '\n' :: rest))))) := by
      cases t <;> simp [MOp.print, pv, toString, widthOf, ← toList_toString_int]
    rw [e, opBody_def' r "mlir.constant" _ (valOk_symOk ho) (by decide)]
    simp [Mlir.defRest, constRest, lit_def, int_append _ _ (delim_sp _), mty_print t _ (delim_close _),
      mty_print t _ dn, signedConst]
  | binop r op t a b =>
    simp only [opOk, Bool.and_eq_true, Bool.or_eq_true] at ho
    obtain ⟨⟨⟨hr, ha⟩, hb⟩, hop⟩ := ho
    have hop : op ∈ binops ∨ op = "intr.umulh" := by
      rcases hop with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h.1)
    have hsym : symOk op = true := by
      simp [binops] at hop
      rcases hop with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
    have e : (MOp.binop r op t a b).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' ::
        'l' :: 'v' :: 'm' :: '.' :: (op.toList ++ '"' :: '(' :: (sepChars ", " valChars [a, b] ++ ')' :: ' ' :: ':' :: ' ' ::
        '(' :: (sepChars ", " tyChars [t, t] ++ ')' :: ' ' :: '-' :: '>' :: ' ' :: (t.print.toList ++ '\n' :: rest))))) := by
      simp [MOp.print, pv, toString, sepChars, tailChars, valChars, tyChars]
    rw [e, opBody_def' r op _ (valOk_symOk hr) hsym]
    have hx := operands_append [a, b]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    have hx := fun r => hx r ⟨valOk_symOk ha, valOk_symOk hb⟩
    have hs := signature_append [t, t] t ('\n' :: rest) dn
    simp [binops] at hop
    rcases hop with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
      simp [Mlir.defRest, binops, Mlir.binRest, lit_def, hx, hs, signedConst]
  | icmp r p t a b =>
    simp only [opOk, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hr, ha⟩, hb⟩, _⟩ := ho
    have e : (MOp.icmp r p t a b).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' ::
        'l' :: 'v' :: 'm' :: '.' :: ("icmp".toList ++ '"' :: '(' :: '%' :: (a.toList ++ ',' :: ' ' :: '%' :: (b.toList ++
        ')' :: ' ' :: '<' :: '{' :: 'p' :: 'r' :: 'e' :: 'd' :: 'i' :: 'c' :: 'a' :: 't' :: 'e' :: ' ' :: '=' :: ' ' ::
        (Nat.toDigits 10 p ++ ' ' :: ':' :: ' ' :: 'i' :: '6' :: '4' :: '}' :: '>' :: ' ' :: ':' :: ' ' :: '(' ::
        (t.print.toList ++ ',' :: ' ' :: (t.print.toList ++ ')' :: ' ' :: '-' :: '>' :: ' ' :: 'i' :: '1' ::
        '\n' :: rest))))))) := by
      simp [MOp.print, pv, toString]
    rw [e, opBody_def' r "icmp" _ (valOk_symOk hr) (by decide)]
    have hn := fun r => nat_append p (' ' :: r) (isDigit_false_of_delim (delim_sp r))
    simp [Mlir.defRest, Mlir.icmpRest, lit_def, val_cons a _ (valOk_symOk ha) (delim_comma _),
      val_cons b _ (valOk_symOk hb) (delim_paren _), hn, mty_print t _ (delim_comma _), mty_print t _ (delim_paren _),
      signedConst]
  | cast r op s d a =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨⟨hr, ha⟩, hop⟩ := ho
    have hsym : symOk op = true := by
      simp [casts] at hop; rcases hop with rfl | rfl | rfl | rfl <;> decide
    have e : (MOp.cast r op s d a).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' ::
        'l' :: 'v' :: 'm' :: '.' :: (op.toList ++ '"' :: '(' :: '%' :: (a.toList ++ ')' :: ' ' :: ':' :: ' ' :: '(' ::
        (s.print.toList ++ ')' :: ' ' :: '-' :: '>' :: ' ' :: (d.print.toList ++ '\n' :: rest))))) := by
      simp [MOp.print, pv, toString]
    rw [e, opBody_def' r op _ (valOk_symOk hr) hsym]
    simp [casts] at hop
    rcases hop with rfl | rfl | rfl | rfl <;>
      simp [Mlir.defRest, binops, casts, Mlir.castRest, lit_def, val_cons a _ (valOk_symOk ha) (delim_paren _),
        mty_print s _ (delim_paren _), mty_print d _ dn, signedConst]
  | gep r b off =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨⟨⟨hr, hb⟩, _⟩, _⟩ := ho
    have e : (MOp.gep r b off).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' ::
        'l' :: 'v' :: 'm' :: '.' :: ("getelementptr".toList ++ '"' :: '(' :: (sepChars ", " valChars [b] ++ ')' ::
        (" <{elem_type = i8, rawConstantIndices = array<i32: ".toList ++ (intChars off ++
        (">}> : (!llvm.ptr) -> !llvm.ptr".toList ++ '\n' :: rest)))))) := by
      simp [MOp.print, pv, toString, sepChars, tailChars, valChars, ← toList_toString_int]
    have hx := operands_append [b]
    simp only [List.mem_singleton, forall_eq] at hx
    have hx := fun r => hx r (valOk_symOk hb)
    rw [e, opBody_def' r "getelementptr" _ (valOk_symOk hr) (by decide)]
    simp [Mlir.defRest, Mlir.gepRest, lit_def, hx, int_append _ _ (delim_gt _), signedConst]
  | gepDyn r b i =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨⟨hr, hb⟩, hi⟩ := ho
    have e : (MOp.gepDyn r b i).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' ::
        'l' :: 'v' :: 'm' :: '.' :: ("getelementptr".toList ++ '"' :: '(' :: (sepChars ", " valChars [b, i] ++ ')' ::
        (" <{elem_type = i8, rawConstantIndices = array<i32: ".toList ++ (intChars (-2147483648) ++
        (">}> : (!llvm.ptr, i64) -> !llvm.ptr".toList ++ '\n' :: rest)))))) := by
      have : intChars (-2147483648) = "-2147483648".toList := by
        rw [← toList_toString_int]; rfl
      simp [MOp.print, pv, toString, sepChars, tailChars, valChars, this]
    have hx := operands_append [b, i]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    have hx := fun r => hx r ⟨valOk_symOk hb, valOk_symOk hi⟩
    rw [e, opBody_def' r "getelementptr" _ (valOk_symOk hr) (by decide)]
    simp [Mlir.defRest, Mlir.gepRest, lit_def, hx, int_append _ _ (delim_gt _), signedConst]
  | load r t p =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨hr, hp⟩ := ho
    have e : (MOp.load r t p).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' ::
        'l' :: 'v' :: 'm' :: '.' :: ("load".toList ++ '"' :: '(' :: '%' :: (p.toList ++ ')' ::
        (" <{alignment = 1 : i64}> : (!llvm.ptr) -> ".toList ++ (t.print.toList ++ '\n' :: rest))))) := by
      simp [MOp.print, pv, toString]
    rw [e, opBody_def' r "load" _ (valOk_symOk hr) (by decide)]
    simp [Mlir.defRest, Mlir.loadRest, lit_def, val_cons p _ (valOk_symOk hp) (delim_paren _), mty_print t _ dn, signedConst]
  | store v t p =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨hv, hp⟩ := ho
    have e : (MOp.store v t p).print.toList ++ '\n' :: rest = "\"llvm.store\"(".toList ++ '%' :: (v.toList ++ ',' :: ' ' ::
        '%' :: (p.toList ++ ')' :: (" <{alignment = 1 : i64}> : (".toList ++ (t.print.toList ++ ',' ::
        (" !llvm.ptr) -> ()".toList ++ '\n' :: rest))))) := by
      simp [MOp.print, pv, toString]
    rw [e]
    simp [Mlir.opBody, Mlir.storeRest, lit_def, val_cons v _ (valOk_symOk hv) (delim_comma _),
      val_cons p _ (valOk_symOk hp) (delim_paren _), mty_print t _ (delim_comma _), signedConst]
  | call r t f args =>
    simp only [opOk, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨hr, hf⟩, ha⟩ := ho
    have e : (MOp.call r t f args).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' ::
        'l' :: 'v' :: 'm' :: '.' :: ("call".toList ++ '"' :: '(' :: (sepChars ", " valChars (args.map (·.1)) ++ ')' ::
        (" <{callee = @\"".toList ++ (f.toList ++ '"' :: ("}> : (".toList ++ (sepChars ", " tyChars (args.map (·.2)) ++
        ')' :: ' ' :: '-' :: '>' :: ' ' :: (t.print.toList ++ '\n' :: rest)))))))) := by
      simp [MOp.print, pv, symRef, toString, toList_ptys, ← toList_argVals]
    have hx := fun r => operands_append (args.map (·.1)) r (by
      intro x hx
      obtain ⟨a, h, rfl⟩ := List.mem_map.1 hx
      exact valOk_symOk (ha a h))
    rw [e, opBody_def' r "call" _ (valOk_symOk hr) (by decide)]
    simp [Mlir.defRest, Mlir.callRest, lit_def, hx, name_append f _ (globOk_symOk hf) (delim_quote _),
      signature_append (args.map (·.2)) t ('\n' :: rest) dn, typed_fst_snd, signedConst]
  | callInd r t f args =>
    simp only [opOk, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨hr, hf⟩, ha⟩ := ho
    have e : (MOp.callInd r t f args).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' ::
        'l' :: 'v' :: 'm' :: '.' :: ("call".toList ++ '"' :: '(' :: (sepChars ", " valChars (f :: args.map (·.1)) ++ ')' ::
        ' ' :: ':' :: ' ' :: '(' :: (sepChars ", " tyChars (.ptr :: args.map (·.2)) ++
        ')' :: ' ' :: '-' :: '>' :: ' ' :: (t.print.toList ++ '\n' :: rest))))) := by
      have h1 : plist (pv f :: args.map (pv ·.1)) = plist ((f :: args.map (·.1)).map pv) := by
        simp [List.map_map, Function.comp_def]
      simp only [MOp.print, h1]
      simp [pv, toString, toList_ptys, ← toList_vals]
    have hx := fun r => operands_append (f :: args.map (·.1)) r (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact valOk_symOk hf
      obtain ⟨a, h, rfl⟩ := List.mem_map.1 hx
      exact valOk_symOk (ha a h))
    rw [e, opBody_def' r "call" _ (valOk_symOk hr) (by decide)]
    simp [Mlir.defRest, Mlir.callRest, lit_def, hx, signature_append (.ptr :: args.map (·.2)) t ('\n' :: rest) dn,
      typed_fst_snd, signedConst]
  | addressof r s =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨hr, hs⟩ := ho
    have e : (MOp.addressof r s).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' ::
        'l' :: 'v' :: 'm' :: '.' :: ("mlir.addressof".toList ++ '"' :: ("() <{global_name = @\"".toList ++ (s.toList ++ '"' ::
        ("}> : () -> !llvm.ptr".toList ++ '\n' :: rest))))) := by
      simp [MOp.print, pv, symRef, toString]
    rw [e, opBody_def' r "mlir.addressof" _ (valOk_symOk hr) (by decide)]
    simp [Mlir.defRest, addressofRest, lit_def, name_append s _ (globOk_symOk hs) (delim_quote _), signedConst]
  | alloca r n =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨hr, hn⟩ := ho
    have e : (MOp.alloca r n).print.toList ++ '\n' :: rest = '%' :: (r.toList ++ ' ' :: '=' :: ' ' :: '"' :: 'l' ::
        'l' :: 'v' :: 'm' :: '.' :: ("alloca".toList ++ '"' :: '(' :: '%' :: (n.toList ++ ')' ::
        (" <{elem_type = i8}> : (i64) -> !llvm.ptr".toList ++ '\n' :: rest)))) := by
      simp [MOp.print, pv, toString]
    rw [e, opBody_def' r "alloca" _ (valOk_symOk hr) (by decide)]
    simp [Mlir.defRest, Mlir.allocaRest, lit_def, val_cons n _ (valOk_symOk hn) (delim_paren _), signedConst]
  | memcpy d s n =>
    simp only [opOk, Bool.and_eq_true] at ho
    obtain ⟨⟨hd, hs⟩, hn⟩ := ho
    have e : (MOp.memcpy d s n).print.toList ++ '\n' :: rest = "\"llvm.intr.memcpy\"(".toList ++ '%' :: (d.toList ++ ',' ::
        ' ' :: '%' :: (s.toList ++ ',' :: ' ' :: '%' :: (n.toList ++ ')' ::
        (" <{isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()".toList ++ '\n' :: rest)))) := by
      simp [MOp.print, pv, toString]
    rw [e]
    simp [Mlir.opBody, Mlir.memcpyRest, lit_def, val_cons d _ (valOk_symOk hd) (delim_comma _),
      val_cons s _ (valOk_symOk hs) (delim_comma _), val_cons n _ (valOk_symOk hn) (delim_paren _), signedConst]

/-- The characters of a line of an operation. -/
def opChars (o : MOp) : List Char := ' ' :: ' ' :: ' ' :: ' ' :: (o.print.toList ++ ['\n'])

theorem opLine_print (o : MOp) (rest : List Char) (ho : opOk o = true) :
    Mlir.opLine (opChars o ++ rest) = some (signedConst o, rest) := by
  have h := opBody_print o rest ho
  simp [Mlir.opLine, opChars, lit_def, h]

/-! ## Terminators -/

/-- What the reader needs of a terminator: names, and case values that fit. -/
def termArgsOk : MTerm → Bool
  | .ret v => symOk v.1
  | .br _ a => a.all (symOk ·.1)
  | .condBr _ _ ta _ fa => ta.all (symOk ·.1) && fa.all (symOk ·.1)
  | _ => true

def termChars (t : MTerm) : List Char := ' ' :: ' ' :: ' ' :: ' ' :: (t.print.toList ++ ['\n'])

theorem opLine_termChars (t : MTerm) (rest : List Char) : Mlir.opLine (termChars t ++ rest) = none := by
  cases t with
  | ret v =>
    obtain ⟨v, t⟩ := v
    simp [Mlir.opLine, termChars, MTerm.print, toString, Mlir.opBody, lit_def, val_ne]
  | br d a => simp [Mlir.opLine, termChars, MTerm.print, toString, Mlir.opBody, lit_def, val_ne]
  | condBr c t ta f fa => simp [Mlir.opLine, termChars, MTerm.print, toString, Mlir.opBody, lit_def, val_ne]
  | switch v t d cs => simp [Mlir.opLine, termChars, MTerm.print, toString, Mlir.opBody, lit_def, val_ne]
  | unreachable => simp [Mlir.opLine, termChars, MTerm.print, Mlir.opBody, lit_def, val_ne]

theorem caret_append (l : String) (r : List Char) (hl : symOk l = true) (hr : Delim r) :
    caret ('^' :: (l.toList ++ r)) = some (l, r) := by
  simp [caret, lit_def, name_append l r hl hr]

theorem carets_append (ls : List String) (r : List Char) (h : ∀ x ∈ ls, symOk x = true) (fuel : List Char)
    (hf : ls.length ≤ fuel.length) :
    sepList caret ", " "]" fuel (sepChars ", " (fun l => '^' :: l.toList) ls ++ ']' :: r) = some (ls, r) := by
  have := sepList_append caret (fun l : String => '^' :: l.toList) id ", " "]" ']' ',' [] [' '] (by simp) (by simp)
    (by decide) (by decide) ls r fuel hf
    (fun x hx r hr => caret_append x r (h x hx) hr) (fun x _ r => by simp [lit_def]) (by simp [lit_def])
  simpa using this

theorem segments_append (n : Nat) (r : List Char) :
    segments ((if n = 0 then "array<i32>".toList else "array<i32: ".toList ++
      (sepChars ", " (fun _ => ['0']) (List.replicate n ()) ++ ['>'])) ++ r) = some (n, r) := by
  split
  next h => subst h; simp [segments, lit_def]
  next h =>
    have := sepList_append (fun s => (lit "0" s).map ((), ·)) (fun _ : Unit => ['0']) id ", " ">" '>' ',' [] [' ']
      (by simp) (by simp) (by decide) (by decide) (List.replicate n ()) r
      (sepChars ", " (fun _ : Unit => ['0']) (List.replicate n ()) ++ '>' :: r)
      (length_le_of_ne ", " _ _ _ (by simp) (fun _ _ => by simp))
      (fun _ _ r _ => by simp [lit_def]) (fun _ _ r => by simp [lit_def]) (by simp [lit_def])
    have h' : sepList (fun s => (lit "0" s).map ((), ·)) ", " ">"
        (sepChars ", " (fun _ : Unit => ['0']) (List.replicate n ()) ++ '>' :: r)
        (sepChars ", " (fun _ : Unit => ['0']) (List.replicate n ()) ++ '>' :: r) = some (List.replicate n (), r) := by
      simpa using this
    have hne : (List.replicate n ()).isEmpty = false := by
      cases n with
      | zero => exact absurd rfl h
      | succ n => rfl
    unfold segments
    simp only [String.reduceToList, List.cons_append, List.nil_append, List.append_assoc, lit_def, strip_cons_cons,
      Char.reduceEq, ↓reduceIte, strip_nil]
    simp only [lit_def, String.reduceToList] at h'
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [h']
    simp [hne]
    exact h

theorem int_head (v : Int) (r : List Char) (p : String) (c : Char) (cs : List Char) (hp : p.toList = c :: cs)
    (h1 : c ≠ '-') (h2 : c.isDigit = false) : lit p (intChars v ++ r) = none := by
  obtain ⟨d, ds, h, hd⟩ := intChars_head v
  have : c ≠ d := by
    intro e; subst e
    rcases hd with hd | hd
    · exact h1 hd
    · rw [h2] at hd; exact absurd hd (by decide)
  simp [lit_def, hp, h, this]

/-- The text of the case values. -/
def valuesChars (t : MTy) : List Int → List Char
  | [] => "dense<> : tensor<0x".toList ++ (t.print.toList ++ ['>'])
  | [v] => "dense<".toList ++ (intChars v ++ ("> : vector<1x".toList ++ (t.print.toList ++ ['>'])))
  | vs => "dense<[".toList ++ (sepChars ", " intChars vs ++ (']' :: ("> : vector<".toList ++
      (Nat.toDigits 10 vs.length ++ 'x' :: (t.print.toList ++ ['>'])))))

theorem caseValues_append (t : MTy) (vs : List Int) (r : List Char) :
    caseValues (valuesChars t vs ++ r) = some ((vs, t), r) := by
  match vs with
  | [] => simp [valuesChars, caseValues, lit_def, mty_print t _ (delim_gt _)]
  | [v] =>
    have h1 : lit "> : tensor<0x" (intChars v ++ ("> : vector<1x".toList ++ (t.print.toList ++ '>' :: r))) = none :=
      int_head v _ _ '>' _ (by simp; rfl) (by decide) (by decide)
    have h2 : lit "[" (intChars v ++ ("> : vector<1x".toList ++ (t.print.toList ++ '>' :: r))) = none :=
      int_head v _ _ '[' _ (by simp; rfl) (by decide) (by decide)
    have h3 := int_append v ("> : vector<1x".toList ++ (t.print.toList ++ '>' :: r)) (by simp; decide)
    have e : valuesChars t [v] ++ r = "dense<".toList ++ (intChars v ++ ("> : vector<1x".toList ++ (t.print.toList ++ '>' :: r))) := by
      simp [valuesChars]
    unfold caseValues
    rw [e]
    simp only [lit_def "dense<", strip_append, Option.bind_eq_bind, Option.bind_some, h1, h2, h3]
    simp [lit_def, mty_print t _ (delim_gt _)]
  | v :: w :: vs =>
    have hlen := length_le_of_ne ", " intChars (v :: w :: vs)
      (']' :: ("> : vector<".toList ++ (Nat.toDigits 10 (v :: w :: vs).length ++ 'x' :: (t.print.toList ++ '>' :: r))))
      (by simp) (fun x _ => by
        obtain ⟨c, cs, h, _⟩ := intChars_head x
        simp [h])
    have hs := sepList_append int intChars id ", " "]" ']' ',' [] [' '] (by simp) (by simp) (by decide) (by decide)
      (v :: w :: vs) ("> : vector<".toList ++ (Nat.toDigits 10 (v :: w :: vs).length ++ 'x' :: (t.print.toList ++ '>' :: r)))
      _ hlen (fun x _ r hr => int_append x r hr)
      (fun x _ r => int_head x _ _ ']' [] (by simp) (by decide) (by decide))
      (by simp [lit_def])
    have hn := nat_append (v :: w :: vs).length ('x' :: (t.print.toList ++ '>' :: r))
      (by intro c r' h; cases h; decide)
    have e : valuesChars t (v :: w :: vs) ++ r = "dense<[".toList ++ (sepChars ", " intChars (v :: w :: vs) ++ (']' ::
        ("> : vector<".toList ++ (Nat.toDigits 10 (v :: w :: vs).length ++ 'x' :: (t.print.toList ++ '>' :: r))))) := by
      simp [valuesChars]
    have e1 : ("]" : String).toList = [']'] := by simp
    rw [e1] at hs
    simp only [List.cons_append, List.nil_append, List.map_id] at hs
    unfold caseValues
    rw [e]
    simp only [lit_def "dense<", lit_def "> : tensor<0x", lit_def "[", String.reduceToList, List.cons_append,
      List.nil_append, strip_cons_cons, Char.reduceEq, ↓reduceIte, strip_nil, Option.bind_eq_bind, Option.bind_some]
    simp only [String.reduceToList, List.cons_append, List.nil_append] at hs hn
    rw [hs]
    simp only [Option.bind_some, lit_def, String.reduceToList, strip_cons_cons, ↓reduceIte, strip_nil, hn,
      mty_print t _ (delim_gt _)]
    simp

theorem caseOf_signed (t : MTy) (c : Nat × String) (h : c.1 < 2 ^ widthOf t) :
    caseOf t (signedOf (widthOf t) c.1, c.2) = some c := by
  simp [caseOf, signedOf_signedOf, signedOf_toNat _ _ h]

theorem toList_switch_print (v : String) (t : MTy) (d : String) (cases : List (Nat × String)) :
    (MTerm.switch v t d cases).print.toList = "\"llvm.switch\"(".toList ++ '%' :: (v.toList ++ ')' :: ' ' :: '[' ::
      (sepChars ", " (fun l => '^' :: l.toList) (d :: cases.map (·.2)) ++ ']' ::
      (" <{case_operand_segments = ".toList ++
      ((if cases.length = 0 then "array<i32>".toList else "array<i32: ".toList ++
        (sepChars ", " (fun _ => ['0']) (List.replicate cases.length ()) ++ ['>'])) ++
      (", case_values = ".toList ++ (valuesChars t (cases.map fun c => signedOf (widthOf t) c.1) ++
      (", operandSegmentSizes = array<i32: 1, 0, 0>}> : (".toList ++ (t.print.toList ++ ") -> ()".toList)))))))) := by
  have hw : (match t with | .i w => w | .ptr => 64) = widthOf t := by cases t <;> rfl
  have hl : (plist (("^" ++ d) :: cases.map fun (_, l) => "^" ++ l)).toList
      = sepChars ", " (fun l => '^' :: l.toList) (d :: cases.map (·.2)) := by
    have : (("^" ++ d) :: cases.map fun (_, l) => "^" ++ l) = (d :: cases.map (·.2)).map (fun l => "^" ++ l) := by
      simp [List.map_map, Function.comp_def]
    rw [this, plist, toList_intercalate_map]
    congr 1
  have hs : (if cases.isEmpty then "array<i32>" else s!"array<i32: {plist (cases.map fun _ => "0")}>").toList
      = if cases.length = 0 then "array<i32>".toList else "array<i32: ".toList ++
        (sepChars ", " (fun _ => ['0']) (List.replicate cases.length ()) ++ ['>']) := by
    have h0 : (plist (cases.map fun _ => "0")).toList = sepChars ", " (fun _ => ['0']) (List.replicate cases.length ()) := by
      have : (cases.map fun _ => "0") = (List.replicate cases.length ()).map (fun _ => "0") := by
        simp [List.map_const']
      rw [this, plist, toList_intercalate_map]
      simp
    cases cases with
    | nil => simp
    | cons c cs => simp [toString] at h0 ⊢; rw [h0]
  have hi : ∀ l : List Int, (plist (l.map toString)).toList = sepChars ", " intChars l := by
    intro l
    rw [plist, toList_intercalate_map]
    congr 1
    funext x
    exact toList_toString_int x
  simp only [MTerm.print, hw]
  simp only [String.toList_append, toString, id_eq, pv]
  simp only [toString, id_eq] at hs
  rw [hl, hs]
  have hrepr : ∀ v : Int, v.repr.toList = intChars v := fun v => toList_toString_int v
  match cases with
  | [] => simp [valuesChars, toString]
  | [(k, l)] => simp [valuesChars, toString, hrepr] <;> cases t <;> rfl
  | a :: b :: cs =>
    have h1 := hi ((a :: b :: cs).map fun c => signedOf (widthOf t) c.1)
    rw [List.map_map] at h1
    simp only [List.map_cons, Function.comp_def, toString] at h1 ⊢
    cases t <;> simp [widthOf, valuesChars] at h1 ⊢ <;> simp [h1]

theorem vals_append (xs : List String) (r : List Char) (h : ∀ x ∈ xs, symOk x = true) :
    operands (sepChars ", " valChars xs ++ ')' :: r) = some (xs, r) := operands_append xs r h

theorem termBody_print (t : MTerm) (rest : List Char) (h : termNames t = true) (ha : termArgsOk t = true) :
    Mlir.termBody (t.print.toList ++ '\n' :: rest) = some (t, '\n' :: rest) := by
  have dn := delim_nl rest
  cases t with
  | ret v =>
    obtain ⟨v, t⟩ := v
    have e : (MTerm.ret (v, t)).print.toList ++ '\n' :: rest = "\"llvm.return\"(".toList ++ '%' :: (v.toList ++ ')' ::
        ' ' :: ':' :: ' ' :: '(' :: (t.print.toList ++ ')' :: ' ' :: '-' :: '>' :: ' ' :: '(' :: ')' :: '\n' :: rest)) := by
      simp [MTerm.print, pv, toString]
    rw [e]
    simp [Mlir.termBody, retRest, lit_def, val_cons v _ h (delim_paren _), mty_print t _ (delim_paren _)]
  | br d a =>
    simp only [termArgsOk, List.all_eq_true] at ha
    have e : (MTerm.br d a).print.toList ++ '\n' :: rest = "\"llvm.br\"(".toList ++
        (sepChars ", " valChars (a.map (·.1)) ++ ')' :: ' ' :: '[' :: '^' :: (d.toList ++ ']' :: ' ' :: ':' :: ' ' :: '(' ::
        (sepChars ", " tyChars (a.map (·.2)) ++ ')' :: ' ' :: '-' :: '>' :: ' ' :: '(' :: ')' :: '\n' :: rest))) := by
      simp [MTerm.print, toString, toList_ptys, ← toList_argVals]
    have hx := fun r => operands_append (a.map (·.1)) r (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ha y hy)
    rw [e]
    simp [Mlir.termBody, brRest, lit_def, hx, name_append d _ h (delim_brack _), types_append, typed_fst_snd]
  | condBr c t ta f fa =>
    simp only [termNames, Bool.and_eq_true] at h
    obtain ⟨⟨hc, ht⟩, hf⟩ := h
    simp only [termArgsOk, Bool.and_eq_true, List.all_eq_true] at ha
    have h1 : plist (pv c :: (ta ++ fa).map (pv ·.1)) = plist ((c :: (ta ++ fa).map (·.1)).map pv) := by
      simp [List.map_map, Function.comp_def]
    have e : (MTerm.condBr c t ta f fa).print.toList ++ '\n' :: rest = "\"llvm.cond_br\"(".toList ++
        (sepChars ", " valChars (c :: (ta ++ fa).map (·.1)) ++ ')' :: ' ' :: '[' :: '^' :: (t.toList ++ ',' :: ' ' :: '^' ::
        (f.toList ++ ']' :: (" <{operandSegmentSizes = array<i32: 1, ".toList ++ (Nat.toDigits 10 ta.length ++ ',' :: ' ' ::
        (Nat.toDigits 10 fa.length ++ '>' :: ("}> : (".toList ++ (sepChars ", " tyChars (.i 1 :: (ta ++ fa).map (·.2)) ++
        ')' :: ' ' :: '-' :: '>' :: ' ' :: '(' :: ')' :: '\n' :: rest)))))))) := by
      simp only [MTerm.print, h1]
      simp [toString, toList_ptys, ← toList_vals]
    have hx := fun r => operands_append (c :: (ta ++ fa).map (·.1)) r (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rcases List.mem_append.1 hy with hy | hy
      · exact ha.1 y hy
      · exact ha.2 y hy)
    have hn := fun r => nat_append ta.length (',' :: r) (isDigit_false_of_delim (delim_comma r))
    have hm := fun r => nat_append fa.length ('>' :: r) (isDigit_false_of_delim (delim_gt r))
    have htyped := typed_fst_snd (ta ++ fa)
    rw [e]
    simp only [List.map_append] at hx htyped ⊢
    simp [Mlir.termBody, condBrRest, lit_def, hx, name_append t _ ht (delim_comma _), name_append f _ hf (delim_brack _), hn, hm,
      types_append, htyped]
  | switch v t d cases =>
    simp only [termNames, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hv, hd⟩, hcs⟩ := h
    have hls : ∀ x ∈ d :: cases.map (·.2), symOk x = true := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact (hcs c hc).2
    have hzip : ((cases.map fun c => signedOf (widthOf t) c.1).zip (cases.map (·.2))).mapM (caseOf t) = some cases := by
      rw [List.zip_map', List.mapM_map]
      have := mapM_eq_some (caseOf t ∘ fun a : Nat × String => (signedOf (widthOf t) a.1, a.2)) id cases
        (fun c hc => caseOf_signed t c (hcs c hc).1)
      simpa using this
    have hcar := fun r => carets_append (d :: cases.map (·.2)) r hls
    have hlen := fun r => length_le_of_ne ", " (fun l : String => '^' :: l.toList) (d :: cases.map (·.2)) r (by simp)
      (fun _ _ => by simp)
    rw [toList_switch_print]
    simp only [List.append_assoc, List.cons_append, Mlir.termBody,lit_def "\"llvm.return\"(", lit_def "\"llvm.br\"(",
      lit_def "\"llvm.cond_br\"(", lit_def "\"llvm.switch\"(", String.reduceToList, List.nil_append, strip_cons_cons,
      Char.reduceEq, ↓reduceIte, strip_nil]
    simp only [switchRest, val_cons v _ hv (delim_paren _), Option.bind_eq_bind, Option.bind_some, lit_def,
      String.reduceToList, strip_cons_cons, ↓reduceIte, strip_nil]
    rw [hcar _ _ (hlen _)]
    simp only [Option.bind_some, strip_cons_cons, ↓reduceIte, strip_nil]
    have hseg := segments_append cases.length
    simp only [String.reduceToList, List.cons_append, List.nil_append] at hseg
    rw [hseg]
    simp only [Option.bind_some, strip_cons_cons, ↓reduceIte, strip_nil]
    rw [caseValues_append]
    simp only [Option.bind_some, strip_cons_cons, ↓reduceIte, strip_nil, mty_print t _ (delim_paren _)]
    simp [hzip]
  | unreachable => simp [MTerm.print, Mlir.termBody, lit_def]

theorem termLine_print (t : MTerm) (rest : List Char) (h : termNames t = true) (ha : termArgsOk t = true) :
    Mlir.termLine (termChars t ++ rest) = some (t, rest) := by
  have := termBody_print t rest h ha
  simp [Mlir.termLine, termChars, lit_def, this]

/-! ## Blocks, functions, the module -/

/-- `%x: t`. -/
def blockArgChars (a : MArg) : List Char := '%' :: (a.1.toList ++ ':' :: ' ' :: a.2.print.toList)

def blockChars' (b : MBlock) : List Char :=
  ' ' :: ' ' :: '^' :: (b.label.toList ++ '(' :: (sepChars ", " blockArgChars b.args ++ ')' :: ':' :: '\n' ::
    (b.ops.toList.flatMap opChars ++ termChars b.term)))

theorem toList_blockPrint (b : MBlock) : b.print.toList = blockChars' b := by
  have h : (plist (b.args.map fun (v, t) => s!"{pv v}: {t.print}")).toList = sepChars ", " blockArgChars b.args := by
    rw [plist, toList_intercalate_map]
    congr 1
    funext x
    obtain ⟨v, t⟩ := x
    simp [blockArgChars, pv, toString]
  have hops : (b.ops.toList.map (fun o => "    " ++ o.print ++ "\n")).flatMap String.toList = b.ops.toList.flatMap opChars := by
    rw [List.flatMap_map]
    congr 1; funext o; simp [opChars]
  simp only [MBlock.print, String.toList_append, toString, id_eq, toList_join, hops] at h ⊢
  rw [h]
  simp [blockChars', termChars]

theorem block_print (b : MBlock) (rest : List Char) (hl : symOk b.label = true) (ha : ∀ a ∈ b.args, symOk a.1 = true)
    (hops : ∀ o ∈ b.ops.toList, opOk o = true) (ht : termNames b.term = true) (hta : termArgsOk b.term = true) :
    Mlir.block (blockChars' b ++ rest) = some (signedBlock b, rest) := by
  obtain ⟨label, args, ops, term⟩ := b
  simp only at hl ha hops ht hta
  have hargs := sepList_append blockArg blockArgChars id ", " ")" ')' ',' [] [' '] (by simp) (by simp) (by decide)
    (by decide) args (':' :: '\n' :: (ops.toList.flatMap opChars ++ (termChars term ++ rest))) _
    (length_le_of_ne ", " blockArgChars args (')' :: ':' :: '\n' :: (ops.toList.flatMap opChars ++ (termChars term ++ rest)))
      (by simp) (fun _ _ => by simp [blockArgChars]))
    (fun a h r hr => by
      simp [blockArg, blockArgChars, val_cons a.1 _ (ha a h) (delim_colon _), lit_def, mty_print a.2 r hr])
    (fun a _ r => by simp [blockArgChars, lit_def])
    (by simp [lit_def])
  have e1 : (")" : String).toList = [')'] := by simp
  rw [e1] at hargs
  simp only [List.cons_append, List.nil_append, List.map_id] at hargs
  have e : blockChars' ⟨label, args, ops, term⟩ ++ rest = ' ' :: ' ' :: '^' :: (label.toList ++ '(' ::
      (sepChars ", " blockArgChars args ++ ')' :: ':' :: '\n' :: (ops.toList.flatMap opChars ++ (termChars term ++ rest)))) := by
    simp [blockChars']
  have hlen := length_le_flatMap opChars ops.toList (fun _ _ => by simp [opChars])
  have hmany : ∀ n : List Char, ops.toList.length ≤ n.length → many Mlir.opLine n (ops.toList.flatMap opChars ++ (termChars term ++ rest))
      = some (ops.toList.map signedConst, termChars term ++ rest) := by
    intro n hn
    exact many_flatMap_delim Mlir.opLine opChars signedConst _ (fun _ => True) (fun _ _ => trivial) trivial _ n hn
      (fun o ho r _ => opLine_print o r (hops o ho)) (opLine_termChars term rest)
  rw [e]
  unfold Mlir.block
  simp only [lit_def "  ^", String.reduceToList, strip_cons_cons, ↓reduceIte, strip_nil, Option.bind_eq_bind,
    Option.bind_some, name_append label _ hl (delim_open _), lit_def "("]
  rw [hargs]
  simp only [Option.bind_some, lit_def, String.reduceToList, strip_cons_cons, ↓reduceIte, strip_nil]
  rw [hmany _ (by simp only [List.length_append]; omega)]
  simp only [Option.bind_some, termLine_print term rest ht hta, signedBlock, ← Array.toList_map, Array.toArray_toList]
  rfl

def funcChars' (f : MFunc) : List Char :=
  "\"llvm.func\"() <{function_type = !llvm.func<".toList ++ (f.ret.print.toList ++ ' ' :: '(' ::
    (sepChars ", " tyChars f.params ++ ')' :: (">, linkage = #llvm.linkage<external>, sym_name = \"".toList ++
    (f.name.toList ++ '"' :: ("}> ({\n".toList ++ (f.blocks.flatMap blockChars' ++ Mlir.close.toList))))))

theorem toList_funcPrint (f : MFunc) : f.print.toList = funcChars' f := by
  have h : f.blocks.map MBlock.print = f.blocks.map MBlock.print := rfl
  have hb : (f.blocks.map MBlock.print).flatMap String.toList = f.blocks.flatMap blockChars' := by
    rw [List.flatMap_map]
    congr 1; funext b; exact toList_blockPrint b
  simp [MFunc.print, funcType, toString, toList_join, toList_ptys, hb, funcChars', Mlir.close]

theorem func_print (f : MFunc) (rest : List Char) (hf : funcOk f = true) :
    Mlir.func (funcChars' f ++ rest) = some (signedFunc f, rest) := by
  simp only [funcOk, Bool.and_eq_true] at hf
  obtain ⟨hname, hf⟩ := hf
  obtain ⟨name, params, ret, blocks⟩ := f
  simp only at hname hf
  replace hname := globOk_symOk hname
  have hbl : ∀ b ∈ blocks, symOk b.label = true ∧ (∀ a ∈ b.args, symOk a.1 = true) ∧
      (∀ o ∈ b.ops.toList, opOk o = true) ∧ termNames b.term = true ∧ termArgsOk b.term = true := by
    cases blocks with
    | nil => simp
    | cons entry others =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hf
      obtain ⟨_, hblocks⟩ := hf
      have hlab : ∀ b ∈ entry :: others, valOk b.label = true := by
        intro b hb
        have := hblocks b hb
        simp only [blockOk, Bool.and_eq_true] at this
        exact this.1.1.1
      intro b hb
      have := hblocks b hb
      simp only [blockOk, Bool.and_eq_true, List.all_eq_true] at this
      obtain ⟨⟨⟨hl, ha⟩, ho⟩, ht⟩ := this
      refine ⟨valOk_symOk hl, fun a h => valOk_symOk (ha a h), ho, termNames_of_termOk hlab ht, ?_⟩
      cases hterm : b.term with
      | ret v => rw [hterm] at ht; exact valOk_symOk ht
      | br d a =>
        rw [hterm] at ht
        simp only [termOk, edgeOk, Bool.and_eq_true, List.all_eq_true] at ht
        simp only [termArgsOk, List.all_eq_true]
        exact fun x hx => valOk_symOk (ht.2 x hx)
      | condBr c t ta f fa =>
        rw [hterm] at ht
        simp only [termOk, edgeOk, Bool.and_eq_true, List.all_eq_true] at ht
        simp only [termArgsOk, Bool.and_eq_true, List.all_eq_true]
        exact ⟨fun x hx => valOk_symOk (ht.1.1.2.2 x hx), fun x hx => valOk_symOk (ht.1.2.2 x hx)⟩
      | switch v t d cases => rfl
      | unreachable => rfl
  have hlenB := length_le_flatMap blockChars' blocks (fun _ _ => by simp [blockChars'])
  have hstop : Mlir.block (Mlir.close.toList ++ rest) = none := by simp [Mlir.block, Mlir.close, lit_def]
  have hmany : ∀ n : List Char, blocks.length ≤ n.length → many Mlir.block n (blocks.flatMap blockChars' ++ (Mlir.close.toList ++ rest))
      = some (blocks.map signedBlock, Mlir.close.toList ++ rest) := by
    intro n hn
    exact many_flatMap_delim Mlir.block blockChars' signedBlock _ (fun _ => True) (fun _ _ => trivial) trivial _ n hn
      (fun b hb r _ => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hbl b hb
        exact block_print b r h1 h2 h3 h4 h5) hstop
  have e : funcChars' ⟨name, params, ret, blocks⟩ ++ rest = "\"llvm.func\"() <{function_type = !llvm.func<".toList ++
      (ret.print.toList ++ ' ' :: '(' :: (sepChars ", " tyChars params ++ ')' ::
      (">, linkage = #llvm.linkage<external>, sym_name = \"".toList ++ (name.toList ++ '"' :: ("}> ({\n".toList ++
      (blocks.flatMap blockChars' ++ (Mlir.close.toList ++ rest))))))) := by
    simp [funcChars']
  unfold Mlir.func
  rw [e]
  generalize hB : blocks.flatMap blockChars' = B at hmany hlenB
  generalize hC : Mlir.close.toList ++ rest = C at hmany
  have hclose : lit Mlir.close C = some rest := hC ▸ strip_append _ _
  simp only [lit_def "\"llvm.func\"() <{function_type = !llvm.func<", strip_append, Option.bind_eq_bind, Option.bind_some,
    mty_print ret _ (delim_sp _)]
  simp only [lit_def " (", String.reduceToList, strip_cons_cons, ↓reduceIte, strip_nil, Option.bind_some, types_append]
  simp only [lit_def ">, linkage = #llvm.linkage<external>, sym_name = \"", String.reduceToList, List.cons_append,
    List.nil_append, strip_cons_cons, ↓reduceIte, strip_nil, Option.bind_some]
  rw [name_append name _ hname (delim_quote _)]
  simp only [lit_def "\"}> ({\n", String.reduceToList, List.cons_append, List.nil_append, strip_cons_cons, ↓reduceIte,
    strip_nil, Option.bind_some]
  rw [hmany _ (by simp only [List.length_append]; omega)]
  simp only [Option.bind_some, hclose, signedFunc]
  rfl

/-- **The reader takes the MLIR text of a printable module back**, with each constant in the signed range of its type. -/
theorem readMlir_print (m : MModule) (h : printableB m = true) : readMlir m.print = some (signedConsts m) := by
  simp only [printableB, List.all_eq_true] at h
  have hm : m.print.toList = "\"builtin.module\"() ({\n".toList ++ (m.funcs.flatMap funcChars' ++ Mlir.close.toList) := by
    have : (m.funcs.map MFunc.print).flatMap String.toList = m.funcs.flatMap funcChars' := by
      rw [List.flatMap_map]
      congr 1; funext f; exact toList_funcPrint f
    simp [MModule.print, this, Mlir.close]
  have hlen := length_le_flatMap funcChars' m.funcs (fun _ _ => by simp [funcChars'])
  have hstop : Mlir.func Mlir.close.toList = none := by simp [Mlir.func, Mlir.close, lit_def]
  have hmany := many_flatMap Mlir.func funcChars' signedFunc Mlir.close.toList m.funcs
    (m.funcs.flatMap funcChars' ++ Mlir.close.toList) (by simp only [List.length_append]; omega)
    (fun f hf r => func_print f r (h f hf)) hstop
  have hclose : lit Mlir.close Mlir.close.toList = some [] := by
    have := strip_append Mlir.close.toList []
    rwa [List.append_nil] at this
  unfold readMlir
  rw [hm]
  simp only [lit_def "\"builtin.module\"() ({\n", strip_append, Option.bind_eq_bind, Option.bind_some, hmany, hclose,
    List.isEmpty_nil, ↓reduceIte]
  rfl

end Hydropus.Print
