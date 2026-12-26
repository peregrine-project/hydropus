import Hydropus.Print.LlvmProof

/-!
# The round trip of `llvmText`

`readLlvm_llvmText`: for a module with `printableB`, the reader gives the module of the text, which is `m` with each
constant in the signed range of its type (`signedConsts`).
-/

namespace Hydropus.Print

open PureVeir.Compiler

/-! ## The text of a block -/

/-- `[ %x, %p ]`. -/
def incChars (i : String × String) : List Char :=
  '[' :: ' ' :: '%' :: (i.1.toList ++ ',' :: ' ' :: '%' :: (i.2.toList ++ [' ', ']']))

def phiText (p : Phi) : List Char :=
  ' ' :: ' ' :: '%' :: (p.1.toList ++ ' ' :: '=' :: ' ' :: 'p' :: 'h' :: 'i' :: ' ' ::
    (p.2.1.ll.toList ++ ' ' :: (sepChars ", " incChars p.2.2 ++ ['\n'])))

def opText (o : MOp) : List Char := (rawOf o).flatMap rawText

/-- `t N, label %l`. -/
def caseChars (t : MTy) (c : Nat × String) : List Char :=
  t.ll.toList ++ ' ' :: (intChars (signedOf (widthOf t) c.1) ++
    ',' :: ' ' :: 'l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' :: c.2.toList)

def termText (t : MTerm) : List Char := ' ' :: ' ' :: (t.ll.toList ++ ['\n'])

/-- The terminator without the arguments of its edges. -/
def stripArgs : MTerm → MTerm
  | .br d _ => .br d []
  | .condBr c t _ f _ => .condBr c t [] f []
  | t => t

def blockText (l : String) (phis : List Phi) (ops : List MOp) (t : MTerm) : List Char :=
  l.toList ++ ':' :: '\n' :: (phis.flatMap phiText ++ (ops.flatMap opText ++ termText t))

/-! ## Stopping: a line of one kind is not a line of another -/

theorem strip_eq_some {p s r : List Char} (h : strip p s = some r) : s = p ++ r := by
  induction p generalizing s with
  | nil => simpa using h
  | cons c p ih =>
    cases s with
    | nil => simp at h
    | cons d s =>
      simp only [strip_cons_cons] at h
      split at h
      · subst_vars; simp [ih h]
      · simp at h

/-- A `phi` line is not a line of an operation. -/
theorem opLine_of_phiLine {s : List Char} {x} (h : phiLine s = some x) : opLine s = none := by
  unfold phiLine at h
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, ⟨v, s2⟩, h2, s3, h3, _⟩ := h
  have h2' := h2
  unfold val at h2'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2'
  obtain ⟨s4, h4, _⟩ := h2'
  have e1 : s1 = '%' :: s4 := by
    have := strip_eq_some h4
    simpa using this
  have e2 : s2 = ' ' :: '=' :: ' ' :: 'p' :: 'h' :: 'i' :: ' ' :: s3 := by
    have := strip_eq_some h3
    simpa using this
  have hn : name ('p' :: 'h' :: 'i' :: ' ' :: s3) = some ("phi", ' ' :: s3) :=
    name_append "phi" (' ' :: s3) (by decide) (delim_sp _)
  have hb : opBody s1 = none := by
    rw [e1] at h2 ⊢
    simp [opBody, lit_def, h2, e2, hn, defRest, binops, casts]
  unfold opLine
  simp [h1, hb]

theorem opLine_phiText (p : Phi) (rest : List Char) (hp : symOk p.1 = true) : opLine (phiText p ++ rest) = none := by
  have h1 : Delim (' ' :: '=' :: ' ' :: 'p' :: 'h' :: 'i' :: ' ' ::
      (p.2.1.ll.toList ++ ' ' :: (sepChars ", " incChars p.2.2 ++ '\n' :: rest))) := delim_sp _
  have hn : ∀ r, name ('p' :: 'h' :: 'i' :: ' ' :: r) = some ("phi", ' ' :: r) :=
    fun r => name_append "phi" (' ' :: r) (by decide) (delim_sp _)
  simp [opLine, phiText, opBody, lit_def, val_cons p.1 _ hp h1, hn, defRest, binops, casts]

theorem opLine_termText (t : MTerm) (rest : List Char) : opLine (termText t ++ rest) = none := by
  cases t with
  | ret v =>
    obtain ⟨v, t⟩ := v
    simp [opLine, termText, MTerm.ll, toString, opBody, lit_def, val_ne]
  | br d a => simp [opLine, termText, MTerm.ll, toString, opBody, lit_def, val_ne]
  | condBr c t ta f fa => simp [opLine, termText, MTerm.ll, toString, opBody, lit_def, val_ne]
  | switch v t d cs => simp [opLine, termText, MTerm.ll, toString, opBody, lit_def, val_ne]
  | unreachable => simp [opLine, termText, MTerm.ll, opBody, lit_def, val_ne]

theorem phiLine_termText (t : MTerm) (rest : List Char) : phiLine (termText t ++ rest) = none := by
  cases t with
  | ret v =>
    obtain ⟨v, t⟩ := v
    simp [phiLine, termText, MTerm.ll, toString, lit_def, val_ne]
  | br d a => simp [phiLine, termText, MTerm.ll, toString, lit_def, val_ne]
  | condBr c t ta f fa => simp [phiLine, termText, MTerm.ll, toString, lit_def, val_ne]
  | switch v t d cs => simp [phiLine, termText, MTerm.ll, toString, lit_def, val_ne]
  | unreachable => simp [phiLine, termText, MTerm.ll, lit_def, val_ne]

/-! ## `phi` lines -/

theorem incoming_append (i : String × String) (r : List Char) (h1 : symOk i.1 = true) (h2 : symOk i.2 = true) :
    incoming (incChars i ++ r) = some (i, r) := by
  simp [incoming, incChars, lit_def, val_cons i.1 _ h1 (delim_comma _), val_cons i.2 _ h2 (delim_sp _)]

def phiOk (p : Phi) : Bool := symOk p.1 && p.2.2.all fun i => symOk i.1 && symOk i.2

theorem phiLine_phiText (p : Phi) (rest : List Char) (hp : phiOk p = true) :
    phiLine (phiText p ++ rest) = some (p, rest) := by
  obtain ⟨v, t, ins⟩ := p
  simp only [phiOk, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨hv, hi⟩ := hp
  have h1 : Delim (' ' :: '=' :: ' ' :: 'p' :: 'h' :: 'i' :: ' ' ::
      (t.ll.toList ++ ' ' :: (sepChars ", " incChars ins ++ '\n' :: rest))) := delim_sp _
  have hlen := length_le_sepChars ", " incChars ins (by simp) (fun i _ => by simp [incChars])
  have h := sepList_append incoming incChars id ", " "\n" '\n' ',' [] [' '] (by simp) (by simp) (by decide) (by decide)
    ins rest (sepChars ", " incChars ins ++ '\n' :: rest) (by simp only [List.length_append]; omega)
    (fun i h r _ => incoming_append i r (hi i h).1 (hi i h).2)
    (fun i _ r => by simp [incChars, lit_def])
    (by simp [lit_def])
  have h' : sepList incoming ", " "\n" (sepChars ", " incChars ins ++ '\n' :: rest)
      (sepChars ", " incChars ins ++ '\n' :: rest) = some (ins, rest) := by simpa using h
  simp [phiLine, phiText, lit_def, val_cons v _ hv h1, ty_ll t _ (delim_sp _), h']

/-! ## Terminators -/

theorem signedOf_emod (w : Nat) (v : Int) : signedOf w v % 2 ^ w = v % 2 ^ w := by
  unfold signedOf
  simp only []
  split
  · rw [Int.sub_emod_right, Int.emod_emod]
  · rw [Int.emod_emod]

theorem signedOf_signedOf (w : Nat) (v : Int) : signedOf w (signedOf w v) = signedOf w v := by
  have h := signedOf_emod w v
  unfold signedOf at h ⊢
  simp only [] at h ⊢
  rw [h]

theorem signedOf_toNat (w k : Nat) (h : k < 2 ^ w) : (signedOf w k % 2 ^ w).toNat = k := by
  rw [signedOf_emod]
  have : (k : Int) % 2 ^ w = k := by
    apply Int.emod_eq_of_lt (by omega)
    exact_mod_cast h
  simp [this]

theorem caseItem_append (t : MTy) (c : Nat × String) (r : List Char) (hk : c.1 < 2 ^ widthOf t)
    (hl : symOk c.2 = true) (hr : Delim r) : caseItem t (caseChars t c ++ r) = some (c, r) := by
  obtain ⟨k, l⟩ := c
  simp only at hk hl
  simp [caseItem, caseChars, lit_def, ty_ll t _ (delim_sp _), int_append _ _ (delim_comma _), val_cons l r hl hr,
    signedOf_signedOf, signedOf_toNat _ _ hk]

/-- What the reader needs of a terminator. -/
def termNames : MTerm → Bool
  | .ret v => symOk v.1
  | .br d _ => symOk d
  | .condBr c t _ f _ => symOk c && symOk t && symOk f
  | .switch v t d cases => symOk v && symOk d && cases.all fun (k, l) => decide (k < 2 ^ widthOf t) && symOk l
  | .unreachable => true

theorem toList_switch (v : String) (t : MTy) (d : String) (cases : List (Nat × String)) :
    (MTerm.switch v t d cases).ll.toList = 's' :: 'w' :: 'i' :: 't' :: 'c' :: 'h' :: ' ' :: (t.ll.toList ++ ' ' :: '%' ::
      (v.toList ++ ',' :: ' ' :: 'l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' :: (d.toList ++ ' ' :: '[' :: ' ' ::
        (sepChars " " (caseChars t) cases ++ [' ', ']'])))) := by
  have h : (" ".intercalate (cases.map fun (k, l) => s!"{t.ll} {signedOf (widthOf t) k}, label {llv l}")).toList
      = sepChars " " (caseChars t) cases := by
    rw [toList_intercalate_map]
    congr 1
    funext c
    obtain ⟨k, l⟩ := c
    simp [caseChars, llv, ← toList_toString_int]
    simp [toString]
  have e : ∀ w, w = widthOf t → (" ".intercalate (cases.map fun (k, l) => s!"{t.ll} {signedOf w k}, label {llv l}")).toList
      = sepChars " " (caseChars t) cases := fun w hw => hw ▸ h
  have e' := e (match t with | .i w => w | .ptr => 64) (by cases t <;> rfl)
  simp only [MTerm.ll, String.toList_append]
  simp [toString, llv] at e' ⊢
  exact e'

theorem termBody_termText (t : MTerm) (rest : List Char) (h : termNames t = true) :
    termBody (t.ll.toList ++ '\n' :: rest) = some (stripArgs t, '\n' :: rest) := by
  have dn := delim_nl rest
  cases t with
  | ret v =>
    have e : (MTerm.ret v).ll.toList ++ '\n' :: rest = 'r' :: 'e' :: 't' :: ' ' :: (argChars v ++ '\n' :: rest) := by
      obtain ⟨v, t⟩ := v
      simp [MTerm.ll, argChars, llv, toString]
    rw [e]
    simp [termBody, lit_def, arg_append v _ h dn, stripArgs]
  | br d a =>
    have e : (MTerm.br d a).ll.toList ++ '\n' :: rest
        = 'b' :: 'r' :: ' ' :: 'l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' :: (d.toList ++ '\n' :: rest) := by
      simp [MTerm.ll, llv, toString]
    rw [e]
    simp [termBody, lit_def, val_cons d _ h dn, stripArgs]
  | condBr c t ta f fa =>
    simp only [termNames, Bool.and_eq_true] at h
    obtain ⟨⟨hc, ht⟩, hf⟩ := h
    have e : (MTerm.condBr c t ta f fa).ll.toList ++ '\n' :: rest = 'b' :: 'r' :: ' ' :: 'i' :: '1' :: ' ' :: '%' ::
        (c.toList ++ ',' :: ' ' :: 'l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' ::
          (t.toList ++ ',' :: ' ' :: 'l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' :: (f.toList ++ '\n' :: rest))) := by
      simp [MTerm.ll, llv, toString]
    rw [e]
    simp [termBody, lit_def, val_cons c _ hc (delim_comma _), val_cons t _ ht (delim_comma _), val_cons f _ hf dn,
      stripArgs]
  | switch v t d cases =>
    simp only [termNames, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hv, hd⟩, hcs⟩ := h
    have hlen := length_le_sepChars " " (caseChars t) cases (by simp) (fun c _ => by
      obtain ⟨x, y, hx, _⟩ := ty_ll_head t
      simp [caseChars, hx])
    have hs := sepList_append (caseItem t) (caseChars t) id " " " ]" ' ' ' ' [']'] [] (by simp) (by simp) (by decide)
      (by decide) cases ('\n' :: rest) (sepChars " " (caseChars t) cases ++ ' ' :: ']' :: '\n' :: rest)
      (by simp only [List.length_append]; omega)
      (fun c h r hr => caseItem_append t c r (hcs c h).1 (hcs c h).2 hr)
      (fun c _ r => by
        obtain ⟨x, y, hx, hx'⟩ := ty_ll_head t
        rcases hx' with rfl | rfl <;> simp [caseChars, hx, lit_def])
      (by
        have : caseItem t (']' :: '\n' :: rest) = none := by simp [caseItem, ty, lit_def]
        simp [lit_def, this])
    have hs' : sepList (caseItem t) " " " ]" (sepChars " " (caseChars t) cases ++ ' ' :: ']' :: '\n' :: rest)
        (sepChars " " (caseChars t) cases ++ ' ' :: ']' :: '\n' :: rest) = some (cases, '\n' :: rest) := by
      simpa using hs
    rw [toList_switch]
    simp [termBody, lit_def, ty_ll t _ (delim_sp _), val_cons v _ hv (delim_comma _), val_cons d _ hd (delim_sp _),
      hs', stripArgs]
  | unreachable => simp [MTerm.ll, termBody, lit_def, stripArgs]

theorem termLine_termText (t : MTerm) (rest : List Char) (h : termNames t = true) :
    termLine (termText t ++ rest) = some (stripArgs t, rest) := by
  have := termBody_termText t rest h
  simp [termLine, termText, lit_def, this]

/-! ## Operations -/

theorem llOp_of_ne {o : MOp} (h : ∀ r t a b, o ≠ .binop r "intr.umulh" t a b) : rawOf o = [.op o] ∧ llOp o = llLine o := by
  cases o with
  | binop r op t a b =>
    by_cases e : op = "intr.umulh"
    · subst e; exact absurd rfl (h r t a b)
    · constructor
      · unfold rawOf; split
        · rename_i heq; cases heq; exact absurd rfl e
        · rfl
      · unfold llOp; split
        · rename_i heq; cases heq; exact absurd rfl e
        · rfl
  | _ => exact ⟨rfl, rfl⟩

theorem umulh_or (o : MOp) : (∃ r t a b, o = .binop r "intr.umulh" t a b) ∨ (∀ r t a b, o ≠ .binop r "intr.umulh" t a b) := by
  by_cases h : ∃ r t a b, o = .binop r "intr.umulh" t a b
  · exact Or.inl h
  · exact Or.inr fun r t a b e => h ⟨r, t, a, b, e⟩

/-- The text of an operation as the printer writes it. -/
theorem toList_llOp (o : MOp) : ' ' :: ' ' :: ((llOp o).toList ++ ['\n']) = opText o := by
  rcases umulh_or o with ⟨r, t, a, b, rfl⟩ | h
  · cases t <;>
      simp [llOp, opText, rawOf, widthOf, rawText, llLine, MOp.ll, MTy.ll, llv, toString, String.toList_intercalate, List.intercalate]
  · obtain ⟨h1, h2⟩ := llOp_of_ne h
    simp [opText, h1, h2, rawText]

theorem valOk_append (r s : String) (h : valOk r = true) (hs : s.toList.all isNameChar = true) : valOk (r ++ s) = true := by
  simp only [valOk, symOk, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  cases e : r.toList with
  | nil => simp [e] at h1
  | cons c cs =>
    rw [e] at h2 h3
    refine ⟨⟨by simp [e], ?_⟩, by simpa [e] using h3⟩
    rw [String.toList_append, e, List.all_append, h2, hs]; rfl

theorem rawOf_ok (o : MOp) (h : opOk o = true) : ∀ l ∈ rawOf o, rawOk l = true := by
  rcases umulh_or o with ⟨r, t, a, b, rfl⟩ | hn
  · simp only [opOk, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨hr, ha⟩, hb⟩, _⟩ := h
    have h1 := valOk_append r ".h.a" hr (by decide)
    have h2 := valOk_append r ".h.b" hr (by decide)
    have h3 := valOk_append r ".h.p" hr (by decide)
    have h4 := valOk_append r ".h.s" hr (by decide)
    intro l hl
    simp [rawOf] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl <;>
      simp [rawOk, opOk, casts, binops, *]
  · intro l hl
    rw [(llOp_of_ne hn).1] at hl
    simp at hl; subst hl
    simp only [rawOk, h, Bool.true_and]
    cases o with
    | binop r op t a b =>
      simp only [bne_iff_ne, ne_eq]
      intro e; subst e; exact hn r t a b rfl
    | _ => rfl

/-! ### The five lines of `intr.umulh` -/

/-- The first of the lines of an operation is not a shift by a constant, and neither are the second and third. -/
theorem shr_index (ops : List MOp) (k : Nat) (r : String) (t : MTy) (a : String) (n : Nat)
    (h : ((ops.flatMap rawOf).map signedRaw)[k]? = some (.shr r t a n)) : 3 ≤ k := by
  induction ops generalizing k with
  | nil => simp at h
  | cons o ops ih =>
    rcases umulh_or o with ⟨r', t', a', b', rfl⟩ | hn
    · match k with
      | 0 | 1 | 2 => simp [rawOf, signedRaw] at h
      | k + 3 => omega
    · rw [List.flatMap_cons, (llOp_of_ne hn).1] at h
      match k with
      | 0 => simp [signedRaw] at h
      | k + 1 => have := ih k (by simpa using h); omega

theorem unfold_op (o : MOp) (ls : List Raw) (h : ∀ r t a n, ls[2]? ≠ some (.shr r t a n)) :
    unfold (.op o :: ls) = (unfold ls).map (o :: ·) := by
  rw [unfold.eq_def]
  split
  next heq => cases heq
  next heq => cases heq; exact absurd rfl (h _ _ _ _)
  next heq => cases heq; rfl
  next heq => cases heq

theorem unfold_rawOf (ops : List MOp) (h : ∀ o ∈ ops, opOk o = true) :
    unfold ((ops.flatMap rawOf).map signedRaw) = some (ops.map signedConst) := by
  induction ops with
  | nil => simp [unfold]
  | cons o ops ih =>
    have ih := ih (fun o ho => h o (by simp [ho]))
    rcases umulh_or o with ⟨r, t, a, b, rfl⟩ | hn
    · have hop := h _ (List.mem_cons_self ..)
      simp only [opOk, Bool.and_eq_true, Bool.or_eq_true] at hop
      obtain ⟨_, hop⟩ := hop
      have ht : isInt t = true := by
        rcases hop with hop | hop
        · simp [binops] at hop
        · exact hop.2
      cases t with
      | ptr => simp [isInt] at ht
      | i w =>
        simp only [List.flatMap_cons, List.map_append, rawOf, List.map_cons, List.map_nil, signedRaw, signedConst,
          widthOf, List.cons_append, List.nil_append]
        rw [unfold]
        simp [ih]
    · rw [List.flatMap_cons, (llOp_of_ne hn).1]
      simp only [List.cons_append, List.nil_append, List.map_cons, signedRaw]
      rw [unfold_op, ih]
      · rfl
      · intro r t a n e
        have := shr_index ops 2 r t a n e
        omega

/-! ## A block -/

theorem length_le_flatMap {α : Type} (f : α → List Char) (l : List α) (h : ∀ x ∈ l, f x ≠ []) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih (fun y hy => h y (by simp [hy]))
    have : 0 < (f x).length := List.length_pos_iff.2 (h x (by simp))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem rawText_ne_nil (l : Raw) : rawText l ≠ [] := by cases l <;> simp [rawText]

theorem block_append (l : String) (phis : List Phi) (ops : List MOp) (t : MTerm) (rest : List Char) (hl : symOk l = true)
    (hphi : ∀ p ∈ phis, phiOk p = true) (hops : ∀ o ∈ ops, opOk o = true) (ht : termNames t = true) :
    block (blockText l phis ops t ++ rest)
      = some ({ label := l, phis, ops := ops.map signedConst, term := stripArgs t }, rest) := by
  have e1 : blockText l phis ops t ++ rest
      = l.toList ++ ':' :: '\n' :: (phis.flatMap phiText ++ ((ops.flatMap rawOf).flatMap rawText ++ (termText t ++ rest))) := by
    have : ops.flatMap opText = (ops.flatMap rawOf).flatMap rawText := by
      simp [List.flatMap_assoc, opText, funext_iff]
      rfl
    simp [blockText, this]
  have hraw : ∀ x ∈ ops.flatMap rawOf, rawOk x = true := by
    intro x hx
    obtain ⟨o, ho, hx⟩ := List.mem_flatMap.1 hx
    exact rawOf_ok o (hops o ho) x hx
  have hstopPhi : phiLine ((ops.flatMap rawOf).flatMap rawText ++ (termText t ++ rest)) = none := by
    cases h : ops.flatMap rawOf with
    | nil => simpa using phiLine_termText t rest
    | cons x xs =>
      have hx := opLine_rawText x (xs.flatMap rawText ++ (termText t ++ rest)) (hraw x (by simp [h]))
      simp only [List.flatMap_cons, List.append_assoc]
      cases hp : phiLine (rawText x ++ (xs.flatMap rawText ++ (termText t ++ rest))) with
      | none => rfl
      | some y => rw [opLine_of_phiLine hp] at hx; exact absurd hx (by simp)
  have hmany1 : ∀ n : List Char, phis.length ≤ n.length → many phiLine n
      (phis.flatMap phiText ++ ((ops.flatMap rawOf).flatMap rawText ++ (termText t ++ rest)))
        = some (phis, (ops.flatMap rawOf).flatMap rawText ++ (termText t ++ rest)) := by
    intro n hn
    have := many_flatMap phiLine phiText id _ phis n hn (fun p hp r => phiLine_phiText p r (hphi p hp)) hstopPhi
    simpa using this
  have hmany2 : ∀ n : List Char, (ops.flatMap rawOf).length ≤ n.length → many opLine n ((ops.flatMap rawOf).flatMap rawText ++ (termText t ++ rest))
      = some ((ops.flatMap rawOf).map signedRaw, termText t ++ rest) := by
    intro n hn
    exact many_flatMap_delim opLine rawText signedRaw _ (fun _ => True) (fun _ _ => trivial) trivial _ n hn
      (fun x hx r _ => opLine_rawText x r (hraw x hx)) (opLine_termText t rest)
  have hc : Delim (':' :: '\n' :: (phis.flatMap phiText ++ ((ops.flatMap rawOf).flatMap rawText ++ (termText t ++ rest)))) := by
    simp; decide
  have len1 := length_le_flatMap phiText phis (fun p _ => by simp [phiText])
  have len2 := length_le_flatMap rawText (ops.flatMap rawOf) (fun x _ => rawText_ne_nil x)
  rw [e1]
  unfold block
  simp only [name_append l _ hl hc, Option.bind_eq_bind, Option.bind_some, lit_def, String.reduceToList, strip_cons_cons,
    ↓reduceIte, strip_nil]
  rw [hmany1 _ (by simp only [List.length_append]; omega)]
  simp only [Option.bind_some]
  rw [hmany2 _ (by simp only [List.length_append]; omega)]
  simp only [Option.bind_some, termLine_termText t rest ht, unfold_rawOf ops hops]
  rfl

end Hydropus.Print
