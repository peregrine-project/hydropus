import LBBoundary.Parse.SX

/-!
# The reader of S-expressions: tokenizer and parser

A transcription of Ceres's S-expression reader (`CeresParserInternal.v` of rocq-ceres-bytestring:
`next`, `next'`, `next_str`, `next_comment`, `eof`), on Lean characters instead of bytes, split
into a tokenizer and a parser over the tokens.

* `step`: one character in a tokenizer state (`LSt`), as Ceres's `next`. Outside a string:
  `(`, `)`, `"`, `;` (a comment up to the next line feed), whitespace (space, LF, CR: Ceres's
  `is_whitespace`), and words of atom characters (`isAtomChar`); any other character is an
  error. In a string: `\` starts an escape (`\n`, `\t`, `\r`, `\\`, `\"` as in Ceres; and `\ddd`
  with three decimal digits of a code below 32 or equal to 127, which `ceresEscapeChar` prints and
  Ceres's reader does not accept), `"` ends the string, the characters of code 32 to 126 and above
  127 are taken as they are (Ceres: `is_printable || is_utf_8` on bytes), any other is an error.
* `lexGo`: the tokenizer, by structural recursion on the input.
* `parseTok`, `parseList`: the parser over tokens, with a fuel; `parseSX` gives it twice the
  number of tokens plus two, enough for every input (`parseTok_toks`).

The theorem `parseSX_render`: `parseSX (render x) = .ok x` for every `Good x`.
-/

namespace LBBoundary.Parse

/-- Tokens. -/
inductive Tok where
  | lp
  | rp
  | raw (s : String)
  | str (s : String)
  deriving Inhabited, Repr

/-- Tokenizer states (Ceres's `partial_token`; the escape states split by the digits read). The
accumulators hold the characters read so far, last first. -/
inductive LSt where
  | none
  | raw (acc : List Char)
  | str (acc : List Char)
  | esc (acc : List Char)
  | dec1 (acc : List Char) (d1 : Nat)
  | dec2 (acc : List Char) (d1 d2 : Nat)
  | comment
  deriving Inhabited, Repr

/-- Ceres's `is_whitespace`: space, LF, CR. -/
def isWs (c : Char) : Bool := c = ' ' || c = '\n' || c = '\r'

/-- The characters a string atom contains unescaped (Ceres: `is_printable || is_utf_8`). -/
def strCharOk (c : Char) : Bool := 32 ≤ c.toNat && c.toNat ≠ 127

/-- One character outside a word or a string (Ceres's `next'`). -/
def stepOut (c : Char) (ts : List Tok) : Except String (LSt × List Tok) :=
  if c = '(' then .ok (.none, .lp :: ts)
  else if c = ')' then .ok (.none, .rp :: ts)
  else if c = '"' then .ok (.str [], ts)
  else if c = ';' then .ok (.comment, ts)
  else if isWs c then .ok (.none, ts)
  else .error s!"invalid character {repr c}"

/-- The value of a decimal digit. -/
def digitVal (c : Char) : Nat := c.toNat - 48

/-- One character in a state (Ceres's `next`). -/
def step : LSt → Char → List Tok → Except String (LSt × List Tok)
  | .none, c, ts => if isAtomChar c then .ok (.raw [c], ts) else stepOut c ts
  | .raw acc, c, ts =>
    if isAtomChar c then .ok (.raw (c :: acc), ts)
    else stepOut c (.raw (String.ofList acc.reverse) :: ts)
  | .str acc, c, ts =>
    if c = '\\' then .ok (.esc acc, ts)
    else if c = '"' then .ok (.none, .str (String.ofList acc.reverse) :: ts)
    else if strCharOk c then .ok (.str (c :: acc), ts)
    else .error s!"invalid character {repr c} in a string"
  | .esc acc, c, ts =>
    if c = 'n' then .ok (.str ('\n' :: acc), ts)
    else if c = 't' then .ok (.str ('\t' :: acc), ts)
    else if c = 'r' then .ok (.str ('\r' :: acc), ts)
    else if c = '\\' then .ok (.str ('\\' :: acc), ts)
    else if c = '"' then .ok (.str ('"' :: acc), ts)
    else if c.isDigit then .ok (.dec1 acc (digitVal c), ts)
    else .error s!"unknown escape {repr c}"
  | .dec1 acc d1, c, ts =>
    if c.isDigit then .ok (.dec2 acc d1 (digitVal c), ts) else .error "bad \\ddd escape"
  | .dec2 acc d1 d2, c, ts =>
    let n := 100 * d1 + 10 * d2 + digitVal c
    if c.isDigit && (n < 32 || n == 127) then .ok (.str (Char.ofNat n :: acc), ts)
    else .error "bad \\ddd escape"
  | .comment, c, ts => if c = '\n' then .ok (.none, ts) else .ok (.comment, ts)

/-- End of input (Ceres's `eof`): the tokens, first first. -/
def finish : LSt → List Tok → Except String (List Tok)
  | .none, ts => .ok ts.reverse
  | .comment, ts => .ok ts.reverse
  | .raw acc, ts => .ok (Tok.raw (String.ofList acc.reverse) :: ts).reverse
  | _, _ => .error "unterminated string"

/-- The tokenizer from a state, with the tokens read so far (last first). -/
def lexGo : LSt → List Char → List Tok → Except String (List Tok)
  | st, [], ts => finish st ts
  | st, c :: cs, ts =>
    match step st c ts with
    | .ok (st', ts') => lexGo st' cs ts'
    | .error e => .error e

/-- The tokens of a text. -/
def lex (s : String) : Except String (List Tok) := lexGo .none s.toList []

mutual
/-- One S-expression from the tokens, with the tokens after it. -/
def parseTok : Nat → List Tok → Except String (SX × List Tok)
  | 0, _ => .error "out of fuel"
  | _ + 1, [] => .error "unexpected end of input"
  | _ + 1, .rp :: _ => .error "unexpected )"
  | _ + 1, .raw s :: ts => .ok (.raw s, ts)
  | _ + 1, .str s :: ts => .ok (.str s, ts)
  | n + 1, .lp :: ts => parseList n ts []

/-- The elements of a list up to its `)`, with the elements read so far (last first). -/
def parseList : Nat → List Tok → List SX → Except String (SX × List Tok)
  | 0, _, _ => .error "out of fuel"
  | _ + 1, [], _ => .error "unmatched ("
  | _ + 1, .rp :: ts, acc => .ok (.list acc.reverse, ts)
  | n + 1, t :: ts, acc =>
    match parseTok n (t :: ts) with
    | .ok (x, ts') => parseList n ts' (x :: acc)
    | .error e => .error e
end

/-- Read one S-expression from a text, with nothing but whitespace and comments after it. -/
def parseSX (s : String) : Except String SX := do
  let ts ← lex s
  match parseTok (2 * ts.length + 2) ts with
  | .ok (x, []) => .ok x
  | .ok (_, _ :: _) => .error "trailing input after the S-expression"
  | .error e => .error e

/-! ## The tokens of a rendered S-expression -/

mutual
/-- The tokens of an S-expression. -/
def toks : SX → List Tok
  | .raw s => [.raw s]
  | .str s => [.str s]
  | .list l => .lp :: toksL l ++ [.rp]

/-- The tokens of a list of S-expressions. -/
def toksL : List SX → List Tok
  | [] => []
  | x :: xs => toks x ++ toksL xs
end

/-- A text that may follow a bare word: empty, or starting with a character that ends it. -/
def Delim : List Char → Prop
  | [] => True
  | c :: _ => isAtomChar c = false

theorem lexGo_cons (st : LSt) (c : Char) (cs : List Char) (ts : List Tok) :
    lexGo st (c :: cs) ts =
      match step st c ts with
      | .ok (st', ts') => lexGo st' cs ts'
      | .error e => .error e := rfl

theorem lexGo_step {st st' : LSt} {c : Char} {cs : List Char} {ts ts' : List Tok}
    (h : step st c ts = .ok (st', ts')) : lexGo st (c :: cs) ts = lexGo st' cs ts' := by
  rw [lexGo_cons, h]

theorem lexGo_raw_word (acc cs r : List Char) (ts : List Tok)
    (hcs : ∀ c ∈ cs, isAtomChar c = true) :
    lexGo (.raw acc) (cs ++ r) ts = lexGo (.raw (cs.reverse ++ acc)) r ts := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    have hc : isAtomChar c = true := hcs c (by simp)
    rw [List.cons_append, lexGo_step (st' := .raw (c :: acc)) (ts' := ts) (by simp [step, hc]),
      ih _ (fun d hd => hcs d (by simp [hd]))]
    simp

theorem lexGo_raw_end (acc r : List Char) (ts : List Tok) (hr : Delim r) :
    lexGo (.raw acc) r ts = lexGo .none r (.raw (String.ofList acc.reverse) :: ts) := by
  match r, hr with
  | [], _ => rfl
  | c :: r', (hc : isAtomChar c = false) =>
    simp only [lexGo_cons, step, hc]
    rfl

theorem digit_lt (k : Nat) (h : k < 10) : (Nat.digitChar k).isDigit = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
    omega
  rcases this with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem toList_toString_digit (k : Nat) (h : k < 10) :
    (toString k).toList = [Nat.digitChar k] := by
  rw [Nat.toString_eq_repr, Nat.toList_repr, Nat.toDigits_of_lt_base h]

theorem digitVal_digitChar (k : Nat) (h : k < 10) : digitVal (Nat.digitChar k) = k := by
  have := Nat.toNat_digitChar_sub_48_of_lt_ten h
  simpa [digitVal] using this

/-- One escaped character in a string. -/
theorem lexGo_esc (c : Char) (acc r : List Char) (ts : List Tok) :
    lexGo (.str acc) ((ceresEscapeChar c).toList ++ r) ts = lexGo (.str (c :: acc)) r ts := by
  unfold ceresEscapeChar
  by_cases h1 : c = '\t'
  · subst h1; rfl
  by_cases h2 : c = '\n'
  · subst h2; rfl
  by_cases h3 : c = '\r'
  · subst h3; rfl
  by_cases h4 : c = '"'
  · subst h4; rfl
  by_cases h5 : c = '\\'
  · subst h5; rfl
  simp only [h1, h2, h3, h4, h5, ite_false]
  by_cases h6 : (c.toNat < 32 || c.toNat = 127) = true
  · simp only [h6, ite_true]
    have hc : c.toNat < 128 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h6; omega
    have ha : c.toNat / 100 < 10 := by omega
    have hb : c.toNat / 10 % 10 < 10 := by omega
    have hd : c.toNat % 10 < 10 := by omega
    have hl : (("\\" : String) ++ toString (c.toNat / 100) ++ toString (c.toNat / 10 % 10) ++
        toString (c.toNat % 10)).toList ++ r =
        '\\' :: Nat.digitChar (c.toNat / 100) :: Nat.digitChar (c.toNat / 10 % 10) ::
          Nat.digitChar (c.toNat % 10) :: r := by
      simp only [String.toList_append, toList_toString_digit _ ha, toList_toString_digit _ hb,
        toList_toString_digit _ hd]
      rfl
    have e : (100 * (c.toNat / 100) + 10 * (c.toNat / 10 % 10) + c.toNat % 10) = c.toNat := by
      omega
    have h7 : (decide (c.toNat < 32) || c.toNat == 127) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h6
      rcases h6 with h | h
      · simp [h]
      · simp [h]
    rw [hl,
      lexGo_step (st' := .esc acc) (ts' := ts) (by simp [step]),
      lexGo_step (st' := .dec1 acc (c.toNat / 100)) (ts' := ts)
        (by simp [step, digit_lt _ ha, digitVal_digitChar _ ha]),
      lexGo_step (st' := .dec2 acc (c.toNat / 100) (c.toNat / 10 % 10)) (ts' := ts)
        (by simp [step, digit_lt _ hb, digitVal_digitChar _ hb]),
      lexGo_step (st' := .str (c :: acc)) (ts' := ts)]
    simp only [step, digit_lt _ hd, digitVal_digitChar _ hd, e, Bool.true_and, h7, ite_true,
      Char.ofNat_toNat]
  · simp only [h6, Bool.false_eq_true, ite_false]
    have hok : strCharOk c = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h6
      simp only [strCharOk, Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hl : (c.toString).toList ++ r = c :: r := by simp [Char.toString]
    rw [hl]
    apply lexGo_step
    simp [step, h4, h5, hok]

theorem lexGo_escL (cs acc r : List Char) (ts : List Tok) :
    lexGo (.str acc) (escL cs ++ r) ts = lexGo (.str (cs.reverse ++ acc)) r ts := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [escL, List.flatMap_cons, List.append_assoc] at ih ⊢
    rw [lexGo_esc, ih]
    simp

theorem isAtomChar_lp : isAtomChar '(' = false := by decide
theorem isAtomChar_rp : isAtomChar ')' = false := by decide
theorem isAtomChar_sp : isAtomChar ' ' = false := by decide
theorem isAtomChar_qu : isAtomChar '"' = false := by decide

mutual
/-- The tokenizer reads the tokens of a good S-expression from its text, when what follows the
text ends a bare word. -/
theorem lexGo_renderL (x : SX) (hx : Good x) (r : List Char) (hr : Delim r) (ts : List Tok) :
    lexGo .none (renderL x ++ r) ts = lexGo .none r ((toks x).reverse ++ ts) := by
  match x, hx with
  | .raw s, hx =>
    obtain ⟨hne, hall⟩ := hx
    simp only [renderL, toks]
    match h : s.toList, hne with
    | c :: cs, _ =>
      rw [h] at hall
      have hc : isAtomChar c = true := hall c (by simp)
      rw [List.cons_append, lexGo_step (st' := .raw [c]) (ts' := ts) (by simp [step, hc]),
        lexGo_raw_word _ _ _ _ (fun d hd => hall d (by simp [hd])), lexGo_raw_end _ _ _ hr]
      have : String.ofList (cs.reverse ++ [c]).reverse = s := by
        simp [← h]
      rw [this]
      rfl
  | .str s, _ =>
    simp only [renderL, toks, List.cons_append, List.append_assoc]
    rw [lexGo_step (st' := .str []) (ts' := ts) (by simp [step, stepOut, isAtomChar_qu]),
      lexGo_escL, List.nil_append,
      lexGo_step (st' := .none) (ts' := .str s :: ts) (by simp [step])]
    simp
  | .list [], _ =>
    simp only [renderL, toks, toksL, List.cons_append]
    rw [lexGo_step (st' := .none) (ts' := .lp :: ts) (by simp [step, stepOut, isAtomChar_lp]),
      List.nil_append,
      lexGo_step (st' := .none) (ts' := .rp :: .lp :: ts) (by simp [step, stepOut, isAtomChar_rp])]
    simp
  | .list (y :: ys), hx =>
    obtain ⟨hy, hys⟩ := hx
    simp only [renderL, toks, toksL, List.cons_append, List.append_assoc]
    rw [lexGo_step (st' := .none) (ts' := .lp :: ts) (by simp [step, stepOut, isAtomChar_lp]),
      lexGo_renderL y hy _ (by
        cases ys <;> simp [renderTail, Delim, isAtomChar_rp, isAtomChar_sp]),
      lexGo_renderTail ys hys r hr]
    simp

/-- The same for the tail ` x₁ … xₙ)` of a list. -/
theorem lexGo_renderTail (l : List SX) (hl : GoodL l) (r : List Char) (hr : Delim r)
    (ts : List Tok) :
    lexGo .none (renderTail l ++ r) ts = lexGo .none r ((toksL l ++ [Tok.rp]).reverse ++ ts) := by
  match l, hl with
  | [], _ =>
    simp only [renderTail, toksL, List.singleton_append]
    rw [lexGo_step (st' := .none) (ts' := .rp :: ts) (by simp [step, stepOut, isAtomChar_rp])]
    rfl
  | y :: ys, hl =>
    obtain ⟨hy, hys⟩ := hl
    simp only [renderTail, toksL, List.cons_append, List.append_assoc]
    rw [lexGo_step (st' := .none) (ts' := ts)
        (by simp [step, stepOut, isAtomChar_sp, isWs]),
      lexGo_renderL y hy _ (by
        cases ys <;> simp [renderTail, Delim, isAtomChar_rp, isAtomChar_sp]),
      lexGo_renderTail ys hys r hr]
    simp
end

theorem lex_render (x : SX) (hx : Good x) : lex (render x) = .ok (toks x) := by
  have := lexGo_renderL x hx [] trivial []
  simp only [List.append_nil] at this
  rw [lex, toList_render, this]
  simp [lexGo, finish]

/-! ## The parser on the tokens of an S-expression -/

theorem toks_length_pos (x : SX) : 0 < (toks x).length := by
  cases x <;> simp [toks]

theorem toks_head (x : SX) : ∃ t ts, toks x = t :: ts ∧ t ≠ .rp := by
  cases x with
  | raw s => exact ⟨_, _, rfl, by simp⟩
  | str s => exact ⟨_, _, rfl, by simp⟩
  | list l => exact ⟨_, _, rfl, by simp⟩

mutual
theorem parseTok_toks (x : SX) (n : Nat) (hn : 2 * (toks x).length ≤ n) (r : List Tok) :
    parseTok n (toks x ++ r) = .ok (x, r) := by
  match x with
  | .raw s =>
    match n, hn with
    | m + 1, _ => rfl
  | .str s =>
    match n, hn with
    | m + 1, _ => rfl
  | .list l =>
    match n, hn with
    | m + 1, hn =>
      simp only [toks, List.cons_append, List.append_assoc]
      simp only [parseTok]
      have := parseList_toksL l m (by simp [toks] at hn; omega) r []
      simpa using this

theorem parseList_toksL (l : List SX) (n : Nat) (hn : 2 * (toksL l).length + 1 ≤ n)
    (r : List Tok) (acc : List SX) :
    parseList n (toksL l ++ .rp :: r) acc = .ok (.list (acc.reverse ++ l), r) := by
  match l with
  | [] =>
    match n, hn with
    | m + 1, _ => simp [toksL, parseList]
  | y :: ys =>
    match n, hn with
    | m + 1, hn =>
      obtain ⟨t, ts, ht, hrp⟩ := toks_head y
      have hy := parseTok_toks y m (by simp [toksL] at hn; omega) (toksL ys ++ .rp :: r)
      have hys := parseList_toksL ys m
        (by have := toks_length_pos y; simp [toksL] at hn; omega) r (y :: acc)
      simp only [toksL, List.append_assoc]
      rw [ht] at hy ⊢
      simp only [List.cons_append] at hy ⊢
      cases t with
      | rp => exact absurd rfl hrp
      | lp => simp only [parseList, hy, hys]; simp
      | raw s => simp only [parseList, hy, hys]; simp
      | str s => simp only [parseList, hy, hys]; simp
end

/-- **The reader inverts the renderer** on good S-expressions. -/
theorem parseSX_render (x : SX) (hx : Good x) : parseSX (render x) = .ok x := by
  have h := parseTok_toks x (2 * (toks x).length + 2) (by omega) []
  simp only [List.append_nil] at h
  simp only [parseSX, lex_render x hx, bind, Except.bind, h]

end LBBoundary.Parse
