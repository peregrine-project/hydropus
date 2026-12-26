import LBBoundary.Parse.Lex
import LBBoundary.Parse.Read

/-!
# The verified reader of λ□ programs

* `print p`: the printer's text of a program (`Serialize.to_sexpr`, `sexpr.toString`; the text
  `#erase` writes to a file).
* `parse s`: `parseSX` (`LBBoundary/Parse/Lex.lean`), then `programOf`
  (`LBBoundary/Parse/Read.lean`).
* `printProgram? p`: the printer, refusing a program with a free variable (`programNoFV`), the
  case without a λ□ form (the printer's `unreachable!`).

Theorems: `print_eq_render` (the printer is `render ∘ programSX`), `good_programSX` (its
S-expressions are good), `parse_print` (`parse (print p) = .ok p` for every program without free
variables), `print_injective`, `parse_printProgram?`.
-/

namespace LBBoundary.Parse

/-- The printer's text of a program. -/
def print (p : Program) : String := (Serialize.to_sexpr p).toString

/-- The reader: tokenizer, parser, decoder. -/
def parse (s : String) : Except String Program := parseSX s >>= programOf

/-- The printer, refusing a program with a free variable. -/
def printProgram? (p : Program) : Except String String :=
  if programNoFV p then .ok (print p) else .error "the program has a free variable"

theorem print_eq_render (p : Program) : print p = render (programSX p) := by
  rw [print, render, toSexpr_programSX]

/-! ## The S-expressions of programs are good -/

theorem good_kw (s : String) (h : (s.toList.all isAtomChar && !s.toList.isEmpty) = true) :
    Good (.raw s) := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  exact ⟨h.2, h.1⟩

theorem isAtomChar_of_isDigit (c : Char) (h : c.isDigit = true) : isAtomChar c = true := by
  simp [isAtomChar, Char.isAlphanum, h]

theorem good_digits (n : Nat) : Nat.toDigits 10 n ≠ [] ∧
    ∀ c ∈ Nat.toDigits 10 n, isAtomChar c = true :=
  ⟨Nat.toDigits_ne_nil, fun c hc =>
    isAtomChar_of_isDigit c (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)⟩

theorem good_natSX (n : Nat) : Good (natSX n) := by
  simp only [natSX, Good, Nat.toList_repr]
  exact good_digits n

theorem good_intRepr (i : Int) : Good (.raw (intRepr i)) := by
  simp only [Good, intRepr]
  split
  · simp only [String.toList_append, Nat.toList_repr]
    refine ⟨by simp, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with h | h
    · have : c = '-' := by simpa using h
      subst this; decide
    · exact (good_digits _).2 c h
  · simp only [Nat.toList_repr]
    exact good_digits _

theorem goodL_map {α} (f : α → SX) (l : List α) (h : ∀ a ∈ l, Good (f a)) : GoodL (l.map f) := by
  induction l with
  | nil => trivial
  | cons a as ih => exact ⟨h a (by simp), ih (fun b hb => h b (by simp [hb]))⟩

theorem good_binderSX (b : BinderName) : Good (binderSX b) := by
  cases b with
  | named s => exact ⟨good_kw _ (by decide), trivial, trivial⟩
  | anon => exact good_kw _ (by decide)

theorem good_modpathSX (m : ModPath) : Good (modpathSX m) := by
  induction m with
  | MPfile dp => exact ⟨good_kw _ (by decide), goodL_map _ _ (fun _ _ => trivial), trivial⟩
  | MPdot mp id ih => exact ⟨good_kw _ (by decide), ih, trivial, trivial⟩

theorem good_kernameSX (k : Kername) : Good (kernameSX k) :=
  ⟨good_modpathSX _, trivial, trivial⟩

theorem good_indSX (i : InductiveId) : Good (indSX i) :=
  ⟨good_kw _ (by decide), good_kernameSX _, good_natSX _, trivial⟩

theorem good_projSX (p : ProjectionInfo) : Good (projSX p) :=
  ⟨good_kw _ (by decide), good_indSX _, good_natSX _, good_natSX _, trivial⟩

theorem good_primSX (p : PrimVal) : Good (primSX p) := by
  obtain ⟨t, i⟩ := p
  cases t
  exact ⟨good_kw _ (by decide), good_intRepr _, trivial⟩

mutual
theorem good_termSX (t : LBTerm) (h : noFV t = true) : Good (termSX t) := by
  match t, h with
  | .box, _ => exact good_kw _ (by decide)
  | .bvar n, _ => exact ⟨good_kw _ (by decide), good_natSX _, trivial⟩
  | .lambda na b, h =>
    simp only [noFV] at h
    exact ⟨good_kw _ (by decide), good_binderSX _, good_termSX b h, trivial⟩
  | .letIn na b b', h =>
    simp only [noFV, Bool.and_eq_true] at h
    exact ⟨good_kw _ (by decide), good_binderSX _, good_termSX b h.1, good_termSX b' h.2, trivial⟩
  | .app u v, h =>
    simp only [noFV, Bool.and_eq_true] at h
    exact ⟨good_kw _ (by decide), good_termSX u h.1, good_termSX v h.2, trivial⟩
  | .const k, _ => exact ⟨good_kw _ (by decide), good_kernameSX _, trivial⟩
  | .construct ind n args, h =>
    simp only [noFV] at h
    exact ⟨good_kw _ (by decide), good_indSX _, good_natSX _, good_termsSX args h, trivial⟩
  | .case (ind, n) c brs, h =>
    simp only [noFV, Bool.and_eq_true] at h
    exact ⟨good_kw _ (by decide), ⟨good_indSX _, good_natSX _, trivial⟩, good_termSX c h.1,
      good_brsSX brs h.2, trivial⟩
  | .proj p c, h =>
    simp only [noFV] at h
    exact ⟨good_kw _ (by decide), good_projSX _, good_termSX c h, trivial⟩
  | .fix ds i, h =>
    simp only [noFV] at h
    exact ⟨good_kw _ (by decide), good_defsSX ds h, good_natSX _, trivial⟩
  | .prim p, _ => exact ⟨good_kw _ (by decide), good_primSX _, trivial⟩

theorem good_termsSX (ts : List LBTerm) (h : noFVL ts = true) : GoodL (termsSX ts) := by
  match ts, h with
  | [], _ => trivial
  | t :: ts, h =>
    simp only [noFVL, Bool.and_eq_true] at h
    exact ⟨good_termSX t h.1, good_termsSX ts h.2⟩

theorem good_brsSX (bs : List (List BinderName × LBTerm)) (h : noFVB bs = true) :
    GoodL (brsSX bs) := by
  match bs, h with
  | [], _ => trivial
  | (names, b) :: bs, h =>
    simp only [noFVB, Bool.and_eq_true] at h
    exact ⟨⟨goodL_map _ _ (fun a _ => good_binderSX a), good_termSX b h.1, trivial⟩,
      good_brsSX bs h.2⟩

theorem good_defsSX (ds : List (@FixDef LBTerm)) (h : noFVD ds = true) : GoodL (defsSX ds) := by
  match ds, h with
  | [], _ => trivial
  | ⟨na, b, r⟩ :: ds, h =>
    simp only [noFVD, Bool.and_eq_true] at h
    exact ⟨⟨good_kw _ (by decide), good_binderSX _, good_termSX b h.1, good_natSX _, trivial⟩,
      good_defsSX ds h.2⟩
end

theorem good_optionSX {α} (f : α → SX) (o : Option α) (h : ∀ a, o = some a → Good (f a)) :
    Good (optionSX f o) := by
  cases o with
  | none => exact good_kw _ (by decide)
  | some a => exact ⟨good_kw _ (by decide), h a rfl, trivial⟩

theorem good_oibSX (b : OneInductiveBody) : Good (oibSX b) := by
  obtain ⟨n, p, k, cs, ps⟩ := b
  refine ⟨good_kw _ (by decide), trivial, ?_, ?_,
    goodL_map _ _ (fun c _ => ⟨good_kw _ (by decide), trivial, good_natSX _, trivial⟩),
    goodL_map _ _ (fun c _ => ⟨good_kw _ (by decide), trivial, trivial⟩), trivial⟩
  · cases p <;> exact good_kw _ (by decide)
  · cases k <;> exact good_kw _ (by decide)

theorem good_mibSX (m : MutualInductiveBody) : Good (mibSX m) := by
  obtain ⟨r, n, bs⟩ := m
  refine ⟨good_kw _ (by decide), ?_, good_natSX _, goodL_map _ _ (fun b _ => good_oibSX b), trivial⟩
  cases r <;> exact good_kw _ (by decide)

theorem good_declSX (d : GlobalDecl) (h : declNoFV d = true) : Good (declSX d) := by
  match d, h with
  | .constantDecl ⟨b⟩, h =>
    simp only [declNoFV] at h
    exact ⟨good_kw _ (by decide), ⟨good_kw _ (by decide),
      good_optionSX _ _ (fun a ha => by subst ha; exact good_termSX a h), trivial⟩, trivial⟩
  | .inductiveDecl m, _ => exact ⟨good_kw _ (by decide), good_mibSX m, trivial⟩

theorem good_programSX (p : Program) (h : programNoFV p = true) : Good (programSX p) := by
  match p, h with
  | .untyped env t, h =>
    simp only [programNoFV, Bool.and_eq_true] at h
    exact ⟨good_kw _ (by decide),
      goodL_map _ _ (fun e he => ⟨good_kernameSX _, good_declSX _ (envNoFVar_mem h.1 e he), trivial⟩),
      good_optionSX _ _ (fun a ha => by subst ha; exact good_termSX a h.2), trivial⟩

/-! ## The round trip -/

/-- **`parse ∘ print = id`** on every program without free variables. -/
theorem parse_print (p : Program) (h : programNoFV p = true) : parse (print p) = .ok p := by
  rw [parse, print_eq_render, parseSX_render _ (good_programSX p h)]
  exact programOf_programSX p h

/-- **The printer is injective** on the programs without free variables. -/
theorem print_injective {p q : Program} (hp : programNoFV p = true) (hq : programNoFV q = true)
    (h : print p = print q) : p = q := by
  have e : (Except.ok p : Except String Program) = .ok q := by
    rw [← parse_print p hp, ← parse_print q hq, h]
  cases e
  rfl

/-- Whatever `printProgram?` prints, `parse` reads back as the program. -/
theorem parse_printProgram? {p : Program} {s : String} (h : printProgram? p = .ok s) :
    parse s = .ok p := by
  unfold printProgram? at h
  split at h
  · rename_i hp
    cases h
    exact parse_print p hp
  · cases h

/-- `printProgram?` refuses exactly the programs with a free variable. -/
theorem printProgram?_isOk (p : Program) :
    (∃ s, printProgram? p = .ok s) ↔ programNoFV p = true := by
  unfold printProgram?
  split
  · rename_i hp
    exact Iff.intro (fun _ => hp) (fun _ => ⟨_, rfl⟩)
  · rename_i hp
    refine Iff.intro (fun hs => ?_) (fun h => absurd h hp)
    obtain ⟨_, h⟩ := hs
    cases h

/-! ## Programs Peregrine's reader accepts -/

/-- The characters Ceres's reader takes in a string atom as the Lean printer writes them
(Peregrine's `str_char_ok`, `CeresParserComplete.v`): TAB, LF, CR (printed `\t`, `\n`, `\r`) and
the codes 32 to 126 and above 127. The others (codes below 32 but 9, 10, 13, and 127) are printed
as `\ddd`, which `parseSX` reads and Ceres's reader rejects. -/
def ceresStrChar (c : Char) : Bool := c = '\t' || c = '\n' || c = '\r' || strCharOk c

mutual
/-- Every string atom consists of `ceresStrChar` characters (Peregrine's `strings_ok`). -/
def strsOk : SX → Bool
  | .raw _ => true
  | .str s => s.toList.all ceresStrChar
  | .list l => strsOkL l

/-- `strsOk` of every element. -/
def strsOkL : List SX → Bool
  | [] => true
  | x :: xs => strsOk x && strsOkL xs
end

/-- The printer, refusing a program with a free variable or with a string that Peregrine's
reader cannot read back (`strsOk`). -/
def printPeregrine? (p : Program) : Except String String :=
  if programNoFV p && strsOk (programSX p) then .ok (print p)
  else .error "the program has a free variable or a string with a character printed as \\ddd"

/-- Whatever `printPeregrine?` prints, `parse` reads back as the program. -/
theorem parse_printPeregrine? {p : Program} {s : String} (h : printPeregrine? p = .ok s) :
    parse s = .ok p := by
  unfold printPeregrine? at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true] at hp
    cases h
    exact parse_print p hp.1
  · cases h

end LBBoundary.Parse
