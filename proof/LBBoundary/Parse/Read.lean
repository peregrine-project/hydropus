import LBBoundary.Parse.Decode

/-!
# Reading a λ□ program from its S-expression

`programOf : SX → Except String Program`, by structural recursion, one rule per rule of
`programSX` (and so of the printer). The theorem `programOf_programSX`: for every program without
free variables, `programOf (programSX p) = .ok p`.

Numbers: `natOf` reads a nonempty word of decimal digits (leading zeros allowed, as Ceres's
`NilZero.int_of_string`); `intOf` reads an optional `-` and such a word, and accepts the values in
`[-2^62, 2^62)` (Ceres's `SemiIntegral_sint`), mapped to `BitVec 63` by `BitVec.ofInt`
(Rocq's `Uint63.of_Z`).
-/

namespace LBBoundary.Parse

/-! ## Atoms -/

/-- A nonempty word of decimal digits. -/
def digitsOf (cs : List Char) : Except String Nat :=
  if !cs.isEmpty && cs.all Char.isDigit then .ok (Nat.ofDigitChars 10 cs 0)
  else .error s!"expected a number, got {String.ofList cs}"

def natOf : SX → Except String Nat
  | .raw s => digitsOf s.toList
  | _ => .error "expected a number"

/-- A signed decimal in the range of Ceres's `SemiIntegral_sint`, as a `BitVec 63`. -/
def intOf : SX → Except String (BitVec 63)
  | .raw s =>
    let z : Except String Int := match s.toList with
      | '-' :: ds => (fun n : Nat => -(n : Int)) <$> digitsOf ds
      | ds => (fun n : Nat => (n : Int)) <$> digitsOf ds
    match z with
    | .ok z =>
      if -2 ^ 62 ≤ z ∧ z < 2 ^ 62 then .ok (BitVec.ofInt 63 z)
      else .error "primitive integer out of range"
    | .error e => .error e
  | _ => .error "expected a primitive integer"

def strOf : SX → Except String String
  | .str s => .ok s
  | _ => .error "expected a string"

def boolOf : SX → Except String Bool
  | .raw "true" => .ok true
  | .raw "false" => .ok false
  | _ => .error "expected a boolean"

def listOf {α} (f : SX → Except String α) : SX → Except String (List α)
  | .list l => l.mapM f
  | _ => .error "expected a list"

def optionOf {α} (f : SX → Except String α) : SX → Except String (Option α)
  | .raw "None" => .ok none
  | .list [.raw "Some", x] => some <$> f x
  | _ => .error "expected an option"

def binderOf : SX → Except String BinderName
  | .raw "nAnon" => .ok .anon
  | .list [.raw "nNamed", .str s] => .ok (.named s)
  | _ => .error "expected a binder name"

def modpathOf : SX → Except String ModPath
  | .list [.raw "MPfile", dp] => .MPfile <$> listOf strOf dp
  | .list [.raw "MPdot", mp, .str id] => do return .MPdot (← modpathOf mp) id
  | _ => .error "expected a modpath"

def kernameOf : SX → Except String Kername
  | .list [mp, .str id] => do return ⟨← modpathOf mp, id⟩
  | _ => .error "expected a kername"

def indOf : SX → Except String InductiveId
  | .list [.raw "inductive", kn, n] => do return ⟨← kernameOf kn, ← natOf n⟩
  | _ => .error "expected an inductive"

def projOf : SX → Except String ProjectionInfo
  | .list [.raw "projection", i, np, k] => do return ⟨← indOf i, ← natOf np, ← natOf k⟩
  | _ => .error "expected a projection"

def primOf : SX → Except String PrimVal
  | .list [.raw "primInt", i] => do return ⟨.primInt, ← intOf i⟩
  | _ => .error "expected a primitive value"

/-! ## Terms -/

mutual
def termOf : SX → Except String LBTerm
  | .raw "tBox" => .ok .box
  | .list [.raw "tRel", n] => .bvar <$> natOf n
  | .list [.raw "tLambda", na, b] => do return .lambda (← binderOf na) (← termOf b)
  | .list [.raw "tLetIn", na, b, b'] => do return .letIn (← binderOf na) (← termOf b) (← termOf b')
  | .list [.raw "tApp", u, v] => do return .app (← termOf u) (← termOf v)
  | .list [.raw "tConst", kn] => .const <$> kernameOf kn
  | .list [.raw "tConstruct", ind, n, .list args] => do
    return .construct (← indOf ind) (← natOf n) (← termsOf args)
  | .list [.raw "tCase", .list [ind, n], c, .list brs] => do
    return .case (← indOf ind, ← natOf n) (← termOf c) (← brsOf brs)
  | .list [.raw "tProj", p, c] => do return .proj (← projOf p) (← termOf c)
  | .list [.raw "tFix", .list ds, i] => do return .fix (← defsOf ds) (← natOf i)
  | .list [.raw "tPrim", p] => .prim <$> primOf p
  | _ => .error "expected a term"

def termsOf : List SX → Except String (List LBTerm)
  | [] => .ok []
  | t :: ts => do return (← termOf t) :: (← termsOf ts)

def brsOf : List SX → Except String (List (List BinderName × LBTerm))
  | [] => .ok []
  | .list [ns, b] :: bs => do return (← listOf binderOf ns, ← termOf b) :: (← brsOf bs)
  | _ :: _ => .error "expected a branch"

def defsOf : List SX → Except String (List (@FixDef LBTerm))
  | [] => .ok []
  | .list [.raw "def", na, b, r] :: ds => do
    return { name := ← binderOf na, body := ← termOf b, principalArgIdx := ← natOf r } :: (← defsOf ds)
  | _ :: _ => .error "expected a fixpoint definition"
end

/-! ## Declarations and programs -/

def ctorOf : SX → Except String ConstructorBody
  | .list [.raw "constructor_body", .str n, k] => do return ⟨n, ← natOf k⟩
  | _ => .error "expected a constructor_body"

def projBodyOf : SX → Except String ProjectionBody
  | .list [.raw "projection_body", .str n] => .ok ⟨n⟩
  | _ => .error "expected a projection_body"

def kelimOf : SX → Except String AllowedEliminations
  | .raw "IntoSProp" => .ok .IntoSProp
  | .raw "IntoPropSProp" => .ok .IntoPropSProp
  | .raw "IntoSetPropSProp" => .ok .IntoSetPropSProp
  | .raw "IntoAny" => .ok .IntoAny
  | _ => .error "expected an elimination kind"

def oibOf : SX → Except String OneInductiveBody
  | .list [.raw "one_inductive_body", .str n, p, k, cs, ps] => do
    return ⟨n, ← boolOf p, ← kelimOf k, ← listOf ctorOf cs, ← listOf projBodyOf ps⟩
  | _ => .error "expected a one_inductive_body"

def recKindOf : SX → Except String RecursivityKind
  | .raw "Finite" => .ok .finite
  | .raw "CoFinite" => .ok .cofinite
  | .raw "BiFinite" => .ok .bifinite
  | _ => .error "expected a recursivity kind"

def mibOf : SX → Except String MutualInductiveBody
  | .list [.raw "mutual_inductive_body", r, n, bs] => do
    return ⟨← recKindOf r, ← natOf n, ← listOf oibOf bs⟩
  | _ => .error "expected a mutual_inductive_body"

def declOf : SX → Except String GlobalDecl
  | .list [.raw "ConstantDecl", .list [.raw "constant_body", b]] => do
    return .constantDecl ⟨← optionOf termOf b⟩
  | .list [.raw "InductiveDecl", m] => .inductiveDecl <$> mibOf m
  | _ => .error "expected a global declaration"

def entryOf : SX → Except String (Kername × GlobalDecl)
  | .list [kn, d] => do return (← kernameOf kn, ← declOf d)
  | _ => .error "expected an environment entry"

/-- Read a program from its S-expression. -/
def programOf : SX → Except String Program
  | .list [.raw "Untyped", env, t] => do return .untyped (← listOf entryOf env) (← optionOf termOf t)
  | _ => .error "expected (Untyped …)"

/-! ## Reading inverts `programSX` -/

theorem digitsOf_toDigits (n : Nat) : digitsOf (Nat.toDigits 10 n) = .ok n := by
  have h1 : (Nat.toDigits 10 n).isEmpty = false := by
    cases h : Nat.toDigits 10 n with
    | nil => exact absurd h Nat.toDigits_ne_nil
    | cons _ _ => rfl
  have h2 : (Nat.toDigits 10 n).all Char.isDigit = true := by
    rw [List.all_eq_true]
    intro c hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp [digitsOf, h1, h2, Nat.ofDigitChars_ten_toDigits]

theorem natOf_natSX (n : Nat) : natOf (natSX n) = .ok n := by
  simp only [natOf, natSX, Nat.toList_repr, digitsOf_toDigits]

theorem intOf_intRepr (b : BitVec 63) : intOf (.raw (intRepr b.toInt)) = .ok b := by
  have hlo := BitVec.le_toInt b
  have hhi := @BitVec.toInt_lt 63 b
  simp only [Nat.add_one_sub_one] at hlo hhi
  have hz : (match (intRepr b.toInt).toList with
      | '-' :: ds => (fun n : Nat => -(n : Int)) <$> digitsOf ds
      | ds => (fun n : Nat => (n : Int)) <$> digitsOf ds) = (.ok b.toInt : Except String Int) := by
    unfold intRepr
    by_cases hneg : b.toInt < 0
    · simp only [hneg, ite_true, String.toList_append, Nat.toList_repr]
      show (fun n : Nat => -(n : Int)) <$> digitsOf (Nat.toDigits 10 b.toInt.natAbs) = _
      rw [digitsOf_toDigits]
      show Except.ok (-(b.toInt.natAbs : Int)) = _
      congr 1
      omega
    · simp only [hneg, ite_false, Nat.toList_repr]
      have hd : ∀ c ∈ Nat.toDigits 10 b.toInt.natAbs, c.isDigit = true :=
        fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
      match h : Nat.toDigits 10 b.toInt.natAbs, hd with
      | [], _ => exact absurd h Nat.toDigits_ne_nil
      | c :: cs, hd =>
        have hc : c ≠ '-' := by
          intro e; have := hd c (by simp); subst e; exact absurd this (by decide)
        have : (match c :: cs with
            | '-' :: ds => (fun n : Nat => -(n : Int)) <$> digitsOf ds
            | ds => (fun n : Nat => (n : Int)) <$> digitsOf ds) =
            (fun n : Nat => (n : Int)) <$> digitsOf (c :: cs) := by
          split
          · rename_i ds heq
            simp only [List.cons.injEq] at heq
            exact absurd heq.1 hc
          · rfl
        rw [this, ← h, digitsOf_toDigits]
        show Except.ok ((b.toInt.natAbs : Nat) : Int) = _
        congr 1
        omega
  simp only [intOf]
  rw [hz]
  have hr : -2 ^ 62 ≤ b.toInt ∧ b.toInt < 2 ^ 62 := ⟨hlo, hhi⟩
  simp only [hr, and_self, ite_true, BitVec.ofInt_toInt]

theorem listOf_map {α β} (f : SX → Except String α) (g : β → SX) (l : List β) (k : β → α)
    (h : ∀ b ∈ l, f (g b) = .ok (k b)) : listOf f (.list (l.map g)) = .ok (l.map k) := by
  simp only [listOf]
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.mapM_cons, h b (by simp)]
    rw [ih (fun b hb => h b (by simp [hb]))]
    rfl

theorem listOf_map_id {α} (f : SX → Except String α) (g : α → SX) (l : List α)
    (h : ∀ a ∈ l, f (g a) = .ok a) : listOf f (.list (l.map g)) = .ok l := by
  have := listOf_map f g l id h
  simpa using this

theorem binderOf_binderSX (b : BinderName) : binderOf (binderSX b) = .ok b := by
  cases b <;> rfl

theorem modpathOf_modpathSX (m : ModPath) : modpathOf (modpathSX m) = .ok m := by
  induction m with
  | MPfile dp =>
    simp only [modpathSX, modpathOf]
    rw [listOf_map_id strOf SX.str dp (fun _ _ => rfl)]
    rfl
  | MPdot mp id ih =>
    simp only [modpathSX, modpathOf, ih]
    rfl

theorem kernameOf_kernameSX (k : Kername) : kernameOf (kernameSX k) = .ok k := by
  simp only [kernameSX, kernameOf, modpathOf_modpathSX]; rfl

theorem indOf_indSX (i : InductiveId) : indOf (indSX i) = .ok i := by
  simp only [indSX, indOf, kernameOf_kernameSX, natOf_natSX]; rfl

theorem projOf_projSX (p : ProjectionInfo) : projOf (projSX p) = .ok p := by
  simp only [projSX, projOf, indOf_indSX, natOf_natSX]; rfl

theorem primOf_primSX (p : PrimVal) : primOf (primSX p) = .ok p := by
  obtain ⟨t, i⟩ := p
  cases t
  simp only [primSX, primOf]
  rw [intOf_intRepr]
  rfl

mutual
theorem termOf_termSX (t : LBTerm) (h : noFV t = true) : termOf (termSX t) = .ok t := by
  match t, h with
  | .box, _ => rfl
  | .bvar n, _ => simp only [termSX, termOf, natOf_natSX]; rfl
  | .lambda na b, h =>
    simp only [noFV] at h
    simp only [termSX, termOf, binderOf_binderSX, termOf_termSX b h]; rfl
  | .letIn na b b', h =>
    simp only [noFV, Bool.and_eq_true] at h
    simp only [termSX, termOf, binderOf_binderSX, termOf_termSX b h.1, termOf_termSX b' h.2]; rfl
  | .app u v, h =>
    simp only [noFV, Bool.and_eq_true] at h
    simp only [termSX, termOf, termOf_termSX u h.1, termOf_termSX v h.2]; rfl
  | .const k, _ => simp only [termSX, termOf, kernameOf_kernameSX]; rfl
  | .construct ind n args, h =>
    simp only [noFV] at h
    simp only [termSX, termOf, indOf_indSX, natOf_natSX, termsOf_termsSX args h]; rfl
  | .case (ind, n) c brs, h =>
    simp only [noFV, Bool.and_eq_true] at h
    simp only [termSX, termOf, indOf_indSX, natOf_natSX, termOf_termSX c h.1,
      brsOf_brsSX brs h.2]; rfl
  | .proj p c, h =>
    simp only [noFV] at h
    simp only [termSX, termOf, projOf_projSX, termOf_termSX c h]; rfl
  | .fix ds i, h =>
    simp only [noFV] at h
    simp only [termSX, termOf, natOf_natSX, defsOf_defsSX ds h]; rfl
  | .prim p, _ => simp only [termSX, termOf, primOf_primSX]; rfl

theorem termsOf_termsSX (ts : List LBTerm) (h : noFVL ts = true) :
    termsOf (termsSX ts) = .ok ts := by
  match ts, h with
  | [], _ => rfl
  | t :: ts, h =>
    simp only [noFVL, Bool.and_eq_true] at h
    simp only [termsSX, termsOf, termOf_termSX t h.1, termsOf_termsSX ts h.2]; rfl

theorem brsOf_brsSX (bs : List (List BinderName × LBTerm)) (h : noFVB bs = true) :
    brsOf (brsSX bs) = .ok bs := by
  match bs, h with
  | [], _ => rfl
  | (names, b) :: bs, h =>
    simp only [noFVB, Bool.and_eq_true] at h
    simp only [brsSX, brsOf, termOf_termSX b h.1, brsOf_brsSX bs h.2,
      listOf_map_id binderOf binderSX names (fun a _ => binderOf_binderSX a)]; rfl

theorem defsOf_defsSX (ds : List (@FixDef LBTerm)) (h : noFVD ds = true) :
    defsOf (defsSX ds) = .ok ds := by
  match ds, h with
  | [], _ => rfl
  | ⟨na, b, r⟩ :: ds, h =>
    simp only [noFVD, Bool.and_eq_true] at h
    simp only [defsSX, defsOf, binderOf_binderSX, termOf_termSX b h.1, natOf_natSX,
      defsOf_defsSX ds h.2]; rfl
end

theorem optionOf_optionSX {α} (f : SX → Except String α) (g : α → SX) (o : Option α)
    (h : ∀ a, o = some a → f (g a) = .ok a) : optionOf f (optionSX g o) = .ok o := by
  cases o with
  | none => rfl
  | some a => simp only [optionSX, optionOf, h a rfl]; rfl

theorem oibOf_oibSX (b : OneInductiveBody) : oibOf (oibSX b) = .ok b := by
  obtain ⟨n, p, k, cs, ps⟩ := b
  simp only [oibSX, oibOf]
  rw [listOf_map_id ctorOf ctorSX cs (fun c _ => by simp only [ctorSX, ctorOf, natOf_natSX]; rfl),
    listOf_map_id projBodyOf projBodySX ps (fun c _ => rfl)]
  cases p <;> cases k <;> rfl

theorem mibOf_mibSX (m : MutualInductiveBody) : mibOf (mibSX m) = .ok m := by
  obtain ⟨r, n, bs⟩ := m
  simp only [mibSX, mibOf, natOf_natSX]
  rw [listOf_map_id oibOf oibSX bs (fun b _ => oibOf_oibSX b)]
  cases r <;> rfl

theorem declOf_declSX (d : GlobalDecl) (h : declNoFV d = true) : declOf (declSX d) = .ok d := by
  match d, h with
  | .constantDecl ⟨b⟩, h =>
    simp only [declNoFV] at h
    simp only [declSX, declOf]
    rw [optionOf_optionSX termOf termSX b (fun a ha => by
      subst ha; exact termOf_termSX a h)]
    rfl
  | .inductiveDecl m, _ => simp only [declSX, declOf, mibOf_mibSX]; rfl

theorem envNoFVar_mem {env : GlobalDeclarations} (h : envNoFVar env = true) :
    ∀ e ∈ env, declNoFV e.2 = true := by
  induction env with
  | nil => simp
  | cons e env ih =>
    simp only [envNoFVar, Bool.and_eq_true] at h
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h.1
    · exact ih h.2 e' he'

/-- **Reading inverts `programSX`** on the programs without free variables. -/
theorem programOf_programSX (p : Program) (h : programNoFV p = true) :
    programOf (programSX p) = .ok p := by
  match p, h with
  | .untyped env t, h =>
    simp only [programNoFV, Bool.and_eq_true] at h
    simp only [programSX, programOf, envSX]
    rw [listOf_map_id entryOf _ env (fun e he => by
      obtain ⟨kn, d⟩ := e
      simp only [entryOf, kernameOf_kernameSX, declOf_declSX d (envNoFVar_mem h.1 _ he)]
      rfl)]
    rw [optionOf_optionSX termOf termSX t (fun a ha => by
      subst ha; exact termOf_termSX a h.2)]
    rfl

end LBBoundary.Parse
