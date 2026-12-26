import LcnfProof.ProgModel.LeanEq
import Lean.Declaration

/-!
# A Boolean equality of Lean declarations

`ConstantInfo` has no `DecidableEq` (its terms are `Expr`s, whose `BEq` is the opaque `Expr.eqv`).
`ciEqB` compares two declarations field by field, the terms by `exprEqM` (`exprEqL` of the front hypotheses
with metadata compared), and
`ciEqB_sound` turns a `true` into an equality. The environment checks of the derived rules
(`WitEnvB.lean`) compare a program's declarations with the reference ones by it.
-/

open Lean EraseProof.ProgModel.Gen

namespace Middle.SrcVal.WitT

/-! ## Terms with metadata -/

def dataEqB : DataValue → DataValue → Bool
  | .ofString a, .ofString b => a == b
  | .ofBool a, .ofBool b => a == b
  | .ofName a, .ofName b => a == b
  | .ofNat a, .ofNat b => a == b
  | .ofInt a, .ofInt b => a == b
  | _, _ => false

theorem dataEqB_sound {a b : DataValue} (h : dataEqB a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [dataEqB]

def entryEqB (a b : Name × DataValue) : Bool := a.1 == b.1 && dataEqB a.2 b.2

theorem entryEqB_sound {a b : Name × DataValue} (h : entryEqB a b = true) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [entryEqB, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, dataEqB_sound h.2]

/-- Equality of lists by an element equality. -/
def listEqB {α : Type} (e : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => e a b && listEqB e as bs
  | _, _ => false

theorem listEqB_sound {α : Type} {e : α → α → Bool} (he : ∀ {a b}, e a b = true → a = b) :
    ∀ {as bs : List α}, listEqB e as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [listEqB, Bool.and_eq_true] at h
    rw [he h.1, listEqB_sound he h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [listEqB] at h

def mdataEqB (a b : MData) : Bool := listEqB entryEqB a.entries b.entries

theorem mdataEqB_sound {a b : MData} (h : mdataEqB a b = true) : a = b := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  simp only [mdataEqB] at h
  rw [listEqB_sound entryEqB_sound h]

/-- Structural equality of Lean terms, `exprEqL` with metadata compared (a syntax value in the
metadata is never equal). -/
def exprEqM : Lean.Expr → Lean.Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar x, .fvar y => x.name == y.name
  | .sort u, .sort v => levelEqL u v
  | .const c us, .const d vs => c == d && levelsEqL us vs
  | .app f a, .app g b => exprEqM f g && exprEqM a b
  | .lam n t b bi, .lam m s c bj => n == m && exprEqM t s && exprEqM b c && binderInfoEqL bi bj
  | .forallE n t b bi, .forallE m s c bj =>
    n == m && exprEqM t s && exprEqM b c && binderInfoEqL bi bj
  | .letE n t v b nd, .letE m s w c nd' =>
    n == m && exprEqM t s && exprEqM v w && exprEqM b c && nd == nd'
  | .lit l, .lit l' => literalEqL l l'
  | .mdata d e, .mdata d' e' => mdataEqB d d' && exprEqM e e'
  | .proj S i e, .proj S' i' e' => S == S' && i == i' && exprEqM e e'
  | _, _ => false

theorem exprEqM_sound : ∀ {a b : Lean.Expr}, exprEqM a b = true → a = b := by
  intro a
  induction a with
  | bvar i => intro b h; cases b <;> simp_all [exprEqM]
  | fvar x => intro b h; cases b <;> simp_all [exprEqM]; cases x; cases ‹FVarId›; simp_all
  | mvar => intro b h; cases b <;> simp [exprEqM] at h
  | sort u => intro b h; cases b <;> simp [exprEqM] at h; rw [levelEqL_sound h]
  | const c us =>
    intro b h; cases b <;> simp only [exprEqM, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1, levelsEqL_sound h.2]
  | app f a ihf iha =>
    intro b h; cases b <;> simp only [exprEqM, Bool.and_eq_true, reduceCtorEq] at h
    rw [ihf h.1, iha h.2]
  | lam n t b bi iht ihb =>
    intro e h; cases e <;> simp only [exprEqM, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1.1, iht h.1.1.2, ihb h.1.2, binderInfoEqL_sound h.2]
  | forallE n t b bi iht ihb =>
    intro e h; cases e <;> simp only [exprEqM, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1.1, iht h.1.1.2, ihb h.1.2, binderInfoEqL_sound h.2]
  | letE n t v b nd iht ihv ihb =>
    intro e h; cases e <;> simp only [exprEqM, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1.1.1, iht h.1.1.1.2, ihv h.1.1.2, ihb h.1.2, h.2]
  | lit l => intro b h; cases b <;> simp [exprEqM] at h; rw [literalEqL_sound h]
  | mdata d e ih =>
    intro b h; cases b <;> simp only [exprEqM, Bool.and_eq_true, reduceCtorEq] at h
    rw [mdataEqB_sound h.1, ih h.2]
  | proj S i e ih =>
    intro b h; cases b <;> simp only [exprEqM, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1, h.1.2, ih h.2]

/-! ## Declarations -/

def cvEqB (a b : ConstantVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && exprEqM a.type b.type

theorem cvEqB_sound {a b : ConstantVal} (h : cvEqB a b = true) : a = b := by
  obtain ⟨n, l, t⟩ := a; obtain ⟨n', l', t'⟩ := b
  simp only [cvEqB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [h1, h2, exprEqM_sound h3]

def hintsEqB : ReducibilityHints → ReducibilityHints → Bool
  | .opaque, .opaque | .abbrev, .abbrev => true
  | .regular a, .regular b => a == b
  | _, _ => false

theorem hintsEqB_sound {a b : ReducibilityHints} (h : hintsEqB a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [hintsEqB]

def safetyEqB : DefinitionSafety → DefinitionSafety → Bool
  | .unsafe, .unsafe | .safe, .safe | .partial, .partial => true
  | _, _ => false

theorem safetyEqB_sound {a b : DefinitionSafety} (h : safetyEqB a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [safetyEqB]

def quotEqB : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
  | _, _ => false

theorem quotEqB_sound {a b : QuotKind} (h : quotEqB a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [quotEqB]

def ruleEqB (a b : RecursorRule) : Bool :=
  a.ctor == b.ctor && a.nfields == b.nfields && exprEqM a.rhs b.rhs

theorem ruleEqB_sound {a b : RecursorRule} (h : ruleEqB a b = true) : a = b := by
  obtain ⟨c, n, r⟩ := a; obtain ⟨c', n', r'⟩ := b
  simp only [ruleEqB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [h1, h2, exprEqM_sound h3]

def ivEqB (a b : InductiveVal) : Bool :=
  cvEqB a.toConstantVal b.toConstantVal && a.numParams == b.numParams &&
    a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors &&
    a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe &&
    a.isReflexive == b.isReflexive

theorem ivEqB_sound {a b : InductiveVal} (h : ivEqB a b = true) : a = b := by
  obtain ⟨c, p, i, al, cs, nn, r, u, rf⟩ := a; obtain ⟨c', p', i', al', cs', nn', r', u', rf'⟩ := b
  simp only [ivEqB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  rw [cvEqB_sound h1, h2, h3, h4, h5, h6, h7, h8, h9]

def ctorEqB (a b : ConstructorVal) : Bool :=
  cvEqB a.toConstantVal b.toConstantVal && a.induct == b.induct && a.cidx == b.cidx &&
    a.numParams == b.numParams && a.numFields == b.numFields && a.isUnsafe == b.isUnsafe

theorem ctorEqB_sound {a b : ConstructorVal} (h : ctorEqB a b = true) : a = b := by
  obtain ⟨c, i, x, p, f, u⟩ := a; obtain ⟨c', i', x', p', f', u'⟩ := b
  simp only [ctorEqB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [cvEqB_sound h1, h2, h3, h4, h5, h6]

def recEqB (a b : RecursorVal) : Bool :=
  cvEqB a.toConstantVal b.toConstantVal && a.all == b.all && a.numParams == b.numParams &&
    a.numIndices == b.numIndices && a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
    listEqB ruleEqB a.rules b.rules && a.k == b.k && a.isUnsafe == b.isUnsafe

theorem recEqB_sound {a b : RecursorVal} (h : recEqB a b = true) : a = b := by
  obtain ⟨c, al, p, i, m, mi, rs, k, u⟩ := a; obtain ⟨c', al', p', i', m', mi', rs', k', u'⟩ := b
  simp only [recEqB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  rw [cvEqB_sound h1, h2, h3, h4, h5, h6, listEqB_sound ruleEqB_sound h7, h8, h9]

/-- **Structural equality of declarations.** -/
def ciEqB : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b => cvEqB a.toConstantVal b.toConstantVal && a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b =>
    cvEqB a.toConstantVal b.toConstantVal && exprEqM a.value b.value && hintsEqB a.hints b.hints &&
      safetyEqB a.safety b.safety && a.all == b.all
  | .thmInfo a, .thmInfo b =>
    cvEqB a.toConstantVal b.toConstantVal && exprEqM a.value b.value && a.all == b.all
  | .opaqueInfo a, .opaqueInfo b =>
    cvEqB a.toConstantVal b.toConstantVal && exprEqM a.value b.value && a.isUnsafe == b.isUnsafe &&
      a.all == b.all
  | .quotInfo a, .quotInfo b => cvEqB a.toConstantVal b.toConstantVal && quotEqB a.kind b.kind
  | .inductInfo a, .inductInfo b => ivEqB a b
  | .ctorInfo a, .ctorInfo b => ctorEqB a b
  | .recInfo a, .recInfo b => recEqB a b
  | _, _ => false

theorem ciEqB_sound {a b : ConstantInfo} (h : ciEqB a b = true) : a = b := by
  cases a <;> cases b <;> simp only [ciEqB, reduceCtorEq] at h
  case axiomInfo.axiomInfo a b =>
    obtain ⟨c, u⟩ := a; obtain ⟨c', u'⟩ := b
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [cvEqB_sound h.1, h.2]
  case defnInfo.defnInfo a b =>
    obtain ⟨c, v, hi, s, al⟩ := a; obtain ⟨c', v', hi', s', al'⟩ := b
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rw [cvEqB_sound h1, exprEqM_sound h2, hintsEqB_sound h3, safetyEqB_sound h4, h5]
  case thmInfo.thmInfo a b =>
    obtain ⟨c, v, al⟩ := a; obtain ⟨c', v', al'⟩ := b
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [cvEqB_sound h1, exprEqM_sound h2, h3]
  case opaqueInfo.opaqueInfo a b =>
    obtain ⟨c, v, u, al⟩ := a; obtain ⟨c', v', u', al'⟩ := b
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [cvEqB_sound h1, exprEqM_sound h2, h3, h4]
  case quotInfo.quotInfo a b =>
    obtain ⟨c, k⟩ := a; obtain ⟨c', k'⟩ := b
    simp only [Bool.and_eq_true] at h
    rw [cvEqB_sound h.1, quotEqB_sound h.2]
  case inductInfo.inductInfo a b => rw [ivEqB_sound h]
  case ctorInfo.ctorInfo a b => rw [ctorEqB_sound h]
  case recInfo.recInfo a b => rw [recEqB_sound h]

/-- An optional declaration equal to `some b`. -/
def optEqB {α : Type} (e : α → α → Bool) : Option α → α → Bool
  | some a, b => e a b
  | none, _ => false

theorem optEqB_sound {α : Type} {e : α → α → Bool} (he : ∀ {a b}, e a b = true → a = b)
    {o : Option α} {b : α} (h : optEqB e o b = true) : o = some b := by
  cases o with
  | some a => simp only [optEqB] at h; rw [he h]
  | none => simp [optEqB] at h

/-- Equality of a δ value (declaration and body). -/
def pairEqB (a b : ConstantInfo × Lean.Expr) : Bool := ciEqB a.1 b.1 && exprEqM a.2 b.2

theorem pairEqB_sound {a b : ConstantInfo × Lean.Expr} (h : pairEqB a b = true) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [pairEqB, Bool.and_eq_true] at h
  rw [ciEqB_sound h.1, exprEqM_sound h.2]

/-- Equality of a recursor block. -/
def blockEqB (a b : List InductiveVal × List ConstructorVal) : Bool :=
  listEqB ivEqB a.1 b.1 && listEqB ctorEqB a.2 b.2

theorem blockEqB_sound {a b : List InductiveVal × List ConstructorVal} (h : blockEqB a b = true) :
    a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [blockEqB, Bool.and_eq_true] at h
  rw [listEqB_sound ivEqB_sound h.1, listEqB_sound ctorEqB_sound h.2]

end Middle.SrcVal.WitT
