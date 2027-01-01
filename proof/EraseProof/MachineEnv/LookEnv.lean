import EraseProof.MachineEnv.Store
import EraseProof.MachineEnv.SlowG

/-!
# The parts of the declarations that the checker reads, in a table

`E.get η` lifts the declaration over all that come after it, so its time grows with the position in the program, and a checker that asks for it at each step takes 20 times as
long after 2000 declarations as after 200. `tabOf E` has one entry for each declaration of `E`, computed when it is first needed, with its type and its value in memory (`storeE`).
It needs no name table and no program, so every checker can have it, also the one that checks the equations of the operations on `Nat` (`recSelC`): that one had none, and
`Arith.ar?` runs it for each declaration that computes.

* `Look E`: what the checker reads; each part has its equation, so a table changes only the time. `Look.plain`: without a table.
* `isProjFn`: the projection functions.
* `keptTab`, `lookOf`: the table, with a given order of unfolding.
* `Look.simple`, `Look.table`: without and with the table. They are equal (`Look.simple_eq_table`), Lean's kernel evaluates the first and compiled code runs the second.

Counterpart: the environment of Lean's kernel, a map from names to declarations.
-/

open Metalean

namespace EraseProof.ProgModel.SlowC

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- A function that gives a variable, or a variable applied to arguments: the alternative of a `match` that passes the fields on. -/
def isAlt {n : Nat} : Expr ζ ℓ n → Bool
  | .lam _ b => isAlt b
  | .app f _ => isAlt f
  | .var _ => true
  | _ => false

/-- The value of a projection function, or of a function that only takes a structure apart: `Prod.fst`, `Prod.casesOn`, and the function `f.match_1`
of a `match` on a pair. The recursor of a structure stands at the head, on a variable, and each alternative passes the fields on. -/
def isProjFn : Nat → {ℓ n : Nat} → Expr ζ ℓ n → Bool
  | 0, _, _, _ => false
  | k + 1, _, _, .lam _ b => isProjFn k b
  | k + 1, _, _, .app f a => (isAlt a || !(a matches .lam ..)) && isProjFn k f
  | _ + 1, _, _, .recr (ι := ι) _ s _ _ _ _ mins _ (.var _) => ι.nctors s == 1 && (List.ofFn (mins s)).all isAlt
  | k + 1, _, _, .const (kind := .def) η _ => isProjFn k (E.get η).defValue
  | _ + 1, _, _, _ => false

/-- **The parts of the declarations that the checker reads.** `E.get η` lifts the declaration over all that come after it: 65 µs for `Nat.gcd` below 500 declarations, and
each unfolding needs it four times. The caller may give a table (`lookOf`), where each part is computed once. Each part has its equation, so a table changes only the time. -/
class Look (E : Env ζ) where
  value : {k : Nat} → (η : Head ζ (.const .def k)) → {v // v = (E.get η).defValue}
  type : {kind : ConstKind} → {k : Nat} → (η : Head ζ (.const kind k)) → {t // t = (E.get η).constType}
  level : {ι : IndSig} → (η : Head ζ (.inductive ι)) → {l // l = (E.get η).block.level}
  /-- `isProjFn` of the value. -/
  proj : {k : Nat} → (η : Head ζ (.const .def k)) → Bool
  /-- The order of unfolding, from 1 on: the smaller number goes first. -/
  rank : {k : Nat} → (η : Head ζ (.const .def k)) → Nat
  /-- The heads that the values and the types have. -/
  canon : Canon ζ

/-- **Without a table**, with the order of unfolding `rank`, by the position. Lean's kernel evaluates this definition, in the theorems of `Hydropus/IO/InstanceEnv.lean`: it keeps
the normal forms itself, and `SlowG.valueF` lifts a declaration in one pass. Compiled code runs `Look.table` in its place (`Look.simple_eq_table`). -/
def Look.simple (E : Env ζ) (rank : Nat → Nat) : Look E where
  value η := ⟨SlowG.valueF E η, SlowG.valueF_eq E η⟩
  type η := ⟨SlowG.typeF E η, SlowG.typeF_eq E η⟩
  level _ := ⟨_, rfl⟩
  proj η := isProjFn (E := E) 64 (SlowG.valueF E η)
  rank η := rank (hidx η)
  canon := ⟨fun η => ⟨η, rfl⟩, fun η => ⟨η, rfl⟩⟩

/-- Without a table: the newer definition goes first. -/
instance (priority := low) Look.plain : Look E :=
  ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun η => isProjFn (E := E) 64 (E.get η).defValue, fun η => hidx η + 1,
    ⟨fun η => ⟨η, rfl⟩, fun η => ⟨η, rfl⟩⟩⟩

/-! ## The heads -/

/-- The head at a position. -/
def headAtPos : (ζ : Sigs) → Nat → Option ((s : Sig) × Head ζ s)
  | .nil, _ => none
  | .snoc _ s, 0 => some ⟨s, .here⟩
  | .snoc ζ _, i + 1 => (headAtPos ζ i).map fun ⟨s, h⟩ => ⟨s, .there h⟩

/-- The heads of `ζ` by their position, each computed when it is first needed. -/
abbrev HeadTab (ζ : Sigs) : Type := Thunk (Array (Thunk (Option ((s : Sig) × Head ζ s))))

def headTab (ζ : Sigs) : HeadTab ζ := Thunk.mk fun _ => (Array.range ζ.length).map fun i => Thunk.mk fun _ => headAtPos ζ i

/-- The head at a position, from the table. -/
def headAt (tab : HeadTab ζ) (i : Nat) : Option ((s : Sig) × Head ζ s) :=
  match tab.get[i]? with
  | some t => t.get
  | none => none

theorem headC_inj {k₁ k₂ : ConstKind} {n₁ n₂ : Nat} {η : Head ζ (.const k₁ n₁)} {η' : Head ζ (.const k₂ n₂)} (h : headEqC η η' = true) :
    k₁ = k₂ ∧ n₁ = n₂ ∧ HEq η η' := by
  obtain ⟨hs, hh⟩ := hidx_inj η η' (beq_iff_eq.1 (headEqC_eq η η' ▸ h))
  cases hs
  exact ⟨rfl, rfl, hh⟩

theorem headI_inj {ι₁ ι₂ : IndSig} {η : Head ζ (.inductive ι₁)} {η' : Head ζ (.inductive ι₂)} (h : headEqI η η' = true) : ι₁ = ι₂ ∧ HEq η η' := by
  obtain ⟨hs, hh⟩ := hidx_inj η η' (beq_iff_eq.1 (headEqI_eq η η' ▸ h))
  cases hs
  exact ⟨rfl, hh⟩

/-- **The heads of the table**: all terms that are stored with them share one path for each declaration, so that equal heads are seen by their address. -/
def canonOf (tab : HeadTab ζ) : Canon ζ where
  ind {ι} η := match headAt tab (hidx η) with
    | some ⟨.inductive ι', η'⟩ =>
      if h : headEqI η η' = true then
        have hk : ι' = ι := (headI_inj h).1.symm
        ⟨hk ▸ η', by subst hk; exact (eq_of_heq (headI_inj h).2).symm⟩
      else ⟨η, rfl⟩
    | _ => ⟨η, rfl⟩
  const {kind k} η := match headAt tab (hidx η) with
    | some ⟨.const kind' k', η'⟩ =>
      if h : headEqC η η' = true then
        have hs : Sig.const kind' k' = Sig.const kind k := by rw [(headC_inj h).1, (headC_inj h).2.1]
        ⟨hs ▸ η', by cases hs; exact (eq_of_heq (headC_inj h).2.2).symm⟩
      else ⟨η, rfl⟩
    | _ => ⟨η, rfl⟩

/-! ## The table -/

/-- What the checker reads of a declaration, each part computed when it is first read. -/
inductive Kept (E : Env ζ) where
  | defn {k : Nat} (η : Head ζ (.const .def k)) (t : Thunk {t // t = (E.get η).constType}) (v : Thunk {v // v = (E.get η).defValue}) (proj : Thunk Bool)
    (rank : Nat)
  | const {kind : ConstKind} {k : Nat} (η : Head ζ (.const kind k)) (t : Thunk {t // t = (E.get η).constType})
  | ind {ι : IndSig} (η : Head ζ (.inductive ι)) (l : Thunk {l // l = (E.get η).block.level})

/-- The entry of a head: the type and the value with their parts in memory (`storeE`). -/
def keptOf (E : Env ζ) (C : Canon ζ) (rank : Nat) : (s : Sig) × Head ζ s → Option (Kept E)
  | ⟨.const .def _, η⟩ => some (.defn η (Thunk.mk fun _ => stored C _) (Thunk.mk fun _ => stored C _) (Thunk.mk fun _ => isProjFn (E := E) 64 (E.get η).defValue) rank)
  | ⟨.const _ _, η⟩ => some (.const η (Thunk.mk fun _ => stored C _))
  | ⟨.inductive _, η⟩ => some (.ind η (Thunk.mk fun _ => ⟨_, rfl⟩))
  | ⟨.quot, _⟩ => none

/-- The entries of `E`. -/
abbrev KeptTab (E : Env ζ) : Type := Thunk (Array (Thunk (Option (Kept E))))

/-- **The table of `E`**, with the order of unfolding `rank`, by the position. -/
def keptTab (E : Env ζ) (rank : Nat → Nat) : KeptTab E :=
  Thunk.mk fun _ =>
    let hs := headTab ζ
    let C := canonOf hs
    (Array.range ζ.length).map fun i => Thunk.mk fun _ => (headAt hs i).bind (keptOf E C (rank i))

/-- The entry at an index. -/
def keptAt (tab : KeptTab E) (i : Nat) : Option (Kept E) :=
  match tab.get[i]? with
  | some t => t.get
  | none => none

/-- The value of a definition. -/
def keptValue (tab : KeptTab E) {k : Nat} (η : Head ζ (.const .def k)) : {v // v = (E.get η).defValue} :=
  match keptAt tab (hidx η) with
  | some (.defn (k := k') η' _ v _ _) =>
    if h : headEqC η η' = true then
      have hk : k' = k := (headC_inj h).2.1.symm
      ⟨hk ▸ v.get.1, by subst hk; cases eq_of_heq (headC_inj h).2.2; exact v.get.2⟩
    else ⟨_, rfl⟩
  | _ => ⟨_, rfl⟩

/-- The type of a constant. -/
def keptType (tab : KeptTab E) {kind : ConstKind} {k : Nat} (η : Head ζ (.const kind k)) : {t // t = (E.get η).constType} :=
  match keptAt tab (hidx η) with
  | some (.defn (k := k') η' t _ _ _) =>
    if h : headEqC η η' = true then
      have hk : k' = k := (headC_inj h).2.1.symm
      ⟨hk ▸ t.get.1, by subst hk; cases (headC_inj h).1; cases eq_of_heq (headC_inj h).2.2; exact t.get.2⟩
    else ⟨_, rfl⟩
  | some (.const (k := k') η' t) =>
    if h : headEqC η η' = true then
      have hk : k' = k := (headC_inj h).2.1.symm
      ⟨hk ▸ t.get.1, by subst hk; cases (headC_inj h).1; cases eq_of_heq (headC_inj h).2.2; exact t.get.2⟩
    else ⟨_, rfl⟩
  | _ => ⟨_, rfl⟩

/-- The level of an inductive type. -/
def keptLevel (tab : KeptTab E) {ι : IndSig} (η : Head ζ (.inductive ι)) : {l // l = (E.get η).block.level} :=
  match keptAt tab (hidx η) with
  | some (.ind (ι := ι') η' l) =>
    if h : headEqI η η' = true then
      have hk : ι' = ι := (headI_inj h).1.symm
      ⟨hk ▸ l.get.1, by subst hk; cases eq_of_heq (headI_inj h).2; exact l.get.2⟩
    else ⟨_, rfl⟩
  | _ => ⟨_, rfl⟩

/-- **The heads of the table**, for terms from elsewhere: a head that a name table gives is a new path at each lookup, and a comparison with a head of the table walks both. -/
def canonTab (tab : KeptTab E) : Canon ζ where
  ind {ι} η := match keptAt tab (hidx η) with
    | some (.ind (ι := ι') η' _) =>
      if h : headEqI η η' = true then
        have hk : ι' = ι := (headI_inj h).1.symm
        ⟨hk ▸ η', by subst hk; exact (eq_of_heq (headI_inj h).2).symm⟩
      else ⟨η, rfl⟩
    | _ => ⟨η, rfl⟩
  const {kind k} η := match keptAt tab (hidx η) with
    | some (.defn (k := k') η' _ _ _ _) =>
      if h : headEqC η η' = true then
        have hs : Sig.const .def k' = Sig.const kind k := by rw [(headC_inj h).1, (headC_inj h).2.1]
        ⟨hs ▸ η', by cases hs; exact (eq_of_heq (headC_inj h).2.2).symm⟩
      else ⟨η, rfl⟩
    | some (.const (kind := kind') (k := k') η' _) =>
      if h : headEqC η η' = true then
        have hs : Sig.const kind' k' = Sig.const kind k := by rw [(headC_inj h).1, (headC_inj h).2.1]
        ⟨hs ▸ η', by cases hs; exact (eq_of_heq (headC_inj h).2.2).symm⟩
      else ⟨η, rfl⟩
    | _ => ⟨η, rfl⟩

/-- **The table of the declarations for the checker.** -/
def lookOf (tab : KeptTab E) : Look E where
  value := keptValue tab
  type := keptType tab
  level := keptLevel tab
  proj η := match keptAt tab (hidx η) with
    | some (.defn η' _ _ p _) => if headEqC η η' then p.get else isProjFn (E := E) 64 (E.get η).defValue
    | _ => isProjFn (E := E) 64 (E.get η).defValue
  rank η := match keptAt tab (hidx η) with
    | some (.defn _ _ _ _ r) => r
    | _ => 2 ^ 32 + 2
  canon := canonTab tab

/-- `Look.simple` with the table. -/
def Look.table (E : Env ζ) (rank : Nat → Nat) : Look E := lookOf (keptTab E rank)

theorem headAtPos_hidx : ∀ {ζ : Sigs} {s : Sig} (η : Head ζ s), headAtPos ζ (hidx η) = some ⟨s, η⟩
  | _, _, .here => rfl
  | _, _, .there η => by simp [hidx, headAtPos, headAtPos_hidx η]

theorem hidx_lt : ∀ {ζ : Sigs} {s : Sig} (η : Head ζ s), hidx η < ζ.length
  | _, _, .here => Nat.succ_pos _
  | _, _, .there η => Nat.succ_lt_succ (hidx_lt η)

theorem headAt_hidx {s : Sig} (η : Head ζ s) : headAt (headTab ζ) (hidx η) = some ⟨s, η⟩ := by
  simp [headAt, headTab, Thunk.get, hidx_lt η, headAtPos_hidx]

/-- The entry of a head in the table. -/
theorem keptAt_hidx (E : Env ζ) (rank : Nat → Nat) {s : Sig} (η : Head ζ s) :
    keptAt (keptTab E rank) (hidx η) = keptOf E (canonOf (headTab ζ)) (rank (hidx η)) ⟨s, η⟩ := by
  simp [keptAt, keptTab, Thunk.get, hidx_lt η, headAt_hidx]

/-- **The table changes only the time**: what it gives is what `E.get` gives. -/
@[csimp] theorem Look.simple_eq_table : @Look.simple = @Look.table := by
  funext ζ E rank
  have sub {α : Type} {a : α} (x y : {b : α // b = a}) : x = y := Subtype.ext (x.2.trans y.2.symm)
  have self {k : Nat} (η : Head ζ (.const .def k)) : headEqC η η = true := (headEqC_eq η η).trans (beq_self_eq_true _)
  unfold Look.simple Look.table lookOf
  congr 1
  · funext k η; exact sub _ _
  · funext kind k η; exact sub _ _
  · funext ι η; exact sub _ _
  · funext k η; rw [keptAt_hidx, SlowG.valueF_eq]; simp [keptOf, self, Thunk.get]
  · funext k η; rw [keptAt_hidx]; rfl
  · unfold canonTab
    congr 1
    · funext ι η; exact sub _ _
    · funext kind k η; exact sub _ _

/-- What is read of `E` where nothing is known of the program: the newer definition goes first. -/
def Look.ofEnv (E : Env ζ) : Look E := Look.simple E (· + 1)

end EraseProof.ProgModel.SlowC
