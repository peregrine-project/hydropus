import LcnfProof.KlSim.Plan
import LcnfProof.Keq.NatExt

/-!
# Calls of `Nat` builtins

The LCNF program of `#erase_lcnf` (`progOfComps`) calls the binary `Nat` builtins (`Nat.add`,
`Nat.sub`, `Nat.mul`, `Nat.pow`) as primitives of `natPrims63`, stuck at `2 ^ 63`; the kernel front
(`nat := .peano`, `natBody`) keeps the erased Lean definitions and runs them on unary
numerals. A call of a builtin is related to the λ□ constant of the kernel front by the rule
`callOK_prim`: if the constant computes the operation on unary numerals (`PrimRun`, discharged by
the runs of the bodies in `Middle/KlSim/Builtin.lean`), the LCNF call returns the related
number.

The LCNF side runs the builtins without the bound: KEQ's `Prog.withNat P` (`Keq/NatExt.lean`) is `P`
with the unbounded `natPrims` and successor. A successful run of `progOfComps` (the typed run of
`lcnfCheck`) is a run of `(progOfComps …).withNat` with the same value (`Keq.withNat_ext`), so the
root number of the check is the typed run's (`rootNat?_of_klCheckN`), as for `withSucc` (A6).

* Instance heads: the kernel front's bodies call the builtins through their instances
  (`HAdd.hAdd □ □ □ (instHAdd □ instAddNat) a b`), where LCNF has `Nat.add a b`. The relation's
  rule `closedR` replaces the closed instance application by its value `λ x y. P x y`
  (`Check.lean`), and an instance-head entry (`HEntry`) relates calls of that value to the
  builtin: `callOK_head` transfers `CallOK` from the builtin's constant when `P` and the constant
  have the same value (`sameValB`, by the fuel evaluator). `headsOf` collects the heads of a
  program.
* `klCheckN`: `klCheck` over `withNat` with a list of builtin entries `bs` and of instance heads
  `hs` before the declarations, the builtins checked by `primsB` with a Boolean `pk` that the
  caller proves sound (`hpk`), the heads by `headsB`.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof Erasure Erasure.FromLCNF LcnfProof.Sim

/-! ## The program with unbounded builtins -/

/-- KEQ's `Prog.withNat` (`Keq/NatExt.lean`): the unbounded builtins and successor. -/
theorem withNat_succ (Q : Prog) :
    ∃ f, Q.withNat.prim? ``Nat.succ = some (1, f) ∧ ∀ m, f [.nat m] = some (.nat (m + 1)) :=
  ⟨Keq.succInf, by simp [Prog.withNat, Keq.natPrimsInf], fun _ => rfl⟩

/-! ## The builtins of the rule -/

/-- The binary builtins of the rule and their meaning on numbers. -/
def binOp (g : Name) : Option (Nat → Nat → Nat) :=
  if g == ``Nat.add then some (· + ·)
  else if g == ``Nat.sub then some (· - ·)
  else if g == ``Nat.mul then some (· * ·)
  else if g == ``Nat.pow then some (· ^ ·)
  else if g == ``Nat.div then some (· / ·)
  else if g == ``Nat.mod then some (· % ·)
  else none

theorem natPrims_binOp {g : Name} {op : Nat → Nat → Nat} (h : binOp g = some op) :
    natPrims false g = some (nat2 fun a b => .nat (op a b)) := by
  unfold binOp at h
  by_cases h1 : (g == ``Nat.add) = true
  · rw [show g = ``Nat.add by simpa using h1]
    simp only [h1, ite_true, Option.some.injEq] at h
    subst h; rfl
  simp only [h1, Bool.false_eq_true, ite_false] at h
  by_cases h2 : (g == ``Nat.sub) = true
  · rw [show g = ``Nat.sub by simpa using h2]
    simp only [h2, ite_true, Option.some.injEq] at h
    subst h; rfl
  simp only [h2, Bool.false_eq_true, ite_false] at h
  by_cases h3 : (g == ``Nat.mul) = true
  · rw [show g = ``Nat.mul by simpa using h3]
    simp only [h3, ite_true, Option.some.injEq] at h
    subst h; rfl
  simp only [h3, Bool.false_eq_true, ite_false] at h
  by_cases h4 : (g == ``Nat.pow) = true
  · rw [show g = ``Nat.pow by simpa using h4]
    simp only [h4, ite_true, Option.some.injEq] at h
    subst h; rfl
  simp only [h4, Bool.false_eq_true, ite_false] at h
  by_cases h5 : (g == ``Nat.div) = true
  · rw [show g = ``Nat.div by simpa using h5]
    simp only [h5, ite_true, Option.some.injEq] at h
    subst h; rfl
  simp only [h5, Bool.false_eq_true, ite_false] at h
  by_cases h6 : (g == ``Nat.mod) = true
  · rw [show g = ``Nat.mod by simpa using h6]
    simp only [h6, ite_true, Option.some.injEq] at h
    subst h; rfl
  simp only [h6, Bool.false_eq_true, ite_false] at h
  cases h

theorem binOp_ne_succ {g : Name} {op : Nat → Nat → Nat} (h : binOp g = some op) :
    (g == ``Nat.succ) = false := by
  unfold binOp at h
  by_cases h1 : (g == ``Nat.add) = true
  · rw [show g = ``Nat.add by simpa using h1]; decide
  simp only [h1, Bool.false_eq_true, ite_false] at h
  by_cases h2 : (g == ``Nat.sub) = true
  · rw [show g = ``Nat.sub by simpa using h2]; decide
  simp only [h2, Bool.false_eq_true, ite_false] at h
  by_cases h3 : (g == ``Nat.mul) = true
  · rw [show g = ``Nat.mul by simpa using h3]; decide
  simp only [h3, Bool.false_eq_true, ite_false] at h
  by_cases h4 : (g == ``Nat.pow) = true
  · rw [show g = ``Nat.pow by simpa using h4]; decide
  simp only [h4, Bool.false_eq_true, ite_false] at h
  by_cases h5 : (g == ``Nat.div) = true
  · rw [show g = ``Nat.div by simpa using h5]; decide
  simp only [h5, Bool.false_eq_true, ite_false] at h
  by_cases h6 : (g == ``Nat.mod) = true
  · rw [show g = ``Nat.mod by simpa using h6]; decide
  simp only [h6, Bool.false_eq_true, ite_false] at h
  cases h

theorem withNat_prim {Q : Prog} {g : Name} {op : Nat → Nat → Nat} (h : binOp g = some op) :
    Q.withNat.prim? g = some (nat2 fun a b => .nat (op a b)) := by
  simp only [Prog.withNat, Keq.natPrimsInf, binOp_ne_succ h, Bool.false_eq_true, ite_false,
    natPrims_binOp h]

/-- **The λ□ constant `kn` computes `op` on unary numerals.** -/
def PrimRun (lenv : GlobalDeclarations) (iid : InductiveId) (kn : Kername)
    (op : Nat → Nat → Nat) : Prop :=
  ∀ x y, LBEval defaultFlags lenv
    (mkApps (.const kn) (List.cons (LM.Init.numL iid x) (List.cons (LM.Init.numL iid y) List.nil)))
    (LM.Init.numL iid (op x y))

/-- **The rule of a builtin call**: a call of the builtin `g` (no declaration, no constructor of
the LCNF program; its builtin is `natPrims`' operation `op`) is simulated by the λ□ constant `kn`
that computes `op` on unary numerals. -/
theorem callOK_prim {T : Tab} {kn : Kername} {g : Name} {op : Nat → Nat → Nat}
    (hp : T.P.prim? g = some (nat2 fun a b => .nat (op a b))) (hd : T.P.decl? g = none)
    (hc : T.P.ctor? g = none) (hr : PrimRun T.lenv T.iid kn op) :
    CallOK T (.const kn) g true (List.cons true (List.cons true List.nil)) := by
  intro ρ us args as ws v hargs hrel hlen hnb hev _
  obtain ⟨x, hx⟩ := hnb 0 rfl
  obtain ⟨y, hy⟩ := hnb 1 rfl
  have hwl := hrel.length
  obtain ⟨a1, a2, rfl⟩ : ∃ a1 a2, as = List.cons a1 (List.cons a2 List.nil) := by
    match as, hlen with
    | [a1, a2], _ => exact ⟨a1, a2, rfl⟩
  obtain ⟨w1, w2, rfl⟩ : ∃ w1 w2, ws = List.cons w1 (List.cons w2 List.nil) := by
    match ws, hwl with
    | [w1, w2], _ => exact ⟨w1, w2, rfl⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy
  subst hx hy
  cases hrel with
  | cons h1 hrel' =>
    cases hrel' with
    | cons h2 _ =>
      rw [VRelE.nat_inv h1 rfl, VRelE.nat_inv h2 rfl] at hev
      have hv := Test.LBEval.deterministic hev (hr x y)
      subst hv
      refine ⟨3, .nat (op x y), ?_, VRelE.numL T _, fun _ => ⟨_, rfl⟩,
        fun _ _ _ _ hd' _ _ => by rw [hd] at hd'; cases hd'⟩
      simp only [evalLet, hargs, hc, hd]
      show applyVal T.P 2 (.fn g List.nil) (List.cons (.nat x) (List.cons (.nat y) List.nil)) = _
      simp only [applyVal, List.nil_append, hd, hp, nat2]
      rfl

/-! ## Builtins with a `Bool` result -/

/-- The binary builtins with a `Bool` result and their meaning (`Nat.beq`, `Nat.ble`). -/
def boolOp (g : Name) : Option (Nat → Nat → Bool) :=
  if g == ``Nat.beq then some (· == ·) else if g == ``Nat.ble then some Nat.ble else none

theorem boolOp_some {g : Name} {op : Nat → Nat → Bool} (h : boolOp g = some op) :
    (g = ``Nat.beq ∧ op = (· == ·)) ∨ (g = ``Nat.ble ∧ op = Nat.ble) := by
  unfold boolOp at h
  by_cases h1 : (g == ``Nat.beq) = true
  · simp only [h1, ite_true, Option.some.injEq] at h
    exact .inl ⟨by simpa using h1, h.symm⟩
  · simp only [h1, Bool.false_eq_true, ite_false] at h
    by_cases h2 : (g == ``Nat.ble) = true
    · simp only [h2, ite_true, Option.some.injEq] at h
      exact .inr ⟨by simpa using h2, h.symm⟩
    · simp only [h2, Bool.false_eq_true, ite_false] at h
      cases h

theorem withNat_primB {Q : Prog} {g : Name} {op : Nat → Nat → Bool} (h : boolOp g = some op) :
    Q.withNat.prim? g = some (nat2 fun a b => boolV (op a b)) := by
  rcases boolOp_some h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The binary builtins with a `Decidable` result and their meaning (`Nat.decEq`); the LCNF value
is `decV`. -/
def decOp (g : Name) : Option (Nat → Nat → Bool) :=
  if g == ``Nat.decEq then some (· == ·) else none

theorem decOp_some {g : Name} {op : Nat → Nat → Bool} (h : decOp g = some op) :
    g = ``Nat.decEq ∧ op = (· == ·) := by
  unfold decOp at h
  by_cases h1 : (g == ``Nat.decEq) = true
  · simp only [h1, ite_true, Option.some.injEq] at h
    exact ⟨by simpa using h1, h.symm⟩
  · simp only [h1, Bool.false_eq_true, ite_false] at h
    cases h

theorem withNat_primD {Q : Prog} {g : Name} {op : Nat → Nat → Bool} (h : decOp g = some op) :
    Q.withNat.prim? g = some (nat2 fun a b => decV (op a b)) := by
  obtain ⟨rfl, rfl⟩ := decOp_some h
  rfl

/-- **The λ□ constant `kn` computes, on unary numerals, values related to `f`.** -/
def PrimRunV (T : Tab) (kn : Kername) (f : Nat → Nat → Val) : Prop :=
  ∀ x y, ∃ r, LBEval defaultFlags T.lenv
    (mkApps (.const kn) (List.cons (LM.Init.numL T.iid x) (List.cons (LM.Init.numL T.iid y) List.nil)))
    r ∧ VRelE T r (f x y)

/-- **The rule of a builtin call with a value result** (`Nat.beq`): as `callOK_prim`, with the
result related by `VRelE`. -/
theorem callOK_primV {T : Tab} {kn : Kername} {g : Name} {f : Nat → Nat → Val}
    (hp : T.P.prim? g = some (nat2 f)) (hd : T.P.decl? g = none)
    (hc : T.P.ctor? g = none) (hr : PrimRunV T kn f) :
    CallOK T (.const kn) g false (List.cons true (List.cons true List.nil)) := by
  intro ρ us args as ws v hargs hrel hlen hnb hev _
  obtain ⟨x, hx⟩ := hnb 0 rfl
  obtain ⟨y, hy⟩ := hnb 1 rfl
  have hwl := hrel.length
  obtain ⟨a1, a2, rfl⟩ : ∃ a1 a2, as = List.cons a1 (List.cons a2 List.nil) := by
    match as, hlen with
    | [a1, a2], _ => exact ⟨a1, a2, rfl⟩
  obtain ⟨w1, w2, rfl⟩ : ∃ w1 w2, ws = List.cons w1 (List.cons w2 List.nil) := by
    match ws, hwl with
    | [w1, w2], _ => exact ⟨w1, w2, rfl⟩
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy
  subst hx hy
  cases hrel with
  | cons h1 hrel' =>
    cases hrel' with
    | cons h2 _ =>
      rw [VRelE.nat_inv h1 rfl, VRelE.nat_inv h2 rfl] at hev
      obtain ⟨r, hre, hrr⟩ := hr x y
      have hv := Test.LBEval.deterministic hev hre
      subst hv
      refine ⟨3, f x y, ?_, hrr, fun h => (by cases h),
        fun _ _ _ _ hd' _ _ => by rw [hd] at hd'; cases hd'⟩
      simp only [evalLet, hargs, hc, hd]
      show applyVal T.P 2 (.fn g List.nil) (List.cons (.nat x) (List.cons (.nat y) List.nil)) = _
      simp only [applyVal, List.nil_append, hd, hp, nat2]
      rfl

/-! ## Instance heads -/

/-- The function of an instance head `λ na nb. P #1 #0` (the value of a closed instance
application such as `HAdd.hAdd □ □ □ (instHAdd □ instAddNat)`). -/
def headFun? : LBTerm → Option LBTerm
  | .lambda _ (.lambda _ (.app (.app P (.bvar 1)) (.bvar 0))) => some P
  | _ => none

theorem headFun?_some {hd P : LBTerm} (h : headFun? hd = some P) :
    ∃ na nb, hd = .lambda na (.lambda nb (.app (.app P (.bvar 1)) (.bvar 0))) := by
  unfold headFun? at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

/-- **A call through an instance head**: if the function `P` of the head evaluates to the values
of the constant `kn`, a call of the head on two related values is simulated as a call of `kn`. -/
theorem callOK_head {T : Tab} (hN : NatOK T) {na nb' : BinderName} {P : LBTerm} {kn : Kername}
    {g : Name} {b : Bool} {nb : List Bool} (hP : closedn 0 P = true)
    (hS : ∀ r, LBEval defaultFlags T.lenv P r → LBEval defaultFlags T.lenv (.const kn) r)
    (hlen : nb.length = 2) (hC : CallOK T (.const kn) g b nb) :
    CallOK T (.lambda na (.lambda nb' (.app (.app P (.bvar 1)) (.bvar 0)))) g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  have hl2 : as.length = 2 := hal.trans hlen
  obtain ⟨a1, a2, rfl⟩ : ∃ a1 a2, as = List.cons a1 (List.cons a2 List.nil) := by
    match as, hl2 with
    | [a1, a2], _ => exact ⟨a1, a2, rfl⟩
  have hwl := hrel.length
  obtain ⟨w1, w2, rfl⟩ : ∃ w1 w2, ws = List.cons w1 (List.cons w2 List.nil) := by
    match ws, hwl with
    | [w1, w2], _ => exact ⟨w1, w2, rfl⟩
  cases hrel with
  | cons h1 hrel' =>
    cases hrel' with
    | cons h2 _ =>
      have hv1 := VRelE.self hN h1
      have hv2 := VRelE.self hN h2
      have hc1 := VRelE.closed h1
      have e1 := mkApps_congr (T := T) (as := List.cons a2 List.nil)
        (fun r hr => beta_inv' (fun a' ha => Test.LBEval.deterministic ha hv1) hr) v hev
      have eP : csubst a1 1 P = P := EraseProof.TargetSubst.csubst_closedn a1 P 0 1 hP (Nat.zero_le _)
      simp only [EraseProof.mkApps, csubst, eP] at e1
      have e2 := beta_inv' (fun a' ha => Test.LBEval.deterministic ha hv2) e1
      have eP' : csubst a2 0 P = P := EraseProof.TargetSubst.csubst_closedn a2 P 0 0 hP (le_refl _)
      have ea1 : csubst a2 0 a1 = a1 := EraseProof.TargetSubst.csubst_closedn a2 a1 0 0 hc1 (le_refl _)
      simp [csubst, eP', ea1] at e2
      exact hC ρ us args _ _ v hargs (.cons h1 (.cons h2 .nil)) hal hnat
        (mkApps_congr (T := T) hS (List.cons a1 (List.cons a2 List.nil)) v e2)

/-! ## The check with builtins -/

/-- A builtin entry of the plan: the λ□ constant `kn` and the LCNF builtin `g`. -/
structure BEntry where
  kn : Kername
  g : Name

def BEntry.call (e : BEntry) : LBTerm × Name × Bool × List Bool :=
  (.const e.kn, e.g, (binOp e.g).isSome, List.cons true (List.cons true List.nil))

/-- The builtin entries: binary builtins without declaration or constructor, whose constant
passes `pk`. -/
def primsB (T : Tab) (pk : Kername → Name → Bool) (bs : List BEntry) : Bool :=
  bs.all fun e => ((binOp e.g).isSome || (boolOp e.g).isSome || (decOp e.g).isSome) &&
    (T.P.decl? e.g).isNone &&
    (T.P.ctor? e.g).isNone && pk e.kn e.g

theorem binOp_boolOp {g : Name} {op : Nat → Nat → Bool} (h : boolOp g = some op) :
    binOp g = none := by
  rcases boolOp_some h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

theorem binOp_decOp {g : Name} {op : Nat → Nat → Bool} (h : decOp g = some op) :
    binOp g = none := by
  obtain ⟨rfl, -⟩ := decOp_some h
  rfl

theorem boolOp_decOp {g : Name} {op : Nat → Nat → Bool} (h : decOp g = some op) :
    boolOp g = none := by
  obtain ⟨rfl, -⟩ := decOp_some h
  rfl

theorem primsB_sound {Q : Prog} {lenv : GlobalDeclarations} {iid : InductiveId}
    {cn : InductiveId → Nat → Option Name} {ty : FVarId → Option LcnfProof.Total.RTy}
    {tyd : Name → FVarId → Option LcnfProof.Total.RTy} {pk : Kername → Name → Bool}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ kn fun a b => decV (op a b))
    {bs : List BEntry} (h : primsB ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ pk bs = true) :
    ∀ c ∈ bs.map BEntry.call, CallOK ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none] at h1
  obtain ⟨⟨⟨hop, hd⟩, hc⟩, hk⟩ := h1
  rcases hop with (⟨op, hop⟩ | ⟨op, hop⟩) | ⟨op, hop⟩
  · simp only [BEntry.call, hop, Option.isSome_some]
    exact callOK_prim (withNat_prim hop) hd hc (hpk _ _ _ hk hop)
  · simp only [BEntry.call, binOp_boolOp hop, Option.isSome_none]
    exact callOK_primV (withNat_primB hop) hd hc (hpkB _ _ _ hk hop)
  · simp only [BEntry.call, binOp_decOp hop, Option.isSome_none]
    exact callOK_primV (withNat_primD hop) hd hc (hpkD _ _ _ hk hop)

/-- An instance-head entry: the head `hd` (the value `λ na nb. P #1 #0` of a closed instance
application) of a call of the builtin `g` whose λ□ constant is `kn`. -/
structure HEntry where
  hd : LBTerm
  kn : Kername
  g : Name

def HEntry.call (e : HEntry) : LBTerm × Name × Bool × List Bool :=
  (e.hd, e.g, (binOp e.g).isSome, List.cons true (List.cons true List.nil))

/-- `P` evaluates to the value of `Q` (within `closedFuel`). -/
def sameValB (T : Tab) (P Q : LBTerm) : Bool :=
  match NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv P,
    NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv Q with
  | some u, some u' => teq u u'
  | _, _ => false

theorem sameValB_sound {T : Tab} {P Q : LBTerm} (h : sameValB T P Q = true) :
    ∀ r, LBEval defaultFlags T.lenv P r → LBEval defaultFlags T.lenv Q r := by
  unfold sameValB at h
  split at h
  · rename_i u u' hu hu'
    intro r hr
    have e1 := NaturalModel.LBEvalFuel.lbEvalFuel_sound hu
    have e2 := NaturalModel.LBEvalFuel.lbEvalFuel_sound hu'
    rw [Test.LBEval.deterministic hr e1, teq_sound h]
    exact e2
  · cases h

/-- The instance-head entries: each names a builtin entry of `bs` and is a closed head whose
function evaluates to the value of the builtin's constant. -/
def headsB (T : Tab) (bs : List BEntry) (hs : List HEntry) : Bool :=
  hs.all fun e => bs.any (fun b => decide (b.kn = e.kn) && b.g == e.g) &&
    match headFun? e.hd with
    | some P => closedn 0 P && sameValB T P (.const e.kn)
    | none => false

theorem headsB_sound {T : Tab} (hN : NatOK T) {bs : List BEntry} {hs : List HEntry}
    (hB : ∀ c ∈ bs.map BEntry.call, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2)
    (h : headsB T bs hs = true) :
    ∀ c ∈ hs.map HEntry.call, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true] at h1
  obtain ⟨h1, h2⟩ := h1
  obtain ⟨b, hb, hbe⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbe
  obtain ⟨ek, eg⟩ := hbe
  have hCb := hB b.call (List.mem_map.mpr ⟨b, hb, rfl⟩)
  simp only [BEntry.call] at hCb
  split at h2
  · rename_i P hP
    simp only [Bool.and_eq_true] at h2
    obtain ⟨na, nb', hhd⟩ := headFun?_some hP
    simp only [HEntry.call, hhd]
    rw [ek, eg] at hCb
    exact callOK_head hN h2.1 (sameValB_sound h2.2) rfl hCb
  · cases h2

/-- **The check of a program with builtins** under a plan (`cn`, `cinv`, `bs`, `hs`, `es`). -/
def klCheckN (pk : Kername → Name → Bool) (lenv : GlobalDeclarations) (Q : Prog)
    (iid : InductiveId) (cn : InductiveId → Nat → Option Name)
    (cinv : Name → Option (InductiveId × Nat)) (bs : List BEntry) (hs : List HEntry)
    (es : List Entry) (fuel : Nat) (tb : LBTerm) (f : Name) : Bool :=
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call
  natOKB T && lenvNoFVB lenv && primsB T pk bs && headsB T bs hs && entriesB T cinv fuel C0 es &&
    rootB T cinv fuel (C0 ++ es.map Entry.call) tb f

/-- **Soundness of the check with builtins.** -/
theorem klCheckN_sound {pk : Kername → Name → Bool} {lenv : GlobalDeclarations} {Q : Prog}
    {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {bs : List BEntry} {hs : List HEntry}
    {es : List Entry} {fuel : Nat} {tb : LBTerm} {f : Name}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn fun a b => decV (op a b))
    (h : klCheckN pk lenv Q iid cn cinv bs hs es fuel tb f = true) {n : Nat}
    (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    ∃ k, evalDecl Q.withNat k f = .ok (.nat n) := by
  unfold klCheckN at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h6⟩, h4⟩, h5⟩ := h
  have hN := natOKB_sound (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩) (withNat_succ Q) h1
  have hB := primsB_sound hpk hpkB hpkD h3
  have hH := headsB_sound hN hB h6
  have hBH : ∀ c ∈ bs.map BEntry.call ++ hs.map HEntry.call,
      CallOK ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩ c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hB c hc
    · exact hH c hc
  have hC := entriesB_sound hN (lenvNoFVB_sound h2) es _ h4 hBH
  exact root_sim (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩) hN h5 hC hev

/-- **The root number from the check with builtins**, as `rootNat?_of_klCheck`. -/
theorem rootNat?_of_klCheckN {pk : Kername → Name → Bool} {p : Front.Lcnf.LcnfProg}
    {lenv : GlobalDeclarations} {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {bs : List BEntry} {hs : List HEntry}
    {es : List Entry} {fuel : Nat} {tb : LBTerm}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, (progOfComps (findConst p.pc.decls) p.comps).withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn
        fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, (progOfComps (findConst p.pc.decls) p.comps).withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn
        fun a b => decV (op a b))
    (hk : Front.Lcnf.lcnfCheck p = true)
    (h : klCheckN pk lenv (progOfComps (findConst p.pc.decls) p.comps) iid cn cinv bs hs es fuel
      tb p.f = true)
    {n : Nat} (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    AllProg.rootNat? p = some n := by
  obtain ⟨k, hk'⟩ := klCheckN_sound hpk hpkB hpkD h hev
  simp only [Front.Lcnf.lcnfCheck, Front.Lcnf.lcnfCheckD, Bool.and_eq_true] at hk
  obtain ⟨v, hv⟩ := Front.Lcnf.typedRunOkD_spec hk.2
  have hv' := Keq.evalDecl_ext (Keq.withNat_ext _ _) (Keq.evalDeclT_evalDecl hv)
  have e1 := evalDecl_mono hv' (Nat.le_max_left p.fuel k)
  have e2 := evalDecl_mono hk' (Nat.le_max_right p.fuel k)
  rw [e1] at e2
  cases e2
  unfold AllProg.rootNat?
  rw [hv]

/-! ## The plan with builtins -/

/-- The builtin entries of a program: the binary builtins without LCNF declaration or constructor
whose λ□ constant passes `pk`. -/
def builtinsOf (pk : Kername → Name → Bool) (Q : Prog) : List BEntry :=
  ((List.cons ``Nat.add (List.cons ``Nat.sub (List.cons ``Nat.mul (List.cons ``Nat.pow
    (List.cons ``Nat.div (List.cons ``Nat.mod (List.cons ``Nat.beq (List.cons ``Nat.ble
    (List.cons ``Nat.decEq List.nil))))))))).filter
    fun g => (Q.decl? g).isNone && (Q.ctor? g).isNone && pk (toKername g) g).map
    fun g => ⟨toKername g, g⟩

/-- The closed applications of a term (top-down; not below a closed application). -/
def closedApps : LBTerm → List LBTerm
  | t@(.app u v) => if closedn 0 t && noFV t then List.cons t List.nil else closedApps u ++ closedApps v
  | .lambda _ b => closedApps b
  | .letIn _ b b' => closedApps b ++ closedApps b'
  | .case _ d brs => closedApps d ++ closedAppsB brs
  | .proj _ d => closedApps d
  | .fix defs _ => closedAppsD defs
  | _ => List.nil
where
  closedAppsB : List (List BinderName × LBTerm) → List LBTerm
    | List.nil => List.nil
    | List.cons br brs => closedApps br.2 ++ closedAppsB brs
  closedAppsD : List (@FixDef LBTerm) → List LBTerm
    | List.nil => List.nil
    | List.cons d ds => closedApps d.body ++ closedAppsD ds

/-- The instance heads of a program: the values `λ na nb. P #1 #0` of the closed applications of
the global bodies whose function `P` has the value of a builtin entry's constant. -/
def headsOf (T : Tab) (bs : List BEntry) : List HEntry :=
  let apps := T.lenv.flatMap fun (_, d) => match d with
    | .constantDecl cb => match cb.cst_body with
      | some b => closedApps b
      | none => List.nil
    | _ => List.nil
  apps.foldl (fun acc H =>
    match NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv H with
    | some u => match headFun? u with
      | some P =>
        if acc.any (fun e => teq e.hd u) || !(closedn 0 P) then acc
        else match bs.find? (fun b => sameValB T P (.const b.kn)) with
          | some b => acc ++ List.cons ⟨u, b.kn, b.g⟩ List.nil
          | none => acc
      | none => acc
    | none => acc) List.nil

/-- The plan of a program with the builtin entries `bs` (`mkPlan` over `Q.withNat`, the calls of
`bs` before the declarations). -/
def mkPlanN (lenv : GlobalDeclarations) (Q : Prog) (iid : InductiveId) (comps : List Component)
    (bs : List BEntry) (hs : List HEntry) (fuel : Nat) : Plan :=
  let cn := cnOf lenv
  let cinv := cinvOf lenv
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩
  let cands := candidates lenv comps
  let (es, rest) := planEntries T cinv fuel (bs.map BEntry.call ++ hs.map HEntry.call)
    (cands.length + 1) List.nil cands none
  let rejected := (rest.map (·.g)).filter fun g => !(es.any (·.g == g))
  ⟨cn, cinv, es, rejected.eraseDups⟩

end LcnfProof.KlSim
