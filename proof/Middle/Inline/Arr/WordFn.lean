import Middle.Feat.UInt.Family
import Middle.M4.Prims
import Middle.Inline.Hyd.Rel

/-!
# The operations on machine words as λpure functions on numbers

The run-time system has no code on objects for `UInt8.add` and the like. `wops` has one function for each such operation of the table `natOps`, for all
five types: `ins` is a straight-line program over the builtins on `Nat`, with every remainder of the meaning of the operation. So the function computes the
builtin for all numbers, also for those that are not below `2 ^ w`.

* `WOp`: an operation with its program, `WOp.val`: what this computes, `WOp.decl`: the declaration.
* **`wops_ok`**: `val` is the meaning of the builtin.
* **`fn_run`**: a call of the declaration returns `val`.
-/

open Lean Lean.Compiler.LCNF
open AsmNat
open Middle.Feat.UInt

namespace Middle.Inline.Arr.Words

open LcnfProof (Res)
open LcnfProof.Impure
open LcnfProof.PassB.N (natPrimsB gI builtinRes natPrimsB_op numOf?)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.Inline.Hyd (T TL)

/-! ## Straight-line programs -/

/-- The builtins on two numbers that the programs use. -/
inductive Bop
  | add | sub | mul | div | mod | land | lor | xor | shl | shr
  deriving DecidableEq, Repr

def Bop.name : Bop → Name
  | .add => ``Nat.add | .sub => ``Nat.sub | .mul => ``Nat.mul | .div => ``Nat.div | .mod => ``Nat.mod
  | .land => ``Nat.land | .lor => ``Nat.lor | .xor => ``Nat.xor | .shl => ``Nat.shiftLeft | .shr => ``Nat.shiftRight

def Bop.f : Bop → Nat → Nat → Nat
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b | .div, a, b => a / b | .mod, a, b => a % b
  | .land, a, b => a &&& b | .lor, a, b => a ||| b | .xor, a, b => a ^^^ b | .shl, a, b => a <<< b | .shr, a, b => a >>> b

/-- The comparisons. -/
inductive Cop
  | eq | lt | le
  deriving DecidableEq, Repr

def Cop.name : Cop → Name
  | .eq => ``Nat.decEq | .lt => ``Nat.decLt | .le => ``Nat.decLe
def Cop.f : Cop → Nat → Nat → Bool
  | .eq, a, b => a == b | .lt, a, b => decide (a < b) | .le, a, b => decide (a ≤ b)

/-- One step. It adds a number at the end of the list of numbers; `i` and `j` are positions in it. -/
inductive Ins
  | lit (n : Nat)
  | op (b : Bop) (i j : Nat)
  deriving DecidableEq, Repr

def Ins.val (xs : List Nat) : Ins → Nat
  | .lit n => n
  | .op b i j => b.f (xs.getD i 0) (xs.getD j 0)

def runI : List Ins → List Nat → List Nat
  | [], xs => xs
  | i :: k, xs => runI k (xs ++ [i.val xs])

/-- An operation on words: its name, the number of arguments, the steps, and the comparison at the end, of the numbers 3 and 4. -/
structure WOp where
  name : Name
  ar : Nat
  ins : List Ins
  cmp : Option Cop

def WOp.val (o : WOp) (xs : List Nat) : Nat :=
  let ys := runI o.ins xs
  match o.cmp with
  | none => ys.getLastD 0
  | some c => if c.f (ys.getD 3 0) (ys.getD 4 0) then 1 else 0

/-- The operations of the type `t` with `w` bits. The first steps reduce the arguments modulo `2 ^ w`. -/
def wopsAt (t : Name) (w : Nat) : List WOp :=
  let one (s : String) (k : List Ins) : WOp := ⟨.str t s, 1, .lit (2 ^ w) :: .op .mod 0 1 :: k, none⟩
  let two (s : String) (k : List Ins) (c : Option Cop) : WOp := ⟨.str t s, 2, .lit (2 ^ w) :: .op .mod 0 2 :: .op .mod 1 2 :: k, c⟩;
  [one "ofNat" .nil, one "toNat" .nil,
   two "add" [.op .add 3 4, .op .mod 5 2] none,
   two "sub" [.op .sub 2 4, .op .add 5 3, .op .mod 6 2] none,
   two "mul" [.op .mul 3 4, .op .mod 5 2] none,
   two "div" [.op .div 3 4] none,
   two "mod" [.op .mod 3 4] none,
   two "land" [.op .land 3 4] none,
   two "lor" [.op .lor 3 4] none,
   two "xor" [.op .xor 3 4] none,
   two "shiftLeft" [.lit w, .op .mod 4 5, .op .shl 3 6, .op .mod 7 2] none,
   two "shiftRight" [.lit w, .op .mod 4 5, .op .shr 3 6] none,
   one "complement" [.lit 1, .op .sub 1 3, .op .sub 4 2],
   one "neg" [.op .sub 1 2, .op .mod 3 1],
   two "decEq" .nil (some .eq), two "decLt" .nil (some .lt), two "decLe" .nil (some .le)]

/-- The types with their widths. -/
def wtys : List (Name × Nat) := [(`UInt8, 8), (`UInt16, 16), (`UInt32, 32), (`UInt64, 64), (`USize, 64)]

/-- **The operations on machine words.** -/
def wops : List WOp := wtys.flatMap fun q => wopsAt q.1 q.2

/-! ## They compute the builtins -/

/-- `val` is the meaning of the builtin with the name of the operation. -/
def WOp.OK (o : WOp) : Prop :=
  ∃ op : NatOp, natPrimsB o.name = some (o.ar, gI op) ∧ op.ar = o.ar ∧ ∀ xs, xs.length = o.ar → builtinRes (op.f xs) = .num (o.val xs)

theorem red2 {w : Nat} (hw : w ≤ 64) (x : Nat) : x % w64 % 2 ^ w = x % 2 ^ w := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hw)

theorem ok_of {t : Name} {w : Nat} (hT : TableIn t w) (k : Nat) {o : WOp} {op₀ : NatOp} (h : (uintOpsAt t w)[k]? = some op₀)
    (hn : op₀.name = o.name) (ha : op₀.ar = o.ar) (hv : ∀ xs, xs.length = o.ar → builtinRes (op₀.f xs) = .num (o.val xs)) : o.OK := by
  obtain ⟨op, hm, h1, h2, h3⟩ := hT op₀ (List.mem_of_getElem? h)
  exact ⟨op, by rw [← hn, ← h1, natPrimsB_op op hm, h2, ha], h2.trans ha, fun xs hl => by rw [h3]; exact hv xs hl⟩

theorem all1 {P : List Nat → Prop} (h : ∀ x, P [x]) : ∀ xs : List Nat, xs.length = 1 → P xs
  | [x], _ => h x
theorem all2 {P : List Nat → Prop} (h : ∀ x y, P [x, y]) : ∀ xs : List Nat, xs.length = 2 → P xs
  | [x, y], _ => h x y

theorem wopsAt_ok {t : Name} {w : Nat} (hw : w ≤ 64) (hT : TableIn t w) : ∀ o ∈ wopsAt t w, o.OK := by
  intro o ho
  have r := red2 hw
  simp only [wopsAt, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_of hT 0 rfl rfl rfl (all1 fun x => congrArg IVal.num (r x))
  · exact ok_of hT 1 rfl rfl rfl (all1 fun x => congrArg IVal.num (r x))
  · exact ok_of hT 2 rfl rfl rfl (all2 fun x y => congrArg IVal.num (congr (congrArg (fun a b => (a + b) % 2 ^ w) (r x)) (r y)))
  · exact ok_of hT 3 rfl rfl rfl (all2 fun x y => congrArg IVal.num (congr (congrArg (fun a b => (2 ^ w - b + a) % 2 ^ w) (r x)) (r y)))
  · exact ok_of hT 4 rfl rfl rfl (all2 fun x y => congrArg IVal.num (congr (congrArg (fun a b => a * b % 2 ^ w) (r x)) (r y)))
  · exact ok_of hT 5 rfl rfl rfl (all2 fun x y => congrArg IVal.num (congr (congrArg (fun a b => a / b) (r x)) (r y)))
  · exact ok_of hT 6 rfl rfl rfl (all2 fun x y => congrArg IVal.num (congr (congrArg (fun a b => a % b) (r x)) (r y)))
  · exact ok_of hT 7 rfl rfl rfl (all2 fun x y => congrArg IVal.num (congr (congrArg (fun a b => a &&& b) (r x)) (r y)))
  · exact ok_of hT 8 rfl rfl rfl (all2 fun x y => congrArg IVal.num (congr (congrArg (fun a b => a ||| b) (r x)) (r y)))
  · exact ok_of hT 9 rfl rfl rfl (all2 fun x y => congrArg IVal.num (congr (congrArg (fun a b => a ^^^ b) (r x)) (r y)))
  · exact ok_of hT 10 rfl rfl rfl (all2 fun x y => congrArg IVal.num (congr (congrArg (fun a b => a <<< (b % w) % 2 ^ w) (r x)) (r y)))
  · exact ok_of hT 11 rfl rfl rfl (all2 fun x y => by
      have h : (x % w64 % 2 ^ w) >>> (y % w64 % 2 ^ w % w) = (x % 2 ^ w) >>> (y % 2 ^ w % w) := by rw [r, r]
      exact congrArg IVal.num h)
  · exact ok_of hT 12 rfl rfl rfl (all1 fun x => congrArg IVal.num (congrArg (fun a => 2 ^ w - 1 - a) (r x)))
  · exact ok_of hT 13 rfl rfl rfl (all1 fun x => congrArg IVal.num (congrArg (fun a => (2 ^ w - a) % 2 ^ w) (r x)))
  · exact ok_of hT 14 rfl rfl rfl (all2 fun x y => congrArg IVal.num
      (congr (congrArg (fun a b => if (a == b) = true then 1 else 0) (r x)) (r y)))
  · exact ok_of hT 15 rfl rfl rfl (all2 fun x y => congrArg IVal.num
      (congr (congrArg (fun a b => if decide (a < b) = true then 1 else 0) (r x)) (r y)))
  · exact ok_of hT 16 rfl rfl rfl (all2 fun x y => congrArg IVal.num
      (congr (congrArg (fun a b => if decide (a ≤ b) = true then 1 else 0) (r x)) (r y)))

/-- **Every function computes its builtin**, for all numbers. -/
theorem wops_ok : ∀ o ∈ wops, o.OK := by
  intro o ho
  simp only [wops, wtys, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at ho
  rcases ho with h | h | h | h | h
  · exact wopsAt_ok (by decide) tableIn_u8 o h
  · exact wopsAt_ok (by decide) tableIn_u16 o h
  · exact wopsAt_ok (by decide) tableIn_u32 o h
  · exact wopsAt_ok (by decide) tableIn_u64 o h
  · exact wopsAt_ok (by decide) tableIn_us o h

/-! ## The declarations -/

/-- The name of the function for the builtin `f`. -/
def wf (f : Name) : Name := .str f "nat"
theorem wf_inj {f g : Name} (h : wf f = wf g) : f = g := by cases h; rfl

/-- The variable for the number at position `i`. -/
def xv (i : Nat) : FVarId := ⟨.num `passB.word i⟩
theorem xv_inj {i j : Nat} (h : xv i = xv j) : i = j := by cases h; rfl

def letX (i : Nat) (ty : Lean.Expr) (v : LetValue .impure) : LetDecl .impure := { fvarId := xv i, binderName := `x, type := ty, value := v }
def tob : Lean.Expr := LcnfProof.PassB.tobjTy

/-- A variable for `2 ^ 32`, beside the number at position `i`. -/
def yv (i : Nat) : FVarId := ⟨.num `passB.half i⟩
theorem yv_ne {i j : Nat} : xv i ≠ yv j := by simp [xv, yv]

/-- The code of one step, before the code `k`; `l` is the number of variables so far. The emitter has no literal of `2 ^ 64`, the modulus of the words with
64 bits, so this one is a product. -/
def Ins.code (l : Nat) (i : Ins) (k : Code .impure) : Code .impure := match i with
  | .lit n => if n = 2 ^ 32 * 2 ^ 32 then
      .let { letX l tob (.lit (.nat (2 ^ 32))) with fvarId := yv l } (.let (letX l tob (.fap ``Nat.mul #[.fvar (yv l), .fvar (yv l)])) k)
    else .let (letX l tob (.lit (.nat n))) k
  | .op b i j => .let (letX l tob (.fap b.name #[.fvar (xv i), .fvar (xv j)])) k

/-- The constructor of `Bool` in an alternative, as `toImpure` writes it. -/
def boolInfo (b : Bool) : CtorInfo :=
  { name := if b then ``Bool.true else ``Bool.false, cidx := if b then 1 else 0, size := 0, usize := 0, ssize := 0 }

/-- The number 0 or 1 as an object, for the result of a comparison. -/
def boolAlt (b : Bool) (i : Nat) : Alt .impure :=
  .ctorAlt (boolInfo b) (.let (letX i tob (.lit (.nat (if b then 1 else 0)))) (.return (xv i)))

/-- The code from the steps; `l` is the number of variables so far. -/
def codeI (c : Option Cop) : List Ins → Nat → Code .impure
  | i :: k, l => i.code l (codeI c k (l + 1))
  | [], l => match c with
    | none => .return (xv (l - 1))
    | some c => .let (letX l (.const `UInt8 []) (.fap c.name #[.fvar (xv 3), .fvar (xv 4)]))
        (.cases ⟨`UInt8, tob, xv l, #[boolAlt false (l + 1), boolAlt true (l + 1)]⟩)

/-- **The declaration of an operation.** -/
def WOp.decl (o : WOp) : Decl .impure := LcnfProof.PassB.mkDecl (wf o.name) ((List.range o.ar).map xv) (codeI o.cmp o.ins o.ar)

/-! ## A run of a declaration -/

/-- The program has the builtins on `Nat`. -/
def HasNat (P : IProg) : Prop := (∀ b : Bop, P.decl? b.name = none) ∧ (∀ c : Cop, P.decl? c.name = none) ∧ P.prim? = natPrimsB

variable {P : IProg}

theorem bop_run (hP : HasNat P) (b : Bop) (x y n : Nat) : callDecl P (n + 1) b.name [.num x, .num y] = .ok (.num (b.f x y)) := by
  obtain ⟨op, h1, h2, h3⟩ : ∃ op : NatOp, natPrimsB b.name = some (2, gI op) ∧ op.ar = 2 ∧ op.f [x, y] = .nat (b.f x y) := by
    cases b
    · exact ⟨opAdd, rfl, rfl, rfl⟩
    · exact ⟨opSub, rfl, rfl, rfl⟩
    · exact ⟨opMul, rfl, rfl, rfl⟩
    · exact ⟨opDiv, rfl, rfl, rfl⟩
    · exact ⟨opMod, rfl, rfl, rfl⟩
    · exact ⟨opLand, rfl, rfl, rfl⟩
    · exact ⟨opLor, rfl, rfl, rfl⟩
    · exact ⟨opXor, rfl, rfl, rfl⟩
    · exact ⟨opShiftLeft, rfl, rfl, rfl⟩
    · exact ⟨opShiftRight, rfl, rfl, rfl⟩
  have h4 := LcnfProof.PassB.N.gI_num op [x, y] h2.symm
  simp only [List.map_cons, List.map_nil, h3, builtinRes] at h4
  simp only [callDecl, hP.1 b, hP.2.2, h1, List.length_cons, List.length_nil, beq_self_eq_true, ite_true, h4]
  rfl

theorem cop_run (hP : HasNat P) (c : Cop) (x y n : Nat) :
    callDecl P (n + 1) c.name [.num x, .num y] = .ok (.num (if c.f x y then 1 else 0)) := by
  obtain ⟨op, h1, h2, h3⟩ : ∃ op : NatOp, natPrimsB c.name = some (2, gI op) ∧ op.ar = 2 ∧ op.f [x, y] = .dec (c.f x y) := by
    cases c
    · exact ⟨opDecEq, rfl, rfl, rfl⟩
    · exact ⟨opDecLt, rfl, rfl, rfl⟩
    · exact ⟨opDecLe, rfl, rfl, rfl⟩
  have h4 := LcnfProof.PassB.N.gI_num op [x, y] h2.symm
  simp only [List.map_cons, List.map_nil, h3, builtinRes] at h4
  simp only [callDecl, hP.2.1 c, hP.2.2, h1, List.length_cons, List.length_nil, beq_self_eq_true, ite_true, h4]
  rfl

/-- The variables have the numbers of the list. -/
def XE (ρ : IEnv) (xs : List Nat) : Prop := ∀ i x, xs[i]? = some x → ρ.find? (xv i) = some (.num x)

theorem XE.snoc {ρ : IEnv} {xs : List Nat} (h : XE ρ xs) (y : Nat) : XE ((xv xs.length, .num y) :: ρ) (xs ++ [y]) := by
  intro i x hx
  by_cases e : i = xs.length
  · subst e
    rw [List.getElem?_concat_length] at hx
    cases hx; exact find?_cons_eq
  · have hi : i < xs.length := by
      have := (List.getElem?_eq_some_iff.1 hx).1
      simp at this; omega
    rw [find?_cons_ne fun h' => e (xv_inj h').symm]
    rw [List.getElem?_append_left hi] at hx
    exact h i x hx

/-- The steps read numbers that are there. -/
def Ins.okB (l : Nat) : Ins → Bool
  | .lit _ => true
  | .op _ i j => decide (i < l) && decide (j < l)
def okI (c : Option Cop) : List Ins → Nat → Bool
  | i :: k, l => i.okB l && okI c k (l + 1)
  | [], l => match c with
    | none => decide (0 < l)
    | some _ => decide (4 < l)

theorem XE.getD {ρ : IEnv} {xs : List Nat} (h : XE ρ xs) {i : Nat} (hi : i < xs.length) : ρ.find? (xv i) = some (.num (xs.getD i 0)) :=
  h i _ (by simp [List.getD, List.getElem?_eq_getElem hi])

theorem args2 {ρ : IEnv} {xs : List Nat} (h : XE ρ xs) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    (#[Arg.fvar (xv i), Arg.fvar (xv j)] : Array (Arg .impure)).toList.mapM (argVal ρ) = .ok [.num (xs.getD i 0), .num (xs.getD j 0)] := by
  simp only [List.mapM_cons, List.mapM_nil, argVal, h.getD hi, h.getD hj]; rfl

/-- One step puts its number at the end of the list. -/
theorem ins_run (hP : HasNat P) {i : Ins} {xs : List Nat} {ρ : IEnv} (h : XE ρ xs) (ho : i.okB xs.length = true) {k : Code .impure} {v : IVal}
    (hk : ∀ ρ', XE ρ' (xs ++ [i.val xs]) → T P ρ' k v) : T P ρ (i.code xs.length k) v := by
  cases i with
  | lit n =>
    simp only [Ins.code]
    split
    · rename_i hn
      have hy : XE ((yv xs.length, .num (2 ^ 32)) :: ρ) xs := fun i x hx => by
        rw [find?_cons_ne fun h' => yv_ne h'.symm]
        exact h i x hx
      refine T.let (d := { letX xs.length tob (.lit (.nat (2 ^ 32))) with fvarId := yv xs.length }) ⟨1, rfl⟩ ?_
      refine T.let (d := letX xs.length tob (.fap ``Nat.mul #[.fvar (yv xs.length), .fvar (yv xs.length)])) (v := .num (2 ^ 32 * 2 ^ 32)) ⟨2, ?_⟩ ?_
      · have ha : (#[Arg.fvar (yv xs.length), Arg.fvar (yv xs.length)] : Array (Arg .impure)).toList.mapM
            (argVal ((yv xs.length, IVal.num (2 ^ 32)) :: ρ)) = .ok [.num (2 ^ 32), .num (2 ^ 32)] := by
          simp only [List.mapM_cons, List.mapM_nil, argVal, find?_cons_eq]; rfl
        have hl : litVal (LitValue.nat (2 ^ 32)) = IVal.num (2 ^ 32) := rfl
        simp only [letX, evalLet, argVals, hl]
        rw [ha]
        exact bop_run hP .mul _ _ 0
      · exact hk _ (hn ▸ hy.snoc _)
    · exact T.let (d := letX xs.length tob _) ⟨1, rfl⟩ (hk _ (h.snoc _))
  | op b i j =>
    simp only [Ins.okB, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine T.let (d := letX xs.length tob _) ⟨2, ?_⟩ (hk _ (h.snoc _))
    simp only [letX, evalLet, argVals]
    rw [args2 h ho.1 ho.2]
    exact bop_run hP b _ _ 0

theorem codeI_run (hP : HasNat P) (c : Option Cop) : ∀ (k : List Ins) (xs : List Nat) (ρ : IEnv), XE ρ xs → okI c k xs.length = true →
    T P ρ (codeI c k xs.length) (.num (match c with
      | none => (runI k xs).getLastD 0
      | some c => if c.f ((runI k xs).getD 3 0) ((runI k xs).getD 4 0) then 1 else 0))
  | i :: k, xs, ρ, h, ho => by
    simp only [okI, Bool.and_eq_true] at ho
    refine ins_run hP h ho.1 fun ρ' h' => ?_
    have h2 := codeI_run hP c k (xs ++ [i.val xs]) ρ' h' (by simpa using ho.2)
    rwa [List.length_append] at h2
  | [], xs, ρ, h, ho => by
    cases c with
    | none =>
      simp only [okI, decide_eq_true_eq] at ho
      refine T.return ?_
      rw [h.getD (by omega)]
      simp only [runI]
      congr 2
      cases xs with
      | nil => cases ho
      | cons x xs => simp [List.getLastD, List.getLast_eq_getElem, List.getD]
    | some c =>
      simp only [okI, decide_eq_true_eq] at ho
      have h1 : TL P ρ (.fap c.name #[.fvar (xv 3), .fvar (xv 4)]) (.num (if c.f (xs.getD 3 0) (xs.getD 4 0) then 1 else 0)) := by
        refine ⟨2, ?_⟩
        simp only [evalLet, argVals]
        rw [args2 h (by omega) (by omega)]
        exact cop_run hP c _ _ 0
      have hr : ∀ (b : Bool) (ρ' : IEnv), T P ρ' (.let (letX (xs.length + 1) tob (.lit (.nat (if b then 1 else 0)))) (.return (xv (xs.length + 1))))
          (.num (if b then 1 else 0)) := fun b ρ' =>
        T.let (d := letX (xs.length + 1) tob _) ⟨1, rfl⟩ (T.return find?_cons_eq)
      have hc : ∀ (b : Bool) (ρ' : IEnv), ρ'.find? (xv xs.length) = some (.num (if b then 1 else 0)) →
          T P ρ' (.cases ⟨`UInt8, tob, xv xs.length, #[boolAlt false (xs.length + 1), boolAlt true (xs.length + 1)]⟩)
            (.num (if b then 1 else 0)) := fun b ρ' hb => by
        cases b with
        | true => exact T.cases (t := 1) hb rfl rfl (hr true _)
        | false => exact T.cases (t := 0) hb rfl rfl (hr false _)
      exact T.let (d := letX xs.length (.const `UInt8 []) _) h1 (hc _ _ find?_cons_eq)

theorem wops_okI : ∀ o ∈ wops, okI o.cmp o.ins o.ar = true := by decide
theorem wops_ar : ∀ o ∈ wops, o.ar = 1 ∨ o.ar = 2 := by decide

/-- **A call of the function returns what the builtin returns.** -/
theorem fn_run (hP : HasNat P) {o : WOp} (ho : o ∈ wops) (hd : P.decl? (wf o.name) = some o.decl) {vs : List IVal} {v : IVal}
    {ar : Nat} {g : List IVal → Option IVal} (hp : natPrimsB o.name = some (ar, g)) (hg : g vs = some v) :
    ∃ m, callDecl P m (wf o.name) vs = .ok v := by
  obtain ⟨op, h1, h2, h3⟩ := wops_ok o ho
  cases h1.symm.trans hp
  simp only [gI] at hg
  split at hg
  · rename_i hl
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hg
    obtain rfl := Middle.M4.mapM_numOf_eq hx
    have hl : xs.length = o.ar := by simpa [h2] using hl
    rw [h3 xs hl]
    have hE : XE (bindParams [] ((List.range o.ar).map xv) (xs.map .num)) xs := by
      rcases wops_ar o ho with ha | ha
      · match xs, hl.trans ha with
        | [x], _ =>
          rw [ha]
          intro i y hy
          match i, hy with
          | 0, hy => cases hy; rfl
      · match xs, hl.trans ha with
        | [x, x'], _ =>
          rw [ha]
          intro i y hy
          match i, hy with
          | 0, hy => cases hy; rfl
          | 1, hy => cases hy; rfl
    obtain ⟨m, h4⟩ := codeI_run hP o.cmp o.ins xs _ hE (by rw [hl]; exact wops_okI o ho)
    refine ⟨m + 1, ?_⟩
    have hs : (o.decl.params.size == (xs.map IVal.num).length) = true := by simp [WOp.decl, LcnfProof.PassB.mkDecl, hl]
    have hps : declParams o.decl = (List.range o.ar).map xv := by
      simp [declParams, WOp.decl, LcnfProof.PassB.mkDecl, LcnfProof.PassB.mkParam, Function.comp_def]
    rw [hl] at h4
    simp only [callDecl, hd, hs, hps, ite_true]
    exact h4
  · cases hg

end Middle.Inline.Arr.Words
