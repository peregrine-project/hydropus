import Middle.E2E.DecUseLib

/-!
# Test: closed goals decided by one run of their own compiled term

Run from `proof/Middle` after `lake build Middle.E2E.DecUseLib`: `lake env lean ../../tests/usage/DecUse.lean`. No library module imports this file.
`tower` is a premise of the model and is not proved here. The other axioms of a theorem are three checks by compiled code, one run, and the assumption
`axFits` that the model of the run returns too. No option is set: Lean proves the theorems in threads of their own.
-/
namespace DecUse
open Hydropus.IO.Word

axiom tower : Tower.{0}

/-- `sortedC` without a certificate. -/
def sorted (n : Nat) : Nat := go (srt (table n .nil)) 7

theorem sorted_use: sorted 400 = 36539 := by compiled_decide tower
-- the axioms of the use, and no other besides `tower` and those of Lean
run_elab do
  let own := (← Lean.collectAxioms ``sorted_use).filter fun a => !#[``propext, ``Classical.choice, ``Quot.sound, ``tower].contains a
  let names := own.map fun a => (a.getString!.takeWhile (· != '_')).toString
  unless names.qsort (· < ·) == #["axClass", "axFits", "axOut", "axRun", "axSource"] do throwError "other axioms: {own}"
theorem test_use : ¬ (sorted 5 = 3) ∧ 17 / 5 < 4 := by compiled_decide tower
-- one run for all; the check of the module took 77 s for eight such goals when it ran the counting passes without their fast form
theorem many_use : ((1 < 2 ∧ sorted 5 ≠ 3) ∧ sorted 7 ≠ 3 ∧ sorted 8 ≠ 3) ∧ sorted 9 ≠ 3 ∧ sorted 10 ≠ 3 ∧ sorted 11 ≠ 3 ∧ sorted 12 ≠ 3 ∧ sorted 13 ≠ 3 ∧
  sorted 6 ≠ 3 := by compiled_decide tower
run_elab do
  let runs := (← Lean.collectAxioms ``many_use).filter fun a => a.getString! == "axRun"
  unless runs.size == 1 do throwError "{runs.size} runs"
/-- error: compiled_decide: the goal is false -/
#guard_msgs in example : sorted 5 = 3 := by compiled_decide tower
/-- error: compiled_decide: the goal is false -/
#guard_msgs in example : 1 < 2 ∧ sorted 5 = 3 ∧ 2 < 3 := by compiled_decide tower
/-- error: compiled_decide: outside the class: `List.length` is polymorphic -/
#guard_msgs in example : (List.cons 1 .nil).length = 1 := by compiled_decide tower
-- the kernel does not evaluate the goal: with `decide +kernel` it needs seconds at 400
theorem large_use : sorted 3000 = 34957 := by compiled_decide tower

/-- A changed argument `a + 1` beside the structural one. -/
def count : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => count n (a + 1)
theorem count_use : count 50 3 = 53 := by compiled_decide tower

/-! ## Recursion on a measure in `ℕ`

The program has a function by recursion on fuel, and Lean proves from the decreasing proofs that the fuel is enough. -/

theorem less {n : Nat} (h : ¬ n < 2) : n - 2 < n := Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_of_not_lt h)) Nat.zero_lt_two
def half (n : Nat) : Nat := if h : n < 2 then 0 else half (n - 2) + 1
termination_by n
decreasing_by exact less h
theorem half_use : half 2001 = 1000 := by compiled_decide tower
/-- error: compiled_decide: the goal is false -/
#guard_msgs in example : half 2001 = 1001 := by compiled_decide tower
-- a measure that is no argument, and a decreasing proof by a tactic
def up (i n : Nat) : Nat := if i < n then i + up (i + 1) n else 0
termination_by n - i
theorem up_use : up 0 1000 = 499500 ∧ Nat.gcd 1071 462 = 21 := by compiled_decide tower
@[compiled] def halfC (n : Nat) : Nat := half n
theorem halfC_use : halfC 2001 = 1000 ∧ halfC 7 = 3 := by compiled_decide tower
def halves (n : Nat) : Nat × Nat := if n < 2 then (n, 0) else let p := halves (n - 2); (p.2, p.1 + 1)
termination_by n
theorem halves_use : (halves 9).1 + (halves 9).2 = 5 := by compiled_decide tower
-- a `match` on the arguments: with the decreasing proofs in the program (1112 declarations) the check of the class did not end in 9 minutes
def len : List Nat → Nat | .nil => 0 | .cons _ l => len l + 1
def merge (a b : List Nat) : List Nat := match a, b with
  | .nil, b => b
  | a, .nil => a
  | .cons x a, .cons y b => if x ≤ y then .cons x (merge a (.cons y b)) else .cons y (merge (.cons x a) b)
termination_by len a + len b
decreasing_by all_goals simp [len]
def weigh : List Nat → Nat | .nil => 0 | .cons x l => x + 2 * weigh l
theorem merge_use : weigh (merge (.cons 1 (.cons 4 .nil)) (.cons 2 (.cons 3 .nil))) = 49 := by compiled_decide tower
-- the measure is a part of the program
def skip (l : List Nat) : Nat := match l with | .nil => 0 | .cons x .nil => x | .cons x (.cons _ l) => x + skip (.cons x l)
termination_by l.length
/-- error: compiled_decide: outside the class: `List.length` is polymorphic -/
#guard_msgs in example : skip (.cons 1 (.cons 2 .nil)) = 2 := by compiled_decide tower
def ack (m n : Nat) : Nat := if m = 0 then n + 1 else if n = 0 then ack (m - 1) 1 else ack (m - 1) (ack m (n - 1))
termination_by (m, n)
/-- error: compiled_decide: the recursion of `DecUse.ack` is not structural, and not on a measure in ℕ -/
#guard_msgs in example : ack 2 3 = 9 := by compiled_decide tower
-- other reasons for a refusal, all on a measure in `ℕ`
mutual
def even (n : Nat) : Bool := if n = 0 then true else odd (n - 1)
termination_by n
def odd (n : Nat) : Bool := if n = 0 then false else even (n - 1)
termination_by n
end
/-- error: compiled_decide: the recursion of `DecUse.even` is mutual -/
#guard_msgs in example : even 4 = true := by compiled_decide tower
/-- error: compiled_decide: the recursion of `DecUse.odd` is mutual -/
#guard_msgs in example : odd 3 = true := by compiled_decide tower
structure In₁ where (n : Nat)
structure In₂ where (a : In₁)
structure In₃ where (a : In₂)
structure In₄ where (a : In₃)
def deep (n : Nat) : In₄ := if n = 0 then ⟨⟨⟨⟨7⟩⟩⟩⟩ else deep (n - 1)
termination_by n
/-- error: compiled_decide: the recursion of `DecUse.deep` has the result type In₄, for which the tactic finds no value -/
#guard_msgs in example : (deep 4).a.a.a.n = 7 := by compiled_decide tower
def below (n : Nat) : Fin (n + 1) := if h : n = 0 then ⟨0, Nat.succ_pos _⟩ else ⟨(below (n - 1)).val, by omega⟩
termination_by n
/-- error: compiled_decide: the recursion of `DecUse.below` has a result type that depends on the arguments: Fin (n + 1) -/
#guard_msgs in example : (below 4).val = 0 := by compiled_decide tower

/-! ## Types of the user -/

inductive Color | red | green | blue
def code (c : Color) : Nat := match c with | .red => 1 | .green => 2 | .blue => 3
def turn : Nat → Color → Color
  | 0, c => c
  | n + 1, c => turn n (match c with | .red => .green | .green => .blue | .blue => .red)
theorem color_use : code (turn 1000 .red) = 2 := by compiled_decide tower
def codes : List Color → Nat
  | .nil => 0
  | .cons c l => code c + codes l
theorem list_use : codes (.cons .red (.cons .blue .nil)) = 4 ∧ (codes .nil = 1 ∨ codes .nil ≤ 0) := by compiled_decide tower

theorem tree_use : (fill 500 .leaf).size = 500 ∧ (fill 500 .leaf).member 3 = false ∧ (fill 500 .leaf).member 856 = true := by compiled_decide tower
-- in a definition, without threads, and with the premise as a hypothesis
def tree_def : { n : Nat // (fill 5 .leaf).size = n } := ⟨5, by compiled_decide tower⟩
set_option Elab.async false in
theorem tree_sync (ht : Tower.{0}) : (fill 5 .leaf).size = 5 := by compiled_decide ht
/-- error: compiled_decide: the goal is not closed -/
#guard_msgs in example (n : Nat) : n = n := by compiled_decide tower

/-- Terms with a color; the recursive fields are the last ones, and a function has an accumulator. -/
inductive Term | var (x : Nat) | app (c : Color) (l r : Term)
def Term.sum : Term → Nat → Nat
  | .var x, n => x + n
  | .app c l r, n => l.sum (r.sum (code c + n))
def terms : Nat → Term
  | 0 => .var 1
  | n + 1 => .app .blue (terms n) (.app .red (.var n) (terms n))
theorem term_use : (terms 10).sum 0 = 6129 := by compiled_decide tower

/-! ### Types with parameters -/

universe u v
/-- Search trees with elements of any type; the recursive fields are the last ones. -/
inductive PTree (α : Type u) | leaf | node (x : α) (l r : PTree α)
def PTree.insert (a : Nat) : PTree Nat → PTree Nat
  | .leaf => .node a .leaf .leaf
  | .node x l r => if a < x then .node x (l.insert a) r else if x < a then .node x l (r.insert a) else .node x l r
def PTree.size : PTree Nat → Nat
  | .leaf => 0
  | .node _ l r => l.size + r.size + 1
def pfill : Nat → PTree Nat → PTree Nat
  | 0, t => t
  | n + 1, t => pfill n (t.insert ((n * 7919) % 1009))
theorem ptree_use : (pfill 500 .leaf).size = 500 := by compiled_decide tower
-- the parameter is such a type too, a list, or a type of the user
def sizes : PTree (PTree Nat) → Nat | .leaf => 0 | .node x l r => sizes l + x.size + sizes r
def lens : PTree (List Color) → Nat | .leaf => 0 | .node x l r => lens l + codes x + lens r
def trues : PTree Bool → Nat | .leaf => 0 | .node x l r => trues l + (if x = true then 1 else 0) + trues r
theorem params_use : sizes (.node (.node 3 .leaf .leaf) .leaf .leaf) = 1 ∧ lens (.node (.cons .red .nil) .leaf .leaf) = 1 ∧
  trues (.node false (.node true .leaf .leaf) .leaf) = 1 := by compiled_decide tower
def find (k : Nat) : List (Nat × Nat) → Option Nat
  | .nil => .none
  | .cons (a, b) l => if a = k then .some b else find k l
def get (o : Option Nat) : Nat := match o with | .none => 0 | .some n => n
def pick (s : Sum Nat Bool) : Nat := match s with | .inl a => a | .inr b => if b = true then 1 else 0
theorem pairs_use : get (find 2 (.cons (1, 5) (.cons (2, 7) .nil))) = 7 ∧ pick (.inr true) = 1 := by compiled_decide tower
/-- Two parameters at two levels. -/
inductive Alt (α : Type u) (β : Type v) | nil | cons (a : α) (b : β) (l : Alt α β)
def Alt.sum : Alt Nat Bool → Nat → Nat
  | .nil, n => n
  | .cons a b l, n => l.sum (if b = true then a + n else n)
structure Point where
  (x y : Nat)
def Point.flip (p : Point) : Point := { x := p.y, y := p.x }
def flips : Nat → Point → Point | 0, p => p | n + 1, p => flips n p.flip
theorem alt_use : Alt.sum (.cons 3 true (.cons 4 false (.cons 5 true .nil))) 0 = 8 ∧ (flips 3 ⟨3, 4⟩).x = 4 := by compiled_decide tower
inductive Mid (α : Type) | leaf | node (l : Mid α) (x : α) (r : Mid α)
def Mid.size : Mid Nat → Nat | .leaf => 0 | .node l _ r => l.size + r.size + 1
def Mid.insert (a : Nat) : Mid Nat → Mid Nat
  | .leaf => .node .leaf a .leaf
  | .node l x r => if a < x then .node (l.insert a) x r else if x < a then .node l x (r.insert a) else .node l x r
def mfill : Nat → Mid Nat → Mid Nat
  | 0, t => t
  | n + 1, t => mfill n (t.insert ((n * 7919) % 1009))
theorem mid_use : (mfill 500 .leaf).size = 500 := by compiled_decide tower
/-- error: compiled_decide: the goal is false -/
#guard_msgs in example : (mfill 50 .leaf).size = 51 := by compiled_decide tower
set_option Elab.async false in
theorem mid_sync (ht : Tower.{0}) : (mfill 5 .leaf).size = 5 := by compiled_decide ht
@[compiled] def midSize (n : Nat) : Nat := (mfill n .leaf).size
theorem mid_cert : midSize 20 = 20 := by compiled_decide tower
-- at an empty type, with an accumulator, and with two parameters between the recursive fields
def Mid.none : Mid Empty → Nat | .leaf => 1 | .node l _ r => l.none + r.none
def Mid.sum : Mid (List Color) → Nat → Nat
  | .leaf, a => a
  | .node l x r, a => l.sum (r.sum (codes x + a))
inductive Two (α : Type u) (β : Type v) | one (b : β) | node (l : Two α β) (x : α) (r : Two α β) (b : β)
def Two.sum : Two Nat Bool → Nat
  | .one b => if b = true then 1 else 0
  | .node l x r b => l.sum + x + r.sum + if b = true then 1 else 0
theorem mids_use : Mid.none .leaf = 1 ∧ Mid.sum (.node (.node .leaf (.cons .blue .nil) .leaf) (.cons .red .nil) .leaf) 5 = 9 ∧ Two.sum (.node (.one true) 5 (.one false) true) = 7 := by compiled_decide tower

inductive Rose | node (x : Nat) (l : List Rose)
def top : Rose → Nat | .node x _ => x
/-- error: compiled_decide: outside the class: nested inductive DecUse.Rose -/
#guard_msgs in example : top (.node 3 .nil) = 3 := by compiled_decide tower
inductive Fn | leaf | node (f : Bool → Fn)
def isLeaf : Fn → Nat | .leaf => 1 | .node _ => 0
/-- error: compiled_decide: the type `DecUse.Fn`: `DecUse.Fn.node` has a field of the type Bool → Fn -/
#guard_msgs in example : isLeaf .leaf = 1 := by compiled_decide tower

/-! ## Programs with a proof by `funext` -/

theorem byFunext : (fun k : Nat => k + 0) = fun k => k := funext fun _ => rfl
def drop (n : Nat) (_ : (fun k : Nat => k + 0) = fun k => k) : Nat := n + n
def dropped (n : Nat) : Nat := drop n byFunext
theorem funext_use : dropped 21 = 42 := by compiled_decide tower
/-- error: compiled_decide: the goal is false -/
#guard_msgs in example : dropped 21 = 43 := by compiled_decide tower
-- a false axiom with the last name `funext` does not get the proof of `funext`
axiom Own.funext {α β : Type} {f g : α → β} : f = g
def droppedOwn (n : Nat) : Nat := drop n Own.funext
/-- error: compiled_decide: outside the class: axioms -/
#guard_msgs in example : droppedOwn 21 = 42 := by compiled_decide tower
-- a string literal is refused, with `funext` in the program and without
def label (n : Nat) (_ : String) : Nat := n
def labelled (n : Nat) : Nat := label n "a"
def labelledDrop (n : Nat) : Nat := label (dropped n) "a"
/-- error: compiled_decide: outside the class: string literal -/
#guard_msgs in example : labelled 21 = 21 := by compiled_decide tower
/-- error: compiled_decide: outside the class: string literal -/
#guard_msgs in example : labelledDrop 21 = 42 := by compiled_decide tower
structure WithProof where
  n : Nat
  h : n = n
def proofField (n : Nat) : Nat := (WithProof.mk n rfl).n
/-- error: compiled_decide: the type `DecUse.WithProof`: `DecUse.WithProof.mk` has a field of the type n = n -/
#guard_msgs in example : proofField 3 = 3 := by compiled_decide tower

/-! ## Functions with a certificate: a goal only runs the stored module, also one of another file -/

theorem cert_use : sortedC 3000 = 34957 := by compiled_decide tower
theorem cert_tree : fillSize 500 = 500 ∧ fillHas 856 = true ∧ ¬ (fillHas 3 = true) ∧ sortedC 400 < 36540 := by compiled_decide tower
-- the checks are those of the certificate, and each goal adds the two axioms of its run
run_elab do
  let own := (← Lean.collectAxioms ``cert_use).filter fun a => !#[``propext, ``Classical.choice, ``Quot.sound, ``tower].contains a
  unless own.size == 5 && (own.filter (``sortedC).isPrefixOf).size == 3 && (own.filter (``cert_use).isPrefixOf).size == 2 do throwError "other axioms: {own}"
-- the rest of a goal, with a function without a certificate, is compiled as before
theorem cert_mixed : sortedC 7 = sorted 7 ∧ sorted 5 ≠ 3 ∧ sortedC 5 ≠ 3 := by compiled_decide tower
@[compiled] def codeSum (n : Nat) : Nat := codes (.cons (turn n .red) (.cons .blue .nil))
theorem cert_here (ht : Tower.{0}) : codeSum 1000 = 5 ∧ codeSum (codeSum 1000) = 6 := by compiled_decide ht
/-- error: compiled_decide: the goal is false -/
#guard_msgs in example : sortedC 5 = 3 := by compiled_decide tower
-- a true goal with a decision by choice is not called false
open Classical in
/-- error: compiled_decide: the decision of the goal does not reduce to `true` or `false` -/
#guard_msgs in example : (fun _ : Nat => sortedC 5) = fun _ => sortedC 5 := by compiled_decide tower
/-- error: compiled_decide: `DecUse.codeSum` has a certificate for numbers below `2^63` only -/
#guard_msgs in example : codeSum 9223372036854775808 = 3 := by compiled_decide tower
-- a changed text beside the certificate is refused: `fillSize` with the module of `sortedC`
/-- error: compiled_decide: the stored module of `DecUse.fillSize` is not the one of its certificate -/
#guard_msgs in
run_elab Lean.withoutModifyingEnv do
  let some code := (compiledExt.getState (← Lean.getEnv)).find? ``sortedC | throwError "no text"
  Lean.modifyEnv (compiledExt.addEntry · (``fillSize, code))
  addDecided `wrong (← Lean.instantiateMVars (← Lean.Elab.Term.withSynthesize <| Lean.Elab.Term.elabType (← `(fillSize 400 = 36539))))
-- also if a theorem has the name of the axiom for this text, or an axiom that the certificate does not use has its name and statement
open Lean in
/-- Puts the module of `sortedC` in the place of that of `f`, after `act` at the name of its axiom, and proves `p`. -/
def tamper (f : Name) (p : Elab.Term.TermElabM Lean.Term) (act : Name → Elab.Term.TermElabM Unit) : Elab.Term.TermElabM Unit := withoutModifyingEnv do
  let some code := (compiledExt.getState (← getEnv)).find? ``sortedC | throwError "no text"
  act (outName (f ++ `_compiled) code)
  modifyEnv (compiledExt.addEntry · (f, code))
  addDecided `wrong (← instantiateMVars (← Elab.Term.withSynthesize <| Elab.Term.elabType (← p)))
/-- error: compiled_decide: the stored module of `DecUse.fillSize` is not the one of its certificate -/
#guard_msgs in
run_elab tamper ``fillSize `(fillSize 400 = 36539) fun ax =>
  Lean.addDecl <| .thmDecl { name := ax, levelParams := .nil, type := Lean.mkConst ``True, value := Lean.mkConst ``True.intro }
/-- error: compiled_decide: the stored module of `DecUse.fillSize` is not the one of its certificate -/
#guard_msgs in
run_elab tamper ``fillSize `(fillSize 400 = 36539) fun ax => do assume ax (← outType (``fillSize ++ `_compiled))
-- a handwritten theorem in the place of a certificate: without the axiom, and with the data and the proof `checked` of another function but a premise `False`
def own (n : Nat) : Nat := n
theorem own._compiled : Tower.{0} → ∀ x v : Nat, Nat.blt x (2 ^ 63) = true → Nat.blt v (2 ^ 63) = true → False → True → own x = v := fun _ _ _ _ _ h _ => h.elim
/-- error: compiled_decide: the stored module of `DecUse.own` is not the one of its certificate -/
#guard_msgs in run_elab tamper ``own `(own 400 = 36539) fun _ => pure ()
open Lean in
/-- Below `f._compiled` the data of `sortedC`, the axiom `ax` and a theorem `checked` that uses it. -/
def copyCert (ax : Name) (f : Name := ``own) : Elab.Term.TermElabM Unit := do
  let ns := f ++ `_compiled
  for s in [`source, `new, `main] do
    let c ← getConstInfo (``sortedC ++ `_compiled ++ s)
    addDecl <| .defnDecl { name := ns ++ s, levelParams := .nil, type := c.type, value := mkConst c.name, hints := .abbrev, safety := .safe }
  assume ax (← outType ns)
  addDecl <| .thmDecl { name := ns ++ `checked, levelParams := .nil, type := ← outType ns, value := mkConst ax }
/-- error: compiled_decide: `DecUse.own._compiled` is not proved from the checks of `DecUse.own` -/
#guard_msgs in run_elab tamper ``own `(own 400 = 36539) copyCert
-- the same for `own'`, with a theorem that uses `checked` and still has the premise `False`
def own' (n : Nat) : Nat := n
open Lean in
/-- error: compiled_decide: `DecUse.own'._compiled` has not the statement of a certificate of `DecUse.own'` -/
#guard_msgs in run_elab tamper ``own' `(own' 400 = 36539) fun ax => do
  copyCert ax ``own'
  let checked := mkIdent (``own' ++ `_compiled ++ `checked)
  let e ← Elab.Term.withSynthesize <| Elab.Term.elabTerm (← `((fun _ _ _ _ _ h _ => (And.intro h $checked).1.elim :
    Tower.{0} → ∀ x v : Nat, Nat.blt x (2 ^ 63) = true → Nat.blt v (2 ^ 63) = true → False → True → own' x = v))) none
  let e ← instantiateMVars e
  addDecl <| .thmDecl { name := ``own' ++ `_compiled, levelParams := .nil, type := ← instantiateMVars (← Meta.inferType e), value := e }
-- without a change the true goal is accepted
run_elab tamper ``sortedC `(sortedC 400 = 36539) fun _ => pure ()
-- the run is at a literal: a number with another instance is no call of the certificate
@[instance_reducible] def oddFive : OfNat Nat 5 := ⟨Nat.succ 5⟩
/-- error: compiled_decide: the goal is false -/
#guard_msgs in example : fillSize (@OfNat.ofNat Nat 5 oddFive) = 5 := by compiled_decide tower
-- two to four arguments: the module takes one number, and the arguments are its remainders by `moduli`, which have no common factors
@[compiled] def fillMember (n a : Nat) : Bool := (fill n .leaf).member a
@[compiled] def sub3 (a b c : Nat) : Nat := a - b + c
theorem args_use : fillMember 500 856 = true ∧ fillMember 500 3 = false ∧ sub3 7 5 2 = 4 ∧ sub3 2000000 1 0 = 1999999 := by compiled_decide tower
#guard [2, 3, 4].all fun k => (moduli k).length == k && (moduli k).prod < 2 ^ 63 && (moduli k).Pairwise fun p q => Nat.gcd p q = 1
#guard [0, 5, 32762].all fun a => [0, 7, 32762].all fun b => [2, 3, 4].all fun k =>
  let aps := ([a, b, b, a].take k).zip (moduli k)
  packed aps < (moduli k).prod && aps.all fun (a, p) => packed aps % p == a
/-- error: compiled_decide: `DecUse.sub3` has a certificate for numbers below `2097149` only -/
#guard_msgs in example : sub3 2097149 0 0 = 2097149 := by compiled_decide tower
/-- error: compiled: `DecUse.codes` is not a function of one to four numbers with a value in `ℕ` or `Bool` -/
#guard_msgs in attribute [compiled] codes
/-- error: compiled: the attribute is global, and in the module of `DecUse.fill` -/
#guard_msgs in attribute [compiled] fill

/-! ## A program with a builtin that the model does not answer

The compiler has `Prim.subShift` as a call of the C function `prim_sub_shift`, for which the model has no function. The tactic compiles with the default options, and there the
pass `kernels` puts a function of the program in the place of the builtin, so a true goal has a proof and a false one is refused. Without the pass there is no theorem
(`tests/usage/NoModel.lean`); the tactic has no option for that. -/

def shifts : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => shifts n (Prim.subShift a n 1)
example : shifts 3 1000 = 124 := by decide +kernel
example : shifts 3 1000 = 124 := by compiled_decide tower
/-- error: compiled_decide: the goal is false -/
#guard_msgs in example : shifts 3 1000 = 125 := by compiled_decide tower
@[compiled] def shiftsC (n : Nat) : Nat := shifts n 1000
example : shiftsC 3 = 124 := by compiled_decide tower
/-- error: compiled_decide: the goal is false -/
#guard_msgs in example : shiftsC 3 = 125 := by compiled_decide tower
run_elab do
  let some code := (compiledExt.getState (← Lean.getEnv)).find? ``shiftsC | throwError "no certificate"
  if (code.splitOn "prim_sub_shift").length > 1 then throwError "the module calls the builtin"

/-! ## The machine code of the checks

The library is used if its symbol has the hash of the present code, and a library of other code is refused: here one byte of the copied code is changed. -/
open Lean in
/-- `b` with another first byte in its first string. -/
partial def damage (b : IR.FnBody) : Option IR.FnBody := match b with
  | .vdecl x t (.lit (.str s)) k => some (.vdecl x t (.lit (.str (String.ofList (s.toList.set 0 '~')))) k)
  | b => if b.isTerminal then none else (damage b.body).map b.setBody
open Lean in
run_meta do
  let some sym := getExternNameFor (← getEnv) `c ``DecNative.checks | throwError "no name"
  let ds ← NativeCopy.codeOf (← getEnv) ``runChecks
  unless sym.endsWith (NativeCopy.tag ds) do throwError "the machine code is not that of the present functions"
  unless (← nativeLib sym).isSome do throwError "no library"
  let bad := fun (d : IR.Decl) => match d with | .fdecl (body := b) .. => (damage b).map d.updateBody! | _ => none
  let some i := ds.findIdx? fun d => (bad d).isSome | throwError "no string"
  let other := ds.modify i fun d => (bad d).getD d
  let stale := sym.replace (NativeCopy.tag ds) (NativeCopy.tag other)
  if stale == sym || (← nativeLib stale).isSome then throwError "a stale library is accepted"
end DecUse
