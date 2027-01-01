import Hydropus.Command

/-!
# Test of functions that are replaced by others

Run from `proof/Middle` after `lake build HydropusCommand`: `lake env lean ../../tests/usage/Replace.lean`. One program for each way to connect a
function with a faster one: `@[csimp]` of a user, the theorem that `derive_csimp` makes, `@[implemented_by]` with and without a theorem, and
a `@[csimp]` theorem of Lean's library. Both fronts compile the fast function where there is a theorem.
-/

set_option linter.unusedVariables false

namespace Replace

/-! ## `@[csimp]` of a user, used below a binder -/

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2
def fastDouble (n : Nat) : Nat := n + n

@[csimp] theorem double_eq : @double = @fastDouble := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => show double n + 2 = (n + 1) + (n + 1); rw [ih, Nat.succ_add_eq_add_succ]; rfl

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- With `double` this takes about `10 ^ 10` steps. -/
def userCsimp : Nat := sumTo (fun i => double (1000000 + i)) 10000

/-! ## The form of `derive_csimp`: `f.csimpImpl` with the arguments of `f`, and the theorem `f_csimp` -/

def count {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => if a = x then count a xs + 1 else count a xs

def countFrom {α : Type} [DecidableEq α] (a : α) : List α → Nat → Nat
  | [], n => n
  | x :: xs, n => if a = x then countFrom a xs (n + 1) else countFrom a xs n

theorem countFrom_eq {α : Type} [DecidableEq α] (a : α) (xs : List α) : ∀ n, countFrom a xs n = n + count a xs := by
  induction xs with
  | nil => intro n; rfl
  | cons x xs ih =>
    intro n
    show (if a = x then countFrom a xs (n + 1) else countFrom a xs n) = n + (if a = x then count a xs + 1 else count a xs)
    by_cases h : a = x
    · rw [ite_eq_left h, ite_eq_left h, ih, Nat.succ_add_eq_add_succ]
    · rw [ite_eq_right h, ite_eq_right h, ih]

def count.csimpImpl {α : Type} [DecidableEq α] (a : α) (xs : List α) : Nat := countFrom a xs 0
theorem count.csimpImpl_eq {α : Type} [DecidableEq α] (a : α) (xs : List α) : count.csimpImpl a xs = count a xs :=
  (countFrom_eq a xs 0).trans (Nat.zero_add _)
@[csimp] theorem count_csimp : @count = @count.csimpImpl := by
  funext α inst a xs
  exact (count.csimpImpl_eq a xs).symm

def derived : Nat := count 2 [1, 2, 3, 2]

/-! ## `@[implemented_by]` with a theorem, about the values; a proof stands beside the use -/

def fastTriple (n : Nat) : Nat := 3 * n
@[implemented_by fastTriple] def triple : Nat → Nat
  | 0 => 0
  | n + 1 => triple n + 3

@[hydropus_impl] theorem triple_eq (n : Nat) : triple n = fastTriple n := by
  induction n with
  | zero => rfl
  | succ n ih => show triple n + 3 = 3 * (n + 1); rw [ih]; rfl

def positive (n : Nat) : { m : Nat // 0 < m } := ⟨triple (n + 1), Nat.succ_pos _⟩
def withTheorem : Nat := (positive 1000000000000).val

/-! ## `@[implemented_by]` with a theorem whose proof the typed environment does not accept -/

@[implemented_by fastTriple] def triple' : Nat → Nat
  | 0 => 0
  | n + 1 => triple' n + 3

@[hydropus_impl] theorem triple'_eq : @triple' = @fastTriple := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [triple', fastTriple] at *; omega

def withOmega : Nat := triple' 1000

/-! ## `@[implemented_by]` without a theorem. The two functions differ: the value is that of the definition. -/

def other (n : Nat) : Nat := 5 * n
@[implemented_by other] def quadruple : Nat → Nat
  | 0 => 0
  | n + 1 => quadruple n + 4

def withoutTheorem : Nat := quadruple 1000

/-! ## The library: `List.map` and `List.length` -/

def library : Nat := ([1, 2, 3].map (· + 1)).length

end Replace

open Replace

/-- info: 20099990000 -/
#guard_msgs (info, drop warning) in #hydropus run userCsimp
/-- info: 2 -/
#guard_msgs (info, drop warning) in #hydropus run derived
/-- info: 3000000000003 -/
#guard_msgs (info, drop warning) in #hydropus run withTheorem
/-- info: 3000 -/
#guard_msgs (info, drop warning) in #hydropus run withOmega
/-- info: 3 -/
#guard_msgs (info, drop warning) in #hydropus run library

/--
info: 4000
---
warning: compiled from the Lean definition and not from the `@[implemented_by]` target, since no theorem says that the two are equal: `Replace.quadruple` (target `Replace.other`). The program can be slower than in Lean
-/
#guard_msgs (ordering := sorted, substring := true) in #hydropus run withoutTheorem with { checked := true }

/-! ## The front `.compiler` -/

/-- info: 20099990000 -/
#guard_msgs (info, drop warning) in #hydropus run userCsimp with { front := .compiler }
/-- info: 2 -/
#guard_msgs (info, drop warning) in #hydropus run derived with { front := .compiler }
/-- info: 3000000000003 -/
#guard_msgs (info, drop warning) in #hydropus run withTheorem with { front := .compiler }
/-- info: 3000 -/
#guard_msgs (info, drop warning) in #hydropus run withOmega with { front := .compiler }
/-- info: 3 -/
#guard_msgs (info, drop warning) in #hydropus run library with { front := .compiler }

-- This front compiles what Lean runs, with or without a theorem. Without one the value can differ from the definition.
/--
info: 5000
---
warning: compiled from the `@[implemented_by]` target, as Lean does, although no theorem says that it is equal to the Lean definition: `Replace.quadruple` (target `Replace.other`). The result can differ from the value in Lean's logic
---
warning: the hypotheses of the theorem for `front := .compiler` are not computed (`validate`, or the option `checked`)
-/
#guard_msgs (ordering := sorted) in #hydropus run withoutTheorem with { front := .compiler }

/-- error: The correctness theorem does not apply. -/
#guard_msgs (error, drop warning, substring := true) in #hydropus validate withoutTheorem with { front := .compiler }

-- its theorem applies to the kernel term with the replacements, where the comparison accepts this term
def shortLibrary : Nat := [1, 2, 3].length
@[implemented_by fastDouble] def twofold : Nat → Nat
  | 0 => 0
  | n + 1 => twofold n + 2
@[hydropus_impl] theorem twofold_eq (n : Nat) : twofold n = fastDouble n := by
  induction n with
  | zero => rfl
  | succ n ih => show twofold n + 2 = (n + 1) + (n + 1); rw [ih, Nat.succ_add_eq_add_succ]; rfl
def shortImpl : Nat := twofold 5
/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with replacements) -/
#guard_msgs (substring := true) in #hydropus validate shortLibrary with { front := .compiler }
/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with replacements) -/
#guard_msgs (substring := true) in #hydropus validate shortImpl with { front := .compiler }

/-! ## The front `.compiler`: a source that is accepted only after a theorem is assumed

The front refuses `C5.g1`, which mentions a theorem of a mutual block, until this theorem is an axiom. So `C5.f1` is replaced only then, and
the hypotheses of `compiler_correct` are computed for the source that has this replacement. -/

namespace C5
def ign {P : Prop} (_ : P) (n : Nat) : Nat := n
def f2 : Nat → Nat
  | 0 => 0
  | n + 1 => f2 n + 2
def g2 (n : Nat) : Nat := n + n
theorem aux : @f2 = @g2 := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => show f2 n + 2 = (n + 1) + (n + 1); rw [ih]; unfold g2; omega
-- a theorem of a mutual block
run_cmd Lean.Elab.Command.liftCoreM do
  let some (.thmInfo t) := (← Lean.getEnv).find? ``aux | Lean.throwError "no theorem `C5.aux`"
  Lean.addDecl <| .thmDecl { t with name := `C5.T, value := Lean.mkConst ``aux, all := [`C5.T, `C5.T'] }
attribute [csimp] T
attribute [implemented_by g2] f2
def r : Nat → Nat
  | 0 => 0
  | n + 1 => r n
def f1 (n : Nat) (_ : r 0 = r 0) : Nat := n + n
def g1 (n : Nat) (_ : r 0 = r 0) : Nat := ign T (n + n)
theorem f1_eq : @f1 = @g1 := rfl
def p : Nat := f1 3 rfl + f2 5
-- stated after `p` is compiled, so that its LCNF keeps `f1`
attribute [csimp] f1_eq
end C5

/-- info: 16 -/
#guard_msgs (info, drop warning) in #hydropus run C5.p with { front := .compiler, checked := true }
/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with replacements) -/
#guard_msgs (substring := true) in #hydropus validate C5.p with { front := .compiler }
-- the replacement that needs the assumed theorem
/-- `C5.f1` by `C5.g1` -/
#guard_msgs (substring := true) in #hydropus validate C5.p with { front := .compiler }

/-! ## The theorem -/

/-- info: The correctness theorem applies (Hydropus.kernel_correct: value, replaced). -/
#guard_msgs (substring := true) in #hydropus validate userCsimp
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value, replaced). -/
#guard_msgs (substring := true) in #hydropus validate derived
-- the copy of `positive` has a proof with a cast along an equation, and the semantics evaluates this field. The proof is a theorem of its own there, so it has a value
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value, replaced). -/
#guard_msgs (substring := true) in #hydropus validate withTheorem
-- the proof of `triple'_eq` uses `omega`: only this step of it is an axiom of the program of the theorem, and not the equation
/-- kernel has checked them: `Replace.triple'_eq._proof_ -/
#guard_msgs (substring := true) in #hydropus validate withOmega
-- the equation between a program that runs long and its copy is compared without running the program, so it is no axiom
def runsLong : Nat := double 9000
/-- All axioms in the program of the theorem: `funext`. -/
#guard_msgs (substring := true) in #hydropus validate runsLong
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value, replaced). -/
#guard_msgs (substring := true) in #hydropus validate library
-- without a replacement it is the stronger theorem
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate withoutTheorem

-- without the option `replace` the Lean definitions are compiled, and it is the stronger theorem too
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value). -/
#guard_msgs (info, substring := true) in #hydropus validate library with { replace := false }

/-- A `let` at the head on which a type depends. -/
def dependentLet : Nat := let n := 5; let i : Fin n := ⟨3, by decide⟩; [1, 2, 3].length + i.val
/-- info: 6 -/
#guard_msgs (info, drop warning) in #hydropus run dependentLet
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value, replaced). -/
#guard_msgs (substring := true) in #hydropus validate dependentLet

/-! ## Theorems that are not used, with the reason -/

-- a false theorem that Lean's kernel has not seen
def zero : Nat → Nat
  | 0 => 0
  | n + 1 => zero n
def one (_ : Nat) : Nat := 1
set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftCoreM do
  let ty := Lean.mkForall `n .default (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
  Lean.addDecl <| .thmDecl
    { name := `Replace.zero_eq, levelParams := [], type := Lean.mkApp3 (Lean.mkConst ``Eq [1]) ty (Lean.mkConst ``zero) (Lean.mkConst ``one)
      value := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) ty (Lean.mkConst ``zero) }
attribute [csimp] zero_eq
def unseen : Nat := zero 5
/-- info: 0 -/
#guard_msgs (info, drop warning) in #hydropus run unseen
/-- Lean's kernel does not accept the theorem `Replace.zero_eq` -/
#guard_msgs (substring := true) in #hydropus validate unseen

-- machine words in `g`: the theorem covers the replacement and the words together
def byWord (n : Nat) : Nat := if n < 1000 then (n.toUInt64 + n.toUInt64).toNat else n + n
@[implemented_by byWord] def slowly : Nat → Nat
  | 0 => 0
  | n + 1 => slowly n + 2
@[hydropus_impl] theorem slowly_eq (n : Nat) : slowly n = byWord n := by
  have h : slowly n = n + n := by
    induction n with
    | zero => rfl
    | succ n ih => show slowly n + 2 = _; rw [ih]; omega
  rw [h]; unfold byWord; split
  · simp; omega
  · rfl
def words : Nat := slowly 6
/-- The program has machine words, and this check often refuses theorems of Lean's library that their definitions use -/
#guard_msgs (warning, drop info, substring := true) in #hydropus run words
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value, replaced, names). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate words

-- a `@[csimp]` theorem whose `g` works on an `Array`
def ones : Nat → Nat
  | 0 => 0
  | n + 1 => ones n + 1
def byArray (n : Nat) : Nat := (Array.replicate n 0).size
@[csimp] theorem ones_eq : @ones = @byArray := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => show ones n + 1 = _; rw [ih]; simp [byArray]
def array : Nat := ones 6
/-- `ones` by `byArray` (it uses `Array.replicate`, which Lean implements in C -/
#guard_msgs (substring := true) in #hydropus validate array

-- the axioms of the user's program are named
axiom wrong : (0 : Nat) = 1
def beside (n : Nat) : { _m : Nat // 0 = 1 } := ⟨double n, wrong⟩
def withAxiom : Nat := (beside 5).val
/-- the program rests on the axiom `wrong`, used by `beside` -/
#guard_msgs (substring := true) in #hydropus validate withAxiom
-- and the theorem is that of the program with the replacement
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value, replaced). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate withAxiom

/-! ## The attribute refuses other theorems -/

/-- error: `@[hydropus_impl]`: the theorem must be `@f = @g` or `∀ x y …, f x y … = g x y …` for two definitions `f` and `g` -/
#guard_msgs in @[hydropus_impl] theorem atZero : triple 0 = fastTriple 0 := rfl

/--
error: `@[hydropus_impl]`: `Replace.count` does not have the attribute `@[implemented_by Replace.count.csimpImpl]`. For another equation use `@[csimp]`
-/
#guard_msgs in @[hydropus_impl] theorem noTarget : @count = @count.csimpImpl := count_csimp