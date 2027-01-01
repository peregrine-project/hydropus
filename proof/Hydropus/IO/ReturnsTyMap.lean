import Hydropus.IO.ReturnsTyInst

/-!
# An instance with closures and reuse of memory

**`mapC_ty`**: the module of `mapC : List Nat → List Nat` adds twice the sum of the list to each element. A closure captures the sum, a second closure
captures the first, and the cells of the argument are used again for the result: the program with counts has two reuse skeletons
(`TestReturnsTy.lean`). Compiled code evaluates the premises `ho`, `hb`, `hc` and `hs`.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof
open PureVeir PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open LcnfProof.PassB (ctorInfo mainName)

namespace Hydropus.IO.Data

def mapC (l : List Nat) : List Nat :=
  let s : Nat := sumL l
  let g : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun y => y + s) (fun _ g y => g (g y)) 1
  List.rec (motive := fun _ => List Nat) .nil (fun a _ r => g a :: r) l

/-- The λpure program of `mapC`: `y ↦ y + s`, `y ↦ g (g y)`, the map, the body, the sum, `main`, and the loop that builds the second closure. -/
def addD : Decl .impure := D 0 (lam 5) #[0, 1] <| L 0 2 (.fap ``Nat.add #[A 1, A 0]) <| .return (V 2)
def twiceD : Decl .impure := D 3 (lam 8) #[0, 1] <| L 3 2 (.fvar (V 0) #[A 1]) <| L 3 3 (.fvar (V 0) #[A 2]) <| .return (V 3)
def fix : Name := .num `passB.fix 9
def fixD : Decl .impure := D 7 fix #[0, 1] <| onList 1 (L 7 2 (.ctor (ctorInfo (ids ``List) 0 0) #[]) <| .return (V 2)) <|
  L 7 3 (.oproj 0 (V 1)) <| L 7 4 (.oproj 1 (V 1)) <| L 7 5 (.fap fix #[A 0, A 4]) <| L 7 6 (.fvar (V 0) #[A 3]) <|
    L 7 7 (.ctor (ctorInfo (ids ``List) 1 2) #[A 6, A 5]) <| .return (V 7)
def loop : Name := .str (.str (.str (lam 4) "_spec") "_sp0") "_dp"
def bodyD : Decl .impure := D 15 (lam 0) #[0] <| L 15 1 (.fap (lam 10) #[A 0]) <| L 15 2 (.pap (lam 5) #[A 1]) <| L 15 3 (.lit (.nat 1)) <|
  L 15 4 (.fap loop #[A 2, A 3]) <| L 15 5 (.fap fix #[A 4, A 0]) <| .return (V 5)
def cloD : Decl .impure := D 28 loop #[0, 1] <| L 28 2 (.lit (.nat 0)) <| L 28 3 (t := ImpureType.uint8) (.fap ``Nat.beq #[A 1, A 2]) <|
  onBool 3 (L 28 4 (.lit (.nat 1)) <| L 28 5 (.fap ``Nat.sub #[A 1, A 4]) <| L 28 6 (.fap loop #[A 0, A 5]) <|
    L 28 7 (.pap (lam 8) #[A 6]) <| .return (V 7)) (.return (V 0))

def mapCDs : List (Decl .impure) :=
  .cons addD <| .cons twiceD <| .cons fixD <| .cons bodyD <| .cons (sumD 21 (lam 10)) <| .cons (mainD 27 (lam 0)) <| .cons cloD .nil

theorem decls : (progC mapCDs).decl? (lam 5) = some addD ∧ (progC mapCDs).decl? (lam 8) = some twiceD ∧ (progC mapCDs).decl? fix = some fixD ∧
    (progC mapCDs).decl? (lam 0) = some bodyD ∧ (progC mapCDs).decl? loop = some cloD := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The two closures. -/
def clo₁ (s : ℕ) : IVal := .pap (lam 5) (.cons (.num s) .nil)
def clo₂ (s : ℕ) : IVal := .pap (lam 8) (.cons (clo₁ s) .nil)

/-- The closure `v`, applied to `u`, has the value `w`, at each fuel from some fuel on. -/
def App (v u w : IVal) : Prop := ∃ k b, ∀ n, k ≤ n → applyValS (progC mapCDs) n v (.cons u .nil) = .ok (w, b)

theorem App.of {f : Name} {v u w : IVal} {d : Decl .impure} (hd : (progC mapCDs).decl? f = some d) (hs : d.params.size = 2)
    (h : Call mapCDs f (.cons v (.cons u .nil)) w) : App (.pap f (.cons v .nil)) u w := by
  obtain ⟨k, b, h⟩ := h
  refine ⟨k + 2, 1 + b, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  simp [applyValS, IProg.arity?, hd, hs, h (n + 1) (by omega), bind, Res.bind]

theorem app₁ (s a : ℕ) : App (clo₁ s) (.num a) (.num (a + s)) := by
  refine .of decls.1 (by simp [addD, D]) (.of 6 ?_)
  rw [callDeclS]
  run [decls, addD, prim_add (ds := mapCDs) rfl _ _ _]

theorem app₂ (s a : ℕ) : App (clo₂ s) (.num a) (.num (a + s + s)) := by
  obtain ⟨k, b, h⟩ := app₁ s a
  obtain ⟨k', b', h'⟩ := app₁ s (a + s)
  have h := fun j => h (k + k' + j) (by omega)
  have h' := fun j => h' (k + k' + j) (by omega)
  refine .of decls.2.1 (by simp [twiceD, D]) (.of (k + k' + 9) ?_)
  rw [callDeclS]
  run [decls, twiceD, h, h']

/-- The map with the sum `s`. -/
def mapS (s : ℕ) (l : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) .nil (fun a _ r => (a + s + s) :: r) l

theorem fix_call (s : ℕ) : ∀ l : List ℕ, Call mapCDs fix (.cons (clo₂ s) (.cons (vl l) .nil)) (vl (mapS s l))
  | .nil => by
    refine .of 5 ?_
    rw [callDeclS]
    run [decls, fixD, vl_nil, mapS]
  | a :: l => by
    obtain ⟨k, b, ih⟩ := fix_call s l
    obtain ⟨k', b', h⟩ := app₂ s a
    have ih := fun j => ih (k + k' + j) (by omega)
    have h := fun j => h (k + k' + j) (by omega)
    refine .of (k + k' + 12) ?_
    rw [callDeclS, show mapS s (a :: l) = (a + s + s) :: mapS s l from rfl]
    run [decls, fixD, vl_cons, ih, h]

/-- The loop builds the second closure. -/
theorem clo_call (s : ℕ) : Call mapCDs loop (.cons (clo₁ s) (.cons (.num 1) .nil)) (clo₂ s) := by
  have h0 : ∃ b, callDeclS (progC mapCDs) 8 loop (.cons (clo₁ s) (.cons (.num 0) .nil)) = .ok (clo₁ s, b) := by
    rw [callDeclS]
    run [decls, cloD, prim_beq (ds := mapCDs) rfl _ _ _]
  obtain ⟨k, b, h0⟩ := Call.of _ h0
  have h0 := fun j => h0 (k + j) (by omega)
  refine .of (k + 12) ?_
  rw [callDeclS]
  run [decls, cloD, prim_beq (ds := mapCDs) rfl _ _ _, prim_sub (ds := mapCDs) rfl _ _ _, h0, clo₂, twiceD]

/-- **The module of `mapC` computes `mapC`**, for all lists of numbers. -/
theorem mapC_ty {c : Config} {ds : Array (Decl .impure)} {o : Output} (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) (hs : srcOf (c.route.dsBig ds) = mapCDs) :
    o.ComputesTy c ids (.list .nat) (.list .nat) (fun _ => True) mapC :=
  have H (l : List ℕ) : Call mapCDs (lam 0) (.cons (vl l) .nil) (vl (mapC l)) := by
    obtain ⟨k, b, h⟩ := sum_call (ds := mapCDs) (o := 21) (f := lam 10) rfl rfl l
    obtain ⟨k', b', h'⟩ := fix_call (sumL l) l
    obtain ⟨k₃, b₃, h₃⟩ := clo_call (sumL l)
    have h := fun j => h (k + k' + k₃ + j) (by omega)
    have h' := fun j => h' (k + k' + k₃ + j) (by omega)
    have h₃ := fun j => h₃ (k + k' + k₃ + j) (by omega)
    simp only [clo₁] at h₃
    refine .of (k + k' + k₃ + 12) ?_
    rw [callDeclS, show mapC l = mapS (sumL l) l from rfl]
    run [decls, bodyD, h, h₃, h', addD]
  ty_of_call 27 (lam 0) rfl rfl (by simp [D, bodyD]) H ho hb hc hs

end Hydropus.IO.Data
