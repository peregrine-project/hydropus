/-!
# Programs with quotients

For the tests of the class with `Quot.mk` and `Quot.lift`: full, missing and additional arguments, quotients by a setoid, of
functions and of pairs, at a variable of a universe, below a recursive definition, in a structure, in a list, `Quot.rec` with
its cast, the quotient of a proposition, and `Quot.mk` of a proof.
-/

set_option autoImplicit false

universe u v
namespace QuotEnvTest

def dbl : Nat → Nat | 0 => 0 | n + 1 => (dbl n).succ.succ
def isZ : Nat → Bool | 0 => true | _ + 1 => false

/-- Numbers with the same value of `isZ`. -/
def rZ (a b : Nat) : Prop := isZ a = isZ b
def QZ : Type := Quot rZ
def QZ.get (q : QZ) : Bool := Quot.lift isZ (fun _ _ h => h) q
def pZero : Nat := match QZ.get (Quot.mk _ 0) with | true => 6 | false => 7
def pSucc : Nat := match QZ.get (Quot.mk _ 4) with | true => 6 | false => 7

/-- The lifted function is recursive. -/
def pDbl : Nat := Quot.lift (r := fun a b => dbl a = dbl b) dbl (fun _ _ h => h) (Quot.mk _ 3)

/-- `Quot.mk` without its argument, and `Quot.lift` without its quotient. -/
def app1 {α β : Type} (f : α → β) (a : α) : β := f a
def pMkEta : Nat := Quot.lift (r := fun a b => dbl a = dbl b) dbl (fun _ _ h => h) (app1 (Quot.mk _) 2)
def pLiftEta : Nat := app1 (Quot.lift (r := fun a b => dbl a = dbl b) dbl fun _ _ h => h) (Quot.mk _ 2)

/-- `Quot.lift` with one argument more. -/
def pOver : Nat := Quot.lift (r := fun a b => dbl a = dbl b) (fun a k => dbl a + k) (fun _ _ h => by rw [h]) (Quot.mk _ 2) 3

/-- A setoid, `Quotient.mk` and `Quotient.lift`. -/
def sD : Setoid Nat := ⟨fun a b => dbl a = dbl b, fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
def pSetoid : Nat := Quotient.lift (s := sD) (fun a => (dbl a).succ) (fun _ _ h => congrArg Nat.succ h) (Quotient.mk sD 4)

def pMk' : Nat := Quotient.lift (s := sD) dbl (fun _ _ h => h) (Quotient.mk' (s := sD) 3)
def pLiftOn : Nat := Quotient.liftOn (s := sD) (Quotient.mk sD 5) dbl (fun _ _ h => h)
def polyQ {α : Type u} (s : Setoid α) (a : α) : Quotient s := Quotient.mk s a
def pPolyQ : Nat := Quotient.lift (s := sD) dbl (fun _ _ h => h) (polyQ sD 2)

/-- `Quotient.sound`: its equation is at the level of Lean. -/
def nextQ (x : Quotient sD) : Quotient sD :=
  Quotient.lift (fun a => Quotient.mk sD a.succ) (fun _ _ h => Quotient.sound (congrArg (fun n => n.succ.succ) h)) x
def pSound : Nat := Quotient.lift (s := sD) dbl (fun _ _ h => h) (nextQ (Quotient.mk sD 2))

/-- Two arguments in quotients. -/
def pTwo : Nat := Quotient.lift₂ (s₁ := sD) (s₂ := sD) (fun a b => dbl a + dbl b)
  (fun _ _ _ _ h h' => by rw [show dbl _ = dbl _ from h, show dbl _ = dbl _ from h']) (Quotient.mk sD 1) (Quotient.mk sD 2)

/-- Unordered pairs. -/
def rSw (p q : Nat × Nat) : Prop := p = q ∨ p = (q.2, q.1)
def UP : Type := Quot rSw
def UP.sum (x : UP) : Nat := Quot.lift (fun p : Nat × Nat => p.1 + p.2) (fun p q h => by
  rcases h with rfl | rfl
  · rfl
  · exact Nat.add_comm q.2 q.1) x
def pPair : Nat := UP.sum (Quot.mk _ (3, 5))

/-- A function between quotients: the proof uses `Quot.sound`. -/
def UP.map (f : Nat → Nat) (x : UP) : UP := Quot.lift (fun p : Nat × Nat => (Quot.mk rSw (f p.1, f p.2) : UP)) (fun p q h => Quot.sound (by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl)) x
def pMap : Nat := (UP.map dbl (Quot.mk _ (3, 5))).sum

/-- A variable of a universe. -/
def mkT {α : Type u} (a : α) : Quot fun (_ _ : α) => True := Quot.mk _ a
def liftT {α : Type u} (k : Nat) (q : Quot fun (_ _ : α) => True) : Nat := Quot.lift (fun _ => k) (fun _ _ _ => rfl) q
def pPoly : Nat := liftT 3 (mkT (2, 5)) + liftT 1 (mkT Nat)

/-- A quotient of functions. -/
def pFun : Nat := Quot.lift (r := fun f g : Nat → Nat => f 2 = g 2) (fun f => (f 2).succ) (fun _ _ h => congrArg Nat.succ h) (Quot.mk _ dbl)

/-- A list of quotients, summed by recursion. -/
def sumQ : List UP → Nat | .nil => 0 | x :: xs => x.sum + sumQ xs
def pList : Nat := sumQ (Quot.mk _ (1, 2) :: Quot.mk _ (0, 4) :: .nil)

/-- A recursion that builds a quotient. -/
def build : Nat → UP | 0 => Quot.mk _ (1, 1) | n + 1 => (build n).map Nat.succ
def pBuild : Nat := (build 3).sum

/-- A quotient in a structure. -/
structure Box where
  n : Nat
  q : UP
def pBox : Nat := (Box.mk 2 (Quot.mk _ (4, 3))).q.sum

/-- `Quot.rec`: a dependent elimination, with a cast by `Quot.sound`. -/
theorem cast_nat {x y : UP} (h : x = y) (n : Nat) : @Eq.rec UP x (fun _ _ => Nat) n y h = n := by cases h; rfl
def pRec : Nat := Quot.rec (motive := fun _ : UP => Nat) (fun p => p.1 + p.2) (fun p q h => (cast_nat _ _).trans (by
  rcases h with rfl | rfl
  · rfl
  · exact Nat.add_comm q.2 q.1)) (Quot.mk rSw (2, 2))

/-- The quotient of a proposition: `Quot r` is a proposition in Lean, and a type in the model. -/
def pPropQ : Nat := (fun _ : Quot (fun _ _ : True => True) => 3) (Quot.mk _ trivial)

/-- The quotient of a sort that may be `Prop`, at `Prop` and at a type. -/
def mkS {α : Sort u} (a : α) : Quot fun (_ _ : α) => True := Quot.mk _ a
def pSort1 : Nat := Quot.lift (fun _ : Nat => 4) (fun _ _ _ => rfl) (mkS 2)
def pSort0 : Nat := Quot.lift (fun _ : True => 4) (fun _ _ _ => rfl) (mkS trivial)

/-- `Quot.lift` out of the quotient of a proposition, at data. -/
def pLift0 : Nat := Quot.lift (r := fun _ _ : True => True) (fun _ => 4) (fun _ _ _ => rfl) (Quot.mk _ trivial)

/-- The quotient of types. -/
def pTyQ : Nat := Quot.lift (r := fun _ _ : Type => True) (fun _ => 4) (fun _ _ _ => rfl) (Quot.mk _ Nat)

/-- A definition over `Quotient` in two universes, at the levels 0 and 1. -/
def TwoQ {α : Type u} {β : Type v} (s : Setoid α) (t : Setoid β) : Type (max u v) := Quotient s × Quotient t
def mkTwoQ {α : Type u} {β : Type v} (s : Setoid α) (t : Setoid β) (a : α) (b : β) : TwoQ s t := (Quotient.mk s a, Quotient.mk t b)
def sU : Setoid (ULift.{1} Nat) := ⟨fun a b => a.down = b.down, fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
def pTwoU : Nat := Quotient.lift (s := sD) dbl (fun _ _ h => h) (mkTwoQ sD sU 3 ⟨5⟩).1 +
  Quotient.lift (s := sU) (fun a => a.down) (fun _ _ h => h) (mkTwoQ sD sU 3 ⟨5⟩).2

/-- `Quot.lift` into a function type; the function is passed on. -/
def pLiftFun : Nat := app1 (fun g : Nat → Nat => g (g 1))
  (Quot.lift (r := fun a b => dbl a = dbl b) (fun a k => dbl a + k) (fun _ _ h => by rw [h]) (Quot.mk _ 2))

/-- `Quot.lift` without its proof and its quotient. -/
def pFew : Nat := (fun g : (∀ a b, dbl a = dbl b → dbl a = dbl b) → Quot (fun a b => dbl a = dbl b) → Nat =>
  g (fun _ _ h => h) (Quot.mk _ 4)) (Quot.lift dbl)

/-- A quotient of a quotient. -/
def getQ (x : Quotient sD) : Nat := Quotient.lift (s := sD) dbl (fun _ _ h => h) x
def pQQ : Nat := Quot.lift (r := fun x y => getQ x = getQ y) getQ (fun _ _ h => h) (Quot.mk _ (Quotient.mk sD 6))

/-- The programs with their values. -/
def progs : List (Lean.Name × Nat) := [(``pZero, 6), (``pSucc, 7), (``pDbl, 6), (``pMkEta, 4), (``pLiftEta, 4), (``pOver, 7), (``pSetoid, 9),
  (``pTwo, 6), (``pPair, 8), (``pMap, 16), (``pPoly, 4), (``pFun, 5), (``pList, 7), (``pBuild, 8), (``pBox, 7), (``pRec, 4),
  (``pPropQ, 3), (``pSort1, 4), (``pSort0, 4), (``pLift0, 4), (``pTyQ, 4), (``pMk', 6), (``pLiftOn, 10), (``pPolyQ, 4), (``pSound, 6),
  (``pTwoU, 11), (``pLiftFun, 9), (``pFew, 8), (``pQQ, 12)]

end QuotEnvTest
