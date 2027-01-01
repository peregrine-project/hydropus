import NaturalModel.Er.Gen.InClassSrc

/-!
# Test of the class: matches and recursors in unusual positions

A constant that is used twice or at two zero patterns, types that are registered first by a match or by a constructor, nested
matches (`pNest` is outside the fragment: its match is a sparse one), partial and over-applied recursors and matches, an alternative that is no abstraction, casts, and a monad.
-/

open Lean Erasure EraseProof NaturalModel.E4.Gen
universe u v w
namespace InClassTest.Rv

def add : Nat → Nat → Nat | m, 0 => m | m, n + 1 => (add m n).succ
def mul : Nat → Nat → Nat | _, 0 => 0 | m, n + 1 => add (mul m n) m
def sq (n : Nat) : Nat := mul n n
def pShare : Nat := (fun f : Nat → Nat => add (f 2) (sq (f 1))) (fun x => add (sq x) (sq x))
def pConst0 {α : Sort u} {β : Sort v} (a : α) (_ : β) : α := a
def pTwoPat : Nat := pConst0 (pConst0 3 trivial) (pConst0 trivial 3)
inductive T3 | a (n : Nat) | b (x y : T3) | c
def T3.sz : T3 → Nat | .a n => n | .b x y => add x.sz y.sz | .c => 1
def T3.flip : T3 → T3 | .a n => .a n.succ | .b x y => .b y.flip x.flip | .c => .c
def pMatchFirst : Nat :=
  (fun f : T3 → Nat => f (.b (.a 2) .c)) (fun t => match t with | .a n => n | .b x _ => x.sz | .c => 0)
def pCtorFirst : Nat := (T3.b (.a 1) (.b .c (.a 3))).flip.sz
def nest : T3 → Option Nat → Nat
  | .b (.a n) (.b _ .c), some k => add n k
  | .b x _, none => x.sz
  | .a 0, _ => 5
  | .a (n + 2), some 1 => n
  | _, some (k + 3) => k
  | _, _ => 9
def pNest : Nat := add (nest (.b (.a 2) (.b .c .c)) (some 4)) (add (nest (.a 7) (some 1)) (nest .c (some 8)))
def foldT {β : Type u} (f : Nat → β) (g : β → β → β) (z : β) : T3 → β
  | .a n => f n | .b x y => g (foldT f g z x) (foldT f g z y) | .c => z
def pHOFold : Nat :=
  foldT (fun n k => add n k) (fun f g k => f (g k)) (fun k => k.succ) (.b (.a 2) (.b .c (.a 3))) 1
def pRecPart : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun _ f x => (f x).succ) : Nat → Nat → Nat) 3 4
def pRecOver : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun _ f x => (f x).succ) 3 4
def pCasesPart2 : Nat := (fun f : (Nat → Nat) → Nat => f Nat.succ) (Nat.casesOn (motive := fun _ => Nat) 3 0)
def pCasesOver : Nat := Nat.casesOn (motive := fun _ => Nat → Nat) 3 (fun x => x) (fun k x => add k x) 2
def pCasesEta : Nat := Nat.casesOn (motive := fun _ => Nat) 3 0 Nat.succ
def pCasesEta2 : Nat := Option.casesOn (motive := fun _ => Nat) (some 3) 0 (add 2)
def pEqRecF : Nat := (Eq.rec (motive := fun _ _ => Nat → Nat) (fun x => x.succ) (rfl : 1 = 1)) 4
def pEqCases : Nat := Eq.casesOn (motive := fun _ _ => Nat) (rfl : 1 = 1) 4
def pPropext : Nat :=
  Eq.rec (motive := fun _ _ => Nat) 5 (propext ⟨fun h => ⟨h, h⟩, fun h => h.1⟩ : True = (True ∧ True))
def pState : Nat := ((do let s ← get; set (add s 2); modify Nat.succ; return s : StateM Nat Nat).run 3).2
def pLet : Nat :=
  let α := Nat; let f : α → α := fun x => Nat.succ x; let _h : 0 = 0 := rfl; let y := f 2; add y y

end InClassTest.Rv

open InClassTest InClassTest.Rv

run_cmd Elab.Command.liftTermElabM <| checkClass [
  (``pShare, ""), (``pTwoPat, ""), (``pMatchFirst, ""), (``pCtorFirst, ""), (``pNest, "fragment"), (``pHOFold, ""),
  (``pRecPart, ""), (``pRecOver, ""), (``pCasesPart2, ""), (``pCasesOver, ""), (``pCasesEta, ""), (``pCasesEta2, ""),
  (``pEqRecF, ""), (``pPropext, ""), (``pState, ""), (``pLet, ""),
  (``pEqCases, "elimination of an inductive type in Prop")]
