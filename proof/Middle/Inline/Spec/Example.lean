import Middle.Inline.Spec.Pass

/-!
# Specialisation on function arguments: a program that meets all premises

`it h n a` applies `h` to `a`, `n` times; `h = addc 2` captures the number `2`. The kernel evaluates the program before and after the pass.
Nothing imports this file.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec.Example

open LcnfProof.Impure
open Middle.M4 (progP)
open LcnfProof.PassB (mkDecl letV tobjTy mainName)

/-- The builtins of the release. -/
abbrev PB : Middle.M4.Prims := LcnfProof.PassB.N.natPrimsB

def v (n : Nat) : FVarId := ⟨.num `spec.x n⟩
def cF : CtorInfo := { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- `it h n a := let z := 0; let b := n == z; match b with | false => it h (n - 1) (h a) | _ => a` -/
def itD : Decl .impure :=
  mkDecl `it ([v 0, v 1, v 2]) (letV (v 3) (.lit (.nat 0)) (letV (v 4) (.fap `Nat.beq #[.fvar (v 1), .fvar (v 3)])
    (.cases ⟨`Bool, tobjTy, v 4, #[
      .ctorAlt cF (letV (v 5) (.fvar (v 0) #[.fvar (v 2)]) (letV (v 6) (.lit (.nat 1))
        (letV (v 7) (.fap `Nat.sub #[.fvar (v 1), .fvar (v 6)])
        (letV (v 8) (.fap `it #[.fvar (v 0), .fvar (v 7), .fvar (v 5)]) (.return (v 8)))))),
      .default (.return (v 2))]⟩)))

/-- `addc k x := x + k` -/
def addD : Decl .impure :=
  mkDecl `addc ([v 0, v 1]) (letV (v 2) (.fap `Nat.add #[.fvar (v 1), .fvar (v 0)]) (.return (v 2)))

/-- `main := it (addc 2) 3 10` -/
def mainD : Decl .impure :=
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat 2)) (letV (v 1) (.pap `addc #[.fvar (v 0)]) (letV (v 2) (.lit (.nat 3))
    (letV (v 3) (.lit (.nat 10)) (letV (v 4) (.fap `it #[.fvar (v 1), .fvar (v 2), .fvar (v 3)]) (.return (v 4)))))))

def ex : Array (Decl .impure) := #[mainD, itD, addD]
def exT : Table := [{ fn := `it, pats := [.pap `addc ([.any]), .any, .any], name := `it_sp0 }]
abbrev exP : IProg := progP PB ex

def isNum (n : Nat) : LcnfProof.Res IVal → Bool
  | .ok (.num m) => m == n
  | _ => false

theorem isNum_ok {n : Nat} : ∀ {r : LcnfProof.Res IVal}, isNum n r = true → r = .ok (.num n)
  | .ok (.num m), h => by simp only [isNum, beq_iff_eq] at h; rw [h]
  | .ok (.pap _ _), h => by cases h
  | .ok (.ctor _ _ _), h => by cases h
  | .ok .erased, h => by cases h
  | .ok (.jp _ _ _), h => by cases h
  | .timeout, h => by cases h
  | .stuck, h => by cases h

/-- The premise of the main theorem. -/
theorem ex_value : ∃ k, evalDecl exP k mainName = .ok (.num 16) := ⟨40, isNum_ok (by decide +kernel)⟩
/-- The entry passes the check. -/
example : (okTable exP exT).length = 1 := by decide +kernel
/-- The conclusion, by the theorem and by evaluation, and the copy is there. -/
example : ∃ k, evalDecl (progP PB (specWith {} exT exP ex)) k mainName = .ok (.num 16) :=
  specWith_num Middle.M4.natPrimsB_num {} exT ex ex_value
/-- The program with the copy, without the set: the kernel does not compute with hash sets. -/
def ex' : Array (Decl .impure) := (ex ++ (copies ex (okTable exP exT)).toArray).map fun d => { d with value := match d.value with
  | .code b => .code (specC true (okTable exP exT) exP List.nil b)
  | e => e }
theorem ex'_eq : specWith {} exT exP ex = ex' := by
  unfold specWith ex'
  dsimp only
  congr 1
  funext d
  unfold specDecl
  rw [Std.HashSet.contains_empty]
  rfl
example : isNum 16 (evalDecl (progP PB (specWith {} exT exP ex)) 60 mainName) = true := by rw [ex'_eq]; decide +kernel
example : (specWith {} exT exP ex).size = 4 := by rw [ex'_eq]; decide +kernel

/-- The table of the pass is this one. -/
def exT' : Table := (tableOf {} mainName exP {} ex).1
#guard exT'.map (fun e => (e.fn, keys e.pats)) == exT.map (fun e => (e.fn, keys e.pats))

/-- Partial applications and applications in the code. -/
partial def clos : Cd → Nat
  | .let d k => (match d.value with
      | .pap .. => 1
      | .fvar _ as => if as.isEmpty then 0 else 1
      | _ => 0) + clos k
  | .cases cs => cs.alts.foldl (fun n a => n + clos (Middle.Inline.Hyd.Opt.altCode a)) 0
  | _ => 0
def closOf (ds : Array (Decl .impure)) (f : Name) : Nat := match ds.find? (·.name == f) with
  | some d => (match d.value with
    | .code b => clos b
    | _ => 0)
  | none => 0

-- the loop applied `h`; the copy only builds `h` again, which the elimination of dead lets removes
#guard closOf ex `it == 1
#guard closOf (specWith {} exT exP ex) `it_sp0 == 1
#guard ((specWith {} exT exP ex).find? (·.name == `it_sp0)).any fun d => d.params.size == 3

-- the stage of the route leaves no closure in the functions that the main term reaches, and with no rounds it leaves some
#guard ((Middle.Inline.Hyd.Opt.prune mainName (specHydDs 4 {} ex)).toList.map fun d => closOf (specHydDs 4 {} ex) d.name).sum == 0
#guard ((Middle.Inline.Hyd.Opt.prune mainName (specHydDs 0 {} ex)).toList.map fun d => closOf (specHydDs 0 {} ex) d.name).sum > 0

end Middle.Inline.Spec.Example
