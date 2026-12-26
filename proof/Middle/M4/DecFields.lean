import Asm.Nat.Enc
import EraseProof.Target

/-!
# `Decidable`'s parameter as a field

In Lean v4.36 `Decidable` is the structure `Decidable.intro (p : Prop) (decide : Bool) (h)`, one
parameter and two fields; the realised `Nat` operations with a `Decidable` result (`Nat.decEq`,
`Nat.decLt`, `Nat.decLe`) return `decT b = Decidable.intro □ b □` (`NatRes.toLB`, and
pass B's `natCall` builds the same object). The removal of constructor parameters
(`dpProg`) removes the parameter from every inductive, also from `Decidable`, so that its
output reads `decide` at field 0 while the operations' results have it at index 1: under
`nat := .machine` `dpProg` does not preserve the strict evaluation of a program that uses them
(rbmap, const_fold of the suite: wrong values).

`decFields p` makes the parameter of `Decidable` an ordinary first field before `dpProg`: the
inductive gets no parameter and one more field per constructor, a `case` on it one more binder
(the outermost; the variables of the context lifted by one), a projection the field index plus
one. Constructor applications are unchanged, and `dpProg` then leaves `Decidable` alone. The
transformation has no proof; it is one of the λ□ passes of `m4Prog`, covered by the open step
`LBoxHyp` (or the check of `lean_veir_m4v_correct`).
-/

open Lean EraseProof

namespace Middle.M4

/-- The inductive is `Decidable` (`decInd`). -/
def isDecInd (i : InductiveId) : Bool :=
  i.mutualBlockName == AsmNat.decInd.mutualBlockName && i.idx == AsmNat.decInd.idx

mutual
/-- `Decidable`'s parameter as a field, in a term. -/
def decT : LBTerm → LBTerm
  | .box => .box
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (decT b)
  | .letIn na b c => .letIn na (decT b) (decT c)
  | .app f a => .app (decT f) (decT a)
  | .const kn => .const kn
  | .construct i c as => .construct i c (decL as)
  | .case (i, n) d brs =>
    if isDecInd i && n == 1 then .case (i, 0) (decT d) (decBP brs)
    else .case (i, n) (decT d) (decB brs)
  | .proj p d =>
    if isDecInd p.indType && p.paramCount == 1 then
      .proj { p with paramCount := 0, fieldIdx := p.fieldIdx + 1 } (decT d)
    else .proj p (decT d)
  | .fix ds i => .fix (decD ds) i
  | .prim p => .prim p
def decL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => decT a :: decL as
def decB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, decT b) :: decB bs
/-- The branches of a `case` on `Decidable`: the parameter as the first (outermost) binder. -/
def decBP : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (.named "p" :: ns, lbLift 1 ns.length (decT b)) :: decBP bs
def decD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | d :: ds => { d with body := decT d.body } :: decD ds
end

/-- `Decidable`'s parameter as a field, in a declaration. -/
def decDecl : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl ⟨b⟩) => (kn, .constantDecl ⟨b.map decT⟩)
  | (kn, .inductiveDecl mib) =>
    if kn == AsmNat.decInd.mutualBlockName && mib.npars == 1 then
      (kn, .inductiveDecl { mib with npars := 0, bodies := mib.bodies.map fun ob =>
        { ob with ctors := ob.ctors.map fun c => { c with nargs := c.nargs + 1 } } })
    else (kn, .inductiveDecl mib)

/-- **`Decidable`'s parameter as a field**, in a program. -/
def decFields (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (p.1.map decDecl, decT p.2)

end Middle.M4
