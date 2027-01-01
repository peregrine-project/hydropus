import NaturalModel.Er.Gen.InClass
import NaturalModel.Er.Gen.WalkBuildSrc

/-!
# The programs for the tests of the class

A program that declares an axiom is left out, because the package
declares none; the class refuses it as a constant without a value. `checkClass`: the class gives the expected answer,
and if the program is in the class, then the whole check accepts the output of the eraser.
-/

open Lean Erasure EraseProof NaturalModel.E4.Gen
universe u v w
namespace InClassTest

def dropS : Nat → Nat
  | 0 => 0
  | n + 1 => (fun _ => dropS n) (dropS (n + 1))
def pDropS : Nat := dropS 1
def iteW (n : Nat) : Nat := if n ≤ 1 then 0 else 1 + iteW (n - 2)
termination_by n
decreasing_by omega
def pIteW : Nat := iteW 5
def orS : Nat → Bool
  | 0 => false
  | n + 1 => n == 3 || orS n
def pOrS : Bool := orS 5
inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)
def Vec.zip {α β γ : Type} (f : α → β → γ) : {n : Nat} → Vec α n → Vec β n → Vec γ n
  | _, .nil, _ => .nil
  | _, .cons a v, .cons b w => .cons (f a b) (v.zip f w)
def Vec.head {α : Type} : {n : Nat} → Vec α (n + 1) → α | _, .cons a _ => a
def pZip : Nat := ((Vec.cons 1 Vec.nil).zip (· + ·) (Vec.cons 2 Vec.nil)).head
def castV {α : Type} {n m : Nat} (h : n = m) (v : Vec α n) : Vec α m := h ▸ v
def pCast : Nat := (castV (Nat.add_comm 0 1) (Vec.cons 7 Vec.nil)).head
inductive Col | a | b | c | d | e | f | g
def isC : Col → Nat | .c => 1 | .e => 2 | _ => 0
def pSparse : Nat := isC .d
inductive Tm | v (n : Nat) | ap (a b : Tm) | lm (t : Tm) | z | s (t : Tm)
def Tm.isv : Tm → Nat | .v n => n | .s (.v n) => n + 1 | _ => 9
def pSparse2 : Nat := (Tm.s (.v 3)).isv
structure Pt where
  T : Type
  x : T
def Pt.get (p : Pt) : p.T := p.x
def pProj : Nat := (Pt.mk Nat 4).get
def tyFun : Bool → Type | true => Nat | false => Bool
def useT : (b : Bool) → tyFun b | true => (3 : Nat) | false => true
def pTyFun : Nat := useT true
def fromAnd {p q : Prop} (h : p ∧ q) (n : Nat) : Nat := match h with | ⟨_, _⟩ => n
def pAnd : Nat := fromAnd ⟨trivial, trivial⟩ 3
def exf (n : Nat) (h : n < 0) : Nat := (Nat.not_lt_zero n h).elim
def pExf : Nat → Nat := fun n => if h : n < 0 then exf n h else n
def pExf' : Nat := pExf 2
inductive IsZ : Nat → Prop | mk : IsZ 0
def fromZ {n : Nat} (h : IsZ n) (k : Nat) : Nat := match n, h with | _, .mk => k
def pZ : Nat := fromZ .mk 3
set_option inductive.autoPromoteIndices false in
inductive Idx : Nat → Prop | mk (n : Nat) : Idx n
def Idx.get {n : Nat} (h : Idx n) : Nat := @Idx.casesOn (fun _ _ => Nat) n h (fun k => k)
def pIdx : Nat := (Idx.mk 3).get
mutual
def ev : Nat → Bool | 0 => true | n + 1 => od n
def od : Nat → Bool | 0 => false | n + 1 => ev n
end
def pMut : Bool := ev 4
inductive Rose | node (n : Nat) (l : List Rose)
def Rose.sz : Rose → Nat | .node n l => n + (l.attach.map fun ⟨r, _⟩ => r.sz).sum
def pRose : Nat := (Rose.node 1 (.node 2 .nil :: .nil)).sz
inductive Tr | leaf | nd (f : Bool → Tr)
def Tr.sz : Tr → Nat | .leaf => 1 | .nd f => (f true).sz + (f false).sz
def pTr : Nat := (Tr.nd fun _ => .leaf).sz
def app2 (f : Nat → Nat) (x : Nat) : Nat := f (f x)
def hoS : Nat → Nat → Nat | 0, k => k + 1 | n + 1, k => app2 (hoS n) k
def pHo : Nat := hoS 2 1
def hoL : Nat → List Nat → Nat | 0, _ => 0 | n + 1, l => (List.map (hoL n) (l :: l :: .nil)).length
def pHoL : Nat := hoL 1 .nil
def hoT : List Nat → Nat → Nat | .nil => fun k => k | x :: xs => fun k => hoT xs (k + x)
def pHoT : Nat := hoT [1, 2] 3
def hoW (n : Nat) : Nat := if _h : n = 0 then 1 else (List.range n).attach.foldl (fun s ⟨i, _⟩ => s + hoW i) 0
termination_by n
decreasing_by rename_i hi; exact List.mem_range.1 hi
def pHoW : Nat := hoW 2
class Mon (α : Type u) where
  e : α
  op : α → α → α
instance : Mon Nat := ⟨0, (· + ·)⟩
def msum {α : Type u} [Mon α] : List α → α | .nil => Mon.e | x :: xs => Mon.op x (msum xs)
def pCls : Nat := msum [1, 2, 3]
def polyId {α : Sort u} (a : α) : α := a
def pU : Nat := polyId (polyId (fun (_ : True) => 3)) (polyId trivial)
def twice {α : Sort u} (f : α → α) (a : α) : α := f (f a)
def pTw (h : True) : Nat := twice (fun x => x + 1) (Function.const True 1 (twice id h))
def pTw' : Nat := pTw trivial
def pairS {α : Sort u} (a : α) : PProd α Nat := ⟨a, 3⟩
def pPS : Nat := (pairS 2).1
def pPS0 : Nat := (pairS trivial).2
def optG {α : Type u} (d : α) : Option α → α | none => d | some a => a
def pOpt : Nat := optG 1 (some 2)
def qs : Setoid Nat := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
def pQuot : Nat := Quot.lift (fun _ : Nat => 5) (fun _ _ _ => rfl) (Quot.mk qs.r 2)
noncomputable def pCh : Nat := Classical.choice ⟨3⟩
def pPan : Nat := [1, 2][5]!
def pPan2 : Nat := (none : Option Nat).get!
def pGcd : Nat := Nat.gcd 12 18
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)
def pAck : Nat := ack 1 1
def pSort : Nat := ([3, 1, 2].mergeSort).head!
def pDo : Nat := Id.run do
  let mut s := 0
  for x in [1, 2, 3] do s := s + x
  return s
def pStr : Bool := "ab" == "ab"
def pFin : Nat := (⟨3, by decide⟩ : Fin 5).val + (3 : Fin 5).val

/-- The answer of the class for the program `n` with `structural := .kernel`: none if it is in the class. A program in the
class whose output the whole check refuses is an error, as is a program outside the fragment that the class accepts. -/
def answer (n : Name) : Elab.TermElabM (Option String) := do
  let cfg := GenWalkBuildTest.cfgK
  let view := EnvView.ofEnvironment (← getEnv)
  let e : Expr := .const n .nil
  match collectDeps view cfg e with
  | .error err => return some s!"fragment: {err.describe}"
  | .ok decls => match constructsOK decls e with
    | .error m => return some m
    | .ok () =>
      let (view, P) ← GenWalkBuildTest.progOf n cfg
      let P := P.map modelDecl
      match inClass 300 P view cfg e with
      | .error m => return some m
      | .ok () => match runData view cfg e with
        | none => return none -- the eraser has no answer
        | some (decls, _, sws, lenv, tb) =>
          -- the check with the list of constants from the source, which the proof uses; the environment is checked by `inClass`
          let ds := declsIn P decls
          unless (natId? ds lenv).any (acceptNat ds lenv (srcS' ds e) sws e tb ·) do
            throwError "{n}: COUNTEREXAMPLE: in the class, but refused"
          if (acceptProg P view cfg e).isNone then throwError "{n}: COUNTEREXAMPLE: refused by acceptProg"
          return none

/-- `m`: the beginning of the expected reason, or `""` for a program in the class. -/
def checkClass (ps : List (Name × String)) : Elab.TermElabM Unit := do
  let mut bad := #[]
  for (n, m) in ps do
    let r ← answer n
    unless (match r with | none => m == "" | some r => m != "" && r.startsWith m) do bad := bad.push s!"{n}: {r}"
  unless bad.isEmpty do throwError "{bad}"

end InClassTest
