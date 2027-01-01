import LcnfProof.KlSim.TEq
import Middle.LBoxNat.PSPasses
import Middle.Peregrine.Recursor

/-!
# A recursor without its induction hypotheses is a `case`: the function

The kernel front erases a recursor `T.rec` to a fixpoint. If no minor premise uses its induction hypotheses, as in Lean's `f._sparseCasesOn_i`
for a match with a wildcard, the fixpoint makes one step only, and `ufT` replaces it by this step. The rules look at the shape of the term, not
at names:

* `ufOK`: member `i` of a block is `λ x. b` with principal argument 0, and `b` mentions no member of the block. It becomes `λ x. b`, without the
  block's variables (`ufHead`). The recursors of all types without indices but `Nat` have this shape after the shrinking `shrIter`, which puts
  the minor premises into the fixpoint and removes the unused induction hypotheses.
* `satOK`: the same with principal argument `k > 0`, applied to `k + 1` arguments (`openHead`). These are the recursors of the families with `k`
  indices, and the casts `Eq.rec` in a match on literals.
* `nrOK`: the fixpoint of `Nat.rec` on machine numbers (`NRec.fix`, `Erasure.natRecMachineBody`) applied to all its arguments, where the
  minor premise of the successor is `λ p. λ ih. b` and `b` does not mention `ih`. Its minor premises are parameters of the fixpoint, so
  the shrinking does not see that the hypothesis is not used. The recursive call becomes `□` (`NRec.nofix`).

`unrecProg n`: the recursors inlined, `ufT`, `ufRounds n` rounds of shrinking, `ufT`. The number of rounds depends on the program, since a round
removes one unused induction hypothesis of a case.
-/

open Lean EraseProof

namespace Middle.Unrec

open Middle.LBoxNat (isLimbs)

/-! ## A member that does not call its block -/

/-- `b` without the bound variables `1, …, n`. -/
def lowN : Nat → LBTerm → LBTerm
  | 0, b => b
  | n + 1, b => lowN n (csubst .box 1 b)

/-- None of the bound variables `1, …, n` occurs in `b`. -/
def noOccN : Nat → LBTerm → Bool
  | 0, _ => true
  | n + 1, b => noOcc 1 b && noOccN n (csubst .box 1 b)

/-- The member `i` of the block is `λ x. b` with principal argument 0, and `b` mentions no member. -/
def ufOK (ds : List (@FixDef LBTerm)) (i : Nat) : Bool :=
  match ds[i]? with
  | some ⟨_, .lambda na b, 0⟩ => !isLimbs na && noOccN ds.length b
  | _ => false

/-- The member `i` of the block without the block's variables. -/
def ufHead (ds : List (@FixDef LBTerm)) (i : Nat) : LBTerm :=
  match ds[i]? with
  | some ⟨_, .lambda na b, _⟩ => .lambda na (lowN ds.length b)
  | _ => .fix ds i

/-! ## A member with arguments before its principal one

The recursor of a family with `k` indices is `fix[λ i₁ … i_k. λ x. b]` with principal argument `k`. Applied to fewer arguments it is a value that is
not a λ, so it is replaced only where it has all its `k + 1` arguments. -/

/-- The term is `λ x₀ … x_k. b`, and no binder is `limbs`. -/
def lamOK : Nat → LBTerm → Bool
  | 0, .lambda na _ => !isLimbs na
  | k + 1, .lambda na b => !isLimbs na && lamOK k b
  | _, _ => false

/-- The number of arguments of a spine. -/
def nargs : LBTerm → Nat
  | .app f _ => nargs f + 1
  | _ => 0

/-- `f` is a member of a block applied to all arguments before its principal one, at least one, and it mentions no member of the block. -/
def satOK (f : LBTerm) : Bool :=
  match headOf f with
  | .fix ds i => match ds[i]? with
    | some ⟨_, .lambda na b, k⟩ => decide (0 < k) && nargs f == k && lamOK k (.lambda na b) && noOccN ds.length b
    | _ => false
  | _ => false

/-- The fixpoint at the head of a spine replaced by its member, without the block's variables. -/
def openHead : LBTerm → LBTerm
  | .app f a => .app (openHead f) a
  | .fix ds i => ufHead ds i
  | t => t

/-! ## The fixpoint of `Nat.rec` -/

/-- The names, the constants and the literals of the fixpoint of `Nat.rec`. -/
structure NRec where
  nm : BinderName
  m : BinderName
  z : BinderName
  s : BinderName
  n : BinderName
  p : BinderName
  ip : InductiveId × Nat
  beq : Kername
  sub : Kername
  l0 : PrimVal
  l1 : PrimVal

/-- The body under `n`: `case (beq n 0) of [let p := sub n 1 in s p e, z]`. `s` and `e` are under `p` too. -/
def NRec.body (r : NRec) (z s e : LBTerm) : LBTerm :=
  .case r.ip (.app (.app (.const r.beq) (.bvar 0)) (.prim r.l0))
    [([], .letIn r.p (.app (.app (.const r.sub) (.bvar 0)) (.prim r.l1)) (.app (.app s (.bvar 0)) e)), ([], z)]

/-- `λ m z s n. case (beq n 0) of [let p := sub n 1 in s p e, z]`. -/
def NRec.fn (r : NRec) (e : LBTerm) : LBTerm :=
  .lambda r.m (.lambda r.z (.lambda r.s (.lambda r.n (r.body (.bvar 2) (.bvar 2) e))))

/-- The recursive call `rec m z s p`. -/
def NRec.self : LBTerm := .app (.app (.app (.app (.bvar 5) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 0)

/-- The fixpoint of `Nat.rec`. -/
def NRec.fix (r : NRec) : LBTerm := .fix [⟨r.nm, r.fn NRec.self, 3⟩] 0

/-- One step of it, with `□` for the induction hypothesis. -/
def NRec.nofix (r : NRec) : LBTerm := r.fn .box

/-- The parts of a term that may be the fixpoint of `Nat.rec`. -/
def nrParts : LBTerm → Option NRec
  | .fix [⟨nm, .lambda m (.lambda z (.lambda s (.lambda n (.case ip (.app (.app (.const beq) _) (.prim l0))
      [(_, .letIn p (.app (.app (.const sub) _) (.prim l1)) _), _])))), _⟩] _ => some ⟨nm, m, z, s, n, p, ip, beq, sub, l0, l1⟩
  | _ => none

/-- The parts of a term that is the fixpoint of `Nat.rec`. -/
def nrOf (t : LBTerm) : Option NRec :=
  match nrParts t with
  | some r => if LcnfProof.KlSim.teq t r.fix then some r else none
  | none => none

/-- `f` is the fixpoint of `Nat.rec` applied to a motive, the minor premise of zero, and `λ p. λ ih. b` where `b` does not mention `ih`. -/
def nrOK : LBTerm → Option NRec
  | .app (.app (.app F _) _) (.lambda na (.lambda nb b)) =>
    if !isLimbs na && !isLimbs nb && noOcc 0 b then nrOf F else none
  | _ => none

/-- The head of `f m z s` replaced by `g`. -/
def setHead (g : LBTerm) : LBTerm → LBTerm
  | .app (.app (.app _ m) z) s => .app (.app (.app g m) z) s
  | t => t

/-! ## The pass -/

mutual
/-- **Fixpoints that make one step only, replaced by this step.** -/
def ufT : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (ufT b)
  | .letIn na b c => .letIn na (ufT b) (ufT c)
  | .app f a =>
    match nrOK f with
    | some r => .app (setHead r.nofix (ufT f)) (ufT a)
    | none => if satOK f then .app (openHead (ufT f)) (ufT a) else .app (ufT f) (ufT a)
  | .const k => .const k
  | .construct i c as => .construct i c (ufL as)
  | .case ip d bs => .case ip (ufT d) (ufB bs)
  | .proj p d => .proj p (ufT d)
  | .fix ds i => if ufOK ds i then ufHead (ufD ds) i else .fix (ufD ds) i
  | .prim p => .prim p
/-- `ufT` on argument lists. -/
def ufL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => ufT a :: ufL as
/-- `ufT` on case branches. -/
def ufB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, ufT b) :: ufB bs
/-- `ufT` on fixpoint bodies. -/
def ufD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, ufT b, r⟩ :: ufD ds
end

/-- `ufT` in the main term and in every constant body. -/
def ufProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (PG.mapBodies ufT p.1, ufT p.2)

/-! ## The number of rounds

After three rounds the minor premises are in the fixpoint. Each further round removes one unused induction hypothesis of each case, and a
constructor has at most as many hypotheses as fields. -/

/-- The largest number of fields of the branches. -/
def armMax : List (List BinderName × LBTerm) → Nat
  | [] => 0
  | (ns, _) :: bs => max ns.length (armMax bs)

/-- The largest number of fields in the case distinction of a member `λ x₀ … x_k. case d of bs`. -/
def recArms : LBTerm → Nat
  | .lambda _ b => recArms b
  | .case _ _ bs => armMax bs
  | _ => 0

mutual
/-- The largest `recArms` of a member of a fixpoint in the term. -/
def ihT : LBTerm → Nat
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => 0
  | .lambda _ b => ihT b
  | .letIn _ b c => max (ihT b) (ihT c)
  | .app f a => max (ihT f) (ihT a)
  | .construct _ _ as => ihL as
  | .case _ d bs => max (ihT d) (ihB bs)
  | .proj _ d => ihT d
  | .fix ds _ => ihD ds
/-- `ihT` on argument lists. -/
def ihL : List LBTerm → Nat
  | [] => 0
  | a :: as => max (ihT a) (ihL as)
/-- `ihT` on case branches. -/
def ihB : List (List BinderName × LBTerm) → Nat
  | [] => 0
  | (_, b) :: bs => max (ihT b) (ihB bs)
/-- `ihT` on fixpoint bodies. -/
def ihD : List (@FixDef LBTerm) → Nat
  | [] => 0
  | ⟨_, b, _⟩ :: ds => max (max (recArms b) (ihT b)) (ihD ds)
end

/-- `ihT` on the constant bodies. -/
def ihE : GlobalDeclarations → Nat
  | [] => 0
  | (_, .constantDecl ⟨some b⟩) :: L => max (ihT b) (ihE L)
  | _ :: L => ihE L

/-- `n`, and one round for each field of the largest constructor in a recursor of the program. -/
def ufRounds (n : Nat) (p : GlobalDeclarations × LBTerm) : Nat := n + max (ihE p.1) (ihT p.2)

/-- The recursors inlined, `ufT`, `k` rounds of shrinking, `ufT`. -/
def unrecK (k : Nat) (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  ufProg (shrIter {} k (ufProg (PG.recProg p)))

/-- **Recursors without their induction hypotheses are case distinctions**: `unrecK` with `ufRounds n` rounds. -/
def unrecProg (n : Nat) (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm := unrecK (ufRounds n p) p

end Middle.Unrec
