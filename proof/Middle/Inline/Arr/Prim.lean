import Middle.Inline.Arr.Unary

/-!
# The interface for primitive types

* `PrimOp`: an operation. It has the builtin with its signature (`PrimSig`), the Lean functions whose code is meant for it, a check of the code of a function, and **one
  obligation**, `ok`: a function that passes the check computes the builtin (`ListOK`).
* `Tmpl`: the usual form of a check. The code of the function has a given tree, and so do the functions that it calls.
* `linkP`, **`linkP_full`**: the check of a linked program and its theorem, for any list of operations.

A new operation is a new record. Nothing here names a type or an operation.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl

namespace Middle.Inline.Arr

/-- **An operation of a primitive type.** -/
structure PrimOp where
  /-- the builtin with its signature -/
  sig : PrimSig
  /-- the Lean functions whose code is meant to pass the check -/
  impls : List Name
  /-- the check of the function `g` for the entry `e` -/
  check : IProg → Ord → Nat → Ns → Name → Ent → Bool
  /-- the search for the entry of `g`; its result has to pass the check -/
  find : IProg → Nat → Ns → Name → Option (Ent × Ord)
  /-- **The obligation.** -/
  ok : ∀ {qs : List (Decl .impure)} {ord : Ord} {fuel : Nat} {N : Ns} {g : Name} {e : Ent}, natOK (progC qs) ord → N.ok →
    (∀ r ∈ sig.uses, Knows N.reps r) → check (progC qs) ord fuel N g e = true → ListOK N.enc (progC qs) sig.kinds g e

/-- What a function that an operation calls must be. -/
inductive Aux
  /-- a function with `k` parameters that count and this tree -/
  | tree (k : Nat) (t : Ns → Name → T)
  /-- a function on one number whose remainders (`uf`) have the property -/
  | un (p : List Nat → Bool)

/-- The depth of the calls that `uf` follows. -/
def ufDepth : Nat := 8

/-- The function `h` is a function on one number with the property `p`. -/
def unB (P : IProg) (ord : Ord) (fuel : Nat) (p : List Nat → Bool) (h : Name) : Bool := (uf P ord fuel ufDepth h).any p

/-- **The form of the code of an operation**: the number of parameters that count, the arguments of the builtin from their positions, the tree of the
function from the functions that it calls, what each of these is, and the place of the default value (`Ent.j`). -/
structure Tmpl where
  ar : Nat
  args : List Nat → List (Option Nat)
  top : Ns → List Name → T
  aux : List Aux
  j : Option (Nat × Nat) := none

/-- The functions `hs` are as `aux` says. -/
def auxB (P : IProg) (ord : Ord) (fuel : Nat) (N : Ns) : List Aux → List Name → Bool
  | [], [] => true
  | .tree _ t :: ts, h :: hs => decide (treeO P ord fuel h = some (t N h)) && auxB P ord fuel N ts hs
  | .un p :: ts, h :: hs => unB P ord fuel p h && auxB P ord fuel N ts hs
  | _, _ => false

/-- The calls of a tree to functions with a tree of the form: the first ones, as many as `aux` has. The others are builtins on numbers. -/
def Tmpl.check (M : Tmpl) (b : Name) (P : IProg) (ord : Ord) (fuel : Nat) (N : Ns) (g : Name) (e : Ent) : Bool :=
  match ord.get g, treeO P ord fuel g with
  | some o, some t =>
    let hs := t.calls.filter fun h => (ord.get h).isSome
    decide (o.length = M.ar) && decide (e = ⟨b, M.args o, M.j⟩) && decide (t = M.top N hs) && auxB P ord fuel N M.aux hs
  | _, _ => false

/-- What the check gives. -/
theorem Tmpl.check_ok {M : Tmpl} {b : Name} {P : IProg} {ord : Ord} {fuel : Nat} {N : Ns} {g : Name} {e : Ent}
    (h : M.check b P ord fuel N g e = true) : ∃ o hs, ord.get g = some o ∧ o.length = M.ar ∧ e = ⟨b, M.args o, M.j⟩ ∧
      treeO P ord fuel g = some (M.top N hs) ∧ auxB P ord fuel N M.aux hs = true := by
  unfold Tmpl.check at h
  split at h
  · rename_i o t ho ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨o, _, ho, h1, h2, by rw [ht, ← h3], h4⟩
  · cases h

/-! ## Operations by their trees -/

/-- The lists of `k` different members of `l`. -/
def picks : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, l => l.flatMap fun a => (picks k (l.erase a)).map (a :: ·)

/-- The orders of the parameters of the functions `hs` that are as `aux` says. No theorem speaks of the search. -/
def auxF (P : IProg) (fuel : Nat) (N : Ns) : List Aux → List Name → Option Ord
  | .un _ :: ts, h :: hs => do return (← ufOrd P fuel ufDepth h) ++ (← auxF P fuel N ts hs)
  | .tree k t :: ts, h :: hs => do
    let (ar, _) ← treeD P fuel h
    let o ← (picks k (List.range ar)).find? fun o => treeO P [(h, o)] fuel h == some (t N h)
    return (h, o) :: (← auxF P fuel N ts hs)
  | _, _ => some []

/-- The search for the entry of the function `g`: the order of its parameters and of those of the functions that it calls. -/
def Tmpl.find (M : Tmpl) (b : Name) (P : IProg) (fuel : Nat) (N : Ns) (g : Name) : Option (Ent × Ord) := do
  let (ar, t) ← treeD P fuel g
  let hs := t.calls.filter fun h => (P.decl? h).isSome
  let os ← auxF P fuel N M.aux hs
  let o ← (picks M.ar (List.range ar)).find? fun o => treeO P ((g, o) :: os) fuel g == some (M.top N hs)
  return (⟨b, M.args o, M.j⟩, (g, o) :: os)

/-- **An operation by its trees.** The obligation speaks of the trees only. -/
def PrimOp.ofTmpl (sig : PrimSig) (impls : List Name) (M : Tmpl)
    (ok : ∀ {qs : List (Decl .impure)} {ord : Ord} {fuel : Nat} {N : Ns} {g : Name} {o : List Nat} {hs : List Name}, natOK (progC qs) ord → N.ok →
      (∀ r ∈ sig.uses, Knows N.reps r) → ord.get g = some o → o.length = M.ar → treeO (progC qs) ord fuel g = some (M.top N hs) →
        auxB (progC qs) ord fuel N M.aux hs = true → ListOK N.enc (progC qs) sig.kinds g ⟨sig.b, M.args o, M.j⟩) : PrimOp where
  sig := sig
  impls := impls
  check := M.check sig.b
  find := M.find sig.b
  ok hN hO hu h := by
    obtain ⟨o, hs, h1, h2, rfl, h3, h4⟩ := M.check_ok h
    exact ok hN hO hu h1 h2 h3 h4

/-! ## The check of a linked program -/

/-- What the linking of a program uses: the names of the front, the entries and the positions of the parameters. -/
structure LinkI where
  N : Ns
  ents : List (Name × Ent)
  ord : Ord

/-- The signatures of the operations. Two operations may have the same builtin. -/
def sigsOf (ops : List PrimOp) (reps : List Rep) : Sigs := ⟨reps, fun b => (ops.find? (·.sig.b == b)).map (·.sig)⟩

/-- The operation `p` has the entry `q`: the kinds are those that `linkB` has used, and the names of the front know its types. -/
def opB (ops : List PrimOp) (P : IProg) (fuel : Nat) (I : LinkI) (q : Name × Ent) (p : PrimOp) : Bool :=
  decide (((sigsOf ops I.N.reps).sig q.2.b).map (·.kinds) = some p.sig.kinds) && decide (∀ r ∈ p.sig.uses, Knows I.N.reps r) &&
    p.check P I.ord fuel I.N q.1 q.2

/-- **The check of the linked program**, with the code of the entries, for the operations `ops`. -/
def linkP (ops : List PrimOp) (A : Tab) (fuel : Nat) (root : Name) (I : LinkI) (qs : List (Decl .impure)) : Bool :=
  let P := progC qs
  linkB (sigsOf ops I.N.reps) A fuel root I.ents qs && decide I.N.ok &&
    (numOps.all fun g => (P.decl? g).isNone && (I.ord.get g).isNone) &&
    I.ents.all fun q => ops.any (opB ops P fuel I q)

/-- **A run with Lean's definitions of the primitive types is a run of the linked program.** The premises are an evaluation and the run. -/
theorem linkP_full {ops : List PrimOp} {A : Tab} {fuel : Nat} {root : Name} {I : LinkI} {qs : List (Decl .impure)}
    (h : linkP ops A fuel root I qs = true) {n k : Nat} (hr : callDecl (progC qs) n root [] = .ok (.num k)) :
    callDecl (progFull (linkD I.ents qs)) (6 + n) root [] = .ok (.num k) := by
  simp only [linkP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.isNone_iff_eq_none, List.any_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine link_full (E := I.N.enc) h1 (fun g e S he hS => ?_) hr
  unfold entOf at he
  obtain ⟨⟨g', e'⟩, h5, rfl⟩ := Option.map_eq_some_iff.1 he
  have h6 : g' = g := by simpa using List.find?_some h5
  subst h6
  obtain ⟨p, -, h7⟩ := h4 _ (List.mem_of_find?_eq_some h5)
  simp only [opB, Bool.and_eq_true, decide_eq_true_eq, hS, Option.map_some, Option.some.injEq] at h7
  rw [h7.1.1]
  exact p.ok h3 h2 h7.1.2 h7.2

end Middle.Inline.Arr
