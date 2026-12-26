import LcnfProof.KlSim.Rec
import LcnfProof.KlSim.TEq
import NaturalModel.LBEvalFuel.Sound

/-!
# The decision `chk` of the relation `ECode`

`chk` walks the LCNF code and the kernel front's λ□ term together and builds the derivation of
`ECode` that `chk_sound` returns:

* `return x`: the term is `x`;
* `let x := v`: the λ□ term `s` of the value (`evalB`: `□`, a unary numeral, a constructor; or a
  call `mkApps h as` of an entry of `C`) is abstracted out of the term (`abst`), and the equation
  `t = fsub [(x, s)] t'` is confirmed by `teq`; a call must sit at a strict position (`strictB`);
* `cases`: the term is a `case` on the variable, alternative by alternative;
* otherwise, a δ or β step at the head of the term (`step?`).

The search (`abst`, the choice of the step) is not part of the trusted base: every syntactic
equation it relies on is checked by `teq` and enters the derivation.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof

variable {T : Tab} {C : List (LBTerm × Name × Bool × List Bool)}

/-! ## Small decisions -/

def memB (x : FVarId) (D : List FVarId) : Bool := D.any (· == x)

theorem memB_sound {x : FVarId} {D : List FVarId} (h : memB x D = true) : x ∈ D := by
  unfold memB at h
  obtain ⟨y, hy, e⟩ := List.any_eq_true.mp h
  rw [← (fv_beq_iff y x).mp e]; exact hy

def nodupB : List FVarId → Bool
  | [] => true
  | x :: xs => !memB x xs && nodupB xs

theorem nodupB_sound : ∀ {xs : List FVarId}, nodupB xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    refine List.nodup_cons.mpr ⟨fun hx => ?_, nodupB_sound h.2⟩
    have : memB x xs = true := List.any_eq_true.mpr ⟨x, hx, (fv_beq_iff x x).mpr rfl⟩
    rw [h.1] at this; cases this

def freshCB (C : List (LBTerm × Name × Bool × List Bool)) (x : FVarId) : Bool :=
  C.all fun e => !hasFVar x e.1

theorem freshCB_sound {x : FVarId} (h : freshCB C x = true) : FreshC C x := by
  intro e he
  have := List.all_eq_true.mp h e he
  simpa using this

mutual
/-- No free variable at all. -/
def noFV : LBTerm → Bool
  | .fvar _ => false
  | .lambda _ b => noFV b
  | .letIn _ b b' => noFV b && noFV b'
  | .app u v => noFV u && noFV v
  | .construct _ _ as => noFVL as
  | .case _ c brs => noFV c && noFVB brs
  | .proj _ c => noFV c
  | .fix ds _ => noFVD ds
  | _ => true
def noFVL : List LBTerm → Bool
  | [] => true
  | a :: as => noFV a && noFVL as
def noFVB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => noFV b && noFVB bs
def noFVD : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => noFV b && noFVD ds
end

mutual
theorem noFV_sound : ∀ {t : LBTerm}, noFV t = true → ∀ x, hasFVar x t = false
  | .box, _, _ | .bvar _, _, _ | .const _, _, _ | .prim _, _, _ => rfl
  | .fvar _, h, _ => by simp [noFV] at h
  | .lambda _ b, h, x => noFV_sound (t := b) h x
  | .letIn _ b b', h, x => by
    simp only [noFV, Bool.and_eq_true] at h; simp [hasFVar, noFV_sound h.1 x, noFV_sound h.2 x]
  | .app u v, h, x => by
    simp only [noFV, Bool.and_eq_true] at h; simp [hasFVar, noFV_sound h.1 x, noFV_sound h.2 x]
  | .construct _ _ as, h, x => noFVL_sound (as := as) h x
  | .case _ c brs, h, x => by
    simp only [noFV, Bool.and_eq_true] at h; simp [hasFVar, noFV_sound h.1 x, noFVB_sound h.2 x]
  | .proj _ c, h, x => noFV_sound (t := c) h x
  | .fix ds _, h, x => noFVD_sound (ds := ds) h x
theorem noFVL_sound : ∀ {as : List LBTerm}, noFVL as = true → ∀ x, hasFVarL x as = false
  | [], _, _ => rfl
  | a :: as, h, x => by
    simp only [noFVL, Bool.and_eq_true] at h; simp [hasFVarL, noFV_sound h.1 x, noFVL_sound h.2 x]
theorem noFVB_sound : ∀ {bs : List (List BinderName × LBTerm)}, noFVB bs = true →
    ∀ x, hasFVarB x bs = false
  | [], _, _ => rfl
  | (_, b) :: bs, h, x => by
    simp only [noFVB, Bool.and_eq_true] at h; simp [hasFVarB, noFV_sound h.1 x, noFVB_sound h.2 x]
theorem noFVD_sound : ∀ {ds : List (@FixDef LBTerm)}, noFVD ds = true → ∀ x, hasFVarD x ds = false
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, h, x => by
    simp only [noFVD, Bool.and_eq_true] at h; simp [hasFVarD, noFV_sound h.1 x, noFVD_sound h.2 x]
end

/-- `x` at a strict position, once. -/
def strictB (x : FVarId) : LBTerm → Bool
  | .fvar y => y == x
  | .app f a => (strictB x f && !hasFVar x a) || (!hasFVar x f && strictB x a)
  | .letIn _ b c => strictB x b && !hasFVar x c
  | .case _ d brs => strictB x d && !hasFVarB x brs
  | .proj _ d => strictB x d
  | _ => false

theorem strictB_sound {x : FVarId} : ∀ {t : LBTerm}, strictB x t = true → StrictAt x t
  | .fvar y, h => by simp only [strictB] at h; rw [(fv_beq_iff y x).mp h]; exact .here
  | .app f a, h => by
    simp only [strictB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .appL (strictB_sound h1) h2
    · exact .appR h1 (strictB_sound h2)
  | .letIn _ b c, h => by
    simp only [strictB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact .letIn (strictB_sound h.1) h.2
  | .case _ d brs, h => by
    simp only [strictB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact .case (strictB_sound h.1) h.2
  | .proj _ d, h => .proj (strictB_sound (t := d) h)
  | .box, h | .bvar _, h | .lambda .., h | .const _, h | .construct .., h | .fix .., h
  | .prim _, h => by simp [strictB] at h

/-- A unary numeral of the inductive `i`. -/
def isNumTI (i : InductiveId) : LBTerm → Bool
  | .construct j 0 List.nil => j == i
  | .app (.construct j 1 List.nil) t => j == i && isNumTI i t
  | _ => false

/-- A unary numeral of some inductive (the search does not abstract inside one): constructors
`1` and `0` of one inductive. -/
def isNumT : LBTerm → Bool
  | .construct _ 0 List.nil => true
  | .app (.construct j 1 List.nil) t => isNumTI j t
  | _ => false

mutual
/-- Replace the subterms equal to `s` by `x`, outside numerals when `stop` (a search; the result
is checked by `teq`). -/
def abst (stop : Bool) (s : LBTerm) (x : FVarId) (t : LBTerm) : LBTerm :=
  if teq t s then .fvar x else
  if stop && isNumT t then t else
  match t with
  | .lambda na b => .lambda na (abst stop s x b)
  | .letIn na b b' => .letIn na (abst stop s x b) (abst stop s x b')
  | .app u v => .app (abst stop s x u) (abst stop s x v)
  | .construct i n as => .construct i n (abstL stop s x as)
  | .case ip c brs => .case ip (abst stop s x c) (abstB stop s x brs)
  | .proj p c => .proj p (abst stop s x c)
  | t => t
def abstL (stop : Bool) (s : LBTerm) (x : FVarId) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => abst stop s x a :: abstL stop s x as
def abstB (stop : Bool) (s : LBTerm) (x : FVarId) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, abst stop s x b) :: abstB stop s x bs
end

/-- Replace one occurrence of `s` at a strict position of `t` by `x` (the function of an
application before its argument). -/
def abstS (s : LBTerm) (x : FVarId) (t : LBTerm) : Option LBTerm :=
  if teq t s then some (.fvar x) else
  match t with
  | .app f a => match abstS s x f with
    | some f' => some (.app f' a)
    | none => (abstS s x a).map (.app f ·)
  | .letIn na b c => (abstS s x b).map (.letIn na · c)
  | .case ip d brs => (abstS s x d).map (.case ip · brs)
  | .proj p d => (abstS s x d).map (.proj p ·)
  | _ => none

/-- The abstraction of a call: every occurrence; if that is not one strict occurrence (a call
shared by CSE), one strict occurrence (the others by `reuse`). -/
def abstC (s : LBTerm) (x : FVarId) (t : LBTerm) : LBTerm :=
  let t1 := abst true s x t
  if strictB x t1 then t1 else (abstS s x t).getD t1

/-- The λ□ argument of an LCNF argument. -/
def argTerm : Arg .pure → LBTerm
  | .fvar y => .fvar y
  | _ => .box

def argsOK (D : List FVarId) (args : List (Arg .pure)) : Bool :=
  args.all fun a => match a with
    | .fvar y => memB y D
    | _ => true

theorem eargs_of_ok {D : List FVarId} : ∀ {args : List (Arg .pure)}, argsOK D args = true →
    List.Forall₂ (EArg D) (args.map argTerm) args
  | [], _ => .nil
  | a :: args, h => by
    simp only [argsOK, List.all_cons, Bool.and_eq_true] at h
    refine .cons ?_ (eargs_of_ok (by simpa [argsOK] using h.2))
    cases a with
    | fvar y => exact .fvar (memB_sound (by simpa using h.1))
    | erased => exact .box (by intro y e; cases e)
    | type _ _ => exact .box (by intro y e; cases e)

theorem iidEq_refl (i : InductiveId) : iidEq i i = true := by simp [iidEq]

theorem ne_of_iidEq {i j : InductiveId} (h : iidEq i j = false) : i ≠ j := by
  intro e; subst e; rw [iidEq_refl] at h; cases h

/-! ## `let` values -/

/-- The first `np` arguments (the parameters of a constructor) are not variables. -/
def parsBoxB (np : Nat) (args : List (Arg .pure)) : Bool :=
  (args.take np).all fun a => match a with
    | .fvar _ => false
    | _ => true

theorem parsBoxB_sound {np : Nat} {args : List (Arg .pure)} (h : parsBoxB np args = true) :
    ∀ a ∈ (args.map argTerm).take np, a = .box := by
  intro a ha
  rw [← List.map_take] at ha
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  have := List.all_eq_true.mp h a' ha'
  cases a' with
  | fvar y => simp at this
  | erased => rfl
  | type _ _ => rfl

/-! ## Numerals, recognised by their number

The λ□ term of the LCNF literal `n` is the unary numeral `numL T.iid n`, a term of `n + 1` nodes;
the kernel front's body holds the same numeral (`nat := .peano`). `numVal?` reads a numeral's
number by a loop (`numValAux` calls itself in tail position: no stack); the search of closed
redexes (`closedRedex`, `closedRedexG`) stops at a numeral through it. `litFitsB t v` relates a
literal only when it is below the number of nodes of the kernel term `t` it is checked against,
so that the numerals the check builds for literals (`evalB`) are no larger than its input. -/

/-- The number of the numeral `t` of the inductive `i`, below `acc` constructors `1` (a loop). -/
def numValAux (i : InductiveId) : Nat → LBTerm → Option Nat
  | acc, .construct j 0 List.nil => if iidEq j i then some acc else none
  | acc, .app (.construct j 1 List.nil) t => if iidEq j i then numValAux i (acc + 1) t else none
  | _, _ => none

/-- **The iterative recogniser of unary numerals**: the inductive and the number of a numeral. -/
def numVal? : LBTerm → Option (InductiveId × Nat)
  | .construct j 0 List.nil => some (j, 0)
  | .app (.construct j 1 List.nil) t => (numValAux j 1 t).map fun n => (j, n)
  | _ => none

theorem numValAux_sound {i : InductiveId} :
    ∀ {acc : Nat} {t : LBTerm} {n : Nat}, numValAux i acc t = some n →
      ∃ m, n = acc + m ∧ t = LM.Init.numL i m
  | acc, .construct j 0 List.nil, n, h => by
    simp only [numValAux] at h
    split at h
    · rename_i hj
      cases h
      exact ⟨0, rfl, by rw [iidEq_sound hj]; rfl⟩
    · cases h
  | acc, .app (.construct j 1 List.nil) t, n, h => by
    simp only [numValAux] at h
    split at h
    · rename_i hj
      obtain ⟨m, rfl, rfl⟩ := numValAux_sound h
      refine ⟨m + 1, by omega, ?_⟩
      rw [iidEq_sound hj]; rfl
    · cases h
  | _, .box, _, h | _, .bvar _, _, h | _, .fvar _, _, h | _, .lambda .., _, h
  | _, .letIn .., _, h | _, .const _, _, h | _, .case .., _, h | _, .proj .., _, h
  | _, .fix .., _, h | _, .prim _, _, h => by simp [numValAux] at h
  | _, .construct _ (_ + 1) _, _, h | _, .construct _ 0 (_ :: _), _, h => by simp [numValAux] at h
  | _, .app (.construct _ 0 _) _, _, h | _, .app (.construct _ (_ + 2) _) _, _, h
  | _, .app (.construct _ 1 (_ :: _)) _, _, h => by simp [numValAux] at h
  | _, .app .box _, _, h | _, .app (.bvar _) _, _, h | _, .app (.fvar _) _, _, h
  | _, .app (.lambda ..) _, _, h | _, .app (.letIn ..) _, _, h | _, .app (.app ..) _, _, h
  | _, .app (.const _) _, _, h | _, .app (.case ..) _, _, h | _, .app (.proj ..) _, _, h
  | _, .app (.fix ..) _, _, h | _, .app (.prim _) _, _, h => by simp [numValAux] at h

/-- **Soundness of the recogniser**: `numVal? t = some (i, n)` means `t = numL i n`.
Counterpart: none (MetaRocq's and CertiRocq's λ□ have no unary numerals of `Nat`; CertiRocq
compiles `Nat` literals as constructor terms and compares them structurally). -/
theorem numVal?_sound {t : LBTerm} {i : InductiveId} {n : Nat} (h : numVal? t = some (i, n)) :
    t = LM.Init.numL i n := by
  unfold numVal? at h
  split at h
  · cases h; rfl
  · rename_i j t'
    obtain ⟨m, hm, hmap⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    obtain ⟨k, rfl, rfl⟩ := numValAux_sound hm
    rw [Nat.add_comm]; rfl
  · cases h

mutual
/-- The number of nodes of a term. -/
def lbSize : LBTerm → Nat
  | .lambda _ b => lbSize b + 1
  | .letIn _ b b' => lbSize b + lbSize b' + 1
  | .app u v => lbSize u + lbSize v + 1
  | .construct _ _ as => lbSizeL as + 1
  | .case _ d brs => lbSize d + lbSizeB brs + 1
  | .proj _ d => lbSize d + 1
  | .fix ds _ => lbSizeD ds + 1
  | _ => 1
def lbSizeL : List LBTerm → Nat
  | [] => 0
  | a :: as => lbSize a + lbSizeL as
def lbSizeB : List (List BinderName × LBTerm) → Nat
  | [] => 0
  | (_, b) :: bs => lbSize b + lbSizeB bs
def lbSizeD : List (@FixDef LBTerm) → Nat
  | [] => 0
  | ⟨_, b, _⟩ :: ds => lbSize b + lbSizeD ds
end

/-- **The scope check of literals** at a `let`: a literal `n` is related (and its numeral of
`n + 1` nodes built) only when `n` is below the number of nodes of the kernel term `t` the `let`
is checked against, so that the check builds no term larger than its input. -/
def litFitsB (t : LBTerm) : LetValue .pure → Bool
  | .lit (.nat n) => decide (n < lbSize t)
  | _ => true

/-- **Soundness of `litFitsB`**: a literal that passes is below the size of the kernel term.
Counterpart: none (a scope check of the translation validator). -/
theorem litFitsB_lit {t : LBTerm} {n : Nat} (h : litFitsB t (.lit (.nat n)) = true) :
    n < lbSize t := by
  simpa [litFitsB] using h

/-- The λ□ term of a `let` value that is a value, and whether it is a number. `cinv` gives the
λ□ constructor of an LCNF constructor. -/
def evalB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (D N : List FVarId) :
    LetValue .pure → Option (LBTerm × Bool)
  | .erased => some (.box, false)
  | .lit (.nat n) => some (LM.Init.numL T.iid n, true)
  | .const c _ args _ =>
    if c = ``Nat.zero then
      (if args.size = 0 then some (.construct T.iid 0 List.nil, true) else none)
    else if c = ``Nat.succ then
      match args.toList with
      | [.fvar y] =>
        if memB y N then some (.app (.construct T.iid 1 List.nil) (.fvar y), true) else none
      | _ => none
    else
      match cinv c with
      | some (ind, ci) =>
        match T.P.ctor? c, lookupCtor T.lenv ind ci with
        | some (np, nf), some (m, i, cd) =>
          if !iidEq ind T.iid && decide (T.cn ind ci = some c) && m.npars == np && cd.nargs == nf &&
              !i.propositional && args.size == np + nf && argsOK D args.toList &&
              parsBoxB np args.toList then
            some (mkApps (.construct ind ci List.nil) (args.toList.map argTerm), false)
          else none
        | _, _ => none
      | none => none
  | _ => none

theorem evalB_sound {cinv : Name → Option (InductiveId × Nat)} {D N : List FVarId} :
    ∀ {lv : LetValue .pure} {s : LBTerm} {b : Bool}, evalB T cinv D N lv = some (s, b) →
      EVal T D N s lv b := by
  intro lv s b h
  match lv, h with
  | .erased, h => simp only [evalB, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .erased
  | .lit (.nat n), h =>
    simp only [evalB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .lit
  | .const c us args hp, h =>
    simp only [evalB] at h
    by_cases hz : c = ``Nat.zero
    · subst hz
      rw [if_pos rfl] at h
      by_cases ha : args.size = 0
      · rw [if_pos ha] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨l⟩ := args
        simp only [Array.size] at ha
        rw [List.length_eq_zero_iff] at ha
        subst ha
        exact .zero
      · rw [if_neg ha] at h; cases h
    · rw [if_neg hz] at h
      by_cases hs : c = ``Nat.succ
      · subst hs
        rw [if_pos rfl] at h
        obtain ⟨l⟩ := args
        simp only [Array.toList] at h
        match l, h with
        | [.fvar y], h =>
          simp only at h
          by_cases hy : memB y N = true
          · rw [if_pos hy] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .succ (memB_sound hy)
          · rw [if_neg hy] at h; cases h
      · rw [if_neg hs] at h
        cases hc : cinv c with
        | none => rw [hc] at h; cases h
        | some p =>
          obtain ⟨ind, ci⟩ := p
          rw [hc] at h
          simp only at h
          cases hpc : T.P.ctor? c with
          | none => rw [hpc] at h; cases h
          | some q =>
            obtain ⟨np, nf⟩ := q
            cases hl : lookupCtor T.lenv ind ci with
            | none => rw [hpc, hl] at h; cases h
            | some r =>
              obtain ⟨m, i, cd⟩ := r
              rw [hpc, hl] at h
              simp only at h
              split at h
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
                  decide_eq_true_eq] at hcond
                obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hcond
                exact .ctor (ne_of_iidEq h1) h2 hz hs hpc hl h3 h4 h5
                  (by simp [h6]) (by simpa using eargs_of_ok h7) (parsBoxB_sound h8)
              · cases h
  | .proj .., h => simp [evalB] at h
  | .fvar .., h => simp [evalB] at h
  | .lit (.str _), h => simp [evalB] at h
  | .lit (.uint8 _), h => simp [evalB] at h
  | .lit (.uint16 _), h => simp [evalB] at h
  | .lit (.uint32 _), h => simp [evalB] at h
  | .lit (.uint64 _), h => simp [evalB] at h
  | .lit (.usize _), h => simp [evalB] at h

/-! ## Calls -/

def natArgsOK (N : List FVarId) (args : List (Arg .pure)) (nb : List Bool) : Bool :=
  (List.range nb.length).all fun i => match nb[i]?, args[i]? with
    | some true, some (.fvar y) => memB y N
    | some true, _ => false
    | _, _ => true

/-- `s` occurs in `t` (its abstraction at `x` introduces `x`; `x` is not free in `t`). -/
def occB (x : FVarId) (t s : LBTerm) : Bool := !hasFVar x t && hasFVar x (abst true s x t)

/-- The call of `g`: the first entry of `C` whose call satisfies `okf` (in the checker: occurs in
the kernel term), the λ□ term of the call and whether it is a number. -/
def callB (C : List (LBTerm × Name × Bool × List Bool)) (D N : List FVarId) (g : Name)
    (args : Array (Arg .pure)) (okf : LBTerm → Bool) : Option (LBTerm × Bool) :=
  match C.find? (fun e => e.2.1 == g && okf (mkApps e.1 (args.toList.map argTerm)) &&
      argsOK D args.toList && args.toList.length == e.2.2.2.length &&
      natArgsOK N args.toList e.2.2.2) with
  | some (h, _, b, _) => some (mkApps h (args.toList.map argTerm), b)
  | none => none

theorem callB_sound {D N : List FVarId} {g : Name} {args : Array (Arg .pure)} {s : LBTerm}
    {b : Bool} {okf : LBTerm → Bool} (h : callB C D N g args okf = some (s, b)) :
    ∃ hd nb, (hd, g, b, nb) ∈ C ∧ s = mkApps hd (args.toList.map argTerm) ∧
      List.Forall₂ (EArg D) (args.toList.map argTerm) args.toList ∧
      (args.toList.map argTerm).length = nb.length ∧
      (∀ i : Nat, nb[i]? = some true → ∃ y, (args.toList.map argTerm)[i]? = some (LBTerm.fvar y) ∧ y ∈ N) := by
  unfold callB at h
  split at h
  · rename_i hd g' b' nb hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hm := List.mem_of_find?_eq_some hf
    have hg := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨⟨⟨hg, -⟩, h1⟩, h2⟩, h3⟩ := hg
    subst hg
    refine ⟨hd, nb, hm, rfl, eargs_of_ok h1, by simpa using h2, fun i hi => ?_⟩
    have := List.all_eq_true.mp h3 i (List.mem_range.mpr (by
      rcases Nat.lt_or_ge i nb.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hi; cases hi))
    rw [hi] at this
    cases ha : args.toList[i]? with
    | none => rw [ha] at this; cases this
    | some a =>
      rw [ha] at this
      cases a with
      | fvar y => exact ⟨y, by simp [ha, argTerm], memB_sound this⟩
      | erased => cases this
      | type _ _ => cases this
  · cases h

/-! ## Head steps -/

theorem mkApps_spine : ∀ t : LBTerm, mkApps (spine t).1 (spine t).2 = t
  | .app f a => by
    show mkApps (spine f).1 ((spine f).2 ++ [a]) = _
    rw [mkApps_snoc, mkApps_spine f]
  | .box | .bvar _ | .fvar _ | .lambda .. | .letIn .. | .const _ | .construct .. | .case ..
  | .proj .. | .fix .. | .prim _ => rfl

/-- The depth of an application chain (the number of a candidate numeral). -/
def succCount : LBTerm → Nat
  | .app _ t => succCount t + 1
  | _ => 0

/-- A β-argument that is a value (`EArgV T D a a`). -/
def argV0 (T : Tab) (D : List FVarId) (a : LBTerm) : Bool :=
  match a with
  | .fvar y => memB y D
  | .box => true
  | .lambda .. => true
  | .construct ind c List.nil => (lookupCtor T.lenv ind c).isSome
  | a => teq a (LM.Init.numL T.iid (succCount a))

theorem argV0_sound {D : List FVarId} {a : LBTerm} (h : argV0 T D a = true) : EArgV T D a a := by
  unfold argV0 at h
  split at h
  · exact .fvar (memB_sound h)
  · exact .box
  · exact .lambda
  · exact .ctor0 h
  · rw [teq_sound h]; exact .numL

/-- The value of a β-argument (`EArgV`), if the check finds one. -/
def argVB (T : Tab) (D : List FVarId) (a : LBTerm) : Option LBTerm :=
  match a with
  | .const kn =>
    match lookupConst T.lenv kn with
    | some cb => match cb.cst_body with
      | some B => if noFV B && argV0 T D B then some B else none
      | none => none
    | none => none
  | a => if argV0 T D a then some a else none

theorem argVB_sound {D : List FVarId} {a w : LBTerm} (h : argVB T D a = some w) : EArgV T D a w := by
  unfold argVB at h
  split at h
  · rename_i kn
    split at h
    · rename_i cb hl
      split at h
      · rename_i B hb
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true] at hc
          exact .const hl hb (noFV_sound hc.1) (argV0_sound hc.2)
        · cases h
      · cases h
    · cases h
  · split at h
    · rename_i hc; cases h; exact argV0_sound hc
    · cases h

/-! ## Run-time types -/

open LcnfProof.Total (RTy HasTy)

def tyVarB (T : Tab) (D N : List FVarId) (y : FVarId) (u : RTy) : Bool :=
  memB y D && (T.ty y == some u || (u == .nat && memB y N))

theorem tyVarB_sound {D N : List FVarId} {y : FVarId} {u : RTy} (h : tyVarB T D N y u = true) :
    TyVar T D N y u := by
  unfold tyVarB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := h
  · exact ⟨memB_sound h1, .inl h2⟩
  · exact ⟨memB_sound h1, .inr ⟨h2, memB_sound h3⟩⟩

/-- `LetTy`, decided. -/
def letTyB (T : Tab) (D N : List FVarId) (lv : LetValue .pure) (b : Bool) : RTy → Bool
  | .nat => b
  | .erased => match lv with
    | .erased => true
    | _ => false
  | .list u => match lv with
    | .const n _ args _ => n == ``List.nil || (n == ``List.cons && match args.toList with
        | [_, .fvar h, .fvar tl] => tyVarB T D N h u && tyVarB T D N tl (.list u)
        | _ => false)
    | _ => false
  | .prod a b' => match lv with
    | .const n _ args _ => n == ``Prod.mk && match args.toList with
        | [_, _, .fvar p, .fvar q] => tyVarB T D N p a && tyVarB T D N q b'
        | _ => false
    | _ => false

theorem letTyB_sound {D N : List FVarId} {lv : LetValue .pure} {b : Bool} :
    ∀ {u : RTy}, letTyB T D N lv b u = true → LetTy T D N lv b u
  | .nat, h => h
  | .erased, h => by
    cases lv <;> first | rfl | simp [letTyB] at h
  | .list u, h => by
    cases lv with
    | const n us args _ =>
      simp only [letTyB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with rfl | ⟨rfl, h⟩
      · exact .inl ⟨us, args, rfl⟩
      · split at h
        · rename_i a hh tl ha
          simp only [Bool.and_eq_true] at h
          exact .inr ⟨us, args, a, hh, tl, rfl, ha, tyVarB_sound h.1, tyVarB_sound h.2⟩
        · cases h
    | _ => simp [letTyB] at h
  | .prod a b', h => by
    cases lv with
    | const n us args _ =>
      simp only [letTyB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · rename_i x y p q ha
        simp only [Bool.and_eq_true] at h
        exact ⟨us, args, x, y, p, q, rfl, ha, tyVarB_sound h.1, tyVarB_sound h.2⟩
      · cases h
    | _ => simp [letTyB] at h

/-- The type premise of `letV`. -/
def tyLetB (T : Tab) (D N : List FVarId) (x : FVarId) (lv : LetValue .pure) (b : Bool) : Bool :=
  match T.ty x with
  | some u => letTyB T D N lv b u
  | none => true

theorem tyLetB_sound {D N : List FVarId} {x : FVarId} {lv : LetValue .pure} {b : Bool}
    (h : tyLetB T D N x lv b = true) : ∀ u, T.ty x = some u → LetTy T D N lv b u := by
  intro u hu
  unfold tyLetB at h
  rw [hu] at h
  exact letTyB_sound h

/-- The fuel of `retTyK` in the checker. -/
def retFuel : Nat := 100000

/-- The type premise of `letC` on the result. -/
def tyResB (T : Tab) (g : Name) (b : Bool) (x : FVarId) : Bool :=
  match T.ty x with
  | none => true
  | some u => (u == .nat && b) || match T.P.decl? g with
    | some dg => match dg.value with
      | .code body => retTyK (T.tyd g) retFuel body u
      | _ => false
    | none => false

theorem tyResB_sound {g : Name} {b : Bool} {x : FVarId} (h : tyResB T g b x = true) :
    ∀ u, T.ty x = some u → (u = .nat ∧ b = true) ∨
      ∃ dg body f, T.P.decl? g = some dg ∧ dg.value = .code body ∧
        retTyK (T.tyd g) f body u = true := by
  intro u hu
  unfold tyResB at h
  rw [hu] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact .inl h
  · right
    split at h
    · rename_i dg hdg
      split at h
      · rename_i body hv
        exact ⟨dg, body, retFuel, hdg, hv, h⟩
      · cases h
    · cases h

/-- The type premise of `letC` on the arguments. -/
def tyArgsB (T : Tab) (D N : List FVarId) (g : Name) (args : Array (Arg .pure)) : Bool :=
  match T.P.decl? g with
  | none => true
  | some dg => (List.range (declParams dg).length).all fun i =>
      match (declParams dg)[i]? with
      | some p => match T.tyd g p with
        | some u => match args.toList[i]? with
          | some (.fvar y) => tyVarB T D N y u
          | _ => false
        | none => true
      | none => true

theorem tyArgsB_sound {D N : List FVarId} {g : Name} {args : Array (Arg .pure)}
    (h : tyArgsB T D N g args = true) :
    ∀ dg, T.P.decl? g = some dg → ∀ (i : Nat) (p : FVarId) (u : RTy),
      (declParams dg)[i]? = some p → T.tyd g p = some u →
      ∃ y, args.toList[i]? = some (.fvar y) ∧ TyVar T D N y u := by
  intro dg hdg i p u hp hu
  unfold tyArgsB at h
  rw [hdg] at h
  have hi : i < (declParams dg).length := by
    rcases Nat.lt_or_ge i (declParams dg).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hp; cases hp
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [hp] at this
  simp only [hu] at this
  split at this
  · rename_i y hy
    exact ⟨y, hy, tyVarB_sound this⟩
  · cases this

/-- The type premise of `cases` on the fields `ps` of `name`. -/
def tyFieldsB (T : Tab) (x : FVarId) (name : Name) (pars : Nat) (ps : List FVarId) : Bool :=
  (List.range ps.length).all fun i =>
    match ps[i]? with
    | some p => match T.ty p with
      | some u => match T.ty x with
        | some td => match td.fields name with
          | some (np, fts) => np == pars && fts[i]? == some u
          | none => false
        | none => false
      | none => true
    | none => true

theorem tyFieldsB_sound {x : FVarId} {name : Name} {pars : Nat} {ps : List FVarId}
    (h : tyFieldsB T x name pars ps = true) :
    ∀ (i : Nat) (p : FVarId) (u : RTy), ps[i]? = some p → T.ty p = some u →
      ∃ td fts, T.ty x = some td ∧ td.fields name = some (pars, fts) ∧ fts[i]? = some u := by
  intro i p u hp hu
  have hi : i < ps.length := by
    rcases Nat.lt_or_ge i ps.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hp; cases hp
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [hp] at this
  simp only [hu] at this
  split at this
  · rename_i td htd
    split at this
    · rename_i np fts hf
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨rfl, h2⟩ := this
      exact ⟨td, fts, htd, hf, h2⟩
    · cases this
  · cases this

/-- The type premise of `casesNat` on the predecessor. -/
def tyNatB (T : Tab) (p : FVarId) : Bool :=
  match T.ty p with
  | some u => u == .nat
  | none => true

theorem tyNatB_sound {p : FVarId} (h : tyNatB T p = true) : ∀ u, T.ty p = some u → u = .nat := by
  intro u hu
  unfold tyNatB at h
  rw [hu] at h
  simpa using h

/-! ## The checker -/

/-- The recursive checker. -/
abbrev Kc := Bool → List FVarId → List FVarId → List (FVarId × LBTerm) → LBTerm → Code .pure → Bool

def chkRet (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm)
    (c : Code .pure) : Bool :=
  match c with
  | .return x =>
    ((match t with
      | .fvar y => y == x
      | _ => false) || K.any (fun e => e.1 == x && teq e.2 t)) && memB x D && (!R || memB x N)
  | _ => false

def chkLetC (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (k : Kc) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match c with
  | .let d kc =>
    match d.value with
    | .const g _ args _ =>
      match callB C D N g args (occB d.fvarId t) with
      | some (s, b) =>
        let t' := abstC s d.fvarId t
        teq (fsub (List.cons (d.fvarId, s) List.nil) t') t && strictB d.fvarId t' &&
          freshCB C d.fvarId && tyResB T g b d.fvarId && tyArgsB T D N g args &&
          k R (d.fvarId :: D) (bindN N d.fvarId b) (addK K d.fvarId s) t' kc
      | none => false
    | _ => false
  | _ => false

def chkLetV (T : Tab) (C : List (LBTerm × Name × Bool × List Bool))
    (cinv : Name → Option (InductiveId × Nat)) (k : Kc) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match c with
  | .let d kc =>
    if litFitsB t d.value = false then false else
    match evalB T cinv D N d.value with
    | some (s, b) =>
      let t' := abst true s d.fvarId t
      teq (fsub (List.cons (d.fvarId, s) List.nil) t') t && freshCB C d.fvarId &&
        tyLetB T D N d.fvarId d.value b &&
        k R (d.fvarId :: D) (bindN N d.fvarId b) (addK K d.fvarId s) t' kc
    | none => false
  | _ => false

theorem chkRet_sound {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm}
    {c : Code .pure} (h : chkRet R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkRet at h
  split at h
  · rename_i x
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hR : R = true → x ∈ N := fun hR => by
      rcases h3 with h3 | h3
      · rw [hR] at h3; cases h3
      · exact memB_sound h3
    rcases h1 with h1 | h1
    · split at h1
      · rename_i y
        rw [(fv_beq_iff y x).mp h1]
        exact .ret (memB_sound h2) hR
      · cases h1
    · obtain ⟨⟨y, u⟩, hm, he⟩ := List.any_eq_true.mp h1
      simp only [Bool.and_eq_true] at he
      rw [← (fv_beq_iff y x).mp he.1, ← teq_sound he.2]
      rw [← (fv_beq_iff y x).mp he.1] at h2 hR
      exact .retK hm (memB_sound h2) hR
  · cases h

theorem chkLetC_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkLetC T C k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkLetC at h
  split at h
  · rename_i d kc
    split at h
    · rename_i g us args hp hv
      split at h
      · rename_i s b hcb
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩, h4⟩ := h
        obtain ⟨hd, nb, hm, rfl, hargs, hal, hnat⟩ := callB_sound hcb
        exact .letC hv hm hargs hal hnat (freshCB_sound h3) (strictB_sound h2) (tyResB_sound h5)
          (tyArgsB_sound h6) (hk _ _ _ _ _ _ h4) (teq_sound h1).symm
      · cases h
    · cases h
  · cases h

theorem chkLetV_sound {cinv : Name → Option (InductiveId × Nat)} {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkLetV T C cinv k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkLetV at h
  split at h
  · rename_i d kc
    split at h
    · cases h
    split at h
    · rename_i s b hev
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ := h
      exact .letV (evalB_sound hev) (freshCB_sound h2) (tyLetB_sound h4) (hk _ _ _ _ _ _ h3)
        (teq_sound h1).symm
    · cases h
  · cases h

/-- `cases` on a constructor of an inductive other than `Nat`. -/
def chkCtor (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (k : Kc) (R : Bool)
    (D N : List FVarId) (K : List (FVarId × LBTerm)) (ind : InductiveId) (pars : Nat) (brs : List (List BinderName × LBTerm))
    (cs : Cases .pure) : Bool :=
  !iidEq ind T.iid && memB cs.discr D && decide (indIsPropAndPars T.lenv ind = some (false, pars)) &&
  (List.range brs.length).all fun c =>
    match brs[c]? with
    | some br =>
      match T.cn ind c with
      | some name =>
        match altFor cs.alts.toList name with
        | some (ps, code) =>
          ps.length == br.1.length && nodupB ps &&
            ps.all (fun p => !hasFVar p br.2 && !memB p N && freshCB C p) &&
            tyFieldsB T cs.discr name pars ps &&
            k R (ps ++ D) (natF T ps ++ N) (altK K cs.discr ind pars c ps)
              (substl (ps.map .fvar).reverse br.2) code
        | none => false
      | none => false
    | none => false

/-- `cases` on `Nat`. -/
def chkNat (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (k : Kc) (R : Bool)
    (D N : List FVarId) (K : List (FVarId × LBTerm)) (pars : Nat) (brs : List (List BinderName × LBTerm))
    (cs : Cases .pure) : Bool :=
  pars == 0 && memB cs.discr D &&
  match brs with
  | [(_, z), (_, s)] =>
    match altFor cs.alts.toList ``Nat.zero, altFor cs.alts.toList ``Nat.succ with
    | some (_, cz), some ([p], cs') =>
      let Z := LBTerm.construct T.iid 0 List.nil
      let z0 := abst false Z cs.discr z
      let S := substl (List.cons (.fvar p) List.nil) s
      let SP := LBTerm.app (.construct T.iid 1 List.nil) (.fvar p)
      let s0 := abst false SP cs.discr S
      !hasFVar p s && !(p == cs.discr) && freshCB C p && tyNatB T p &&
        ((teq (fsub (List.cons (cs.discr, Z) List.nil) z) z && k R D N ((cs.discr, Z) :: K) z cz) ||
          (teq (fsub (List.cons (cs.discr, Z) List.nil) z0) z && k R D N ((cs.discr, Z) :: K) z0 cz)) &&
        ((teq (fsub (List.cons (cs.discr, SP) List.nil) S) S &&
            k R (p :: D) (p :: N) ((cs.discr, SP) :: dropK K p) S cs') ||
          (teq (fsub (List.cons (cs.discr, SP) List.nil) s0) S &&
            k R (p :: D) (p :: N) ((cs.discr, SP) :: dropK K p) s0 cs'))
    | _, _ => false
  | _ => false

def chkCases (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (k : Kc) (R : Bool)
    (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match c, t with
  | .cases cs, .case (ind, pars) (.fvar y) brs =>
    (y == cs.discr) &&
      (if iidEq ind T.iid then chkNat T C k R D N K pars brs cs
       else chkCtor T C k R D N K ind pars brs cs)
  | _, _ => false

theorem chkCtor_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {ind : InductiveId} {pars : Nat}
    {brs : List (List BinderName × LBTerm)} {cs : Cases .pure}
    (h : chkCtor T C k R D N K ind pars brs cs = true) :
    ECode T C R D N K (.case (ind, pars) (.fvar cs.discr) brs) (.cases cs) := by
  unfold chkCtor at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hall : ∀ c br, brs[c]? = some br → _ := fun c br hb =>
    List.all_eq_true.mp h4 c (List.mem_range.mpr (by
      rcases Nat.lt_or_ge c brs.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hb; cases hb))
  refine .cases (memB_sound h2) (ne_of_iidEq h1) h3 (fun c br hb => ?_) (fun c br name ps code hb hn ha => ?_)
  · have := hall c br hb
    rw [hb] at this
    simp only at this
    split at this
    · rename_i name hn
      split at this
      · rename_i ps code ha
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true] at this
        obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, -⟩ := this
        refine ⟨name, ps, code, hn, ha, e1, nodupB_sound e2, fun p hp => (e3 p hp).1.1,
          fun p hp hpN => ?_, fun p hp => freshCB_sound (e3 p hp).2, tyFieldsB_sound e4⟩
        have := (e3 p hp).1.2
        rw [show memB p N = true from List.any_eq_true.mpr ⟨p, hpN, (fv_beq_iff p p).mpr rfl⟩] at this
        cases this
      · cases this
    · cases this
  · have := hall c br hb
    simp only [hb, hn, ha, Bool.and_eq_true] at this
    exact hk _ _ _ _ _ _ this.2

theorem chkNat_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {pars : Nat}
    {brs : List (List BinderName × LBTerm)} {cs : Cases .pure}
    (h : chkNat T C k R D N K pars brs cs = true) :
    ECode T C R D N K (.case (T.iid, pars) (.fvar cs.discr) brs) (.cases cs) := by
  unfold chkNat at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, h2⟩, h3⟩ := h
  split at h3
  · rename_i nz z ns s
    split at h3
    · rename_i psz cz p cs' hz hs
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h3
      obtain ⟨⟨⟨⟨⟨e1, e0⟩, e2⟩, e5⟩, e3⟩, e4⟩ := h3
      have hpd : p ≠ cs.discr := fun e => by rw [e, (fv_beq_iff _ _).mpr rfl] at e0; cases e0
      obtain ⟨z0, hz0, hz0'⟩ : ∃ z0, z = fsub (List.cons (cs.discr, .construct T.iid 0 List.nil) List.nil) z0 ∧
          ECode T C R D N ((cs.discr, .construct T.iid 0 List.nil) :: K) z0 cz := by
        rcases e3 with ⟨f1, f2⟩ | ⟨f1, f2⟩
        · exact ⟨_, (teq_sound f1).symm, hk _ _ _ _ _ _ f2⟩
        · exact ⟨_, (teq_sound f1).symm, hk _ _ _ _ _ _ f2⟩
      obtain ⟨s0, hs0, hs0'⟩ : ∃ s0, substl (List.cons (.fvar p) List.nil) s =
          fsub (List.cons (cs.discr, .app (.construct T.iid 1 List.nil) (.fvar p)) List.nil) s0 ∧
          ECode T C R (p :: D) (p :: N)
            ((cs.discr, .app (.construct T.iid 1 List.nil) (.fvar p)) :: dropK K p) s0 cs' := by
        rcases e4 with ⟨f1, f2⟩ | ⟨f1, f2⟩
        · exact ⟨_, (teq_sound f1).symm, hk _ _ _ _ _ _ f2⟩
        · exact ⟨_, (teq_sound f1).symm, hk _ _ _ _ _ _ f2⟩
      exact .casesNat (memB_sound h2) hz hs e1 hpd (freshCB_sound e2) (tyNatB_sound e5) hz0 hs0
        hz0' hs0'
    · cases h3
  · cases h3

theorem chkCases_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkCases T C k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkCases at h
  split at h
  · rename_i cs ind pars y brs
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [(fv_beq_iff y cs.discr).mp h1]
    split at h2
    · rename_i hi
      have := iidEq_sound hi
      subst this
      exact chkNat_sound hk h2
    · exact chkCtor_sound hk h2
  · cases h

/-- The variables of the fields of a `case` against a projection: field `i` is `y`, the others
are fresh names. -/
def projPs (n i : Nat) (y : FVarId) : List FVarId :=
  (List.range n).map fun j => if j == i then y else ⟨Name.mkNum `_klsim_pf j⟩

theorem memB_false {x : FVarId} {D : List FVarId} (h : memB x D = false) : x ∉ D := by
  intro hx
  rw [show memB x D = true from List.any_eq_true.mpr ⟨x, hx, (fv_beq_iff x x).mpr rfl⟩] at h
  cases h

/-- **`caseProj`**: a projection of LCNF against a λ□ `case` with one branch. -/
def chkProj (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (k : Kc) (R : Bool)
    (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match c, t with
  | .let d kc, .case (ind, pars) (.fvar x) (List.cons (ns, br) List.nil) =>
    match d.value with
    | .proj _ i x' _ =>
      match T.cn ind 0 with
      | some name => match T.P.ctor? name with
        | some _ =>
          let ps := projPs ns.length i d.fvarId
          (x' == x) && memB x D && !iidEq ind T.iid &&
            decide (indIsPropAndPars T.lenv ind = some (false, pars)) && decide (i < ns.length) &&
            nodupB ps &&
            ps.all (fun p => !hasFVar p br && freshCB C p &&
              (p == d.fvarId || (!memB p D && !memB p N))) &&
            (T.ty d.fvarId).isNone &&
            k R (d.fvarId :: D) (bindN N d.fvarId false) (dropKs K ps)
              (substl (ps.map .fvar).reverse br) kc
        | none => false
      | none => false
    | _ => false
  | _, _ => false

theorem chkProj_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkProj T C k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkProj at h
  split at h
  · rename_i d kc ind pars x ns br
    split at h
    · rename_i tn i x' hp hv
      split at h
      · rename_i name hcn
        split at h
        · rename_i npf hP
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
            List.all_eq_true, Option.isNone_iff_eq_none] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h9⟩, h10⟩ := h
          rw [(fv_beq_iff x' x).mp h1] at hv
          have hpl : (projPs ns.length i d.fvarId).length = ns.length := by simp [projPs]
          have hpi : (projPs ns.length i d.fvarId)[i]? = some d.fvarId := by
            simp [projPs, h5]
          refine .caseProj (np := npf.1) (nf := npf.2) hv (memB_sound h2) (ne_of_iidEq h3) h4 hcn
            hP hpl (nodupB_sound h6) hpi (fun p hp => ?_) (fun p hp => ?_) (fun p hp hpd => ?_) h9
            (hk _ _ _ _ _ _ h10)
          · have := (h7 p hp).1.1
            simpa using this
          · exact freshCB_sound (h7 p hp).1.2
          · have := (h7 p hp).2
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
            rcases this with e | ⟨e1, e2⟩
            · exact absurd ((fv_beq_iff _ _).mp e) hpd
            · exact ⟨memB_false e1, memB_false e2⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Projections -/

/-- `n` λs and the body. -/
def peelC : Nat → LBTerm → Option (List BinderName × LBTerm)
  | 0, t => some ([], t)
  | n + 1, .lambda na b => (peelC n b).map fun p => (na :: p.1, p.2)
  | _ + 1, _ => none

theorem peelC_sound : ∀ {n : Nat} {t : LBTerm} {ns : List BinderName} {B : LBTerm},
    peelC n t = some (ns, B) → t = lams ns B ∧ ns.length = n
  | 0, t, ns, B, h => by
    simp only [peelC, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | n + 1, .lambda na b, ns, B, h => by
    simp only [peelC, Option.map_eq_some_iff] at h
    obtain ⟨⟨ns', B'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨rfl, rfl⟩ := peelC_sound h1
    exact ⟨rfl, rfl⟩
  | _ + 1, .box, _, _, h | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _, _, _, h
  | _ + 1, .letIn .., _, _, h | _ + 1, .app .., _, _, h | _ + 1, .const _, _, _, h
  | _ + 1, .construct .., _, _, h | _ + 1, .case .., _, _, h | _ + 1, .proj .., _, _, h
  | _ + 1, .fix .., _, _, h | _ + 1, .prim _, _, _, h => by simp [peelC] at h

/-- The projection that `s` computes on the value of `x`: `proj p x`, or a projection function
`λ … self. proj p self` applied to `□`s and `x`. -/
def projOf (T : Tab) (x : FVarId) (s : LBTerm) : Option ProjectionInfo :=
  match s with
  | .proj p (.fvar y) => if y == x then some p else none
  | _ => match spine s with
    | (.const kn, as) => match as.reverse with
      | .fvar y :: bs =>
        if y == x && bs.all (fun a => teq a .box) then
          match lookupConst T.lenv kn with
          | some cb => match cb.cst_body with
            | some B => match peelC as.length B with
              | some (_, .proj p (.bvar 0)) => some p
              | _ => none
            | none => none
          | none => none
        else none
      | _ => none
    | _ => none

theorem box_self {r : LBTerm} (h : LBEval defaultFlags T.lenv .box r) : r = .box :=
  Test.LBEval.deterministic h (.atom rfl)

theorem projOf_sound {x : FVarId} {s : LBTerm} {p : ProjectionInfo} (h : projOf T x s = some p) :
    ∀ (θ : List (FVarId × LBTerm)) (v r : LBTerm), tfind θ x = some v → closedn 0 v = true →
      (∀ v', LBEval defaultFlags T.lenv v v' → v' = v) →
      LBEval defaultFlags T.lenv (fsub θ s) r → LBEval defaultFlags T.lenv (.proj p v) r := by
  intro θ v r hx hc hv hev
  unfold projOf at h
  split at h
  · rename_i p' y
    split at h
    · rename_i hy
      cases h
      rw [(fv_beq_iff y x).mp hy] at hev
      rw [fsub_proj, fsub_fvar_of hx] at hev
      exact hev
    · cases h
  · split at h
    · rename_i kn as hsp
      split at h
      · rename_i y bs hrev
        split at h
        · rename_i hyb
          simp only [Bool.and_eq_true, List.all_eq_true] at hyb
          obtain ⟨hy, hbs⟩ := hyb
          have hyx := (fv_beq_iff y x).mp hy
          subst hyx
          split at h
          · rename_i cb hl
            split at h
            · rename_i B hb
              split at h
              · rename_i ns p' hpe
                cases h
                obtain ⟨rfl, hns⟩ := peelC_sound hpe
                have has : as = bs.reverse ++ [.fvar y] := by
                  have := congrArg List.reverse hrev
                  simpa using this
                have hbs' : ∀ a ∈ bs, a = .box := fun a ha => teq_sound (hbs a ha)
                have hs : s = mkApps (.const kn) as := by
                  rw [← mkApps_spine s, hsp]
                rw [hs, fsub_mkApps] at hev
                have hev1 := mkApps_congr (T := T) (fun r hr => const_inv hl hb hr) _ r hev
                have hmap : as.map (fsub θ) = bs.reverse ++ [v] := by
                  rw [has, List.map_append, List.map_cons, List.map_nil, fsub_fvar_of hx]
                  congr 1
                  rw [List.map_reverse]
                  congr 1
                  refine List.map_congr_left (g := id) (fun a ha => ?_) |>.trans (List.map_id _)
                  rw [hbs' a ha]; rfl
                rw [hmap] at hev1
                have hva : ValArgs T (bs.reverse ++ [v]) := by
                  intro a ha
                  rcases List.mem_append.mp ha with ha | ha
                  · rw [hbs' a (List.mem_reverse.mp ha)]
                    exact ⟨rfl, fun a' h' => box_self h'⟩
                  · rw [List.mem_singleton.mp ha]; exact ⟨hc, hv⟩
                have hlen : (bs.reverse ++ [v]).length = ns.length := by
                  rw [hns, has]; simp
                have h2 := beta_lams (T := T) _ ns _ r hlen hva hev1
                rw [List.reverse_append, List.reverse_reverse] at h2
                change LBEval _ _ (substl bs (csubst v 0 (.proj p (.bvar 0)))) r at h2
                have e : csubst v 0 (.proj p (.bvar 0)) = .proj p v := by simp [csubst]
                rw [e, NaturalModel.Unwind.substl_closed0 _ _ (by simpa [closedn] using hc)] at h2
                exact h2
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

/-- A subterm of `t` (along the strict positions) for which `projOf` succeeds. -/
def projCand (T : Tab) (x : FVarId) : LBTerm → Option LBTerm
  | t@(.proj _ d) => if (projOf T x t).isSome then some t else projCand T x d
  | t@(.app f a) =>
    if (projOf T x t).isSome then some t else (projCand T x f).orElse fun _ => projCand T x a
  | .case _ d _ => projCand T x d
  | .letIn _ b _ => projCand T x b
  | _ => none

/-- The inductive is not propositional. -/
def notPropB (T : Tab) (ind : InductiveId) : Bool :=
  match indIsPropAndPars T.lenv ind with
  | some (b, _) => !b
  | none => true

theorem notPropB_sound {ind : InductiveId} (h : notPropB T ind = true) :
    ∀ pr n, indIsPropAndPars T.lenv ind = some (pr, n) → pr = false := by
  intro pr n hp
  unfold notPropB at h
  rw [hp] at h
  simpa using h

/-- **`letProj`**: a projection of LCNF against a λ□ projection at a strict position. -/
def chkLetProj (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (k : Kc) (R : Bool)
    (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match c with
  | .let d kc =>
    match d.value with
    | .proj _ i x _ =>
      match projCand T x t with
      | some s => match projOf T x s with
        | some p =>
          let t' := abstC s d.fvarId t
          memB x D && p.fieldIdx == i && !iidEq p.indType T.iid && notPropB T p.indType &&
            freshCB C d.fvarId && (T.ty d.fvarId).isNone &&
            teq (fsub (List.cons (d.fvarId, s) List.nil) t') t && strictB d.fvarId t' &&
            k R (d.fvarId :: D) (bindN N d.fvarId false) (addK K d.fvarId s) t' kc
        | none => false
      | none => false
    | _ => false
  | _ => false

theorem chkLetProj_sound {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkLetProj T C k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkLetProj at h
  split at h
  · rename_i d kc
    split at h
    · rename_i tn i x hp hv
      split at h
      · rename_i s hs
        split at h
        · rename_i p hpo
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
            Option.isNone_iff_eq_none] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
          exact .letProj hv (memB_sound h1) h2 (ne_of_iidEq h3) (notPropB_sound h4)
            (projOf_sound hpo) (freshCB_sound h5) (strictB_sound h8) h6 (hk _ _ _ _ _ _ h9)
            (teq_sound h7).symm
        · cases h
      · cases h
    · cases h
  · cases h

/-- **`caseApp`**: a `case` applied to closed values. -/
def chkCaseApp (T : Tab) (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  match spine t with
  | (.case ip dt brs, as) =>
    !as.isEmpty && as.all (fun a => noFV a && closedn 0 a) && notPropB T ip.1 &&
      teq (mkApps (.case ip dt brs) as) t &&
      k R D N K (.case ip dt (brs.map fun b => (b.1, mkApps b.2 as))) c
  | _ => false

theorem chkCaseApp_sound {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkCaseApp T k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkCaseApp at h
  split at h
  · rename_i ip dt brs as hsp
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩ := h
    rw [← teq_sound h3]
    exact .caseApp (fun a ha => ⟨(h1 a ha).2, noFV_sound (h1 a ha).1⟩) (notPropB_sound h2)
      (hk _ _ _ _ _ _ h4)
  · cases h

/-- δ at the head. -/
def chkUnfold (T : Tab) (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  match (spine t).1 with
  | .const kn =>
    match lookupConst T.lenv kn with
    | some cb =>
      match cb.cst_body with
      | some B => noFV B && k R D N K (mkApps B (spine t).2) c
      | none => false
    | none => false
  | _ => false

/-- β at the head. -/
def chkBeta (T : Tab) (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  match (spine t).1, (spine t).2 with
  | .lambda _ b, a :: as =>
    match argVB T D a with
    | some w => k R D N K (mkApps (csubst w 0 b) as) c
    | none => false
  | _, _ => false

def chkZeta (T : Tab) (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  match (spine t).1 with
  | .letIn _ a b =>
    match argVB T D a with
    | some w => k R D N K (mkApps (csubst w 0 b) (spine t).2) c
    | none => false
  | _ => false

theorem chkUnfold_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkUnfold T k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkUnfold at h
  split at h
  · rename_i kn hsp
    split at h
    · rename_i cb hl
      split at h
      · rename_i B hb
        simp only [Bool.and_eq_true] at h
        rw [← mkApps_spine t, hsp]
        exact .unfold hl hb (noFV_sound h.1) (hk _ _ _ _ _ _ h.2)
      · cases h
    · cases h
  · cases h

theorem chkBeta_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkBeta T k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkBeta at h
  split at h
  · rename_i na b a as h1 h2
    split at h
    · rename_i w hw
      rw [← mkApps_spine t, h1, h2]
      exact .beta (argVB_sound hw) (hk _ _ _ _ _ _ h)
    · cases h
  · cases h

theorem chkZeta_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkZeta T k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkZeta at h
  split at h
  · rename_i na a b h1
    split at h
    · rename_i w hw
      rw [← mkApps_spine t, h1]
      exact .zeta (argVB_sound hw) (hk _ _ _ _ _ _ h)
    · cases h
  · cases h

/-! ## β with an argument that is not a value -/

/-- The stored bodies of the environment are closed and have no free variable. -/
def lenvClosedB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => match e.2 with
    | .constantDecl cb => match cb.cst_body with
      | some b => closedn 0 b && noFV b
      | none => true
    | _ => true

theorem lenvClosedB_sound {lenv : GlobalDeclarations} (h : lenvClosedB lenv = true) :
    LenvClosed lenv := by
  intro kn cb b hl hb
  unfold lookupConst at hl
  split at hl
  · rename_i cb' heq
    have hm := List.mem_of_find?_eq_some heq
    simp only [lenvClosedB, List.all_eq_true] at h
    have h1 := h _ hm
    cases hl
    simp only [hb, Bool.and_eq_true] at h1
    exact ⟨h1.1, noFV_sound h1.2⟩
  · cases hl

/-- The variable that `chkBetaK` binds (checked fresh). -/
def ghostOf (D : List FVarId) (K : List (FVarId × LBTerm)) : FVarId :=
  ⟨Name.mkNum `_klsim_ghost (D.length + K.length)⟩

/-- **`betaK`**: β at the head with an argument that is not a value, bound to a fresh variable of
the substitution with a known equation. -/
def chkBetaK (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (k : Kc) (R : Bool)
    (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match (spine t).1, (spine t).2 with
  | .lambda _ b, a :: as =>
    match argVB T D a with
    | some _ => false
    | none =>
    closedn 0 a && !memB (ghostOf D K) D && !memB (ghostOf D K) N &&
      !hasFVar (ghostOf D K) a && !hasFVar (ghostOf D K) b &&
      as.all (fun a' => !hasFVar (ghostOf D K) a') && freshCB C (ghostOf D K) &&
      lenvClosedB T.lenv &&
      k R D N (addK K (ghostOf D K) a) (mkApps (csubst (.fvar (ghostOf D K)) 0 b) as) c
  | _, _ => false

theorem chkBetaK_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkBetaK T C k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkBetaK at h
  split at h
  · rename_i na b a as h1 h2
    split at h
    · cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    rw [← mkApps_spine t, h1, h2]
    exact .betaK (lenvClosedB_sound h10) h3 (memB_false h4) (memB_false h5) h6 h7
      (fun a' ha' => by simpa using h8 a' ha') (freshCB_sound h9) (hk _ _ _ _ _ _ h11)
  · cases h

/-- **`unK`**: a variable of the substitution only (bound by `betaK`) replaced by the term of its
known equation. -/
def chkUnK (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm)
    (c : Code .pure) : Bool :=
  match t with
  | .fvar z => !memB z D && match K.find? (fun e => e.1 == z) with
    | some (_, s) => k R D N K s c
    | none => false
  | _ => false

theorem chkUnK_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkUnK k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkUnK at h
  split at h
  · rename_i z
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · rename_i y s hf
      have hm := List.mem_of_find?_eq_some hf
      have hy : y = z := (fv_beq_iff _ _).mp (by simpa using List.find?_some hf)
      subst hy
      exact .unK (y := ⟨`_klsim_unk⟩) hm .here (by rw [fsub_here]; exact hk _ _ _ _ _ _ h)
        (by rw [fsub_here])
    · cases h
  · cases h

/-! ## Closed subterms -/

/-- The variable of `chkClosed`'s abstraction. -/
def xC : FVarId := ⟨`_klsim_closed⟩

/-- The fuel of `chkClosed`'s evaluations. -/
def closedFuel : Nat := 200

/-- A data value: `□`, constructors applied to data. -/
def dataB : LBTerm → Bool
  | .box => true
  | .construct _ _ List.nil => true
  | .app f a => dataB f && dataB a
  | _ => false

/-- The head of a call of `C` (a constant or a closed head of an entry). -/
def callHeadB (C : List (LBTerm × Name × Bool × List Bool)) (t : LBTerm) : Bool :=
  C.any fun e => teq e.1 (spine t).1

/-- The value of a closed application or projection `t` that `closedR` takes: a data value (an
`OfNat.ofNat` literal), or a head of `C` (an instance head); not for a call of `C`, nor for an
application whose arguments are all data (a call on values, which the relation follows). -/
def closedVal (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (t : LBTerm) :
    Option LBTerm :=
  if closedn 0 t && noFV t && !callHeadB C t && !(spine t).2.all dataB then
    match NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv t with
    | some w => if !teq w t && (dataB w || C.any fun e => teq e.1 w) then some w else none
    | none => none
  else none

/-- A candidate of `closedR`: the first closed application or projection at a strict position
(top-down, left to right) whose value `closedVal` takes, or a constant whose body is a closed data
value (`Unit.unit`, whose body is `PUnit.unit`). -/
def closedRedex (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) :
    LBTerm → Option (LBTerm × LBTerm)
  | t@(.app u v) =>
    if (numVal? t).isSome then none else
    match closedVal T C t with
    | some w => some (t, w)
    | none => (closedRedex T C u).orElse fun _ => closedRedex T C v
  | t@(.proj _ d) =>
    match closedVal T C t with
    | some w => some (t, w)
    | none => closedRedex T C d
  | .letIn _ b _ => closedRedex T C b
  | .case _ d _ => closedRedex T C d
  | t@(.const kn) =>
    match lookupConst T.lenv kn with
    | some cb => match cb.cst_body with
      | some B => if dataB B && noFV B && !teq B t then some (t, B) else none
      | none => none
    | none => none
  | _ => none

def closedValG (ext : Bool) (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (t : LBTerm) :
    Option LBTerm :=
  if closedn 0 t && noFV t && !callHeadB C t && !(spine t).2.all dataB then
    match NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv t with
    | some w => if !teq w t && (dataB w || (C.any fun e => teq e.1 w) || (ext && isLambdaT w)) then some w else none
    | none => none
  else none

/-- A candidate of `closedR`: the first closed application or projection at a strict position
(top-down, left to right) whose value `closedVal` takes, or a constant whose body is a closed data
value (`Unit.unit`, whose body is `PUnit.unit`). A unary numeral (`numVal?`) is a value and is not
searched. -/
def closedRedexG (ext : Bool) (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) :
    Bool → LBTerm → Option (LBTerm × LBTerm)
  | top, t@(.app u v) =>
    if (numVal? t).isSome then none else
    match closedValG (ext && !top) T C t with
    | some w => some (t, w)
    | none => (closedRedexG ext T C top u).orElse fun _ => closedRedexG ext T C false v
  | top, t@(.proj _ d) =>
    match closedValG (ext && !top) T C t with
    | some w => some (t, w)
    | none => closedRedexG ext T C false d
  | _, .letIn _ b _ => closedRedexG ext T C false b
  | _, .case _ d _ => closedRedexG ext T C false d
  | _, t@(.const kn) =>
    match lookupConst T.lenv kn with
    | some cb => match cb.cst_body with
      | some B => if dataB B && noFV B && !teq B t then some (t, B) else none
      | none => none
    | none => none
  | _, _ => none

/-- The facts that `closedRedexG`'s search reads at a position, computed once, bottom-up: the
subterm is closed and has no free variable (`cl`), is data (`db`), the arguments of its spine are
data (`ad`), the head of its spine (`hd`); the positions below it that the search visits. -/
inductive ClT where
  | mk (cl db ad : Bool) (hd : LBTerm) (kids : List ClT)

/-- **The facts of the search, bottom-up** (each subterm read once; a numeral, read by `numVal?`,
is not descended into). -/
def clT : LBTerm → ClT
  | t@(.app u v) =>
    if (numVal? t).isSome then .mk true true true (spine t).1 List.nil else
    match clT u, clT v with
    | cu@(.mk clu dbu adu hdu _), cv@(.mk clv dbv _ _ _) =>
      .mk (clu && clv) (dbu && dbv) (adu && dbv) hdu (cu :: cv :: List.nil)
  | t@(.proj _ d) =>
    match clT d with
    | cd@(.mk cl _ _ _ _) => .mk cl false true t (cd :: List.nil)
  | t@(.letIn _ b b') =>
    match clT b with
    | cb@(.mk cl _ _ _ _) => .mk (cl && closedn 1 b' && noFV b') false true t (cb :: List.nil)
  | t@(.case _ d brs) =>
    match clT d with
    | cd@(.mk cl _ _ _ _) => .mk (cl && closednB 0 brs && noFVB brs) false true t (cd :: List.nil)
  | t => .mk (closedn 0 t && noFV t) (dataB t) true t List.nil

/-- `closedValG` with the facts of `clT`. -/
def closedValGT (ext : Bool) (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (t : LBTerm)
    (cl ad : Bool) (hd : LBTerm) : Option LBTerm :=
  if cl && !(C.any fun e => teq e.1 hd) && !ad then
    match NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv t with
    | some w => if !teq w t && (dataB w || (C.any fun e => teq e.1 w) || (ext && isLambdaT w)) then some w else none
    | none => none
  else none

/-- **`closedRedexG` with the facts of `clT`**: the same search, top-down and left to right, with
the closedness and data tests read from the facts instead of recomputed at every position (the
work of the search is linear in the term). -/
def closedRedexGT (ext : Bool) (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) :
    Bool → (t : LBTerm) → ClT → Option (LBTerm × LBTerm)
  | top, t@(.app u v), .mk cl _ ad hd (nu :: nv :: List.nil) =>
    match closedValGT (ext && !top) T C t cl ad hd with
    | some w => some (t, w)
    | none => (closedRedexGT ext T C top u nu).orElse fun _ => closedRedexGT ext T C false v nv
  | top, t@(.proj _ d), .mk cl _ ad hd (nd :: List.nil) =>
    match closedValGT (ext && !top) T C t cl ad hd with
    | some w => some (t, w)
    | none => closedRedexGT ext T C false d nd
  | _, .letIn _ b _, .mk _ _ _ _ (nb :: List.nil) => closedRedexGT ext T C false b nb
  | _, .case _ d _, .mk _ _ _ _ (nd :: List.nil) => closedRedexGT ext T C false d nd
  | _, t@(.const kn), _ =>
    match lookupConst T.lenv kn with
    | some cb => match cb.cst_body with
      | some B => if dataB B && noFV B && !teq B t then some (t, B) else none
      | none => none
    | none => none
  | _, _, _ => none

/-- The variable of `chkReuse`'s abstraction. -/
def xR : FVarId := ⟨`_klsim_reuse⟩

/-- A call: a constant or a variable applied to arguments. -/
def isCallT : LBTerm → Bool
  | .app f _ => match headOf f with
    | .const _ | .fvar _ => true
    | _ => false
  | _ => false

/-- The first known equation `x = s` (`s` a call, `x ∈ D`) with an occurrence of `s` at a strict
position of `t`. -/
def reuseFind (K : List (FVarId × LBTerm)) (D : List FVarId) (t : LBTerm) :
    Option (FVarId × LBTerm × LBTerm) :=
  K.findSome? fun e =>
    if isCallT e.2 && memB e.1 D then (abstS e.2 xR t).map fun t' => (e.1, e.2, t') else none

/-- **`reuse`**: a strict occurrence of a call bound earlier replaced by its variable. -/
def chkReuse (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm)
    (c : Code .pure) : Bool :=
  match reuseFind K D t with
  | some (x, s, t') =>
    K.any (fun e => e.1 == x && teq e.2 s) && memB x D &&
      teq (fsub (List.cons (xR, s) List.nil) t') t && strictB xR t' &&
      k R D N K (fsub (List.cons (xR, .fvar x) List.nil) t') c
  | none => false

theorem chkReuse_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkReuse k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkReuse at h
  split at h
  · rename_i x s t' _
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨e, he, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨h1a, h1b⟩ := h1
    have hm : (x, s) ∈ K := by
      rw [← (fv_beq_iff _ _).mp h1a, ← teq_sound h1b]; exact he
    exact .reuse hm (memB_sound h2) (strictB_sound h4) (hk _ _ _ _ _ _ h5) (teq_sound h3).symm
  · cases h

/-- `abstS` that does not enter a numeral: one strict occurrence of `s`. -/
def abstSN (s : LBTerm) (x : FVarId) (t : LBTerm) : Option LBTerm :=
  if teq t s then some (.fvar x) else
  if isNumT t then none else
  match t with
  | .app f a => match abstSN s x f with
    | some f' => some (.app f' a)
    | none => (abstSN s x a).map (.app f ·)
  | .letIn na b c => (abstSN s x b).map (.letIn na · c)
  | .case ip d brs => (abstSN s x d).map (.case ip · brs)
  | .proj p d => (abstSN s x d).map (.proj p ·)
  | _ => none

/-- `reuseFind`, and with `ext` also a known equation `x = n` with a unary numeral `n`
(a literal bound by LCNF before the kernel term's occurrence is put back in place); `chkG` tries
the numerals after `closedR`, so that a literal inside a closed instance application is reduced
first. -/
def reuseFindG (ext : Bool) (K : List (FVarId × LBTerm)) (D : List FVarId) (t : LBTerm) :
    Option (FVarId × LBTerm × LBTerm) :=
  K.findSome? fun e =>
    if isCallT e.2 && memB e.1 D then (abstS e.2 xR t).map fun t' => (e.1, e.2, t')
    else if ext && isNumT e.2 && memB e.1 D then (abstSN e.2 xR t).map fun t' => (e.1, e.2, t')
    else none

/-- **`reuse`** with `reuseFindG`. -/
def chkReuseG (ext : Bool) (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  match reuseFindG ext K D t with
  | some (x, s, t') =>
    K.any (fun e => e.1 == x && teq e.2 s) && memB x D &&
      teq (fsub (List.cons (xR, s) List.nil) t') t && strictB xR t' &&
      k R D N K (fsub (List.cons (xR, .fvar x) List.nil) t') c
  | none => false

theorem chkReuseG_sound {ext : Bool} {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkReuseG ext k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkReuseG at h
  split at h
  · rename_i x s t' _
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨e, he, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨h1a, h1b⟩ := h1
    have hm : (x, s) ∈ K := by
      rw [← (fv_beq_iff _ _).mp h1a, ← teq_sound h1b]; exact he
    exact .reuse hm (memB_sound h2) (strictB_sound h4) (hk _ _ _ _ _ _ h5) (teq_sound h3).symm
  · cases h

/-- `s` evaluates to `w` within `closedFuel`. -/
def evalTo (T : Tab) (s w : LBTerm) : Bool :=
  match NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv s with
  | some u => teq u w
  | none => false

theorem evalTo_sound {s w : LBTerm} (h : evalTo T s w = true) : LBEval defaultFlags T.lenv s w := by
  unfold evalTo at h
  split at h
  · rename_i u hu
    rw [← teq_sound h]
    exact NaturalModel.LBEvalFuel.lbEvalFuel_sound hu
  · cases h

/-- **`closedR`**: replace a closed subterm at a strict position by its value. Every occurrence
is abstracted; with `ext`, when that is not one strict occurrence (a literal that occurs
twice), one strict occurrence (`abstS`), as `abstC` does for calls. -/
def chkClosedG (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (ext : Bool) (k : Kc) (R : Bool)
    (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match closedRedexGT ext T C true t (clT t) with
  | some (s, w) =>
    let t1 := abst false s xC t
    let t' := if ext && !strictB xC t1 then (abstS s xC t).getD t1 else t1
    !hasFVar xC t && teq (fsub (List.cons (xC, s) List.nil) t') t && strictB xC t' && noFV s &&
      noFV w && evalTo T s w &&
      k R D N K (fsub (List.cons (xC, w) List.nil) t') c
  | none => false

/-- **`closedR`** (`chkClosedG` without the fallback of `ext`). -/
def chkClosed (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  chkClosedG T C false k R D N K t c

theorem chkClosedG_sound {ext : Bool} {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkClosedG T C ext k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkClosedG at h
  split at h
  · rename_i s w _
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have hev := evalTo_sound h5
    refine .closedR (noFV_sound h3) (noFV_sound h4) (fun v hv => ?_) (strictB_sound h2)
      (hk _ _ _ _ _ _ h6) (teq_sound h1).symm
    rw [Test.LBEval.deterministic hv hev]
    exact LBEval.idem hev
  · cases h

theorem chkClosed_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkClosed T C k R D N K t c = true) : ECode T C R D N K t c :=
  chkClosedG_sound hk h

/-- The head of `t` is a β-redex or a kernel `let` (ζ). -/
def betaHead (t : LBTerm) : Bool :=
  match t with
  | .app .. => match headOf t with
    | .lambda .. => true
    | .letIn .. => true
    | _ => false
  | .letIn .. => true
  | _ => false

/-- Whether a rule other than a head step applies. A `let` of a value other than a call of `C`
goes to the head steps when the head of the kernel term is a β-redex or a kernel `let` and the
value does not occur yet: it may occur only after β or ζ (a constructor applied to the bound
variables). With `ext` such a `let` always waits for the head step (a literal under the
λ of a `dite` branch is reduced by `closedR` after β). -/
def applG (ext : Bool) (T : Tab) (cinv : Name → Option (InductiveId × Nat))
    (C : List (LBTerm × Name × Bool × List Bool)) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match c, t with
  | .return _, .fvar _ => true
  | .return x, t => K.any fun e => e.1 == x && teq e.2 t
  | .cases _, .case _ (.fvar _) _ => true
  | .let d _, t =>
    match d.value with
    | .const g _ args _ =>
      match callB C D N g args (fun _ => true) with
      | some _ =>
        match callB C D N g args (occB d.fvarId t) with
        | some (s, _) => strictB d.fvarId (abstC s d.fvarId t)
        | none => false
      | none => if litFitsB t d.value = false then false else match evalB T cinv D N d.value with
        | some (s, _) => !betaHead t || (!ext && occB d.fvarId t s)
        | none => !betaHead t
    | .proj _ _ x _ => (match t with
      | .case _ (.fvar y) (List.cons _ List.nil) => y == x
      | _ => false) || (projCand T x t).isSome
    | v => if litFitsB t v = false then false else match evalB T cinv D N v with
      | some (s, _) => !betaHead t || (!ext && occB d.fvarId t s)
      | none => !betaHead t
  | _, _ => false

/-! ## `case` on a decision

`if b then e else t` over a `Bool` `b` computed by a builtin (`Nat.ble`, `Nat.beq`) reaches the check
as `case Bool (Decidable.decide □ z) [e, t]` against LCNF's `cases y`, with `z` a variable of
`betaK` (`z = instDecidableEqBool y true`). Three steps close it: the term of `z` is put back
at a strict position, `caseB` replaces the discriminant by `y` (the values of `y` come from the
builtin's head, a table `BH` of heads with their values on numerals, `HeadVals`), and `iotaC`
reduces a `case` on a constructor without arguments. -/

/-- The head constant `kn` applied to two unary numerals evaluates to a value of `V` only. -/
def HeadVals (T : Tab) (kn : Kername) (V : List LBTerm) : Prop :=
  ∀ x y r, LBEval defaultFlags T.lenv
    (mkApps (.const kn) (List.cons (LM.Init.numL T.iid x) (List.cons (LM.Init.numL T.iid y) List.nil))) r →
    r ∈ V

mutual
/-- No free variable other than `y`. -/
def onlyFV (y : FVarId) : LBTerm → Bool
  | .fvar x => x == y
  | .lambda _ b => onlyFV y b
  | .letIn _ b b' => onlyFV y b && onlyFV y b'
  | .app u v => onlyFV y u && onlyFV y v
  | .construct _ _ as => onlyFVL y as
  | .case _ c brs => onlyFV y c && onlyFVB y brs
  | .proj _ c => onlyFV y c
  | .fix ds _ => onlyFVD y ds
  | _ => true
def onlyFVL (y : FVarId) : List LBTerm → Bool
  | [] => true
  | a :: as => onlyFV y a && onlyFVL y as
def onlyFVB (y : FVarId) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => onlyFV y b && onlyFVB y bs
def onlyFVD (y : FVarId) : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => onlyFV y b && onlyFVD y ds
end

mutual
theorem onlyFV_sound {y : FVarId} : ∀ {t : LBTerm}, onlyFV y t = true → ∀ z, z ≠ y → hasFVar z t = false
  | .box, _, _, _ | .bvar _, _, _, _ | .const _, _, _, _ | .prim _, _, _, _ => rfl
  | .fvar x, h, z, hz => by
    simp only [onlyFV] at h
    have hx := (fv_beq_iff x y).mp h
    subst hx
    cases hzx : hasFVar z (.fvar x)
    · rfl
    · simp only [hasFVar] at hzx
      exact absurd ((fv_beq_iff z x).mp hzx) hz
  | .lambda _ b, h, z, hz => onlyFV_sound (t := b) h z hz
  | .letIn _ b b', h, z, hz => by
    simp only [onlyFV, Bool.and_eq_true] at h
    simp [hasFVar, onlyFV_sound h.1 z hz, onlyFV_sound h.2 z hz]
  | .app u v, h, z, hz => by
    simp only [onlyFV, Bool.and_eq_true] at h
    simp [hasFVar, onlyFV_sound h.1 z hz, onlyFV_sound h.2 z hz]
  | .construct _ _ as, h, z, hz => onlyFVL_sound (as := as) h z hz
  | .case _ c brs, h, z, hz => by
    simp only [onlyFV, Bool.and_eq_true] at h
    simp [hasFVar, onlyFV_sound h.1 z hz, onlyFVB_sound h.2 z hz]
  | .proj _ c, h, z, hz => onlyFV_sound (t := c) h z hz
  | .fix ds _, h, z, hz => onlyFVD_sound (ds := ds) h z hz
theorem onlyFVL_sound {y : FVarId} : ∀ {as : List LBTerm}, onlyFVL y as = true →
    ∀ z, z ≠ y → hasFVarL z as = false
  | [], _, _, _ => rfl
  | a :: as, h, z, hz => by
    simp only [onlyFVL, Bool.and_eq_true] at h
    simp [hasFVarL, onlyFV_sound h.1 z hz, onlyFVL_sound h.2 z hz]
theorem onlyFVB_sound {y : FVarId} : ∀ {bs : List (List BinderName × LBTerm)}, onlyFVB y bs = true →
    ∀ z, z ≠ y → hasFVarB z bs = false
  | [], _, _, _ => rfl
  | (_, b) :: bs, h, z, hz => by
    simp only [onlyFVB, Bool.and_eq_true] at h
    simp [hasFVarB, onlyFV_sound h.1 z hz, onlyFVB_sound h.2 z hz]
theorem onlyFVD_sound {y : FVarId} : ∀ {ds : List (@FixDef LBTerm)}, onlyFVD y ds = true →
    ∀ z, z ≠ y → hasFVarD z ds = false
  | [], _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, h, z, hz => by
    simp only [onlyFVD, Bool.and_eq_true] at h
    simp [hasFVarD, onlyFV_sound h.1 z hz, onlyFVD_sound h.2 z hz]
end

/-- An argument of a call of a head of `BH`: a numeric variable or a unary numeral. -/
def argNumB (T : Tab) (N : List FVarId) : LBTerm → Bool
  | .fvar a => memB a N
  | a => teq a (LM.Init.numL T.iid (succCount a))

theorem argNumB_sound {N : List FVarId} {a : LBTerm} (h : argNumB T N a = true)
    {θ : List (FVarId × LBTerm)} (hnum : ∀ x ∈ N, ∃ n, tfind θ x = some (LM.Init.numL T.iid n)) :
    ∃ n, fsub θ a = LM.Init.numL T.iid n := by
  cases a with
  | fvar x =>
    obtain ⟨n, hn⟩ := hnum x (memB_sound h)
    exact ⟨n, fsub_fvar_of hn⟩
  | _ =>
    simp only [argNumB] at h
    rw [teq_sound h]
    exact ⟨_, fsub_numL θ T.iid _⟩

/-- A call of a head of `BH` on two numeric arguments. -/
def bhCallB (T : Tab) (BH : List (Kername × List LBTerm)) (N : List FVarId) : LBTerm → Bool
  | .app (.app (.const kn) a) b => BH.any (fun e => decide (e.1 = kn)) && argNumB T N a && argNumB T N b
  | _ => false

/-- `kn` and `kn'` have the same value (closed evaluations). -/
def sameHeadB (T : Tab) (kn kn' : Kername) : Bool :=
  match NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv (.const kn) with
  | some w => evalTo T (.const kn') w
  | none => false

/-- The values of a head: its entry of `BH`, else that of a head of `BH` with the same
value (`instDecidableEqNat`, whose body is `Nat.decEq`). -/
def headValsOf (T : Tab) (BH : List (Kername × List LBTerm)) (kn : Kername) : Option (List LBTerm) :=
  ((BH.find? (fun e => decide (e.1 = kn))).map (·.2)).orElse fun _ =>
    BH.findSome? fun e => if sameHeadB T kn e.1 then some e.2 else none

theorem hasFVar_numL (x : FVarId) (iid : InductiveId) : ∀ n, hasFVar x (LM.Init.numL iid n) = false
  | 0 => rfl
  | n + 1 => by
    show (hasFVar x (.construct iid 1 List.nil) || hasFVar x (LM.Init.numL iid n)) = false
    rw [hasFVar_numL x iid n]; rfl

theorem headVals_alias {kn kn' : Kername} {V : List LBTerm} (h : sameHeadB T kn kn' = true)
    (hV : HeadVals T kn' V) : HeadVals T kn V := by
  intro x y r hev
  unfold sameHeadB at h
  split at h
  · rename_i w hw
    have hS : ∀ v, LBEval defaultFlags T.lenv (.const kn) v → LBEval defaultFlags T.lenv (.const kn') v := by
      intro v hv
      rw [Test.LBEval.deterministic hv (NaturalModel.LBEvalFuel.lbEvalFuel_sound hw)]
      exact evalTo_sound h
    have hst : StrictAt xR (.app (.app (.fvar xR) (LM.Init.numL T.iid x)) (LM.Init.numL T.iid y)) :=
      .appL (.appL .here (hasFVar_numL _ _ _)) (hasFVar_numL _ _ _)
    have e : ∀ S, fsub (List.cons (xR, S) List.nil)
        (.app (.app (.fvar xR) (LM.Init.numL T.iid x)) (LM.Init.numL T.iid y)) =
        mkApps S (List.cons (LM.Init.numL T.iid x) (List.cons (LM.Init.numL T.iid y) List.nil)) := by
      intro S
      rw [fsub_app, fsub_app, fsub_here, fsub_numL, fsub_numL]; rfl
    have := strict_congr hst List.nil hS r (by rw [e]; exact hev)
    rw [e] at this
    exact hV x y r this
  · cases h

theorem headValsOf_sound {BH : List (Kername × List LBTerm)} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2)
    {kn : Kername} {V : List LBTerm} (h : headValsOf T BH kn = some V) : HeadVals T kn V := by
  unfold headValsOf at h
  cases hf : BH.find? (fun e => decide (e.1 = kn)) with
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.orElse_some] at h
    cases h
    have hkn : e.1 = kn := by simpa using List.find?_some hf
    rw [← hkn]; exact hBH e (List.mem_of_find?_eq_some hf)
  | none =>
    rw [hf] at h
    simp only [Option.map_none, Option.orElse_none] at h
    obtain ⟨e, he, he'⟩ := List.exists_of_findSome?_eq_some h
    split at he'
    · rename_i hs
      cases he'
      exact headVals_alias hs (hBH e he)
    · cases he'

/-- The values of `y` by its known equation: a call of a head of `BH` on two numeric arguments. -/
def finVarB0 (T : Tab) (BH : List (Kername × List LBTerm)) (N : List FVarId)
    (K : List (FVarId × LBTerm)) (y : FVarId) : Option (List LBTerm) :=
  match K.find? (fun e => e.1 == y) with
  | some (_, .app (.app (.const kn) a) b) =>
    if argNumB T N a && argNumB T N b then headValsOf T BH kn else none
  | _ => none

theorem finVarB0_sound {BH : List (Kername × List LBTerm)} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2)
    {N : List FVarId} {K : List (FVarId × LBTerm)} {y : FVarId} {V : List LBTerm}
    (h : finVarB0 T BH N K y = some V) : FinVarK T N K y V := by
  unfold finVarB0 at h
  split at h
  · rename_i y' kn a b hf
    have hm := List.mem_of_find?_eq_some hf
    have hy : y' = y := (fv_beq_iff _ _).mp (by simpa using List.find?_some hf)
    subst hy
    split at h
    · rename_i hab
      simp only [Bool.and_eq_true] at hab
      have hHV := headValsOf_sound hBH h
      refine ⟨_, hm, fun θ r _ hnum _ hev => ?_⟩
      obtain ⟨n1, h1⟩ := argNumB_sound hab.1 hnum
      obtain ⟨n2, h2⟩ := argNumB_sound hab.2 hnum
      have e1 : fsub θ (.app (.app (.const kn) a) b) =
          mkApps (.const kn) (List.cons (LM.Init.numL T.iid n1) (List.cons (LM.Init.numL T.iid n2) List.nil)) := by
        rw [fsub_app, fsub_app, h1, h2]; rfl
      rw [e1] at hev
      exact hHV n1 n2 r hev
    · cases h
  · cases h

/-- The values of `y` by its known equation: a call of a head of `BH` on numeric arguments
(`finVarB0`), or the projection `proj p z` of a variable `z` of the first kind, whose
values are the projections of `z`'s values (closed evaluations). -/
def finVarB (T : Tab) (BH : List (Kername × List LBTerm)) (N : List FVarId)
    (K : List (FVarId × LBTerm)) (y : FVarId) : Option (List LBTerm) :=
  (finVarB0 T BH N K y).orElse fun _ =>
  match K.find? (fun e => e.1 == y) with
  | some (_, s) =>
    match K.findSome? (fun e => if !(e.1 == y) && onlyFV e.1 s then
        (finVarB0 T BH N K e.1).map fun Vz => (e.1, Vz) else none) with
    | some (z, Vz) =>
      if Vz.all (fun v => (NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv
          (fsub (List.cons (z, v) List.nil) s)).isSome)
      then some (Vz.filterMap fun v => NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv
          (fsub (List.cons (z, v) List.nil) s))
      else none
    | none => none
  | none => none

theorem finVarB_sound {BH : List (Kername × List LBTerm)} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2)
    {N : List FVarId} {K : List (FVarId × LBTerm)} {y : FVarId} {V : List LBTerm}
    (h : finVarB T BH N K y = some V) : FinVarK T N K y V := by
  unfold finVarB at h
  cases h0 : finVarB0 T BH N K y with
  | some V0 =>
    rw [h0] at h
    simp only [Option.orElse_some] at h
    cases h
    exact finVarB0_sound hBH h0
  | none =>
    rw [h0] at h
    simp only [Option.orElse_none] at h
    split at h
    · rename_i y' s hf
      have hm := List.mem_of_find?_eq_some hf
      have hy : y' = y := (fv_beq_iff _ _).mp (by simpa using List.find?_some hf)
      subst hy
      split at h
      · rename_i z Vz hz
        obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some hz
        split at he
        · rename_i hcond
          obtain ⟨Vz', hVz', he'⟩ := Option.map_eq_some_iff.mp he
          cases he'
          simp only [Bool.and_eq_true] at hcond
          split at h
          · rename_i hall
            cases h
            obtain ⟨s0, hk0, hS⟩ := finVarB0_sound hBH hVz'
            refine ⟨_, hm, fun θ r hθ hnum hK hev => ?_⟩
            obtain ⟨u, hu, hue⟩ := hK _ _ hk0
            have huV := hS θ u hθ hnum hK hue
            rw [fsub_only (onlyFV_sound hcond.2) hu] at hev
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall u huV)
            rw [Test.LBEval.deterministic hev (NaturalModel.LBEvalFuel.lbEvalFuel_sound hw)]
            exact List.mem_filterMap.mpr ⟨u, huV, hw⟩
          · cases h
        · cases he
      · cases h
    · cases h

/-- **`caseB`**: the discriminant of a `case` against LCNF's `cases y` replaced by `y`. -/
def chkCaseB (T : Tab) (BH : List (Kername × List LBTerm)) (k : Kc) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match t, c with
  | .case ip s brs, .cases cs =>
    match finVarB T BH N K cs.discr with
    | some V =>
      onlyFV cs.discr s && V.all (fun v => evalTo T (fsub (List.cons (cs.discr, v) List.nil) s) v) &&
        !hasFVarB xR brs &&
        teq (fsub (List.cons (xR, s) List.nil) (.case ip (.fvar xR) brs)) (.case ip s brs) &&
        k R D N K (fsub (List.cons (xR, .fvar cs.discr) List.nil) (.case ip (.fvar xR) brs)) c
    | none => false
  | _, _ => false

theorem chkCaseB_sound {BH : List (Kername × List LBTerm)} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2)
    {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkCaseB T BH k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkCaseB at h
  split at h
  · rename_i ip s brs cs
    split at h
    · rename_i V hV
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      have hst : StrictAt xR (.case ip (.fvar xR) brs) := .case .here h3
      exact .caseB (finVarB_sound hBH hV) (onlyFV_sound h1) (fun v hv => evalTo_sound (h2 v hv)) hst
        (hk _ _ _ _ _ _ h5) (teq_sound h4).symm
    · cases h
  · cases h

/-- One value of `chkCaseV`: a constructor without arguments of an inductive other than `Nat`,
whose LCNF alternative has no field; the kernel term with `y` set to it against that alternative. -/
def caseVOne (T : Tab) (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (cs : Cases .pure) (v : LBTerm) : Bool :=
  match v with
  | .construct ind ci List.nil =>
    !iidEq ind T.iid && match T.cn ind ci with
      | some name => match altFor cs.alts.toList name with
        | some (List.nil, code) =>
          k R D N ((cs.discr, v) :: K) (fsub (List.cons (cs.discr, v) List.nil) t) code
        | _ => false
      | none => false
  | _ => false

/-- **`caseV`**: LCNF's `cases y` with `y` of finitely many values (`finVarB`), the kernel term
split on the value of `y`. -/
def chkCaseV (T : Tab) (BH : List (Kername × List LBTerm)) (k : Kc) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match c with
  | .cases cs =>
    match finVarB T BH N K cs.discr with
    | some V => memB cs.discr D && hasFVar cs.discr t && V.all (caseVOne T k R D N K t cs)
    | none => false
  | _ => false

theorem chkCaseV_sound {BH : List (Kername × List LBTerm)} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2)
    {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkCaseV T BH k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkCaseV at h
  split at h
  · rename_i cs
    split at h
    · rename_i V hV
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨h1, -⟩, h2⟩ := h
      refine .caseV (memB_sound h1) (finVarB_sound hBH hV) (fun v hv => ?_)
        (fun v ind ci name code hv e hcn halt => ?_)
      · have h3 := h2 v hv
        unfold caseVOne at h3
        split at h3
        · rename_i ind ci
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h3
          obtain ⟨h4, h5⟩ := h3
          split at h5
          · rename_i name hcn
            split at h5
            · rename_i code halt
              exact ⟨ind, ci, name, code, rfl, ne_of_iidEq h4, hcn, halt⟩
            · cases h5
          · cases h5
        · cases h3
      · have h3 := h2 v hv
        subst e
        unfold caseVOne at h3
        simp only [Bool.and_eq_true, hcn, halt] at h3
        exact hk _ _ _ _ _ _ h3.2
    · cases h
  · cases h

/-- The variable that `chkGhostS` binds (checked fresh); `chkUnKS` does not restore it. -/
def ghostSOf (D : List FVarId) (K : List (FVarId × LBTerm)) : FVarId :=
  ⟨Name.mkNum `_klsim_ghostS (D.length + K.length)⟩

/-- A variable bound by `chkGhostS`. -/
def isGhostS (z : FVarId) : Bool := z.name.getPrefix == `_klsim_ghostS

/-- **`unK` at a strict position**: a variable of the substitution only in the discriminant of a
`case` replaced by the term of its known equation. -/
def chkUnKS (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm)
    (c : Code .pure) : Bool :=
  match t with
  | .case _ s _ =>
    match s with
    | .fvar _ => false
    | _ =>
      match K.find? (fun e => !memB e.1 D && !isGhostS e.1 && hasFVar e.1 s) with
      | some (z, a) =>
        match abstS (.fvar z) xR t with
        | some t' => !hasFVar xR t && teq (fsub (List.cons (xR, .fvar z) List.nil) t') t &&
            strictB xR t' && k R D N K (fsub (List.cons (xR, a) List.nil) t') c
        | none => false
      | none => false
  | _ => false

theorem chkUnKS_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkUnKS k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkUnKS at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i z a hf
        split at h
        · rename_i t' _
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨-, h2⟩, h3⟩, h4⟩ := h
          exact .unK (List.mem_of_find?_eq_some hf) (strictB_sound h3) (hk _ _ _ _ _ _ h4)
            (teq_sound h2).symm
        · cases h
      · cases h
  · cases h

/-- A constructor without arguments evaluates to itself only. -/
theorem ctor0_eval {ind : InductiveId} {c0 : Nat} {r : LBTerm}
    (h : LBEval defaultFlags T.lenv (.construct ind c0 List.nil) r) : r = .construct ind c0 List.nil := by
  cases h with
  | constructBlock e => cases e
  | atom _ => rfl

/-- **`iotaC`**: a `case` on a constructor without arguments. -/
def chkIotaC (T : Tab) (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  match t with
  | .case (ind, pars) (.construct ind' c0 List.nil) brs =>
    match brs[c0]? with
    | some br => iidEq ind ind' && notPropB T ind && k R D N K (iotaRed pars List.nil br) c
    | none => false
  | _ => false

theorem chkIotaC_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkIotaC T k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkIotaC at h
  split at h
  · rename_i ind pars ind' c0 brs
    split at h
    · rename_i br hbr
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have e : ind = ind' := iidEq_sound h1
      subst e
      exact .iotaC (args := List.nil) rfl (fun _ => rfl) (by simp) (fun r hr => ctor0_eval hr)
        (notPropB_sound h2) hbr (hk _ _ _ _ _ _ h3)
    · cases h
  · cases h

/-- `applG` without the rules that `ext` enables. -/
def appl (T : Tab) (cinv : Name → Option (InductiveId × Nat))
    (C : List (LBTerm × Name × Bool × List Bool)) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  applG false T cinv C D N K t c

/-- The first subterm at a strict position (function before argument) that `p` accepts. -/
def strictFind (p : LBTerm → Bool) : LBTerm → Option LBTerm
  | t@(.app f a) => if p t then some t else (strictFind p f).orElse fun _ => strictFind p a
  | t@(.letIn _ b _) => if p t then some t else strictFind p b
  | t@(.case _ d _) => if p t then some t else strictFind p d
  | t@(.proj _ d) => if p t then some t else strictFind p d
  | t => if p t then some t else none

/-- **`ghostS`**: a call of a head of `BH` at a strict position of a `case` discriminant bound to a
variable of the substitution only (the right operand of `&&` that LCNF does not compute). -/
def chkGhostS (T : Tab) (C : List (LBTerm × Name × Bool × List Bool))
    (BH : List (Kername × List LBTerm)) (k : Kc) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match t with
  | .case _ d _ =>
    match strictFind (bhCallB T BH N) d with
    | some s =>
      match abstS s xR t with
      | some t' =>
        closedn 0 s && !memB (ghostSOf D K) D && !memB (ghostSOf D K) N &&
          !hasFVar (ghostSOf D K) s && !hasFVar (ghostSOf D K) t' && !(ghostSOf D K == xR) &&
          freshCB C (ghostSOf D K) && strictB xR t' &&
          teq (fsub (List.cons (xR, s) List.nil) t') t && lenvClosedB T.lenv &&
          k R D N (addK K (ghostSOf D K) s) (fsub (List.cons (xR, .fvar (ghostSOf D K)) List.nil) t') c
      | none => false
    | none => false
  | _ => false

theorem chkGhostS_sound {BH : List (Kername × List LBTerm)} {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkGhostS T C BH k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkGhostS at h
  split at h
  · split at h
    · rename_i s _
      split at h
      · rename_i t' _
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
        exact .ghostS (lenvClosedB_sound h10) h1 (memB_false h2) (memB_false h3) h4 h5
          (fun e => by rw [e, (fv_beq_iff _ _).mpr rfl] at h6; cases h6) (freshCB_sound h7)
          (strictB_sound h8) (hk _ _ _ _ _ _ h11) (teq_sound h9).symm
      · cases h
    · cases h
  · cases h

/-- **`caseC`**: a `case` discriminant whose only free variable holds one of finitely many values
(`finVarB`) and whose value is the same closed data value for each, replaced by that value. -/
def chkCaseC (T : Tab) (BH : List (Kername × List LBTerm)) (k : Kc) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match t with
  | .case ip d brs =>
    match K.findSome? (fun e => if hasFVar e.1 d && onlyFV e.1 d then
        (finVarB T BH N K e.1).map fun V => (e.1, V) else none) with
    | some (y, V) =>
      match V with
      | v1 :: _ =>
        match NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv (fsub (List.cons (y, v1) List.nil) d) with
        | some u =>
          noFV u && dataB u && onlyFV y d &&
            V.all (fun v => evalTo T (fsub (List.cons (y, v) List.nil) d) u) &&
            !hasFVarB xR brs &&
            teq (fsub (List.cons (xR, d) List.nil) (.case ip (.fvar xR) brs)) t &&
            k R D N K (fsub (List.cons (xR, u) List.nil) (.case ip (.fvar xR) brs)) c
        | none => false
      | List.nil => false
    | none => false
  | _ => false

theorem chkCaseC_sound {BH : List (Kername × List LBTerm)} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2)
    {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkCaseC T BH k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkCaseC at h
  split at h
  · rename_i ip d brs
    split at h
    · rename_i y V hf
      obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some hf
      split at he
      · obtain ⟨V', hV', he'⟩ := Option.map_eq_some_iff.mp he
        cases he'
        split at h
        · split at h
          · rename_i u _
            simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
            obtain ⟨⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
            exact .caseC (finVarB_sound hBH hV') (onlyFV_sound h3) (noFV_sound h1)
              (fun v hv => evalTo_sound (h4 v hv)) (.case .here h5) (hk _ _ _ _ _ _ h7)
              (teq_sound h6).symm
          · cases h
        · cases h
      · cases he
    · cases h
  · cases h

/-- A β-redex whose argument is a value (`argVB`). -/
def betaRedexB (T : Tab) (D : List FVarId) : LBTerm → Bool
  | .app (.lambda _ _) a => (argVB T D a).isSome
  | _ => false

/-- **`betaS`**: β at a strict position, with an argument that is a value. -/
def chkBetaS (T : Tab) (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  match strictFind (betaRedexB T D) t with
  | some (.app (.lambda na b) a) =>
    match argVB T D a, abstS (.app (.lambda na b) a) xR t with
    | some w, some t' =>
      strictB xR t' && teq (fsub (List.cons (xR, .app (.lambda na b) a) List.nil) t') t &&
        k R D N K (fsub (List.cons (xR, csubst w 0 b) List.nil) t') c
    | _, _ => false
  | _ => false

theorem chkBetaS_sound {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkBetaS T k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkBetaS at h
  split at h
  · rename_i na b a _
    split at h
    · rename_i w t' hw _
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      exact .betaS (argVB_sound hw) (strictB_sound h1) (hk _ _ _ _ _ _ h3) (teq_sound h2).symm
    · cases h
  · cases h

/-! ## Further rules: `caseFloat`, adding zero, the projection of a decision -/

/-- A `case` whose branches bind no field. -/
def caseNoFieldsB : LBTerm → Bool
  | .case _ _ brs => brs.all (·.1.isEmpty)
  | _ => false

/-- **`caseFloat`**: against LCNF's `cases`, the first `case` without fields at a strict
position below the head of the kernel term is moved out of its context. -/
def chkCaseFloat (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm)
    (c : Code .pure) : Bool :=
  match c with
  | .cases _ =>
    match strictFind caseNoFieldsB t with
    | some (.case ip s brs) =>
      match abstS (.case ip s brs) xR t with
      | some t' =>
        !teq t' (.fvar xR) && strictB xR t' && brs.all (·.1.isEmpty) &&
          teq (fsub (List.cons (xR, .case ip s brs) List.nil) t') t &&
          k R D N K (.case ip s (brs.map fun br => (br.1, fsub (List.cons (xR, br.2) List.nil) t'))) c
      | none => false
    | _ => false
  | _ => false

theorem chkCaseFloat_sound {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkCaseFloat k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkCaseFloat at h
  split at h
  · split at h
    · rename_i ip s brs _
      split at h
      · rename_i t' _
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩ := h
        rw [← teq_sound h4]
        exact .caseFloat (strictB_sound h2) (fun br hb => List.isEmpty_iff.mp (h3 br hb))
          (hk _ _ _ _ _ _ h5)
      · cases h
    · cases h
  · cases h

/-- The heads of `Nat.add`: `kn` on two unary numerals evaluates to their sum. -/
def AddHeads (T : Tab) (AH : List Kername) : Prop :=
  ∀ kn ∈ AH, ∀ x y, LBEval defaultFlags T.lenv
    (mkApps (.const kn) (List.cons (LM.Init.numL T.iid x) (List.cons (LM.Init.numL T.iid y) List.nil)))
    (LM.Init.numL T.iid (x + y))

/-- `kn 0 y` with `kn` a head of `Nat.add` and `y` a numeric variable. -/
def addZB (T : Tab) (AH : List Kername) (N : List FVarId) : LBTerm → Bool
  | .app (.app (.const kn) z) (.fvar y) =>
    AH.any (fun k => decide (k = kn)) && teq z (LM.Init.numL T.iid 0) && memB y N
  | _ => false

/-- **Adding zero**: `kn 0 y` at a strict position replaced by `y` (`replS`). -/
def chkAddZ (T : Tab) (AH : List Kername) (k : Kc) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match strictFind (addZB T AH N) t with
  | some (.app (.app (.const kn) z) (.fvar y)) =>
    match abstS (.app (.app (.const kn) z) (.fvar y)) xR t with
    | some t' =>
      AH.any (fun k => decide (k = kn)) && teq z (LM.Init.numL T.iid 0) && memB y N &&
        strictB xR t' && teq (fsub (List.cons (xR, .app (.app (.const kn) z) (.fvar y)) List.nil) t') t &&
        k R D N K (fsub (List.cons (xR, .fvar y) List.nil) t') c
    | none => false
  | _ => false

/-- The premise of `replS` for `kn 0 y`. -/
theorem addZ_repl {AH : List Kername} (hAH : AddHeads T AH) {kn : Kername} (hkn : kn ∈ AH)
    {N : List FVarId} {y : FVarId} (hy : y ∈ N) (θ : List (FVarId × LBTerm)) (r : LBTerm)
    (hn : ∀ y ∈ N, ∃ n, tfind θ y = some (LM.Init.numL T.iid n))
    (hev : LBEval defaultFlags T.lenv
      (fsub θ (.app (.app (.const kn) (LM.Init.numL T.iid 0)) (.fvar y))) r) :
    LBEval defaultFlags T.lenv (fsub θ (.fvar y)) r := by
  obtain ⟨m, hm⟩ := hn y hy
  rw [fsub_fvar_of hm]
  rw [fsub_app, fsub_app, fsub_fvar_of hm, fsub_noFV (B := .const kn) (fun _ => rfl),
    fsub_noFV (B := LM.Init.numL T.iid 0) (fun _ => rfl)] at hev
  have h1 := hAH kn hkn 0 m
  rw [Nat.zero_add] at h1
  rw [Test.LBEval.deterministic hev h1]
  exact LBEval.idem h1

theorem chkAddZ_sound {AH : List Kername} (hAH : AddHeads T AH) {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkAddZ T AH k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkAddZ at h
  split at h
  · rename_i kn z y _
    split at h
    · rename_i t' _
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨kn', hkn, rfl⟩, hz⟩, hy⟩, h4⟩, h5⟩, h6⟩ := h
      have hz' := teq_sound hz
      subst hz'
      exact .replS (fun θ r _ hn _ hev => addZ_repl hAH hkn (memB_sound hy) θ r hn hev)
        (strictB_sound h4) (hk _ _ _ _ _ _ h6) (teq_sound h5).symm
    · cases h
  · cases h

/-- `kDec □ (fvar y)` (`Decidable.decide □ y`). -/
def decAppB : LBTerm → Bool
  | .app (.app (.const _) .box) (.fvar _) => true
  | _ => false

/-- The projection of the body of a projection function `λ _ self. proj p self`. -/
def projOfConst (lenv : GlobalDeclarations) (kn : Kername) : Option ProjectionInfo :=
  match lookupConst lenv kn with
  | some { cst_body := some (.lambda _ (.lambda _ (.proj p (.bvar 0)))) } => some p
  | _ => none

/-- `kDec □ v` and `proj p v` evaluate (by the fuel evaluator) to the same closed term. -/
def projAgreeB (T : Tab) (kDec : Kername) (p : ProjectionInfo) (v : LBTerm) : Bool :=
  match NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv (.app (.app (.const kDec) .box) v) with
  | some w => evalTo T (.proj p v) w
  | none => false

theorem projAgreeB_sound {kDec : Kername} {p : ProjectionInfo} {v : LBTerm}
    (h : projAgreeB T kDec p v = true) {r : LBTerm}
    (hr : LBEval defaultFlags T.lenv (.app (.app (.const kDec) .box) v) r) :
    LBEval defaultFlags T.lenv (.proj p v) r := by
  unfold projAgreeB at h
  split at h
  · rename_i w hw
    rw [Test.LBEval.deterministic hr (NaturalModel.LBEvalFuel.lbEvalFuel_sound hw)]
    exact evalTo_sound h
  · cases h

/-- **The projection of a decision**: `kDec □ y` at a strict position,
with `y` of finitely many values (`finVarB`; the `Decidable` result of `instDecidableEqNat`), is
replaced by `proj p y`, where `p` is the projection of `kDec`'s body (`Decidable.decide`) and both
agree on each value of `y` (`replS`); LCNF's projection then follows by `letProj`. -/
def chkProjR (T : Tab) (BH : List (Kername × List LBTerm)) (k : Kc) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match strictFind decAppB t with
  | some (.app (.app (.const kDec) .box) (.fvar y)) =>
    match finVarB T BH N K y, projOfConst T.lenv kDec,
        abstS (.app (.app (.const kDec) .box) (.fvar y)) xR t with
    | some V, some p, some t' =>
      V.all (projAgreeB T kDec p) && strictB xR t' &&
        teq (fsub (List.cons (xR, .app (.app (.const kDec) .box) (.fvar y)) List.nil) t') t &&
        k R D N K (fsub (List.cons (xR, .proj p (.fvar y)) List.nil) t') c
    | _, _, _ => false
  | _ => false

theorem chkProjR_sound {BH : List (Kername × List LBTerm)} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2)
    {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkProjR T BH k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkProjR at h
  split at h
  · rename_i kDec y _
    split at h
    · rename_i V p t' hV _ _
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      refine .replS (fun θ r hθ hn hK hev => ?_) (strictB_sound h2) (hk _ _ _ _ _ _ h4)
        (teq_sound h3).symm
      obtain ⟨s0, hk0, hS⟩ := finVarB_sound hBH hV
      obtain ⟨u, hu, hue⟩ := hK _ _ hk0
      have huV := hS θ u hθ hn hK hue
      rw [fsub_app, fsub_app, fsub_fvar_of hu, fsub_noFV (B := .const kDec) (fun _ => rfl),
        fsub_noFV (B := .box) (fun _ => rfl)] at hev
      rw [fsub_proj, fsub_fvar_of hu]
      exact projAgreeB_sound (h1 u huV) hev
    · cases h
  · cases h

/-- The entry of `C` for the LCNF declaration `g` whose head is a constant that evaluates to the
closed λ value `s`. -/
def foldEntry (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (g : Name) (s : LBTerm) :
    Option Kername :=
  C.findSome? fun e => if e.2.1 == g then
    match e.1 with
    | .const kn => if evalTo T (.const kn) s then some kn else none
    | _ => none
  else none

/-- **The fold of a call head** (`closedR` backwards): against LCNF's `let y := g …`, a
closed λ value at a strict position that is the value of the head constant `kn` of `g`'s entry
(`instDecidableEqNat` substituted by its value inside `instBEqOfDecidableEq`) is replaced by
`kn`, so that `letC` finds the call. -/
def chkFoldC (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (k : Kc) (R : Bool)
    (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match c with
  | .let d _ =>
    match d.value with
    | .const g _ _ =>
      match strictFind (fun s => isLambdaT s && noFV s && (foldEntry T C g s).isSome) t with
      | some s =>
        match foldEntry T C g s, abstS s xC t with
        | some kn, some t' =>
          noFV s && evalTo T s s && evalTo T (.const kn) s && strictB xC t' &&
            teq (fsub (List.cons (xC, s) List.nil) t') t &&
            k R D N K (fsub (List.cons (xC, .const kn) List.nil) t') c
        | _, _ => false
      | none => false
    | _ => false
  | _ => false

theorem chkFoldC_sound {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkFoldC T C k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkFoldC at h
  split at h
  · split at h
    · split at h
      · rename_i s _
        split at h
        · rename_i kn t' _ _
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
          have hs := evalTo_sound h2
          refine .closedR (noFV_sound h1) (fun _ => rfl) (fun v hv => ?_) (strictB_sound h4)
            (hk _ _ _ _ _ _ h6) (teq_sound h5).symm
          rw [Test.LBEval.deterministic hv hs]
          exact evalTo_sound h3
        · cases h
      · cases h
    · cases h
  · cases h

/-- **`unK` at a strict position before a call**: against LCNF's `let y := g …`, a
variable `z` of the substitution only (`z ∉ D`) at a strict position whose known equation contains
a call of a head of `g`'s entries is replaced by its equation (the argument that `betaK` bound). -/
def chkUnKA (C : List (LBTerm × Name × Bool × List Bool)) (k : Kc) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match c with
  | .let d _ =>
    match d.value with
    | .const g _ _ =>
      match K.find? (fun e => !memB e.1 D && !isGhostS e.1 &&
          (strictFind (fun u => C.any fun h => h.2.1 == g && teq h.1 (spine u).1) e.2).isSome &&
          (abstS (.fvar e.1) xR t).isSome) with
      | some (z, a) =>
        match abstS (.fvar z) xR t with
        | some t' => !hasFVar xR t && teq (fsub (List.cons (xR, .fvar z) List.nil) t') t &&
            strictB xR t' && k R D N K (fsub (List.cons (xR, a) List.nil) t') c
        | none => false
      | none => false
    | _ => false
  | _ => false

theorem chkUnKA_sound {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkUnKA C k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkUnKA at h
  split at h
  · split at h
    · split at h
      · rename_i z a hf
        split at h
        · rename_i t' _
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨-, h2⟩, h3⟩, h4⟩ := h
          exact .unK (List.mem_of_find?_eq_some hf) (strictB_sound h3) (hk _ _ _ _ _ _ h4)
            (teq_sound h2).symm
        · cases h
      · cases h
    · cases h
  · cases h

/-- The fuel value of `s` with `y` set to `v`. -/
def valAt (T : Tab) (y : FVarId) (s v : LBTerm) : Option LBTerm :=
  NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv (fsub (List.cons (y, v) List.nil) s)

/-- `s` and `s'` have the same value at each value `v ∈ V` of `y`. -/
def sameAtB (T : Tab) (y : FVarId) (V : List LBTerm) (s s' : LBTerm) : Bool :=
  V.all fun v => match valAt T y s v with
    | some w => evalTo T (fsub (List.cons (y, v) List.nil) s') w
    | none => false

/-- The `case` on `y` (constructor values `V`, without fields, in the order of the constructors)
whose branches are the values of `s`. -/
def caseOn (T : Tab) (y : FVarId) (V : List LBTerm) (s : LBTerm) : Option LBTerm :=
  match V with
  | .construct ind _ _ :: _ =>
    match indIsPropAndPars T.lenv ind with
    | some (false, pars) =>
      (V.mapM fun v => (valAt T y s v).map fun w => (List.nil, w)).map fun brs =>
        .case (ind, pars) (.fvar y) brs
    | _ => none
  | _ => none

/-- **The case split on a variable with finitely many values** (`replS`): against LCNF's
`cases y`, the first strict subterm whose only free variable is `y` and whose values at the values
of `y` are data is replaced by the `case` on `y` with those values as branches (`ite … y …` as
`case y [1, 0]`, which `caseFloat` then moves out of its context). -/
def chkCaseSplit (T : Tab) (BH : List (Kername × List LBTerm)) (k : Kc) (R : Bool)
    (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match c with
  | .cases cs =>
    match finVarB T BH N K cs.discr with
    | some V =>
      match strictFind (fun u => !teq u (.fvar cs.discr) && hasFVar cs.discr u && onlyFV cs.discr u &&
          V.all (fun v => match valAt T cs.discr u v with | some w => dataB w && noFV w | none => false)) t with
      | some s =>
        match caseOn T cs.discr V s, abstS s xR t with
        | some s', some t' =>
          onlyFV cs.discr s && onlyFV cs.discr s' && sameAtB T cs.discr V s s' && strictB xR t' &&
            teq (fsub (List.cons (xR, s) List.nil) t') t &&
            k R D N K (fsub (List.cons (xR, s') List.nil) t') c
        | _, _ => false
      | none => false
    | none => false
  | _ => false

theorem chkCaseSplit_sound {BH : List (Kername × List LBTerm)} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2)
    {k : Kc} (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkCaseSplit T BH k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkCaseSplit at h
  split at h
  · rename_i cs
    split at h
    · rename_i V hV
      split at h
      · rename_i s _
        split at h
        · rename_i s' t' _ _
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
          refine .replS (fun θ r hθ hn hK hev => ?_) (strictB_sound h4) (hk _ _ _ _ _ _ h6)
            (teq_sound h5).symm
          obtain ⟨s0, hk0, hS⟩ := finVarB_sound hBH hV
          obtain ⟨u, hu, hue⟩ := hK _ _ hk0
          have huV := hS θ u hθ hn hK hue
          rw [fsub_only (onlyFV_sound h1) hu] at hev
          rw [fsub_only (onlyFV_sound h2) hu]
          have hu3 := List.all_eq_true.mp h3 u huV
          unfold valAt at hu3
          split at hu3
          · rename_i w hw
            rw [Test.LBEval.deterministic hev (NaturalModel.LBEvalFuel.lbEvalFuel_sound hw)]
            exact evalTo_sound hu3
          · cases hu3
        · cases h
      · cases h
    · cases h
  · cases h

/-- The constant of `hs` whose value is the fuel value of the closed term `s` (not a constant). -/
def foldTo (T : Tab) (hs : List Kername) (s : LBTerm) : Option Kername :=
  match s with
  | .const _ => none
  | _ =>
    if noFV s then
      match NaturalModel.LBEvalFuel.lbEvalFuel closedFuel T.lenv s with
      | some w => hs.find? fun kn => evalTo T (.const kn) w
      | none => none
    else none

/-- **The fold of a closed head** (`closedR` backwards): a closed subterm at a strict
position whose value is that of a head of `Nat.add` (`AH`; `proj Add (Add.mk □ Nat.add)`, the
instance's projection) is replaced by that constant, for adding zero and `letC`. -/
def chkFoldA (T : Tab) (AH : List Kername) (k : Kc) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match strictFind (fun s => (foldTo T AH s).isSome) t with
  | some s =>
    match foldTo T AH s, abstS s xC t with
    | some kn, some t' =>
      noFV s && strictB xC t' && teq (fsub (List.cons (xC, s) List.nil) t') t &&
        k R D N K (fsub (List.cons (xC, .const kn) List.nil) t') c
    | _, _ => false
  | none => false

theorem chkFoldA_sound {AH : List Kername} {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkFoldA T AH k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkFoldA at h
  split at h
  · rename_i s _
    split at h
    · rename_i kn t' hf _
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      unfold foldTo at hf
      split at hf
      · cases hf
      · simp only [h1, ite_true] at hf
        split at hf
        · rename_i w hw
          have hkn := List.find?_some hf
          refine .closedR (noFV_sound h1) (fun _ => rfl) (fun v hv => ?_) (strictB_sound h2)
            (hk _ _ _ _ _ _ h4) (teq_sound h3).symm
          rw [Test.LBEval.deterministic hv (NaturalModel.LBEvalFuel.lbEvalFuel_sound hw)]
          exact evalTo_sound hkn
        · cases hf
    · cases h
  · cases h

/-- The LCNF code is `return x` or a call of the declaration `g`. -/
def codeRetOrCall (c : Code .pure) (p : Name → Bool) : Bool :=
  match c with
  | .return _ => true
  | .let d _ => match d.value with
    | .const g _ _ => p g
    | _ => false
  | _ => false

/-- The LCNF code is a call. -/
def codeCallB (c : Code .pure) : Bool :=
  match c with
  | .let d _ => match d.value with
    | .const .. => true
    | _ => false
  | _ => false

/-- The LCNF code is a projection. -/
def codeProj (c : Code .pure) : Bool :=
  match c with
  | .let d _ => match d.value with
    | .proj .. => true
    | _ => false
  | _ => false

/-- A strict `case` on the variable `y` below the head. -/
def caseOnVarB (y : FVarId) : LBTerm → Bool
  | .case _ (.fvar z) _ => z == y
  | _ => false

/-- **The further rules**, each tried only in the situation it is made for, after the other
rules failed: `caseFloat` against `cases y` when a `case` on `y` is strict below
the head; the case split against `cases y`; the projection of a decision against a projection;
the fold of a call head and `unK` before a call; adding zero and the fold of a `Nat.add` head
against `return` or a call of `Nat.add`. -/
def chkB2 (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (BH : List (Kername × List LBTerm))
    (AH : List Kername) (k : Kc) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  (match c with
   | .cases cs =>
     (!caseOnVarB cs.discr t && (strictFind (caseOnVarB cs.discr) t).isSome &&
        chkCaseFloat k R D N K t c) ||
     (!(strictFind (caseOnVarB cs.discr) t).isSome && chkCaseSplit T BH k R D N K t c)
   | _ => false) ||
  (codeProj c && chkProjR T BH k R D N K t c) ||
  (codeCallB c &&
    (chkFoldC T C k R D N K t c || chkUnKA C k R D N K t c)) ||
  (!AH.isEmpty && codeRetOrCall c (· == ``Nat.add) &&
    (chkAddZ T AH k R D N K t c || chkFoldA T AH k R D N K t c))

theorem chkB2_sound {BH : List (Kername × List LBTerm)} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2)
    {AH : List Kername} (hAH : AddHeads T AH) {k : Kc}
    (hk : ∀ R D N K t c, k R D N K t c = true → ECode T C R D N K t c)
    {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure}
    (h : chkB2 T C BH AH k R D N K t c = true) : ECode T C R D N K t c := by
  unfold chkB2 at h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · split at h
    · rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Bool.and_eq_true] at h
        exact chkCaseFloat_sound hk h.2
      · rw [Bool.and_eq_true] at h
        exact chkCaseSplit_sound hBH hk h.2
    · cases h
  · rw [Bool.and_eq_true] at h
    exact chkProjR_sound hBH hk h.2
  · rw [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h | h
    · exact chkFoldC_sound hk h
    · exact chkUnKA_sound hk h
  · rw [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h | h
    · exact chkAddZ_sound hAH hk h
    · exact chkFoldA_sound hk h

/-- **The check of `ECode`**, with the rules on decisions when `ext` (`iotaC`, `caseB` with the
heads `BH`). -/
def chkG (T : Tab) (C : List (LBTerm × Name × Bool × List Bool))
    (cinv : Name → Option (InductiveId × Nat)) (BH : List (Kername × List LBTerm))
    (AH : List Kername) (ext : Bool) : Nat → Kc
  | 0, _, _, _, _, _, _ => false
  | f + 1, R, D, N, K, t, c =>
    if (reuseFindG false K D t).isSome then chkReuseG false (chkG T C cinv BH AH ext f) R D N K t c
    else if (closedRedexGT ext T C true t (clT t)).isSome then chkClosedG T C ext (chkG T C cinv BH AH ext f) R D N K t c
    else if (ext && chkReuseG true (chkG T C cinv BH AH ext f) R D N K t c) = true then true
    else if (ext && chkB2 T C BH AH (chkG T C cinv BH AH ext f) R D N K t c) = true then true
    else if applG ext T cinv C D N K t c then
      chkRet R D N K t c || chkLetC T C (chkG T C cinv BH AH ext f) R D N K t c ||
        chkLetV T C cinv (chkG T C cinv BH AH ext f) R D N K t c ||
        chkCases T C (chkG T C cinv BH AH ext f) R D N K t c ||
        chkProj T C (chkG T C cinv BH AH ext f) R D N K t c ||
        chkLetProj T C (chkG T C cinv BH AH ext f) R D N K t c
    else chkUnfold T (chkG T C cinv BH AH ext f) R D N K t c || chkBeta T (chkG T C cinv BH AH ext f) R D N K t c ||
      chkZeta T (chkG T C cinv BH AH ext f) R D N K t c || chkCaseApp T (chkG T C cinv BH AH ext f) R D N K t c ||
      chkBetaK T C (chkG T C cinv BH AH ext f) R D N K t c || chkUnK (chkG T C cinv BH AH ext f) R D N K t c ||
      (ext && (chkIotaC T (chkG T C cinv BH AH ext f) R D N K t c ||
        chkCaseB T BH (chkG T C cinv BH AH ext f) R D N K t c ||
        chkUnKS (chkG T C cinv BH AH ext f) R D N K t c ||
        chkCaseV T BH (chkG T C cinv BH AH ext f) R D N K t c ||
        chkCaseC T BH (chkG T C cinv BH AH ext f) R D N K t c ||
        chkGhostS T C BH (chkG T C cinv BH AH ext f) R D N K t c ||
        chkBetaS T (chkG T C cinv BH AH ext f) R D N K t c))

theorem chkG_sound {cinv : Name → Option (InductiveId × Nat)} {BH : List (Kername × List LBTerm)}
    {AH : List Kername} {ext : Bool} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2) (hAH : AddHeads T AH) :
    ∀ (f : Nat) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm)
      (c : Code .pure), chkG T C cinv BH AH ext f R D N K t c = true → ECode T C R D N K t c
  | 0, _, _, _, _, _, _, h => by simp [chkG] at h
  | f + 1, R, D, N, K, t, c, h => by
    have hk := chkG_sound (cinv := cinv) (ext := ext) hBH hAH f
    unfold chkG at h
    split at h
    · exact chkReuseG_sound hk h
    split at h
    · exact chkClosedG_sound hk h
    split at h
    · rename_i hr
      simp only [Bool.and_eq_true] at hr
      exact chkReuseG_sound hk hr.2
    split at h
    · rename_i hr
      simp only [Bool.and_eq_true] at hr
      exact chkB2_sound hBH hAH hk hr.2
    split at h
    · simp only [Bool.or_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact chkRet_sound h
      · exact chkLetC_sound hk h
      · exact chkLetV_sound hk h
      · exact chkCases_sound hk h
      · exact chkProj_sound hk h
      · exact chkLetProj_sound hk h
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | ⟨-, (((((h | h) | h) | h) | h) | h) | h⟩
      · exact chkUnfold_sound hk h
      · exact chkBeta_sound hk h
      · exact chkZeta_sound hk h
      · exact chkCaseApp_sound hk h
      · exact chkBetaK_sound hk h
      · exact chkUnK_sound hk h
      · exact chkIotaC_sound hk h
      · exact chkCaseB_sound hBH hk h
      · exact chkUnKS_sound hk h
      · exact chkCaseV_sound hBH hk h
      · exact chkCaseC_sound hBH hk h
      · exact chkGhostS_sound hk h
      · exact chkBetaS_sound hk h

/-- **The check of `ECode`** (`chkG` without the rules that `ext` enables). -/
def chk (T : Tab) (C : List (LBTerm × Name × Bool × List Bool))
    (cinv : Name → Option (InductiveId × Nat)) : Nat → Kc :=
  chkG T C cinv List.nil List.nil false

theorem chk_sound {cinv : Name → Option (InductiveId × Nat)} :
    ∀ (f : Nat) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm)
      (c : Code .pure), chk T C cinv f R D N K t c = true → ECode T C R D N K t c :=
  chkG_sound (fun _ h => by cases h) (fun _ h => by cases h)

end LcnfProof.KlSim
