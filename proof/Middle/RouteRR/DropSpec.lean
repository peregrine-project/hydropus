import PureVeir

/-!
# Drop specialisation

Perceus (Reinking, Xie, de Moura and Leijen, PLDI 2021, §2.3 and §3.3) specialises a `drop x` of a
cell whose constructor is known (inside the branch of a match on `x`) into
`if is-unique(x) then drop the fields; free(x) else decref(x)`, and fuses the `dup`s of the
fields that the branch projected with the drops of the specialised path: on the unique path the
projections take over the references of the fields, so neither the `dup` nor the field `drop`
remains; on the shared path the `dup`s are kept.

In the route's λpure program after the RC pass (`RCB.rcProgB`) and the masked reset
(`RCB.rmProg`), the pattern is
`let z₁ := proj[i₁] x; inc z₁; …; let zₖ := proj[iₖ] x; inc zₖ; dec x` in an alternative of
`cases x` whose constructor has `n` object fields and no scalars. `dsProg` rewrites it into
`let z₁ := proj[i₁] x; …; let zₖ := proj[iₖ] x; let w := _rcb_resetm.n.M x; dec w` with the mask
`M` of `i₁ … iₖ` (`eraseProjInc` finds the pairs): the masked reset `resetMFn n M`
(Lean's `ExpandResetReuse` fast and slow paths) followed by the decrement of its
token. On a unique `x` the fields outside `M` are decremented, `x` becomes the token (`m_other :=
0`) and `dec w` frees its memory without touching the fields; on a shared `x` the fields in `M` are
incremented, `x` is decremented, the token is the box `0` and `dec w` does nothing. This is
Perceus's specialised drop with the fused `dup`s, written with the reset of the reuse analysis
whose reuse does not follow (Perceus's `drop-reuse` with the token freed).

Deviation from Perceus: the unique path decrements the fields outside the mask in the masked reset
and frees the cell by the generic `pg_dec` of the token (one call more than Perceus's inline
`free`); no new runtime function is introduced, so the emitted reset is `resetMFn`, for which
`resetMFn_unique`, `resetMFn_shared` hold.

`compileProgRCBRD`: `compileProgRCBR P roots true alloc false` with `dsProg` after
`rmProg`; the shapes of both are emitted.
-/

@[expose] public section

namespace Middle.RouteRR

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RC
open PureVeir.Compiler.RCB

/-- The specialised drops in code; `sh x = some n` inside an alternative of `cases x` whose
    constructor has `n` object fields and no scalars. -/
partial def dsCode (sh : FVarId → Option Nat) (ds : Array (CodeDecl .impure)) :
    Code .impure → Code .impure
  | .let d k => dsCode sh (ds.push (.let d)) k
  | .inc x n cc pp k _ => dsCode sh (ds.push (.inc x n cc pp)) k
  | .dec x n cc pp o k _ =>
    match sh x with
    | some sz =>
      if n == 1 then
        -- `eraseProjInc` takes and gives the declarations with the last one first
        let (ds', keep, M) := eraseProjInc x sz ds.toList.reverse 0
        if M == 0 then dsCode sh (ds.push (.dec x n cc pp o)) k
        else
          let w : FVarId := ⟨.str x.name "rcbd"⟩
          attachCodeDecls (keep ++ ds').reverse.toArray
            (.let { fvarId := w, binderName := `w, type := objTy,
                    value := .fap (resetMName sz M) #[.fvar x] }
              (.dec w 1 cc pp o (dsCode sh #[] k)))
      else dsCode sh (ds.push (.dec x n cc pp o)) k
    | none => dsCode sh (ds.push (.dec x n cc pp o)) k
  | .jp d k => dsCode sh (ds.push (.jp (funWith d (dsCode sh #[] d.value)))) k
  | .cases cs =>
    attachCodeDecls ds (.cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ =>
      let sh' : FVarId → Option Nat := match altObjSize a with
        | some n => fun y => if y == cs.discr then some n else sh y
        | none => sh
      altWith a (dsCode sh' #[] a.getCode))))
  | .uset x i y k _ => dsCode sh (ds.push (.uset x i y)) k
  | .sset x i off y ty k _ => dsCode sh (ds.push (.sset x i off y ty)) k
  | c => attachCodeDecls ds c

/-- The program with the specialised drops, and the masked resets that it calls (with the
    declarations `rrDecl`). -/
def dsProg (P : IProg) (fs : List Name) : IProg × List (Nat × Nat) :=
  let tr (d : Decl .impure) : Decl .impure :=
    match d.value with
    | .code b => { d with value := .code (dsCode (fun _ => none) #[] b) }
    | .extern _ => d
  let dec1 (f : Name) : Option (Decl .impure) :=
    (P.decl? f).map fun d => if fs.contains f then tr d else d
  let P1 : IProg := { P with decl? := dec1 }
  let shapes := (fs.flatMap fun f => match bodyOf P1 f with
    | some (_, b) => rmShapes b
    | none => []).eraseDups
  let extra := shapes.map fun (n, M) => rrDecl (resetMName n M) 1
  let dec2 (f : Name) : Option (Decl .impure) :=
    match dec1 f with
    | some d => some d
    | none => extra.find? (·.name == f)
  ({ P with decl? := dec2 }, shapes)

/-! ## The total pass

`dsT` is `dsCode` as a total function: the declarations before the current point are kept in a
list, most recent first (`attachRev` puts them back in front of code), `erasePI` is
`eraseProjInc` on that list (the removed pairs in program order), and the specialised
drop rebinds the cell's own name, `let x := _rcb_resetm.n.M x; dec x`, where `dsCode` binds a new
name `x.rcbd`. The masked reset returns its argument in λpure, so the rebinding changes no value,
and no name has to be fresh. A specialisation needs the masked reset's name to be
the identity declaration of the target (`okR`). -/

theorem sizeOf_altCode_lt (a : Alt .impure) : sizeOf (altCode a) < sizeOf a := by
  cases a <;> simp [altCode] <;> omega

/-- One declaration in front of code. -/
def attach1 : CodeDecl .impure → Code .impure → Code .impure
  | .let d, k => .let d k
  | .fun d h, k => .fun d k h
  | .jp d, k => .jp d k
  | .oset x i y h, k => .oset x i y k h
  | .uset x i y h, k => .uset x i y k h
  | .sset x i off y ty h, k => .sset x i off y ty k h
  | .setTag x c h, k => .setTag x c k h
  | .inc x n c p h, k => .inc x n c p k h
  | .dec x n c p o h, k => .dec x n c p o k h
  | .del x h, k => .del x k h

/-- Declarations, most recent first, in front of code. -/
def attachRev : List (CodeDecl .impure) → Code .impure → Code .impure
  | [], k => k
  | d :: ds, k => attachRev ds (attach1 d k)

/-- `eraseProjInc` on the reversed declarations: the pairs `let z := proj[i] x; inc z 1` at the
    end, with distinct fields, are removed; the rest, the pairs in program order (the `let` and the
    flags of the removed `inc`) and the mask. -/
def erasePI (x : FVarId) :
    List (CodeDecl .impure) → Nat →
      List (CodeDecl .impure) × List (LetDecl .impure × Bool × Bool) × Nat
  | acc@(.inc z 1 c p _ :: .let d :: rest), M =>
    match d.value with
    | .oproj i y _ =>
      if d.fvarId == z && y == x && !M.testBit i then
        let r := erasePI x rest (M ||| (1 <<< i))
        (r.1, r.2.1 ++ [(d, c, p)], r.2.2)
      else (acc, [], M)
    | _ => (acc, [], M)
  | acc, M => (acc, [], M)

/-- The `let`s of the removed pairs in front of code. -/
def letsOf (prs : List (LetDecl .impure × Bool × Bool)) (k : Code .impure) : Code .impure :=
  prs.foldr (fun q k => .let q.1 k) k

/-- The specialised drop of `x` with the masked reset `resetMName sz M`. -/
def specLet (x : FVarId) (sz M : Nat) : LetDecl .impure :=
  { fvarId := x, binderName := `w, type := objTy, value := .fap (resetMName sz M) #[.fvar x] }

/-- `cases` with its alternatives replaced. -/
def casesWith : Cases .impure → Array (Alt .impure) → Cases .impure
  | .mk t r d _, alts => .mk t r d alts

theorem casesWith_discr (cs : Cases .impure) (alts : Array (Alt .impure)) :
    (casesWith cs alts).discr = cs.discr := by
  cases cs; rfl

theorem casesWith_alts (cs : Cases .impure) (alts : Array (Alt .impure)) :
    (casesWith cs alts).alts = alts := by
  cases cs; rfl

/-- The shape map of an alternative of `cases` on `x`. -/
def shAlt (sh : FVarId → Option Nat) (x : FVarId) (a : Alt .impure) : FVarId → Option Nat :=
  match altObjSize a with
  | some n => fun y => if y == x then some n else sh y
  | none => sh

/-- **The total pass**: `dsCode` with the declarations kept in a reversed list. -/
def dsT (okR : Nat → Nat → Bool) (sh : FVarId → Option Nat) (acc : List (CodeDecl .impure)) :
    Code .impure → Code .impure
  | .let d k => dsT okR sh (.let d :: acc) k
  | .inc x n cc pp k _ => dsT okR sh (.inc x n cc pp :: acc) k
  | .dec x n cc pp o k _ =>
    match sh x with
    | some sz =>
      if n == 1 then
        let r := erasePI x acc 0
        if r.2.2 != 0 && okR sz r.2.2 then
          attachRev r.1 (letsOf r.2.1 (.let (specLet x sz r.2.2) (.dec x 1 cc pp o (dsT okR sh [] k))))
        else dsT okR sh (.dec x n cc pp o :: acc) k
      else dsT okR sh (.dec x n cc pp o :: acc) k
    | none => dsT okR sh (.dec x n cc pp o :: acc) k
  | .jp d k => dsT okR sh (.jp (funWith d (dsT okR sh [] d.value)) :: acc) k
  | .cases cs =>
    attachRev acc (.cases (casesWith cs (cs.alts.attach.map fun ⟨a, _⟩ =>
      altWith a (dsT okR (shAlt sh cs.discr a) [] (altCode a)))))
  | .uset x i y k _ => dsT okR sh (.uset x i y :: acc) k
  | .sset x i off y ty k _ => dsT okR sh (.sset x i off y ty :: acc) k
  | c => attachRev acc c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := sizeOf_altCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The masked reset `_rcb_resetm.n.M` by its name. -/
def isResetMName : Name → Bool
  | .num (.num `_rcb_resetm _) _ => true
  | _ => false

/-- A declaration whose body returns its only parameter. -/
def isIdDeclB (d : Decl .impure) : Bool :=
  match d.value, d.params.toList with
  | .code (.return p), [q] => p.name == q.fvarId.name
  | _, _ => false

/-- The masked reset `resetMName sz M` is, or becomes, an identity declaration of the target. -/
def okRP (P : IProg) (sz M : Nat) : Bool :=
  match P.decl? (resetMName sz M) with
  | some d => isIdDeclB d
  | none => (P.prim? (resetMName sz M)).isNone

/-- The declaration with the specialised drops. -/
def dsDecl (P : IProg) (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code b => { d with value := .code (dsT (okRP P) (fun _ => none) [] b) }
  | .extern _ => d

/-- **The program with the specialised drops** (total): every declaration through `dsT`; a name
    of a masked reset that is neither a declaration nor a builtin of the source is
    `rrDecl` (an identity). The shapes are those of the reachable names `fs`. -/
def dsProgT (P : IProg) (fs : List Name) : IProg × List (Nat × Nat) :=
  let dec1 (f : Name) : Option (Decl .impure) := (P.decl? f).map (dsDecl P)
  let P1 : IProg := { P with decl? := dec1 }
  let shapes := (fs.flatMap fun f => match bodyOf P1 f with
    | some (_, b) => rmShapes b
    | none => []).eraseDups
  let dec2 (f : Name) : Option (Decl .impure) :=
    match dec1 f with
    | some d => some d
    | none => if isResetMName f && (P.prim? f).isNone then some (rrDecl f 1) else none
  ({ P with decl? := dec2 }, shapes)

/-- The λpure stages of `compileProgRCBRD` before the drop specialisation: the program
    with reset/reuse and its shapes, the reachable names, the program after the RC pass with the
    masked resets and their shapes. -/
def rrdStages (P : IProg) (roots : List Name) (projB : Bool)
    (S? : Option (IProg → List Name → Bool → RCB.Sig)) :
    IProg × List (Nat × Option Nat) × List Name × IProg × List (Nat × Nat) :=
  let (P1, shapes) := RCB.rrProg P roots false false
  let keep := shapes.map fun
    | (n, none) => RCB.resetName n
    | (n, some t) => RCB.reuseName t n
  let S := match S? with
    | some f => f P1 (roots ++ keep) projB
    | none => RCB.inferBorrow P1 (roots ++ keep) projB
  let P2 := RCB.rcProgB P1 S true projB
  let fsR := RCB.reach P1 (roots ++ keep)
  let (P3, mshapes) := RCB.rmProg P2 fsR
  (P1, shapes, fsR, P3, mshapes)

/-- **The route with reset/reuse and drop specialisation** (`compileProgRCBR P roots true alloc
    false` with `dsProgT` after `rmProg`); `ds := false` is the route, `total := false`
    the partial `dsProg` (the pass as measured in run 1). -/
def compileProgRCBRD (P : IProg) (roots : List Name) (alloc : Bool) (ds : Bool := true)
    (projB : Bool := true) (total : Bool := true) (S? : Option (IProg → List Name → Bool → RCB.Sig) := none) :
    Except CompileError Compiled := do
  let (P1, shapes, fsR, P3, mshapes) := rrdStages P roots projB S?
  let (P4, dshapes) := if ds then (if total then dsProgT P3 fsR else dsProg P3 fsR) else (P3, [])
  let C ← compileProg P4 roots false
  let m := C.module
  let apply ← applyFnRC P1
  let mut mine : List MFunc := []
  for sh in shapes do
    match sh with
    | (n, none) => mine := (← resetFn P1 n) :: mine
    | (n, some t) => mine := (← reuseFn P1 t n false) :: mine
  for (n, M) in (mshapes ++ dshapes).eraseDups do
    mine := (← resetMFn P1 n M) :: mine
  let funcs := m.funcs.map fun f =>
    if f.name == "pg_apply_1" then apply
    else match mine.find? (·.name == f.name) with
      | some g => g
      | none => f
  let funcs := funcs ++ [← incFn P1, ← decFnN P1, freeExtern, freeBigExtern]
  let funcs := if alloc then funcs.map (fun f => inlineAlloc (inlineDec f)) else funcs.map inlineDec
  return { C with module := { funcs } }

end Middle.RouteRR
