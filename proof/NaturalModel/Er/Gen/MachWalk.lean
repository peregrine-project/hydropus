import NaturalModel.Er.Gen.WalkFull
import NaturalModel.Er.Gen.MachRel

/-!
# The check of a program at the settings of the command

`runM` is the front of the command: `collectDepsMachine` and `erasePureD`. `decEnv` decodes its declarations (`dec?`) and adds
the declaration of `Nat`. `walkM` compares a decoded term with its source: it is `walk` with one more form, `Nat.succ a`
against `Nat.add a 1`. The operations on `Nat` are declared without a body; they are kept constants, `opsAt`.

The functions `checkValAtM`, `checkRecAtM`, `checkAtM` are those of `Walk.lean` with another walk for `walk`: `walkC`, which reads
machine numbers in the decoded term, or `walkY`, for which the theorems hold.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof NaturalModel.E4.Gen
open AsmNat (natOps)
open LcnfProof.PassB.N (natOpOf)

/-! ## The program of the command -/

/-- The front of the command: the declarations of the source, and the emitted program. -/
def runM (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Option (List ConstantInfo × GlobalDeclarations × LBTerm) :=
  match collectDepsMachine view cfg e with
  | .ok decls => match erasePureD view cfg decls e with
    | .ok (.untyped lenv (some tb), _) => some (decls, lenv, tb)
    | _ => none
  | .error _ => none

/-- The declaration of the inductive type `Nat` of λ□. -/
def natBody : OneInductiveBody :=
  { name := "Nat", propositional := false, ctors := [⟨"Nat.zero", 0⟩, ⟨"Nat.succ", 1⟩], projs := [] }

/-- The declaration of the block of `Nat`. -/
def natDecl : GlobalDecl := .inductiveDecl { npars := 0, bodies := [natBody] }

/-- The fuel of the decoding. -/
def decFuel : Nat := 100000

/-- A decoded term, if it is closed. -/
def decC {T : Prop} (ot : Option (PLift T)) (b : LBTerm) : Option {u : LBTerm // UR T (xp u) b ∧ closedn 0 u = true} :=
  match dec? ot decFuel b with
  | some ⟨u, hu⟩ => if h : closedn 0 u = true then some ⟨u, hu, h⟩ else none
  | none => none

/-- The decoded declarations, and the declaration of `Nat` as the oldest. If the program declares `Nat` itself, this declaration is
left out: no decoded term mentions it (`UR`). -/
def decEnv {T : Prop} (ot : Option (PLift T)) : GlobalDeclarations → Option GlobalDeclarations
  | .nil => some ((natK, natDecl) :: .nil)
  | (kn, d) :: rest => if kn == natK then decEnv ot rest else match decEnv ot rest with
    | none => none
    | some us => match d with
      | .constantDecl ⟨some b⟩ => (decC ot b).map fun u => (kn, .constantDecl ⟨some u.1⟩) :: us
      | .constantDecl ⟨none⟩ => some ((kn, .constantDecl ⟨none⟩) :: us)
      | .inductiveDecl m => some ((kn, .inductiveDecl m) :: us)

/-! ## The walk -/

section step

variable (w : WCtx) (rec : WalkT)

/-- `Nat.succ a` against `Nat.add a 1`. -/
def succArm (ls : List Local) (xs : List Slot) (k : Nat) (e : Lean.Expr) (tb : LBTerm) : Bool :=
  match e, tb with
  | .app (.const c _) a, .app (.app (.const kn) ta) (.app (.construct i 1 .nil) (.construct i' 0 .nil)) =>
    c == ``Nat.succ && kn == toKername ``Nat.add && w.S.contains (``Nat.add, .nil) && iidB i natIndP && iidB i' natIndP &&
      rec ls xs k a ta
  | _, _ => false

/-- One node. -/
def walkStepM : WalkT := fun ls xs k e tb => walkStep w rec ls xs k e tb || succArm w rec ls xs k e tb

end step

/-- **The walk against a decoded term.** -/
def walkM (w : WCtx) : Nat → WalkT
  | 0 => fun _ _ _ _ _ => false
  | fuel + 1 => walkStepM w (walkM w fuel)

/-- The walk for a constant: `y` says that the constant is younger than `Nat.add`. An older one may not use the arm for the
successor, since its value has `Nat.succ` where the program has `Nat.add`. -/
def walkY (y : Bool) (w : WCtx) (fuel : Nat) : WalkT := if y then walkM w fuel else walk w fuel

/-- A literal against a machine number. -/
def litArm (w : WCtx) (e : Lean.Expr) (tb : LBTerm) : Bool :=
  match e, tb with
  | .lit (.natVal n), .prim p => match findConst w.decls ``Nat with
    | some (.inductInfo iv) => w.declB iv true && iidB (WCtx.iid iv) natIndP && primNat p == n
    | _ => false
  | _, _ => false

/-- **The walk against a decoded term with machine numbers.** It accepts no more than `walkY` against the same term with unary numerals
(`walkC_rel` in `MachLit.lean`). -/
def walkC (y : Bool) (w : WCtx) : Nat → WalkT
  | 0 => fun _ _ _ _ _ => false
  | fuel + 1 => fun ls xs k e tb =>
    walkStep w (walkC y w fuel) ls xs k e tb || (y && succArm w (walkC y w fuel) ls xs k e tb) || litArm w e tb

/-! The checks have the walk as a parameter `wk`: they run with `walkC`, and the model is about `walkY`. -/

section checks

variable (wk : Bool → WCtx → Nat → WalkT)

/-- `checkValAt` with the walk `wk`. -/
def checkValAtM (y : Bool) (decls : List ConstantInfo) (lenv : GlobalDeclarations) (S : List At) (a : At) : Bool :=
  match findConst decls a.1, bodyOf? lenv (toKername a.1) with
  | some (.defnInfo d), some b =>
    a.2.length == d.levelParams.length && wk y ⟨decls, lenv, S, d.levelParams, a.2, none⟩ travFuel .nil .nil 0 d.value b
  | _, _ => false

/-- `checkMem` with the walk `wk`. -/
def checkMemM (y : Bool) (w : WCtx) (v₀ : Lean.Expr) (all : List Name) (vs : List Level) (sw : SelfW) (m : SelfM) (ra : Nat)
    (tb₀ : LBTerm) : Bool :=
  match findConst w.decls m.f, findConst w.decls m.thm with
  | some (.defnInfo d), some (.thmInfo h) =>
    d.levelParams = w.lps && h.levelParams = w.lps && ra < m.k && m.j < m.k && samePis (m.k + m.n) d.type h.type &&
      match openPis m.k 0 .nil h.type, stripLams m.k tb₀ with
      | some (ls, t), some tb => match eqnAt w.lps m.f m.k m.n m.n t with
        | some rhs =>
          w.isData ls (selfApp m.f w.lps m.k) && recArgOK w.decls ls all vs m.j &&
          (let goal := (constsOf rhs .nil).filter (fun c => (sw.mem? c).isNone && !notConst w.decls c && !w.skipB c)
           let old := olderThan w.decls goal (2 ^ 10) (constsOf v₀ .nil) .nil
           constsB (fun c => (sw.mem? c).isSome || notConst w.decls c || w.skipB c || old.contains c) rhs) &&
          wk y w travFuel ls (selfScope sw.length m) m.k rhs tb
        | none => false
      | _, _ => false
  | _, _ => false

/-- `checkRecAt` with the walk `wk`. -/
def checkRecAtM (y : Bool) (decls : List ConstantInfo) (lenv : GlobalDeclarations) (S : List At) (sw : SelfW) (a : At) : Bool :=
  match findConst decls a.1, bodyOf? lenv (toKername a.1), recBlk decls sw with
  | some (.defnInfo d), some (.fix ds i), some (all, vs) =>
    a.2.length == d.levelParams.length && (match sw[i]? with | some m => m.f = a.1 | none => false) &&
      wfOK decls d.levelParams sw && checkMems (checkMemM wk y ⟨decls, lenv, S, d.levelParams, a.2, some sw⟩ d.value all vs sw) sw ds
  | _, _, _ => false

/-- The check of a constant with a body. -/
def checkAtM (y : Bool) (decls : List ConstantInfo) (lenv : GlobalDeclarations) (S : List At) (sws : List SelfW)
    (a : At) : Bool :=
  match bodyOf? lenv (toKername a.1) with
  | some (.fix _ _) =>
    (sws.any fun sw => (sw.mem? a.1).isSome && checkRecAtM wk y decls lenv S sw a) || checkValAtM wk y decls lenv S a
  | _ => checkValAtM wk y decls lenv S a

end checks

/-- The operations that the program declares without a body, as kept constants. -/
def opsAt (lenv : GlobalDeclarations) : List At :=
  natOps.filterMap fun op => match lookupConst lenv (toKername op.name) with
    | some ⟨none⟩ => some (op.name, .nil)
    | _ => none

/-- The refusal of the constant `c`. For a function with a relation it says what a recursive call needs. -/
def refusalOf (sws : List SelfW) (c : Name) : String :=
  if sws.any fun sw => sw.any fun m => m.f == c && m.wf.isSome then
    s!"constant {c}: it is defined by well-founded recursion, and a recursive call needs a proof that it is smaller from what is in scope at the call. If the \
      proof needs that an element is a member of a list, then the function has to go over `l.attach`"
  else s!"constant {c}"

/-- The first check that refuses, for the constants of `S₀` and the operations, and the main term. `yg`: the constants that
are younger than `Nat.add`. -/
def checkProgM (wk : Bool → WCtx → Nat → WalkT) (yg : Name → Bool) (decls : List ConstantInfo) (lenv : GlobalDeclarations) (S₀ : List At)
    (sws : List SelfW) (e : Lean.Expr) (tb : LBTerm) : Except String Unit :=
  let S := S₀ ++ opsAt lenv
  match S₀.find? fun a => !checkAtM wk (yg a.1) decls lenv S sws a with
  | some a => .error (refusalOf sws a.1)
  | none => if wk true ⟨decls, lenv, S, .nil, .nil, none⟩ travFuel .nil .nil 0 e tb then .ok () else .error "main term"

/-- The constants that are younger than `Nat.add` in the list `P`, which has the newest declaration first. -/
def youngIn (P : List ConstantInfo) (c : Name) : Bool := (P.takeWhile fun ci => ci.name != ``Nat.add).any (·.name == c)

/-- **The check of the output of the command against the program `P`**: the emitted program and its decoding. -/
def acceptProgM (yg : Name → Bool) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except String ((GlobalDeclarations × LBTerm) × GlobalDeclarations × LBTerm) :=
  match runM view cfg e with
  | none => .error "the front refuses"
  | some (decls, lenv, tb) => match decEnv (natTest? lenv) lenv, decC (natTest? lenv) tb with
    | some lu, some ub =>
      let eqs := eqnsOf view cfg decls lu
      let ds := declsIn P (decls ++ eqs.1)
      let bodied := fun S : List At => S.filter fun a => (bodyOf? lu (toKername a.1)).isSome
      match checkProgM walkC yg ds lu (bodied (findS ds lu eqs.2 e ub.1)) eqs.2 e ub.1 with
      | .ok () => .ok ((lenv, tb), lu, ub.1)
      | .error m => match checkProgM walkC yg ds lu (bodied (srcS' ds e)) eqs.2 e ub.1 with
        | .ok () => .ok ((lenv, tb), lu, ub.1)
        | .error _ => .error m
    | _, _ => .error "decoding"

end NaturalModel.E4.Gen.Mach
