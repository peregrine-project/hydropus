import Hydropus.Correct
import Middle.FrontProg.Closed.InstData
import Middle.FrontProg.EnvLit.Gen
import Middle.Inline.Hyd.TySplit

/-!
# The checks of a program in Lean's kernel, in steps

The caches of a kernel evaluation live until its theorem is added. So `hydropus_theorem` cuts the check of a program (`prepCheckD`) into theorems, by
`Middle/Inline/Hyd/PrepSplit.lean`:

* `addItem`: for each declaration of the program its data, its translation, the typed environment after it, and the theorem `EnvAt` for this
  environment. The translation is computed by compiled code and printed (`Gen.exprE`); the kernel computes it again and compares.
* `declMode`: a declaration is typed by the checker `SlowG.recG`, whose repeated calls the kernel shares, or by the check of the driver, which has
  rules for large literals.
* `typedInSteps`: a value with more than `splitMin` nodes is typed along the term, with a theorem for each conversion
  (`Middle/Inline/Hyd/TySplit.lean`).
* A literal above `litMax` is not printed or compared as a numeral: the data are then what the check gives (`EnvAt.axiomL`, …).
* `addSlots`: the theorems `SlotsAt` for the compiled bodies of recursive functions.
* `applyArgs`: a theorem whose premises `b = true` become theorems of their own, for the checks on the last environment.

Nothing here is trusted: a wrong term is refused by the kernel, and the refusal is an error of the command (`addChecked`). `set_option trace.hydropus.steps true` shows the time of each theorem.
-/

open Lean Meta Erasure EraseProof EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.MachineEnv EraseProof.MachineEnv.Lazy
open EraseProof.MachineEnv.Lit (bigLits litSmall)
open Metalean (Sigs Sig Env Entry EnvWF ConstKind)
open Middle.FrontProg.Closed Middle.FrontProg.EnvLit Middle.Inline.Hyd.Prep

initialize registerTraceClass `hydropus.steps

namespace Hydropus.Steps

/-! ## Terms -/

/-- Universe lists: `0` and `1`. -/
def us0 : List Level := List.cons 0 List.nil
def us1 : List Level := List.cons 1 List.nil
def us00 : List Level := List.cons 0 us0

/-- A number as a literal of the kernel. -/
def natE (n : Nat) : Lean.Expr := mkRawNatLit n

/-- The proof of `b = true` by evaluation. The kernel compares `b = b` with `b = true`, so it computes the normal form of `b` at once, with a
cache; from `true = true` it would unfold `b` by the step. -/
def evalTrue (b : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Eq.refl us1) (mkConst ``Bool) b

export Middle.Inline.Hyd (kernelNow addChecked)

/-- A definition that the kernel unfolds, without compiled code. -/
def addData (name : Name) (type value : Lean.Expr) : CoreM Lean.Expr := withCurrHeartbeats do
  addChecked name <| .defnDecl { name, levelParams := List.nil, type, value, hints := .abbrev, safety := .safe }
  return mkConst name

/-- Adds a theorem. The proof goes to the kernel as a term: the elaborator would unfold the data when it compares the statements. Each step has the
limit `maxHeartbeats` of one declaration, as if it stood in the file by itself. -/
def addTheorem (name : Name) (type value : Lean.Expr) : CoreM Lean.Expr := withCurrHeartbeats do
  let t ← IO.monoMsNow
  addChecked name <| .thmDecl { name, levelParams := List.nil, type, value }
  trace[hydropus.steps] "{name}: {(← IO.monoMsNow) - t} ms"
  return mkConst name

/-- **The constant `c` at arguments that are given by their names**, with its type. A premise `b = true` that is not given is proved by evaluation:
inside the term, or as the theorem `base ++ n` for a premise with the name `n`. -/
def applyArgsT (c : Name) (args : List (Name × Lean.Expr)) (base : Option Name := none) : CoreM (Lean.Expr × Lean.Expr) := do
  let mut ty := (← getConstInfo c).type
  let mut vals : Array Lean.Expr := #[]
  repeat
    let .forallE n dom body _ := ty | break
    let v ← match args.lookup n with
      | some e => pure e
      | none => match dom.getAppFnArgs, base with
        | (``Eq, #[_, b, _]), none => pure (evalTrue b)
        | (``Eq, #[_, b, _]), some base => addTheorem (base ++ n) dom (evalTrue b)
        | _, _ => throwError "{c}: no argument {n}"
    vals := vals.push v
    ty := body.instantiate1 v
  return (mkAppN (mkConst c) vals, ty)

/-- The term of `applyArgsT`. -/
def applyArgs (c : Name) (args : List (Name × Lean.Expr)) (base : Option Name := none) : CoreM Lean.Expr :=
  return (← applyArgsT c args base).1

/-- The theorem `base` with the proof `c` at the arguments, and a theorem for each evaluation. -/
def addApply (base c : Name) (args : List (Name × Lean.Expr)) : CoreM Lean.Expr := do
  let (v, ty) ← applyArgsT c args (some base)
  addTheorem base ty v

/-- The first fuel at which the step succeeds, with its result, or the last error. -/
def firstFuel {α : Type} (x : Nat → Except String α) : List Nat → Except String (Nat × α)
  | [] => .error "no fuel"
  | f :: fs => match x f with
    | .ok a => .ok (f, a)
    | .error e => if fs.isEmpty then .error e else firstFuel x fs

/-! ## The declarations in compiled code -/

/-- A declaration of a program, or an inductive type with its constructors and its recursor. -/
inductive Item where
  | decl (ci : ConstantInfo)
  | block (d : BlockData)

/-- The items of a program, newest first. -/
def itemsOf : (fuel : Nat) → List ConstantInfo → List Item
  | _, [] => List.nil
  | 0, _ :: _ => List.nil
  | n + 1, .recInfo rv :: rest => match (splitCtors rest).1 with
    | (cvs, .inductInfo iv :: P) => .block ⟨iv, cvs, rv⟩ :: itemsOf n P
    | (_, P) => itemsOf n P
  | n + 1, ci :: P => .decl ci :: itemsOf n P

/-- A program with its environment. -/
abbrev Built : Type := (P : List ConstantInfo) × GEnv P

/-- One declaration at the fuel `f`, as in `buildC`. -/
def stepDecl (new : Name → Option Lean.Expr) (b : Built) (ci : ConstantInfo) (f : Nat) : Except String Built :=
  match ci with
  | .defnInfo v => if (new v.name).isSome then (stepDefC (valOf new) b.2 (.new opsPar b.2.hwf) v f).map fun g => ⟨_, g.1⟩
    else (stepDeclD b.2 (.defnInfo v) f).map fun g => ⟨_, g⟩
  | ci => (stepDeclD b.2 ci f).map fun g => ⟨_, g⟩

/-- One item, with the fuel at which it is accepted. -/
def stepItem (new : Name → Option Lean.Expr) (fs : List Nat) (b : Built) : Item → Except String (Nat × Built)
  | .decl ci => firstFuel (stepDecl new b ci) fs
  | .block d =>
    let ks := fs.map (SlowW.wOff + ·)
    if hN : d.iv.name = ``Nat ∧ d.cvs.length = 2 then firstFuel (fun k => (stepNat k b.2 d hN.2).map fun g => (⟨_, g⟩ : Built)) ks
    else firstFuel (fun k => (stepBlock k b.2 d).map fun g => (⟨_, g⟩ : Built)) ks

/-- Up to this literal the checker `SlowG.recG` is tried, which reads a literal as a unary numeral. -/
def litUnary : Nat := 64

/-- **The parameter of the kernel's check of a type and a value**, with the translated value: `f` for the check of the data with `SlowG.recG`, or
`wOff + f` for the driver's check. The checker with bounded work goes first, since the one without a bound may not end; it is not tried where a
literal is large, since it reads literals as unary numerals. -/
def declMode (b : Built) (lps : List Name) (ty e : Lean.Expr) (f : Nat) : Nat × Option (Metalean.Expr b.2.ζ lps.length 0) :=
  match declAt b.2.henv b.2.hwf f lps ty e with
  | some ⟨(t, v, _), _⟩ =>
    let good (R : ProgModel.SlowF.Rec b.2.E lps.length) (f : Nat) := declG (B := b.2.B) R b.2.hwf f (fun _ => true) ty e t v
    let fs := if (bigLits litUnary e (bigLits litUnary ty List.nil)).isEmpty then List.cons f (driverFuels.filter (f < ·)) else List.nil
    match fs.find? fun f => good (ProgModel.SlowW.recSel (ProgModel.SlowW.wOff + f)) f && good (ProgModel.SlowG.recG f) f with
    | some f => (f, some v)
    | none => (ProgModel.SlowW.wOff + f, none)
  | none => (ProgModel.SlowW.wOff + f, none)

/-- The same for a type. -/
def tyMode (b : Built) (lps : List Name) (ty : Lean.Expr) (f : Nat) : Nat :=
  match tyAt b.2.henv b.2.hwf f lps ty with
  | some ⟨(t, _), _⟩ =>
    let good (R : ProgModel.SlowF.Rec b.2.E lps.length) := tyG (B := b.2.B) R b.2.hwf f ty t
    if (bigLits litUnary ty List.nil).isEmpty && good (ProgModel.SlowW.recSel (ProgModel.SlowW.wOff + f)) && good (ProgModel.SlowG.recG f) then f
    else ProgModel.SlowW.wOff + f
  | none => ProgModel.SlowW.wOff + f

/-- The same for an inductive type, which is accepted at `k = wOff + f`. -/
def blockMode (b : Built) (d : BlockData) (k : Nat) : Nat :=
  let f := k - ProgModel.SlowW.wOff
  if (if hN : d.iv.name = ``Nat ∧ d.cvs.length = 2 then (stepNat f b.2 d hN.2).toBool else (stepBlock f b.2 d).toBool) then f else k

/-- The newest entry of an environment. -/
inductive Newest where
  | type {ζ : Sigs} {l : Nat} (kind : ConstKind) (t : Metalean.Expr ζ l 0)
  | value {ζ : Sigs} {l : Nat} (t e : Metalean.Expr ζ l 0)
  | block {ζ : Sigs} {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
  | none

/-- The entry as data. -/
def newestE {ζ : Sigs} : {σ : Sig} → Entry ζ σ → Newest
  | _, .axiom t => .type .axiom t
  | _, .opaque t => .type .opaque t
  | _, .def t e => .value t e
  | _, .inductive I => .block I
  | _, .quot _ => .none

/-- The newest entry of an environment. -/
def newest : {ζ : Sigs} → Env ζ → Newest
  | _, .nil => .none
  | _, .snoc _ en => newestE en

/-! ## Terms with literals

The translation of a number is the unary numeral `natLitM`. A large one is printed as `natLitM η k` and not by its constructors. -/

/-- The position of the block of `Nat`. -/
def natPos (b : Built) : Option Nat := match b.2.B ``Nat with
  | some (.ind η _) => some η.position
  | _ => none

/-- The number and the head of a numeral of the block at the position `p`. -/
partial def numeral? {ζ : Sigs} {l n : Nat} (p : Nat) (e : Metalean.Expr ζ l n) (k : Nat := 0) : Option Nat :=
  match e with
  | .ctor η _ c _ _ _ r =>
    if η.position != p then none
    else if c.val == 0 then some k
    else if h : 0 < _ then numeral? p (r ⟨0, h⟩) (k + 1) else none
  | _ => none

/-- `Gen.exprE` with the numerals above `litSmall` in the form `natLitM η k`. `p` is the position of `Nat`. -/
partial def exprL {ζ : Sigs} {l n : Nat} (p : Option Nat) (L : Nat) (e : Metalean.Expr ζ l n) : Gen.B := fun ty => do
  let #[ζE, lE, nE] ← Gen.tyArgs ty | throwError "expected the type of a term, got{indentExpr ty}"
  let mk (c : Name) (args : Array Gen.B) := Gen.mkCtor c Gen.lnil (#[Gen.lit ζE, Gen.lit lE, Gen.lit nE] ++ args).toList
  let fn {m : Nat} (f : Fin m → Metalean.Expr ζ l n) : Gen.B := Gen.mkFinFun m fun i ty => Gen.at? f i fun _ v => exprL p L v ty
  match e with
  | @Metalean.Expr.ctor _ _ _ _ η s c ls ps fds recFds =>
    if let some k := p.bind (numeral? · e) then
      if litSmall < k then return mkAppN (mkConst ``natLitM) #[ζE, lE, nE, ← Gen.headE η.position L, natE k]
    mk ``Metalean.Expr.ctor #[Gen.lit (← Gen.indOf η.position), Gen.lit (← Gen.headE η.position L), Gen.finB s.val, Gen.finB c.val, Gen.levelsE ls,
      fn ps, fn fds, fn recFds]
  | @Metalean.Expr.ind _ _ _ _ η s ls ps is =>
    mk ``Metalean.Expr.ind #[Gen.lit (← Gen.indOf η.position), Gen.lit (← Gen.headE η.position L), Gen.finB s.val, Gen.levelsE ls, fn ps, fn is]
  | @Metalean.Expr.recr _ _ _ ι η s ls l ps ms mins is maj =>
    mk ``Metalean.Expr.recr #[Gen.lit (← Gen.indOf η.position), Gen.lit (← Gen.headE η.position L), Gen.finB s.val, Gen.levelsE ls, Gen.levelE l,
      fn ps, fn ms, Gen.mkFinFun ι.nsorts fun i ty => Gen.at? mins i fun t g => Gen.mkFinFun (ι.nctors t) (fun j ty => Gen.at? g j fun _ v => exprL p L v ty) ty,
      fn is, exprL p L maj]
  | .app a b => mk ``Metalean.Expr.app #[exprL p L a, exprL p L b]
  | .lam a b => mk ``Metalean.Expr.lam #[exprL p L a, exprL p L b]
  | .forallE a b => mk ``Metalean.Expr.forallE #[exprL p L a, exprL p L b]
  | .letE a b c => mk ``Metalean.Expr.letE #[exprL p L a, exprL p L b, exprL p L c]
  | e => Gen.exprE L e ty

/-- `exprL` as a step with the limit of one declaration. -/
def printE {ζ : Sigs} {l n : Nat} (p : Option Nat) (L : Nat) (e : Metalean.Expr ζ l n) (ty : Lean.Expr) : Gen.M Lean.Expr :=
  withCurrHeartbeats (exprL p L e ty)

/-! ## The declarations in the kernel -/

/-- What the kernel has for the older declarations: constants for the list of the declarations, the signature, the environment, the name table and
the theorem `EnvAt`. -/
structure At where
  P : Lean.Expr
  ζ : Lean.Expr
  E : Lean.Expr
  B : Lean.Expr
  thm : Lean.Expr

/-- The lists of declarations. -/
def declsTy : Lean.Expr := toTypeExpr (List ConstantInfo)

/-- A list of declarations. -/
def declsE (l : List Lean.Expr) : Lean.Expr :=
  l.foldr (fun a l => mkApp3 (mkConst ``List.cons us0) (mkConst ``ConstantInfo) a l) (mkApp (mkConst ``List.nil us0) (mkConst ``ConstantInfo))

/-- No declaration. `F` are the new values. -/
def At.nil (F : Lean.Expr) : At where
  P := declsE List.nil
  ζ := mkConst ``Sigs.nil
  E := mkConst ``Env.nil
  B := .lam `n (mkConst ``Name) (mkApp (mkConst ``Option.none us0) (mkApp (mkConst ``MBinding) (mkConst ``Sigs.nil))) .default
  thm := mkApp (mkConst ``EnvAt.nil) F

/-- The arguments of the theorems about the environment. -/
def At.args (t : At) : List (Name × Lean.Expr) := [(`P, t.P), (`ζ, t.ζ), (`E, t.E), (`B, t.B)]

/-- The program that is added: its name, the new values, and these as terms. -/
structure Ctx where
  name : Name
  new : Name → Option Lean.Expr
  newE : Lean.Expr

/-- The new values as a function on definitions. -/
def Ctx.F (c : Ctx) : Lean.Expr := mkApp (mkConst ``valOf) c.newE

/-- The environment after one item: `σ` and `en` are its signature and its entry, `ι` the signature of a block, `B` the name table and `P` the
declarations after it, `thm` the theorem of the item and `extra` its data. -/
def addAt (c : Ctx) (base : Name) (t : At) (f : Nat) (σ en B P : Lean.Expr) (ι : Option Lean.Expr) (thm : Name)
    (extra : List (Name × Lean.Expr)) : Gen.M At := do
  let ζ' ← addData (base ++ `sigs) (mkConst ``Sigs) (mkApp2 (mkConst ``Sigs.snoc) t.ζ σ)
  let E' ← addData (base ++ `env) (mkApp (mkConst ``Env) ζ') (mkApp4 (mkConst ``Env.snoc) t.ζ σ t.E en)
  let B' ← addData (base ++ `table) (mkApp (mkConst ``Binds) ζ') B
  let P' ← addData (base ++ `decls) declsTy P
  let pf ← applyArgs thm (extra ++ t.args ++ [(`F, c.F), (`new, c.newE), (`h, t.thm), (`f, natE f), (`k, natE f)])
  let thm ← addTheorem (base ++ `checked) (mkAppN (mkConst ``EnvAt) #[c.F, P', ζ', E', B']) pf
  modify fun s => { s with pre := s.pre.push ζ', sig := s.sig.push σ, ind := s.ind.push ι }
  return { P := P', ζ := ζ', E := E', B := B', thm }

/-! ### The typing of a large value

`Middle/Inline/Hyd/TySplit.lean`: a theorem for each conversion. -/

/-- The number of nodes of a term. -/
partial def nodes {ζ : Sigs} {l n : Nat} (e : Metalean.Expr ζ l n) : Nat :=
  let sum {m : Nat} (f : Fin m → Metalean.Expr ζ l n) : Nat := (List.ofFn fun i => nodes (f i)).foldl (· + ·) 0
  match e with
  | .ind _ _ _ ps is => 1 + sum ps + sum is
  | .ctor _ _ _ _ ps fds rs => 1 + sum ps + sum fds + sum rs
  | .recr _ _ _ _ ps ms mins is maj => 1 + sum ps + sum ms + ((List.ofFn fun i => sum (mins i)).foldl (· + ·) 0) + sum is + nodes maj
  | .app a b => 1 + nodes a + nodes b
  | .lam a b => 1 + nodes a + nodes b
  | .forallE a b => 1 + nodes a + nodes b
  | .letE a b c => 1 + nodes a + nodes b + nodes c
  | _ => 1

/-- The kernel compares no numeral of a literal above this one. -/
def litMax : Nat := 1000

/-- A value with this number of nodes is typed in steps, at the fuel `f`. A value that needs more than the first fuel of the driver has hard
conversions, so it is cut earlier and into smaller parts. -/
def splitMin (f : Nat) : Nat := if driverFuels.headD 0 < f then 100 else 350

/-- A part of it with fewer nodes is typed in one evaluation. -/
def leafMax (f : Nat) : Nat := if driverFuels.headD 0 < f then 50 else 150

/-- What the steps of one value have in common: `E` is the environment of the length `L`, `f` the fuel, `p` the position of `Nat`, and `args` has the
terms of `ζ`, `E`, `hE`, `l` and `f`. -/
structure TyCtx {ζ : Sigs} (E : Env ζ) where
  hwf : EnvWF E
  L : Nat
  f : Nat
  p : Option Nat
  base : Name
  ζE : Lean.Expr
  lE : Lean.Expr
  args : List (Name × Lean.Expr)
  count : IO.Ref Nat

/-- The name of the next step. -/
def TyCtx.next {ζ : Sigs} {E : Env ζ} (c : TyCtx E) : BaseIO Name := do
  let i ← c.count.modifyGet fun i => (i + 1, i + 1)
  return c.base ++ Name.mkSimple s!"t{i}"

/-- **The type of `e` in `Γ`**, as a term, with its theorem. `GE`, `hGE` and `eE` are the terms of `Γ`, of the proof that it is a context, and of `e`. -/
partial def inferTy {ζ : Sigs} {E : Env ζ} (c : TyCtx E) {l n : Nat} (Γ : Metalean.Ctx ζ l 0 n) (hG : OkAt E Γ) (GE hGE : Lean.Expr)
    (e : Metalean.Expr ζ l n) (eE : Lean.Expr) : Gen.M (Lean.Expr × Lean.Expr) := do
  let R : ProgModel.SlowF.Rec E l := ProgModel.SlowG.recG c.f
  let args := c.args ++ [(`n, natE n), (`Γ, GE), (`hG, hGE)]
  let name ← c.next
  let small (x : Metalean.Expr ζ l n) : Bool := nodes x < leafMax c.f
  let part (i : Nat) : Lean.Expr := eE.getAppArgs[i]!
  -- the type is printed where it is not made of other types
  let type : Gen.M Lean.Expr := do
    match R.infer c.hwf hG e with
    | .ok ⟨T, _⟩ => printE c.p c.L T (mkApp3 (mkConst ``Metalean.Expr) c.ζE c.lE (natE n))
    | .error _ => throwError "{name}: no type"
  match small e, e with
  | false, .app a b =>
    let (F, ha) ← inferTy c Γ hG GE hGE a (part 3)
    let T ← type
    let args := args ++ [(`e, part 3), (`a, part 4), (`F, F), (`T, T), (`he, ha)]
    if small b then return (T, ← addApply name ``ty_appS args)
    let (A, hb) ← inferTy c Γ hG GE hGE b (part 4)
    return (T, ← addApply name ``ty_app (args ++ [(`A, A), (`ha, hb)]))
  | false, .lam A b =>
    match R.checkIsType c.hwf hG A with
    | .ok ⟨u, h⟩ =>
      let args := args ++ [(`A, part 3)]
      let hA ← addApply (name ++ `dom) ``typ_of args
      let GE' := mkAppN (mkConst ``ctxSnoc) #[c.ζE, c.lE, natE n, GE, part 3]
      let hGE' ← applyArgs ``ok_snoc (args ++ [(`hA, hA)])
      let (B, hb) ← inferTy c (ctxSnoc Γ A) (ok_snoc hG ⟨u, h⟩) GE' hGE' b (part 4)
      return (mkAppN (mkConst ``Metalean.Expr.forallE) #[c.ζE, c.lE, natE n, part 3, B],
        ← addApply name ``ty_lam (args ++ [(`b, part 4), (`B, B), (`hA, hA), (`hbody, hb)]))
    | .error _ => throwError "{name}: the domain is no type"
  | _, _ =>
    let T ← type
    return (T, ← addApply name ``ty_infer (args ++ [(`e, eE), (`T, T)]))

/-- **The value `e` has the type `t`**, both closed, in steps: the premises `hE`, `hT` and `ht` of `EnvAt.defnOf` and `EnvAt.thmOf`. -/
def typedInSteps (c : Ctx) (base : Name) (t : At) (b : Built) {l : Nat} (f L : Nat) (e : Metalean.Expr b.2.ζ l 0) (tE eE : Lean.Expr) :
    Gen.M (List (Name × Lean.Expr)) := do
  let hE := mkAppN (mkConst ``Middle.Inline.Hyd.Prep.EnvAt.wf) #[c.F, t.P, t.ζ, t.E, t.B, t.thm]
  let args := [(`ζ, t.ζ), (`E, t.E), (`hE, hE), (`l, natE l), (`f, natE f)]
  let G := mkApp2 (mkConst ``ctxNil) t.ζ (natE l)
  let hG ← applyArgs ``ok_nil args
  let s : TyCtx b.2.E := { hwf := b.2.hwf, L, f, p := natPos b, base, ζE := t.ζ, lE := natE l, args, count := ← IO.mkRef 0 }
  let (A, he) ← inferTy s (ctxNil b.2.ζ l) ok_nil G hG e eE
  let args := args ++ [(`n, natE 0), (`Γ, G), (`hG, hG)]
  let hT ← addApply (base ++ `typed) ``typ_of (args ++ [(`A, tE)])
  let ht ← addApply (base ++ `conv) ``ty_conv (args ++ [(`e, eE), (`A, A), (`T, tE), (`he, he), (`hT, hT)])
  return [(`hE, hE), (`hT, hT), (`ht, ht)]

/-- **One item**: `b₀` and `b` are the environments before and after it, `f` its fuel. Gives also the terms of its declarations. -/
def addItem (c : Ctx) (base : Name) (it : Item) (f : Nat) (b₀ b : Built) (t : At) : Gen.M (At × List (Name × Lean.Expr)) := do
  let n := (← get).sig.size
  let p := natPos b₀
  match it, newest b.2.E with
  | .decl ci, en =>
    let nl := ci.levelParams.length
    let add (type mk : Name) (v : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
      let v ← addData (base ++ `decl) (mkConst type) v
      return (v, mkApp (mkConst mk) v)
    let (v, ciE) ← match ci with
      | .axiomInfo v => add ``AxiomVal ``ConstantInfo.axiomInfo (toExpr v)
      | .defnInfo v => add ``DefinitionVal ``ConstantInfo.defnInfo (toExpr v)
      | .thmInfo v => add ``TheoremVal ``ConstantInfo.thmInfo (toExpr v)
      | .opaqueInfo v => add ``OpaqueVal ``ConstantInfo.opaqueInfo (toExpr v)
      | _ => throwError "{ci.name}: outside a block"
    let ty := mkApp3 (mkConst ``Metalean.Expr) t.ζ (natE nl) (natE 0)
    let P := mkApp3 (mkConst ``List.cons us0) (mkConst ``ConstantInfo) ciE t.P
    let name := mkApp (mkConst ``ConstantInfo.name) ciE
    let after (f : Nat) (kind : ConstKind) (en : Lean.Expr) (thm : Name) (extra : List (Name × Lean.Expr)) : Gen.M At :=
      addAt c base t f (mkApp2 (mkConst ``Sig.const) (Gen.constKindE kind) (natE nl)) en
        (mkAppN (mkConst ``setC) #[t.ζ, t.B, name, Gen.constKindE kind, natE nl]) P none thm (List.cons (`v, v) extra)
    -- with a literal above `litMax` the data are what the check gives
    let new := (c.new ci.name).toArray.toList
    let vals := (ci.value? (allowOpaque := true)).toArray.toList ++ new
    let large := ([ci.type] ++ vals).any fun e => !(bigLits litMax e List.nil).isEmpty
    let computed (fn : Name) : MetaM Lean.Expr := do
      let own (s : Name) := mkAppN (mkConst s) #[c.F, t.P, t.ζ, t.E, t.B, t.thm]
      applyArgs fn (t.args ++ [(`h, own ``Middle.Inline.Hyd.Prep.EnvAt.env), (`hE, own ``Middle.Inline.Hyd.Prep.EnvAt.wf), (`f, natE f),
        (`lps, toExpr ci.levelParams), (`ty, toExpr ci.type)] ++ ([`e, `e'].zip (vals.map toExpr)))
    let first (x : Lean.Expr) := mkApp3 (mkConst ``Prod.fst us00) ty ty x
    let second (x : Lean.Expr) := mkApp3 (mkConst ``Prod.snd us00) ty ty x
    let r ← if large then
        match ci with
        | .axiomInfo _ =>
          let x ← addData (base ++ `typ) ty (← computed ``tyLit)
          after f .axiom (mkApp3 (mkConst ``Entry.axiom) t.ζ (natE nl) x) ``EnvAt.axiomL List.nil
        | .thmInfo _ =>
          let x ← addData (base ++ `typ) ty (first (← computed ``declLit))
          after f .opaque (mkApp3 (mkConst ``Entry.opaque) t.ζ (natE nl) x) ``EnvAt.thmL List.nil
        | .defnInfo _ =>
          let x ← computed (if new.isEmpty then ``declLit else ``convLit)
          after f .def (mkApp4 (mkConst ``Entry.def) t.ζ (natE nl) (← addData (base ++ `typ) ty (first x)) (← addData (base ++ `value) ty (second x)))
            (if new.isEmpty then ``EnvAt.defnL else ``EnvAt.defnNewL) List.nil
        | _ => throwError "{ci.name}: a literal above {litMax}"
      else match en with
      | .type kind x =>
        let x ← addData (base ++ `typ) ty (← printE p n x ty)
        let entry (c : Name) := mkApp3 (mkConst c) t.ζ (natE nl) x
        match ci with
        | .axiomInfo _ => after (tyMode b₀ ci.levelParams ci.type f) kind (entry ``Entry.axiom) ``EnvAt.axiom (List.cons (`t, x) List.nil)
        | .thmInfo v =>
          let (f, o) := declMode b₀ v.levelParams v.type v.value f
          match o with
          | some e =>
            let v ← printE p n e ty
            let eE ← addData (base ++ `proof) ty v
            if nodes e < splitMin f then after f kind (entry ``Entry.opaque) ``EnvAt.thm (List.cons (`t, x) (List.cons (`e, eE) List.nil))
            else after f kind (entry ``Entry.opaque) ``EnvAt.thmOf ([(`t, x), (`e, v)] ++ (← typedInSteps c base t b₀ f n e x v))
          -- the driver's check does not read the translated proof
          | none => after f kind (entry ``Entry.opaque) ``EnvAt.thm (List.cons (`t, x) (List.cons (`e, x) List.nil))
        | _ => after f kind (entry ``Entry.opaque) ``EnvAt.opaque (List.cons (`t, x) List.nil)
      | .value x e =>
        let x ← addData (base ++ `typ) ty (← printE p n x ty)
        let v ← printE p n e ty
        let eE ← addData (base ++ `value) ty v
        let after (f : Nat) (thm : Name) (extra : List (Name × Lean.Expr)) :=
          after f .def (mkApp4 (mkConst ``Entry.def) t.ζ (natE nl) x eE) thm ([(`t, x), (`e, eE)] ++ extra)
        if (c.new ci.name).isSome then after f ``EnvAt.defnNew List.nil else
          match declMode b₀ ci.levelParams ci.type ci.value! f with
          | (f, some e) =>
            if nodes e < splitMin f then after f ``EnvAt.defn List.nil
            else after f ``EnvAt.defnOf (← typedInSteps c base t b₀ f n e x v)
          | (f, none) => after f ``EnvAt.defn List.nil
      | .block _ | .none => throwError "{ci.name}: no entry of a constant"
    return (r, List.cons (ci.name, ciE) List.nil)
  | .block d, .block I =>
    let iv ← addData (base ++ `ind) (mkConst ``InductiveVal) (toExpr d.iv)
    let cvs ← d.cvs.zipIdx.mapM fun (cv, i) => addData (base ++ `ctor ++ Name.mkSimple s!"c{i}") (mkConst ``ConstructorVal) (toExpr cv)
    let rv ← addData (base ++ `recr) (mkConst ``RecursorVal) (toExpr d.rv)
    let cvT := mkConst ``ConstructorVal
    let cvsE := cvs.foldr (fun a l => mkApp3 (mkConst ``List.cons us0) cvT a l) (mkApp (mkConst ``List.nil us0) cvT)
    let dE ← addData (base ++ `block) (mkConst ``BlockData) (mkApp3 (mkConst ``BlockData.mk) iv cvsE rv)
    let decls := (d.iv.name, mkApp (mkConst ``ConstantInfo.inductInfo) iv) :: (d.rv.name, mkApp (mkConst ``ConstantInfo.recInfo) rv) ::
      (d.cvs.zip cvs).map fun (cv, e) => (cv.name, mkApp (mkConst ``ConstantInfo.ctorInfo) e)
    let P := mkApp2 (mkConst ``blockOn) dE t.P
    let after (ι I : Lean.Expr) (table thm : Name) (extra : List (Name × Lean.Expr)) : Gen.M At :=
      addAt c base t (blockMode b₀ d f) (mkApp (mkConst ``Sig.inductive) ι) (mkApp3 (mkConst ``Entry.inductive) t.ζ ι I) (mkApp3 (mkConst table) t.ζ t.B dE) P
        (some ι) thm (List.cons (`d, dE) extra)
    let r ← if d.iv.name = ``Nat ∧ d.cvs.length = 2 then
        after (mkConst ``natSig) (mkApp (mkConst ``natBlockM) t.ζ) ``natBinds ``EnvAt.nat List.nil
      else if d.iv.name = ``Eq then
        after (mkConst ``Metalean.Eq.sig) (mkApp (mkConst ``Metalean.Eq.block) t.ζ) ``eqBinds ``EnvAt.eq List.nil
      else do
        let ι ← addData (base ++ `sig) (mkConst ``Metalean.IndSig) (mkApp (mkConst ``sigOf) dE)
        let ty := mkApp2 (mkConst ``Metalean.Inductive) t.ζ ι
        let I ← addData (base ++ `typ) ty (← Gen.inductiveE n I ty)
        after ι I ``bindsOf ``EnvAt.block (List.cons (`I, I) List.nil)
    return (r, decls)
  | .block d, _ => throwError "{d.iv.name}: no entry of an inductive type"

/-- What the steps for the declarations give: the environment, its terms, the terms of the declarations by name, and the lists of declarations
after each item, oldest first. -/
structure Chain where
  built : Built
  last : At
  decls : Std.HashMap Name Lean.Expr
  lists : Array (List ConstantInfo × Lean.Expr)

/-- **The typed environment of the program `P`**, a theorem for each item. The steps are for programs without blocks of several functions or types. -/
def addChain (c : Ctx) (fs : List Nat) (P : List ConstantInfo) : MetaM Chain := do
  let mutual? : ConstantInfo → Bool
    | .defnInfo v => v.all != List.cons v.name List.nil
    | .inductInfo v => v.all.length != 1
    | _ => false
  if let some ci := P.find? mutual? then
    throwError "{ci.name} is in a block of several functions or types. `hydropus_theorem` does not cover these; `#hydropus validate` checks the premises of the theorem"
  let start := At.nil c.F
  let go : Gen.M Chain := do
    let mut r : Chain := { built := ⟨List.nil, ⟨_, _, _, .nil, .nil⟩⟩, last := start, decls := {}, lists := #[(List.nil, start.P)] }
    let mut i := 0
    for it in (itemsOf P.length P).reverse do
      match stepItem c.new fs r.built it with
      | .error e => throwError "The typed environment: {e}"
      | .ok (f, b) =>
        i := i + 1
        let (last, ds) ← withCurrHeartbeats <| addItem c (c.name ++ `env ++ Name.mkSimple s!"n{i}") it f r.built b r.last
        r := { built := b, last, decls := ds.foldl (fun m (n, e) => m.insert n e) r.decls, lists := r.lists.push (b.1, last.P) }
    return r
  go.run' { pre := #[start.ζ] }

/-! ## The compiled bodies -/

/-- **The bodies of recursive functions in the views `v` and `v'`**, which are the terms `view` and `view'`: a theorem for each declaration that has
a body, with the declarations without one before it. -/
def addSlots (c : Ctx) (fs : List Nat) (r : Chain) (args : List (Name × Lean.Expr)) (view view' : Lean.Expr) (v v' : EnvView)
    (cfg : ErasureConfig) : MetaM Lean.Expr := do
  let g := r.built.2
  let args := args ++ [(`view, view), (`view', view')]
  let mut thm ← applyArgs ``SlotsAt.nil args
  let mut last := 0
  let mut i := 0
  for (Q, QE) in r.lists do
    let n := Q.length - last
    if n == 0 then continue
    let some cfgE := args.lookup `cfg | throwError "no configuration"
    if Q.length == r.built.1.length || (Q.take n).any fun ci => (preDef? v cfg ci).isSome || (preDef? v' cfg ci).isSome then
      -- the parameter `f` of `declMode` if it is below `wOff` for each body, or the driver's check
      let f := (Q.take n).foldl (init := 0) fun m ci => match preDef? v cfg ci with
        | some a => max m (declMode r.built ci.levelParams ci.type a (fs.headD 0)).1
        | none => m
      let some f := (List.cons f (fs.map (ProgModel.SlowW.wOff + ·))).find? fun f => slotsB g.henv g.hwf f v v' cfg n Q | throwError "The compiled bodies of recursive functions are not typed"
      i := i + 1
      let pf ← applyArgs ``SlotsAt.run (args ++ [(`f, natE f), (`n, natE n), (`Q, QE), (`hQ, thm)])
      thm ← addTheorem (c.name ++ `slots ++ Name.mkSimple s!"n{i}")
        (mkAppN (mkConst ``SlotsAt) #[r.last.ζ, r.last.E, r.last.B, view, view', cfgE, QE]) pf
      last := Q.length
  return thm

end Hydropus.Steps
