import Middle.Known.Defs

/-!
# Uncurrying and fixpoint specialization on λpure

Pass B lifts a curried function `λ x. λ y. b` to a global `g x := pap g₂ [x]` and applies a
closure one argument at a time (`fvar y [a]`). This file extends the known-call translation of
`Middle.Known` with two kinds of knowledge about a variable `y` bound by `let y := v`:

* **Wrapper calls (uncurrying).** A *wrapper* is a global whose body is
  `let r := pap g₂ zs₂; return r` with every argument of `zs₂` a parameter (form W1). A call of a
  wrapper, `fap g zs`, or a saturating application of a known partial application of a wrapper,
  returns `pap g₂ zs₂[ps := zs]`; the translation records this entry, so that a later saturated
  application `fvar y args` becomes `fap g₂ (zs₂[ps := zs] ++ args)`: the multi-argument version of
  the curried chain is the lifted global `g₂` of the innermost λ, which pass B already produced.
  The wrapper `g` stays for unsaturated uses.
* **Fixpoint specialization (fixpoint lifting).** Pass B compiles `fix f. λ x. λ y. b` (closed
  block) to `g x := let F := pap g []; let r := pap g₂ [.., F, ..]; return r` (form W2): every call
  rebuilds the fixpoint closure `F` and the partial application of `g₂`. For such `g₂` (with the
  index `i` of `F` and the name `h` of the closure) the pass adds a global
  `g₂° := let p_i := pap h []; body(g₂)` with the parameters of `g₂` (`specName g₂`): the closure
  parameter is rebuilt from the known global, so the recursive calls inside become known calls
  (`fvar p_i [a]` is `fap h [a]`, a call of the wrapper `h`, and the next application is a
  saturated call of `g₂°`). An entry with specialization `(i, h)` stands for
  `pap g₂ (us.set i (pap h []))`; its saturated application becomes `fap g₂° (zs ++ args)` with
  the argument `i` erased.

For a fixpoint of three or more curried arguments the closure parameter of `g₂` is passed on by
`g₂`'s W1 body to the next λ of the chain: the table is closed under this step (`propOf`,
`closeCands`), and the saturated application of a specialized entry whose global is W1 records
the next specialized entry (`entryOf`), so that the whole chain becomes one call.

The arities and the wrappers are those of the source declarations; the specialized globals are
appended after the translated declarations, with fresh names (`validEntry`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Uncurry

open LcnfProof.Impure
open Middle.Known (argsMention)

/-- A known value: `y` holds `pap f vs`, where `vs` are the values of `zs` with, for `sp = some
(i, h)`, the value at index `i` replaced by `pap h []`. -/
structure KE where
  y : FVarId
  f : Name
  zs : Array (Arg .impure)
  sp : Option (Nat × Name)

abbrev KEnv := List KE

/-- The entries that do not mention `x`. -/
def kill (x : FVarId) (K : KEnv) : KEnv :=
  K.filter fun e => e.y != x && !argsMention x e.zs

def killAll : List FVarId → KEnv → KEnv
  | [], K => K
  | p :: ps, K => killAll ps (kill p K)

def lookupK (K : KEnv) (y : FVarId) : Option KE := K.find? (·.y == y)

/-! ## Wrappers -/

/-- A wrapper: parameters `ps`, the inner global `g₂` and its arguments `zs` (over the
parameters; for a specialization, index `i` erased), and the specialization. -/
structure Wrap where
  ps : List FVarId
  g₂ : Name
  zs : Array (Arg .impure)
  sp : Option (Nat × Name)

/-- The symbolic environment of a call: parameter `p` stands for its argument (the last binding
of `p` counts, as in `bindParams`). -/
def symFind (l : List (FVarId × Arg .impure)) (p : FVarId) : Option (Arg .impure) :=
  (l.find? (·.1 == p)).map (·.2)

/-- The argument of the call for an argument of the wrapper body. -/
def substArg (ps : List FVarId) (act : List (Arg .impure)) : Arg .impure → Arg .impure
  | .fvar p => (symFind (ps.zip act).reverse p).getD .erased
  | _ => .erased

/-- The specialization table: `(g₂, i, h)`. -/
abbrev STab := List (Name × Nat × Name)

/-- The name of the specialized global. -/
def specName (g : Name) : Name := .str g "_spec"

/-- The argument `i` is the variable `F`. -/
def isFAt (zs : Array (Arg .impure)) (i : Nat) (F : FVarId) : Bool :=
  match zs[i]? with
  | some (.fvar F') => F' == F
  | _ => false

/-- The recognition of a wrapper body (W1, or W2 when `(g₂, i, h)` is in the table). -/
def wrapOfBody (S : STab) (ps : List FVarId) : Code .impure → Option Wrap
  | .let d (.return r) =>
    match d.value with
    | .pap g₂ zs _ => if r == d.fvarId then some ⟨ps, g₂, zs, none⟩ else none
    | _ => none
  | .let d₁ (.let d (.return r)) =>
    match d₁.value, d.value with
    | .pap h hs _, .pap g₂ zs _ =>
      if hs.size == 0 && r == d.fvarId then
        match S.find? (·.1 == g₂) with
        | some (_, i, h') =>
          let zs' := zs.set! i .erased
          if h' == h && isFAt zs i d₁.fvarId && !argsMention d₁.fvarId zs' then
            some ⟨ps, g₂, zs', some (i, h)⟩
          else none
        | none => none
      else none
    | _, _ => none
  | _ => none

/-- The wrapper of a global of the source program. -/
def wrapOf (P : IProg) (S : STab) (g : Name) : Option Wrap :=
  match P.decl? g with
  | some d => match d.value with
    | .code b => wrapOfBody S (declParams d) b
    | _ => none
  | none => none

/-! ## The translation -/

/-- The index in `zs` of the parameter `i` of `ps` (the closure parameter of a specialized
global, passed on by a W1 body). -/
def propIdx (ps : List FVarId) (i : Nat) (zs : Array (Arg .impure)) : Option Nat :=
  match ps[i]? with
  | some p => zs.toList.findIdx? fun a => match a with
    | .fvar q => q == p
    | _ => false
  | none => none

/-- The known value bound by `let y := v`, if any. -/
def entryOf (P : IProg) (S : STab) (K : KEnv) : LetValue .impure →
    Option (Name × Array (Arg .impure) × Option (Nat × Name))
  | .pap f zs _ => some (f, zs, none)
  | .fap g zs _ =>
    match wrapOf P S g with
    | some w =>
      if zs.size == w.ps.length then some (w.g₂, w.zs.map (substArg w.ps zs.toList), w.sp)
      else none
    | none => none
  | .fvar x args =>
    match lookupK K x with
    | some ⟨_, f, zs, none⟩ =>
      if 0 < args.size && P.arity? f == some (zs.size + args.size) then
        match wrapOf P S f with
        | some w =>
          if (zs ++ args).size == w.ps.length then
            some (w.g₂, w.zs.map (substArg w.ps (zs ++ args).toList), w.sp)
          else none
        | none => none
      else none
    | some ⟨_, f, zs, some (i, h)⟩ =>
      if 0 < args.size && P.arity? f == some (zs.size + args.size) then
        match wrapOf P S f with
        | some ⟨ps, g₂, zs₂, none⟩ =>
          match propIdx ps i zs₂ with
          | some i' =>
            let zs₂' := zs₂.set! i' .erased
            if (zs ++ args).size == ps.length && !argsMention ((ps[i]?).getD ⟨.anonymous⟩) zs₂' &&
                S.find? (·.1 == g₂) == some (g₂, i', h) then
              some (g₂, zs₂'.map (substArg ps (zs ++ args).toList), some (i', h))
            else none
          | none => none
        | _ => none
      else none
    | none => none
  | _ => none

/-- The entries after `let x := v`. -/
def extendK (P : IProg) (S : STab) (K : KEnv) (x : FVarId) (v : LetValue .impure) : KEnv :=
  match entryOf P S K v with
  | some (f, zs, sp) => if argsMention x zs then kill x K else ⟨x, f, zs, sp⟩ :: kill x K
  | none => kill x K

/-- The global called for a saturated application of an entry. -/
def callee (f : Name) : Option (Nat × Name) → Name
  | none => f
  | some _ => specName f

/-- A `let` value: a saturated application of a known value becomes a call. -/
def trLV (P : IProg) (K : KEnv) : LetValue .impure → LetValue .impure
  | .fvar y args =>
    match lookupK K y with
    | some e =>
      if 0 < args.size && P.arity? e.f == some (e.zs.size + args.size) then
        .fap (callee e.f e.sp) (e.zs ++ args)
      else .fvar y args
    | none => .fvar y args
  | v => v

mutual
def trC (P : IProg) (S : STab) (K : KEnv) : Code .impure → Code .impure
  | .let d k => .let { d with value := trLV P K d.value } (trC P S (extendK P S K d.fvarId d.value) k)
  | .jp (.mk x n ps t v) k =>
    .jp (.mk x n ps t (trC P S (killAll (ps.toList.map (·.fvarId)) K) v)) (trC P S (kill x K) k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (trAs P S K alts))
  | .uset x i y k h => .uset x i y (trC P S (kill x K) k) h
  | .sset x i off y ty k h => .sset x i off y ty (trC P S (kill x K) k) h
  | c => c

def trAs (P : IProg) (S : STab) (K : KEnv) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨trAl P S K l⟩

def trAl (P : IProg) (S : STab) (K : KEnv) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => trA P S K a :: trAl P S K l

def trA (P : IProg) (S : STab) (K : KEnv) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (trC P S K c) h
  | .ctorAlt i c h => .ctorAlt i (trC P S K c) h
  | .default c => .default (trC P S K c)
end

def trDecl (P : IProg) (S : STab) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (trC P S [] b)
    | e => e }

/-- The body of the specialized global of `d` at index `i` with closure `pap h []`. -/
def specBody (d : Decl .impure) (i : Nat) (h : Name) (b : Code .impure) : Code .impure :=
  .let { fvarId := (d.params[i]?.map (·.fvarId)).getD ⟨.anonymous⟩, binderName := `x,
         type := LcnfProof.PassB.tobjTy, value := .pap h #[] } b

/-- The specialized global (untranslated body). -/
def specDecl0 (d : Decl .impure) (i : Nat) (h : Name) : Decl .impure :=
  { d with name := specName d.name, value := match d.value with
    | .code b => .code (specBody d i h b)
    | e => e }

/-- The candidates for specialization: the W2 bodies `let F := pap h []; let r := pap g₂ zs;
return r` with `zs[i] = F`. -/
def candOf (d : Decl .impure) : Option (Name × Nat × Name) :=
  match d.value with
  | .code (.let d₁ (.let d₂ (.return _))) =>
    match d₁.value, d₂.value with
    | .pap h hs _, .pap g₂ zs _ =>
      if hs.size == 0 then
        match zs.toList.findIdx? (fun a => match a with | .fvar F => F == d₁.fvarId | _ => false) with
        | some i => some (g₂, i, h)
        | none => none
      else none
    | _, _ => none
  | _ => none

/-- The conditions of a table entry: `g₂` has code, its parameter `i` exists and is not bound
again by a later parameter, the name `specName g₂` is fresh, `h` has a positive arity. -/
def validEntry (P : IProg) : Name × Nat × Name → Bool
  | (g₂, i, h) =>
    match P.decl? g₂ with
    | some d =>
      (d.value matches .code _) && decide (i < d.params.size) &&
      !((declParams d).drop (i + 1)).contains ((declParams d)[i]?.getD ⟨.anonymous⟩) &&
      (P.decl? (specName g₂)).isNone &&
      (match P.arity? h with | some a => decide (0 < a) | none => false) &&
      d.name == g₂
    | none => false

/-- A candidate passed on through a W1 body: `g` with `(i, h)` and body
`let r := pap g' zs; return r` with `zs[i'] = p_i` gives `(g', i', h)` (a fixpoint of three or
more curried arguments: the closure parameter goes on to the next λ of the chain). -/
def propOf (P : IProg) : Name × Nat × Name → Option (Name × Nat × Name)
  | (g, i, h) =>
    match P.decl? g with
    | some d =>
      match d.value with
      | .code (.let d₁ (.return _)) =>
        match d₁.value with
        | .pap g' zs _ => (propIdx (declParams d) i zs).map fun i' => (g', i', h)
        | _ => none
      | _ => none
    | none => none

/-- The candidates closed under `propOf` (at most `n` rounds). -/
def closeCands (P : IProg) : Nat → List (Name × Nat × Name) → List (Name × Nat × Name)
  | 0, l => l
  | n + 1, l =>
    let new := (l.filterMap (propOf P)).filter fun e => !l.contains e
    if new.isEmpty then l else closeCands P n (l ++ new)

/-- The specialization table of a program (with `spec`), else empty. -/
def stabOf (spec : Bool) (ds : Array (Decl .impure)) : STab :=
  if spec then
    let P := LcnfProof.PassB.progOfDecls ds
    (closeCands P ds.size (ds.toList.filterMap candOf)).filter (validEntry P)
  else []

/-- The specialized globals of the table. -/
def specDecls (P : IProg) (S : STab) : List (Decl .impure) :=
  S.filterMap fun (g₂, i, h) => (P.decl? g₂).map fun d => specDecl0 d i h

/-- **The pass**: the translated declarations, then the specialized globals, translated. -/
def uncurryDs (spec : Bool) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let P := LcnfProof.PassB.progOfDecls ds
  let S := stabOf spec ds
  ds.map (trDecl P S) ++ ((specDecls P S).map (trDecl P S)).toArray

end Middle.Uncurry
