import Lean.Compiler.LCNF.Basic

/-!
# Values and results of the LCNF semantics

Lean has no reference semantics for its compiler IR, LCNF. The semantics of this development are
functional big-step semantics (Owens, Myreen, Kumar and Tan, ESOP 2016): interpreters with a clock.
LCNF passes variables, not terms, as arguments, so values cannot be substituted into code; the
semantics are environment-based, and local functions and join points evaluate to closures.

This file gives the definitions that they share.

* `Val`: the values of the pure phases (base and mono).
* `Env`: environments, which map variables to values; `bindParams` binds parameters.
* `Res`: the result of a run, a value, `stuck` or `timeout`, with its monad.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof

/-- Values of pure LCNF. -/
inductive Val where
  /-- An erased value: a type, a proof, or an erased argument. -/
  | erased
  | nat (n : Nat)
  | str (s : String)
  /-- A constructor applied to all its parameters and fields. -/
  | ctor (name : Name) (args : List Val)
  /-- A local function or join point with its environment; `params` are those still to bind. -/
  | clo (env : List (FVarId × Val)) (params : List FVarId) (body : Code .pure)
  /-- A global declaration applied to fewer arguments than it has parameters. -/
  | fn (decl : Name) (args : List Val)
  deriving Inhabited

abbrev Env := List (FVarId × Val)

def Env.find? (ρ : Env) (x : FVarId) : Option Val := (List.find? (·.1 == x) ρ).map (·.2)

/-- The result of running out of clock is distinct from getting stuck. -/
inductive Res (α : Type) where
  | ok (a : α)
  | stuck
  | timeout
  deriving Inhabited

def Res.bind {α β} : Res α → (α → Res β) → Res β
  | .ok a, f => f a
  | .stuck, _ => .stuck
  | .timeout, _ => .timeout

instance : Monad Res where
  pure := .ok
  bind := Res.bind

def Res.ofOption {α} : Option α → Res α
  | some a => .ok a
  | none => .stuck

/-- What the semantics needs of the global environment. -/
structure Prog where
  /-- The LCNF declaration of a global name at the phase being read, if it has code. -/
  decl? : Name → Option (Decl .pure)
  /-- Constructors: number of parameters and of fields. -/
  ctor? : Name → Option (Nat × Nat)
  /-- Builtins: arity and meaning, for declarations without LCNF code. -/
  prim? : Name → Option (Nat × (List Val → Option Val))

def argVal (ρ : Env) : Arg .pure → Res Val
  | .fvar x => .ofOption (ρ.find? x)
  | _ => .ok .erased

def argVals (ρ : Env) (args : Array (Arg .pure)) : Res (List Val) :=
  args.toList.mapM (argVal ρ)

def bindParams (ρ : Env) (ps : List FVarId) (vs : List Val) : Env := (ps.zip vs).reverse ++ ρ

def declParams (d : Decl .pure) : List FVarId := d.params.toList.map (·.fvarId)

def funParams (d : FunDecl .pure) : List FVarId := d.params.toList.map (·.fvarId)

/-- A constructor applied to its arguments, with `Nat` as numbers. -/
def mkCtor (c : Name) (args : List Val) : Res Val :=
  if c == ``Nat.zero then .ok (.nat 0)
  else if c == ``Nat.succ then
    match args with
    | [.nat n] => .ok (.nat (n + 1))
    | _ => .stuck
  else .ok (.ctor c args)

/-- The alternative of a constructor, with its parameters, else the default alternative. -/
def altFor (alts : List (Alt .pure)) (c : Name) : Option (List FVarId × Code .pure) :=
  (alts.findSome? fun
    | .alt n ps code _ => if n == c then some (ps.toList.map (·.fvarId), code) else none
    | _ => none).orElse fun _ => alts.findSome? fun
    | .default code => some ([], code)
    | _ => none

/-- The only alternative, for a `cases` on an erased value. -/
def onlyAlt : List (Alt .pure) → Option (List FVarId × Code .pure)
  | [.alt _ ps code _] => some (ps.toList.map (·.fvarId), code)
  | [.default code] => some ([], code)
  | _ => none

mutual
  /-- Evaluate code in an environment. -/
  def evalCode (P : Prog) : Nat → Env → Code .pure → Res Val
    | 0, _, _ => .timeout
    | n + 1, ρ, .let d k => do
      let v ← evalLet P n ρ d.value
      evalCode P n ((d.fvarId, v) :: ρ) k
    | n + 1, ρ, .fun d k _ => evalCode P n ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) k
    | n + 1, ρ, .jp d k => evalCode P n ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) k
    | n + 1, ρ, .jmp j args => do
      let vs ← argVals ρ args
      match ρ.find? j with
      | some (.clo ρ' ps body) =>
        if ps.length == vs.length then evalCode P n (bindParams ρ' ps vs) body else .stuck
      | _ => .stuck
    | n + 1, ρ, .cases c => do
      let alts := c.alts.toList
      match ρ.find? c.discr with
      | some (.ctor ctor args) =>
        match altFor alts ctor, P.ctor? ctor with
        | some (ps, code), some (np, _) =>
          if ps.isEmpty then evalCode P n ρ code
          else evalCode P n (bindParams ρ ps (args.drop np)) code
        | _, _ => .stuck
      | some (.nat 0) =>
        match altFor alts ``Nat.zero with
        | some (_, code) => evalCode P n ρ code
        | none => .stuck
      | some (.nat (m + 1)) =>
        match altFor alts ``Nat.succ with
        | some (ps, code) => evalCode P n (bindParams ρ ps [.nat m]) code
        | none => .stuck
      | some .erased =>
        match onlyAlt alts with
        | some (ps, code) => evalCode P n (bindParams ρ ps (ps.map fun _ => .erased)) code
        | none => .stuck
      | _ => .stuck
    | _ + 1, ρ, .return x => .ofOption (ρ.find? x)
    | _ + 1, _, _ => .stuck

  /-- Evaluate the value of a `let`. -/
  def evalLet (P : Prog) : Nat → Env → LetValue .pure → Res Val
    | 0, _, _ => .timeout
    | _ + 1, _, .lit (.nat m) => .ok (.nat m)
    | _ + 1, _, .lit (.str s) => .ok (.str s)
    | _ + 1, _, .erased => .ok .erased
    | _ + 1, ρ, .proj _ i x _ =>
      match ρ.find? x with
      | some (.ctor c args) =>
        match P.ctor? c with
        | some (np, _) => .ofOption (args[np + i]?)
        | none => .stuck
      | _ => .stuck
    | n + 1, ρ, .const c _ args _ => do
      let vs ← argVals ρ args
      match P.ctor? c with
      | some (np, nf) => if vs.length == np + nf then mkCtor c vs else .stuck
      | none =>
        -- A declaration without parameters is run when it is referenced (defect D1).
        match P.decl? c with
        | some d =>
          match d.value with
          | .code body =>
            if d.params.isEmpty then do
              let v ← evalCode P n [] body
              applyVal P n v vs
            else applyVal P n (.fn c []) vs
          | .extern _ => .stuck
        | none => applyVal P n (.fn c []) vs
    | n + 1, ρ, .fvar f args => do
      let vs ← argVals ρ args
      match ρ.find? f with
      | some v => applyVal P n v vs
      | none => .stuck
    | _ + 1, _, _ => .stuck

  /-- Apply a value to arguments. -/
  def applyVal (P : Prog) : Nat → Val → List Val → Res Val
    | 0, _, _ => .timeout
    | _ + 1, v, [] => .ok v
    | _ + 1, .erased, _ :: _ => .ok .erased
    | n + 1, .clo ρ ps body, vs@(_ :: _) =>
      if vs.length < ps.length then .ok (.clo (bindParams ρ (ps.take vs.length) vs) (ps.drop vs.length) body)
      else do
        let r ← evalCode P n (bindParams ρ ps (vs.take ps.length)) body
        applyVal P n r (vs.drop ps.length)
    | n + 1, .fn c us, vs@(_ :: _) =>
      let all := us ++ vs
      match P.decl? c with
      | some d =>
        match d.value with
        | .code body =>
          let ar := d.params.size
          if all.length < ar then .ok (.fn c all)
          else do
            let r ← evalCode P n (bindParams [] (declParams d) (all.take ar)) body
            applyVal P n r (all.drop ar)
        | .extern _ => .stuck
      | none =>
        match P.prim? c with
        | some (ar, f) =>
          if all.length < ar then .ok (.fn c all)
          else do
            let r ← .ofOption (f (all.take ar))
            applyVal P n r (all.drop ar)
        | none => .stuck
    | _ + 1, _, _ :: _ => .stuck
end

/-- Run a declaration without parameters. -/
def evalDecl (P : Prog) (fuel : Nat) (c : Name) : Res Val :=
  match P.decl? c with
  | some d =>
    match d.value with
    | .code body => if d.params.isEmpty then evalCode P fuel [] body else .ok (.fn c [])
    | .extern _ => .stuck
  | none => .stuck

/-- First-order values: numbers and constructor trees, with erased parts. -/
inductive FirstOrder : Val → Prop where
  | erased : FirstOrder .erased
  | nat (n : Nat) : FirstOrder (.nat n)
  | ctor (c : Name) (args : List Val) : (∀ a ∈ args, FirstOrder a) → FirstOrder (.ctor c args)

end LcnfProof
