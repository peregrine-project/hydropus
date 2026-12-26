import LcnfProof.Sim.Fragment

/-!
# The semantics with type checks

`evalCodeT` is an interpreter of LCNF code with a clock, on the values of
`LcnfProof/Semantics.lean`. Compared with an untyped interpreter it has more conditions under
which it is stuck. Each condition holds in every run of a well-typed LCNF program, and each is needed by
the simulation, because the semantics is untyped while the λ□ translation depends on the types
that the code declares:

* `cases` on a constructor value: the constructor belongs to the inductive `c.typeName` (else the
  untyped semantics may take the default alternative, while the λ□ `case` on `c.typeName`'s
  inductive is stuck on a constructor of another inductive). If that inductive may be a
  proposition and has one constructor (`Erasure.FromLCNF.mayBeProp`), the fields of the value
  are erased: the translation then binds every field to `□` without inspecting the value.
* `cases` on a Nat value: `c.typeName` is `Nat`.
* `cases` on an erased value: the inductive may be a proposition and has one constructor (else
  the λ□ `case` on `□` is stuck).
* `proj s i x`: the constructor of the value of `x` belongs to `s`.
* A closure without parameters (a join point without parameters) is applied by `jmp` only; its
  application by `applyVal` to arguments is stuck (the translation makes it `λ _. b`, which
  consumes one argument).

The run of `evalDeclT` is implied by the success of `evalDecl` on a well-typed program: type
soundness, `LcnfProof.Typed.evalDeclT_of_typeCheck` (`LcnfProof/Typed/`).
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Sim

/-- The inductive type of a constructor. -/
def ctorInduct (find? : Name → Option ConstantInfo) (c : Name) : Option Name :=
  match find? c with
  | some (.ctorInfo ci) => some ci.induct
  | _ => none

/-- The inductive type of a name, if it is one. -/
def inductOf (find? : Name → Option ConstantInfo) (t : Name) : Option InductiveVal :=
  match find? t with
  | some (.inductInfo iv) => some iv
  | _ => none

/-- An inductive that may be a proposition and has one constructor: the translation of `cases`
on it does not inspect the discriminant. The number of constructors is tested first, then
`mayBeProp` (a structural test of the result level, which the kernel evaluates). -/
def propLike (find? : Name → Option ConstantInfo) (t : Name) : Bool :=
  match inductOf find? t with
  | some iv => iv.numCtors == 1 && Erasure.FromLCNF.mayBeProp iv
  | none => false

def allErased : List Val → Bool
  | [] => true
  | .erased :: vs => allErased vs
  | _ :: _ => false

mutual
  def evalCodeT (F : Name → Option ConstantInfo) (P : Prog) : Nat → Env → Code .pure → Res Val
    | 0, _, _ => .timeout
    | n + 1, ρ, .let d k => do
      let v ← evalLetT F P n ρ d.value
      evalCodeT F P n ((d.fvarId, v) :: ρ) k
    | n + 1, ρ, .fun d k _ => evalCodeT F P n ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) k
    | n + 1, ρ, .jp d k => evalCodeT F P n ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) k
    | n + 1, ρ, .jmp j args => do
      let vs ← argVals ρ args
      match ρ.find? j with
      | some (.clo ρ' ps body) =>
        if ps.length == vs.length then evalCodeT F P n (bindParams ρ' ps vs) body else .stuck
      | _ => .stuck
    | n + 1, ρ, .cases c => do
      let alts := c.alts.toList
      match ρ.find? c.discr with
      | some (.ctor ctor args) =>
        if ctorInduct F ctor == some c.typeName && c.typeName != ``Nat then
          match altFor alts ctor, P.ctor? ctor with
          | some (ps, code), some (np, _) =>
            if propLike F c.typeName && !allErased (args.drop np) then .stuck
            else if ps.isEmpty then evalCodeT F P n ρ code
            else evalCodeT F P n (bindParams ρ ps (args.drop np)) code
          | _, _ => .stuck
        else .stuck
      | some (.nat 0) =>
        if c.typeName == ``Nat then
          match altFor alts ``Nat.zero with
          | some (_, code) => evalCodeT F P n ρ code
          | none => .stuck
        else .stuck
      | some (.nat (m + 1)) =>
        if c.typeName == ``Nat then
          match altFor alts ``Nat.succ with
          | some (ps, code) => evalCodeT F P n (bindParams ρ ps [.nat m]) code
          | none => .stuck
        else .stuck
      | some .erased =>
        if propLike F c.typeName then
          match onlyAlt alts with
          | some (ps, code) => evalCodeT F P n (bindParams ρ ps (ps.map fun _ => .erased)) code
          | none => .stuck
        else .stuck
      | _ => .stuck
    | _ + 1, ρ, .return x => .ofOption (ρ.find? x)
    | _ + 1, _, _ => .stuck

  def evalLetT (F : Name → Option ConstantInfo) (P : Prog) : Nat → Env → LetValue .pure → Res Val
    | 0, _, _ => .timeout
    | _ + 1, _, .lit (.nat m) => .ok (.nat m)
    | _ + 1, _, .lit (.str s) => .ok (.str s)
    | _ + 1, _, .erased => .ok .erased
    | _ + 1, ρ, .proj s i x _ =>
      match ρ.find? x with
      | some (.ctor c args) =>
        if ctorInduct F c == some s then
          match P.ctor? c with
          | some (np, _) => .ofOption (args[np + i]?)
          | none => .stuck
        else .stuck
      | _ => .stuck
    | n + 1, ρ, .const c _ args _ => do
      let vs ← argVals ρ args
      match P.ctor? c with
      | some (np, nf) => if vs.length == np + nf then mkCtor c vs else .stuck
      | none =>
        -- A declaration without parameters is run when it is referenced.
        match P.decl? c with
        | some d =>
          match d.value with
          | .code body =>
            if d.params.isEmpty then do
              let v ← evalCodeT F P n [] body
              applyValT F P n v vs
            else applyValT F P n (.fn c []) vs
          | .extern _ => .stuck
        | none => applyValT F P n (.fn c []) vs
    | n + 1, ρ, .fvar f args => do
      let vs ← argVals ρ args
      match ρ.find? f with
      | some v => applyValT F P n v vs
      | none => .stuck
    | _ + 1, _, _ => .stuck

  def applyValT (F : Name → Option ConstantInfo) (P : Prog) : Nat → Val → List Val → Res Val
    | 0, _, _ => .timeout
    | _ + 1, v, [] => .ok v
    | _ + 1, .erased, _ :: _ => .ok .erased
    | n + 1, .clo ρ ps body, vs@(_ :: _) =>
      if ps.isEmpty then .stuck
      else if vs.length < ps.length then
        .ok (.clo (bindParams ρ (ps.take vs.length) vs) (ps.drop vs.length) body)
      else do
        let r ← evalCodeT F P n (bindParams ρ ps (vs.take ps.length)) body
        applyValT F P n r (vs.drop ps.length)
    | n + 1, .fn c us, vs@(_ :: _) =>
      let all := us ++ vs
      match P.decl? c with
      | some d =>
        match d.value with
        | .code body =>
          let ar := d.params.size
          if all.length < ar then .ok (.fn c all)
          else do
            let r ← evalCodeT F P n (bindParams [] (declParams d) (all.take ar)) body
            applyValT F P n r (all.drop ar)
        | .extern _ => .stuck
      | none =>
        match P.prim? c with
        | some (ar, f) =>
          if all.length < ar then .ok (.fn c all)
          else do
            let r ← .ofOption (f (all.take ar))
            applyValT F P n r (all.drop ar)
        | none => .stuck
    | _ + 1, _, _ :: _ => .stuck
end

/-- `evalDecl` with the type checks. -/
def evalDeclT (F : Name → Option ConstantInfo) (P : Prog) (fuel : Nat) (c : Name) : Res Val :=
  match P.decl? c with
  | some d =>
    match d.value with
    | .code body => if d.params.isEmpty then evalCodeT F P fuel [] body else .ok (.fn c [])
    | .extern _ => .stuck
  | none => .stuck

end LcnfProof.Sim
