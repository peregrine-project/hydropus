import LcnfProof.Typed.Ty

/-!
# A typing judgement for LCNF code and values

The judgement uses the types that LCNF code carries: the types of `let` declarations
(`LetDecl.type`), of parameters (`Param.type`), of local functions and join points
(`FunDecl.type`), the inductive of a `cases` (`Cases.typeName`), the structure of a projection,
and the type arguments of applications (`Arg.type`). Types are read by `exprToTy`.

* `ArgTy`, `ArgsTy`, `AppS`: arguments and applications. Type arguments of a call to a declaration
  instantiate its type parameters (`instθ`).
* `LetTy Δ v D`: the value of the `let` value `v` has the declared type `D`.
* `CodeTy Δ c B`: code `c` returns values of type `B`. A join point is checked against the result
  type of the code that declares it; `jmp` to it from code of another result type requires the
  join point's type to be below it.
* `DeclTy`, `ProgTy`: every declaration of the program is well typed.
* `VT v T`: the value `v` has type `T`. Closures are typed by the typing of their body under a
  typed environment (`EnvT`, mutually defined), with a substitution `σ` of their type variables;
  partial applications of declarations by an instantiation `θ` of the declaration's parameters.
  A value of a type variable or of `top` is unconstrained; so is a string.

The judgement is decidable for given code (`LcnfProof/Typed/Check.lean`).
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Typed

open Sim (ctorInduct inductOf propLike allErased)

/-- A binding of the typing context: a value of a type, or a join point with its parameter types
and result type. -/
inductive Bnd where
  | val (T : Ty)
  | jp (As : List Ty) (B : Ty)

abbrev TCtx := List (FVarId × Bnd)

def TCtx.find? (Δ : TCtx) (x : FVarId) : Option Bnd := (List.find? (·.1 == x) Δ).map (·.2)

/-- Parameters bound to types, in the order of `bindParams`. -/
def bindTy (Δ : TCtx) (ps : List FVarId) (As : List Ty) : TCtx :=
  (ps.zip (As.map .val)).reverse ++ Δ

/-- What the judgement reads: the constants and the program. -/
structure Sig where
  F : Name → Option ConstantInfo
  P : Prog

/-- The types of parameters. -/
def pTys (S : Sig) (ps : Array (Param .pure)) : List Ty := ps.toList.map fun p => exprToTy S.F [] p.type

def declRet (S : Sig) (d : Decl .pure) : Ty := retTy S.F (declParams d) [] d.type

def funRet (S : Sig) (d : FunDecl .pure) : Ty := retTy S.F (funParams d) [] d.type

def natTy : Ty := .ind ``Nat []
def boolTy : Ty := .ind ``Bool []
def decTy : Ty := .ind ``Decidable [.top]

/-- The types of the builtins (`natPrims63`). -/
def primSig (c : Name) : Option (List Ty × Ty) :=
  if c ∈ [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.pow, ``Nat.gcd, ``Nat.land,
      ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight] then some ([natTy, natTy], natTy)
  else if c ∈ [``Nat.pred, ``Nat.log2, ``Nat.succ] then some ([natTy], natTy)
  else if c ∈ [``Nat.beq, ``Nat.ble, ``Nat.blt] then some ([natTy, natTy], boolTy)
  else if c ∈ [``Nat.decEq, ``Nat.decLt, ``Nat.decLe] then some ([natTy, natTy], decTy)
  else none

/-- The type that an argument gives to a type parameter. -/
def argAsTy (S : Sig) : Arg .pure → Ty
  | .type e _ => exprToTy S.F [] e
  | _ => .top

/-- The instantiation of the parameters `ps` of a declaration by the arguments of a call. -/
def instθ (S : Sig) (ps : List FVarId) (args : List (Arg .pure)) (x : FVarId) : Ty :=
  match (ps.zip args).find? (·.1 == x) with
  | some (_, a) => argAsTy S a
  | none => .top

/-- The parameters of an inductive given by the arguments of a constructor application. -/
def paramTys (S : Sig) (args : List (Arg .pure)) (np : Nat) : List Ty := (args.take np).map (argAsTy S)

def fieldTy (S : Sig) (c : Name) (as : List Ty) : List Ty := (ctorFields S.F c).map (·.subst (ctorσ as))

def isFVarArg : Arg .pure → Bool
  | .fvar _ => true
  | _ => false

section
variable (S : Sig)

inductive ArgTy (Δ : TCtx) : Arg .pure → Ty → Prop
  | fvar : Δ.find? x = some (.val A) → Le A T → ArgTy Δ (.fvar x) T
  | erased : erasedOk S.F T = true → ArgTy Δ .erased T
  | type : erasedOk S.F T = true → ArgTy Δ (.type e h) T

inductive ArgsTy (Δ : TCtx) : List (Arg .pure) → List Ty → Prop
  | nil : ArgsTy Δ [] []
  | cons : ArgTy S Δ a A → ArgsTy Δ as As → ArgsTy Δ (a :: as) (A :: As)

/-- Application of a value of type `T` to `args`, with a result below `D`. -/
inductive AppS (Δ : TCtx) : Ty → List (Arg .pure) → Ty → Prop
  | nil : Le T D → AppS Δ T [] D
  | cons : ArgTy S Δ a A → AppS Δ T as D → AppS Δ (.arr A T) (a :: as) D

inductive LetTy (Δ : TCtx) : LetValue .pure → Ty → Prop
  | nat : natOk D = true → LetTy Δ (.lit (.nat n)) D
  | str : LetTy Δ (.lit (.str s)) D
  | erased : erasedOk S.F D = true → LetTy Δ .erased D
  | proj : Δ.find? x = some (.val (.ind s as)) → inductOf S.F s = some iv → iv.ctors = [c] →
      S.P.ctor? c = some (np, nf) → i < nf → (ctorFields S.F c).length = nf →
      Le ((fieldTy S c as).getD i .top) D → LetTy Δ (.proj s i x h) D
  | zero : S.P.ctor? ``Nat.zero = some (np, nf) → natOk D = true →
      LetTy Δ (.const ``Nat.zero us args h) D
  | ctor : S.P.ctor? c = some (np, nf) → c ≠ ``Nat.zero → c ≠ ``Nat.succ →
      ctorInduct S.F c = some t → t ≠ ``Nat → inductOf S.F t = some iv → c ∈ iv.ctors →
      (ctorFields S.F c).length = nf → args.size = np + nf →
      (propLike S.F t = true → ∀ a ∈ args.toList.drop np, isFVarArg a = false) →
      ArgsTy S Δ (args.toList.drop np) (fieldTy S c (paramTys S args.toList np)) →
      Le (.ind t (paramTys S args.toList np)) D → LetTy Δ (.const c us args h) D
  | declNoParams : S.P.ctor? c = none → S.P.decl? c = some d → d.params.isEmpty = true →
      AppS S Δ (declRet S d) args.toList D → LetTy Δ (.const c us args h) D
  | decl : S.P.ctor? c = none → S.P.decl? c = some d → d.params.isEmpty = false →
      AppS S Δ (arrows ((pTys S d.params).map (·.subst (instθ S (declParams d) args.toList)))
        ((declRet S d).subst (instθ S (declParams d) args.toList))) args.toList D →
      LetTy Δ (.const c us args h) D
  | prim : S.P.ctor? c = none → S.P.decl? c = none → S.P.prim? c = some (ar, f) →
      primSig c = some (As, R) → As.length = ar → 0 < ar →
      AppS S Δ (arrows As R) args.toList D → LetTy Δ (.const c us args h) D
  | fvar : Δ.find? f = some (.val T) → AppS S Δ T args.toList D → LetTy Δ (.fvar f args) D

def altPs (ps : Array (Param .pure)) : List FVarId := ps.toList.map (·.fvarId)

mutual
  inductive CodeTy : TCtx → Code .pure → Ty → Prop
    | let_ : LetTy S Δ d.value (exprToTy S.F [] d.type) →
        CodeTy ((d.fvarId, .val (exprToTy S.F [] d.type)) :: Δ) k B → CodeTy Δ (.let d k) B
    | fun_ : funParams d ≠ [] →
        CodeTy (bindTy Δ (funParams d) (pTys S d.params)) d.value (funRet S d) →
        CodeTy ((d.fvarId, .val (arrows (pTys S d.params) (funRet S d))) :: Δ) k B →
        CodeTy Δ (.fun d k h) B
    | jp : CodeTy (bindTy Δ (funParams d) (pTys S d.params)) d.value B →
        CodeTy ((d.fvarId, .jp (pTys S d.params) B) :: Δ) k B → CodeTy Δ (.jp d k) B
    | jmp : Δ.find? j = some (.jp As Bj) → ArgsTy S Δ args.toList As → Le Bj B →
        CodeTy Δ (.jmp j args) B
    | return_ : Δ.find? x = some (.val A) → Le A B → CodeTy Δ (.return x) B
    | unreach : CodeTy Δ (.unreach ty) B
    | casesNat : c.typeName = ``Nat → Δ.find? c.discr = some (.val (.ind ``Nat as)) →
        (∀ alt ∈ c.alts.toList, NatAltTy Δ alt B) →
        CodeTy Δ (.cases c) B
    | cases : c.typeName ≠ ``Nat → c.typeName ≠ ``Decidable → Δ.find? c.discr = some (.val (.ind c.typeName as)) →
        inductOf S.F c.typeName = some iv →
        (∀ alt ∈ c.alts.toList, AltTy Δ c.typeName iv as alt B) → CodeTy Δ (.cases c) B
  inductive NatAltTy : TCtx → Alt .pure → Ty → Prop
    | zero : CodeTy Δ k B → NatAltTy Δ (.alt ``Nat.zero ps k h) B
    | succ : ps.size = 1 → natOk ((pTys S ps).getD 0 .top) = true →
        CodeTy (bindTy Δ (altPs ps) (pTys S ps)) k B → NatAltTy Δ (.alt ``Nat.succ ps k h) B
    | default : CodeTy Δ k B → NatAltTy Δ (.default k) B
  inductive AltTy : TCtx → Name → InductiveVal → List Ty → Alt .pure → Ty → Prop
    | alt : c' ∈ iv.ctors → S.P.ctor? c' = some (np, nf) → ps.size = nf →
        (ctorFields S.F c').length = nf →
        List.Forall₂ Le (fieldTy S c' as) (pTys S ps) →
        (propLike S.F t = true → ∀ D ∈ pTys S ps, erasedOk S.F D = true) →
        CodeTy (bindTy Δ (altPs ps) (pTys S ps)) k B → AltTy Δ t iv as (.alt c' ps k h) B
    | default : CodeTy Δ k B → AltTy Δ t iv as (.default k) B
end

/-- A declaration is well typed: its code returns its result type, its parameters bound to their
types. -/
def DeclTy (d : Decl .pure) : Prop :=
  ∀ body, d.value = .code body → CodeTy S (bindTy [] (declParams d) (pTys S d.params)) body (declRet S d)

/-- Every declaration of the program is well typed. -/
def ProgTy : Prop := ∀ c d, S.P.decl? c = some d → DeclTy S d

mutual
  inductive VT : Val → Ty → Prop
    | top : VT v .top
    | var : VT v (.var x)
    | str : VT (.str s) T
    | nat : natOk T = true → VT (.nat n) T
    | erased : erasedOk S.F T = true → VT .erased T
    | ctor : ctorInduct S.F c = some t → t ≠ ``Nat → inductOf S.F t = some iv → c ∈ iv.ctors →
        S.P.ctor? c = some (np, nf) → args.length = np + nf →
        (t ≠ ``Decidable → propLike S.F t = true → allErased (args.drop np) = true) →
        VTs (args.drop np) (fieldTy S c as) → VT (.ctor c args) (.ind t as)
    | clo : EnvT ρ Δ σ → ps.length = As.length → ps ≠ [] → CodeTy S (bindTy Δ ps As) body B →
        VT (.clo ρ ps body) (arrows (As.map (·.subst σ)) (B.subst σ))
    | fnDecl : S.P.decl? c = some d → d.value = .code body → us.length < d.params.size →
        VTs us (((pTys S d.params).take us.length).map (·.subst θ)) →
        VT (.fn c us) (arrows (((pTys S d.params).drop us.length).map (·.subst θ))
          ((declRet S d).subst θ))
    | fnPrim : S.P.decl? c = none → S.P.prim? c = some (ar, f) → primSig c = some (As, R) →
        As.length = ar → us.length < ar → VTs us (As.take us.length) →
        VT (.fn c us) (arrows (As.drop us.length) R)
  inductive VTs : List Val → List Ty → Prop
    | nil : VTs [] []
    | cons : VT v A → VTs vs As → VTs (v :: vs) (A :: As)
  /-- The environment `ρ` agrees with the context `Δ`, its type variables instantiated by `σ`. -/
  inductive EnvT : Env → TCtx → (FVarId → Ty) → Prop
    | nil : EnvT [] [] σ
    | val : VT v (T.subst σ) → EnvT ρ Δ σ → EnvT ((x, v) :: ρ) ((x, .val T) :: Δ) σ
    | jp : EnvT ρ Δ σ → ps.length = As.length → CodeTy S (bindTy Δ ps As) body B →
        EnvT ((x, .clo ρ ps body) :: ρ) ((x, .jp As B) :: Δ) σ
end

/-- The builtins return values of their result types. -/
def PrimTy : Prop :=
  ∀ c ar f As R, S.P.prim? c = some (ar, f) → primSig c = some (As, R) →
    ∀ vs r, VTs S vs As → f vs = some r → VT S r R

end

end LcnfProof.Typed
