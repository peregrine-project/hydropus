import Middle.Known.Defs

/-!
# Specialisation on function arguments: the rewriting

A call `f x₁ … xₙ`, where some `xᵢ` is known to be a partial application `pap h zs` (or a constructor with such fields, as an
instance is), becomes a call of a **copy** of `f` that is made for this form of the arguments. The copy has the captured values `zs` as
parameters in the place of `xᵢ`. Its body first builds `xᵢ` again from them and then is the body of `f`, so in the copy `xᵢ` is known: an
application of `xᵢ` is a direct call of `h`, and a recursive call that passes `xᵢ` on is a call of the copy itself.

A partial application `pap f x₁ … xₘ` with such an `xᵢ` becomes one of a copy in the same way. So the body of a closure that a function returns is also
made for the functions that the closure captures: the operations of an instance that is made from another instance are such closures.

* `KT`: what is known of a value, a tree over arguments. It is a tree since the result of a function that only builds closures is known
  (`symC`): of `fix n := pap g n (pap fix)` the call `fix m` gives `pap g m (pap fix)`, and no variable is bound to the inner one.
* `Pat`: the form of an argument. `matchP K p t`: the arguments that the form leaves open, if `t` is known to have the form.
* `Entry`, a table of copies: the copy `name` of the function `fn` for the forms `pats`.
* `specC on T P K c`: the rewriting of code with the table `T`, the program `P` and the known values `K`; with `on = false` the code stays.
* `copyDecl`: the declaration of a copy, before the rewriting. Its new variables are named by their place in the form.
* `okEntry`: what the pass checks for an entry. An entry that fails is left out.
* `specWith S T P ds`: the program with the copies of `T`, for **any** table `T`, where the functions of `S` stay. `Table.lean` computes a table.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec

open LcnfProof.Impure

abbrev Cd := Code .impure
abbrev Ar := Arg .impure
abbrev LV := LetValue .impure

/-! ## Known values -/

/-- What is known of a value: it is that of the argument `a`, a partial application, or a constructor without scalar fields. -/
inductive KT where
  | var (a : Ar)
  | pap (f : Name) (ts : List KT)
  | ctor (i : CtorInfo) (ts : List KT)
  deriving Inhabited

mutual
/-- The variable `x` occurs in the tree. -/
def KT.has (x : FVarId) : KT → Bool
  | .var a => match a with
    | .fvar y => y == x
    | _ => false
  | .pap _ ts => hasL x ts
  | .ctor _ ts => hasL x ts
def hasL (x : FVarId) : List KT → Bool
  | [] => false
  | t :: ts => t.has x || hasL x ts
end

/-- Known values, the newest first. -/
abbrev KEnv := List (FVarId × KT)

/-- The entries that a new binding of `x` leaves true. -/
def kill (x : FVarId) (K : KEnv) : KEnv := K.filter fun e => e.1 != x && !e.2.has x

def killAll : List FVarId → KEnv → KEnv
  | [], K => K
  | p :: ps, K => killAll ps (kill p K)

def lookupK (K : KEnv) (y : FVarId) : Option KT := (K.find? (·.1 == y)).map (·.2)

/-- A variable whose value is known, as that value. -/
def res (K : KEnv) (t : KT) : KT := match t with
  | .var (.fvar x) => (lookupK K x).getD t
  | _ => t

def vars (as : Array Ar) : List KT := as.toList.map .var

/-- The trees, if they are all arguments. -/
def argsOf : List KT → Option (List Ar)
  | [] => some []
  | .var a :: ts => (argsOf ts).map (a :: ·)
  | _ :: _ => none

/-- The call that the value makes: that of the code, or that of a known partial application with its last arguments. -/
def callOf (P : IProg) (K : KEnv) : LV → Option (Name × List KT)
  | .fap f as => some (f, vars as)
  | .fvar y as => match lookupK K y with
    | some (.pap f ts) =>
      if as.isEmpty then none
      else if P.arity? f == some (ts.length + as.size) then some (f, ts ++ vars as) else none
    | _ => none
  | _ => none

/-- The partial application that the value builds. -/
def papOf (P : IProg) (K : KEnv) : LV → Option (Name × List KT)
  | .pap f as => some (f, vars as)
  | .fvar y as => match lookupK K y with
    | some (.pap f ts) => match P.arity? f with
      | some n => if as.isEmpty then none else if ts.length + as.size < n then some (f, ts ++ vars as) else none
      | none => none
    | _ => none
  | _ => none

/-! ## The result of a function that only builds closures -/

def symArg (E : KEnv) (a : Ar) : KT := res E (.var a)

mutual
/-- What is left of the budget `n` after one for each node of the tree. The walk stops when nothing is left. -/
def KT.fits : KT → Nat → Option Nat
  | .var _, n => match n with
    | 0 => none
    | n + 1 => some n
  | .pap _ ts, n => match n with
    | 0 => none
    | n + 1 => fitsL ts n
  | .ctor _ ts, n => match n with
    | 0 => none
    | n + 1 => fitsL ts n
def fitsL : List KT → Nat → Option Nat
  | [], n => some n
  | t :: ts, n => match t.fits n with
    | some m => fitsL ts m
    | none => none
end

/-- The size of the trees that are kept. Without a bound a value `C x x` with `x := C y y`, … has a tree of exponential size. -/
def maxTree : Nat := 64

/-- The result of the code, if it only builds partial applications and constructors, of a small size. `E`: the values of its variables. -/
def symC (E : KEnv) : Cd → Option KT
  | .let d k => match d.value with
    | .pap f as =>
      let t := KT.pap f (as.toList.map (symArg E))
      if (t.fits maxTree).isSome then symC ((d.fvarId, t) :: E) k else none
    | .ctor i as =>
      let t := KT.ctor i (as.toList.map (symArg E))
      if (t.fits maxTree).isSome then symC ((d.fvarId, t) :: E) k else none
    | _ => none
  | .return x => match lookupK E x with
    | some (.var _) => none
    | o => o
  | _ => none

/-- The result of the call `g ts`. -/
def symCall (P : IProg) (g : Name) (ts : List KT) : Option KT :=
  match P.decl? g with
  | some d => match d.value with
    | .code b => if d.params.size == ts.length then symC ((declParams d).zip ts).reverse b else none
    | _ => none
  | none => none

/-- What is known of the value `v`. -/
def kvOf (P : IProg) (K : KEnv) (v : LV) : Option KT :=
  match callOf P K v with
  | some (g, ts) => symCall P g ts
  | none => match papOf P K v with
    | some (f, ts) => some (.pap f ts)
    | none => match v with
      | .ctor i zs => some (.ctor i (vars zs))
      | .fvar y args => if args.isEmpty then lookupK K y else none
      | .oproj i y => match lookupK K y with
        | some (.ctor _ ts) => match ts[i]? with
          | some t => match res K t with
            | .var _ => none
            | t => some t
          | none => none
        | _ => none
      | _ => none

/-- The known values after `let x := v`. -/
def bindK (P : IProg) (K : KEnv) (x : FVarId) (v : LV) : KEnv :=
  match kvOf P K v with
  | some t => if t.has x then kill x K else (x, t) :: kill x K
  | none => kill x K

/-! ## The form of an argument -/

inductive Pat where
  /-- nothing is known: the argument stays -/
  | any
  | pap (f : Name) (ps : List Pat)
  | ctor (i : CtorInfo) (ps : List Pat)
  deriving Inhabited

def ciEq (i i' : CtorInfo) : Bool :=
  i.name == i'.name && i.cidx == i'.cidx && i.size == i'.size && i.usize == i'.usize && i.ssize == i'.ssize

mutual
/-- The arguments that the form `p` leaves open in `t`, if `t` is known to have the form. An open place needs an argument. -/
def matchP (K : KEnv) : Pat → KT → Option (List Ar)
  | .any, t => match t with
    | .var a => some [a]
    | _ => none
  | .pap f ps, t => match res K t with
    | .pap g ts => if f == g then matchPs K ps ts else none
    | _ => none
  | .ctor i ps, t => match res K t with
    | .ctor j ts => if ciEq i j then matchPs K ps ts else none
    | _ => none
def matchPs (K : KEnv) : List Pat → List KT → Option (List Ar)
  | [], [] => some []
  | p :: ps, t :: ts => match matchP K p t, matchPs K ps ts with
    | some l, some l' => some (l ++ l')
    | _, _ => none
  | _, _ => none
end

/-! ## The rewriting -/

/-- A copy. -/
structure Entry where
  /-- the function -/
  fn : Name
  /-- the forms of its arguments -/
  pats : List Pat
  /-- the name of the copy -/
  name : Name
  deriving Inhabited

abbrev Table := List Entry

/-- The first copy that fits a call, with the arguments of its call. -/
def findCopy (K : KEnv) (f : Name) (ts : List KT) : Table → Option (Name × List Ar)
  | [] => none
  | e :: T => if e.fn == f then match matchPs K e.pats ts with
      | some bs => some (e.name, bs)
      | none => findCopy K f ts T
    else findCopy K f ts T

def Pat.isAny : Pat → Bool
  | .any => true
  | _ => false

/-- The first copy that fits a partial application: the captured values have the forms, and the arguments that are missing are open. -/
def findCopyP (K : KEnv) (f : Name) (ts : List KT) : Table → Option (Name × List Ar)
  | [] => none
  | e :: T => if e.fn == f && decide (ts.length < e.pats.length) && (e.pats.drop ts.length).all Pat.isAny then
      match matchPs K (e.pats.take ts.length) ts with
      | some bs => some (e.name, bs)
      | none => findCopyP K f ts T
    else findCopyP K f ts T

/-- A `let` value. A call becomes that of a copy, and a partial application one of a copy; an application of a known partial application becomes a
call or a larger partial application, if the captured values are arguments. -/
def specLV (T : Table) (P : IProg) (K : KEnv) (v : LV) : LV :=
  match callOf P K v with
  | some (f, ts) => match findCopy K f ts T with
    | some (g, bs) => .fap g bs.toArray
    | none => match argsOf ts with
      | some as => .fap f as.toArray
      | none => v
  | none => match papOf P K v with
    | some (f, ts) => match findCopyP K f ts T with
      | some (g, bs) => .pap g bs.toArray
      | none => match argsOf ts with
        | some as => .pap f as.toArray
        | none => v
    | none => v

mutual
/-- **The rewriting of code.** What is known after a `let` is what its value says **before** the rewriting: that `x` is `pap f ys`, also if it is now a partial
application of a copy of `f`. So the forms of later arguments mention `f`. -/
def specC (on : Bool) (T : Table) (P : IProg) (K : KEnv) : Cd → Cd
  | .let d k => .let { d with value := if on then specLV T P K d.value else d.value } (specC on T P (bindK P K d.fvarId d.value) k)
  | .jp (.mk x n ps t v) k =>
    .jp (.mk x n ps t (specC on T P (killAll (ps.toList.map (·.fvarId)) K) v)) (specC on T P (kill x K) k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (specAs on T P K alts))
  | .uset x i y k h => .uset x i y (specC on T P (kill x K) k) h
  | .sset x i off y ty k h => .sset x i off y ty (specC on T P (kill x K) k) h
  | c => c

def specAs (on : Bool) (T : Table) (P : IProg) (K : KEnv) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨specAl on T P K l⟩

def specAl (on : Bool) (T : Table) (P : IProg) (K : KEnv) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => specA on T P K a :: specAl on T P K l

def specA (on : Bool) (T : Table) (P : IProg) (K : KEnv) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (specC on T P K c) h
  | .ctorAlt i c h => .ctorAlt i (specC on T P K c) h
  | .default c => .default (specC on T P K c)
end

mutual
/-- With `on = false` nothing changes. -/
theorem specC_off (T : Table) (P : IProg) : ∀ (K : KEnv) (c : Cd), specC false T P K c = c
  | K, .let d k => by simp [specC, specC_off T P _ k]
  | K, .jp (.mk x n ps t v) k => by simp only [specC, specC_off T P _ v, specC_off T P _ k]
  | K, .cases (.mk tn rt d ⟨l⟩) => by simp only [specC, specAs, specAl_off T P K l]
  | K, .uset x i y k h => by simp only [specC, specC_off T P _ k]
  | K, .sset x i off y ty k h => by simp only [specC, specC_off T P _ k]
  | _, .jmp .. => rfl
  | _, .return _ => rfl
  | _, .unreach _ => rfl
  | _, .oset .. => rfl
  | _, .setTag .. => rfl
  | _, .inc .. => rfl
  | _, .dec .. => rfl
  | _, .del .. => rfl

theorem specAl_off (T : Table) (P : IProg) (K : KEnv) : ∀ l : List (Alt .impure), specAl false T P K l = l
  | [] => rfl
  | a :: l => by simp only [specAl, specA_off T P K a, specAl_off T P K l]

theorem specA_off (T : Table) (P : IProg) (K : KEnv) : ∀ a : Alt .impure, specA false T P K a = a
  | .alt n ps c h => by simp only [specA, specC_off T P _ c]
  | .ctorAlt i c h => by simp only [specA, specC_off T P _ c]
  | .default c => by simp only [specA, specC_off T P _ c]
end

/-- A declaration, rewritten. The functions of `S` stay (`specDecl_keep`). -/
def specDecl (S : Std.HashSet Name) (T : Table) (P : IProg) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (specC (!S.contains d.name) T P [] b)
    | e => e }

theorem specDecl_keep {S : Std.HashSet Name} {T : Table} {P : IProg} {d : Decl .impure} (h : S.contains d.name = true) : specDecl S T P d = d := by
  obtain ⟨_, v, _⟩ := d
  cases v with
  | code b => simp only [specDecl, h, Bool.not_true, specC_off]
  | extern _ => rfl

/-! ## The copies -/

/-- The variable for the field `i` of the form that `x` has. -/
def sub (x : FVarId) (i : Nat) : FVarId := ⟨.num (.str x.name "_sp") i⟩

/-- The variables for the fields `i, i+1, …`, as arguments. -/
def subs (x : FVarId) : Nat → List Pat → List Ar
  | _, [] => []
  | i, _ :: ps => .fvar (sub x i) :: subs x (i + 1) ps

mutual
/-- The variables of the open places of the form that `x` has. -/
def holes : Pat → FVarId → List FVarId
  | .any, x => [x]
  | .pap _ ps, x => holesL ps x 0
  | .ctor _ ps, x => holesL ps x 0
def holesL : List Pat → FVarId → Nat → List FVarId
  | [], _, _ => []
  | p :: ps, x, i => holes p (sub x i) ++ holesL ps x (i + 1)
end

mutual
/-- All variables that the open places and `lets` bind. -/
def binds : Pat → FVarId → List FVarId
  | .any, x => [x]
  | .pap _ ps, x => x :: bindsL ps x 0
  | .ctor _ ps, x => x :: bindsL ps x 0
def bindsL : List Pat → FVarId → Nat → List FVarId
  | [], _, _ => []
  | p :: ps, x, i => binds p (sub x i) ++ bindsL ps x (i + 1)
end

def objLet (x : FVarId) (v : LV) : LetDecl .impure :=
  { fvarId := x, binderName := x.name, type := ImpureType.object, value := v }

mutual
/-- `x` built from the variables of its open places, before `k`. -/
def lets : Pat → FVarId → Cd → Cd
  | .any, _, k => k
  | .pap f ps, x, k => letsL ps x 0 (.let (objLet x (.pap f (subs x 0 ps).toArray)) k)
  | .ctor i ps, x, k => letsL ps x 0 (.let (objLet x (.ctor i (subs x 0 ps).toArray)) k)
def letsL : List Pat → FVarId → Nat → Cd → Cd
  | [], _, _, k => k
  | p :: ps, x, i, k => lets p (sub x i) (letsL ps x (i + 1) k)
end

def holesPs : List Pat → List FVarId → List FVarId
  | p :: ps, x :: xs => holes p x ++ holesPs ps xs
  | _, _ => []

def bindsPs : List Pat → List FVarId → List FVarId
  | p :: ps, x :: xs => binds p x ++ bindsPs ps xs
  | _, _ => []

def letsPs : List Pat → List FVarId → Cd → Cd
  | p :: ps, x :: xs, k => lets p x (letsPs ps xs k)
  | _, _, k => k

/-- The parameters of the copy. A parameter of `d` that stays keeps its type; the others have the type `object`, which every type
of λpure can be read as. -/
def copyParams (d : Decl .impure) (pats : List Pat) : Array (Param .impure) :=
  ((holesPs pats (declParams d)).map fun x =>
    match d.params.find? (·.fvarId == x) with
    | some p => p
    | none => { fvarId := x, binderName := x.name, type := ImpureType.object, borrow := false }).toArray

/-- **The copy of `d` for the forms `e.pats`**, before the rewriting. -/
def copyDecl (d : Decl .impure) (e : Entry) : Decl .impure :=
  { d with name := e.name, params := copyParams d e.pats, value := match d.value with
    | .code b => .code (letsPs e.pats (declParams d) b)
    | v => v }

/-! ## What the pass checks -/

mutual
/-- The partial applications of the form are partial, and its constructors have all fields. -/
def okPat (ar : Name → Option Nat) : Pat → Bool
  | .any => true
  | .pap f ps => (match ar f with
    | some n => decide (ps.length < n)
    | none => false) && okPats ar ps
  | .ctor i ps => ps.length == i.size && okPats ar ps
def okPats (ar : Name → Option Nat) : List Pat → Bool
  | [] => true
  | p :: ps => okPat ar p && okPats ar ps
end

def nodup : List FVarId → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodup xs

/-- **The condition on an entry**: the function has a body, the forms are well formed and as many as its parameters, the variables of
the copy are distinct, and the name of the copy is new (`arity?` is `none` at a name without a meaning in the program). -/
def okEntry (P : IProg) (e : Entry) : Bool :=
  (match P.decl? e.fn with
    | some d => (match d.value with
        | .code _ => true
        | .extern _ => false) &&
      e.pats.length == d.params.size && nodup (bindsPs e.pats (declParams d))
    | none => false) &&
  okPats P.arity? e.pats && (P.arity? e.name).isNone

/-- The entries that satisfy the condition; of two with the same name the last. -/
def okTable (P : IProg) (T : Table) : Table :=
  (T.filter (okEntry P)).foldr (fun e l => if l.any (·.name == e.name) then l else e :: l) []

/-- The declarations of the copies. -/
def copies (ds : Array (Decl .impure)) (T : Table) : List (Decl .impure) :=
  T.filterMap fun e => (ds.find? (·.name == e.fn)).map fun d => copyDecl d e

/-- **The program with the copies of the table `T`**, for any `T`. The functions of `S` stay as they are, for any `S`. -/
def specWith (S : Std.HashSet Name) (T : Table) (P : IProg) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let T := okTable P T
  (ds ++ (copies ds T).toArray).map (specDecl S T P)

end Middle.Inline.Spec
