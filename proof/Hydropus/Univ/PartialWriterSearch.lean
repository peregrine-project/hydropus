import Hydropus.Univ.PartialCertProg

/-!
# A program that finds derivations in the bound

It writes certificates for `PartialCert.lean`. **Nothing is proved about it**: the tests there check its output, and their proofs hold for each such
program. Only the tests import this file. It infers the type of each reduct again, so it uses no substitution lemma. Judgements are found by their hash.
With `lem` the premises on the type and the value of a constant, and on a closed type, are taken as given (`given`): `EnvP` and weakening give them.
-/

set_option autoImplicit false
set_option Elab.async false

open Metalean

namespace Pm.Metalean.StructSemantics.Cert

variable {ζ : Sigs} {ℓ : ℕ} {E : Env ζ}

open NaturalModel.E4.Gen
open EraseProof.Test.NVL (mN)

namespace Gen

abbrev H := UInt64

def mixL (l : List H) : H := l.foldl mixHash 7

def levH (l : Level ℓ) : H :=
  mixL (hash (l.eval fun _ => 0) :: hash (l.eval fun _ => 1) :: hash (l.eval fun i => i.val + 2) :: hash (l.eval fun i => 2 ^ i.val) ::
    (List.finRange ℓ).map fun i => hash (l.eval fun j => if i = j then 3 else 0))

/-- Results of `force`, at a place given by the address of the term. An entry holds its term, so the address is not used again while it is there. A
table that grows would be copied at each change, since other threads see it. -/
initialize seen : Array (IO.Ref (Option (NonScalar × NonScalar))) ← (Array.range 262143).mapM fun _ => IO.mkRef none

/-- One copy of the terms and contexts with a hash, over a signature (`share`). -/
initialize canon : Array (IO.Ref (Option (NonScalar × H × NonScalar))) ← (Array.range 262143).mapM fun _ => IO.mkRef none

@[noinline] unsafe def shareImpl {α : Type} (ζ : Sigs) (k : H) (x : α) : α := unsafeBaseIO do
  -- writers that run at the same time have signatures at different addresses, and use other places
  let some s := canon[(mixL [k, (ptrAddrUnsafe ζ).toUInt64]).toNat % 262143]? | return x
  if let some (z, k', y) ← s.get then
    if ptrAddrUnsafe z == ptrAddrUnsafe ζ && k' == k then return unsafeCast y
  s.set (some (unsafeCast ζ, k, unsafeCast x))
  return x

/-- `x`, or the copy of it that was made first: equal things over a signature have one hash `k`, and the checker compares addresses first (`eqP`). -/
@[implemented_by shareImpl] def share {α : Type} (_ : Sigs) (_ : H) (x : α) : α := x

@[noinline] unsafe def memoImpl {n : ℕ} (e : Expr ζ ℓ n) (f : Unit → Expr ζ ℓ n × H) : Expr ζ ℓ n × H := unsafeBaseIO do
  let some r := seen[(ptrAddrUnsafe e >>> 3).toNat % 262143]? | return f ()
  if let some (a, x) ← r.get then
    if ptrAddrUnsafe a == ptrAddrUnsafe e then return unsafeCast x
  let x := f ()
  let x := share ζ (mixL [x.2, n.toUInt64, ℓ.toUInt64]) x
  r.set (some (unsafeCast e, unsafeCast x))
  if let some r := seen[(ptrAddrUnsafe x.1 >>> 3).toNat % 262143]? then r.set (some (unsafeCast x.1, unsafeCast x))
  return x

/-- `f ()`, which depends on `e` only; it is computed once for each `e` in the memory. -/
@[implemented_by memoImpl] def memo {n : ℕ} (_ : Expr ζ ℓ n) (f : Unit → Expr ζ ℓ n × H) : Expr ζ ℓ n × H := f ()

/-- The hash, and a copy in which the functions are arrays. -/
partial def force {n : ℕ} (e : Expr ζ ℓ n) : Expr ζ ℓ n × H := memo e fun _ => match e with
  | .var v => (.var v, mixL [1, hash v.val])
  | .sort l => (.sort l, mixL [2, levH l])
  | .const η ls => let x := levs ls; (.const η x.1, mixL [3, hash η.position, x.2])
  | .ind η s ls ps is => let x := levs ls; let p := exps ps; let i := exps is
    (.ind η s x.1 p.1 i.1, mixL [4, hash η.position, hash s.val, x.2, p.2, i.2])
  | .ctor η s c ls ps fs rs => let x := levs ls; let p := exps ps; let f := exps fs; let r := exps rs
    (.ctor η s c x.1 p.1 f.1 r.1, mixL [5, hash η.position, hash s.val, hash c.val, x.2, p.2, f.2, r.2])
  | .recr η s ls l ps ms cs is a =>
    let x := levs ls; let p := exps ps; let m := exps ms; let i := exps is; let a := force a
    let c : Array (Array (Expr ζ ℓ n × H)) := Array.ofFn fun t => Array.ofFn fun c => force (cs t c)
    (.recr η s x.1 l p.1 m.1 (fun t k => ((c.getD t.val #[]).getD k.val (default, 0)).1) i.1 a.1,
      mixL [6, hash η.position, hash s.val, x.2, levH l, p.2, m.2, mixL (c.toList.map fun r => mixL (r.toList.map (·.2))), i.2, a.2])
  | .quot η l a r => let a := force a; let r := force r; (.quot η l a.1 r.1, mixL [7, levH l, a.2, r.2])
  | .quotMk η l a r x => let a := force a; let r := force r; let x := force x; (.quotMk η l a.1 r.1 x.1, mixL [8, levH l, a.2, r.2, x.2])
  | .quotLift η l l' a r b f h x =>
    let a := force a; let r := force r; let b := force b; let f := force f; let h := force h; let x := force x
    (.quotLift η l l' a.1 r.1 b.1 f.1 h.1 x.1, mixL [9, levH l, levH l', a.2, r.2, b.2, f.2, h.2, x.2])
  | .quotInd η l a r b f x =>
    let a := force a; let r := force r; let b := force b; let f := force f; let x := force x
    (.quotInd η l a.1 r.1 b.1 f.1 x.1, mixL [10, levH l, a.2, r.2, b.2, f.2, x.2])
  | .app f a => let f := force f; let a := force a; (.app f.1 a.1, mixL [11, f.2, a.2])
  | .lam t e => let t := force t; let e := force e; (.lam t.1 e.1, mixL [12, t.2, e.2])
  | .forallE t e => let t := force t; let e := force e; (.forallE t.1 e.1, mixL [13, t.2, e.2])
  | .letE t v e => let t := force t; let v := force v; let e := force e; (.letE t.1 v.1 e.1, mixL [14, t.2, v.2, e.2])
where
  levs {k : ℕ} (ls : Fin k → Level ℓ) : (Fin k → Level ℓ) × H :=
    let a := Array.ofFn ls
    (fun i => a.getD i.val .zero, mixL (a.toList.map levH))
  exps {n k : ℕ} (es : Fin k → Expr ζ ℓ n) : (Fin k → Expr ζ ℓ n) × H :=
    let a := Array.ofFn fun i => force (es i)
    (fun i => (a.getD i.val (default, 0)).1, mixL (a.toList.map (·.2)))

/-- A context with its hash. -/
structure HC (ζ : Sigs) (ℓ n : ℕ) where
  Γ : Ctx ζ ℓ 0 n
  h : H

def HC.nil : HC ζ ℓ 0 := ⟨.nil, 17⟩
def HC.snoc {n : ℕ} (Γ : HC ζ ℓ n) (t : Expr ζ ℓ n) : HC ζ ℓ (n + 1) :=
  let t := force t
  let h := mixL [15, Γ.h, t.2]
  ⟨share ζ (mixL [h, n.toUInt64, ℓ.toUInt64]) (Γ.Γ.snoc t.1), h⟩

def lastH (h : H) : {a b : ℕ} → Ctx ζ ℓ a b → H
  | _, _, .nil => h
  | _, _, .snoc _ t => mixL [15, h, (force t).2]

/-- The hash of a judgement in `Γ`, or in `Γ` with one more entry. -/
def jdH {n : ℕ} (Γ : HC ζ ℓ n) (j : Jd ζ ℓ) : H :=
  let c := if j.n = n then Γ.h else lastH Γ.h j.Γ
  mixL [16, c, (force j.a).2, (force j.b).2, (force j.t).2]

structure St (E : Env ζ) (ℓ : ℕ) where
  steps : Array (Step E ℓ × List (Bool × ℕ)) := #[]
  given : Array (Jd ζ ℓ) := #[]
  /-- The place of a judgement: `true` for those in `given`. -/
  pos : Std.HashMap H (Bool × ℕ) := {}
  inf : Std.HashMap H (Σ n, Expr ζ ℓ n) := {}
  red : Std.HashMap H (Σ n, Expr ζ ℓ n) := {}
  bad : Std.HashSet H := {}
  fuel : ℕ := 0
  lem : Bool := false

abbrev G (E : Env ζ) (ℓ : ℕ) := ExceptT String (StateM (St E ℓ))

instance {α : Type} : Inhabited (G E ℓ α) := ⟨throw "empty"⟩

def Step.name : Step E ℓ → String
  | .var .. => "var" | .symm .. => "symm" | .trans .. => "trans" | .sort .. => "sort" | .const .. => "const" | .ind .. => "ind"
  | .ctor .. => "ctor" | .recr .. => "recr" | .app .. => "app" | .lam .. => "lam" | .pi .. => "pi" | .conv .. => "conv"
  | .beta .. => "beta" | .zeta .. => "zeta" | .eta .. => "eta" | .etaStruct .. => "etaStruct" | .proofIrrel .. => "proofIrrel"
  | .iota .. => "iota" | .quot .. => "quot" | .quotMk .. => "quotMk" | .quotLift .. => "quotLift" | .quotInd .. => "quotInd"
  | .quotIota .. => "quotIota" | .delta .. => "delta"

def tick : G E ℓ Unit := do
  let s ← get
  if s.fuel = 0 then throw "fuel"
  set { s with fuel := s.fuel - 1 }

section
variable {n : ℕ} (Γ : HC ζ ℓ n)

def has (j : Jd ζ ℓ) : G E ℓ Bool := do return (← get).pos.contains (jdH Γ j)

def give (j : Jd ζ ℓ) : G E ℓ Unit := do
  let h := jdH Γ j
  unless (← get).pos.contains h do modify fun s => { s with pos := s.pos.insert h (true, s.given.size), given := s.given.push j }

def emit (s : Step E ℓ) : G E ℓ Unit := do
  let h := jdH Γ s.concl
  if (← get).pos.contains h then return
  let mut is := []
  for j in s.prems do
    match (← get).pos[jdH Γ j]? with
    | some i => is := i :: is
    | none => throw s!"{Step.name s}: premise {is.length}"
  let is' := is
  modify fun st => { st with pos := st.pos.insert h (false, st.steps.size), steps := st.steps.push (s, is'.reverse) }

def same {m : ℕ} (a b : Expr ζ ℓ m) : Bool := (force a).2 == (force b).2

/-- `a ≡ b : t` and `b ≡ c : t` give `a ≡ c : t`. -/
def tr (a b c t : Expr ζ ℓ n) : G E ℓ Unit := do
  if same a b || same b c then return
  emit Γ (.trans Γ.Γ a b c t)

def sy (a b t : Expr ζ ℓ n) : G E ℓ Unit := do
  unless same a b do emit Γ (.symm Γ.Γ a b t)

end

def attempt (x : G E ℓ Unit) : G E ℓ Bool := do
  try x; return true catch _ => return false

/-- The constant that `delta` can unfold at the head of a term. -/
def headDef {n : ℕ} : Expr ζ ℓ n → Option ℕ
  | .const (kind := .def) η _ => some η.position
  | .app f _ => headDef f
  | _ => none

mutual

/-- The type of `e`, with its derivation. -/
partial def infer {n : ℕ} (Γ : HC ζ ℓ n) (e : Expr ζ ℓ n) : G E ℓ (Expr ζ ℓ n) := do
  let (e, h) := force e
  let k := mixL [Γ.h, h]
  if let some ⟨m, t⟩ := (← get).inf[k]? then
    if hm : m = n then return hm ▸ t
  tick
  let (t, _) := force (← match e with
    | .letE t v b => do
      let l₁ ← sortOf Γ t
      check Γ v t
      let r ← infer Γ (b.inst v)
      let l₂ ← sortOf Γ r
      emit Γ (.zeta Γ.Γ l₁ l₂ t v r b)
      emit Γ (.symm Γ.Γ (.letE t v b) (b.inst v) r)
      emit Γ (.trans Γ.Γ (.letE t v b) (b.inst v) (.letE t v b) r)
      return r
    | e => rule Γ e e)
  modify fun s => { s with inf := s.inf.insert k ⟨n, t⟩ }
  return t

partial def sortOf {n : ℕ} (Γ : HC ζ ℓ n) (t : Expr ζ ℓ n) : G E ℓ (Level ℓ) := do
  let s ← infer Γ t
  match s with
  | .sort l => return l
  | s =>
    match ← whnf Γ s with
    | .sort l =>
      let l' ← sortOf Γ s
      castJ Γ s (.sort l) (← infer Γ s) (.sort l')
      emit Γ (.conv Γ.Γ l' t t s (.sort l))
      return l
    | _ => throw "not a type"

/-- From `a ≡ b : t` to `a ≡ b : t'`. -/
partial def castJ {n : ℕ} (Γ : HC ζ ℓ n) (a b t t' : Expr ζ ℓ n) : G E ℓ Unit := do
  if same t t' then return
  if ← has Γ ⟨Γ.Γ, a, b, t'⟩ then return
  let l ← sortOf Γ t
  unless ← has Γ ⟨Γ.Γ, t, t', .sort l⟩ do
    let l' ← sortOf Γ t'
    unless l = l' do throw "levels of types"
    isDefEq Γ t t' (.sort l)
  emit Γ (.conv Γ.Γ l a b t t')

partial def check {n : ℕ} (Γ : HC ζ ℓ n) (a t : Expr ζ ℓ n) : G E ℓ Unit := do
  if ← has Γ (.ty Γ.Γ a t) then return
  castJ Γ a a (← infer Γ a) t

/-- `a ≡ b : t`, with the types of both. -/
partial def eqAt {n : ℕ} (Γ : HC ζ ℓ n) (a b t : Expr ζ ℓ n) : G E ℓ Unit := do
  if ← has Γ ⟨Γ.Γ, a, b, t⟩ then return
  check Γ a t
  unless same a b do
    check Γ b t
    isDefEq Γ a b t

/-- `f ≡ g : t` as functions: the domain and the codomain. -/
partial def asPi {n : ℕ} (Γ : HC ζ ℓ n) (f t : Expr ζ ℓ n) : G E ℓ (Expr ζ ℓ n × Expr ζ ℓ (n + 1)) := do
  match ← whnf Γ t with
  | .forallE A B =>
    castJ Γ f f t (.forallE A B)
    return (A, B)
  | _ => throw "not a function"

/-- The congruence rule for the roots of `a` and `b`; the type of the conclusion. With `a = b` it is the rule for the type. -/
partial def rule {n : ℕ} (Γ : HC ζ ℓ n) (a b : Expr ζ ℓ n) : G E ℓ (Expr ζ ℓ n) := do
  let bad {α : Type} : G E ℓ α := throw "different heads"
  match a, b with
  | .var v, .var w => do
    if v ≠ w then bad
    let t := Γ.Γ.get v
    let l ← sortOf Γ t
    emit Γ (.var Γ.Γ v l)
    return t
  | .sort l, .sort l' => do
    if l ≠ l' then bad
    emit Γ (.sort Γ.Γ l)
    return .sort (.succ l)
  | .const η ls, b => do
    unless same (.const η ls) b do bad
    let t := (E.get η).constType.instL ls
    let l ← sortOf .nil t
    if (← get).lem then give Γ (.ty Γ.Γ t.wkClosed (.sort l)) else discard <| check Γ t.wkClosed (.sort l)
    emit Γ (.const Γ.Γ η ls l)
    return t.wkClosed
  | .ind (ι := ι) η s ls ps is, .ind (ι := ι') η' s' ls' ps' is' => do
    if η.position ≠ η'.position then bad
    if h : ι' = ι then
      let ps' : Fin ι.nparams → Expr ζ ℓ n := fun i => ps' (i.cast (by rw [h]))
      if hs : s'.val = s.val then
        let is' : Fin (ι.nindices s) → Expr ζ ℓ n := fun i => is' (i.cast (by subst h; rw [Fin.ext hs]))
        unless (List.finRange ι.nlevels).all fun i => ls i = ls' (i.cast (by rw [h])) do bad
        let D := (E.get η).block
        for p in List.finRange ι.nparams do eqAt Γ (ps p) (ps' p) (D.paramType ls ps p)
        for i in List.finRange (ι.nindices s) do eqAt Γ (is i) (is' i) (D.indexType ls s ps is i)
        emit Γ (.ind Γ.Γ η s ls ps ps' is is')
        return .sort (D.level.inst ls)
      else bad
    else bad
  | .ctor (ι := ι) η s c ls ps fs rs, .ctor (ι := ι') η' s' c' ls' ps' fs' rs' => do
    if η.position ≠ η'.position then bad
    if h : ι' = ι then
      let ps' : Fin ι.nparams → Expr ζ ℓ n := fun i => ps' (i.cast (by rw [h]))
      if hs : s'.val = s.val then
       if hc : c'.val = c.val then
        have hC : (ι'.ctors s' c').nfields = (ι.ctors s c).nfields ∧ (ι'.ctors s' c').nrecFields = (ι.ctors s c).nrecFields := by
          subst h; obtain rfl := Fin.ext hs; obtain rfl := Fin.ext hc; exact ⟨rfl, rfl⟩
        let fs' : Fin (ι.ctors s c).nfields → Expr ζ ℓ n := fun i => fs' (i.cast hC.1.symm)
        let rs' : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n := fun i => rs' (i.cast hC.2.symm)
        unless (List.finRange ι.nlevels).all fun i => ls i = ls' (i.cast (by rw [h])) do bad
        let D := (E.get η).block
        let C := D.ctors s c
        for p in List.finRange ι.nparams do eqAt Γ (ps p) (ps' p) (D.paramType ls ps p)
        let mut fl := #[]
        for f in List.finRange (ι.ctors s c).nfields do
          let t := C.ordinaryFieldExpr ls ps fs f
          let l ← sortOf Γ t
          eqAt Γ (fs f) (fs' f) t
          eqAt Γ t (C.ordinaryFieldExpr ls ps' fs' f) (.sort l)
          fl := fl.push l
        let mut rl := #[]
        for f in List.finRange (ι.ctors s c).nrecFields do
          let t := C.recursiveFieldExpr η ls ps fs f
          let l ← sortOf Γ t
          eqAt Γ (rs f) (rs' f) t
          eqAt Γ t (C.recursiveFieldExpr η ls ps' fs' f) (.sort l)
          rl := rl.push l
        let t : Expr ζ ℓ n := .ind η s ls ps (C.targetIndex ls ps fs)
        eqAt Γ t (.ind η s ls ps' (C.targetIndex ls ps' fs')) (.sort (D.level.inst ls))
        let fl' := fl
        let rl' := rl
        emit Γ (.ctor Γ.Γ η s c ls ps ps' fs fs' rs rs' (fun i => fl'.getD i.val .zero) fun i => rl'.getD i.val .zero)
        return t
       else bad
      else bad
    else bad
  | .recr (ι := ι) η s ls l ps ms cs is x, .recr (ι := ι') η' s' ls' l' ps' ms' cs' is' x' => do
    if η.position ≠ η'.position || l ≠ l' then bad
    if h : ι' = ι then
      let ps' : Fin ι.nparams → Expr ζ ℓ n := fun i => ps' (i.cast (by rw [h]))
      let ms' : Fin ι.nsorts → Expr ζ ℓ n := fun i => ms' (i.cast (by rw [h]))
      let cs' : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n := fun t c => cs' (t.cast (by rw [h])) (c.cast (by subst h; rfl))
      if hs : s'.val = s.val then
        let is' : Fin (ι.nindices s) → Expr ζ ℓ n := fun i => is' (i.cast (by subst h; rw [Fin.ext hs]))
        unless (List.finRange ι.nlevels).all fun i => ls i = ls' (i.cast (by rw [h])) do bad
        let D := (E.get η).block
        if hl : D.RecAllowed l then
          for p in List.finRange ι.nparams do eqAt Γ (ps p) (ps' p) (D.paramType ls ps p)
          for t in List.finRange ι.nsorts do eqAt Γ (ms t) (ms' t) (D.motiveType η ls ps l t)
          for i in List.finRange (ι.nindices s) do eqAt Γ (is i) (is' i) (D.indexType ls s ps is i)
          eqAt Γ x x' (.ind η s ls ps is)
          for t in List.finRange ι.nsorts do
            for c in List.finRange (ι.nctors t) do eqAt Γ (cs t c) (cs' t c) (D.caseFnType η ls ps ms t c)
          let r := Inductive.motiveResult (ms s) is x
          eqAt Γ r (Inductive.motiveResult (ms' s) is' x') (.sort l)
          emit Γ (.recr Γ.Γ η s ls l ps ps' ms ms' cs cs' is is' x x' hl)
          return r
        else throw "elimination"
      else bad
    else bad
  | .app f x, .app f' x' => do
    let (A, B) ← asPi Γ f (← infer Γ f)
    eqAt Γ f f' (.forallE A B)
    let l₁ ← sortOf Γ A
    let l₂ ← sortOf (Γ.snoc A) B
    eqAt Γ x x' A
    eqAt Γ (B.inst x) (B.inst x') (.sort l₂)
    emit Γ (.app Γ.Γ l₁ l₂ f f' x x' A B)
    return B.inst x
  | .lam t e, .lam t' e' => do
    let l₁ ← sortOf Γ t
    eqAt Γ t t' (.sort l₁)
    let T ← infer (Γ.snoc t) e
    let l₂ ← sortOf (Γ.snoc t) T
    eqAt (Γ.snoc t) e e' T
    unless same t t' do
      check (Γ.snoc t') T (.sort l₂)
      eqAt (Γ.snoc t') e e' T
    emit Γ (.lam Γ.Γ l₁ l₂ t t' e e' T)
    return .forallE t T
  | .forallE t e, .forallE t' e' => do
    let l₁ ← sortOf Γ t
    eqAt Γ t t' (.sort l₁)
    let l₂ ← sortOf (Γ.snoc t) e
    eqAt (Γ.snoc t) e e' (.sort l₂)
    unless same t t' do eqAt (Γ.snoc t') e e' (.sort l₂)
    emit Γ (.pi Γ.Γ l₁ l₂ t t' e e')
    return .sort (.imax l₁ l₂)
  | .quot η l t r, .quot _ l' t' r' => do
    if l ≠ l' then bad
    eqAt Γ t t' (.sort l)
    eqAt Γ r r' (Quot.relType t)
    emit Γ (.quot Γ.Γ η l t t' r r')
    return .sort (.max .one l)
  | .quotMk η l t r x, .quotMk _ l' t' r' x' => do
    if l ≠ l' then bad
    eqAt Γ t t' (.sort l)
    eqAt Γ r r' (Quot.relType t)
    eqAt Γ x x' t
    emit Γ (.quotMk Γ.Γ η l t t' r r' x x')
    return .quot η l t r
  | .quotLift η l₁ l₂ t r b f h x, .quotLift _ l₁' l₂' t' r' b' f' h' x' => do
    if l₁ ≠ l₁' || l₂ ≠ l₂' then bad
    eqAt Γ t t' (.sort l₁)
    eqAt Γ r r' (Quot.relType t)
    eqAt Γ b b' (.sort l₂)
    eqAt Γ f f' (.forallE t b.wk)
    eqAt Γ h h' (Quot.compatType (E.get η).eqHead l₂ t r b f)
    eqAt Γ x x' (.quot η l₁ t r)
    emit Γ (.quotLift Γ.Γ η l₁ l₂ t t' r r' b b' f f' h h' x x')
    return b
  | .quotInd η l t r b f x, .quotInd _ l' t' r' b' f' x' => do
    if l ≠ l' then bad
    eqAt Γ t t' (.sort l)
    eqAt Γ r r' (Quot.relType t)
    eqAt Γ b b' (Quot.motiveType η l t r)
    eqAt Γ f f' (Quot.minorType η l t r b)
    eqAt Γ x x' (.quot η l t r)
    eqAt Γ (.app b x) (.app b' x') .prop
    emit Γ (.quotInd Γ.Γ η l t t' r r' b b' f f' x x')
    return .app b x
  | _, _ => bad

/-- `whnf` without `delta` at the head: `a ≡ b : infer a`. -/
partial def whnfCore {n : ℕ} (Γ : HC ζ ℓ n) (a : Expr ζ ℓ n) : G E ℓ (Expr ζ ℓ n) := loop Γ a 0 (stepCore Γ)

partial def whnf {n : ℕ} (Γ : HC ζ ℓ n) (a : Expr ζ ℓ n) : G E ℓ (Expr ζ ℓ n) := loop Γ a 1 fun a => do
  match ← stepCore Γ a with
  | some b => return b
  | none => if (headDef a).isSome then delta Γ a else return none

partial def loop {n : ℕ} (Γ : HC ζ ℓ n) (a : Expr ζ ℓ n) (tag : H) (step : Expr ζ ℓ n → G E ℓ (Option (Expr ζ ℓ n))) :
    G E ℓ (Expr ζ ℓ n) := do
  match a with
  | .sort _ | .forallE _ _ | .lam _ _ | .ind .. | .ctor .. | .var _ => return a
  | _ => pure ()
  let (a, h) := force a
  let k := mixL [Γ.h, h, tag]
  if let some ⟨m, t⟩ := (← get).red[k]? then
    if hm : m = n then return hm ▸ t
  let t ← infer Γ a
  let mut cur := a
  for _ in [0:100000] do
    match ← step cur with
    | none => break
    | some b =>
      let (b, _) := force b
      let c := cur
      castJ Γ c b (← infer Γ c) t
      tr Γ a c b t
      cur := b
  let r := cur
  modify fun s => { s with red := s.red.insert k ⟨n, r⟩ }
  return r

/-- Unfolds the constant at the head. -/
partial def delta {n : ℕ} (Γ : HC ζ ℓ n) (a : Expr ζ ℓ n) : G E ℓ (Option (Expr ζ ℓ n)) := do
  tick
  match a with
  | .const (kind := .def) η ls =>
    let t := (E.get η).constType.instL ls
    let v := (E.get η).defValue.instL ls
    let l ← sortOf .nil t
    if (← get).lem then
      give Γ (.ty Γ.Γ t.wkClosed (.sort l))
      give Γ (.ty Γ.Γ v.wkClosed t.wkClosed)
    else
      check Γ t.wkClosed (.sort l)
      check Γ v.wkClosed t.wkClosed
    emit Γ (.delta Γ.Γ η ls l)
    return some v.wkClosed
  | .app f x => match ← delta Γ f with
    | some f' => some <$> appFn Γ f f' x
    | none => return none
  | _ => return none

/-- From `f ≡ f' : infer f` to `f x ≡ f' x`. -/
partial def appFn {n : ℕ} (Γ : HC ζ ℓ n) (f f' x : Expr ζ ℓ n) : G E ℓ (Expr ζ ℓ n) := do
  let t ← infer Γ f
  let (A, B) ← asPi Γ f t
  castJ Γ f f' t (.forallE A B)
  discard <| infer Γ (.app f x)
  emit Γ (.app Γ.Γ (← sortOf Γ A) (← sortOf (Γ.snoc A) B) f f' x x A B)
  return .app f' x

/-- One step at the head: `a ≡ b : infer a`. -/
partial def stepCore {n : ℕ} (Γ : HC ζ ℓ n) (a : Expr ζ ℓ n) : G E ℓ (Option (Expr ζ ℓ n)) := do
  tick
  match a with
  | .letE t v b => do
    discard <| infer Γ (.letE t v b)
    return some (b.inst v)
  | .app (.lam t e) x => do
    discard <| infer Γ (.app (.lam t e) x)
    let T ← infer (Γ.snoc t) e
    let l₁ ← sortOf Γ t
    let l₂ ← sortOf (Γ.snoc t) T
    check Γ x t
    check Γ (T.inst x) (.sort l₂)
    check Γ (e.inst x) (T.inst x)
    emit Γ (.beta Γ.Γ l₁ l₂ x t e T)
    return some (e.inst x)
  | .app f x => do
    let f' ← whnfCore Γ f
    if same f f' then return none
    some <$> appFn Γ f f' x
  | .quotLift η l₁ l₂ t r b f h x => do
    match ← whnf Γ x with
    | .quotMk _ _ _ _ y =>
      discard <| infer Γ (.quotLift η l₁ l₂ t r b f h x)
      let y' : Expr ζ ℓ n := .quotMk η l₁ t r y
      eqAt Γ x y' (.quot η l₁ t r)
      discard <| rule Γ (.quotLift η l₁ l₂ t r b f h x) (.quotLift η l₁ l₂ t r b f h y')
      check Γ (.quotLift η l₁ l₂ t r b f h y') b
      check Γ y t
      check Γ (.app f y) b
      emit Γ (.quotIota Γ.Γ η l₁ l₂ t r b f h y)
      tr Γ (.quotLift η l₁ l₂ t r b f h x) (.quotLift η l₁ l₂ t r b f h y') (.app f y) b
      return some (.app f y)
    | _ => return none
  | .recr (ι := ι) η s ls l ps ms cs is x => do
    let D := (E.get η).block
    if hL : D.LargeElim then
      let a : Expr ζ ℓ n := .recr η s ls l ps ms cs is x
      let T ← infer Γ a
      let I : Expr ζ ℓ n := .ind η s ls ps is
      let fire (c : Fin (ι.nctors s)) (fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) (rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
          G E ℓ (Option (Expr ζ ℓ n)) := do
        eqAt Γ x (.ctor η s c ls ps fs rs) I
        let lhs := D.iotaLhs η ls l ps ms cs s c fs rs
        discard <| rule Γ a lhs
        let t := D.iotaType η ls ps ms s c fs rs
        check Γ t (.sort l)
        check Γ lhs t
        let rhs := D.iotaRhs η ls l ps ms cs s c fs rs
        check Γ rhs t
        discard <| infer Γ (.ctor η s c ls ps fs rs)
        emit Γ (.iota Γ.Γ η s c ls l ps ms cs fs rs hL)
        castJ Γ lhs rhs t T
        tr Γ a lhs rhs T
        return some rhs
      let str? := (List.finRange (ι.nctors s)).findSome? fun c => if h : D.IsStructure s c then some (PSigma.mk c h) else none
      if (D.level.inst ls : Level ℓ) = .zero then
        match str? with
        | some ⟨c, h⟩ => fire c (fun f => h.projTerm η ls ps f x) h.recursive
        | none =>
          if ι.nctors s ≠ 1 then return none
          for c in List.finRange (ι.nctors s) do
            if h : (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nrecFields = 0 then
              try return ← fire c (fun f => (h.1 ▸ f).elim0) (fun f => (h.2 ▸ f).elim0) catch _ => return none
          return none
      else
        match ← whnf Γ x with
        | .ctor (ι := ι') η' s' c' ls' ps' fs' rs' =>
          if h : ι' = ι then
            if hs : s'.val = s.val then
              if hc : c'.val < ι.nctors s then
                let c : Fin (ι.nctors s) := ⟨c'.val, hc⟩
                have hC : (ι'.ctors s' c').nfields = (ι.ctors s c).nfields ∧ (ι'.ctors s' c').nrecFields = (ι.ctors s c).nrecFields := by
                  subst h; obtain rfl := Fin.ext hs; exact ⟨rfl, rfl⟩
                fire c (fun f => fs' (f.cast hC.1.symm)) fun f => rs' (f.cast hC.2.symm)
              else throw "constructor"
            else throw "constructor"
          else throw "constructor"
        | x' => match str? with
          | some ⟨c, h⟩ =>
            if (List.finRange (ι.ctors s c).nfields).any fun f => same a (h.projTerm η ls ps f x) || same a (h.projTerm η ls ps f x') then
              if same x x' then return none
              else
                eqAt Γ x x' I
                let a' : Expr ζ ℓ n := .recr η s ls l ps ms cs is x'
                discard <| rule Γ a a'
                return some a'
            else
              let r : Expr ζ ℓ n := h.rebuildTerm η ls ps x
              check Γ x I
              check Γ r I
              for p in List.finRange ι.nparams do check Γ (ps p) (D.paramType ls ps p)
              emit Γ (.etaStruct Γ.Γ η s c ls ps is x h)
              sy Γ r x I
              fire c (fun f => h.projTerm η ls ps f x) h.recursive
          | none => return none
    else return none
  | _ => return none

/-- `a ≡ b : t`, for `a : t` and `b : t`. -/
partial def isDefEq {n : ℕ} (Γ : HC ζ ℓ n) (a b t : Expr ζ ℓ n) : G E ℓ Unit := do
  let (a, ha) := force a
  let (b, hb) := force b
  let (t, ht) := force t
  if ha == hb then check Γ a t; return
  if ← has Γ ⟨Γ.Γ, a, b, t⟩ then return
  if ← has Γ ⟨Γ.Γ, b, a, t⟩ then sy Γ b a t; return
  let k := mixL [Γ.h, ha, hb, ht]
  if (← get).bad.contains k then throw "not equal"
  tick
  try isDefEqCore Γ a b t catch e =>
    if e != "fuel" then modify fun s => { s with bad := s.bad.insert k }
    throw e

partial def isDefEqCore {n : ℕ} (Γ : HC ζ ℓ n) (a b t : Expr ζ ℓ n) : G E ℓ Unit := do
  unless t matches .sort _ do
    if (← sortOf Γ t) = .zero then
      check Γ a t
      check Γ b t
      emit Γ (.proofIrrel Γ.Γ t a b)
      return
  if ← attempt (do castJ Γ a b (← rule Γ a b) t) then return
  let next (a' b' : Expr ζ ℓ n) : G E ℓ Unit := do
    castJ Γ a a' (← infer Γ a) t
    castJ Γ b b' (← infer Γ b) t
    check Γ a t
    check Γ b t
    unless same a a' do
      sy Γ a a' t
      tr Γ a' a a' t
    unless same b b' do
      sy Γ b b' t
      tr Γ b' b b' t
    isDefEq Γ a' b' t
    tr Γ a a' b' t
    tr Γ a b' b t
  let a' ← whnfCore Γ a
  let b' ← whnfCore Γ b
  unless same a a' && same b b' do return ← next a' b'
  let da := headDef a
  let db := headDef b
  if da.isSome || db.isSome then
    let x := da.elim 0 (· + 1)
    let y := db.elim 0 (· + 1)
    let a' ← if x ≥ y then (do return (← delta Γ a).getD a) else pure a
    let b' ← if y ≥ x then (do return (← delta Γ b).getD b) else pure b
    return ← next a' b'
  -- η
  match ← whnf Γ t with
  | .forallE A B =>
    if (a matches .lam _ _) && (b matches .lam _ _) then throw "functions"
    unless (a matches .lam _ _) || (b matches .lam _ _) do throw "neutral functions"
    let P : Expr ζ ℓ n := .forallE A B
    let l₁ ← sortOf Γ A
    let l₂ ← sortOf (Γ.snoc A) B
    let ex (e : Expr ζ ℓ n) : G E ℓ (Expr ζ ℓ n) := do
      if e matches .lam _ _ then return e
      check Γ e P
      check (Γ.snoc A) A.wk (.sort l₁)
      check (Γ.snoc A) e.wk (.forallE A.wk (B.wkFrom n))
      emit Γ (.eta Γ.Γ l₁ l₂ e A B)
      let e' : Expr ζ ℓ n := .lam A (.app e.wk (.var (Fin.last n)))
      sy Γ e' e P
      return e'
    let a' ← ex a
    let b' ← ex b
    check Γ a P
    check Γ b P
    eqAt Γ a' b' P
    tr Γ a a' b' P
    tr Γ a b' b P
    castJ Γ a b P t
  | .ind (ι := ι) η s ls ps is =>
    let D := (E.get η).block
    match (List.finRange (ι.nctors s)).findSome? fun c => if h : D.IsStructure s c then some (PSigma.mk c h) else none with
    | none => throw "different values"
    | some ⟨c, h⟩ =>
      unless (a matches .ctor ..) || (b matches .ctor ..) || (ι.ctors s c).nfields = 0 do throw "neutral structures"
      if (a matches .ctor ..) && (b matches .ctor ..) then throw "structures"
      let P : Expr ζ ℓ n := .ind η s ls ps is
      let ex (e : Expr ζ ℓ n) : G E ℓ (Expr ζ ℓ n) := do
        if e matches .ctor .. then return e
        let r : Expr ζ ℓ n := h.rebuildTerm η ls ps e
        check Γ e P
        check Γ r P
        for p in List.finRange ι.nparams do check Γ (ps p) (D.paramType ls ps p)
        emit Γ (.etaStruct Γ.Γ η s c ls ps is e h)
        sy Γ r e P
        return r
      let a' ← ex a
      let b' ← ex b
      check Γ a P
      check Γ b P
      eqAt Γ a' b' P
      tr Γ a a' b' P
      tr Γ a b' b P
      castJ Γ a b P t
  | _ => throw "different values"

end

/-! ### Results -/

/-- A certificate, its start, and the steps that the goal uses. -/
structure Res (E : Env ζ) (ℓ : ℕ) where
  start : Array (Jd ζ ℓ)
  steps : List (Step E ℓ × List ℕ)

/-- Runs `x`, and keeps the steps that the judgements `js` use, which may depend on the value of `x`. -/
def resultOf {α : Type} (fuel : ℕ) (lem : Bool) (x : G E ℓ α) (js : α → List H) : Except String (α × Res E ℓ × ℕ) := do
  let (r, s) := (x.run { fuel, lem } : Except String α × St E ℓ)
  match r with
  | .error e => throw s!"{e} ({s.steps.size} steps)"
  | .ok y =>
    let js := js y
    let mut use := Array.replicate s.steps.size false
    let mut useG := Array.replicate s.given.size false
    for h in js do
      match s.pos[h]? with
      | some (false, i) => use := use.set! i true
      | some (true, i) => useG := useG.set! i true
      | none => throw "goal"
    for k in [0:s.steps.size] do
      let i := s.steps.size - 1 - k
      if use[i]! then
        if let some (_, is) := s.steps[i]? then
          for (g, j) in is do if g then useG := useG.set! j true else use := use.set! j true
    let mut start := #[]
    let mut numG := Array.replicate s.given.size 0
    for i in [0:s.given.size] do
      if useG[i]! then
        numG := numG.set! i start.size
        if let some j := s.given[i]? then start := start.push j
    let mut num := Array.replicate s.steps.size 0
    let mut out := #[]
    for i in [0:s.steps.size] do
      if use[i]! then
        num := num.set! i (start.size + out.size)
        if let some (st, is) := s.steps[i]? then
          out := out.push (st, is.map fun (g, j) => if g then numG[j]! else num[j]!)
    return (y, ⟨start, out.toList⟩, s.steps.size)

def result (fuel : ℕ) (lem : Bool) (x : G E ℓ Unit) (js : List H) : Except String (Res E ℓ × ℕ) := (resultOf fuel lem x fun _ => js).map (·.2)

/-- A certificate for `a : t` with no variables. -/
def certTy (fuel : ℕ) (lem : Bool) (a t : Expr ζ ℓ 0) : Except String (Res E ℓ × ℕ) :=
  result fuel lem (check .nil a t) (.cons (jdH .nil (.ty .nil a t)) .nil)

/-- What `TopOK` tests at the valuation `ν`: a level, or an instance of a head. -/
def top {n : ℕ} (ν : Param ℓ → ℕ) : Expr ζ ℓ n → ℕ × Option (ℕ × List ℕ)
  | .sort l => (l.eval ν, none)
  | .const η ls => (0, some (η.position, List.ofFn fun i => (ls i).eval ν))
  | .ind η _ ls _ _ => (0, some (η.position, List.ofFn fun i => (ls i).eval ν))
  | .ctor η _ _ ls _ _ _ => (0, some (η.position, List.ofFn fun i => (ls i).eval ν))
  | .recr η _ ls _ _ _ _ _ _ => (0, some (η.position, List.ofFn fun i => (ls i).eval ν))
  | .quotLift η _ l _ _ _ _ _ _ => (0, some (η.position, l.eval ν :: .nil))
  | _ => (0, none)

/-- The derivations that `BlockP` asks for. -/
def blockCert {ι : IndSig} (I : Inductive ζ ι) : G E ι.nlevels (List H) := do
  let tele {a : ℕ} (Γ₀ : HC ζ ι.nlevels a) : {b : ℕ} → Ctx ζ ι.nlevels a b → G E ι.nlevels (HC ζ ι.nlevels b × List H) :=
    let rec go : {b : ℕ} → Ctx ζ ι.nlevels a b → G E ι.nlevels (HC ζ ι.nlevels b × List H)
      | _, .nil => return (Γ₀, [])
      | _, .snoc Δ t => do
        let (Γ, js) ← go Δ
        let l ← sortOf Γ t
        return (Γ.snoc t, jdH Γ (.ty Γ.Γ t (.sort l)) :: js)
    go
  let (Γp, _) ← tele .nil I.params
  let mut js := []
  for s in List.finRange ι.nsorts do
    js := (← tele Γp (I.indices s)).2 ++ js
    for c in List.finRange (ι.nctors s) do
      let C := I.ctors s c
      let (Γf, k) ← tele Γp C.ordinaryTele
      js := k ++ js
      for v in List.finRange (ι.nparams + ι.nindices s) do
        let t := ((I.params ++ I.indices s).get v).subst (tgtSubst I s c)
        check Γf (tgtSubst I s c v) t
        js := jdH Γf (.ty Γf.Γ (tgtSubst I s c v) t) :: js
      for f in List.finRange (ι.ctors s c).nrecFields do
        let (Γr, k) ← tele Γf (C.recursive f).tele
        js := k ++ js
        for v in List.finRange (ι.nparams + ι.nindices ((ι.ctors s c).recursiveTarget f)) do
          let t := ((I.params ++ I.indices ((ι.ctors s c).recursiveTarget f)).get v).subst (srcSubst I s c f)
          check Γr (srcSubst I s c f v) t
          js := jdH Γr (.ty Γr.Γ (srcSubst I s c f v) t) :: js
  return js

def blockRes (fuel : ℕ) (lem : Bool) {ι : IndSig} (I : Inductive ζ ι) : Except String (Res E ι.nlevels × ℕ) := do
  let (r, s) := ((blockCert I).run { fuel, lem } : Except String (List H) × St E ι.nlevels)
  match r with
  | .ok js => result fuel lem (discard <| blockCert I) js
  | .error e => throw s!"{e} ({s.steps.size} steps)"

/-! ### An unverified `find` -/

def headAt : (ζ : Sigs) → (sig : Sig) → ℕ → Option (Head ζ sig)
  | .nil, _, _ => none
  | .snoc ζ s, sig, p =>
    if ζ.length = p then if h : s = sig then some (by subst h; exact .here) else none else (headAt ζ sig p).map .there

/-- The term in a prefix of the signature; an absent head gives `Prop`. -/
partial def lower (ζ' : Sigs) {n : ℕ} : Expr ζ ℓ n → Expr ζ' ℓ n
  | .var v => .var v
  | .sort l => .sort l
  | .const (kind := k) (nlevels := nl) η ls => (headAt ζ' (.const k nl) η.position).elim default fun η => .const η ls
  | .ind η s ls ps is => (headAt ζ' _ η.position).elim default fun η => .ind η s ls (fun i => lower ζ' (ps i)) fun i => lower ζ' (is i)
  | .ctor η s c ls ps fs rs => (headAt ζ' _ η.position).elim default fun η =>
    .ctor η s c ls (fun i => lower ζ' (ps i)) (fun i => lower ζ' (fs i)) fun i => lower ζ' (rs i)
  | .recr η s ls l ps ms cs is a => (headAt ζ' _ η.position).elim default fun η =>
    .recr η s ls l (fun i => lower ζ' (ps i)) (fun i => lower ζ' (ms i)) (fun t c => lower ζ' (cs t c)) (fun i => lower ζ' (is i)) (lower ζ' a)
  | .quot η l a r => (headAt ζ' _ η.position).elim default fun η => .quot η l (lower ζ' a) (lower ζ' r)
  | .quotMk η l a r x => (headAt ζ' _ η.position).elim default fun η => .quotMk η l (lower ζ' a) (lower ζ' r) (lower ζ' x)
  | .quotLift η l l' a r b f h x => (headAt ζ' _ η.position).elim default fun η =>
    .quotLift η l l' (lower ζ' a) (lower ζ' r) (lower ζ' b) (lower ζ' f) (lower ζ' h) (lower ζ' x)
  | .quotInd η l a r b f x => (headAt ζ' _ η.position).elim default fun η =>
    .quotInd η l (lower ζ' a) (lower ζ' r) (lower ζ' b) (lower ζ' f) (lower ζ' x)
  | .app f a => .app (lower ζ' f) (lower ζ' a)
  | .lam t e => .lam (lower ζ' t) (lower ζ' e)
  | .forallE t e => .forallE (lower ζ' t) (lower ζ' e)
  | .letE t v e => .letE (lower ζ' t) (lower ζ' v) (lower ζ' e)

/-- A certificate at the instances `us`; it adds the instances that it reaches. -/
def certAt (us : List (List ℕ)) (r : Except String (Res E ℓ × ℕ)) : StateT Adm (Except String) (List (Step E ℓ × List ℕ)) := do
  let (r, _) ← r
  let mut S : Std.HashSet (ℕ × List ℕ) := Std.HashSet.ofList (← get)
  let mut L ← get
  for (s, _) in r.steps do
    let j := s.concl
    for i in us do
      for (_, h) in [top (i.getD ·.val 0) j.a, top (i.getD ·.val 0) j.b, top (i.getD ·.val 0) j.t] do
        if let some h := h then
          unless S.contains h do
            S := S.insert h
            L := h :: L
  set L
  return r.steps

partial def findEnv (fuel : ℕ) (vals : ℕ → (nl : ℕ) → (ζ : Sigs) → Except String (Expr ζ nl 0)) :
    {ζ : Sigs} → (E : Env ζ) → StateT Adm (Except String) (EnvCert E)
  | _, .nil => return .nil
  | _, .snoc (ζ := ζ) E (.axiom _) => do
    unless (← at' ζ).isEmpty do throw s!"axiom at {ζ.length}"
    return .ax (← findEnv fuel vals E)
  | _, .snoc (ζ := ζ) E (.def t e) => do
    let us ← at' ζ
    let c ← if us.isEmpty then pure .nil else certAt us (certTy fuel false e t)
    return .defn (← findEnv fuel vals E) c
  | _, .snoc (ζ := ζ) E (.opaque (ℓ := nl) t) => do
    let us ← at' ζ
    if us.isEmpty then return .opaq (← findEnv fuel vals E) (.sort .zero) .nil
    let e ← vals ζ.length nl ζ
    let c ← certAt us (certTy fuel false e t)
    return .opaq (← findEnv fuel vals E) e c
  | _, .snoc (ζ := ζ) E (.inductive I) => do
    let us ← at' ζ
    let c ← if us.isEmpty then pure .nil else certAt us (blockRes fuel false I)
    return .ind (← findEnv fuel vals E) c
  | _, .snoc (ζ := ζ) E (.quot η) => do
    for u in ← at' ζ do modify fun L => if (η.position, u) ∈ L then L else (η.position, u) :: L
    return .quot (← findEnv fuel vals E)
where
  at' (ζ : Sigs) : StateT Adm (Except String) (List (List ℕ)) := do
    return (← get).filterMap fun x => if x.1 = ζ.length then some x.2 else none

open EraseProof.ProgModel.Gen in
/-- Certificates for `t ≡ u : a` and for the environment. The values of theorems and opaque constants are translated from `P`. The search first runs
`pre`, and uses the judgements that it leaves. -/
def find (fuel : ℕ) (P : List Lean.ConstantInfo) {ζ : Sigs} (E : Env ζ) (B : EraseProof.Binds ζ) (t u a : Expr ζ 0 0)
    (pre : G E 0 Unit := pure ()) : Except String (ProgCert E) := do
  let vals (p nl : ℕ) (ζ' : Sigs) : Except String (Expr ζ' nl 0) := do
    let here (ci : Lean.ConstantInfo) : Bool := match B ci.name with
      | some (.const η) => η.position == p
      | _ => false
    let some ci := P.find? here | throw s!"value at {p}"
    let some v := ci.value? (allowOpaque := true) | throw s!"value of {ci.name}"
    match EraseProof.ProgModel.trGen E B ci.levelParams (EraseProof.ProgModel.largeOf E B) (n := 0) .nil v with
    | some e => if h : ci.levelParams.length = nl then return h ▸ lower ζ' e else throw "levels"
    | none => throw s!"translation of {ci.name}"
  let us : List (List ℕ) := .cons .nil .nil
  let (main, L) ← (certAt us (result fuel false (do pre; eqAt .nil t u a) (.cons (jdH .nil ⟨.nil, t, u, a⟩) .nil))).run .nil
  let (env, L) ← (findEnv fuel vals E).run L
  return ⟨L, env, main⟩

/-- A proof of the equation `T` by reflexivity, with its certificates. `pre` gets the left side. -/
def findRefl (fuel : ℕ) (P : List Lean.ConstantInfo) {ζ : Sigs} (E : Env ζ) (B : EraseProof.Binds ζ) (T : Expr ζ 0 0)
    (pre : Expr ζ 0 0 → G E 0 Unit := fun _ => pure ()) : Except String (Expr ζ 0 0 × ProgCert E) := do
  let .ind (ι := ι) η s ls ps _ := T | throw "no equation"
  if h : 0 < ι.nctors s then
    let q : Expr ζ 0 0 := .ctor η s ⟨0, h⟩ ls ps (fun _ => .prop) fun _ => .prop
    return (q, ← find fuel P E B q q T (pre ((List.ofFn ps).getD 1 .prop)))
  else throw "no constructor"

/-- For the certificate of each entry: the number of premises of each step. -/
def lens : {ζ : Sigs} → {E : Env ζ} → EnvCert E → List (ℕ × Array ℕ)
  | _, _, .nil => .nil
  | _, _, .defn (ζ := ζ) c q => (ζ.length, (q.map (·.2.length)).toArray) :: lens c
  | _, _, .opaq (ζ := ζ) c _ q => (ζ.length, (q.map (·.2.length)).toArray) :: lens c
  | _, _, .ax c => lens c
  | _, _, .quot c => lens c
  | _, _, .ind (ζ := ζ) c q => (ζ.length, (q.map (·.2.length)).toArray) :: lens c

end Gen

end Pm.Metalean.StructSemantics.Cert
