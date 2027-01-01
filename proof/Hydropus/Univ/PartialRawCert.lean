import Hydropus.Univ.PartialTreeEnd

/-!
# Certificates as lists of numbers

`RawCert` holds a certificate as numbers: a table of terms with sharing, and the rule instances with places in that table. `RawCert.toCert` reads it
over any signature. It is total: a wrong number gives another certificate, which the test of `JCert.ok` then refuses. So nothing is proved about it.
It reads the 16 rules and the 9 kinds of terms that programs with recursion on `Nat` use, and levels that are numbers or `imax` of them.
-/

set_option autoImplicit false

open Metalean

namespace Pm.NaturalModel.E4.Gen.Raw

open Pm.Metalean.StructSemantics.Cert

variable {ζ : Sigs} {ℓ : ℕ}

/-- The head at a position. -/
def headAt : (ζ : Sigs) → ℕ → Option (Σ sig, Head ζ sig)
  | .nil, _ => none
  | .snoc ζ s, p => if ζ.length = p then some ⟨s, .here⟩ else (headAt ζ p).map fun x => ⟨x.1, .there x.2⟩

/-- The level with the value `n`. -/
def lev : ℕ → Level ℓ
  | 0 => .zero
  | n + 1 => .succ (lev n)

/-- The level with the code `n`: a number below 64, and for `64 (c + 1) + a` with the code `c` of `l`: `imax a l` if `a < 32`; for `a = 32, 33, 34` the
successor of `l`, and `max` and `imax` of the levels with the codes `d % 2 ^ w` and `d / 2 ^ w` for `c = 1024 d + w`; the parameter `a - 35` from there on. The
kernel compares levels as they are written, and the rule for `Π` gives an `imax`. The first argument bounds the depth. -/
def levF : ℕ → ℕ → Level ℓ
  | 0, _ => .zero
  | f + 1, n =>
    if n < 64 then lev n else
    let a := n % 64
    let c := n / 64 - 1
    if a < 32 then .imax (lev a) (levF f c) else if a = 32 then .succ (levF f c)
    else if a = 33 then .max (levF f (c / 1024 % 2 ^ (c % 1024))) (levF f (c / 1024 / 2 ^ (c % 1024)))
    else if a = 34 then .imax (levF f (c / 1024 % 2 ^ (c % 1024))) (levF f (c / 1024 / 2 ^ (c % 1024)))
    else if h : a - 35 < ℓ then .param ⟨a - 35, h⟩ else .zero

/-- The level with the code `n`, of depth at most 32. -/
def levC (n : ℕ) : Level ℓ := levF 32 n

/-- The terms read so far, the last one first. -/
abbrev Tab (ζ : Sigs) (ℓ : ℕ) := List (Σ n, Expr ζ ℓ n)

/-- The term at the place `i`, counted from the first one. -/
def at' (T : Tab ζ ℓ) (n i : ℕ) : Expr ζ ℓ n :=
  match T[T.length - 1 - i]? with
  | some ⟨m, e⟩ => if h : m = n then h ▸ e else .prop
  | none => .prop

/-- The terms at the places `xs`, from the place `k` of the list on. -/
def args (T : Tab ζ ℓ) (n : ℕ) (xs : List ℕ) (k : ℕ) {m : ℕ} : Fin m → Expr ζ ℓ n := fun i => at' T n (xs.getD (k + i.val) 0)

/-- The levels in the list `xs`. -/
def levs (xs : List ℕ) {m : ℕ} : Fin m → Level ℓ := fun i => levC (xs.getD i.val 0)

/-- The number `k` as an element of `Fin m`. -/
def fin? (m k : ℕ) : Option (Fin m) := if h : k < m then some ⟨k, h⟩ else none

/-- The number of constructors of the first `t` sorts. -/
def before (ι : IndSig) (t : ℕ) : ℕ := (((List.finRange ι.nsorts).take t).map ι.nctors).sum

/-- The parameters, motives and minor premises of a recursor, from the place `k` of the list on; `f` gets also the place after them. -/
def recAt {α : Type} (T : Tab ζ ℓ) (n : ℕ) (xs : List ℕ) (ι : IndSig) (k : ℕ) (f : (Fin ι.nparams → Expr ζ ℓ n) → (Fin ι.nsorts → Expr ζ ℓ n) →
    ((t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n) → ℕ → α) : α :=
  let q := k + ι.nparams
  let r := q + ι.nsorts
  f (args T n xs k) (args T n xs q) (fun t c => at' T n (xs.getD (r + before ι t.val + c.val) 0)) (r + before ι ι.nsorts)

/-- One term with `n` variables: its kind `k` and its parts `xs`. -/
def term (T : Tab ζ ℓ) (n k : ℕ) (xs : List ℕ) : Option (Expr ζ ℓ n) :=
  let x (i : ℕ) : ℕ := xs.getD i 0
  let e (i : ℕ) : Expr ζ ℓ n := at' T n (x i)
  let e' (i : ℕ) : Expr ζ ℓ (n + 1) := at' T (n + 1) (x i)
  match k with
  | 0 => (fin? n (x 0)).map .var
  | 1 => some (.sort (levC (x 0)))
  | 2 => match headAt ζ (x 0) with
    | some ⟨.const _ _, η⟩ => some (.const η (levs (xs.drop 1)))
    | _ => none
  | 3 => match headAt ζ (x 0) with
    | some ⟨.inductive ι, η⟩ => (fin? ι.nsorts (x 1)).map fun s =>
      .ind η s (levs (xs.drop 2)) (args T n xs (2 + ι.nlevels)) (args T n xs (2 + ι.nlevels + ι.nparams))
    | _ => none
  | 4 => match headAt ζ (x 0) with
    | some ⟨.inductive ι, η⟩ => (fin? ι.nsorts (x 1)).bind fun s => (fin? (ι.nctors s) (x 2)).map fun c =>
      .ctor η s c (levs (xs.drop 3)) (args T n xs (3 + ι.nlevels)) (args T n xs (3 + ι.nlevels + ι.nparams))
        (args T n xs (3 + ι.nlevels + ι.nparams + (ι.ctors s c).nfields))
    | _ => none
  | 5 => some (.app (e 0) (e 1))
  | 6 => some (.lam (e 0) (e' 1))
  | 7 => some (.forallE (e 0) (e' 1))
  | 8 => match headAt ζ (x 0) with
    | some ⟨.inductive ι, η⟩ => (fin? ι.nsorts (x 1)).map fun s => recAt T n xs ι (3 + ι.nlevels) fun ps ms cs i =>
      .recr η s (levs (xs.drop 3)) (levC (x 2)) ps ms cs (args T n xs i) (e (i + ι.nindices s))
    | _ => none
  | _ => none

/-- The table: each entry is its number of variables, its kind, and its parts. -/
def table (xs : List (List ℕ)) : Tab ζ ℓ :=
  xs.foldl (fun T x => ⟨x.getD 0 0, (term T (x.getD 0 0) (x.getD 1 0) (x.drop 2)).getD .prop⟩ :: T) .nil

/-- A context, the last entry first. -/
def ctx (T : Tab ζ ℓ) : List ℕ → Σ n, Ctx ζ ℓ 0 n
  | .nil => ⟨0, .nil⟩
  | t :: Γ => let Γ := ctx T Γ; ⟨Γ.1 + 1, Γ.2.snoc (at' T Γ.1 t)⟩

/-- One rule instance in the context `Γ`: its rule `k` and its parts `xs`. -/
def step (E : Env ζ) (T : Tab ζ ℓ) {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (k : ℕ) (xs : List ℕ) : Option (Step E ℓ) :=
  let x (i : ℕ) : ℕ := xs.getD i 0
  let l (i : ℕ) : Level ℓ := levC (x i)
  let e (i : ℕ) : Expr ζ ℓ n := at' T n (x i)
  let e' (i : ℕ) : Expr ζ ℓ (n + 1) := at' T (n + 1) (x i)
  match k with
  | 0 => (fin? n (x 0)).map fun v => .var Γ v (l 1)
  | 1 => some (.symm Γ (e 0) (e 1) (e 2))
  | 2 => some (.trans Γ (e 0) (e 1) (e 2) (e 3))
  | 3 => some (.sort Γ (l 0))
  | 4 => match headAt ζ (x 0) with
    | some ⟨.const _ _, η⟩ => some (.const Γ η (levs (xs.drop 2)) (l 1))
    | _ => none
  | 5 => match headAt ζ (x 0) with
    | some ⟨.inductive ι, η⟩ => (fin? ι.nsorts (x 1)).map fun s =>
      let p := 2 + ι.nlevels
      let z := p + ι.nparams + ι.nindices s
      -- the right side, if it is not the left one
      let p' := if xs.length ≤ z then p else z
      .ind Γ η s (levs (xs.drop 2)) (args T n xs p) (args T n xs p') (args T n xs (p + ι.nparams)) (args T n xs (p' + ι.nparams))
    | _ => none
  | 6 => match headAt ζ (x 0) with
    | some ⟨.inductive ι, η⟩ => (fin? ι.nsorts (x 1)).bind fun s => (fin? (ι.nctors s) (x 2)).map fun c =>
      let p := 3 + ι.nlevels
      let f := p + ι.nparams
      let r := f + (ι.ctors s c).nfields
      let q := r + (ι.ctors s c).nrecFields
      let z := q + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields
      let d := if xs.length ≤ z then 0 else z - p
      .ctor Γ η s c (levs (xs.drop 3)) (args T n xs p) (args T n xs (p + d)) (args T n xs f) (args T n xs (f + d)) (args T n xs r) (args T n xs (r + d))
        (fun i => l (q + i.val)) fun i => l (q + (ι.ctors s c).nfields + i.val)
    | _ => none
  | 7 => some (.app Γ (l 0) (l 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e' 7))
  | 8 => some (.lam Γ (l 0) (l 1) (e 2) (e 3) (e' 4) (e' 5) (e' 6))
  | 9 => some (.pi Γ (l 0) (l 1) (e 2) (e 3) (e' 4) (e' 5))
  | 10 => some (.conv Γ (l 0) (e 1) (e 2) (e 3) (e 4))
  | 11 => some (.beta Γ (l 0) (l 1) (e 2) (e 3) (e' 4) (e' 5))
  | 12 => match headAt ζ (x 0) with
    | some ⟨.const .def _, η⟩ => some (.delta Γ η (levs (xs.drop 2)) (l 1))
    | _ => none
  | 13 => match headAt ζ (x 0) with
    | some ⟨.inductive ι, η⟩ => (fin? ι.nsorts (x 1)).bind fun s => recAt T n xs ι (3 + ι.nlevels) fun ps ms cs i =>
      recAt T n xs ι (i + ι.nindices s + 1) fun ps' ms' cs' i' => if h : (E.get η).block.RecAllowed (l 2) then
        some (.recr Γ η s (levs (xs.drop 3)) (l 2) ps ps' ms ms' cs cs' (args T n xs i) (args T n xs i') (e (i + ι.nindices s)) (e (i' + ι.nindices s)) h)
      else none
    | _ => none
  | 14 => match headAt ζ (x 0) with
    | some ⟨.inductive ι, η⟩ => (fin? ι.nsorts (x 1)).bind fun s => (fin? (ι.nctors s) (x 3)).bind fun c =>
      recAt T n xs ι (4 + ι.nlevels) fun ps ms cs i => if h : (E.get η).block.LargeElim then
        some (.iota Γ η s c (levs (xs.drop 4)) (l 2) ps ms cs (args T n xs i) (args T n xs (i + (ι.ctors s c).nfields)) h)
      else none
    | _ => none
  | 15 => some (.eta Γ (l 0) (l 1) (e 2) (e 3) (e' 4))
  | _ => none

/-- A certificate: the terms, and for each rule instance the context, the rule with its parts, and the places of the premises. -/
abbrev Steps := List (List ℕ) × List (List ℕ × List ℕ × List ℕ)

/-- Reads the rule instances. -/
def steps (E : Env ζ) (s : Steps) : List (Step E ℓ × List ℕ) :=
  let T : Tab ζ ℓ := table s.1
  s.2.filterMap fun x => (step E T (ctx T x.1).2 (x.2.1.getD 0 0) (x.2.1.drop 1)).map (·, x.2.2)

/-- Certificates for the entries of an environment, by position. An entry that is not in the list has none. -/
def env (es : List (ℕ × Steps)) : {ζ : Sigs} → (E : Env ζ) → EnvCert E
  | _, .nil => .nil
  | _, .snoc (ζ := ζ) E (.def _ _) => .defn (env es E) (steps E ((es.lookup ζ.length).getD (.nil, .nil)))
  | _, .snoc E (.opaque t) => .opaq (env es E) t .nil
  | _, .snoc E (.axiom _) => .ax (env es E)
  | _, .snoc E (.quot _) => .quot (env es E)
  | _, .snoc (ζ := ζ) E (.inductive _) => .ind (env es E) (steps E ((es.lookup ζ.length).getD (.nil, .nil)))

/-- A certificate for the environment and for judgements in it: the instances `L`, the entries `es` and the rule instances `main`. -/
def prog (L : List (ℕ × List ℕ)) (es : List (ℕ × Steps)) (main : Steps) (E : Env ζ) : ProgCert E := ⟨L, env es E, steps E main⟩

end Raw

/-- A certificate for `DerivedJ` as numbers, without operations on `Nat`. -/
structure RawCert where
  L : List (ℕ × List ℕ)
  env : List (ℕ × Raw.Steps)
  main : Raw.Steps
  tree : (ζ : Metalean.Sigs) → Tr ζ
  S₀ : List _root_.NaturalModel.E4.Gen.At
  kept : List (Lean.Name × List ℕ × Raw.Steps × ((ζ : Metalean.Sigs) → Tr ζ))

/-- Reads the certificate over an environment. -/
def RawCert.toCert (c : RawCert) {ζ : Metalean.Sigs} (E : Metalean.Env ζ) : JCert E :=
  ⟨Raw.prog c.L c.env c.main E, c.tree ζ, c.S₀, c.kept.map fun k => ⟨k.1, k.2.1, Raw.steps E k.2.2.1, k.2.2.2 ζ⟩, .nil⟩

end Pm.NaturalModel.E4.Gen
