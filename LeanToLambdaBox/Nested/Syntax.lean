import Metalean.Export.Basic

/-!
# Nested inductive elimination: syntax, the nest map, `sigma` and `restore`

The block translation σ works on Metalean's export syntax `Metalean.Export.Expr` (de Bruijn
indices, no binder names, derived `DecidableEq`), not on `Lean.Expr`, which has no decidable
equality; `LeanToLambdaBox/Nested/Convert.lean` translates the exported environment into it.

The kernel's elimination (`elim_nested_inductive_fn`, Lean v4.35.0 `src/kernel/inductive.cpp:985`)
works on a constructor type with the block's parameters replaced by free variables; here the
parameters stay bound, and a subterm visited under `k` binders of the constructor's body (the
parameters excluded) is "at depth `k`": its loose indices `< k` are local, an index `k + j` is the
parameter `nparams - 1 - j`.

* `NestMap` records the result of the elimination that `restore` needs: the parameter count, the
  block's universe levels, the nested occurrences `I Ds` with their auxiliary types (the kernel's
  `m_nested_aux`, `inductive.cpp:992`), the constructors of the auxiliary types, and the names of
  the auxiliary recursors (`mk_aux_rec_name_map`, `inductive.cpp:1191`).
* `restore` is the kernel's `restore_nested` (`inductive.cpp:927`).
* `sigma` is the declarative translation: it replaces a nested occurrence `I Ds is` recorded in the
  map by `Aux As is`, a constructor application `J.c Ds as` by `Aux.c As as`, and a restored
  auxiliary recursor name by the auxiliary one.
-/

namespace LeanToLambdaBox.Nested

open Lean (Name)

/-- Export expressions, the syntax σ works on. -/
abbrev X := Metalean.Export.Expr
/-- Export universe levels. -/
abbrev XLevel := Metalean.Export.Level

open Metalean.Export.Expr

instance : Inhabited X := ⟨.bvar 0⟩

/-! ## De Bruijn operations -/

/-- Add `d` to the loose indices `≥ c`. -/
def liftB (c d : Nat) : X → X
  | .bvar i => if c ≤ i then .bvar (i + d) else .bvar i
  | .app f a => .app (liftB c d f) (liftB c d a)
  | .lam t b => .lam (liftB c d t) (liftB (c + 1) d b)
  | .forallE t b => .forallE (liftB c d t) (liftB (c + 1) d b)
  | .letE t v b => .letE (liftB c d t) (liftB c d v) (liftB (c + 1) d b)
  | .proj s i e => .proj s i (liftB c d e)
  | e => e

/-- Subtract `d` from the loose indices `≥ c + d` (meant for terms with no index in `[c, c+d)`). -/
def lowerB (c d : Nat) : X → X
  | .bvar i => if c + d ≤ i then .bvar (i - d) else .bvar i
  | .app f a => .app (lowerB c d f) (lowerB c d a)
  | .lam t b => .lam (lowerB c d t) (lowerB (c + 1) d b)
  | .forallE t b => .forallE (lowerB c d t) (lowerB (c + 1) d b)
  | .letE t v b => .letE (lowerB c d t) (lowerB c d v) (lowerB (c + 1) d b)
  | .proj s i e => .proj s i (lowerB c d e)
  | e => e

/-- No loose index in `[c, c + k)`. -/
def freeRange (c k : Nat) : X → Bool
  | .bvar i => !(decide (c ≤ i) && decide (i < c + k))
  | .app f a => freeRange c k f && freeRange c k a
  | .lam t b => freeRange c k t && freeRange (c + 1) k b
  | .forallE t b => freeRange c k t && freeRange (c + 1) k b
  | .letE t v b => freeRange c k t && freeRange c k v && freeRange (c + 1) k b
  | .proj _ _ e => freeRange c k e
  | _ => true

/-- Some constant of `e` is named in `ns`. -/
def mentions (ns : List Name) : X → Bool
  | .const n _ => ns.contains n
  | .app f a => mentions ns f || mentions ns a
  | .lam t b => mentions ns t || mentions ns b
  | .forallE t b => mentions ns t || mentions ns b
  | .letE t v b => mentions ns t || mentions ns v || mentions ns b
  | .proj _ _ e => mentions ns e
  | _ => false

/-- Every constant name of `e` satisfies `p`. -/
def allConsts (p : Name → Bool) : X → Bool
  | .const n _ => p n
  | .app f a => allConsts p f && allConsts p a
  | .lam t b => allConsts p t && allConsts p b
  | .forallE t b => allConsts p t && allConsts p b
  | .letE t v b => allConsts p t && allConsts p v && allConsts p b
  | .proj _ _ e => allConsts p e
  | _ => true

/-- `f a₁ … aₙ`. -/
def mkApps (f : X) : List X → X
  | [] => f
  | a :: as => mkApps (.app f a) as

/-- The head of an application spine. -/
def getAppFn : X → X
  | .app f _ => getAppFn f
  | e => e

/-- The arguments of an application spine. -/
def getAppArgs : X → List X
  | .app f a => getAppArgs f ++ [a]
  | _ => []

/-- The block's parameters as seen at depth `k`: `bvar (k + np - 1), …, bvar k`. -/
def paramsAt (np k : Nat) : List X :=
  (List.range np).map fun i => .bvar (k + np - 1 - i)

/-! ## Universe levels -/

/-- Substitute the level parameters `ps` by `us`. -/
def XLevel.inst (ps : List Name) (us : List XLevel) : XLevel → XLevel
  | .zero => .zero
  | .succ l => .succ (XLevel.inst ps us l)
  | .max a b => .max (XLevel.inst ps us a) (XLevel.inst ps us b)
  | .imax a b => .imax (XLevel.inst ps us a) (XLevel.inst ps us b)
  | .param n => match (ps.zip us).find? (fun p => decide (p.1 = n)) with
    | some (_, u) => u
    | none => .param n

/-- The kernel's `instantiate_lparams`. -/
def instL (ps : List Name) (us : List XLevel) : X → X
  | .sort l => .sort (XLevel.inst ps us l)
  | .const n ls => .const n (ls.map (XLevel.inst ps us))
  | .app f a => .app (instL ps us f) (instL ps us a)
  | .lam t b => .lam (instL ps us t) (instL ps us b)
  | .forallE t b => .forallE (instL ps us t) (instL ps us b)
  | .letE t v b => .letE (instL ps us t) (instL ps us v) (instL ps us b)
  | .proj s i e => .proj s i (instL ps us e)
  | e => e

/-! ## Telescopes -/

/-- Replace the loose indices `b + j` (`j < n`) by `Ds[n-1-j]` lifted by `b`, and lower the indices
`≥ b + n` by `n`: the kernel's `instantiate_rev` on the body of `n` binders. -/
def substTop (n : Nat) (Ds : List X) : Nat → X → X
  | b, .bvar i =>
    if i < b then .bvar i
    else if i < b + n then liftB 0 b (Ds.getD (n - 1 - (i - b)) (.bvar 0))
    else .bvar (i - n)
  | b, .app f a => .app (substTop n Ds b f) (substTop n Ds b a)
  | b, .lam t x => .lam (substTop n Ds b t) (substTop n Ds (b + 1) x)
  | b, .forallE t x => .forallE (substTop n Ds b t) (substTop n Ds (b + 1) x)
  | b, .letE t v x => .letE (substTop n Ds b t) (substTop n Ds b v) (substTop n Ds (b + 1) x)
  | b, .proj s i x => .proj s i (substTop n Ds b x)
  | _, e => e

/-- Strip `n` leading `∀`s, returning their domains (outermost first) and the body. -/
def splitPis : Nat → X → Option (List X × X)
  | 0, e => some ([], e)
  | n + 1, .forallE t b => (splitPis n b).map fun (ds, r) => (t :: ds, r)
  | _ + 1, _ => none

/-- `∀ (doms), body`. -/
def mkPis (doms : List X) (body : X) : X := doms.foldr (fun t b => .forallE t b) body

/-- The kernel's `instantiate_pi_params` (`inductive.cpp:1057`): strip `n` `∀`s and substitute. -/
def instPi (n : Nat) (Ds : List X) (e : X) : Option X :=
  (splitPis n e).map fun (_, body) => substTop n Ds 0 body

/-- Apply `g` under the first `n` binders (`∀` or `λ`); unchanged if there are fewer. The domains
of these binders are left untouched, as in the kernel's `restore_nested` (`inductive.cpp:930-935`), where they
become local declarations that `replace` does not visit. -/
def underParams (g : X → X) : Nat → X → X
  | 0, e => g e
  | n + 1, .forallE t b => .forallE t (underParams g n b)
  | n + 1, .lam t b => .lam t (underParams g n b)
  | _ + 1, e => e

/-- Top-down replacement at depth `k` (the kernel's `replace` with an offset): where `f` answers,
its answer is used and not visited further. -/
def replaceAt (f : Nat → X → Option X) (k : Nat) (e : X) : X :=
  match f k e with
  | some r => r
  | none =>
    match e with
    | .app g a => .app (replaceAt f k g) (replaceAt f k a)
    | .lam t b => .lam (replaceAt f k t) (replaceAt f (k + 1) b)
    | .forallE t b => .forallE (replaceAt f k t) (replaceAt f (k + 1) b)
    | .letE t v b => .letE (replaceAt f k t) (replaceAt f k v) (replaceAt f (k + 1) b)
    | .proj s i x => .proj s i (replaceAt f k x)
    | e => e

/-! ## The nest map -/

/-- The data of an elimination that `restore` and `sigma` read. -/
structure NestMap where
  /-- The block's parameter count. -/
  nparams : Nat
  /-- The block's level parameters, as levels (the kernel's `m_lvls`, `inductive.cpp:999`). -/
  lvls : List XLevel
  /-- Nested occurrences `I Ds` (at depth 0, i.e. in the parameter context) and their auxiliary
  type names, in creation order (the kernel's `m_nested_aux`). -/
  aux : List (X × Name)
  /-- Constructors of the auxiliary types, with their type. -/
  auxCtors : List (Name × Name)
  /-- Auxiliary recursor names and their restored names (`_nested.List_1.rec ↦ Rose.rec_1`). -/
  recMap : List (Name × Name)
deriving DecidableEq, Repr, Inhabited

namespace NestMap

variable (ρ : NestMap)

/-- The auxiliary type names. -/
def auxNames : List Name := ρ.aux.map (·.2)

/-- The nested occurrence of an auxiliary type. -/
def keyOf (a : Name) : Option X := (ρ.aux.find? fun p => decide (p.2 = a)).map (·.1)

/-! ### `restore` -/

/-- One step of the kernel's `restore_nested` at depth `k` (`inductive.cpp:936-976`). -/
def restoreNode (k : Nat) (e : X) : Option X :=
  let byRec : Option X := match e with
    | .const n us => (ρ.recMap.find? fun p => decide (p.1 = n)).map fun p => .const p.2 us
    | _ => none
  match byRec with
  | some r => some r
  | none =>
    match getAppFn e with
    | .const n _ =>
      let args := getAppArgs e
      match ρ.keyOf n with
      | some key =>
        if ρ.nparams ≤ args.length then some (mkApps (liftB 0 k key) (args.drop ρ.nparams))
        else none
      | none =>
        match ρ.auxCtors.find? (fun p => decide (p.1 = n)) with
        | some (_, auxI) =>
          match ρ.keyOf auxI with
          | some key =>
            match getAppFn key with
            | .const I us =>
              if ρ.nparams ≤ args.length then
                some (mkApps (.const (n.replacePrefix auxI I) us)
                  ((getAppArgs key).map (liftB 0 k) ++ args.drop ρ.nparams))
              else none
            | _ => none
          | none => none
        | none => none
    | _ => none

/-- The kernel's `restore_nested` (`inductive.cpp:927`): under the block's parameters, replace auxiliary types,
auxiliary constructors and auxiliary recursor names. Total: where the kernel throws (fewer
binders than parameters, an auxiliary applied to fewer than the parameters) the term is left
unchanged. -/
def restore (e : X) : X := underParams (replaceAt ρ.restoreNode 0) ρ.nparams e

/-- The kernel's `restore_constructor_name` (`inductive.cpp:915`). -/
def restoreCtorName (c : Name) : Option Name :=
  match ρ.auxCtors.find? (fun p => decide (p.1 = c)) with
  | some (_, auxI) =>
    match ρ.keyOf auxI with
    | some key => match getAppFn key with
      | .const I _ => some (c.replacePrefix auxI I)
      | _ => none
    | none => none
  | none => none

/-! ### `sigma` -/

/-- `e` at depth `k` is `key` applied to further arguments, the key's arguments being the
first arguments of `e` with no local index; return the further arguments. -/
def matchKey (k : Nat) (e key : X) : Option (List X) :=
  let args := getAppArgs e
  let kargs := getAppArgs key
  if getAppFn e = getAppFn key ∧ kargs.length ≤ args.length ∧
      (args.take kargs.length).all (freeRange 0 k) = true ∧
      (args.take kargs.length).map (lowerB 0 k) = kargs then
    some (args.drop kargs.length)
  else none

/-- A nested occurrence or a constructor application of a nested occurrence, at depth `k`. -/
def sigmaApp (k : Nat) (e : X) : Option X :=
  match ρ.aux.findSome? (fun p => (matchKey k e p.1).map fun rest =>
      mkApps (.const p.2 ρ.lvls) (paramsAt ρ.nparams k ++ rest)) with
  | some r => some r
  | none =>
    ρ.auxCtors.findSome? fun p =>
      match ρ.keyOf p.2, getAppFn e with
      | some key, .const c _ =>
        match getAppFn key with
        | .const J us =>
          if p.1.replacePrefix p.2 J = c then
            (matchKey k e (mkApps (.const c us) (getAppArgs key))).map fun rest =>
              mkApps (.const p.1 ρ.lvls) (paramsAt ρ.nparams k ++ rest)
          else none
        | _ => none
      | _, _ => none

/-- One step of σ at depth `k`. -/
def sigmaNode (k : Nat) (e : X) : Option X :=
  let byRec : Option X := match e with
    | .const n us => (ρ.recMap.find? fun p => decide (p.2 = n)).map fun p => .const p.1 us
    | _ => none
  match byRec with
  | some r => some r
  | none => ρ.sigmaApp k e

/-- σ on expressions (total, syntactic): under the block's parameters, nested occurrences become
auxiliary types, constructor applications of nested occurrences auxiliary constructors, restored
auxiliary recursor names auxiliary recursor names. -/
def sigma (e : X) : X := underParams (replaceAt ρ.sigmaNode 0) ρ.nparams e

/-- The auxiliary constructor of a constructor name of a nested occurrence (inverse of
`restoreCtorName`). -/
def sigmaCtorName (c : Name) : Option Name :=
  ρ.auxCtors.findSome? fun p =>
    match ρ.restoreCtorName p.1 with
    | some c' => if c' = c then some p.1 else none
    | none => none

/-- The expression mentions no auxiliary name (type, constructor, recursor). -/
def NoAux (e : X) : Prop :=
  allConsts (fun n => !(ρ.auxNames.contains n || (ρ.auxCtors.map (·.1)).contains n ||
    (ρ.recMap.map (·.1)).contains n)) e = true

/-- Well-formedness of a nest map: the lookups by name are unambiguous and the three kinds of
auxiliary names are disjoint. -/
structure WF : Prop where
  auxNodup : (ρ.aux.map (·.2)).Nodup
  ctorNodup : (ρ.auxCtors.map (·.1)).Nodup
  recNodup : (ρ.recMap.map (·.1)).Nodup
  auxCtor : ∀ n ∈ ρ.aux.map (·.2), n ∉ ρ.auxCtors.map (·.1)
  auxRec : ∀ n ∈ ρ.aux.map (·.2), n ∉ ρ.recMap.map (·.1)
  ctorRec : ∀ n ∈ ρ.auxCtors.map (·.1), n ∉ ρ.recMap.map (·.1)
  /-- Every nested occurrence is an application of a constant (as the kernel's `is_nested_inductive_app` asks). -/
  keyHead : ∀ p ∈ ρ.aux, ∃ n us, getAppFn p.1 = .const n us

instance (e : X) : Decidable (∃ n us, e = .const n us) :=
  match e with
  | .const n us => isTrue ⟨n, us, rfl⟩
  | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _
  | .natLit _ | .stringLit _ => isFalse (by simp)

theorem wf_iff : ρ.WF ↔ ((ρ.aux.map (·.2)).Nodup ∧ (ρ.auxCtors.map (·.1)).Nodup ∧
    (ρ.recMap.map (·.1)).Nodup ∧ (∀ n ∈ ρ.aux.map (·.2), n ∉ ρ.auxCtors.map (·.1)) ∧
    (∀ n ∈ ρ.aux.map (·.2), n ∉ ρ.recMap.map (·.1)) ∧
    (∀ n ∈ ρ.auxCtors.map (·.1), n ∉ ρ.recMap.map (·.1)) ∧
    (∀ p ∈ ρ.aux, ∃ n us, getAppFn p.1 = .const n us)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
   fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

instance : Decidable ρ.WF := decidable_of_iff' _ ρ.wf_iff

end NestMap

end LeanToLambdaBox.Nested
