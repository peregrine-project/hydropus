import EraseProof.MachineEnv.LitTwo
import EraseProof.Bridge.WkEnv
import EraseProof.Bridge.Lookup
import EraseProof.Source.Defeq
import EraseProof.Simulation.Cases

/-!
# Definitions with compact numerals

The value of a definition in the typed environment is the translation of its Lean value, so a literal in it is a tower: `UInt32.size` unfolds to
4294967296 constructors. Here the Lean value is translated again, with compact numerals (`twoLits`), and typed. The stored value and the new one are
translations of one Lean term, up to the form of the numerals, so they are equal (`trM_defeq`, `Two.cv`). The checker unfolds a definition to the new
value (`SlowC.Fast.delta`). The environment does not change.

* `Compact E`: a definition with an equal value.
* `compactOf`: that of a definition of the program, if its value has a literal above `litSmall`.
* `CType E`, `ctypeOf`: the same for the type of a constant.
* `deltaOf`, `typOf`: from the tables of all of them, by the index of the head. An entry is computed when the constant is first met.

Counterpart: none.
-/

open Lean Metalean Erasure
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.InstPre
open EraseProof.ProgModel.SlowF (ctxWF_nil)
open EraseProof.ProgModel.SlowC EraseProof.MachineEnv.Arith

namespace EraseProof.MachineEnv.Lit

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- A definition and a closed term that is equal to its value. -/
structure Compact (E : Env ζ) where
  {nl : Nat}
  η : Head ζ (.const .def nl)
  v : Metalean.Expr ζ nl 0
  eq : ∃ T, E[.nil] ⊢ (E.get η).defValue ≡ v : T

/-- The definition is equal to the term, at every instance of the levels and in every context. -/
theorem Compact.cv (c : Compact E) (hE : EnvWF E) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (ls : Fin c.nl → Metalean.Level ℓ) :
    Cv E Γ (.const c.η ls) (c.v{ls}.wkClosed) := by
  have ⟨_, ht⟩ := (hE.entryWF c.η).constType (Γ := Γ) ls
  have ⟨_, h⟩ := c.eq
  exact Cv.trans hE hΓ ⟨_, Defeq.delta ht ((hE.entryWF c.η).defValue ls)⟩ ⟨_, (h.instLevel ls).wkClosed⟩

/-- **The value of the definition `d` with compact numerals**; `tr` translates open terms, and `R` types the result. -/
def compactOf (henv : ProgEnv P ζ E B) (hE : EnvWF E) {A : Ar E B} (hN : NatHead B A.ηN)
    (tr : {lps : List Name} → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) → (e : Lean.Expr) →
      Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t})
    (R : {ℓ : Nat} → SlowF.Rec E ℓ) (c : Name) : Option (Compact E) :=
  match hd : findDecl P c with
  | some (.defnInfo d) =>
    match bigLits litSmall d.value List.nil with
    | [] => none
    | ks =>
      match hb : B c with
      | some (.const (kind := .def) (nl := nl) η) =>
        if hnl : nl = d.levelParams.length then
          match twoLits (lps := d.levelParams) hN tr ks .nil ctxWF_nil List.nil d.value with
          | some ⟨(a, b), hpre, h⟩ =>
            match R.infer hE ctxWF_nil a with
            | .ok ⟨T, ha⟩ => some ⟨hnl ▸ η, a, by
                subst hnl
                obtain ⟨η', hη', htr⟩ := henv.lookup_def hd
                rw [hb] at hη'
                cases hη'
                have hab := h.cv hE ctxWF_nil ha
                have hbT := trM_of_two henv.metaOrderOK ctxWF_nil hpre hab.right
                exact Cv.trans hE ctxWF_nil ⟨_, SimCases.trM_defeq hE htr hbT (hE.entryWF η).value hab.right⟩ ⟨_, hab.symm⟩⟩
            | .error _ => none
          | none => none
        else none
      | _ => none
  | _ => none

/-! ## The types of constants

The type of a constant is stored in the same way: each use of `h : 57343 < 1114112` instantiates a type of a million constructors. -/

/-- A constant and a type of it. -/
structure CType (E : Env ζ) where
  {kind : ConstKind}
  {nl : Nat}
  η : Head ζ (.const kind nl)
  t : Metalean.Expr ζ nl 0
  ty : E[.nil] ⊢ .const η (fun i => .param i) : t

/-- The type at every instance of the levels and in every context. -/
theorem CType.typed (c : CType E) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (ls : Fin c.nl → Metalean.Level ℓ) :
    E[Γ] ⊢ .const c.η ls : c.t{ls}.wkClosed := by
  have h := (c.ty.instLevel ls).wkClosed (Γ := Γ)
  simpa using h

/-- **The type of the constant `c` with compact numerals**, as `compactOf` for its value. -/
def ctypeOf (henv : ProgEnv P ζ E B) (hE : EnvWF E) {A : Ar E B} (hN : NatHead B A.ηN)
    (tr : {lps : List Name} → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) → (e : Lean.Expr) →
      Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t})
    (R : {ℓ : Nat} → SlowF.Rec E ℓ) (c : Name) : Option (CType E) :=
  match hd : findDecl P c with
  | none => none
  | some ci =>
    match bigLits litSmall ci.type List.nil with
    | [] => none
    | ks =>
      match hb : B c with
      | some (.const (nl := nl) η) =>
        if hnl : nl = ci.levelParams.length then
          match hls : TrLevels ci.levelParams (ci.levelParams.map .param) ci.levelParams.length with
          | none => none
          | some ls =>
            if hp : List.ofFn ls = List.ofFn (fun i => Metalean.Level.param i) then
              match twoLits (lps := ci.levelParams) hN tr ks .nil ctxWF_nil List.nil ci.type with
              | some ⟨(a, b), hpre, h⟩ =>
                match R.checkIsType hE ctxWF_nil a with
                | .ok ⟨l, ha⟩ => some ⟨hnl ▸ η, a, by
                    subst hnl
                    obtain ⟨-, -, T, t₀, hT, ht₀, hty⟩ := henv.lookup hE hd
                    rw [(findDecl_eq_some hd).2] at ht₀
                    obtain ⟨ls', rfl, hls'⟩ := SrcDefeq.trM_const_inv' hb ht₀
                    rw [hls] at hls'
                    cases hls'
                    rw [List.ofFn_injective hp] at hty
                    have hab := h.cv hE ctxWF_nil ha
                    have hbT := trM_of_two henv.metaOrderOK ctxWF_nil hpre hab.right
                    obtain ⟨_, hTs⟩ := hty.regular
                    have hTa := (Cv.trans hE ctxWF_nil ⟨_, SimCases.trM_defeq hE hT hbT hTs hab.right⟩ ⟨_, hab.symm⟩).at hE ctxWF_nil hTs
                    exact (Metalean.TypeEq.ofDefEq hTa).conv hty⟩
                | .error _ => none
              | none => none
            else none
        else none
      | _ => none

/-! ## The tables -/

/-- Other forms of the constants, by the index of the head. -/
abbrev Table (α : Type) : Type := Thunk (Array (Thunk (Option α)))

/-- The entries of the environment of `P`, by the index of the head: a declaration has one entry, a block of inductive types one, that of a type of the block, and the
four constants of the quotient one, `none`. A walk over `P`, without the name table; `deltaOf` and `typOf` compare the heads, so nothing depends on it. -/
def entriesOf (P : List ConstantInfo) : List (Option ConstantInfo) := go none false P
where
  /-- `last` is the newest entry that may still change: that of a block is known at its type. `inRec`: the declaration before was a recursor of the block. -/
  go : Option (Option ConstantInfo) → Bool → List ConstantInfo → List (Option ConstantInfo)
    | last, _, [] => last.toList
    | last, inRec, .recInfo _ :: P => if inRec then go last true P else last.toList ++ go (some none) true P
    | last, _, .ctorInfo _ :: P => go last false P
    | last, _, .inductInfo v :: P => go (last.map fun _ => some (.inductInfo v)) false P
    | last, _, .quotInfo q :: P => if q.kind matches .type then last.toList ++ go (some none) false P else go last false P
    | last, _, .axiomInfo v :: P => last.toList ++ go (some (some (.axiomInfo v))) false P
    | last, _, .defnInfo v :: P => last.toList ++ go (some (some (.defnInfo v))) false P
    | last, _, .thmInfo v :: P => last.toList ++ go (some (some (.thmInfo v))) false P
    | last, _, .opaqueInfo v :: P => last.toList ++ go (some (some (.opaqueInfo v))) false P

/-- The table of the constants of `P`. It is built when a constant is first looked up, and an entry when that constant is. An array and not a hash table: `hydropus_theorem`
has Lean's kernel evaluate the checker, and the kernel does not unfold the growth of a hash table, a recursion by well-foundedness. -/
def tableOf {α : Type} (P : List ConstantInfo) (form : Name → Option α) : Table α :=
  Thunk.mk fun _ => ((entriesOf P).map fun o => Thunk.mk fun _ => match o with
    | some ci => form ci.name
    | none => none).toArray

/-- The order of unfolding, the smaller number first: `Lean.ReducibilityHints`, which Lean's kernel compares in `lazy_delta_reduction`. An abbreviation comes first, then the greater
definitional height, and an opaque definition last. Only the time of a comparison depends on it. -/
def rankOf : ConstantInfo → Nat
  | .defnInfo d => match d.hints with
    | .abbrev => 1
    | .regular h => 2 ^ 32 - h.toNat + 1
    | .opaque => 2 ^ 32 + 2
  | _ => 2 ^ 32 + 2

/-- **What the checker reads of the declarations of `P`** (`SlowC.Look.simple`, a table in compiled code), with the order of unfolding by `rankOf`. -/
def progLook (E : Env ζ) (P : List ConstantInfo) : Look E :=
  let ranks : Thunk (Array Nat) := Thunk.mk fun _ => ((entriesOf P).map fun o => match o with
    | some ci => rankOf ci
    | none => 2 ^ 32 + 2).toArray
  Look.simple E fun i => ranks.get.getD i (2 ^ 32 + 2)

/-- The type of a constant with compact numerals. -/
def typOf (tab : Table (CType E)) {ℓ n : Nat} (e : Metalean.Expr ζ ℓ n) : Option (Typ E e) :=
  match e with
    | .const (kind := kind) (nlevels := nl) η ls =>
      match tab.get[hidx η]? with
      | some t => match t.get with
        | some c =>
          if h : hidx η = hidx c.η then
            have hs := (hidx_inj η c.η h).1
            have hnl : c.nl = nl := by cases hs; rfl
            some ⟨(c.t{fun i => ls (hnl ▸ i)}).wkClosed, fun {Γ} _ => by
              obtain ⟨hs, hh⟩ := hidx_inj η c.η h
              cases hs
              cases eq_of_heq hh
              exact c.typed Γ ls⟩
          else none
        | none => none
      | none => none
    | _ => none

/-- The unfolding of a definition to its value with compact numerals. The table is an argument, so that compiled code builds it once. -/
def deltaOf (hE : EnvWF E) (tab : Table (Compact E)) {ℓ n : Nat} (e : Metalean.Expr ζ ℓ n) : Option (Eqv E e) :=
  match e with
    | .const (kind := kind) (nlevels := nl) η ls =>
      match tab.get[hidx η]? with
      | some t => match t.get with
        | some c =>
          if h : hidx η = hidx c.η then
            have hs := (hidx_inj η c.η h).1
            have hnl : c.nl = nl := by cases hs; rfl
            some ⟨(c.v{fun i => ls (hnl ▸ i)}).wkClosed, fun hΓ => by
              obtain ⟨hs, hh⟩ := hidx_inj η c.η h
              cases hs
              cases eq_of_heq hh
              exact c.cv hE hΓ ls⟩
          else none
        | none => none
      | none => none
    | _ => none

end EraseProof.MachineEnv.Lit
