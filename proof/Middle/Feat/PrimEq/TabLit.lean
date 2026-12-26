import Middle.Feat.PrimEq.Chk
import Middle.FrontProg.EnvLit.CGen

/-!
# A table of weakened entries as a literal

`TbL ζ₀ ζ`: for each declaration of `ζ`, optionally its entry over the full signature `ζ₀`. The checker
(`Chk.lean`) reads the entries from such a table, so that a check does not weaken them again.
`tabOk E t lo hi`: the entries of `t` at the positions from `lo` to `hi` are those of `E`, a kernel run that
is done once for each environment and can be split by positions. `Tab.lit E t` reads `t` and falls back to
`E` where `t` has no entry.

`#tab_lit T := t over Z at ns`: the table of the literal `t : Option CLit` at the names `ns`, printed with
the printer of `EnvLit/Gen.lean`; not trusted.

Counterpart: none (an implementation device for kernel evaluation).
-/

open Metalean
open EraseProof.ProgModel
open Middle.FrontProg.EnvLit (entEqB entEqB_sound)

namespace Middle.Prim.Eq.PF

/-- A table along `ζ` of entries over `ζ₀`. -/
def TbL (ζ₀ : Sigs) : Sigs → Type
  | .nil => Unit
  | .snoc ζ σ => TbL ζ₀ ζ × Option (Entry ζ₀ σ)

/-- The entry at a head. -/
def TbL.get {ζ₀ : Sigs} : {ζ : Sigs} → {σ : Sig} → TbL ζ₀ ζ → Head ζ σ → Option (Entry ζ₀ σ)
  | _, _, t, .here => t.2
  | _, _, t, .there η => TbL.get t.1 η

/-- A table over a signature. -/
structure TbT (ζ : Sigs) where
  t : TbL ζ ζ

/-- The entry at a head. -/
def TbT.get {ζ : Sigs} {σ : Sig} (t : TbT ζ) (η : Head ζ σ) : Option (Entry ζ σ) := t.t.get η

/-- `p` at every head. -/
def allHeads : (ζ : Sigs) → (∀ {σ : Sig}, Head ζ σ → Bool) → Bool
  | .nil, _ => true
  | .snoc ζ _, p => p .here && allHeads ζ fun η => p (.there η)

theorem allHeads_iff : ∀ {ζ : Sigs} {p : ∀ {σ : Sig}, Head ζ σ → Bool}, allHeads ζ p = true →
    ∀ {σ : Sig} (η : Head ζ σ), p η = true
  | .snoc ζ _, p, h, _, .here => by
    simp only [allHeads, Bool.and_eq_true] at h
    exact h.1
  | .snoc ζ _, p, h, _, .there η => by
    simp only [allHeads, Bool.and_eq_true] at h
    exact allHeads_iff (p := fun η => p (.there η)) h.2 η

variable {ζ : Sigs}

/-- The entries of `t` at the positions `lo ≤ p < hi` (newest first) are those of `E`. -/
def tabOk (E : Env ζ) (t : TbT ζ) (lo hi : Nat) : Bool :=
  allHeads ζ fun η =>
    match t.get η with
    | none => true
    | some e => !(Nat.ble lo (hidx η) && Nat.blt (hidx η) hi) || entEqB (E.getImpl η) e

/-- The table of a literal. -/
def Tab.lit (E : Env ζ) (t : TbT ζ) : Tab ζ :=
  ⟨fun η => ((t.get η).getD (E.getImpl η)).defValue, fun η => ((t.get η).getD (E.getImpl η)).constType,
    fun η => ((t.get η).getD (E.getImpl η)).block⟩

theorem tab_get {E : Env ζ} {t : TbT ζ} (h : ∀ i : Nat, ∃ lo hi, lo ≤ i ∧ i < hi ∧ tabOk E t lo hi = true)
    {σ : Sig} (η : Head ζ σ) : (t.get η).getD (E.getImpl η) = E.getImpl η := by
  obtain ⟨lo, hi, h1, h2, hk⟩ := h (hidx η)
  have := allHeads_iff hk η
  cases ht : t.get η with
  | none => rfl
  | some e =>
    simp only [ht] at this
    have h1' : Nat.ble lo (hidx η) = true := Nat.ble_eq.mpr h1
    have h2' : Nat.blt (hidx η) hi = true := Nat.ble_eq.mpr h2
    simp only [h1', h2', Bool.and_self, Bool.not_true, Bool.false_or] at this
    exact (entEqB_sound this).symm

/-- **A checked table is the table of the environment.** -/
theorem Tab.lit_eq {E : Env ζ} {t : TbT ζ}
    (h : ∀ i : Nat, ∃ lo hi, lo ≤ i ∧ i < hi ∧ tabOk E t lo hi = true) : Tab.lit E t = Tab.std E := by
  rw [← Tab.one_eq]
  unfold Tab.lit Tab.one
  simp only [tab_get h]

end Middle.Prim.Eq.PF

namespace Middle.FrontProg.EnvLit.Gen

open Lean Elab Command Meta
open Metalean (Sigs Sig Head Env Entry)
open EraseProof (MBinding)

/-- The position (oldest first) of a binding. -/
def bindPos {ζ : Sigs} : MBinding ζ → Nat
  | .const η => η.position
  | .ind η _ => η.position
  | .ctor η _ _ _ => η.position
  | .recr η _ _ => η.position
  | .quot η _ => η.position

/-- An entry over the full signature (length `L`) of the declaration at position `p`. -/
def entryAtE {ζ : Sigs} {σ : Sig} (L p : Nat) (en : Entry ζ σ) : M Lean.Expr := do
  let c ← get
  let ζE := c.pre[L]!
  match σ, en with
  | _, @Entry.axiom _ ℓ t =>
    mkCtor ``Metalean.Entry.axiom lnil ([lit ζE, natB ℓ, exprE L t])
  | _, @Entry.opaque _ ℓ t =>
    mkCtor ``Metalean.Entry.opaque lnil ([lit ζE, natB ℓ, exprE L t])
  | _, @Entry.def _ ℓ t e =>
    mkCtor ``Metalean.Entry.def lnil ([lit ζE, natB ℓ, exprE L t, exprE L e])
  | _, @Entry.inductive _ _ I => do
    mkCtor ``Metalean.Entry.inductive lnil ([lit ζE, lit (← indOf p), inductiveE L I])
  | _, .quot η => mkCtor ``Metalean.Entry.quot lnil ([lit ζE, lit (← headE η.position L)])

/-- The table along the prefix of length `m`. `look` gives the head of a position. -/
partial def tabE {ζ₀ : Sigs} (E₀ : Env ζ₀) (L : Nat) (want : Nat → Bool) :
    {ζ : Sigs} → (m : Nat) → (∀ {σ : Sig}, Head ζ σ → Head ζ₀ σ) → M Lean.Expr
  | .nil, _, _ => pure (mkConst ``Unit.unit)
  | @Sigs.snoc ζ _, m, up => do
    let p := m - 1
    let c ← get
    let entT := mkApp2 (mkConst ``Metalean.Entry) c.pre[L]! c.sig[p]!
    let α := mkApp2 (mkConst ``Middle.Prim.Eq.PF.TbL) c.pre[L]! c.pre[p]!
    let β := Lean.mkApp (mkConst ``Option l0) entT
    let rest ← tabE E₀ L want (ζ := ζ) p fun η => up (.there η)
    let x ← if want p then do
        pure (mkApp2 (mkConst ``Option.some l0) entT (← entryAtE L p (E₀.get (up .here))))
      else pure (Lean.mkApp (mkConst ``Option.none l0) entT)
    pure (mkApp4 (mkConst ``Prod.mk l00) α β rest x)

/-- `#tab_lit T := t over Z at ns for L`: the type of `T` is stated with the literal `L : CLit`. -/
syntax (name := tabLitCmd) "#tab_lit " ident " := " term " over " term " at " ident " for " ident : command

@[command_elab tabLitCmd]
def elabTabLit : CommandElab := fun stx => do
  let declName := (← getCurrNamespace) ++ stx[1].getId
  let cn ← liftCoreM <| realizeGlobalConstNoOverload stx[7]
  let lit ← liftCoreM <| realizeGlobalConstNoOverload stx[9]
  liftTermElabM do
    let names ← unsafe evalConst (List Name) cn
    let e ← Term.elabTermEnsuringType stx[3]
      (Lean.mkApp (mkConst ``Option l0) (mkConst ``Middle.FrontProg.EnvLit.CLit))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let Z ← Term.elabTermEnsuringType stx[5] (mkConst ``Metalean.Sigs)
    Term.synthesizeSyntheticMVarsNoPostponing
    let Z ← instantiateMVars Z
    match ← evalCLit e with
    | none => throwError "tab_lit: the term evaluates to `none`"
    | some v =>
      let L := sigsLength v.ζ
      let ps := names.filterMap fun n => (v.tab.lookup n).map bindPos
      let miss := names.filter fun n => (v.tab.lookup n).isNone
      unless miss.isEmpty do logInfo m!"no entry for {miss}"
      let val ← (do
        initSigs v.ζ Z
        tabE v.E L (fun p => ps.contains p) (ζ := v.ζ) L fun η => η : M _).run' {}
      let ζE := Lean.mkApp (mkConst ``Middle.FrontProg.EnvLit.CLit.ζ) (mkConst lit)
      let ty := Lean.mkApp (mkConst ``Middle.Prim.Eq.PF.TbT) ζE
      let val := mkApp2 (mkConst ``Middle.Prim.Eq.PF.TbT.mk) ζE val
      let noLps : List Name := List.nil
      addDecl (Declaration.defnDecl (mkDefinitionValEx declName noLps ty val
        ReducibilityHints.abbrev DefinitionSafety.safe (List.cons declName List.nil)))
      logInfo m!"{ps.eraseDups.length} entries of {L}"

end Middle.FrontProg.EnvLit.Gen
