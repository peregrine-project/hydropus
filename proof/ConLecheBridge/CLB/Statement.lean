import CLB.Pilot
import MetaleanExt.Compat.OldSet.SetSemantics.Consistency.Environment
import ConLeche.OleanInput
import EraseProof.BErase.Main

open Metalean.OldSet

/-!
# The statement of the bridge

The two set models of the programs lean-to-lambdabox erases: Metalean's model `m : Env.Model E`
of the environment `E` that `ProgEnv P ζ E B` relates to the Lean declarations `P`, and a
con-leche model `model : Name → List Nat → V` of the con-leche constants of `P` (`IsModel`). The
con-leche set theory is Mathlib's `ZFSet` with the universes of Carneiro's hypothesis, which is
Metalean's axiom `Cardinal.exists_inaccessibles` (`clSetTheory`).

* `conv`: a Lean term as con-leche reads it (names, binder information and metadata dropped).
* `entryOf`, `clConstants P`: the con-leche constants of the Lean declarations `P`, as
  con-leche's stream reader reads them (`ConLeche.Frontend.Olean.entryConstants`).
* `catomsOf model nm`: con-leche's values of Metalean's atoms, the constants `nm` names applied to
  their arguments.
* `ModelStep`: **the open step**, the transport of Metalean's model to a con-leche model: a
  con-leche model of `P`'s constants whose constants are related to Metalean's atoms (`sig`, at
  their types; definitions by their bodies), and the translation's adequacy (`adequate`: a Lean
  term reads as its Metalean translation does).
* `bridge_of_atoms` (every con-leche model related on the atoms) and `bridge` (existential): a
  closed pilot-typed term's two values are related at its type.
* `nat_value`: for a first-order program of type `Nat`, con-leche's value of the input is the
  numeral of the value Metalean's derivation computes; `nat_value_berase` takes that derivation
  from `berase_defeq` (the first half of `berase_correct_defeq`).
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u

/-! ## The translation of Lean's terms and declarations -/

/-- A Lean level as con-leche reads it (a metavariable, which no declaration has, reads `0`). -/
def convLevel : Lean.Level → ConLeche.Level
  | .zero => .zero
  | .succ u => .succ (convLevel u)
  | .max u v => .max (convLevel u) (convLevel v)
  | .imax u v => .imax (convLevel u) (convLevel v)
  | .param n => .param (Name.ofLeanName n)
  | .mvar _ => .zero

/-- **A Lean term as con-leche reads it**: names, binder information and metadata dropped; a free
variable or a metavariable, which no stored term has, reads `Sort 0`. -/
def conv : Lean.Expr → ConLeche.Expr
  | .bvar i => .bvar i
  | .fvar _ => .sort .zero
  | .mvar _ => .sort .zero
  | .sort u => .sort (convLevel u)
  | .const n us => .const (Name.ofLeanName n) (us.map convLevel)
  | .app f a => .app (conv f) (conv a)
  | .lam _ t b _ => .lam (conv t) (conv b)
  | .forallE _ t b _ => .forallE (conv t) (conv b)
  | .letE _ t v b _ => .letE (conv t) (conv v) (conv b)
  | .lit (.natVal n) => .lit (.natVal n)
  | .lit (.strVal s) => .lit (.strVal s)
  | .mdata _ e => conv e
  | .proj S i e => .proj (Name.ofLeanName S) i (conv e)

/-- A Lean definition's reducibility hint as con-leche stores it. -/
def convHint : Lean.ReducibilityHints → ConLeche.Frontend.HintsRec
  | .opaque => .«opaque»
  | .abbrev => .«abbrev»
  | .regular n => .regular n.toNat

/-- A definition's safety as lean4export writes it. -/
def safetyString : Lean.DefinitionSafety → String
  | .safe => "safe"
  | .unsafe => "unsafe"
  | .partial => "partial"

/-- A quotient constant's kind as lean4export writes it. -/
def quotString : Lean.QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

/-- **A Lean declaration as con-leche's stream reader reads it.** -/
def entryOf (ci : Lean.ConstantInfo) : ConLeche.Frontend.Olean.CEntryF ConLeche.Name ConLeche.Expr :=
  { name := Name.ofLeanName ci.name, levelParams := ci.levelParams.map Name.ofLeanName,
    type := conv ci.type,
    kind := match ci with
      | .axiomInfo v => .ax v.isUnsafe
      | .defnInfo v => .defn (conv v.value) (convHint v.hints) (safetyString v.safety)
      | .thmInfo v => .thm (conv v.value) (v.all.map Name.ofLeanName)
      | .opaqueInfo v => .opaq (conv v.value) v.isUnsafe
      | .quotInfo v => .quot (quotString v.kind)
      | .inductInfo v => .induct v.numParams v.numIndices (v.all.map Name.ofLeanName)
          (v.ctors.map Name.ofLeanName) v.numNested v.isRec v.isUnsafe v.isReflexive
      | .ctorInfo v => .ctor (Name.ofLeanName v.induct) v.cidx v.numParams v.numFields v.isUnsafe
      | .recInfo v => .recur (v.all.map Name.ofLeanName) v.numParams v.numIndices v.numMotives
          v.numMinors (v.rules.map fun r => (Name.ofLeanName r.ctor, r.nfields, conv r.rhs)) v.k
          v.isUnsafe }

/-- **The con-leche constants of the Lean declarations `P`.** -/
def clConstants (P : List Lean.ConstantInfo) : ConLeche.ConstantInfo → Prop := fun c =>
  ∃ ci ∈ P, c ∈ ConLeche.Frontend.Olean.entryConstants (entryOf ci)

/-! ## con-leche's atoms of a model -/

/-- The con-leche names of Metalean's heads (the Lean names `B` binds them to). -/
structure Names (ζ : Sigs) where
  const : ∀ {kind : ConstKind} {nlevels : Nat}, Head ζ (.const kind nlevels) → ConLeche.Name
  ind : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Fin ι.nsorts → ConLeche.Name
  ctor : ∀ {ι : IndSig}, Head ζ (.inductive ι) → (s : Fin ι.nsorts) → Fin (ι.nctors s) →
    ConLeche.Name
  recr : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Fin ι.nsorts → ConLeche.Name
  quot : Head ζ .quot → QuotKind → ConLeche.Name

section Atoms

variable {V : Type (u + 1)} [ConLeche.SetTheory V] {ζ : Sigs}

/-- Application to a list of arguments, left to right. -/
noncomputable def apps (f : V) : List V → V
  | [] => f
  | a :: as => apps (SetTheory.app f a) as

/-- **con-leche's values of Metalean's atoms**: the named constant at the levels, applied to the
arguments (a constructor to its parameters, ordinary and then recursive fields; a recursor to its
parameters, motives, minor premises, indices and major premise). -/
noncomputable def catomsOf (model : ConLeche.Name → List Nat → V) (nm : Names ζ) : CAtoms V ζ where
  const η lv := model (nm.const η) (List.ofFn lv)
  ind η s lv ps is := apps (model (nm.ind η s) (List.ofFn lv)) (List.ofFn ps ++ List.ofFn is)
  ctor η s c lv ps fds rfs :=
    apps (model (nm.ctor η s c) (List.ofFn lv)) (List.ofFn ps ++ List.ofFn fds ++ List.ofFn rfs)
  recr η s lv l ps ms mins is maj :=
    apps (model (nm.recr η s) (l :: List.ofFn lv))
      (List.ofFn ps ++ List.ofFn ms ++ (List.finRange _).flatMap (fun t => List.ofFn (mins t)) ++
        List.ofFn is ++ (maj :: []))
  quot η l α r := apps (model (nm.quot η .type) (l :: [])) (α :: r :: [])
  quotMk η l α r a := apps (model (nm.quot η .ctor) (l :: [])) (α :: r :: a :: [])
  quotLift η l₁ l₂ α r β f h a :=
    apps (model (nm.quot η .lift) (l₁ :: l₂ :: [])) (α :: r :: β :: f :: h :: a :: [])
  quotInd η l α r β f a := apps (model (nm.quot η .ind) (l :: [])) (α :: r :: β :: f :: a :: [])

end Atoms

/-! ## The set theory -/

set_option warn.classDefReducibility false in
/-- **con-leche's set theory for the bridge**: `ZFSet` with Carneiro's universes, from Metalean's
`Cardinal.exists_inaccessibles`. Its universe
chain is `V_(κ n)` for the very `κ` Metalean's universes use (`Cardinal.inaccessible`). -/
noncomputable abbrev clSetTheory : ConLeche.SetTheory ZFSet.{u} :=
  ConLecheBridge.setTheoryOfCarneiro Cardinal.exists_inaccessibles

section Carneiro

attribute [local instance] clSetTheory

/-- **The two universe chains are the same sets**: con-leche's chain under `clSetTheory` is
Metalean's `U_ n = V_(κ n)`, for the same `κ` (`Cardinal.inaccessible`). -/
theorem univChain_eq_type (n : Nat) : (SetTheory.univChain n : ZFSet.{u}) = ZFSet.type n := rfl

/-- **They are used at different levels**: Metalean's `Sort (n + 1)` is `U_ n`
(`Metalean/SetTheory/ZFC/Universe/Sort.lean`), con-leche's `Sort (n + 1)` holds the types of
`tg (n + 1) = U_ (n + 2)` (`ConLeche/SetTheory/Derive/Tg.lean`, `TypeU.lean`). -/
theorem sort_succ_eq_type (n : Nat) : (ZFSet.sort (n + 1) : ZFSet.{u}) = ZFSet.type n := rfl

theorem tg_succ_eq_type (n : Nat) : (tg (n + 1) : ZFSet.{u}) = ZFSet.type (n + 2) := by
  simp only [tg]
  rfl

/-- Metalean's whole universe of level `n + 1` is a member of the set con-leche's universe of the
same level is carved from: a universe correspondence between the two cannot be bitotal. -/
theorem sort_mem_tg (n : Nat) : (ZFSet.sort (n + 1) : ZFSet.{u}) ∈ (tg (n + 1) : ZFSet.{u}) := by
  rw [sort_succ_eq_type, tg_succ_eq_type]
  exact ZFSet.type_mono (Nat.le_succ (n + 1)) ZFSet.type_mem_succ

end Carneiro

/-- The level values a closed term is read at. -/
def φ₀ : ConLeche.LevelParam → Nat := fun _ => 0

/-! ## The open step and the bridge

Stated for any con-leche set theory on `ZFSet`, such as `clSetTheory`. -/

variable {ζ : Sigs} [ConLeche.SetTheory ZFSet.{u}]

/-- **The open step without adequacy: Metalean's model transported to con-leche.** A con-leche
model of `P`'s constants, con-leche names for Metalean's heads and a relational interpretation of
the inductive types, such that the con-leche constants are related to Metalean's atoms at their
types (when these are small) and interpret the definitions by their bodies. -/
structure ModelCore (P : List Lean.ConstantInfo) (E : Env ζ)
    (m : Env.Model.{u} E) (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop) where
  model : ConLeche.Name → List Nat → ZFSet.{u}
  nm : Names ζ
  D : DAtoms.{u} ZFSet.{u} ζ
  isModel : IsModel ZFSet.{u} model (clConstants P)
  hconst : ∀ {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
    (ls : Fin nlevels → Level 0), Small si ((E.get η).constType{ls}) →
    rel m.atoms (catomsOf model nm) D (Fin.elim0 : Fin 0 → Slot.{u} ZFSet.{u})
      ((E.get η).constType{ls}) (m.atoms (.const η ls)) (model (nm.const η) (List.ofFn fun i => lev (ls i)))
  hdefc : ∀ {nlevels : Nat} (η : Head ζ (.const .def nlevels)) (ls : Fin nlevels → Level 0),
    model (nm.const η) (List.ofFn fun i => lev (ls i)) =
      cden (catomsOf model nm) ![] ((E.get η).defValue{ls})

/-- **The open step: Metalean's model transported to con-leche**, with the adequacy of the
translation: a Lean term reads in con-leche as its Metalean translation does, for the
translations the pilot derivations type (there, constructors and recursors are `Nat`'s and a
two-field structure's, whose argument orders are the same in Lean and in Metalean). -/
structure ModelStep (P : List Lean.ConstantInfo) (E : Env ζ) (B : EraseProof.Binds ζ)
    (m : Env.Model.{u} E) (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop)
    extends ModelCore P E m si where
  adequate : ∀ (e : Lean.Expr) (t T : Metalean.Expr ζ 0 0), EraseProof.TrM0 E B e t →
    PDer E si .nil t t T → Expr.eval model φ₀ σ₀ ρ₀ (conv e) = cden (catomsOf model nm) ![] t

/-- The interpretation of the signature the step gives, with Metalean's definitions from `m`. -/
theorem ModelCore.sigRel {P : List Lean.ConstantInfo} {E : Env ζ}
    {m : Env.Model.{u} E} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop}
    (S : ModelCore P E m si) :
    SigRel E m.atoms (catomsOf S.model S.nm) S.D si where
  hconst η ls := S.hconst η ls
  hdefm η ls := m.sound.defEq η ls
  hdefc η ls := S.hdefc η ls

/-- **The bridge, at one adequate term.** A closed term `t` that the pilot derivations type at
`T`, whose con-leche reading is that of the Lean term `e` (`hadq`): Metalean's value of `t` and
con-leche's value of `e` are related at `T`. -/
theorem bridge_of_adequate {P : List Lean.ConstantInfo} {E : Env ζ}
    {m : Env.Model.{u} E} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop}
    (S : ModelCore P E m si)
    (hnat : IndHeads m.atoms (catomsOf S.model S.nm) S.D E si)
    {e : Lean.Expr} {t T : Metalean.Expr ζ 0 0} (ht : PDer E si .nil t t T)
    (hadq : Expr.eval S.model φ₀ σ₀ ρ₀ (conv e) = cden (catomsOf S.model S.nm) ![] t) :
    rel m.atoms (catomsOf S.model S.nm) S.D (Fin.elim0 : Fin 0 → Slot.{u} ZFSet.{u}) T
      (Expr.denote m.atoms ν₀ ![] t) (Expr.eval S.model φ₀ σ₀ ρ₀ (conv e)) := by
  have h := (fundamental S.sigRel hnat ht Fin.elim0 (fun v => v.elim0)).2.2.1
  rw [hadq]
  have h1 : mlEnv (Fin.elim0 : Fin 0 → Slot.{u} ZFSet.{u}) = ![] := funext fun v => v.elim0
  have h2 : clEnv (Fin.elim0 : Fin 0 → Slot.{u} ZFSet.{u}) = ![] := funext fun v => v.elim0
  simpa only [dml, dcl, h1, h2] using h

/-- **The bridge, for a con-leche model related on the atoms.** A closed term `t` that the pilot
derivations type at `T`, the translation of the Lean term `e`: Metalean's value of `t` and
con-leche's value of `e` are related at `T`. -/
theorem bridge_of_atoms {P : List Lean.ConstantInfo} {E : Env ζ} {B : EraseProof.Binds ζ}
    {m : Env.Model.{u} E} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop}
    (S : ModelStep P E B m si)
    (hnat : IndHeads m.atoms (catomsOf S.model S.nm) S.D E si)
    {e : Lean.Expr} {t T : Metalean.Expr ζ 0 0} (he : EraseProof.TrM0 E B e t)
    (ht : PDer E si .nil t t T) :
    rel m.atoms (catomsOf S.model S.nm) S.D (Fin.elim0 : Fin 0 → Slot.{u} ZFSet.{u}) T
      (Expr.denote m.atoms ν₀ ![] t) (Expr.eval S.model φ₀ σ₀ ρ₀ (conv e)) :=
  bridge_of_adequate S.toModelCore hnat ht (S.adequate e t T he ht)

/-- **The bridge (existential).** Under the open step, there is a con-leche model of `P`'s
constants in which every closed pilot-typed term's con-leche value is related to its Metalean
value at its type. -/
theorem bridge {P : List Lean.ConstantInfo} {E : Env ζ} {B : EraseProof.Binds ζ}
    {m : Env.Model.{u} E} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop}
    (S : ModelStep P E B m si)
    (hnat : IndHeads m.atoms (catomsOf S.model S.nm) S.D E si) :
    ∃ (model : ConLeche.Name → List Nat → ZFSet.{u}) (nm : Names ζ) (D : DAtoms.{u} ZFSet.{u} ζ),
      IsModel ZFSet.{u} model (clConstants P) ∧
      ∀ (e : Lean.Expr) (t T : Metalean.Expr ζ 0 0), EraseProof.TrM0 E B e t →
        PDer E si .nil t t T →
        rel m.atoms (catomsOf model nm) D (Fin.elim0 : Fin 0 → Slot.{u} ZFSet.{u}) T
          (Expr.denote m.atoms ν₀ ![] t) (Expr.eval model φ₀ σ₀ ρ₀ (conv e)) :=
  ⟨S.model, S.nm, S.D, S.isModel, fun _ _ _ he ht => bridge_of_atoms S hnat he ht⟩

/-! ## The corollary: first-order programs of type `Nat` -/

/-- Metalean's `Nat` at its head. -/
abbrev natTy (ηNat : Head ζ (.inductive EraseProof.natSig)) : Metalean.Expr ζ 0 0 :=
  .ind ηNat 0 Fin.elim0 Fin.elim0 Fin.elim0

/-- **The two models' `Nat`, for the corollary**: `NatHyp` at the head `ηN`, which the step's
names read as the prelude's `Nat.zero` and `Nat.succ`. -/
structure NatStep {P : List Lean.ConstantInfo} {E : Env ζ}
    {m : Env.Model.{u} E} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop}
    (S : ModelCore P E m si) (ηN : Head ζ (.inductive EraseProof.natSig)) : Prop where
  hyp : NatHyp m.atoms (catomsOf S.model S.nm) S.D E ηN
  hzero : S.nm.ctor ηN 0 0 = natZeroName
  hsucc : S.nm.ctor ηN 0 1 = natSuccName

/-- con-leche's reading of Metalean's numeral `k`, through the prelude's names, is the literal's
value `natLitVal model k`. -/
theorem zc_catomsOf {P : List Lean.ConstantInfo} {E : Env ζ}
    {m : Env.Model.{u} E} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop}
    {S : ModelCore P E m si} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hN : NatStep S ηN) (k : Nat) : zc (catomsOf S.model S.nm) ηN k = natLitVal S.model k := by
  induction k with
  | zero =>
    simp only [zc, EraseProof.natLitM, cden, catomsOf, hN.hzero, natLitVal]
    rfl
  | succ k ih =>
    simp only [zc, EraseProof.natLitM, cden, catomsOf, hN.hsucc, natLitVal] at ih ⊢
    rw [← ih]
    rfl

/-- **The corollary, at one adequate term.** A closed Lean term `e` whose con-leche reading is that
of `t` (`hadq`), `t` typed at `Nat` by the pilot derivations and proved by Metalean equal to the
numeral `n`: in the con-leche model of the step, `e` reads as the numeral `n`. -/
theorem nat_value_of_adequate {P : List Lean.ConstantInfo} {E : Env ζ}
    {m : Env.Model.{u} E} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop}
    (S : ModelCore P E m si) {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hN : NatStep S ηN) (hwf : EnvWF E)
    (hnat : IndHeads m.atoms (catomsOf S.model S.nm) S.D E si)
    {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} {n : Nat}
    (ht : PDer E si .nil t t (natTy ηN))
    (hval : E[.nil] ⊢ t ≡ EraseProof.natLitM ηN n : natTy ηN)
    (hadq : Expr.eval S.model φ₀ σ₀ ρ₀ (conv e) = cden (catomsOf S.model S.nm) ![] t) :
    ∃ model : ConLeche.Name → List Nat → ZFSet.{u}, IsModel ZFSet.{u} model (clConstants P) ∧
      Expr.eval model φ₀ σ₀ ρ₀ (conv e) = natLitVal model n := by
  refine ⟨S.model, S.isModel, ?_⟩
  have hr := bridge_of_adequate S hnat ht hadq
  have hsem := (soundness m.semDecls m.semDeclRules hwf hval ![] SemCtx.nil).eq
  rw [hN.hyp.rel_ind] at hr
  have hcore := hr.2.2
  rw [show Expr.denote m.atoms ν₀ ![] t = zm m.atoms ηN n by
    rw [show Expr.denote m.atoms ν₀ ![] t = Expr.denote m.atoms ν₀ ![] (EraseProof.natLitM ηN n)
      from hsem, denote_natLitM]] at hcore
  rw [natRel_eq (hN.hyp.hX Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0).injm hcore,
    zc_catomsOf hN]

/-- **The corollary.** A closed Lean term `e` whose translation `t` the pilot derivations type at
`Nat`, and that Metalean proves equal to the numeral `n`: in the con-leche model of the step,
`e` reads as the numeral `n`. -/
theorem nat_value {P : List Lean.ConstantInfo} {E : Env ζ} {B : EraseProof.Binds ζ}
    {m : Env.Model.{u} E} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop}
    (S : ModelStep P E B m si) {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hN : NatStep S.toModelCore ηN) (hwf : EnvWF E)
    (hnat : IndHeads m.atoms (catomsOf S.model S.nm) S.D E si)
    {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} {n : Nat} (he : EraseProof.TrM0 E B e t)
    (ht : PDer E si .nil t t (natTy ηN))
    (hval : E[.nil] ⊢ t ≡ EraseProof.natLitM ηN n : natTy ηN) :
    ∃ model : ConLeche.Name → List Nat → ZFSet.{u}, IsModel ZFSet.{u} model (clConstants P) ∧
      Expr.eval model φ₀ σ₀ ρ₀ (conv e) = natLitVal model n :=
  nat_value_of_adequate S.toModelCore hN hwf hnat ht hval (S.adequate e t _ he ht)

end CLB
