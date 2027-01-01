import LcnfProof.Sim.Rel
import LcnfProof.Init.TargetD

/-!
# The statements of the simulation

`SimCode Γ P n`, `SimLet Γ P n`, `SimApp Γ P n`: the forward simulation of `evalCodeT`,
`evalLetT` and `applyValT` at clock `n`. `GlobalSim`: the case of `applyValT` on a partial
application of a global declaration or builtin, and the reference to a global name (proved in
`Sim/Global.lean`). `EnvOk`, `HeadOk`, `NatOk`, `PrimOk`: what the simulation needs of the λ□
environment.

`natRealizer F`: the realizer of the builtin axioms (`natPrimsS` on decoded arguments, the result
read back).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.Sim

/-- A λ□ argument of a builtin as a source value. -/
def decodeArg : LBTerm → Option Val
  | .prim ⟨.primInt, b⟩ => some (.nat b.toNat)
  | .fix [] n => some (.nat n)
  | .box => some .erased
  | _ => none

theorem decodeArg_natTerm {m : Nat} : decodeArg (natTerm m) = some (.nat m) := by
  by_cases h : m < natBound
  · rw [natTerm_lt h]
    simp only [decodeArg, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by simpa [natBound] using h)]
  · rw [natTerm_ge h]; rfl

/-- The realizer of the builtins: the axiom `toKername n` of a builtin `n` computes `natPrimsS n`
on its decoded arguments and returns the readback of the result. -/
def natRealizer (F : Name → Option ConstantInfo) : Realizer := fun kn =>
  match builtinNames.find? (fun n => toKername n == kn) with
  | some n => (natPrimsS n).map fun (ar, g) =>
      (ar, fun ts => do
        let vs ← ts.mapM decodeArg
        let v ← g vs
        pure (readback F v))
  | none => none

section
variable (Γ : Ctx) (X : Name → Prop) (P : Prog) (R : Realizer) (lenv : GlobalDeclarations)

/-- λ□ evaluation with the realizer, under the flags of MetaRocq's `erases_correct`: the
deterministic `LBEvalPD` (`Init/TargetD.lean`), whose rule `appCong` does not apply to a function
headed by a realised axiom. -/
abbrev Ev : LBTerm → LBTerm → Prop := LBEvalPD R defaultFlags lenv

def SimCodeX (n : Nat) : Prop :=
  ∀ ρ g c tc v, EnvRelX Γ X ρ g → TrCodeX Γ X c tc → evalCodeT Γ.F P n ρ c = .ok v →
    ∃ t, Ev R lenv (subst g tc) t ∧ VX Γ X v t

def SimLetX (n : Nat) : Prop :=
  ∀ ρ g lv tv v, EnvRelX Γ X ρ g → TrLetX Γ X lv tv → evalLetT Γ.F P n ρ lv = .ok v →
    ∃ t, Ev R lenv (subst g tv) t ∧ VX Γ X v t

/-- The application of a term `Y` that evaluates to a value related to `fv`, to terms `As` that
evaluate to values related to `vs`. -/
def SimAppX (n : Nat) : Prop :=
  ∀ fv ft vs ts r Y As, VX Γ X fv ft → VLX Γ X vs ts → Ev R lenv Y ft → List.Forall₂ (Ev R lenv) As ts →
    applyValT Γ.F P n fv vs = .ok r → ∃ t, Ev R lenv (mkApps Y As) t ∧ VX Γ X r t

def SimAllX (n : Nat) : Prop := SimCodeX Γ X P R lenv n ∧ SimLetX Γ X P R lenv n ∧ SimAppX Γ X P R lenv n

/-- Global calls, partial applications, over-application, recursion through the component
fixpoints, and builtins. `app`: the case of `applyValT` on a value `Val.fn c us`, from the
simulation at the clock of the callee's body. `ref`: a reference `.const c us args` to a global
declaration or builtin `c` (not a constructor), translated to its head applied to the
arguments. -/
structure GlobalSimX : Prop where
  app : ∀ n, SimAllX Γ X P R lenv n → ∀ c us ft vs ts r Y As, VX Γ X (.fn c us) ft → VLX Γ X vs ts →
    Ev R lenv Y ft → List.Forall₂ (Ev R lenv) As ts → vs ≠ [] →
    applyValT Γ.F P (n + 1) (.fn c us) vs = .ok r → ∃ t, Ev R lenv (mkApps Y As) t ∧ VX Γ X r t
  ref : ∀ n, SimAllX Γ X P R lenv n → ∀ ρ g c us args u h v, EnvRelX Γ X ρ g →
    (∀ ci, Γ.F c = some (.ctorInfo ci) → False) → c ≠ ``Nat.succ → Γ.H c h →
    evalLetT Γ.F P (n + 1) ρ (.const c us args u) = .ok v →
    ∃ t, Ev R lenv (subst g (mkApps h (argsT args))) t ∧ VX Γ X v t

/-- The heads of builtins are realized axioms: a builtin `c` of arity `ar` whose head is
`.const kn` has `0 < ar`, `kn` is an axiom (an entry `⟨none⟩`), and the realizer implements `kn`
with arity `ar`. (`VX.eval` uses it for the partial applications of builtins.) -/
def PrimOk : Prop :=
  ∀ c ar kn, Γ.D c = none → (∀ ci, Γ.F c = some (.ctorInfo ci) → False) → c ≠ ``Nat.succ →
    Γ.Ar c = some ar →
    Γ.H c (.const kn) →
    0 < ar ∧ lookupConst lenv kn = some ⟨none⟩ ∧ ∃ g, R kn = some (ar, g)

/-- The heads of global names are closed and without free variables. -/
def HeadOk : Prop := ∀ c h, Γ.H c h → closedn 0 h = true ∧ NoFV h

/-- The constructors of `Γ.C` are in the λ□ environment, with their numbers of parameters and
fields, in a non-propositional inductive; `Bool` is `Γ.boolInd`. -/
structure EnvOk : Prop where
  ctor : ∀ c ind cidx np nf, Γ.C c → ctorTab Γ.F c = some (ind, cidx, np, nf) → c ≠ ``Nat.zero →
    c ≠ ``Nat.succ → ∃ mib oib cb, lookupCtor lenv ind cidx = some (mib, oib, cb) ∧
      mib.npars = np ∧ cb.nargs = nf ∧ oib.propositional = false
  /-- A constructor is one of its inductive's constructors. -/
  ctorMem : ∀ c ci iv, Γ.F c = some (.ctorInfo ci) → Γ.F ci.induct = some (.inductInfo iv) →
    c ∈ iv.ctors
  /-- `Nat` is not proposition-like. -/
  natNotProp : propLike Γ.F ``Nat = false
  boolFalse : ctorTab Γ.F ``Bool.false = some (Γ.boolInd, 0, 0, 0)
  boolTrue : ctorTab Γ.F ``Bool.true = some (Γ.boolInd, 1, 0, 0)

/-- What the simulation needs of the source program: its constructors are those of `ctorTab`,
except `Nat.succ`, which is a builtin. -/
structure ProgOk (Γ : Ctx) (P : Prog) : Prop where
  ctor : ∀ c np nf, P.ctor? c = some (np, nf) →
    c ≠ ``Nat.succ ∧ ∃ ind cidx, ctorTab Γ.F c = some (ind, cidx, np, nf)
  ctorOf : ∀ c ind cidx np nf, ctorTab Γ.F c = some (ind, cidx, np, nf) → c ≠ ``Nat.succ →
    P.ctor? c = some (np, nf)
  zero : P.ctor? ``Nat.zero = some (0, 0)
  succDecl : P.decl? ``Nat.succ = none
  succPrim : P.prim? ``Nat.succ = natPrimsS ``Nat.succ

/-- The builtins that the translation itself emits: `Nat.add` (for `Nat.succ`), `Nat.beq` and
`Nat.sub` (for `cases` on `Nat`), and those of a split literal. -/
structure NatOk : Prop where
  add : ∀ h m, Γ.H ``Nat.add h →
    Ev R lenv (.app (.app h (natTerm m)) (natTerm 1)) (natTerm (m + 1))
  beq : ∀ h m, Γ.H ``Nat.beq h →
    Ev R lenv (.app (.app h (natTerm m)) (natTerm 0))
      (.construct Γ.boolInd (if m = 0 then 1 else 0) [])
  sub : ∀ h m, Γ.H ``Nat.sub h →
    Ev R lenv (.app (.app h (natTerm (m + 1))) (natTerm 1)) (natTerm m)
  /-- The split of a literal `n`: `Nat.add (Nat.shiftLeft hi 62) lo` evaluates to `n`, if `hi` evaluates to `n >>> 62`. -/
  split : ∀ ha hs hi n, Γ.H ``Nat.add ha → Γ.H ``Nat.shiftLeft hs → Ev R lenv hi (natTerm (n >>> Erasure.natLimbBits)) →
    Ev R lenv (.app (.app ha (.app (.app hs hi) (natTerm Erasure.natLimbBits))) (natTerm (n % 2 ^ Erasure.natLimbBits))) (natTerm n)

/-- **The extern constructors of `X` are realised as constructors**: for a
constructor `c ∈ X` of the inductive `ind` with index `cidx`, `np` parameters and `nf` fields
(`ctorTab`), the axiom `toKername c` is an environment entry `⟨none⟩` that the realizer
implements with arity `np + nf > 0`, and on arguments related to source values it returns a
value related to the constructor value. (The clause `prim` of `GlobalsOk` with the constructor
as the builtin's function.) -/
def CtorXOk : Prop :=
  ∀ c ind cidx np nf, X c → Γ.C c → ctorTab Γ.F c = some (ind, cidx, np, nf) →
    c ≠ ``Nat.zero → c ≠ ``Nat.succ →
    0 < np + nf ∧ lookupConst lenv (toKername c) = some ⟨none⟩ ∧
      ∃ g, R (toKername c) = some (np + nf, g) ∧
        ∀ vs ts, VLX Γ X vs ts → vs.length = np + nf → ∃ t, g ts = some t ∧ VX Γ X (.ctor c vs) t

/-- Without extern constructors `CtorXOk` holds. -/
theorem ctorXOk_noX : CtorXOk Γ noX R lenv := fun _ _ _ _ _ h => h.elim

end

/-! ## The statements without extern constructors -/

abbrev SimCode (Γ : Ctx) := SimCodeX Γ noX
abbrev SimLet (Γ : Ctx) := SimLetX Γ noX
abbrev SimApp (Γ : Ctx) := SimAppX Γ noX
abbrev SimAll (Γ : Ctx) := SimAllX Γ noX
abbrev GlobalSim (Γ : Ctx) := GlobalSimX Γ noX

end LcnfProof.Sim
