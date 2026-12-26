import CLAccept.Carve.Extend
import CLStandalone.Carve.EP
import CLAccept.Carve.MathlibBase

/-!
# The Metalean heads of an inductive block's constants

Metalean's inductive formers are saturated: `.ind η s ls ps is`, `.ctor η s c ls ps fds recFds`,
`.recr η s ls l ps ms mins is maj`. A con-leche constant naming a type former, a constructor or a
recursor is read through the binding `B` (`CBinds`) as a closed head term natural in its levels
(`CHead`); for the three kinds of a block that term is Metalean's η-expansion
(`Metalean.Frontend.indTerm`, `ctorTerm`, `recrTerm`, `ML Frontend/Translate.lean:103-195`),
which lean-to-lambdabox's `TrM` uses for heads that do not saturate (`SatTr.indEta`, `ctorEta`,
`recrEta`, `proof/EraseProof/Spec.lean:263-300`). Naturality in the levels is
`CLStandalone.EP.indTerm_instL`, `ctorTerm_instL`, `recrTerm_instL`; weakening along the signature is
`CLStandalone.EP.indTerm_map`, `ctorTerm_map`, `recrTerm_map`.

The constructor and recursor η-terms are partial (`Except`): they fail when the field order is
not a permutation (`orderMaps?`). Their heads take the success at the level parameters
(`hok`), which gives the success at every level vector.

Recursors: a recursor that eliminates into every universe has one more level parameter than the
block (the motive's universe, first, as Lean's kernel generates it, `mk_rec_infos`), else the
motive's universe is `Prop`, `Level.zero` (`recrHeadL`, `recrHead0`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head Expr Level Inductive IndSig)
open CategoryTheory

variable {ζ : Sigs}

/-- The level vector of the parameters themselves. -/
def paramLs (k : Nat) : Fin k → Level k := fun i => .param i

theorem paramLs_inst {k ℓ : Nat} (ls : Fin k → Level ℓ) : (fun i => (paramLs k i){ls}) = ls := by
  funext i; rfl

theorem paramLs_instV {k ℓ : Nat} (ls : Fin k → Level ℓ) : (paramLs k){ls} = ls := by
  funext i; rfl

/-! ## Type formers -/

/-- The head of the type former of sort `s` of the block `I` at `η`. -/
def indHead {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) :
    CHead ζ where
  nl := ι.nlevels
  term ls := Metalean.Frontend.indTerm I η s ls
  term_inst ls σ := CLStandalone.EP.indTerm_instL I η s ls σ

/-! ## Constructors -/

/-- The term of a constructor's head (the η-term where it is defined). -/
def ctorTermD {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (mo : List Nat) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    Expr ζ ℓ 0 :=
  match Metalean.Frontend.ctorTerm I η s c ls mo with
  | .ok t => t
  | .error _ => .sort .zero

theorem ctorTerm_ok_all {ι : IndSig} {I : Inductive ζ ι} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {mo : List Nat} {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.ctorTerm I η s c (paramLs ι.nlevels) mo = .ok t₀) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) :
    Metalean.Frontend.ctorTerm I η s c ls mo = .ok t₀{ls} := by
  have := CLStandalone.EP.ctorTerm_instL I η s c (paramLs ι.nlevels) mo ls hok
  rwa [paramLs_instV] at this

theorem ctorTermD_eq {ι : IndSig} {I : Inductive ζ ι} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {mo : List Nat} {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.ctorTerm I η s c (paramLs ι.nlevels) mo = .ok t₀) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) : ctorTermD I η s c mo ls = t₀{ls} := by
  unfold ctorTermD; rw [ctorTerm_ok_all hok ls]

/-- The head of constructor `c` of sort `s` with Metalean field order `mo`, given the η-term at
the level parameters. -/
def ctorHead {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (mo : List Nat) {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.ctorTerm I η s c (paramLs ι.nlevels) mo = .ok t₀) : CHead ζ where
  nl := ι.nlevels
  term ls := ctorTermD I η s c mo ls
  term_inst ls σ := by
    rw [ctorTermD_eq hok, ctorTermD_eq hok, Expr.instL_instL]; rfl

/-! ## Recursors -/

/-- The term of a recursor's head that eliminates into every universe: level `0` is the motive's
universe, levels `1 …` the block's. -/
def recrTermL {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (mos : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat) {ℓ : Nat}
    (ls : Fin (ι.nlevels + 1) → Level ℓ) : Expr ζ ℓ 0 :=
  match Metalean.Frontend.recrTerm I η s (fun i => ls i.succ) (ls 0) mos with
  | .ok t => t
  | .error _ => .sort .zero

theorem recrTermL_eq {ι : IndSig} {I : Inductive ζ ι} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {mos : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat}
    {t₀ : Expr ζ (ι.nlevels + 1) 0}
    (hok : Metalean.Frontend.recrTerm I η s (fun i => paramLs (ι.nlevels + 1) i.succ)
      (paramLs (ι.nlevels + 1) 0) mos = .ok t₀) {ℓ : Nat} (ls : Fin (ι.nlevels + 1) → Level ℓ) :
    recrTermL I η s mos ls = t₀{ls} := by
  have := CLStandalone.EP.recrTerm_instL I η s _ _ mos ls hok
  unfold recrTermL
  have e : Metalean.Frontend.recrTerm I η s (fun i => ls i.succ) (ls 0) mos = .ok t₀{ls} := this
  rw [e]

/-- The head of the recursor of sort `s` that eliminates into every universe. -/
def recrHeadL {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (mos : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat) {t₀ : Expr ζ (ι.nlevels + 1) 0}
    (hok : Metalean.Frontend.recrTerm I η s (fun i => paramLs (ι.nlevels + 1) i.succ)
      (paramLs (ι.nlevels + 1) 0) mos = .ok t₀) : CHead ζ where
  nl := ι.nlevels + 1
  term ls := recrTermL I η s mos ls
  term_inst ls σ := by rw [recrTermL_eq hok, recrTermL_eq hok, Expr.instL_instL]; rfl

/-- The term of a recursor's head into `Prop`. -/
def recrTerm0 {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (mos : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) : Expr ζ ℓ 0 :=
  match Metalean.Frontend.recrTerm I η s ls .zero mos with
  | .ok t => t
  | .error _ => .sort .zero

theorem recrTerm0_eq {ι : IndSig} {I : Inductive ζ ι} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {mos : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat}
    {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.recrTerm I η s (paramLs ι.nlevels) .zero mos = .ok t₀) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) : recrTerm0 I η s mos ls = t₀{ls} := by
  have := CLStandalone.EP.recrTerm_instL I η s _ _ mos ls hok
  unfold recrTerm0
  rw [paramLs_instV] at this
  have e : Metalean.Frontend.recrTerm I η s ls .zero mos = .ok t₀{ls} := this
  rw [e]

/-- The head of the recursor of sort `s` into `Prop`. -/
def recrHead0 {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (mos : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat) {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.recrTerm I η s (paramLs ι.nlevels) .zero mos = .ok t₀) :
    CHead ζ where
  nl := ι.nlevels
  term ls := recrTerm0 I η s mos ls
  term_inst ls σ := by rw [recrTerm0_eq hok, recrTerm0_eq hok, Expr.instL_instL]; rfl

/-! ## Along a signature prefix -/

theorem indHead_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ι : IndSig} (I : Inductive ζ₁ ι)
    (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    ((indHead I η s).map pre).term ls = (indHead (I.map pre) (η.map pre) s).term ls :=
  CLStandalone.EP.indTerm_map pre I η s ls

end CLAccept
