import Hydropus.Univ.PartialEnv
import NaturalModel.Er.Gen.EnvEq

/-!
# Certificates for derivations at bounded levels

A certificate is a list of rule instances (`Step`), each with the positions of its premises. `run` goes through the list, and accepts an instance
if its premises are conclusions of earlier ones and the condition holds for its conclusion.

* `Step.sound`: each rule instance is correct. One case for each rule.
* **`run_sound`: each conclusion of an accepted certificate has a derivation `DefeqP`.**
* **`EnvCert.sound`: accepted certificates for the entries of an environment give `EnvP`.**

The proof uses no metatheory of `Defeq`: no substitution, regularity or injectivity. A program that finds certificates need not be verified.
-/

set_option autoImplicit false
set_option Elab.async false

open Metalean

namespace Pm.Metalean.StructSemantics.Cert

variable {ζ : Sigs} {ℓ : ℕ}

/-- A judgement. -/
structure Jd (ζ : Sigs) (ℓ : ℕ) where
  {n : ℕ}
  Γ : Ctx ζ ℓ 0 n
  a : Expr ζ ℓ n
  b : Expr ζ ℓ n
  t : Expr ζ ℓ n

/-- The judgement `a : t`. -/
abbrev Jd.ty {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (a t : Expr ζ ℓ n) : Jd ζ ℓ := ⟨Γ, a, a, t⟩

/-- An instance of a rule of `Defeq`. -/
inductive Step (E : Env ζ) (ℓ : ℕ) : Type
  | var {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (v : Var n) (l : Level ℓ)
  | symm {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (a b t : Expr ζ ℓ n)
  | trans {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (a b c t : Expr ζ ℓ n)
  | sort {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (l : Level ℓ)
  | const {n nl : ℕ} {kind : ConstKind} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.const kind nl)) (ls : Fin nl → Level ℓ) (l : Level ℓ)
  | ind {n : ℕ} {ι : IndSig} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
      (ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n) (is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n)
  | ctor {n : ℕ} {ι : IndSig} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Level ℓ) (ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n) (fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
      (rs₁ rs₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) (fl : Fin (ι.ctors s c).nfields → Level ℓ)
      (rl : Fin (ι.ctors s c).nrecFields → Level ℓ)
  | recr {n : ℕ} {ι : IndSig} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
      (ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n) (ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n)
      (mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n) (is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n)
      (maj₁ maj₂ : Expr ζ ℓ n) (h : (E.get η).block.RecAllowed l)
  | app {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (l₁ l₂ : Level ℓ) (f₁ f₂ a₁ a₂ t : Expr ζ ℓ n) (t' : Expr ζ ℓ (n + 1))
  | lam {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (l₁ l₂ : Level ℓ) (t₁ t₂ : Expr ζ ℓ n) (e₁ e₂ t' : Expr ζ ℓ (n + 1))
  | pi {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (l₁ l₂ : Level ℓ) (t₁ t₂ : Expr ζ ℓ n) (t₁' t₂' : Expr ζ ℓ (n + 1))
  | conv {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (l : Level ℓ) (a b t₁ t₂ : Expr ζ ℓ n)
  | beta {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (l₁ l₂ : Level ℓ) (e t : Expr ζ ℓ n) (e' t' : Expr ζ ℓ (n + 1))
  | zeta {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (l₁ l₂ : Level ℓ) (t v r : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1))
  | eta {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (l₁ l₂ : Level ℓ) (e t : Expr ζ ℓ n) (t' : Expr ζ ℓ (n + 1))
  | etaStruct {n : ℕ} {ι : IndSig} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n)
      (h : (E.get η).block.IsStructure s c)
  | proofIrrel {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (p h₁ h₂ : Expr ζ ℓ n)
  | iota {n : ℕ} {ι : IndSig} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : Fin ι.nsorts → Expr ζ ℓ n)
      (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n) (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
      (rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) (h : (E.get η).block.LargeElim)
  | quot {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .quot) (l : Level ℓ) (α₁ α₂ r₁ r₂ : Expr ζ ℓ n)
  | quotMk {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .quot) (l : Level ℓ) (α₁ α₂ r₁ r₂ a₁ a₂ : Expr ζ ℓ n)
  | quotLift {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .quot) (l₁ l₂ : Level ℓ) (α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ ℓ n)
  | quotInd {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .quot) (l : Level ℓ) (α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ : Expr ζ ℓ n)
  | quotIota {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .quot) (l₁ l₂ : Level ℓ) (α r β f h a : Expr ζ ℓ n)
  | delta {n nl : ℕ} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.const .def nl)) (ls : Fin nl → Level ℓ) (u : Level ℓ)

variable {E : Env ζ}

/-- The conclusion of a rule instance. -/
def Step.concl : Step E ℓ → Jd ζ ℓ
  | .var Γ v _ => .ty Γ (.var v) (Γ.get v)
  | .symm Γ a b t => ⟨Γ, b, a, t⟩
  | .trans Γ a _ c t => ⟨Γ, a, c, t⟩
  | .sort Γ l => .ty Γ (.sort l) (.sort (.succ l))
  | .const Γ η ls _ => .ty Γ (.const η ls) (E.get η).constType{ls}.wkClosed
  | .ind Γ η s ls ps₁ ps₂ is₁ is₂ => ⟨Γ, .ind η s ls ps₁ is₁, .ind η s ls ps₂ is₂, .sort (E.get η).block.level{ls}⟩
  | .ctor Γ η s c ls ps₁ ps₂ fds₁ fds₂ rs₁ rs₂ _ _ =>
    ⟨Γ, .ctor η s c ls ps₁ fds₁ rs₁, .ctor η s c ls ps₂ fds₂ rs₂, .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)⟩
  | .recr Γ η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ _ =>
    ⟨Γ, .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁, .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂, Inductive.motiveResult (ms₁ s) is₁ maj₁⟩
  | .app Γ _ _ f₁ f₂ a₁ a₂ _ t' => ⟨Γ, .app f₁ a₁, .app f₂ a₂, t'.inst a₁⟩
  | .lam Γ _ _ t₁ t₂ e₁ e₂ t' => ⟨Γ, .lam t₁ e₁, .lam t₂ e₂, .forallE t₁ t'⟩
  | .pi Γ l₁ l₂ t₁ t₂ t₁' t₂' => ⟨Γ, .forallE t₁ t₁', .forallE t₂ t₂', .sort (.imax l₁ l₂)⟩
  | .conv Γ _ a b _ t₂ => ⟨Γ, a, b, t₂⟩
  | .beta Γ _ _ e t e' t' => ⟨Γ, .app (.lam t e') e, e'.inst e, t'.inst e⟩
  | .zeta Γ _ _ t v r e' => ⟨Γ, .letE t v e', e'.inst v, r⟩
  | .eta (n := n) Γ _ _ e t t' => ⟨Γ, .lam t (.app e.wk (.var (Fin.last n))), e, .forallE t t'⟩
  | .etaStruct Γ η s _ ls ps is maj h => ⟨Γ, h.rebuildTerm η ls ps maj, maj, .ind η s ls ps is⟩
  | .proofIrrel Γ p h₁ h₂ => ⟨Γ, h₁, h₂, p⟩
  | .iota Γ η s c ls u ps ms mins fds rs _ => ⟨Γ, (E.get η).block.iotaLhs η ls u ps ms mins s c fds rs,
      (E.get η).block.iotaRhs η ls u ps ms mins s c fds rs, (E.get η).block.iotaType η ls ps ms s c fds rs⟩
  | .quot Γ η l α₁ α₂ r₁ r₂ => ⟨Γ, .quot η l α₁ r₁, .quot η l α₂ r₂, .sort (.max .one l)⟩
  | .quotMk Γ η l α₁ α₂ r₁ r₂ a₁ a₂ => ⟨Γ, .quotMk η l α₁ r₁ a₁, .quotMk η l α₂ r₂ a₂, .quot η l α₁ r₁⟩
  | .quotLift Γ η l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ =>
    ⟨Γ, .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁, .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂, β₁⟩
  | .quotInd Γ η l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ => ⟨Γ, .quotInd η l α₁ r₁ β₁ f₁ a₁, .quotInd η l α₂ r₂ β₂ f₂ a₂, .app β₁ a₁⟩
  | .quotIota Γ η l₁ l₂ α r β f h a => ⟨Γ, .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a), .app f a, β⟩
  | .delta Γ η ls _ => ⟨Γ, .const η ls, (E.get η).defValue{ls}.wkClosed, (E.get η).constType{ls}.wkClosed⟩

/-- The premises of a rule instance. -/
def Step.prems : Step E ℓ → List (Jd ζ ℓ)
  | .var Γ v l => [.ty Γ (Γ.get v) (.sort l)]
  | .symm Γ a b t => [⟨Γ, a, b, t⟩]
  | .trans Γ a b c t => [⟨Γ, a, b, t⟩, ⟨Γ, b, c, t⟩]
  | .sort _ _ => []
  | .const Γ η ls l => [.ty Γ (E.get η).constType{ls}.wkClosed (.sort l)]
  | .ind Γ η s ls ps₁ ps₂ is₁ is₂ =>
    List.ofFn (fun p => ⟨Γ, ps₁ p, ps₂ p, (E.get η).block.paramType ls ps₁ p⟩) ++
    List.ofFn (fun i => ⟨Γ, is₁ i, is₂ i, (E.get η).block.indexType ls s ps₁ is₁ i⟩)
  | .ctor Γ η s c ls ps₁ ps₂ fds₁ fds₂ rs₁ rs₂ fl rl =>
    ⟨Γ, .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁),
      .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂), .sort (E.get η).block.level{ls}⟩ ::
    (List.ofFn (fun p => ⟨Γ, ps₁ p, ps₂ p, (E.get η).block.paramType ls ps₁ p⟩) ++
    (List.ofFn (fun f => ⟨Γ, fds₁ f, fds₂ f, ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f⟩) ++
    (List.ofFn (fun f => ⟨Γ, rs₁ f, rs₂ f, ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f⟩) ++
    (List.ofFn (fun f => ⟨Γ, ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f,
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f, .sort (fl f)⟩) ++
    List.ofFn (fun f => ⟨Γ, ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f,
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f, .sort (rl f)⟩)))))
  | .recr Γ η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ _ =>
    ⟨Γ, maj₁, maj₂, .ind η s ls ps₁ is₁⟩ ::
    ⟨Γ, Inductive.motiveResult (ms₁ s) is₁ maj₁, Inductive.motiveResult (ms₂ s) is₂ maj₂, .sort l⟩ ::
    (List.ofFn (fun p => ⟨Γ, ps₁ p, ps₂ p, (E.get η).block.paramType ls ps₁ p⟩) ++
    (List.ofFn (fun s => ⟨Γ, ms₁ s, ms₂ s, (E.get η).block.motiveType η ls ps₁ l s⟩) ++
    ((List.ofFn fun s => List.ofFn fun c => ⟨Γ, mins₁ s c, mins₂ s c, (E.get η).block.caseFnType η ls ps₁ ms₁ s c⟩).flatten ++
    List.ofFn (fun i => ⟨Γ, is₁ i, is₂ i, (E.get η).block.indexType ls s ps₁ is₁ i⟩))))
  | .app Γ l₁ l₂ f₁ f₂ a₁ a₂ t t' => [.ty Γ t (.sort l₁), .ty (Γ.snoc t) t' (.sort l₂), ⟨Γ, f₁, f₂, .forallE t t'⟩, ⟨Γ, a₁, a₂, t⟩,
      ⟨Γ, t'.inst a₁, t'.inst a₂, .sort l₂⟩]
  | .lam Γ l₁ l₂ t₁ t₂ e₁ e₂ t' => [⟨Γ, t₁, t₂, .sort l₁⟩, .ty (Γ.snoc t₁) t' (.sort l₂), .ty (Γ.snoc t₂) t' (.sort l₂),
      ⟨Γ.snoc t₁, e₁, e₂, t'⟩, ⟨Γ.snoc t₂, e₁, e₂, t'⟩]
  | .pi Γ l₁ l₂ t₁ t₂ t₁' t₂' => [⟨Γ, t₁, t₂, .sort l₁⟩, ⟨Γ.snoc t₁, t₁', t₂', .sort l₂⟩, ⟨Γ.snoc t₂, t₁', t₂', .sort l₂⟩]
  | .conv Γ l a b t₁ t₂ => [⟨Γ, t₁, t₂, .sort l⟩, ⟨Γ, a, b, t₁⟩]
  | .beta Γ l₁ l₂ e t e' t' => [.ty Γ t (.sort l₁), .ty (Γ.snoc t) t' (.sort l₂), .ty (Γ.snoc t) e' t', .ty Γ e t,
      .ty Γ (t'.inst e) (.sort l₂), .ty Γ (e'.inst e) (t'.inst e)]
  | .zeta Γ l₁ l₂ t v r e' => [.ty Γ t (.sort l₁), .ty Γ v t, .ty Γ r (.sort l₂), .ty Γ (e'.inst v) r]
  | .eta (n := n) Γ l₁ l₂ e t t' => [.ty Γ t (.sort l₁), .ty (Γ.snoc t) t' (.sort l₂), .ty (Γ.snoc t) t.wk (.sort l₁),
      .ty (Γ.snoc t) e.wk (.forallE t.wk (t'.wkFrom n)), .ty Γ e (.forallE t t')]
  | .etaStruct Γ η s _ ls ps is maj h => .ty Γ maj (.ind η s ls ps is) :: .ty Γ (h.rebuildTerm η ls ps maj) (.ind η s ls ps is) ::
      List.ofFn (fun p => .ty Γ (ps p) ((E.get η).block.paramType ls ps p))
  | .proofIrrel Γ p h₁ h₂ => [.ty Γ p .prop, .ty Γ h₁ p, .ty Γ h₂ p]
  | .iota Γ η s c ls u ps ms mins fds rs _ =>
    .ty Γ ((E.get η).block.iotaType η ls ps ms s c fds rs) (.sort u) ::
    .ty Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds rs) ((E.get η).block.iotaType η ls ps ms s c fds rs) ::
    .ty Γ ((E.get η).block.iotaRhs η ls u ps ms mins s c fds rs) ((E.get η).block.iotaType η ls ps ms s c fds rs) ::
    (List.ofFn (fun p => .ty Γ (ps p) ((E.get η).block.paramType ls ps p)) ++
    (List.ofFn (fun s => .ty Γ (ms s) ((E.get η).block.motiveType η ls ps u s)) ++
    ((List.ofFn fun s => List.ofFn fun c => .ty Γ (mins s c) ((E.get η).block.caseFnType η ls ps ms s c)).flatten ++
    (List.ofFn (fun f => .ty Γ (fds f) (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f)) ++
    List.ofFn (fun f => .ty Γ (rs f) (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fds f))))))
  | .quot Γ _ l α₁ α₂ r₁ r₂ => [⟨Γ, α₁, α₂, .sort l⟩, ⟨Γ, r₁, r₂, Quot.relType α₁⟩]
  | .quotMk Γ _ l α₁ α₂ r₁ r₂ a₁ a₂ => [⟨Γ, α₁, α₂, .sort l⟩, ⟨Γ, r₁, r₂, Quot.relType α₁⟩, ⟨Γ, a₁, a₂, α₁⟩]
  | .quotLift Γ η l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ => [⟨Γ, α₁, α₂, .sort l₁⟩, ⟨Γ, r₁, r₂, Quot.relType α₁⟩, ⟨Γ, β₁, β₂, .sort l₂⟩,
      ⟨Γ, f₁, f₂, .forallE α₁ β₁.wk⟩, ⟨Γ, h₁, h₂, Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁⟩, ⟨Γ, a₁, a₂, .quot η l₁ α₁ r₁⟩]
  | .quotInd Γ η l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ => [⟨Γ, α₁, α₂, .sort l⟩, ⟨Γ, r₁, r₂, Quot.relType α₁⟩,
      ⟨Γ, β₁, β₂, Quot.motiveType η l α₁ r₁⟩, ⟨Γ, f₁, f₂, Quot.minorType η l α₁ r₁ β₁⟩, ⟨Γ, a₁, a₂, .quot η l α₁ r₁⟩,
      ⟨Γ, .app β₁ a₁, .app β₂ a₂, .prop⟩]
  | .quotIota Γ η l₁ l₂ α r β f h a => [.ty Γ α (.sort l₁), .ty Γ r (Quot.relType α), .ty Γ β (.sort l₂), .ty Γ f (.forallE α β.wk),
      .ty Γ h (Quot.compatType (E.get η).eqHead l₂ α r β f), .ty Γ a α, .ty Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β,
      .ty Γ (.app f a) β]
  | .delta Γ η ls u => [.ty Γ (E.get η).constType{ls}.wkClosed (.sort u),
      .ty Γ (E.get η).defValue{ls}.wkClosed (E.get η).constType{ls}.wkClosed]

/-! ## Correctness of the rule instances -/

/-- Finds a judgement in the list of the premises. -/
local syntax "mem" : tactic
local macro_rules
  | `(tactic| mem) => `(tactic| first
    | exact List.mem_cons_self
    | exact List.mem_ofFn.2 ⟨_, rfl⟩
    | exact List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, List.mem_ofFn.2 ⟨_, rfl⟩⟩
    | (refine List.mem_append_left _ ?_; mem)
    | (refine List.mem_append_right _ ?_; mem)
    | (refine List.mem_cons_of_mem _ ?_; mem))

variable {P : {n : ℕ} → Expr ζ ℓ n → Prop}

/-- The judgement has a derivation with the condition. -/
def Holds (E : Env ζ) (P : {n : ℕ} → Expr ζ ℓ n → Prop) (j : Jd ζ ℓ) : Prop := DefeqP E P j.Γ j.a j.b j.t

/-- **Each rule instance is correct.** -/
theorem Step.sound (s : Step E ℓ) (hp : ∀ j ∈ s.prems, Holds E P j) (hc : JP P s.concl.a s.concl.b s.concl.t) : Holds E P s.concl := by
  have q : ∀ {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n}, (⟨Γ, a, b, t⟩ : Jd ζ ℓ) ∈ s.prems → DefeqP E P Γ a b t := fun h => hp _ h
  clear hp
  cases s <;> dsimp only [prems] at q
  case var => exact DefeqP.var (q (by mem)) hc
  case symm => exact DefeqP.symm (q (by mem)) hc
  case trans => exact DefeqP.trans (q (by mem)) (q (by mem)) hc
  case sort => exact DefeqP.sortDF hc
  case const => exact DefeqP.constDF (q (by mem)) hc
  case ind => exact DefeqP.indDF (fun _ => q (by mem)) (fun _ => q (by mem)) hc
  case ctor =>
    exact DefeqP.ctorDF (fun _ => q (by mem)) (fun _ => q (by mem)) (fun _ => q (by mem)) (fun _ => q (by mem)) (fun _ => q (by mem))
      (q (by mem)) hc
  case recr h =>
    exact DefeqP.recrDF h (fun _ => q (by mem)) (fun _ => q (by mem)) (fun _ _ => q (by mem)) (fun _ => q (by mem)) (q (by mem)) (q (by mem)) hc
  case app => exact DefeqP.appDF (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) hc
  case lam => exact DefeqP.lamDF (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) hc
  case pi => exact DefeqP.forallEDF (q (by mem)) (q (by mem)) (q (by mem)) hc
  case conv => exact DefeqP.defeqDF (q (by mem)) (q (by mem)) hc
  case beta => exact DefeqP.beta (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) hc
  case zeta => exact DefeqP.zeta (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) hc
  case eta => exact DefeqP.eta (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) hc
  case etaStruct h => exact DefeqP.etaStruct h (fun _ => q (by mem)) (q (by mem)) (q (by mem)) hc
  case proofIrrel => exact DefeqP.proofIrrel (q (by mem)) (q (by mem)) (q (by mem)) hc
  case iota h =>
    exact DefeqP.iota h (fun _ => q (by mem)) (fun _ => q (by mem)) (fun _ _ => q (by mem)) (fun _ => q (by mem)) (fun _ => q (by mem))
      (q (by mem)) (q (by mem)) (q (by mem)) hc
  case quot => exact DefeqP.quotDF (q (by mem)) (q (by mem)) hc
  case quotMk => exact DefeqP.quotMkDF (q (by mem)) (q (by mem)) (q (by mem)) hc
  case quotLift => exact DefeqP.quotLiftDF (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) hc
  case quotInd => exact DefeqP.quotIndDF (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) hc
  case quotIota =>
    exact DefeqP.quotIota (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) (q (by mem)) hc
  case delta => exact DefeqP.delta (q (by mem)) (q (by mem)) hc

/-! ## The checker -/

open _root_.NaturalModel.E4.Gen.EnvEq (eqE eqE_sound teleEqB teleEqB_sound)

theorem eqE_refl {n : ℕ} (e : Expr ζ ℓ n) : eqE e e = true := by
  induction e <;> simp_all [eqE, _root_.NaturalModel.E4.Gen.EnvEq.tabB, _root_.NaturalModel.E4.Gen.EnvEq.allFin_iff, _root_.NaturalModel.E4.Gen.EnvEq.lvB]

/-- A test of equality for terms. -/
structure EqTest (ζ : Sigs) (ℓ : ℕ) where
  f : {n : ℕ} → Expr ζ ℓ n → Expr ζ ℓ n → Bool
  refl : ∀ {n : ℕ} (e : Expr ζ ℓ n), f e e = true
  sound : ∀ {n : ℕ} {e e' : Expr ζ ℓ n}, f e e' = true → e = e'

/-- Equality of terms; compiled code first compares the addresses, down to the depth `d`. -/
def eqP : ℕ → EqTest ζ ℓ
  | 0 => ⟨eqE, eqE_refl, eqE_sound⟩
  | d + 1 =>
    let c := eqP d
    let k {n : ℕ} (a b : Expr ζ ℓ n) : Bool := match a, b with
      | .app f x, .app g y => c.f f g && c.f x y
      | .lam t e, .lam t' e' => c.f t t' && c.f e e'
      | .forallE t e, .forallE t' e' => c.f t t' && c.f e e'
      | a, b => eqE a b
    have hk {n : ℕ} (e : Expr ζ ℓ n) : k e e = true := by cases e <;> simp [k, c.refl, eqE_refl]
    ⟨fun a b => withPtrEq a b (fun _ => k a b) fun h => h ▸ hk a, fun e => hk e, fun {n e e'} h => by
      change k e e' = true at h
      simp only [k] at h
      split at h
      · rw [Bool.and_eq_true] at h; rw [c.sound h.1, c.sound h.2]
      · rw [Bool.and_eq_true] at h; rw [c.sound h.1, c.sound h.2]
      · rw [Bool.and_eq_true] at h; rw [c.sound h.1, c.sound h.2]
      · exact eqE_sound h⟩

theorem teleEqB_refl {a b : ℕ} (t : Ctx ζ ℓ a b) : teleEqB t t = true := by
  induction t <;> simp_all [teleEqB, eqE_refl]

/-- Equality of contexts; compiled code first compares the addresses, of the contexts and of what is below the last type. -/
def teleP {a b : ℕ} (t t' : Ctx ζ ℓ a b) : Bool :=
  let c {b : ℕ} (t t' : Ctx ζ ℓ a b) : Bool := withPtrEq t t' (fun _ => teleEqB t t') fun h => h ▸ teleEqB_refl t
  let k : {b : ℕ} → Ctx ζ ℓ a b → Ctx ζ ℓ a b → Bool
    | _, .snoc t x, .snoc t' x' => c t t' && (eqP 3).f x x'
    | _, t, t' => teleEqB t t'
  withPtrEq t t' (fun _ => k t t') fun h => by
    subst h
    cases t with
    | nil => rfl
    | snoc t x => exact Bool.and_eq_true _ _ ▸ ⟨teleEqB_refl t, (eqP 3).refl x⟩

theorem teleP_sound {a b : ℕ} {t t' : Ctx ζ ℓ a b} (h : teleP t t' = true) : t = t' := by
  cases t with
  | nil => exact teleEqB_sound _ _ (by cases t' <;> exact h)
  | snoc t x =>
    cases t' with
    | nil => exact teleEqB_sound _ _ h
    | snoc t' x' =>
      have h : (teleEqB t t' && (eqP 3).f x x') = true := h
      rw [Bool.and_eq_true] at h
      rw [teleEqB_sound _ _ h.1, (eqP 3).sound h.2]

/-- Equality of judgements, with comparisons that the kernel evaluates. -/
def Jd.same (i j : Jd ζ ℓ) : Bool :=
  if h : i.n = j.n then teleP (h ▸ i.Γ) j.Γ && (eqP 3).f (h ▸ i.a) j.a && (eqP 3).f (h ▸ i.b) j.b && (eqP 3).f (h ▸ i.t) j.t else false

/-- The test of equality is correct. -/
theorem Jd.same_eq {i j : Jd ζ ℓ} (h : i.same j = true) : i = j := by
  obtain ⟨Γ, a, b, t⟩ := i
  obtain ⟨Γ', a', b', t'⟩ := j
  unfold same at h
  split at h
  · rename_i hn
    dsimp only at hn
    subst hn
    simp only [Bool.and_eq_true] at h
    cases teleP_sound h.1.1.1; cases (eqP 3).sound h.1.1.2; cases (eqP 3).sound h.1.2; cases (eqP 3).sound h.2; rfl
  · cases h

/-- The judgements `js` are at the places `is`. -/
def allAt (acc : Array (Jd ζ ℓ)) : List (Jd ζ ℓ) → List ℕ → Bool
  | .nil, _ => true
  | j :: js, i :: is => (acc[i]?).any (·.same j) && allAt acc js is
  | _ :: _, .nil => false

/-- Judgements at places of the array are members of it. -/
theorem allAt_mem {acc : Array (Jd ζ ℓ)} : ∀ {js : List (Jd ζ ℓ)} {is : List ℕ}, allAt acc js is = true → ∀ j ∈ js, j ∈ acc
  | .nil, _, _, _, hj => nomatch hj
  | _ :: _, .nil, h, _, _ => nomatch h
  | k :: js, i :: is, h, j, hj => by
    simp only [allAt, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hj with rfl | hj
    · cases hk : acc[i]? with
      | none => rw [hk] at h; cases h.1
      | some k =>
        rw [hk] at h
        rw [← Jd.same_eq h.1]
        exact Array.mem_of_getElem? hk
    · exact allAt_mem h.2 j hj

/-- Goes through a certificate; `cond` tests the condition on a conclusion. -/
def run (cond : Jd ζ ℓ → Bool) : List (Step E ℓ × List ℕ) → Array (Jd ζ ℓ) → Option (Array (Jd ζ ℓ))
  | .nil, acc => some acc
  | (s, is) :: c, acc => if cond s.concl && allAt acc s.prems is then run cond c (acc.push s.concl) else none

/-- **Each conclusion of an accepted certificate has a derivation with the condition.** -/
theorem run_sound {cond : Jd ζ ℓ → Bool} (hok : ∀ j, cond j = true → JP P j.a j.b j.t) :
    ∀ (c : List (Step E ℓ × List ℕ)) (acc acc' : Array (Jd ζ ℓ)), (∀ j ∈ acc, Holds E P j) → run cond c acc = some acc' →
      ∀ j ∈ acc', Holds E P j
  | .nil, acc, acc', ha, h => by cases h; exact ha
  | (s, is) :: c, acc, acc', ha, h => by
    unfold run at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      refine run_sound hok c _ _ (fun j hj => ?_) h
      rcases Array.mem_push.1 hj with hj | rfl
      · exact ha j hj
      · exact s.sound (fun j hj => ha j (allAt_mem hs.2 j hj)) (hok _ hs.1)
    · cases h

/-! ## The condition as a test -/

/-- Instances: the position of a head, and the values of its levels. -/
abbrev Adm := List (ℕ × List ℕ)

/-- The instances of a list. -/
def insts (L : Adm) (ζ : Sigs) : Insts ζ :=
  ⟨fun η us => (η.position, List.ofFn us) ∈ L, fun η us => (η.position, List.ofFn us) ∈ L, fun η n => (η.position, n :: .nil) ∈ L⟩

/-- `TopOK` as a test. -/
def topB (k : ℕ) (L : Adm) (ν : Param ℓ → ℕ) {n : ℕ} : Expr ζ ℓ n → Bool
  | .sort l => decide (l.eval ν ≤ k)
  | .const η ls => decide ((η.position, List.ofFn fun i => (ls i).eval ν) ∈ L)
  | .ind η _ ls _ _ => decide ((η.position, List.ofFn fun i => (ls i).eval ν) ∈ L)
  | .ctor η _ _ ls _ _ _ => decide ((η.position, List.ofFn fun i => (ls i).eval ν) ∈ L)
  | .recr η _ ls _ _ _ _ _ _ => decide ((η.position, List.ofFn fun i => (ls i).eval ν) ∈ L)
  | .quotLift η _ l _ _ _ _ _ _ => decide ((η.position, l.eval ν :: .nil) ∈ L)
  | _ => true

/-- The test implies `TopOK`. -/
theorem topB_ok {k : ℕ} {L : Adm} {ν : Param ℓ → ℕ} {n : ℕ} {e : Expr ζ ℓ n} (h : topB k L ν e = true) :
    TopOK (· ≤ k) (insts L ζ) ν e := by
  cases e <;> first | exact trivial | (simp only [topB, decide_eq_true_eq] at h; exact h)

/-- The condition on the three terms of a judgement, as a test. -/
def jdB (k : ℕ) (L : Adm) (ν : Param ℓ → ℕ) (j : Jd ζ ℓ) : Bool := topB k L ν j.a && topB k L ν j.b && topB k L ν j.t

/-- The test implies the condition. -/
theorem jdB_ok {k : ℕ} {L : Adm} {ν : Param ℓ → ℕ} (j : Jd ζ ℓ) (h : jdB k L ν j = true) : JP (TopOK (· ≤ k) (insts L ζ) ν) j.a j.b j.t := by
  simp only [jdB, Bool.and_eq_true] at h
  exact ⟨topB_ok h.1.1, topB_ok h.1.2, topB_ok h.2⟩

/-! ## Certificates for an environment -/

/-- The certificate `c` is accepted at `ν`, and `f` holds for its conclusions. -/
def okAt (k : ℕ) (L : Adm) (c : List (Step E ℓ × List ℕ)) (f : Array (Jd ζ ℓ) → Bool) (ν : Param ℓ → ℕ) : Bool :=
  match run (jdB k L ν) c #[] with
  | some js => f js
  | none => false

/-- The conclusions of an accepted certificate have derivations in the bound, and `f` holds for them. -/
theorem okAt_sound {k : ℕ} {L : Adm} {c : List (Step E ℓ × List ℕ)} {f : Array (Jd ζ ℓ) → Bool} {ν : Param ℓ → ℕ} (h : okAt k L c f ν = true) :
    ∃ js, f js = true ∧ ∀ j ∈ js, Holds E (TopOK (· ≤ k) (insts L ζ) ν) j := by
  unfold okAt at h
  split at h
  · rename_i js hr
    exact ⟨js, h, run_sound jdB_ok c _ _ (fun _ hj => by simp at hj) hr⟩
  · cases h

/-- `f` holds at each instance of the head at the position `p`. -/
def atInsts (L : Adm) (p nl : ℕ) (f : (Fin nl → ℕ) → Bool) : Bool := L.all fun x => x.1 != p || f fun i => x.2.getD i.val 0

/-- The test at all instances implies the test at one. -/
theorem atInsts_ok {L : Adm} {p nl : ℕ} {f : (Fin nl → ℕ) → Bool} (h : atInsts L p nl f = true) (us : Fin nl → ℕ) (hu : (p, List.ofFn us) ∈ L) :
    f us = true := by
  have h1 := List.all_eq_true.1 h _ hu
  have h2 : (fun i : Fin nl => (List.ofFn us).getD i.val 0) = us := by funext i; simp
  simpa [h2] using h1

/-- `a : t` is among the conclusions. -/
def hasTy (js : Array (Jd ζ ℓ)) {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (a t : Expr ζ ℓ n) : Bool := js.any (·.same (.ty Γ a t))

/-- `t` is a type, by one of the conclusions. -/
def hasSort (js : Array (Jd ζ ℓ)) {n : ℕ} (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Bool :=
  js.any fun j => match j.t with
    | .sort u => j.same (.ty Γ t (.sort u))
    | _ => false

section
variable {P : {n : ℕ} → Expr ζ ℓ n → Prop} {js : Array (Jd ζ ℓ)} (hj : ∀ j ∈ js, Holds E P j) {n : ℕ} {Γ : Ctx ζ ℓ 0 n}
include hj

/-- A judgement found among the conclusions has a derivation. -/
theorem hasTy_ok {a t : Expr ζ ℓ n} (h : hasTy js Γ a t = true) : DefeqP E P Γ a a t := by
  obtain ⟨j, hm, hs⟩ := Array.any_eq_true'.1 h
  have := hj j hm
  rw [Jd.same_eq hs] at this
  exact this

/-- A type found among the conclusions has a derivation at a sort. -/
theorem hasSort_ok {t : Expr ζ ℓ n} (h : hasSort js Γ t = true) : ∃ u, DefeqP E P Γ t t (.sort u) := by
  obtain ⟨j, hm, hs⟩ := Array.any_eq_true'.1 h
  split at hs
  · rename_i u _
    have := hj j hm
    rw [Jd.same_eq hs] at this
    exact ⟨u, this⟩
  · cases hs

end

/-- `TeleP` as a test on the conclusions. -/
def teleB (js : Array (Jd ζ ℓ)) {a : ℕ} (Γ₀ : Ctx ζ ℓ 0 a) : {b : ℕ} → Ctx ζ ℓ a b → Bool
  | _, .nil => true
  | _, .snoc Δ t => teleB js Γ₀ Δ && hasSort js (Γ₀ ++ Δ) t

/-- The test implies `TeleP`. -/
theorem teleB_ok {P : {n : ℕ} → Expr ζ ℓ n → Prop} {js : Array (Jd ζ ℓ)} (hj : ∀ j ∈ js, Holds E P j) {a : ℕ} {Γ₀ : Ctx ζ ℓ 0 a} :
    ∀ {b : ℕ} {Δ : Ctx ζ ℓ a b}, teleB js Γ₀ Δ = true → TeleP E P Γ₀ Δ
  | _, .nil, _ => trivial
  | _, .snoc _ _, h => by
    simp only [teleB, Bool.and_eq_true] at h
    exact ⟨teleB_ok hj h.1, hasSort_ok hj h.2⟩

/-- `BlockP` as a test on the conclusions. -/
def blockB {ι : IndSig} (I : Inductive ζ ι) (js : Array (Jd ζ ι.nlevels)) : Bool :=
  decide (∀ s, teleB js I.params (I.indices s) = true) &&
  decide (∀ s c (count : Fin ((ι.ctors s c).nfields + 1)),
    teleB js I.params ((I.ctors s c).ordinaryTeleAux count.val (Nat.le_of_lt_succ count.isLt)) = true) &&
  decide (∀ s c f, teleB js (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive f).tele = true) &&
  decide (∀ s c v, hasTy js (I.params ++ (I.ctors s c).ordinaryTele) (tgtSubst I s c v)
    (((I.params ++ I.indices s).get v).subst (tgtSubst I s c)) = true) &&
  decide (∀ s c f v, hasTy js (I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele) (srcSubst I s c f v)
    (((I.params ++ I.indices ((ι.ctors s c).recursiveTarget f)).get v).subst (srcSubst I s c f)) = true)

/-- The test implies `BlockP`. -/
theorem blockB_ok {ι : IndSig} {I : Inductive ζ ι} {js : Array (Jd ζ ι.nlevels)} {P : {n : ℕ} → Expr ζ ι.nlevels n → Prop}
    (hj : ∀ j ∈ js, Holds E P j) (h : blockB I js = true) : BlockP E I P := by
  simp only [blockB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨fun s => teleB_ok hj (h1 s), fun s c n hn => teleB_ok hj (h2 s c ⟨n, Nat.lt_succ_of_le hn⟩), fun s c f => teleB_ok hj (h3 s c f),
    fun s c v => hasTy_ok hj (h4 s c v), fun s c f v => hasTy_ok hj (h5 s c f v)⟩

/-- Certificates for the entries of an environment, each in the environment before the entry. For an opaque constant (also a theorem) with a
value: `Env` does not keep it. -/
inductive EnvCert : {ζ : Sigs} → Env ζ → Type
  | nil : EnvCert .nil
  | defn {ζ : Sigs} {E : Env ζ} {nl : ℕ} {t e : Expr ζ nl 0} (c : EnvCert E) (p : List (Step E nl × List ℕ)) : EnvCert (E.snoc (.def t e))
  | opaq {ζ : Sigs} {E : Env ζ} {nl : ℕ} {t : Expr ζ nl 0} (c : EnvCert E) (e : Expr ζ nl 0) (p : List (Step E nl × List ℕ)) :
    EnvCert (E.snoc (.opaque t))
  | ax {ζ : Sigs} {E : Env ζ} {nl : ℕ} {t : Expr ζ nl 0} (c : EnvCert E) : EnvCert (E.snoc (.axiom t))
  | quot {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive Eq.sig)} (c : EnvCert E) : EnvCert (E.snoc (.quot η))
  | ind {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (c : EnvCert E) (p : List (Step E ι.nlevels × List ℕ)) :
    EnvCert (E.snoc (.inductive I))

/-- The test of the certificates of an environment. -/
def EnvCert.ok (k : ℕ) (L : Adm) : {ζ : Sigs} → {E : Env ζ} → EnvCert E → Bool
  | _, _, .nil => true
  | _, _, .defn (ζ := ζ) (nl := nl) (t := t) (e := e) c p => c.ok k L && atInsts L ζ.length nl (okAt k L p fun js => hasTy js .nil e t)
  | _, _, .opaq (ζ := ζ) (nl := nl) (t := t) c e p => c.ok k L && atInsts L ζ.length nl (okAt k L p fun js => hasTy js .nil e t)
  | _, _, .ax (ζ := ζ) c => c.ok k L && L.all fun x => x.1 != ζ.length
  | _, _, .quot (ζ := ζ) (η := η) c => c.ok k L && L.all fun x => x.1 != ζ.length || decide ((η.position, x.2) ∈ L)
  | _, _, .ind (ζ := ζ) (ι := ι) (I := I) c p => c.ok k L && atInsts L ζ.length ι.nlevels (okAt k L p (blockB I))

/-- **An accepted certificate gives `EnvP`**, the premise of `EnvP.sound_chain`. -/
theorem EnvCert.sound {k : ℕ} {L : Adm} : ∀ {ζ : Sigs} {E : Env ζ} (c : EnvCert E), c.ok k L = true → EnvP (· ≤ k) E (insts L ζ)
  | _, _, .nil, _ => .nil _
  | _, _, .defn c p, h => by
    simp only [EnvCert.ok, Bool.and_eq_true] at h
    refine .defn (c.sound h.1) fun us hu => ?_
    obtain ⟨js, h1, h2⟩ := okAt_sound (atInsts_ok h.2 us hu)
    exact hasTy_ok h2 h1
  | _, _, .opaq c e p, h => by
    simp only [EnvCert.ok, Bool.and_eq_true] at h
    refine .opaq (c.sound h.1) fun us hu => ⟨e, ?_⟩
    obtain ⟨js, h1, h2⟩ := okAt_sound (atInsts_ok h.2 us hu)
    exact hasTy_ok h2 h1
  | _, _, .ax c, h => by
    simp only [EnvCert.ok, Bool.and_eq_true] at h
    refine .ax (c.sound h.1) fun us hu => ?_
    have := List.all_eq_true.1 h.2 _ hu
    simp [Head.position] at this
  | _, _, .quot c, h => by
    simp only [EnvCert.ok, Bool.and_eq_true] at h
    refine .quot (c.sound h.1) fun n hu => ?_
    have := List.all_eq_true.1 h.2 _ hu
    simpa [Head.position, insts, Insts.prev] using this
  | _, _, .ind c p, h => by
    simp only [EnvCert.ok, Bool.and_eq_true] at h
    refine .ind (c.sound h.1) fun us hu => ?_
    obtain ⟨js, h1, h2⟩ := okAt_sound (atInsts_ok h.2 us hu)
    exact blockB_ok h2 h1

end Pm.Metalean.StructSemantics.Cert
