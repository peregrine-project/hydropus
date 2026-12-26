import LM.Init.NatValue
import LM.Metalean.Instance

/-!
# Initiality of syntax, as uniqueness of the interpretation

The raw terms `Expr ζ ℓ n` are the initial algebra of the signature of Metalean's syntax (with
`let` read through instantiation). An interpretation of the raw terms in a structural model `M`
(`Interp`: a value for each term, context and valuation) is a morphism out of the syntax when it
satisfies the equations of Metalean's interpretation (`denF`, the structure map: the value of a
term from the values of its immediate subterms and the head semantics `H`).

* `den_fix`, `den_unique`: `den` satisfies the equations, and every interpretation that does is
  `den` (uniqueness of the morphism out of the initial algebra; the proof is `den`'s functional
  induction, which follows `den`'s well-founded recursion, so it covers `let`).
* `models_unique`: a model `H` of an environment (`Models`) is determined by the values of the
  parameter constants (the entries interpreted by a chosen value: axioms and opaque constants);
  definitions are interpreted by their bodies, blocks by `Ind`, quotients by `Q`.
* `initiality_tagged`: in every `LeanModel`, the interpretation of the syntax of a well-formed
  environment in the tagged model is the unique interpretation satisfying the equations over a
  model of the environment with given parameter values; `interp_exists_unique`: for
  environments without axioms such a model exists (`models_of_noAxiom`) and is unique given the
  parameter values. Instances: `initiality_metalean`; `clHeads_den` for con-leche's model, where
  the reading of con-leche's `Expr.eval` as head values is the named open step `CLHeads`.

Deviation from a categorical initiality theorem: the category of models is not constructed (no
morphisms of `LeanModel`s, no syntactic `LeanModel`); initiality is stated as uniqueness of the
interpretation among interpretations satisfying the interface's equations, relative to a model of
the environment, which is the form the route uses.
-/

noncomputable section

namespace LM.Init

open Metalean Metalean.StructSemantics

universe u w

/-! ## The interpretation is the unique solution of its equations -/

section Unique

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat} (M : StructModel.{w}) (H : HeadSem ζ M)
  (ν : Param ℓ → Nat)

/-- An interpretation of the raw terms: a value for every term in every context and valuation. -/
abbrev Interp : Type w :=
  ∀ {n : Nat}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → (Fin n → M.Obj) → M.Obj

/-- **The structure map of the term algebra.** One step of Metalean's interpretation `den`: the
value of a term from the values `I` of its immediate subterms (and, for `let`, of the
instantiated body), with the heads interpreted by `H`. An interpretation satisfying
`I = denF I` is an algebra morphism out of the syntax. -/
def denF (I : Interp (ζ := ζ) (ℓ := ℓ) M) : Interp (ζ := ζ) (ℓ := ℓ) M
  | _, _, .var v, γ => γ v
  | _, _, .sort l, _ => sortVal M ν l
  | _, Γ, .app f a, γ => M.app (I Γ f γ) (I Γ a γ)
  | _, Γ, .lam t e', γ =>
      M.lam (M.decode (I Γ t γ)) ((bodyLevel E (Γ.snoc t) e').eval ν)
        fun x => I (Γ.snoc t) e' (Fin.snoc (α := fun _ => M.Obj) γ x)
  | _, Γ, .forallE t t', γ =>
      M.tyVal (M.piTy (M.decode (I Γ t γ)) ((tyLevel E (Γ.snoc t) t').eval ν) fun x =>
        M.decodeAt _ (I (Γ.snoc t) t'
          (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (I Γ t γ)) x))))
  | _, Γ, .letE _ v e', γ => I Γ (e'.inst v) γ
  | _, _, .const η ls, _ => H.const η fun i => (ls i).eval ν
  | _, Γ, .ind η s ls ps is, γ =>
      H.ind η s (fun i => (ls i).eval ν) (fun p => I Γ (ps p) γ) (fun i => I Γ (is i) γ)
  | _, Γ, .ctor η s c ls ps fds recFds, γ =>
      H.ctor η s c (fun i => (ls i).eval ν) (fun p => I Γ (ps p) γ) (fun f => I Γ (fds f) γ)
        (fun f => I Γ (recFds f) γ)
  | _, Γ, .recr η s ls l ps ms mins is maj, γ =>
      H.recr η s (fun i => (ls i).eval ν) (l.eval ν) (fun p => I Γ (ps p) γ)
        (fun t => I Γ (ms t) γ) (fun t c => I Γ (mins t c) γ) (fun i => I Γ (is i) γ)
        (I Γ maj γ)
  | _, Γ, .quot η l α r, γ => H.quot η (l.eval ν) (I Γ α γ) (I Γ r γ)
  | _, Γ, .quotMk η l α r a, γ => H.quotMk η (l.eval ν) (I Γ α γ) (I Γ r γ) (I Γ a γ)
  | _, Γ, .quotLift η l₁ l₂ α r β f h a, γ =>
      H.quotLift η (l₁.eval ν) (l₂.eval ν) (I Γ α γ) (I Γ r γ) (I Γ β γ) (I Γ f γ)
        (I Γ h γ) (I Γ a γ)
  | _, Γ, .quotInd η l α r β f a, γ =>
      H.quotInd η (l.eval ν) (I Γ α γ) (I Γ r γ) (I Γ β γ) (I Γ f γ) (I Γ a γ)

/-- `den` satisfies its equations: it is an algebra morphism out of the syntax. -/
theorem den_fix {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) (γ : Fin n → M.Obj) :
    den E M H ν Γ e γ = denF E M H ν (fun Γ e γ => den E M H ν Γ e γ) Γ e γ := by
  cases e <;> rw [den] <;> rfl

variable {E M H ν} in
/-- **Uniqueness of the interpretation** (the morphism out of the initial algebra of syntax is
unique): every interpretation satisfying the equations of `den` is `den`. -/
theorem den_unique (I : Interp (ζ := ζ) (ℓ := ℓ) M)
    (hI : ∀ {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) (γ : Fin n → M.Obj),
      I Γ e γ = denF E M H ν I Γ e γ)
    {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) (γ : Fin n → M.Obj) :
    I Γ e γ = den E M H ν Γ e γ := by
  induction n, Γ, e, γ using den.induct E M H ν
  case case5 n Γ t t' γ iht iht' =>
    rw [hI, den_fix]
    clear hI
    simp only [denF]
    rw [iht]
    simp only [iht']
  all_goals
    rw [hI, den_fix]
    clear hI
    simp only [denF, *]

end Unique

/-! ## A model of an environment is determined by its parameter constants -/

section Models

variable {M : StructModel.{w}} {Q : QuotModel M} {Ind : IndInterp M}

/-- **Uniqueness of the model of an environment.** Two models of `E` (for the same quotients and
block interpretation) that agree on the parameter constants (the entries interpreted by a chosen
value: axioms and opaque constants) are equal: definitions are interpreted by
their bodies, inductive blocks by `Ind`, quotients by `Q`. -/
theorem models_unique : ∀ {ζ : Sigs} {E : Env ζ} {H H' : HeadSem ζ M},
    Models Q Ind E H → Models Q Ind E H' →
    (∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), kind ≠ .def →
      H.const η = H'.const η) → H = H' := by
  intro ζ E H H' hH hH' hval
  induction hH with
  | nil => cases hH'; rfl
  | defn hH ih =>
    cases hH' with
    | defn hH' => rw [ih hH' fun η hk => hval η.there hk]
    | val _ hk => exact absurd rfl hk
  | val v hk hH hv ih =>
    cases hH' with
    | defn => exact absurd rfl hk
    | val v' hk' hH' hv' =>
      have e1 := ih hH' fun η hk => hval η.there hk
      have e2 : v = v' := hval Head.here hk
      rw [e1, e2]
  | quot hH ih =>
    cases hH' with
    | quot hH' => rw [ih hH' fun η hk => hval η.there hk]
  | ind hH ih =>
    cases hH' with
    | ind hH' => rw [ih hH' fun η hk => hval η.there hk]

end Models

/-! ## Initiality on the fragment, in every `LeanModel` -/

section Lean

variable {ζ : Sigs}

/-- The parameter constants of two head semantics agree. -/
def ParamsAgree {M : StructModel.{w}} (H H' : HeadSem ζ M) : Prop :=
  ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), kind ≠ .def →
    H.const η = H'.const η

/-- **Initiality of syntax in every `LeanModel`**, as uniqueness. Let `H` be a model of a
well-formed environment `E` in the tagged model of a `LeanModel` `M` (inductive blocks by the
chain, `M.blocksT`; quotients by `M.taggedQuot`). Every interpretation `I` of the raw terms that
satisfies the equations of the interpretation (`denF`) over some model `H'` of `E` with the same
parameter constants is Metalean's `den` over `H`: the interpretation is the unique morphism out
of the syntax that respects the environment's definitions, blocks and quotients. -/
theorem initiality_tagged (M : LeanModel.{w}) {E : Env ζ} {H H' : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hM' : Models M.taggedQuot M.blocksT E H')
    (hval : ParamsAgree H H') {ℓ : Nat} (ν : Param ℓ → Nat) (I : Interp (ζ := ζ) (ℓ := ℓ) M.tagged)
    (hI : ∀ {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) (γ : Fin n → M.tagged.Obj),
      I Γ e γ = denF E M.tagged H' ν I Γ e γ)
    {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) (γ : Fin n → M.tagged.Obj) :
    I Γ e γ = den E M.tagged H ν Γ e γ := by
  obtain rfl := models_unique hM hM' hval
  exact den_unique I hI Γ e γ

/-- **Existence and uniqueness on the fragment without axioms.** For a well-formed environment
without axioms, in every `LeanModel` there is a model of `E`, and any two models with the same
parameter constants (Lean's opaque constants and theorems) are equal; in particular the closed
terms denote the same values. -/
theorem interp_exists_unique (M : LeanModel.{w}) {E : Env ζ} (hE : EnvWF E) (hna : NoAxiom E) :
    (∃ H, Models M.taggedQuot M.blocksT E H) ∧
      ∀ H H', Models M.taggedQuot M.blocksT E H → Models M.taggedQuot M.blocksT E H' →
        ParamsAgree H H' → ∀ e : Expr ζ 0 0, denC M E H e = denC M E H' e :=
  ⟨models_of_noAxiom M E hE hna, fun _ _ hM hM' hval _ => by
    rw [models_unique hM hM' hval]⟩

end Lean

/-! ## The instances -/

section Instances

variable {ζ : Sigs}

/-- Initiality at Metalean's set-model instance `metaleanModel C`. -/
theorem initiality_metalean (C : LM.SetInst.SetChain.{u}) {E : Env ζ}
    {H H' : HeadSem ζ (LM.SetInst.metaleanModel C).tagged}
    (hM : Models (LM.SetInst.metaleanModel C).taggedQuot (LM.SetInst.metaleanModel C).blocksT E H)
    (hM' : Models (LM.SetInst.metaleanModel C).taggedQuot (LM.SetInst.metaleanModel C).blocksT E H')
    (hval : ParamsAgree H H') {ℓ : Nat} (ν : Param ℓ → Nat)
    (I : Interp (ζ := ζ) (ℓ := ℓ) (LM.SetInst.metaleanModel C).tagged)
    (hI : ∀ {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) γ,
      I Γ e γ = denF E (LM.SetInst.metaleanModel C).tagged H' ν I Γ e γ)
    {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) γ :
    I Γ e γ = den E (LM.SetInst.metaleanModel C).tagged H ν Γ e γ :=
  initiality_tagged _ hM hM' hval ν I hI Γ e γ

/-- **A head semantics over con-leche's instance.** The open step of reading con-leche's
`Expr.eval` of an accepted stream as Metalean head values: a head
semantics over the tagged model of `conlecheModel V` that is a model of `E` (definitions by their
bodies, blocks by the chain, quotients) and gives the parameter constants the values of `H₀`. -/
structure CLHeads (V : Type (u + 1)) [_root_.ConLeche.SetTheory V] (E : Env ζ)
    (H₀ : HeadSem ζ (LM.CL.conlecheModel V).tagged) where
  /-- The head values read from con-leche's model. -/
  H : HeadSem ζ (LM.CL.conlecheModel V).tagged
  /-- They form a model of `E`. -/
  models : Models (LM.CL.conlecheModel V).taggedQuot (LM.CL.conlecheModel V).blocksT E H
  /-- The parameter constants agree with `H₀`. -/
  params : ParamsAgree H H₀

/-- **con-leche's reading is the interpretation**, by initiality: once con-leche's values are a
head semantics modelling `E` (`CLHeads`), every term denotes the same value under it as under any
model `H₀` of `E` with those parameter values, and in particular a program of type `Nat` with
erased value `n` is read as `numW n` (`nat_value`). -/
theorem clHeads_den {V : Type (u + 1)} [_root_.ConLeche.SetTheory V] {E : Env ζ}
    {H₀ : HeadSem ζ (LM.CL.conlecheModel V).tagged}
    (hM₀ : Models (LM.CL.conlecheModel V).taggedQuot (LM.CL.conlecheModel V).blocksT E H₀)
    (R : CLHeads V E H₀) {ℓ : Nat} (ν : Param ℓ → Nat) {n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (e : Expr ζ ℓ n) (γ : Fin n → (LM.CL.conlecheModel V).tagged.Obj) :
    den E (LM.CL.conlecheModel V).tagged R.H ν Γ e γ =
      den E (LM.CL.conlecheModel V).tagged H₀ ν Γ e γ := by
  rw [models_unique R.models hM₀ R.params]

end Instances

end LM.Init

end
