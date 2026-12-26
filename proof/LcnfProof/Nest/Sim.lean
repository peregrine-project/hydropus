import LcnfProof.Nest.Glue

/-!
# Source simulation of the nested-to-mutual pass

`srcEval_nestElim`: a source evaluation `SrcEval σ C e v` in the closure `P` gives the evaluation
`SrcEval σ' C' (ρ.sigma e) (ρ.sigma v)` in the translated closure `P'`.

* `ConvPull ρ C C'` transports the conversion premise of the source rule `deltaRec`. For `P` there is no
  Metalean environment; its premise is the pull-back `pullConv ρ C'` of the premise `C'` of `P'`
  (in the statements `SrcConv E B lps` of the Metalean environment of `P'`), for which `ConvPull`
  holds by definition (`convPull_pull`).
* The proof is an induction on `SrcEval`, one lemma per rule (`sim_*`). The rules `lit`, `atom`,
  `mdata` are proved outright. `beta`, `zeta`, `appCong`, `proj`, `projProp` are proved from
  local conditions on the terms of the step (`BetaOK`, `ZetaOK`, `AppCongOK`, `ProjOK`,
  `ProjPropOK`: σ is a homomorphism at the node, commutes with the substitution — through
  `sigma_beta`, `sigmaE_inst` — and the side conditions of the rule are reflected).
  The rules that read the environment (`delta`, `deltaRec`, `constAtom`, `eta`, `ctor`, the four
  `cases*` rules, `quotMk`, `quotLift`, `recIota`, `recIotaMut`, `recIotaNested`) are the step
  hypotheses of `SimSteps`, the one structure of open steps; the container recursor case of
  `recIota` is the term-level `iota_sigma_container` composed with the δ-step of
  `Aux.recPad`; the step of `recIotaNested` corresponds to a step `recIotaMut` of `P'`.
-/

open Lean Erasure
open LeanToLambdaBox.Nested

namespace EraseProof.Nest

/-- A run of σ: the term pass's environment `S` and the renaming of λ□ inductives used by the
value correspondence: `lb iid' = some (iid, np', np)` maps the λ□ inductive `iid'` of `P'` (an
auxiliary type, or a member of a translated block) to the λ□ inductive `iid` of `P` (its
container, or the member of the source block), whose constructors have the same indices; `np'`
and `np` are their numbers of parameters. -/
structure Rho where
  S : Spec
  lb : InductiveId → Option (InductiveId × Nat × Nat)

/-- σ on Lean terms. -/
def Rho.sigma (ρ : Rho) (e : Expr) : Expr := sigmaE ρ.S e

/-! ## Conversion premise -/

/-- The conversion premise `C` of `P` is carried by σ to the premise `C'` of `P'`. -/
def ConvPull (ρ : Rho) (C C' : Expr → Expr → Prop) : Prop :=
  ∀ a b, C a b → C' (ρ.sigma a) (ρ.sigma b)

/-- The pull-back of the premise `C'` of `P'` along σ: the premise of `P`. -/
def pullConv (ρ : Rho) (C' : Expr → Expr → Prop) : Expr → Expr → Prop :=
  fun a b => C' (ρ.sigma a) (ρ.sigma b)

theorem convPull_pull (ρ : Rho) (C' : Expr → Expr → Prop) : ConvPull ρ (pullConv ρ C') C' :=
  fun _ _ h => h

/-- The premise of `P` in the statements: the pull-back of `SrcConv` of the Metalean environment
of `P'`. -/
def srcConvPull {ζ : Metalean.Sigs} (ρ : Rho) (E : Metalean.Env ζ) (B : Binds ζ)
    (lps : List Name) : Expr → Expr → Prop :=
  pullConv ρ (SrcConv E B lps)

theorem convPull_srcConv {ζ : Metalean.Sigs} (ρ : Rho) (E : Metalean.Env ζ) (B : Binds ζ)
    (lps : List Name) : ConvPull ρ (srcConvPull ρ E B lps) (SrcConv E B lps) :=
  convPull_pull ρ _

/-! ## σ on the nodes that are not applications -/

section Nodes

variable (ρ : Rho)

theorem sigma_mdata (d : MData) (e : Expr) : ρ.sigma (.mdata d e) = ρ.sigma e ∨
    (ρ.sigma (.mdata d e) = .mdata d e ∧ ρ.sigma e = e) := by
  by_cases hS : ρ.S.blocks = []
  · simp [Rho.sigma, sigmaE_noBlocks hS]
  have hS' : ρ.S.blocks.isEmpty = false := by cases hb : ρ.S.blocks <;> simp_all
  unfold Rho.sigma sigmaE
  simp only [hS', Bool.false_eq_true, ite_false, ofExpr]
  cases ofExpr e <;> simp

theorem sigma_lit (k : Nat) : ρ.sigma (.lit (.natVal k)) = .lit (.natVal k) := by
  by_cases hS : ρ.S.blocks = []
  · simp [Rho.sigma, sigmaE_noBlocks hS]
  have hS' : ρ.S.blocks.isEmpty = false := by cases hb : ρ.S.blocks <;> simp_all
  simp only [Rho.sigma, sigmaE, hS', Bool.false_eq_true, ite_false, ofExpr, pure, Except.pure,
    tsig_natLit, toLeanExpr]

theorem sigma_lam (n : Name) (A b : Expr) (bi : BinderInfo) :
    (∃ A' b', ρ.sigma (.lam n A b bi) = .lam `x A' b' .default) ∨
      ρ.sigma (.lam n A b bi) = .lam n A b bi := by
  by_cases hS : ρ.S.blocks = []
  · simp [Rho.sigma, sigmaE_noBlocks hS]
  have hS' : ρ.S.blocks.isEmpty = false := by cases hb : ρ.S.blocks <;> simp_all
  unfold Rho.sigma sigmaE
  simp only [hS', Bool.false_eq_true, ite_false, ofExpr, bind, Except.bind, pure, Except.pure]
  cases ofExpr A <;> cases ofExpr b <;> simp [tsig_lam, toLeanExpr]

theorem sigma_forallE (n : Name) (A b : Expr) (bi : BinderInfo) :
    (∃ A' b', ρ.sigma (.forallE n A b bi) = .forallE `x A' b' .default) ∨
      ρ.sigma (.forallE n A b bi) = .forallE n A b bi := by
  by_cases hS : ρ.S.blocks = []
  · simp [Rho.sigma, sigmaE_noBlocks hS]
  have hS' : ρ.S.blocks.isEmpty = false := by cases hb : ρ.S.blocks <;> simp_all
  unfold Rho.sigma sigmaE
  simp only [hS', Bool.false_eq_true, ite_false, ofExpr, bind, Except.bind, pure, Except.pure]
  cases ofExpr A <;> cases ofExpr b <;> simp [tsig_forallE, toLeanExpr]

theorem sigma_sort (l : Level) :
    (∃ l', ρ.sigma (.sort l) = .sort l') ∨ ρ.sigma (.sort l) = .sort l := by
  by_cases hS : ρ.S.blocks = []
  · simp [Rho.sigma, sigmaE_noBlocks hS]
  have hS' : ρ.S.blocks.isEmpty = false := by cases hb : ρ.S.blocks <;> simp_all
  unfold Rho.sigma sigmaE
  simp only [hS', Bool.false_eq_true, ite_false, ofExpr]
  cases ofLevel l <;> simp [Functor.map, Except.map, tsig_sort, toLeanExpr]

theorem srcAtom_sigma {e : Expr} (h : SrcAtom e) : SrcAtom (ρ.sigma e) := by
  cases e with
  | lam n A b bi =>
    rcases sigma_lam ρ n A b bi with ⟨A', b', h'⟩ | h' <;> rw [h'] <;> trivial
  | forallE n A b bi =>
    rcases sigma_forallE ρ n A b bi with ⟨A', b', h'⟩ | h' <;> rw [h'] <;> trivial
  | sort l =>
    rcases sigma_sort ρ l with ⟨l', h'⟩ | h' <;> rw [h'] <;> trivial
  | _ => exact absurd h id

end Nodes

/-! ## One lemma per rule: the rules proved outright -/

section Rules

variable {ρ : Rho} {σ σ' : EvalEnv} {C C' : Expr → Expr → Prop}

theorem sim_lit (k : Nat) :
    SrcEval σ' C' (ρ.sigma (.lit (.natVal k))) (ρ.sigma (.lit (.natVal k))) := by
  rw [sigma_lit]; exact .lit

theorem sim_atom {e : Expr} (h : SrcAtom e) : SrcEval σ' C' (ρ.sigma e) (ρ.sigma e) :=
  .atom (srcAtom_sigma ρ h)

theorem sim_mdata {d : MData} {e v : Expr} (ih : SrcEval σ' C' (ρ.sigma e) (ρ.sigma v)) :
    SrcEval σ' C' (ρ.sigma (.mdata d e)) (ρ.sigma v) := by
  rcases sigma_mdata ρ d e with h | ⟨h1, h2⟩
  · rw [h]; exact ih
  · rw [h1]; rw [h2] at ih; exact .mdata ih

/-! ## The rules proved from local conditions -/

/-- The local conditions of a β-step `f a ⇓ v` with `f ⇓ λ n A b`, `a ⇓ a'`: σ is a homomorphism
at the application, the translated application is not a short special spine, σ maps the λ to a λ,
and σ commutes with the substitution of `a'` into `b`. -/
structure BetaOK (ρ : Rho) (σ' : EvalEnv) (f a : Expr) (n : Name) (A b : Expr) (bi : BinderInfo)
    (a' : Expr) : Prop where
  app : ρ.sigma (.app f a) = .app (ρ.sigma f) (ρ.sigma a)
  short : ¬ ShortSpine σ' (.app (ρ.sigma f) (ρ.sigma a))
  lam : ∃ n' A' b' bi', ρ.sigma (.lam n A b bi) = .lam n' A' b' bi' ∧
    ρ.sigma (b.instantiate1' a') = b'.instantiate1' (ρ.sigma a')

theorem sim_beta {f a n A b bi a' v} (hok : BetaOK ρ σ' f a n A b bi a')
    (ihf : SrcEval σ' C' (ρ.sigma f) (ρ.sigma (.lam n A b bi)))
    (iha : SrcEval σ' C' (ρ.sigma a) (ρ.sigma a'))
    (ihb : SrcEval σ' C' (ρ.sigma (b.instantiate1' a')) (ρ.sigma v)) :
    SrcEval σ' C' (ρ.sigma (.app f a)) (ρ.sigma v) := by
  obtain ⟨n', A', b', bi', hl, hi⟩ := hok.lam
  rw [hok.app]
  rw [hl] at ihf
  rw [hi] at ihb
  exact .beta hok.short ihf iha ihb

/-- The `BetaOK` substitution condition from `sigma_beta`: the λ and the argument are in
the image of `ofExpr`, the value and its translation are closed, the bound variable is `Rigid`. -/
theorem betaOK_lam {n : Name} {A b a' : Expr} {bi : BinderInfo} {xA xb xa : X}
    (hA : ofExpr A = .ok xA) (hb : ofExpr b = .ok xb) (ha : ofExpr a' = .ok xa)
    (hca : Closed xa) (hcσ : Closed (tsig ρ.S xa)) (hr : Rigid ρ.S 0 xb) :
    ∃ n' A' b' bi', ρ.sigma (.lam n A b bi) = .lam n' A' b' bi' ∧
      ρ.sigma (b.instantiate1' a') = b'.instantiate1' (ρ.sigma a') := by
  by_cases hS : ρ.S.blocks = []
  · exact ⟨n, A, b, bi, sigmaE_noBlocks hS _, by simp [Rho.sigma, sigmaE_noBlocks hS]⟩
  refine ⟨`x, toLeanExpr (tsig ρ.S xA), toLeanExpr (tsig ρ.S xb), .default, ?_, ?_⟩
  · have : ofExpr (.lam n A b bi) = .ok (.lam xA xb) := by
      simp only [ofExpr, hA, hb, bind, Except.bind, pure, Except.pure]
    simp only [Rho.sigma, sigmaE_of_ok hS this, tsig_lam, toLeanExpr]
  · simp only [Rho.sigma]
    rw [sigmaE_inst ha hb hca hcσ hr, sigmaE_of_ok hS hb]

/-- The local conditions of a ζ-step: σ maps the `let` to a `let` and commutes with the
substitution of the value. -/
structure ZetaOK (ρ : Rho) (n : Name) (T val b : Expr) (nd : Bool) (val' : Expr) : Prop where
  letE : ∃ n' T' val'' b' nd', ρ.sigma (.letE n T val b nd) = .letE n' T' val'' b' nd' ∧
    val'' = ρ.sigma val ∧ ρ.sigma (b.instantiate1' val') = b'.instantiate1' (ρ.sigma val')

theorem sim_zeta {n T val b nd val' v} (hok : ZetaOK ρ n T val b nd val')
    (ihv : SrcEval σ' C' (ρ.sigma val) (ρ.sigma val'))
    (ihb : SrcEval σ' C' (ρ.sigma (b.instantiate1' val')) (ρ.sigma v)) :
    SrcEval σ' C' (ρ.sigma (.letE n T val b nd)) (ρ.sigma v) := by
  obtain ⟨n', T', val'', b', nd', hl, hv, hi⟩ := hok.letE
  rw [hl, hv]
  rw [hi] at ihb
  exact .zeta ihv ihb

theorem zetaOK_of {n : Name} {T val b val' : Expr} {nd : Bool} {xT xv xb xa : X}
    (hT : ofExpr T = .ok xT) (hv : ofExpr val = .ok xv) (hb : ofExpr b = .ok xb)
    (ha : ofExpr val' = .ok xa) (hca : Closed xa) (hcσ : Closed (tsig ρ.S xa))
    (hr : Rigid ρ.S 0 xb) : ZetaOK ρ n T val b nd val' := by
  by_cases hS : ρ.S.blocks = []
  · exact ⟨⟨n, T, val, b, nd, sigmaE_noBlocks hS _, (sigmaE_noBlocks hS _).symm,
      by simp [Rho.sigma, sigmaE_noBlocks hS]⟩⟩
  refine ⟨⟨`x, toLeanExpr (tsig ρ.S xT), toLeanExpr (tsig ρ.S xv), toLeanExpr (tsig ρ.S xb), false,
    ?_, ?_, ?_⟩⟩
  · have : ofExpr (.letE n T val b nd) = .ok (.letE xT xv xb) := by
      simp only [ofExpr, hT, hv, hb, bind, Except.bind, pure, Except.pure]
    simp only [Rho.sigma, sigmaE_of_ok hS this, tsig_letE, toLeanExpr]
  · simp only [Rho.sigma, sigmaE_of_ok hS hv]
  · simp only [Rho.sigma]
    rw [sigmaE_inst ha hb hca hcσ hr, sigmaE_of_ok hS hb]

/-- The local conditions of a congruence step `f a ⇓ f' a'`. -/
structure AppCongOK (ρ : Rho) (σ' : EvalEnv) (f a f' a' : Expr) : Prop where
  app : ρ.sigma (.app f a) = .app (ρ.sigma f) (ρ.sigma a)
  app' : ρ.sigma (.app f' a') = .app (ρ.sigma f') (ρ.sigma a')
  short : ¬ ShortSpine σ' (.app (ρ.sigma f) (ρ.sigma a))
  blocks : ¬ BlocksCong σ' (ρ.sigma f')

theorem sim_appCong {f a f' a'} (hok : AppCongOK ρ σ' f a f' a')
    (ihf : SrcEval σ' C' (ρ.sigma f) (ρ.sigma f'))
    (iha : SrcEval σ' C' (ρ.sigma a) (ρ.sigma a')) :
    SrcEval σ' C' (ρ.sigma (.app f a)) (ρ.sigma (.app f' a')) := by
  rw [hok.app, hok.app']
  exact .appCong hok.short ihf hok.blocks iha

/-- The local conditions of a projection step `e.i ⇓ a` with `e ⇓ m`, `m` the constructor value
with fields `fs`, `fs[i] = a`. -/
structure ProjOK (ρ : Rho) (σ' : EvalEnv) (S : Name) (i : Nat) (e m : Expr) (fs : List Expr) :
    Prop where
  proj : ∃ S', ρ.sigma (.proj S i e) = .proj S' i (ρ.sigma e) ∧
    ∃ fs', CtorValue σ' S' (ρ.sigma m) 0 fs' ∧ ∀ a, fs[i]? = some a → fs'[i]? = some (ρ.sigma a)

theorem sim_proj {S i e m fs a} (hok : ProjOK ρ σ' S i e m fs) (hfs : fs[i]? = some a)
    (ih : SrcEval σ' C' (ρ.sigma e) (ρ.sigma m)) :
    SrcEval σ' C' (ρ.sigma (.proj S i e)) (ρ.sigma a) := by
  obtain ⟨S', hp, fs', hc, hf⟩ := hok.proj
  rw [hp]
  exact .proj ih hc (hf a hfs)

/-- The local conditions of a projection out of a neutral proof. -/
structure ProjPropOK (ρ : Rho) (σ' : EvalEnv) (S : Name) (i : Nat) (e m : Expr) : Prop where
  proj : ∃ S', ρ.sigma (.proj S i e) = .proj S' i (ρ.sigma e) ∧
    ρ.sigma (.proj S i m) = .proj S' i (ρ.sigma m) ∧ σ'.propInd S' = true ∧
    (AtomSpine σ' (ρ.sigma m) ∨ PropProj σ' (ρ.sigma m))

theorem sim_projProp {S i e m} (hok : ProjPropOK ρ σ' S i e m)
    (ih : SrcEval σ' C' (ρ.sigma e) (ρ.sigma m)) :
    SrcEval σ' C' (ρ.sigma (.proj S i e)) (ρ.sigma (.proj S i m)) := by
  obtain ⟨S', hp, hp', hpi, ha⟩ := hok.proj
  rw [hp, hp']
  exact .projProp hpi ih ha

end Rules

/-! ## The open steps -/

/-- The steps of the simulation on the source terms satisfying a guard `R`, one field per rule
of `SrcEval`. A field receives the guard of the rule's conclusion, the premises of the rule in `P`
and, for each premise, its simulation in `P'` under the guard of the premise's term (`R x → …`);
it gives the simulation of the conclusion. The structural rules are given by their local
conditions (`BetaOK`, …) and the guards of their premises; the rules that read the environment
are the open steps. `lit` and `atom` have no field (`sim_lit`, `sim_atom`).

The guard restricts the simulation to a set of derivations, on which the local conditions
(`BetaOK`, …) and the side conditions of the open steps hold. On the run of a
program that matches on a nested type, `SrcEval` unfolds the type's `casesOn` in `P` by δ (a nested
type has no recognized `casesOn`); σ maps the
constant to σ of that unfolding. -/
structure SimSteps (ρ : Rho) (σ σ' : EvalEnv) (C C' : Expr → Expr → Prop) (R : Expr → Prop) :
    Prop where
  mdata : ∀ {d e}, R (.mdata d e) → R e
  beta : ∀ {f a n A b bi a' v}, R (.app f a) → ¬ ShortSpine σ (.app f a) →
    SrcEval σ C f (.lam n A b bi) → SrcEval σ C a a' → SrcEval σ C (b.instantiate1' a') v →
    BetaOK ρ σ' f a n A b bi a' ∧ R f ∧ R a ∧ R (b.instantiate1' a')
  zeta : ∀ {n T val b nd val' v}, R (.letE n T val b nd) → SrcEval σ C val val' →
    SrcEval σ C (b.instantiate1' val') v → ZetaOK ρ n T val b nd val' ∧ R val ∧ R (b.instantiate1' val')
  appCong : ∀ {f a f' a'}, R (.app f a) → ¬ ShortSpine σ (.app f a) → SrcEval σ C f f' →
    ¬ BlocksCong σ f' → SrcEval σ C a a' → AppCongOK ρ σ' f a f' a' ∧ R f ∧ R a
  proj : ∀ {S i e m fs a}, R (.proj S i e) → SrcEval σ C e m → CtorValue σ S m 0 fs →
    fs[i]? = some a → ProjOK ρ σ' S i e m fs ∧ R e
  projProp : ∀ {S i e m}, R (.proj S i e) → σ.propInd S = true → SrcEval σ C e m →
    (AtomSpine σ m ∨ PropProj σ m) → ProjPropOK ρ σ' S i e m ∧ R e
  delta : ∀ {c ci body us v}, R (.const c us) → σ.unfold? c = some (ci, body) →
    SrcEval σ C (Pure.instLevels ci.levelParams us body) v →
    (R (Pure.instLevels ci.levelParams us body) →
      SrcEval σ' C' (ρ.sigma (Pure.instLevels ci.levelParams us body)) (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (.const c us)) (ρ.sigma v)
  deltaRec : ∀ {c ci pre us v} {as vs : List Expr}, R (mkAppN (.const c us) as.toArray) →
    findDecl σ.decls c = some ci →
    ci.isDefinition = true → σ.casesOn? c = none → σ.isAtom c = false →
    σ.axiomatized ci = false → σ.recPre? ci = some pre → 0 < lamArity pre →
    as.length = lamArity pre → as.length = vs.length →
    (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) →
    (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → R a →
      SrcEval σ' C' (ρ.sigma a) (ρ.sigma v)) →
    C' (ρ.sigma (mkAppN (.const c us) vs.toArray))
      (ρ.sigma (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray)) →
    SrcEval σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
    (R (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) →
      SrcEval σ' C' (ρ.sigma (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray))
        (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) as.toArray)) (ρ.sigma v)
  constAtom : ∀ {c us}, R (.const c us) → σ.isAtom c = true →
    SrcEval σ' C' (ρ.sigma (.const c us)) (ρ.sigma (.const c us))
  eta : ∀ {c us e'} {as : List Expr}, R (mkAppN (.const c us) as.toArray) →
    σ.etaSpine? c us as = some e' →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) as.toArray)) (ρ.sigma e')
  ctor : ∀ {c cv us} {as vs : List Expr}, R (mkAppN (.const c us) as.toArray) →
    findDecl σ.decls c = some (.ctorInfo cv) →
    as.length = cv.numParams + cv.numFields → as.length = vs.length →
    (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) →
    (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → R a →
      SrcEval σ' C' (ρ.sigma a) (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) as.toArray))
      (ρ.sigma (mkAppN (.const c us) vs.toArray))
  casesIota : ∀ {c iv m mv i fs alt v us} {as : List Expr}, R (mkAppN (.const c us) as.toArray) →
    σ.casesOn? c = some iv →
    as.length = casesArity iv → as[casesMajor iv]? = some m → SrcEval σ C m mv →
    (R m → SrcEval σ' C' (ρ.sigma m) (ρ.sigma mv)) → CtorValue σ iv.name mv i fs →
    as[casesMajor iv + 1 + i]? = some alt → SrcEval σ C (mkAppN alt fs.toArray) v →
    (R (mkAppN alt fs.toArray) → SrcEval σ' C' (ρ.sigma (mkAppN alt fs.toArray)) (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) as.toArray)) (ρ.sigma v)
  casesLitZero : ∀ {c iv m alt v us} {as : List Expr}, R (mkAppN (.const c us) as.toArray) →
    σ.casesOn? c = some iv → iv.name = ``Nat →
    as.length = casesArity iv → as[casesMajor iv]? = some m →
    (R m → SrcEval σ' C' (ρ.sigma m) (ρ.sigma (.lit (.natVal 0)))) →
    as[casesMajor iv + 1]? = some alt →
    (R alt → SrcEval σ' C' (ρ.sigma alt) (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) as.toArray)) (ρ.sigma v)
  casesLitSucc : ∀ {c iv m alt v us k} {as : List Expr}, R (mkAppN (.const c us) as.toArray) →
    σ.casesOn? c = some iv →
    iv.name = ``Nat → as.length = casesArity iv → as[casesMajor iv]? = some m →
    (R m → SrcEval σ' C' (ρ.sigma m) (ρ.sigma (.lit (.natVal (k + 1))))) →
    as[casesMajor iv + 2]? = some alt →
    (R (.app alt (.lit (.natVal k))) →
      SrcEval σ' C' (ρ.sigma (.app alt (.lit (.natVal k)))) (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) as.toArray)) (ρ.sigma v)
  casesProof : ∀ {c iv m mv l cn cv st alt v us vs} {as ps : List Expr},
    R (mkAppN (.const c us) as.toArray) → σ.casesOn? c = some iv →
    as.length = casesArity iv → as[casesMajor iv]? = some m → SrcEval σ C m mv →
    (R m → SrcEval σ' C' (ρ.sigma m) (ρ.sigma mv)) → AtomSpine σ mv →
    casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] →
    findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
    σ.spineType? mv = some st → ps.length = cv.numParams →
    piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st →
    as[casesMajor iv + 1]? = some alt →
    (R alt → SrcEval σ' C' (ρ.sigma alt) (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) as.toArray)) (ρ.sigma v)
  quotMk : ∀ {c qv us α r a a'}, R (mkAppN (.const c us) [α, r, a].toArray) →
    findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor →
    (R a → SrcEval σ' C' (ρ.sigma a) (ρ.sigma a')) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) [α, r, a].toArray))
      (ρ.sigma (mkAppN (.const c us) [α, r, a'].toArray))
  quotLift : ∀ {c qv us α r β f h q x A b bi c' us' α' r' a v qv'},
    R (mkAppN (.const c us) [α, r, β, f, h, q].toArray) →
    findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
    SrcEval σ C f (.lam x A b bi) → (R f → SrcEval σ' C' (ρ.sigma f) (ρ.sigma (.lam x A b bi))) →
    SrcEval σ C q (mkAppN (.const c' us') [α', r', a].toArray) →
    (R q → SrcEval σ' C' (ρ.sigma q) (ρ.sigma (mkAppN (.const c' us') [α', r', a].toArray))) →
    findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
    SrcEval σ C (b.instantiate1' a) v →
    (R (b.instantiate1' a) → SrcEval σ' C' (ρ.sigma (b.instantiate1' a)) (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) [α, r, β, f, h, q].toArray)) (ρ.sigma v)
  recIota : ∀ {c rv T iv cvs us motives maj mj k fs mi mk v} {ps ms mins mvs rfs ihvs : List Expr}
    {minors : List RecMinor},
    R (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) →
    findDecl σ.decls c = some (.recInfo rv) →
    rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
    recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
    (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
    ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
    mins.length = mvs.length →
    (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) →
    (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → R m →
      SrcEval σ' C' (ρ.sigma m) (ρ.sigma mv)) →
    (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m) →
    SrcEval σ C maj mj → (R maj → SrcEval σ' C' (ρ.sigma maj) (ρ.sigma mj)) →
    CtorValue σ T (natLitCtor mj) k fs → minors[k]? = some mi → mvs[k]? = some mk →
    (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
    (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
    (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      R (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) →
      SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray))
        (ρ.sigma w)) →
    SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
    (R (mkAppN mk (fs ++ ihvs).toArray) →
      SrcEval σ' C' (ρ.sigma (mkAppN mk (fs ++ ihvs).toArray)) (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray))
      (ρ.sigma v)
  recIotaMut : ∀ {c rv T cvs us motives maj mj k fs mi mk v} {ps ms mins mvs rfs ihvs : List Expr}
    {minors : List RecMinor} {ivs : List InductiveVal} {j : Nat},
    R (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) →
    findDecl σ.decls c = some (.recInfo rv) → T ∈ rv.all → c = mkRecName T →
    σ.recBlock? rv = some (ivs, cvs) → rv.numIndices = 0 → (∀ iv ∈ ivs, iv.numIndices = 0) →
    rv.all.idxOf? T = some j →
    recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
    (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
    (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length) →
    (∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
      rv'.all = rv.all ∧
      recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
        some (motives, minors)) →
    (∀ iv ∈ ivs, ∀ iv' ∈ ivs,
      (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd) →
    ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
    mins.length = mvs.length →
    (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) →
    (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → R m →
      SrcEval σ' C' (ρ.sigma m) (ρ.sigma mv)) →
    SrcEval σ C maj mj → (R maj → SrcEval σ' C' (ρ.sigma maj) (ρ.sigma mj)) →
    CtorValue σ T (natLitCtor mj) k fs →
    minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
    mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
    (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
    (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEval σ C (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w) →
    (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      R (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) →
      SrcEval σ' C' (ρ.sigma (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray)) (ρ.sigma w)) →
    SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
    (R (mkAppN mk (fs ++ ihvs).toArray) →
      SrcEval σ' C' (ρ.sigma (mkAppN mk (fs ++ ihvs).toArray)) (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray))
      (ρ.sigma v)

  recIotaNested : ∀ {c rv T₀ iv₀ motives maj mj rl mi mk us v}
    {ps ms mins mvs fs rfs ihvs : List Expr} {minors : List RecMinor} {rvs : List RecursorVal}
    {Ts : List Name} {j k : Nat},
    R (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) →
    findDecl σ.decls c = some (.recInfo rv) → rv.all = T₀ :: Ts → σ.indOf? T₀ = some iv₀ →
    iv₀.numNested ≠ 0 → rv.numMotives = rv.all.length + iv₀.numNested →
    σ.blockRecs? rv = some rvs → rvs[j]? = some rv →
    c = blockRecName rv.all j → rv.numIndices = 0 →
    (∀ r ∈ rvs, r.all = rv.all ∧ r.numParams = rv.numParams ∧ r.numMotives = rv.numMotives ∧
      r.numMinors = rv.numMinors ∧ r.numIndices = 0 ∧
      recShape r.numParams r.numMotives r.type ((rvs.flatMap (·.rules)).map (·.nfields)) =
        some (motives, minors)) →
    (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
    (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.numMotives) →
    ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
    mins.length = mvs.length →
    (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) →
    (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → R m →
      SrcEval σ' C' (ρ.sigma m) (ρ.sigma mv)) →
    SrcEval σ C maj mj → (R maj → SrcEval σ' C' (ρ.sigma maj) (ρ.sigma mj)) →
    rv.rules[k]? = some rl → RuleValue σ rl mj fs →
    minors[((rvs.take j).map (·.rules.length)).sum + k]? = some mi →
    mvs[((rvs.take j).map (·.rules.length)).sum + k]? = some mk →
    (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
    (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEval σ C (mkAppN (.const (blockRecName rv.all h.member) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w) →
    (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      R (mkAppN (.const (blockRecName rv.all h.member) us) (ps ++ ms ++ mvs ++ [f]).toArray) →
      SrcEval σ' C' (ρ.sigma (mkAppN (.const (blockRecName rv.all h.member) us)
        (ps ++ ms ++ mvs ++ [f]).toArray)) (ρ.sigma w)) →
    SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
    (R (mkAppN mk (fs ++ ihvs).toArray) →
      SrcEval σ' C' (ρ.sigma (mkAppN mk (fs ++ ihvs).toArray)) (ρ.sigma v)) →
    SrcEval σ' C' (ρ.sigma (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray))
      (ρ.sigma v)

/-- The source simulation: by induction on `SrcEval`, one lemma per rule, on the terms that
satisfy the guard `R`. -/
theorem srcEval_nestElim {ρ : Rho} {σ σ' : EvalEnv} {C C' : Expr → Expr → Prop}
    {R : Expr → Prop} (H : SimSteps ρ σ σ' C C' R) (hconv : ConvPull ρ C C') {e v : Expr}
    (hev : SrcEval σ C e v) (hR : R e) :
    SrcEval σ' C' (ρ.sigma e) (ρ.sigma v) := by
  induction hev with
  | beta hs hf ha hb ihf iha ihb =>
    obtain ⟨hok, rf, ra, rb⟩ := H.beta hR hs hf ha hb
    exact sim_beta hok (ihf rf) (iha ra) (ihb rb)
  | zeta hv hb ihv ihb =>
    obtain ⟨hok, rv, rb⟩ := H.zeta hR hv hb
    exact sim_zeta hok (ihv rv) (ihb rb)
  | delta hu hb ih => exact H.delta hR hu hb ih
  | deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 has hc hp ihs ihp =>
    exact H.deltaRec hR h1 h2 h3 h4 h5 h6 h7 h8 h9 has (fun i a v h1 h2 r => ihs i a v h1 h2 r)
      (hconv _ _ hc) hp ihp
  | constAtom h => exact H.constAtom hR h
  | eta h => exact H.eta hR h
  | ctor h1 h2 h3 has ihs => exact H.ctor hR h1 h2 h3 has (fun i a v h1 h2 r => ihs i a v h1 h2 r)
  | casesIota h1 h2 h3 hm h5 h6 ha ihm iha => exact H.casesIota hR h1 h2 h3 hm ihm h5 h6 ha iha
  | casesLitZero h1 h2 h3 h4 _ h6 _ ihm iha => exact H.casesLitZero hR h1 h2 h3 h4 ihm h6 iha
  | casesLitSucc h1 h2 h3 h4 _ h6 _ ihm iha => exact H.casesLitSucc hR h1 h2 h3 h4 ihm h6 iha
  | casesProof h1 h2 h3 hm h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ ihm iha =>
    exact H.casesProof hR h1 h2 h3 hm ihm h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 iha
  | quotMk h1 h2 _ iha => exact H.quotMk hR h1 h2 iha
  | quotLift h1 h2 hf hq h5 h6 hb ihf ihq ihb =>
    exact H.quotLift hR h1 h2 hf ihf hq ihq h5 h6 hb ihb
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hms hatom hmaj h14 h15 h16 h17 h18 hih hk ihms ihmaj
      ihih ihk =>
    exact H.recIota hR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hms
      (fun i m mv h1 h2 r => ihms i m mv h1 h2 r) hatom hmaj ihmaj h14 h15 h16 h17 h18
      hih (fun i f w h1 h2 r => ihih i f w h1 h2 r) hk ihk
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hms hmaj h19 h20 h21 h22
      h23 hih hk ihms ihmaj ihih ihk =>
    exact H.recIotaMut hR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hms
      (fun i m mv h1 h2 r => ihms i m mv h1 h2 r) hmaj ihmaj h19 h20 h21 h22 h23
      hih (fun i h f w h1 h2 h3 r => ihih i h f w h1 h2 h3 r) hk ihk
  | recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hms hmaj h19 h20 h21
      h22 h23 h24 hih hk ihms ihmaj ihih ihk =>
    exact H.recIotaNested hR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hms
      (fun i m mv h1 h2 r => ihms i m mv h1 h2 r) hmaj ihmaj h19 h20 h21 h22 h23 h24
      hih (fun i h f w h1 h2 h3 r => ihih i h f w h1 h2 h3 r) hk ihk
  | proj he hc hf ih =>
    obtain ⟨hok, re⟩ := H.proj hR he hc hf
    exact sim_proj hok hf (ih re)
  | projProp hp he hm ih =>
    obtain ⟨hok, re⟩ := H.projProp hR hp he hm
    exact sim_projProp hok (ih re)
  | lit => exact sim_lit _
  | appCong hs hf hb ha ihf iha =>
    obtain ⟨hok, rf, ra⟩ := H.appCong hR hs hf hb ha
    exact sim_appCong hok (ihf rf) (iha ra)
  | mdata _ ih => exact sim_mdata (ih (H.mdata hR))
  | atom h => exact sim_atom h

end EraseProof.Nest
