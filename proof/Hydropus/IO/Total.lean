import Hydropus.CorrectTotal
import Hydropus.IO.Open
import NaturalModel.Er.Gen.MachObs

/-!
# The run of a program with operations, without a premise on its values

`tree_correct` (`Open.lean`) has the premise that the observations of the source evaluate (`SrcNum`): one derivation for each list of responses. Here one check of
the program gives the numbers of all observations (`obs_value_model`, by the logical relation behind the class).

* `KitTy`: the main term is a kit: `main 0` is a tree, `main 1` and `main 2` are its two functions. Three typings in the typed environment.
* `InKit`: the class for a kit: some typed environment of the declarations passes the checks. `inKit`: as one computation.
* **`kit_total`**: for every list of responses there is one trace, the module runs with it, and each trace that a standard environment knows, by computation or
  by proof, is this one.
-/

set_option autoImplicit false

namespace Hydropus.IO

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Metalean (EnvWF Env Sigs Head Defeq)
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3 NaturalModel.E4
open EraseProof.Test.NVL (nSig nBlock mN)
open EraseProof.ProgModel.Gen (GEnv trAny)
open EraseProof.ProgModel.SlowW (recSel)
open EraseProof.ProgModel.SlowF (checkTypedP ctxWF_nil)
open NaturalModel.Tower.Cmp (axOK_classical towerModels_of_axOK)
open Middle.EtaOps
open Pipeline (FrontProg)
open Middle.ComposeK Middle.ComposeK.Iface5
open EraseProof.Machine.NV (frontMDOf frontM_eq)

universe u

variable {ζ : Sigs}

/-! ## Observations in the kernel -/

/-- A closed term in any context. -/
def cl {n : Nat} (T : Metalean.Expr ζ 0 0) : Metalean.Expr ζ 0 n := T.subst Fin.elim0

theorem cl_subst {n m : Nat} (T : Metalean.Expr ζ 0 0) (σ : Metalean.Subst ζ 0 n m) : (cl T).subst σ = cl T := by
  unfold cl
  rw [Metalean.Expr.subst_subst]
  congr 1
  funext i; exact i.elim0

theorem cl_zero (T : Metalean.Expr ζ 0 0) : cl T = T := by
  unfold cl
  conv_rhs => rw [← Metalean.Expr.subst_id T]
  congr 1
  funext i; exact i.elim0

/-- The kernel term of an observation of the main term `f`. -/
def Obs.tm (ηN : Head ζ (.inductive nSig)) (f : Metalean.Expr ζ 0 0) : Obs → Metalean.Expr ζ 0 0
  | .main => f
  | .num n => natLitM ηN n
  | .app g x => .app (g.tm ηN f) (x.tm ηN f)

/-- **The main term `f` is a kit for the type `Tr` of trees**: `f 0 : Tr`, `f 1 : Tr → Nat → Nat` and `f 2 : Tr → Nat → Nat → Tr`, and `Tr` is no proposition. -/
structure KitTy (E : Env ζ) (ηN : Head ζ (.inductive nSig)) (f Tr : Metalean.Expr ζ 0 0) : Prop where
  tree : E[.nil] ⊢ Tr : .sort (.succ .zero)
  start : E[.nil] ⊢ .app f (natLitM ηN 0) : Tr
  ask : E[.nil] ⊢ .app f (natLitM ηN 1) : .forallE Tr (.forallE (mN ηN) (mN ηN))
  next : E[.nil] ⊢ .app f (natLitM ηN 2) : .forallE Tr (.forallE (mN ηN) (.forallE (mN ηN) (cl Tr)))

section typed

variable {E : Env ζ} {ηN : Head ζ (.inductive nSig)} {f Tr : Metalean.Expr ζ 0 0} (hE : EnvWF E) (hn : (E.get ηN).block = nBlock) (K : KitTy E ηN f Tr)
include hn K

/-- Every tree that a driver reaches is a tree. -/
theorem KitTy.node {t : Obs} (ht : t.Node) : E[.nil] ⊢ t.tm ηN f : Tr := by
  induction ht with
  | start => exact K.start
  | next r _ ih =>
    have h1 := Defeq.app K.next ih
    simp only [Metalean.Expr.inst, Metalean.Expr.subst, mN_subst, cl_subst] at h1
    have h2 := Defeq.app h1 (NaturalModel.Struct3.SK.NT.natLit_typed hn r)
    simp only [Metalean.Expr.inst, Metalean.Expr.subst, mN_subst, cl_subst] at h2
    have h3 := Defeq.app h2 (NaturalModel.Struct3.SK.NT.natLit_typed hn 0)
    simp only [Metalean.Expr.inst, cl_subst, cl_zero] at h3
    exact h3

/-- A question to a tree that a driver reaches is a number. -/
theorem KitTy.asked {t : Obs} (ht : t.Node) (i : Nat) : E[.nil] ⊢ (t.ask i).tm ηN f : mN ηN := by
  have h1 := Defeq.app K.ask (K.node hn ht)
  simp only [Metalean.Expr.inst, Metalean.Expr.subst, mN_subst] at h1
  have h2 := Defeq.app h1 (NaturalModel.Struct3.SK.NT.natLit_typed hn i)
  simp only [Metalean.Expr.inst, mN_subst] at h2
  exact h2

include hE

omit hn K in
theorem pf_of_type {s T : Metalean.Expr ζ 0 0} (hs : E[.nil] ⊢ s : T) (hT : E[.nil] ⊢ T : .sort (.succ .zero)) : pfL2 E .nil s = false :=
  Bool.eq_false_iff.2 fun hp => absurd ((pfL2_ok hE _ _ _ _ .nil hs hT).1 hp) (Nat.succ_ne_zero 0)

theorem KitTy.obs_node {u q : LBTerm} {t : Obs} (ht : t.Node) : ∃ a, ObsT E ηN f u q (t.tm ηN f) a (t.box q) := by
  have num : ∀ n, pfL2 E .nil (natLitM ηN n) = false := fun n =>
    pf_of_type hE (NaturalModel.Struct3.SK.NT.natLit_typed hn n) (EraseProof.Test.NVL.mN_typed hn)
  induction ht with
  | start => exact ⟨_, .app .main (.num 0) (num 0)⟩
  | next r ht ih =>
    obtain ⟨a, ih⟩ := ih
    exact ⟨_, .app (.app (.app (.app .main (.num 2) (num 2)) ih (pf_of_type hE (K.node hn ht) K.tree)) (.num r) (num r)) (.num 0) (num 0)⟩

theorem KitTy.obs_asked {u q : LBTerm} {t : Obs} (ht : t.Node) (i : Nat) : ∃ a, ObsT E ηN f u q ((t.ask i).tm ηN f) a ((t.ask i).box q) := by
  have num : ∀ n, pfL2 E .nil (natLitM ηN n) = false := fun n =>
    pf_of_type hE (NaturalModel.Struct3.SK.NT.natLit_typed hn n) (EraseProof.Test.NVL.mN_typed hn)
  obtain ⟨a, h⟩ := K.obs_node hE hn (u := u) (q := q) ht
  exact ⟨_, .app (.app (.app .main (.num 1) (num 1)) h (pf_of_type hE (K.node hn ht) K.tree)) (.num i) (num i)⟩

end typed

/-! ## Traces -/

/-- `Trace.mono` with the questions to the trees that a driver reaches. -/
theorem Trace.mono_ask {N N' : Obs → Nat → Prop} (h : ∀ (t : Obs) (i n : Nat),t.Node → N (t.ask i) n → N' (t.ask i) n) {t : Obs} {rs : List Nat}
    {ops : List (Nat × Nat)} {res : Option Nat} (H : Trace N t rs ops res) (ht : t.Node) : Trace N' t rs ops res := by
  induction H with
  | done h0 h1 => exact .done (h _ _ _ ht h0) (h _ _ _ ht h1)
  | wait h0 h1 => exact .wait (h _ _ _ ht h0) (h _ _ _ ht h1)
  | step h0 h1 _ ih => exact .step (h _ _ _ ht h0) (h _ _ _ ht h1) (ih (.next _ ht))

/-- **If each question has a number, there is a trace for every list of responses.** -/
theorem Trace.total {N : Obs → Nat → Prop} (h : ∀ (t : Obs) (i : Nat),t.Node → ∃ n, N (t.ask i) n) :
    ∀ (rs : List Nat) {t : Obs}, t.Node → ∃ ops res, Trace N t rs ops res
  | rs, t, ht => by
    obtain ⟨c, hc⟩ := h t 0 ht
    obtain ⟨a, ha⟩ := h t 1 ht
    match c, rs with
    | 0, _ => exact ⟨_, _, .done hc ha⟩
    | c + 1, [] => exact ⟨_, _, .wait hc ha⟩
    | c + 1, r :: rs =>
      obtain ⟨ops, res, H⟩ := Trace.total h rs (.next r ht)
      exact ⟨_, _, .step hc ha H⟩

/-! ## The class for a kit -/

/-- **The number `j` is equal to the observation `a` of the written term `e₀` in the environment**, where `e₀` is equal to the kit `e` that is compiled. Both
equations are by `CvG` without guards: computation, proofs of equations, and replacement of equal terms. Without replaced functions `e₀` is `e` (`EqObs.of_eq`,
`EqObs.of_proof`); with a `@[csimp]` theorem the equation of the two terms is a proof (`EqObs.of_repl`). -/
def EqObs (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (e₀ e : Lean.Expr) (a : Obs) (j : Nat) : Prop :=
  ∃ f₀ f Tr, TrM E B .nil .nil .nil e₀ f₀ ∧ TrM E B .nil .nil .nil e f ∧ KitTy E ηN f Tr ∧
    CvG E .nil List.nil f₀ f ∧ CvG E .nil List.nil (a.tm ηN f₀) (natLitM ηN j)

section eqObs

variable {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} {e₀ e : Lean.Expr} {f₀ f Tr : Metalean.Expr ζ 0 0} {a : Obs} {j : Nat}

theorem KitTy.typed (K : KitTy E ηN f Tr) : NaturalModel.E4.Gen.Typed E .nil f :=
  ⟨_, K.start.app_inv.choose_spec.choose_spec.1⟩

/-- An observation of equal terms, by replacement. -/
theorem Obs.cvG (h : CvG E .nil List.nil f₀ f) (a : Obs) (h₀ : NaturalModel.E4.Gen.Typed E .nil (a.tm ηN f₀))
    (h₁ : NaturalModel.E4.Gen.Typed E .nil (a.tm ηN f)) : CvG E .nil List.nil (a.tm ηN f₀) (a.tm ηN f) := by
  induction a with
  | main => exact h
  | num n => obtain ⟨T, hT⟩ := h₀; exact .defeq hT
  | app g x ih ih' =>
    obtain ⟨_, h₀'⟩ := h₀
    obtain ⟨_, h₁'⟩ := h₁
    obtain ⟨_, _, h2, h3, -⟩ := h₀'.app_inv
    obtain ⟨_, _, h4, h5, -⟩ := h₁'.app_inv
    exact .app ⟨_, h₀'⟩ ⟨_, h₁'⟩ (ih ⟨_, h2⟩ ⟨_, h4⟩) (ih' ⟨_, h3⟩ ⟨_, h5⟩)

/-- By computation. -/
theorem EqObs.of_eq (hf : TrM E B .nil .nil .nil e f) (K : KitTy E ηN f Tr) (h : E[.nil] ⊢ a.tm ηN f ≡ natLitM ηN j : mN ηN) : EqObs E B ηN e e a j :=
  ⟨f, f, Tr, hf, hf, K, .defeq K.typed.choose_spec, .defeq h⟩

/-- By a proof of the equation. -/
theorem EqObs.of_proof (hn : (E.get ηN).block = nBlock) (hf : TrM E B .nil .nil .nil e f) (K : KitTy E ηN f Tr) (ht : E[.nil] ⊢ a.tm ηN f : mN ηN)
    (h : ProvEq E ηN (a.tm ηN f) j) : EqObs E B ηN e e a j :=
  ⟨f, f, Tr, hf, hf, K, .defeq K.typed.choose_spec, ProvEq.cvG hn ht h⟩

/-- **For a term with replaced functions**: a proof of `e₀ = e` in the environment, at any type `α`, and the number of the written term `e₀`. -/
theorem EqObs.of_repl {ηQ : Head ζ (.inductive Metalean.Eq.sig)} (hQ : (E.get ηQ).block = Metalean.Eq.block) {l : Metalean.Level 0} {α p : Metalean.Expr ζ 0 0}
    (h₀ : TrM E B .nil .nil .nil e₀ f₀) (hf : TrM E B .nil .nil .nil e f) (K : KitTy E ηN f Tr) (hα : E[.nil] ⊢ α : .sort l) (ht₀ : E[.nil] ⊢ f₀ : α)
    (ht : E[.nil] ⊢ f : α) (hp : E[.nil] ⊢ p : Metalean.Quot.eqApp ηQ l α f₀ f) (h : CvG E .nil List.nil (a.tm ηN f₀) (natLitM ηN j)) :
    EqObs E B ηN e₀ e a j := by
  obtain ⟨_, hT⟩ := hp.regular
  exact ⟨f₀, f, Tr, h₀, hf, K, .eqn ηQ hQ hp (.defeq hT) hα ht₀ ht, h⟩

end eqObs

/-- **`n` is the number of the observation `a` of the kit `e` in every standard environment of `P`** (compare `KernelNatStd`): each numeral that is equal to it, also
through a term `e₀` that is equal to `e`, is `n`, and it has the value `n` in a set model of the environment. -/
structure KitNumStd (P : List ConstantInfo) (e : Lean.Expr) (a : Obs) (n : Nat) : Prop where
  uniq : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN → ∀ (e₀ : Lean.Expr) (j : ℕ), EqObs E B ηN e₀ e a j → j = n
  model : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
    ∀ {f Tr : Metalean.Expr ζ 0 0}, TrM E B .nil .nil .nil e f → KitTy E ηN f Tr →
      ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, N.val (a.tm ηN f) = N.val (natLitM ηN n)

/-- The main term `e` with its translation, a kit for the type `tree` (`k`: the fuel of the type checker). -/
def kitTyAt {P : List ConstantInfo} (g : GEnv P) (k : Nat) (e tree : Lean.Expr) :
    Option {p : Head g.ζ (.inductive nSig) × Metalean.Expr g.ζ 0 0 × Metalean.Expr g.ζ 0 0 // g.B ``Nat = some (.ind p.1 0) ∧
      (g.E.get p.1).block = nBlock ∧ TrM g.E g.B .nil .nil .nil e p.2.1 ∧ KitTy g.E p.1 p.2.1 p.2.2} :=
  match natHeadE? g.E g.B, trAny g.E g.B g.hwf k k .nil e, trAny g.E g.B g.hwf k k .nil tree with
  | some ⟨η, h1, h2⟩, some ⟨f, hf⟩, some ⟨T, _⟩ =>
    match checkTypedP (recSel k) g.hwf ctxWF_nil T (.sort (.succ .zero)),
      checkTypedP (recSel k) g.hwf ctxWF_nil (.app f (natLitM η 0)) T,
      checkTypedP (recSel k) g.hwf ctxWF_nil (.app f (natLitM η 1)) (.forallE T (.forallE (mN η) (mN η))),
      checkTypedP (recSel k) g.hwf ctxWF_nil (.app f (natLitM η 2)) (.forallE T (.forallE (mN η) (.forallE (mN η) (cl T)))) with
    | .ok ⟨t0⟩, .ok ⟨t1⟩, .ok ⟨t2⟩, .ok ⟨t3⟩ => some ⟨(η, f, T), h1, h2, hf, t0, t1, t2, t3⟩
    | _, _, _, _ => none
  | _, _, _ => none

/-- **The class for a kit at the typed environment `g`**: the checks of `acceptAllM` with the types of a kit in place of the type `Nat` of the main term. `chk`: the
check of the operations of the kernel; `k`: the parameter of the checks of the main term. -/
def acceptKit {P : List ConstantInfo} (chk : GEnv P → Bool) (k : Nat) (g : GEnv P) (view : EnvView)
    (cfg : ErasureConfig) (e tree : Lean.Expr) : Except String (GlobalDeclarations × LBTerm) :=
  match pre? g.E with
  | none => .error "axioms"
  | some _ => if eqB g.E g.B then if natCtorsB P then if (g.B ``Nat.add).isSome then if chk g then
      match kitTyAt g k e tree with
      | none => .error "main term: not a kit"
      | some _ => match acceptRunM (youngB g.B) P view cfg e with
        | .error m => .error s!"erased program: {m}"
        | .ok o => .ok o.1
    else .error "kernel operations" else .error "Nat.add" else .error "constructors of Nat" else .error "Eq"

/-- **The numbers of all questions of a kit of the class**, and for each standard environment one set model in which all questions have these numbers. -/
theorem nums_of_acceptKit_model {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {P : List ConstantInfo} {g : GEnv P} {chk : GEnv P → Bool} (hchk : chk g = true → OpsSound g.E g.B)
    {k : Nat} {view : EnvView} {cfg : ErasureConfig} {e tree : Lean.Expr} {lenv : GlobalDeclarations}
    {tb : LBTerm} (h : acceptKit chk k g view cfg e tree = .ok (lenv, tb)) :
    (∃ decls, runM view cfg e = some (decls, lenv, tb)) ∧
    (∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (f Tr : Metalean.Expr ζ 0 0),
      StdEnv P E B ηN ∧ TrM E B .nil .nil .nil e f ∧ KitTy E ηN f Tr) ∧
    (∀ (t : Obs) (i : Nat), t.Node → ∃ n : ℕ, BoxNum (lenv, tb) (t.ask i) n ∧ KitNumStd.{u} P e (t.ask i) n) ∧
    ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
      ∀ {f Tr : Metalean.Expr ζ 0 0}, TrM E B .nil .nil .nil e f → KitTy E ηN f Tr →
        ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, ∀ (t : Obs) (i n : Nat), t.Node → BoxNum (lenv, tb) (t.ask i) n →
          N.val ((t.ask i).tm ηN f) = N.val (natLitM ηN n) := by
  unfold acceptKit at h
  split at h
  · cases h
  rename_i p _
  split at h
  case isFalse => cases h
  rename_i hQ
  split at h
  case isFalse => cases h
  rename_i hct
  split at h
  case isFalse => cases h
  rename_i had
  split at h
  case isFalse => cases h
  rename_i hck
  split at h
  · cases h
  rename_i q _
  split at h
  · cases h
  rename_i o _
  simp only [Except.ok.injEq] at h
  obtain ⟨o, ho⟩ := o
  subst h
  obtain ⟨decls, ds, lu, ub, S₀, sws, hrun, hsub, EU, hub, hcl, h3, h4, h5⟩ := ho
  have S : StdEnv P g.E g.B q.1.1 := ⟨g.henv, g.hwf, eqOK_of_B hQ, axOK_classical.of_forall p.1 p.2, q.2.1, q.2.2.1, hchk hck⟩
  have key : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
      ∀ {f Tr : Metalean.Expr ζ 0 0}, TrM E B .nil .nil .nil e f → KitTy E ηN f Tr →
      ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, ∀ (t : Obs) (i : Nat), t.Node → ∃ n : ℕ, EvM lenv ((t.ask i).box tb) (enc n) ∧
        (∀ j : ℕ, CvG E .nil List.nil ((t.ask i).tm ηN f) (natLitM ηN j) → j = n) ∧ N.val ((t.ask i).tm ηN f) = N.val (natLitM ηN n) := by
    intro ζ E B ηN S' f Tr hf K
    have had' : (B ``Nat.add).isSome = true := by
      have hmem := g.henv.bound (c := ``Nat.add) (by intro h0; rw [h0] at had; cases had)
      cases hf : findDecl P ``Nat.add with
      | none => exact absurd hmem (not_mem_of_findDecl_none hf)
      | some ci =>
        obtain ⟨b, hb, -⟩ := S'.prog.lookup S'.wf hf
        rw [hb]; rfl
    obtain ⟨N, hN⟩ := obs_values_model hm hi EU S'.prog S'.wf S'.eq (towerModels_of_axOK hm hi S'.ax S'.wf) S'.nat S'.block hct S'.ops had' hsub h3 h4 hf
      ⟨_, K.start.app_inv.choose_spec.choose_spec.1⟩ hub hcl (youngB_eq g.henv S'.prog ▸ h5)
    refine ⟨N, fun t i ht => ?_⟩
    obtain ⟨a, ha⟩ := K.obs_asked S'.wf S'.block (u := ub) (q := tb) ht i
    exact hN ha (K.asked S'.block ht i)
  refine ⟨⟨decls, hrun⟩, ⟨g.ζ, g.E, g.B, q.1.1, q.1.2.1, q.1.2.2, S, q.2.2.2.1, q.2.2.2.2⟩, fun t i ht => ?_, fun {ζ E B ηN} S' {f Tr} hf K => ?_⟩
  · obtain ⟨_, hS⟩ := key S q.2.2.2.1 q.2.2.2.2
    obtain ⟨n, hn, -⟩ := hS t i ht
    refine ⟨n, hn, fun {ζ E B ηN} S' e₀ j hj => ?_, fun {ζ E B ηN} S' {f Tr} hf K => ?_⟩
    · obtain ⟨f₀, f, Tr, -, hf, K, h0, hj⟩ := hj
      obtain ⟨_, hS'⟩ := key S' hf K
      obtain ⟨n', hn', h6, -⟩ := hS' t i ht
      obtain rfl : n' = n := enc_injective (AsmNat.LBEvalD.deterministic hn'.toD hn.toD)
      exact h6 j ((Obs.cvG h0 _ hj.typed.1 ⟨_, K.asked S'.block ht i⟩).symm.trans hj)
    · obtain ⟨N, hS'⟩ := key S' hf K
      obtain ⟨n', hn', -, h8⟩ := hS' t i ht
      obtain rfl : n' = n := enc_injective (AsmNat.LBEvalD.deterministic hn'.toD hn.toD)
      exact ⟨N, h8⟩
  · obtain ⟨N, hS'⟩ := key S' hf K
    refine ⟨N, fun t i n ht hn => ?_⟩
    obtain ⟨n', hn', -, h8⟩ := hS' t i ht
    obtain rfl : n' = n := enc_injective (AsmNat.LBEvalD.deterministic hn'.toD hn.toD)
    exact h8

/-- `nums_of_acceptKit_model` without the common model. -/
theorem nums_of_acceptKit {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {P : List ConstantInfo} {g : GEnv P} {chk : GEnv P → Bool} (hchk : chk g = true → OpsSound g.E g.B)
    {k : Nat} {view : EnvView} {cfg : ErasureConfig} {e tree : Lean.Expr} {lenv : GlobalDeclarations}
    {tb : LBTerm} (h : acceptKit chk k g view cfg e tree = .ok (lenv, tb)) :
    (∃ decls, runM view cfg e = some (decls, lenv, tb)) ∧
    (∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (f Tr : Metalean.Expr ζ 0 0),
      StdEnv P E B ηN ∧ TrM E B .nil .nil .nil e f ∧ KitTy E ηN f Tr) ∧
    ∀ (t : Obs) (i : Nat), t.Node → ∃ n : ℕ, BoxNum (lenv, tb) (t.ask i) n ∧ KitNumStd.{u} P e (t.ask i) n :=
  have H := nums_of_acceptKit_model hm hi hchk h
  ⟨H.1, H.2.1, H.2.2.1⟩

/-- The checks of the class for the source `s` of the command, at the typed environment `g`. `j`: the parameter for the operations of the kernel, `k`: that for the
main term. -/
def kitAt {P : List ConstantInfo} (j k : Nat) (g : GEnv P) (s : FrontSrc) : Except String (GlobalDeclarations × LBTerm) :=
  acceptKit (opsChk (opsKB j)) k g s.view s.cfg s.e (.const ``Tree .nil)

/-- **The class for a kit**: some typed environment of the declarations `P` passes the checks. How the environment was found does not matter, nor with which
parameters, so a program may search for it and stop at a time limit (`Entry/Proved.lean`). -/
def InKit (P : List ConstantInfo) (s : FrontSrc) : Prop := ∃ (g : GEnv P) (j k : Nat) (q : GlobalDeclarations × LBTerm), kitAt j k g s = .ok q

/-- The class for a kit as one computation, with the environment by `buildEnvL`. -/
def inKit (k : Nat) (ns : List Name) (v : EnvView) (s : FrontSrc) : Bool :=
  match buildEnvL k (classP v ns).length (classP v ns) with
  | .error _ => false
  | .ok g => match kitAt k k g s with
    | .ok _ => true
    | .error _ => false

theorem inKit_in {k : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : inKit k ns v s = true) : InKit (classP v ns) s := by
  unfold inKit at h
  split at h
  · cases h
  rename_i g _
  split at h
  · rename_i q hq
    exact ⟨g, k, k, q, hq⟩
  · cases h

/-! ## The theorem -/

/-- **`kit_total` with one set model for all runs.** The operations and the results are functions of the responses, and in each standard environment there is one set model in which
every question of every run has its number. -/
theorem kit_total_model {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true) {P : List ConstantInfo} (hcl : InKit P s)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ (ops : List Nat → List (Nat × Nat)) (res : List Nat → Option Nat),
      (∀ rs, Trace (KitNumStd.{u} P s.e) .start rs (ops rs) (res rs) ∧
        (∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
          ∀ e₀ ops' res', Trace (EqObs E B ηN e₀ s.e) .start rs ops' res' → ops' = ops rs ∧ res' = res rs) ∧
        (SmallTrace rs (ops rs) (res rs) → o.Runs c (fun call => drive call rs) (KitFreed (ops rs) (res rs)))) ∧
      ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
        ∀ {f Tr : Metalean.Expr ζ 0 0}, TrM E B .nil .nil .nil s.e f → KitTy E ηN f Tr →
          ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, ∀ rs, Trace (fun a n => N.val (a.tm ηN f) = N.val (natLitM ηN n)) .start rs (ops rs) (res rs) := by
  obtain ⟨g, j, k, q, hq⟩ := hcl
  obtain ⟨⟨decls, hr⟩, -, H, HM⟩ := nums_of_acceptKit_model.{u} hm hi (fun hg => opsChk_snd (fun h => opsK_of_B g h) hg) (lenv := q.1) (tb := q.2) hq
  obtain ⟨hcd, inl, hep⟩ := runM_ok hr
  have hL : frontMDOf s.view s.cfg s.e = .ok q := by simp only [frontMDOf, hcd, hep]
  unfold boxB at hbox
  rw [hL] at hbox
  simp only [Bool.and_eq_true] at hbox
  have hwn := wfLBN_of_B hbox.1
  have hod := opsDeclP_of_B hbox.2
  -- the front reads the view, the settings and the term only
  let p : FrontProg := ⟨s.P, .nil, .nil, fun _ => none, s.view, s.cfg, List.nil, s.e, .sort .zero⟩
  obtain ⟨L, hL', hds⟩ := Middle.Word.compileKS_ok (Middle.Word.compileKS_of_run (p := p) (s := s) rfl rfl rfl (kernelPure_ok hp))
  obtain rfl : q = L := by
    rw [frontM_eq] at hL'
    have := hL.symm.trans hL'
    cases this
    rfl
  have hw : E2E.NatW.wcheck ds = true :=
    ((tailK4 _ _).wf ((Middle.Word.stageFor s).sound.1 _ _ (etaOps_wfLB_decl hwn hod) rfl) hds).wcheck
  -- the trace, with the numbers of both sides
  choose ops res T using fun rs => Trace.total (N := fun a n => BoxNum q a n ∧ KitNumStd.{u} P s.e a n) H rs .start
  have T2 : ∀ rs, Trace (BoxNum q) .start rs (ops rs) (res rs) := fun rs => (T rs).mono_ask (fun _ _ _ _ h => h.1) .start
  refine ⟨ops, res, fun rs => ⟨(T rs).mono_ask (fun _ _ _ _ h => h.2) .start, fun {ζ E B ηN} S e₀ ops' res' T' => ?_, fun hs => ?_⟩,
    fun {ζ E B ηN} S {f Tr} hf K => ?_⟩
  · -- both traces are traces of one relation with at most one number
    have T3 : Trace (BoxNum q) .start rs ops' res' := T'.mono_ask (fun t i n ht h => by
      obtain ⟨n', h1, h2⟩ := H t i ht
      rwa [h2.uniq S e₀ n h]) .start
    exact Trace.unique (fun a n m h1 h2 => enc_injective (AsmNat.LBEvalD.deterministic h1.toD h2.toD)) T3 (T2 rs)
  · obtain ⟨rfl, hk, C, q', hq', hl, hg, ht⟩ := emit_big ho hb
    exact ⟨C, q', hq', ht, back_drive (route_direct c) hk hq' hl hg hs (dsBig_wcheck hw)
      ((T rs).mono_ask (fun _ _ _ _ h => passes_num (tail_num hwn hod hds h.1)) .start)⟩
  · obtain ⟨N, hN⟩ := HM S hf K
    exact ⟨N, fun rs => (T2 rs).mono_ask (fun t i n ht h => hN t i n ht h) .start⟩

/-- **The run of a program with operations, for all responses, from one check of the program.** Premises: the tower of inaccessible cardinals, the class for a kit,
the check `boxB` of the emitted λ□ program, and the run of the compiler. No premise says that a value exists, and none speaks about the responses.

For every list of responses there are operations `ops` and a result `res` such that

* every trace that a standard environment knows for these responses, by computation or by proofs of equations, is `ops` and `res`; also if it is known for a written
  term `e₀` and `s.e` is this term after replacements (`@[csimp]`) that the environment proves (`EqObs`);
* each question of the trace has its number in a set model of every standard environment (`KitNumStd`);
* if the numbers are below `2^63`, the driver performs `ops` on the module and gets `res`, or it fails on the model (`Output.Runs`). -/
theorem kit_total {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB s = true) {P : List ConstantInfo} (hcl : InKit P s)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∀ rs, ∃ ops res, Trace (KitNumStd.{u} P s.e) .start rs ops res ∧
      (∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
        ∀ e₀ ops' res', Trace (EqObs E B ηN e₀ s.e) .start rs ops' res' → ops' = ops ∧ res' = res) ∧
      (SmallTrace rs ops res → o.Runs c (fun call => drive call rs) (KitFreed ops res)) := by
  obtain ⟨ops, res, H, -⟩ := kit_total_model.{u} hm hi hbox hcl hp ho hb
  exact fun rs => ⟨ops rs, res rs, H rs⟩

end Hydropus.IO
