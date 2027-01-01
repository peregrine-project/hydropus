import NaturalModel.Er.Gen.Child
import NaturalModel.Er.Arity
import NaturalModel.Struct3.OracleHead
import NaturalModel.Tower.WfPrem

/-!
# The oracles of the general erasure relation

Each oracle speaks of typing derivations or of evaluation of λ□, not of a model.

* `CvG E Γ G a b`: conversion under the guards `G`: definitional equality, the equations of `G`, terms
  with a kernel proof of `a = b` (unfolding theorems of recursive definitions), two proofs, and
  replacement of equal terms in a typed term, also below a `λ`.
* `AbG`: the guards contradict each other: a proof of a proposition that `CvG` identifies with one that
  implies every proposition.
* `SimE`: administrative steps of λ□: every value of `t'` is a value of `t`, for all values of the
  variables of the scope.
* `Lab`, `DcG`: the measure of a fixpoint. `Lab.str`: a position of an inductive type, and calls at
  structurally smaller values (`SubT`). `Lab.wf`: a relation with a kernel proof of the principle of
  induction, and calls with a kernel proof of `r y x`.
* `genSys`: the system of these oracles; `sysOK_gen`: it is correct in every model of the environment.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.WfFix (Γ3 indTy WfSem wfSem_of_term relOf eq_of_mem)

universe u

variable {ζ : Sigs}

/-! ## Conversion under guards -/

/-- The proposition that implies every proposition. -/
abbrev falsum {n : Nat} : Expr ζ 0 n := .forallE (.sort .zero) (.var (Fin.last n))

/-- **Conversion under the guards `G`.** -/
inductive CvG (E : Env ζ) : {n : Nat} → (Γ : Ctx ζ 0 0 n) → (G : Guards ζ n) → Expr ζ 0 n → Expr ζ 0 n → Prop
  | defeq {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {a b T : Expr ζ 0 n} : E[Γ] ⊢ a ≡ b : T → CvG E Γ G a b
  | guard {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {a b : Expr ζ 0 n} : (a, b) ∈ G → Typed E Γ a → Typed E Γ b →
      CvG E Γ G a b
  | symm {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {a b : Expr ζ 0 n} : CvG E Γ G a b → CvG E Γ G b a
  | trans {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {a b c : Expr ζ 0 n} : CvG E Γ G a b → CvG E Γ G b c → CvG E Γ G a c
  /-- The bodies of two abstractions may be replaced. The guards that are used below the `λ` are typed. -/
  | lam {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {A : Expr ζ 0 n} {l : Level 0} {b b' B : Expr ζ 0 (n + 1)}
      (G₀ : Guards ζ n) : E[Γ] ⊢ A : .sort l → E[Γ.snoc A] ⊢ b : B → E[Γ.snoc A] ⊢ b' : B →
      (∀ p ∈ G₀, p ∈ G ∧ Typed E Γ p.1 ∧ Typed E Γ p.2) →
      CvG E (Γ.snoc A) (G₀.map fun p => (p.1.wk, p.2.wk)) b b' → CvG E Γ G (.lam A b) (.lam A b')
  /-- Equal terms may be replaced in a term `F`. -/
  | subst {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {m : Nat} (Θ : Ctx ζ 0 0 m) (σ₁ σ₂ : Subst ζ 0 m n) (F B : Expr ζ 0 m) :
      E[Θ] ⊢ ok → E[Θ] ⊢ F : B → SubstWF E Θ Γ σ₁ → SubstWF E Θ Γ σ₂ →
      (∀ v, CvG E Γ G (σ₁ v) (σ₂ v)) → CvG E Γ G (F.subst σ₁) (F.subst σ₂)
  /-- Two proofs, also of different propositions. -/
  | proofs {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {a b A B : Expr ζ 0 n} : E[Γ] ⊢ a : A → E[Γ] ⊢ A : .sort .zero → E[Γ] ⊢ b : B →
      E[Γ] ⊢ B : .sort .zero → CvG E Γ G a b
  /-- A kernel proof of an equation. -/
  | eqn {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {pr A α a b : Expr ζ 0 n} {l : Level 0}
      (ηeq : Head ζ (.inductive Eq.sig)) :
      (E.get ηeq).block = Eq.block → E[Γ] ⊢ pr : A → CvG E Γ G A (Quot.eqApp ηeq l α a b) →
      E[Γ] ⊢ α : .sort l → E[Γ] ⊢ a : α → E[Γ] ⊢ b : α → CvG E Γ G a b
  /-- The parts of an application may be replaced, also when only the guards identify their types. -/
  | app {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {f f' a a' : Expr ζ 0 n} : Typed E Γ (.app f a) → Typed E Γ (.app f' a') →
      CvG E Γ G f f' → CvG E Γ G a a' → CvG E Γ G (.app f a) (.app f' a')
  /-- The parts of an inductive type may be replaced. -/
  | ind {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level 0) (ps ps' : Fin ι.nparams → Expr ζ 0 n) (is is' : Fin (ι.nindices s) → Expr ζ 0 n) :
      Typed E Γ (.ind η s ls ps is) → Typed E Γ (.ind η s ls ps' is') →
      (∀ p, CvG E Γ G (ps p) (ps' p)) → (∀ i, CvG E Γ G (is i) (is' i)) →
      CvG E Γ G (.ind η s ls ps is) (.ind η s ls ps' is')
  /-- The parts of a constructor may be replaced. -/
  | ctor {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level 0) (ps ps' : Fin ι.nparams → Expr ζ 0 n)
      (fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 n)
      (rs rs' : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n) :
      Typed E Γ (.ctor η s c ls ps fds rs) → Typed E Γ (.ctor η s c ls ps' fds' rs') →
      (∀ p, CvG E Γ G (ps p) (ps' p)) → (∀ f, CvG E Γ G (fds f) (fds' f)) →
      (∀ f, CvG E Γ G (rs f) (rs' f)) →
      CvG E Γ G (.ctor η s c ls ps fds rs) (.ctor η s c ls ps' fds' rs')
  /-- The indices and the major premise of a recursor may be replaced. -/
  | recr {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level 0) (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (ms : Fin ι.nsorts → Expr ζ 0 n)
      (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n)
      (is is' : Fin (ι.nindices s) → Expr ζ 0 n) (maj maj' : Expr ζ 0 n) :
      Typed E Γ (.recr η s ls l ps ms mins is maj) → Typed E Γ (.recr η s ls l ps ms mins is' maj') →
      (∀ i, CvG E Γ G (is i) (is' i)) → CvG E Γ G maj maj' →
      CvG E Γ G (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps ms mins is' maj')

/-- **The guards contradict each other**: a proposition with a proof is equal under the guards to one
that implies every proposition. -/
def AbG (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) : Prop :=
  ∃ pr A F q : Expr ζ 0 n, (E[Γ] ⊢ pr : A) ∧ CvG E Γ G A F ∧ E[Γ] ⊢ q : .forallE F falsum

/-! ## Administrative steps -/

/-- **Administrative steps of λ□**: every value of `t'` is a value of `t`, for all values of the
variables of the scope `m`. -/
def SimE (ρ : RParams) (m : Nat) (t t' : LBTerm) : Prop :=
  ∀ w : Fin m → LBTerm, (∀ v, Val ρ (w v)) → ∀ v, Ev ρ (substl (rl w) t') v → Ev ρ (substl (rl w) t) v

/-! ## Measures -/

/-- **A structural measure.** Member `i` reads its values (parameters of the measure, then arguments)
in the context `Θ i`; `par`, `ix`, `maj` are the parameters, the indices and the value of the
inductive type on which the recursion runs. -/
structure StrLab (ζ : Sigs) where
  {ι : IndSig}
  η : Head ζ (.inductive ι)
  ls : Fin ι.nlevels → Level 0
  k : Nat → Nat
  Θ : (i : Nat) → Ctx ζ 0 0 (k i)
  so : Nat → Fin ι.nsorts
  par : (i : Nat) → Fin ι.nparams → Expr ζ 0 (k i)
  ix : (i : Nat) → Fin (ι.nindices (so i)) → Expr ζ 0 (k i)
  maj : (i : Nat) → Expr ζ 0 (k i)

/-- **A measure from a relation of the kernel**: member `i` has the measure `arg i : α i` and the
relation `r i` on `α i`. -/
structure WfLab (ζ : Sigs) where
  k : Nat → Nat
  Θ : (i : Nat) → Ctx ζ 0 0 (k i)
  α : (i : Nat) → Expr ζ 0 (k i)
  r : (i : Nat) → Expr ζ 0 (k i)
  arg : (i : Nat) → Expr ζ 0 (k i)

/-- The labels of the fixpoints. -/
inductive Lab (ζ : Sigs) where
  | str : StrLab ζ → Lab ζ
  | wf : WfLab ζ → Lab ζ

/-- A sort with its indices, and an element. -/
abbrev IxTm (ζ : Sigs) (ι : IndSig) (n : Nat) : Type :=
  (Σ s : Fin ι.nsorts, Fin (ι.nindices s) → Expr ζ 0 n) × Expr ζ 0 n

/-- **Structurally smaller terms** under the guards `G`, at the parameters `ps`. -/
inductive SubT (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) :
    IxTm ζ ι n → IxTm ζ ι n → Prop
  /-- A recursive field of a constructor, applied to arguments of its telescope. -/
  | step {y : IxTm ζ ι n} (c : Fin (ι.nctors y.1.1)) (fds : Fin (ι.ctors y.1.1 c).nfields → Expr ζ 0 n)
      (recFds : Fin (ι.ctors y.1.1 c).nrecFields → Expr ζ 0 n) (f : Fin (ι.ctors y.1.1 c).nrecFields)
      (ts : Fin ((ι.ctors y.1.1 c).recursiveArity f) → Expr ζ 0 n) (T : Expr ζ 0 n) (l : Level 0) :
      E[Γ] ⊢ .ctor η y.1.1 c ls ps fds recFds : T → E[Γ] ⊢ T : .sort l → l.eval ν0 ≠ 0 →
      CvG E Γ G y.2 (.ctor η y.1.1 c ls ps fds recFds) →
      SubstWF E (((E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele){ls}) Γ
        (Fin.append ps fds) →
      SubstWF E (((E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele ++
        (((E.get η).block.ctors y.1.1 c).recursive f).tele){ls}) Γ
        (Fin.append (Fin.append ps fds) ts) →
      (∀ i, CvG E Γ G (y.1.2 i) (((E.get η).block.ctors y.1.1 c).targetIndex ls ps fds i)) →
      SubT E Γ G η ls ps
        (⟨(ι.ctors y.1.1 c).recursiveTarget f, fun i =>
            (((((E.get η).block.ctors y.1.1 c).recursive f).indices i){ls}).subst
              (Fin.append (Fin.append ps fds) ts)⟩, (recFds f).apps ts) y
  | conv {s : Fin ι.nsorts} {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {t t' : Expr ζ 0 n}
      {y : IxTm ζ ι n} : (∀ i, CvG E Γ G (is' i) (is i)) → CvG E Γ G t' t →
      SubT E Γ G η ls ps (⟨s, is⟩, t) y → SubT E Γ G η ls ps (⟨s, is'⟩, t') y
  | trans {x y z : IxTm ζ ι n} : SubT E Γ G η ls ps x y → SubT E Γ G η ls ps y z →
      SubT E Γ G η ls ps x z

/-- **The arguments `as` of a call are smaller than those of the current call.** The values of the
measure (parameters, then arguments) are read by the substitutions `σ'` and `σ`. -/
inductive DcG (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) :
    Mark ζ (Lab ζ) n → List (Expr ζ 0 n) → Prop
  | str (l : StrLab ζ) (i j N : Nat) (prm cur as : List (Expr ζ 0 n))
      (σ' : Subst ζ 0 (l.k i) n) (σ : Subst ζ 0 (l.k j) n) :
      List.ofFn σ' = prm ++ as → List.ofFn σ = prm ++ cur →
      E[l.Θ i] ⊢ ok → E[l.Θ j] ⊢ ok → SubstWF E (l.Θ i) Γ σ' → SubstWF E (l.Θ j) Γ σ →
      (∀ p, Typed E (l.Θ i) (l.par i p)) → (∀ p, Typed E (l.Θ i) (l.ix i p)) →
      Typed E (l.Θ i) (l.maj i) →
      (∀ p, Typed E (l.Θ j) (l.par j p)) → (∀ p, Typed E (l.Θ j) (l.ix j p)) →
      Typed E (l.Θ j) (l.maj j) →
      (∀ p, CvG E Γ G ((l.par i p).subst σ') ((l.par j p).subst σ)) →
      SubT E Γ G l.η l.ls (fun p => (l.par j p).subst σ)
        (⟨l.so i, fun p => (l.ix i p).subst σ'⟩, (l.maj i).subst σ')
        (⟨l.so j, fun p => (l.ix j p).subst σ⟩, (l.maj j).subst σ) →
      DcG E Γ G ⟨.str l, i, N, prm, j, cur⟩ as
  | wf (l : WfLab ζ) (i j N : Nat) (prm cur as : List (Expr ζ 0 n))
      (σ' : Subst ζ 0 (l.k i) n) (σ : Subst ζ 0 (l.k j) n) (u v : Level 0) (W : Expr ζ 0 3)
      (t : Expr ζ 0 0) (C h pr A : Expr ζ 0 n) :
      List.ofFn σ' = prm ++ as → List.ofFn σ = prm ++ cur →
      E[l.Θ i] ⊢ ok → E[l.Θ j] ⊢ ok → SubstWF E (l.Θ i) Γ σ' → SubstWF E (l.Θ j) Γ σ →
      Typed E (l.Θ i) (l.r i) → Typed E (l.Θ j) (l.r j) →
      Typed E (l.Θ i) (l.α i) → Typed E (l.Θ j) (l.α j) →
      E[l.Θ i] ⊢ l.arg i : l.α i → E[l.Θ j] ⊢ l.arg j : l.α j →
      CvG E Γ G ((l.α i).subst σ') ((l.α j).subst σ) →
      CvG E Γ G ((l.r i).subst σ') ((l.r j).subst σ) →
      -- the relation is well founded: a closed proof of the principle of induction from `W`
      E[.nil] ⊢ t : indTy u v W → (Typed E (Γ3 u v) W) →
      SubstWF E (Γ3 u v) Γ (Fin.snoc (α := fun _ => Expr ζ 0 n) (Fin.snoc (α := fun _ => Expr ζ 0 n)
        (Fin.snoc (α := fun _ => Expr ζ 0 n) Fin.elim0 ((l.α j).subst σ)) C) ((l.r j).subst σ)) →
      E[Γ] ⊢ h : W.subst (Fin.snoc (α := fun _ => Expr ζ 0 n) (Fin.snoc (α := fun _ => Expr ζ 0 n)
        (Fin.snoc (α := fun _ => Expr ζ 0 n) Fin.elim0 ((l.α j).subst σ)) C) ((l.r j).subst σ)) →
      -- the call is smaller: a kernel proof
      E[Γ] ⊢ pr : A → CvG E Γ G A
        (.app (.app ((l.r j).subst σ) ((l.arg i).subst σ')) ((l.arg j).subst σ)) →
      DcG E Γ G ⟨.wf l, i, N, prm, j, cur⟩ as

/-- **The system of the shipped eraser**: the oracle for proofs that the kernel computes, the oracle
for terms of an arity, and the oracles above. -/
noncomputable def genSys (E : Env ζ) (ρ : RParams) (N : Names ζ) (A : AllowG ζ) : Sys ζ (Lab ζ) where
  N := N
  pf := pfL2 E
  ty := canonTy E
  A := A
  Cv := CvG E
  Ab := AbG E
  Sim := SimE ρ
  Dc := DcG E

/-! ## Correctness of the conversion -/

section sem

variable {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M}

theorem CvG.typed {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {a b : Expr ζ 0 n}
    (h : CvG E Γ G a b) : Typed E Γ a ∧ Typed E Γ b := by
  induction h with
  | defeq h => exact ⟨⟨_, h.left⟩, ⟨_, h.symm.left⟩⟩
  | guard _ ha hb => exact ⟨ha, hb⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | lam _ hA hb hb' _ _ _ =>
    obtain ⟨_, hB⟩ := hb.regular
    exact ⟨⟨_, .lamDF hA hB hB hb hb⟩, ⟨_, .lamDF hA hB hB hb' hb'⟩⟩
  | subst Θ σ₁ σ₂ F B _ hF h₁ h₂ _ _ => exact ⟨⟨_, hF.substitution h₁⟩, ⟨_, hF.substitution h₂⟩⟩
  | proofs ha _ hb _ => exact ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
  | eqn _ _ _ _ _ ha hb _ => exact ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
  | app h₁ h₂ => exact ⟨h₁, h₂⟩
  | ind _ _ _ _ _ _ _ h₁ h₂ => exact ⟨h₁, h₂⟩
  | ctor _ _ _ _ _ _ _ _ _ _ h₁ h₂ => exact ⟨h₁, h₂⟩
  | recr _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ => exact ⟨h₁, h₂⟩

variable (hE : EnvWF E) (HS : HeadSound E M H ν0)
  (hEq : ∀ ηeq : Head ζ (.inductive Eq.sig), (E.get ηeq).block = Eq.block → EqValid H ηeq)
include hE HS

/-- The value of a proof. -/
theorem den_proof {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {a A : Expr ζ 0 n}
    (ha : E[Γ] ⊢ a : A) (hA : E[Γ] ⊢ A : .sort .zero) {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν0 Γ γ) : den E M H ν0 Γ a γ = none := by
  have h := (snd hE HS hΓ ha hγ).2
  rw [decode_of_typ hE HS hΓ hA hγ] at h
  exact ((ModelCore.mem_zero M.toModelCore).1 h).1

include hEq

/-- **The conversion keeps the value** where the guards hold. -/
theorem CvG.den_eq {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {G : Guards ζ n} {a b : Expr ζ 0 n}
    (h : CvG E Γ G a b) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) (hG : GuardsOK E H Γ G γ) :
    den E M H ν0 Γ a γ = den E M H ν0 Γ b γ := by
  induction h with
  | defeq h => exact (snd hE HS hΓ h hγ).1
  | guard h _ _ => exact hG _ h
  | symm _ ih => exact (ih hΓ hγ hG).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ hΓ hγ hG).trans (ih₂ hΓ hγ hG)
  | lam G₀ hA hb hb' h₀ _ ih =>
    -- functions of the model are extensional
    have hΓA := hΓ.snoc ⟨_, hA⟩
    obtain ⟨l', hB⟩ := hb.regular
    by_cases hl : l'.eval ν0 = 0
    · have pr : ∀ {c}, E[_] ⊢ c : .forallE _ _ → den E M H ν0 _ c γ = none := fun {c} hc => by
        have h := (snd hE HS hΓ hc hγ).2
        rw [decode_of_typ hE HS hΓ (.forallEDF hA hB hB) hγ, Level.eval_imax, hl, Nat.imax_zero_right] at h
        exact ((ModelCore.mem_zero M.toModelCore).1 h).1
      rw [pr (.lamDF hA hB hB hb hb), pr (.lamDF hA hB hB hb' hb')]
    · have key := fun x => ih hΓA (ctxVal_snoc hγ x) fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        obtain ⟨hq', ⟨_, h1⟩, ⟨_, h2⟩⟩ := h₀ q hq
        exact ((substFacts hE).wk hΓ ⟨_, hA⟩ h1 _ _).trans
          ((hG q hq').trans ((substFacts hE).wk hΓ ⟨_, hA⟩ h2 _ _).symm)
      choose g hg using body_mem hγ (fun γ hγ => snd hE HS hΓA hB hγ) (fun γ hγ => snd hE HS hΓA hb hγ)
      rw [den_lam_eq hE hΓA hb hB, den_lam_eq hE hΓA hb' hB, M.lam_eq _ hl _ g (fun x => (hg x).symm),
        M.lam_eq _ hl _ g (fun x => (key x).symm.trans (hg x).symm)]
  | subst Θ σ₁ σ₂ F B hΘ hF h₁ h₂ _ ih =>
    rw [den_subst hE hΘ hΓ h₁ hF, den_subst hE hΘ hΓ h₂ hF]
    exact congrArg _ (funext fun v => ih v hΓ hγ hG)
  | proofs ha hA hb hB => rw [den_proof hE HS hΓ ha hA hγ, den_proof hE HS hΓ hb hB hγ]
  | eqn ηeq he hp _ hα ha hb ih =>
    have hp' := (snd hE HS hΓ hp hγ).2
    rw [ih hΓ hγ hG] at hp'
    exact eq_of_mem (hEq ηeq he) (by have := (snd hE HS hΓ hα hγ).2; rwa [den_sort] at this)
      (snd hE HS hΓ ha hγ).2 (snd hE HS hΓ hb hγ).2 hp'
  | app _ _ _ _ ihf iha => rw [den_app, den_app, ihf hΓ hγ hG, iha hΓ hγ hG]
  | ind _ _ _ _ _ _ _ _ _ _ _ ihp ihi =>
    rw [den_ind, den_ind, funext fun p => ihp p hΓ hγ hG, funext fun i => ihi i hΓ hγ hG]
  | ctor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihp ihf ihr =>
    rw [den_ctor, den_ctor, funext fun p => ihp p hΓ hγ hG, funext fun f => ihf f hΓ hγ hG,
      funext fun f => ihr f hΓ hγ hG]
  | recr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihi ihm =>
    rw [den_recr, den_recr, funext fun i => ihi i hΓ hγ hG, ihm hΓ hγ hG]

/-- **Contradictory guards hold at no valuation.** -/
theorem AbG.not_ok {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {G : Guards ζ n} (h : AbG E Γ G)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) : ¬ GuardsOK E H Γ G γ := by
  intro hG
  obtain ⟨pr, A, F, q, hp, hc, hq⟩ := h
  have hp' := (snd hE HS hΓ hp hγ).2
  rw [hc.den_eq hE HS hEq hΓ hγ hG] at hp'
  obtain ⟨_, hT⟩ := hq.regular
  obtain ⟨hF, -⟩ := hT.forallE_inv
  have hΓ1 := hΓ.snoc hF
  have hγ1 := NaturalModel.Struct3.WfFix.ctxVal_mem hγ hp'
  have h1 := NaturalModel.Struct3.WfFix.app_var_last hΓ hF hq
  obtain ⟨_, hT1⟩ := h1.regular
  obtain ⟨hS, -⟩ := hT1.forallE_inv
  have h2 := NaturalModel.Struct3.WfFix.app_var_last hΓ1 hS h1
  have hm : M.Mem (M.tyVal ⟨0, M.propEquiv.symm ⟨False⟩⟩)
      (M.decode (den E M H ν0 (Γ.snoc F) (.sort .zero)
        (Fin.snoc (α := fun _ => M.Obj) γ (den E M H ν0 Γ pr γ)))) := by
    rw [den_sort]
    exact mem_sortVal_iff.2 ⟨_, rfl⟩
  have hγ2 := NaturalModel.Struct3.WfFix.ctxVal_mem hγ1 hm
  have h3 := (snd hE HS (hΓ1.snoc hS) h2 hγ2).2
  rw [den_var, Fin.snoc_last, M.decode_tyVal, ModelCore.mem_zero, M.prop_nonempty_iff,
    Equiv.apply_symm_apply] at h3
  exact h3.2

end sem

/-! ## The measures in the model -/

section measure

variable (E : Env ζ) {M : StructModel.{u}} (H : HeadSem ζ M)

/-- A list of values, read as a valuation. -/
def rdV (vs : List M.Obj) (k : Nat) : Fin k → M.Obj := fun j => vs.getD j.val none

/-- The parameters of the inductive type at a call. -/
noncomputable def StrLab.pV (l : StrLab ζ) (ps : List M.Obj) (a : Nat × List M.Obj) :
    Fin l.ι.nparams → M.Obj :=
  fun p => den E M H ν0 (l.Θ a.1) (l.par a.1 p) (rdV (ps ++ a.2) _)

/-- The indices and the element at a call. -/
noncomputable def StrLab.mV (l : StrLab ζ) (ps : List M.Obj) (a : Nat × List M.Obj) :
    IdxSet M l.ι × M.Obj :=
  (⟨l.so a.1, fun p => den E M H ν0 (l.Θ a.1) (l.ix a.1 p) (rdV (ps ++ a.2) _)⟩,
    den E M H ν0 (l.Θ a.1) (l.maj a.1) (rdV (ps ++ a.2) _))

/-- The type, the relation and the measure at a call. -/
noncomputable def WfLab.kV (l : WfLab ζ) (ps : List M.Obj) (a : Nat × List M.Obj) : M.Obj × M.Obj :=
  (den E M H ν0 (l.Θ a.1) (l.α a.1) (rdV (ps ++ a.2) _),
    den E M H ν0 (l.Θ a.1) (l.r a.1) (rdV (ps ++ a.2) _))

noncomputable def WfLab.mV (l : WfLab ζ) (ps : List M.Obj) (a : Nat × List M.Obj) : M.Obj :=
  den E M H ν0 (l.Θ a.1) (l.arg a.1) (rdV (ps ++ a.2) _)

/-- **The measure of a label.** -/
def genR : Measure M (Lab ζ)
  | .str l, ps, a, b => l.pV E H ps a = l.pV E H ps b ∧
      WellFounded (Child E H l.η (fun i => (l.ls i).eval ν0) (l.pV E H ps b)) ∧
      Relation.TransGen (Child E H l.η (fun i => (l.ls i).eval ν0) (l.pV E H ps b))
        (l.mV E H ps a) (l.mV E H ps b)
  | .wf l, ps, a, b => l.kV E H ps a = l.kV E H ps b ∧
      WellFounded (relOf (l.kV E H ps b).1 (l.kV E H ps b).2) ∧
      relOf (l.kV E H ps b).1 (l.kV E H ps b).2 (l.mV E H ps a) (l.mV E H ps b)

/-- A relation that keeps a key and decreases in a relation that is well founded at the key. -/
theorem wf_keyed {α K β : Type*} (k : α → K) (m : α → β) (Q : K → β → β → Prop) :
    WellFounded fun a b => k a = k b ∧ WellFounded (Q (k b)) ∧ Q (k b) (m a) (m b) := by
  refine ⟨fun a => ⟨_, ?_⟩⟩
  rintro b ⟨hk, hw, -⟩
  have : ∀ x : β, ∀ c, k c = k a → m c = x →
      Acc (fun a b => k a = k b ∧ WellFounded (Q (k b)) ∧ Q (k b) (m a) (m b)) c := by
    intro x
    induction x using hw.induction with
    | _ x ih =>
      rintro c hc rfl
      refine ⟨_, fun d hd => ih (m d) ?_ d (hd.1.trans hc) rfl⟩
      rw [← hc]; exact hd.2.2
  exact this _ b hk rfl

/-- **Every label has a well-founded measure**, in every model. -/
theorem genR_wf (l : Lab ζ) (ps : List M.Obj) : WellFounded (genR E H l ps) := by
  cases l with
  | str l =>
    refine Subrelation.wf (r := fun a b => l.pV E H ps a = l.pV E H ps b ∧
      WellFounded (Relation.TransGen (Child E H l.η (fun i => (l.ls i).eval ν0) (l.pV E H ps b))) ∧
      Relation.TransGen (Child E H l.η (fun i => (l.ls i).eval ν0) (l.pV E H ps b))
        (l.mV E H ps a) (l.mV E H ps b)) ?_ (wf_keyed (l.pV E H ps) (l.mV E H ps) fun pv =>
          Relation.TransGen (Child E H l.η (fun i => (l.ls i).eval ν0) pv))
    exact fun {a b} h => ⟨h.1, h.2.1.transGen, h.2.2⟩
  | wf l => exact wf_keyed (l.kV E H ps) (l.mV E H ps) fun k => relOf k.1 k.2

end measure

/-! ## Correctness of the measures -/

section dc

variable {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} (hE : EnvWF E) (HS : HeadSound E M H ν0)
  (hEq : ∀ ηeq : Head ζ (.inductive Eq.sig), (E.get ηeq).block = Eq.block → EqValid H ηeq)

/-- A list of terms that is a substitution, read in the model. -/
theorem rdV_eq {n k : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {σ : Subst ζ 0 k n}
    {ps as : List (Expr ζ 0 n)} (h : List.ofFn σ = ps ++ as) :
    rdV ((ps.map fun p => den E M H ν0 Γ p γ) ++ as.map fun p => den E M H ν0 Γ p γ) k =
      fun v => den E M H ν0 Γ (σ v) γ := by
  rw [← List.map_append, ← h]
  funext v
  simp [rdV, List.getD_eq_getElem?_getD]

theorem Γ3_ok {u v : Level 0} {W : Expr ζ 0 3} {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : indTy u v W) :
    E[Γ3 u v] ⊢ ok := by
  obtain ⟨_, hT⟩ := ht.regular
  have hΓ0 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  obtain ⟨⟨_, t0⟩, ⟨_, p0⟩⟩ := hT.forallE_inv
  have hΓ1 := hΓ0.snoc ⟨_, t0⟩
  obtain ⟨⟨_, t1⟩, ⟨_, p1⟩⟩ := p0.forallE_inv
  have hΓ2 := hΓ1.snoc ⟨_, t1⟩
  obtain ⟨⟨_, t2⟩, ⟨_, p2⟩⟩ := p1.forallE_inv
  exact hΓ2.snoc ⟨_, t2⟩

include hE HS

/-- A typed substitution gives a valuation. -/
theorem ctxVal_of_subst {n m : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {Θ : Ctx ζ 0 0 m}
    (hΘ : E[Θ] ⊢ ok) {σ : Subst ζ 0 m n} (hσ : SubstWF E Θ Γ σ) {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν0 Γ γ) : CtxVal E M H ν0 Θ fun v => den E M H ν0 Γ (σ v) γ :=
  ctxVal_subst hE hΓ γ σ hΘ hσ fun v => (snd hE HS hΓ (hσ v) hγ).2

include hEq

/-- **A structurally smaller term has a smaller value.** -/
theorem SubT.sound {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {G : Guards ζ n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) (hG : GuardsOK E H Γ G γ) {x y : IxTm ζ ι n}
    (h : SubT E Γ G η ls ps x y) :
    Relation.TransGen (Child E H η (fun i => (ls i).eval ν0) fun p => den E M H ν0 Γ (ps p) γ)
      (⟨x.1.1, fun i => den E M H ν0 Γ (x.1.2 i) γ⟩, den E M H ν0 Γ x.2 γ)
      (⟨y.1.1, fun i => den E M H ν0 Γ (y.1.2 i) γ⟩, den E M H ν0 Γ y.2 γ) := by
  have hB := (hE.entryWF η).block
  induction h with
  | @step y c fds recFds f ts T l hty hT hl hmaj hσ₀ hσ hix =>
    have hpar : E[(E.get η).block.params] ⊢ ok := by
      simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
    have hord : E[(E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele] ⊢ ok :=
      TeleWF.appendCtxWF ((hB.ctors y.1.1 c).ordinaryTeleAux _ _) hpar
    have hrec : E[(E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele ++
        (((E.get η).block.ctors y.1.1 c).recursive f).tele] ⊢ ok :=
      SK.Block.fieldTele_ok hB y.1.1 c f
    have hval₀ : (fun v => den E M H ν0 Γ ((Fin.append ps fds : Subst ζ 0 _ n) v) γ) =
        Fin.append (fun p => den E M H ν0 Γ (ps p) γ) fun f => den E M H ν0 Γ (fds f) γ := by
      funext v
      cases v using Fin.addCases with
      | left v => simp only [Fin.append_left]
      | right v => simp only [Fin.append_right]
    have hval : (fun v => den E M H ν0 Γ ((Fin.append (Fin.append ps fds) ts : Subst ζ 0 _ n) v) γ) =
        Fin.append (Fin.append (fun p => den E M H ν0 Γ (ps p) γ) fun f => den E M H ν0 Γ (fds f) γ)
          fun a => den E M H ν0 Γ (ts a) γ := by
      funext v
      cases v using Fin.addCases with
      | left v =>
        cases v using Fin.addCases with
        | left v => simp only [Fin.append_left]
        | right v => simp only [Fin.append_left, Fin.append_right]
      | right v => simp only [Fin.append_right]
    have hCV := ctxVal_of_subst (H := H) hE HS hΓ (CtxWF.instLevel ls hrec) hσ hγ
    rw [hval] at hCV
    refine .single ⟨c, fun f => den E M H ν0 Γ (fds f) γ, fun f => den E M H ν0 Γ (recFds f) γ, f,
      fun a => den E M H ν0 Γ (ts a) γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hmaj.den_eq hE HS hEq hΓ hγ hG, den_ctor]
    · dsimp only
      rw [hmaj.den_eq hE HS hEq hΓ hγ hG]
      intro h0
      have hm := (snd hE HS hΓ hty hγ).2
      rw [h0, decode_of_typ hE HS hΓ hT hγ] at hm
      obtain ⟨z, hz⟩ := hm
      rw [M.enc_ne_zero hl] at hz
      cases hz
    · funext i
      dsimp only
      rw [(hix i).den_eq hE HS hEq hΓ hγ hG]
      unfold Ctor.targetIndex Block.tgt
      rw [den_subst hE (CtxWF.instLevel ls hord) hΓ hσ₀
        (((hB.ctors y.1.1 c).targetIndices i).instLevel ls),
        den_instLevel M H ls ν0 hE hord ((hB.ctors y.1.1 c).targetIndices i), hval₀]
      rfl
    · exact (ctxVal_instLevel hE ls ν0 hrec _).1 hCV
    · dsimp only
      unfold Block.srcIdx
      congr 1
      funext i
      have ht := (((hB.ctors y.1.1 c).recursive f).indices) i
      rw [den_subst hE (CtxWF.instLevel ls hrec) hΓ hσ (ht.instLevel ls),
        den_instLevel M H ls ν0 hE hrec ht, hval]
      rfl
    · dsimp only
      rw [den_apps]
  | conv his ht _ ih =>
    dsimp only at ih ⊢
    rw [ht.den_eq hE HS hEq hΓ hγ hG,
      show (fun i => den E M H ν0 Γ _ γ) = _ from funext fun i => (his i).den_eq hE HS hEq hΓ hγ hG]
    exact ih
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **A smaller call is smaller in the measure.** -/
theorem DcG.sound
    (hC : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (us : Fin ι.nlevels → Nat)
      (pv : Fin ι.nparams → M.Obj), WellFounded (Child E H η us pv))
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {G : Guards ζ n} {μ : Mark ζ (Lab ζ) n}
    {as : List (Expr ζ 0 n)} (h : DcG E Γ G μ as) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ)
    (hG : GuardsOK E H Γ G γ) :
    genR E H μ.lab (μ.prm.map fun p => den E M H ν0 Γ p γ)
      (μ.mem, as.map fun p => den E M H ν0 Γ p γ)
      (μ.curMem, μ.cur.map fun p => den E M H ν0 Γ p γ) := by
  cases h with
  | str l i j N prm cur as σ' σ h' h hΘ' hΘ hσ' hσ tp' ti' tm' tp ti tm hpar hsub =>
    have key := hsub.sound hE HS hEq hΓ hγ hG
    have epar : l.pV E H (prm.map fun p => den E M H ν0 Γ p γ)
        (j, cur.map fun p => den E M H ν0 Γ p γ) =
        fun p => den E M H ν0 Γ ((l.par j p).subst σ) γ := by
      funext p
      unfold StrLab.pV
      rw [rdV_eq h, den_subst hE hΘ hΓ hσ (tp p).choose_spec]
    have epar' : l.pV E H (prm.map fun p => den E M H ν0 Γ p γ)
        (i, as.map fun p => den E M H ν0 Γ p γ) =
        fun p => den E M H ν0 Γ ((l.par i p).subst σ') γ := by
      funext p
      unfold StrLab.pV
      rw [rdV_eq h', den_subst hE hΘ' hΓ hσ' (tp' p).choose_spec]
    have em : l.mV E H (prm.map fun p => den E M H ν0 Γ p γ)
        (j, cur.map fun p => den E M H ν0 Γ p γ) =
        (⟨l.so j, fun p => den E M H ν0 Γ ((l.ix j p).subst σ) γ⟩,
          den E M H ν0 Γ ((l.maj j).subst σ) γ) := by
      unfold StrLab.mV
      dsimp only
      rw [rdV_eq h, den_subst hE hΘ hΓ hσ tm.choose_spec]
      simp only [fun p => den_subst (H := H) (ν := ν0) hE hΘ hΓ hσ (ti p).choose_spec γ]
    have em' : l.mV E H (prm.map fun p => den E M H ν0 Γ p γ)
        (i, as.map fun p => den E M H ν0 Γ p γ) =
        (⟨l.so i, fun p => den E M H ν0 Γ ((l.ix i p).subst σ') γ⟩,
          den E M H ν0 Γ ((l.maj i).subst σ') γ) := by
      unfold StrLab.mV
      dsimp only
      rw [rdV_eq h', den_subst hE hΘ' hΓ hσ' tm'.choose_spec]
      simp only [fun p => den_subst (H := H) (ν := ν0) hE hΘ' hΓ hσ' (ti' p).choose_spec γ]
    refine ⟨?_, hC _ _ _, ?_⟩
    · dsimp only
      rw [epar, epar']
      exact funext fun p => (hpar p).den_eq hE HS hEq hΓ hγ hG
    · dsimp only
      rw [epar, em, em']
      exact key
  | wf l i j N prm cur as σ' σ u v W t C h₀ pr A h' h hΘ' hΘ hσ' hσ tr' tr tα' tα ta' ta eα er ht hW
      hτ hh hpr eA =>
    have vα := den_subst (H := H) (ν := ν0) hE hΘ hΓ hσ tα.choose_spec γ
    have vα' := den_subst (H := H) (ν := ν0) hE hΘ' hΓ hσ' tα'.choose_spec γ
    have vr := den_subst (H := H) (ν := ν0) hE hΘ hΓ hσ tr.choose_spec γ
    have vr' := den_subst (H := H) (ν := ν0) hE hΘ' hΓ hσ' tr'.choose_spec γ
    have va := den_subst (H := H) (ν := ν0) hE hΘ hΓ hσ ta γ
    have va' := den_subst (H := H) (ν := ν0) hE hΘ' hΓ hσ' ta' γ
    have qα := eα.den_eq hE HS hEq hΓ hγ hG
    have qr := er.den_eq hE HS hEq hΓ hγ hG
    have k : l.kV E H (prm.map fun p => den E M H ν0 Γ p γ) (j, cur.map fun p => den E M H ν0 Γ p γ) =
        (den E M H ν0 Γ ((l.α j).subst σ) γ, den E M H ν0 Γ ((l.r j).subst σ) γ) := by
      unfold WfLab.kV; dsimp only; rw [rdV_eq h, vα, vr]
    have k' : l.kV E H (prm.map fun p => den E M H ν0 Γ p γ) (i, as.map fun p => den E M H ν0 Γ p γ) =
        (den E M H ν0 Γ ((l.α j).subst σ) γ, den E M H ν0 Γ ((l.r j).subst σ) γ) := by
      unfold WfLab.kV; dsimp only; rw [rdV_eq h', ← vα', ← vr', qα, qr]
    have m : l.mV E H (prm.map fun p => den E M H ν0 Γ p γ) (j, cur.map fun p => den E M H ν0 Γ p γ) =
        den E M H ν0 Γ ((l.arg j).subst σ) γ := by
      unfold WfLab.mV; dsimp only; rw [rdV_eq h, va]
    have m' : l.mV E H (prm.map fun p => den E M H ν0 Γ p γ) (i, as.map fun p => den E M H ν0 Γ p γ) =
        den E M H ν0 Γ ((l.arg i).subst σ') γ := by
      unfold WfLab.mV; dsimp only; rw [rdV_eq h', va']
    unfold genR
    dsimp only
    rw [k, k', m, m']
    have hΓ3 : E[Γ3 u v] ⊢ ok := Γ3_ok ht
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · have hv := ctxVal_of_subst (H := H) hE HS hΓ hΓ3 hτ hγ
      have hm := (snd hE HS hΓ hh hγ).2
      rw [den_subst hE hΓ3 hΓ hτ hW.choose_spec] at hm
      exact wfSem_of_term hE HS ht _ _ hv hm
    · have := (snd hE HS hΓ (ta'.substitution hσ') hγ).2
      rwa [qα] at this
    · exact (snd hE HS hΓ (ta.substitution hσ) hγ).2
    · have := (snd hE HS hΓ hpr hγ).2
      rw [eA.den_eq hE HS hEq hΓ hγ hG, den_app, den_app] at this
      exact ⟨_, this⟩

end dc

/-! ## The system is correct -/

theorem sysOK_gen {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} (hE : EnvWF E)
    (HS : HeadSound E M H ν0)
    (hEq : ∀ ηeq : Head ζ (.inductive Eq.sig), (E.get ηeq).block = Eq.block → EqValid H ηeq)
    (hC : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (us : Fin ι.nlevels → Nat)
      (pv : Fin ι.nparams → M.Obj), WellFounded (Child E H η us pv)) (N : Names ζ) (A : AllowG ζ) :
    SysOK E H ρ (genR E H) (genSys E ρ N A) where
  pf := pfL2_ok hE
  ty := canonTy_ok hE HS
  cv hΓ h _ := ⟨h.typed.2, fun _ hγ hG => h.den_eq hE HS hEq hΓ hγ hG⟩
  ab hΓ h _ hγ := h.not_ok hE HS hEq hΓ hγ
  sim h := h
  wf := genR_wf E H
  dc hΓ h _ hγ hG := h.sound hE HS hEq hC hΓ hγ hG

end NaturalModel.E4.Gen
