module

public import MetaleanExt.StructSemantics.Model
public import Metalean.Typing.Defs
public import Metalean.Typing.TypeEq
public import MetaleanExt.StructSemantics.Rank
public import MetaleanExt.StructSemantics.Compat
public import Metalean.Injectivity.Inversion

/-!
# The interpretation of raw terms in a structural set model

`den E M H ν Γ e γ` is the value of the raw term `e` in the context `Γ`, at the valuation `γ` of the
variables and the valuation `ν` of the level parameters. It is a total function on `Expr ζ ℓ n`.

* The level of the body of `λ` (`bodyLevel`) and of `Π` (`tyLevel`) is read off a typing witness in
  the extended context. By the domain model's metatheory (`Defeq.uniqTy`, `TypeEq.sort_uniq`,
  `TypeEq.sort_inj`) it is unique in a well-formed context (`tyLevel_eq`, `bodyLevel_eq`).
* Every proof has the value `none`.
* Application is `ModelCore.app`, functional through the injective `Π`-codes
  (`StructModel.R_functional`).
* `letE t v e'` has the value of `e'.inst v`; the recursion is well founded by `Expr.measure`.
* A term with a head has the value that the head semantics `H` gives to the values of its
  arguments.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

/-! ## Levels from typing witnesses -/

open Classical in
/-- The sort level of a type, read off a typing witness. -/
noncomputable def tyLevel {n : Nat} (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Level ℓ :=
  if h : ∃ l, E[Γ] ⊢ t : .sort l then h.choose else .zero

open Classical in
/-- The sort level of the type of a term, read off a typing witness. -/
noncomputable def bodyLevel {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) : Level ℓ :=
  if h : ∃ l t, E[Γ] ⊢ e : t ∧ E[Γ] ⊢ t : .sort l then h.choose else .zero

variable {E}

theorem level_uniq (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {t : Expr ζ ℓ n} {l₁ l₂ : Level ℓ} (h₁ : E[Γ] ⊢ t : .sort l₁) (h₂ : E[Γ] ⊢ t : .sort l₂) :
    l₁ = l₂ :=
  TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ h₁ h₂)

theorem tyLevel_eq (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {t : Expr ζ ℓ n} {l : Level ℓ} (h : E[Γ] ⊢ t : .sort l) : tyLevel E Γ t = l := by
  have he : ∃ l, E[Γ] ⊢ t : .sort l := ⟨l, h⟩
  rw [tyLevel, dif_pos he]
  exact level_uniq hE hΓ he.choose_spec h

theorem bodyLevel_eq (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {e t : Expr ζ ℓ n} {l : Level ℓ} (he : E[Γ] ⊢ e : t) (ht : E[Γ] ⊢ t : .sort l) :
    bodyLevel E Γ e = l := by
  have hx : ∃ l t, E[Γ] ⊢ e : t ∧ E[Γ] ⊢ t : .sort l := ⟨l, t, he, ht⟩
  rw [bodyLevel, dif_pos hx]
  obtain ⟨t₀, he₀, ht₀⟩ := hx.choose_spec
  obtain ⟨l', h'⟩ := TypeEq.sort_uniq hE hΓ (Defeq.uniqTy hE hΓ he₀ he)
  exact (level_uniq hE hΓ h'.left ht₀).symm.trans (level_uniq hE hΓ h'.right ht)

/-! ## The interpretation -/

/-- The values of the heads of a signature, as functions of the values of their arguments and of
the values of their level arguments. A model of an environment (`EnvModel`) chooses them. -/
structure HeadSem (ζ : Sigs) (M : StructModel.{w}) : Type w where
  const : {kind : ConstKind} → {nl : Nat} → Head ζ (.const kind nl) → (Fin nl → Nat) → M.Obj
  ind : {ι : IndSig} → Head ζ (.inductive ι) → (s : Fin ι.nsorts) → (Fin ι.nlevels → Nat) →
    (Fin ι.nparams → M.Obj) → (Fin (ι.nindices s) → M.Obj) → M.Obj
  ctor : {ι : IndSig} → Head ζ (.inductive ι) → (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) →
    (Fin ι.nlevels → Nat) → (Fin ι.nparams → M.Obj) → (Fin (ι.ctors s c).nfields → M.Obj) →
    (Fin (ι.ctors s c).nrecFields → M.Obj) → M.Obj
  recr : {ι : IndSig} → Head ζ (.inductive ι) → (s : Fin ι.nsorts) → (Fin ι.nlevels → Nat) →
    Nat → (Fin ι.nparams → M.Obj) → (Fin ι.nsorts → M.Obj) →
    ((s : Fin ι.nsorts) → Fin (ι.nctors s) → M.Obj) → (Fin (ι.nindices s) → M.Obj) → M.Obj →
    M.Obj
  quot : Head ζ .quot → Nat → M.Obj → M.Obj → M.Obj
  quotMk : Head ζ .quot → Nat → M.Obj → M.Obj → M.Obj → M.Obj
  quotLift : Head ζ .quot → Nat → Nat → M.Obj → M.Obj → M.Obj → M.Obj → M.Obj → M.Obj → M.Obj
  quotInd : Head ζ .quot → Nat → M.Obj → M.Obj → M.Obj → M.Obj → M.Obj → M.Obj

/-- The head semantics of a signature in which every head has the value `none`. -/
def HeadSem.trivial (ζ : Sigs) (M : StructModel.{w}) : HeadSem ζ M where
  const _ _ := none
  ind _ _ _ _ _ := none
  ctor _ _ _ _ _ _ _ := none
  recr _ _ _ _ _ _ _ _ _ := none
  quot _ _ _ _ := none
  quotMk _ _ _ _ _ := none
  quotLift _ _ _ _ _ _ _ _ _ := none
  quotInd _ _ _ _ _ _ _ := none

section Measure

variable {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)

theorem measure_ind_index (is : Fin (ι.nindices s) → Expr ζ ℓ n) (i : Fin (ι.nindices s)) :
    Prod.Lex (· < ·) (· < ·) (is i).measure (Expr.ind η s ls ps is).measure :=
  Expr.measure_lt_of_mem is i (le_max_of_le_right (le_max_right _ _))
    (by simp only [Expr.size, Expr.sizeWith]; omega)

variable (c : Fin (ι.nctors s)) (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
  (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n)

theorem measure_ctor_param (i : Fin ι.nparams) :
    Prod.Lex (· < ·) (· < ·) (ps i).measure (Expr.ctor η s c ls ps fds recFds).measure :=
  Expr.measure_lt_of_mem ps i (le_max_of_le_right (le_max_left _ _))
    (by simp only [Expr.size, Expr.sizeWith]; omega)

theorem measure_ctor_field (i : Fin (ι.ctors s c).nfields) :
    Prod.Lex (· < ·) (· < ·) (fds i).measure (Expr.ctor η s c ls ps fds recFds).measure := by
  simpa using Expr.measure_ctorField η s c ls ps fds recFds (Fin.castAdd _ i)

theorem measure_ctor_recField (i : Fin (ι.ctors s c).nrecFields) :
    Prod.Lex (· < ·) (· < ·) (recFds i).measure (Expr.ctor η s c ls ps fds recFds).measure := by
  simpa using Expr.measure_ctorField η s c ls ps fds recFds (Fin.natAdd _ i)

end Measure

variable (E) (M : StructModel.{w}) (H : HeadSem ζ M) (ν : Param ℓ → Nat)

/-- The value of the sort `Sort l`. -/
def sortVal (l : Level ℓ) : M.Obj := M.tyVal ⟨l.eval ν + 1, M.univ (l.eval ν)⟩

/-- The value of a raw term. -/
noncomputable def den : {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → (Fin n → M.Obj) → M.Obj
  | _, _, .var v, γ => γ v
  | _, _, .sort l, _ => sortVal M ν l
  | _, Γ, .app f a, γ => M.app (den Γ f γ) (den Γ a γ)
  | _, Γ, .lam t e', γ =>
      M.lam (M.decode (den Γ t γ)) ((bodyLevel E (Γ.snoc t) e').eval ν)
        fun x => den (Γ.snoc t) e' (Fin.snoc (α := fun _ => M.Obj) γ x)
  | _, Γ, .forallE t t', γ =>
      M.tyVal (M.piTy (M.decode (den Γ t γ)) ((tyLevel E (Γ.snoc t) t').eval ν) fun x =>
        M.decodeAt _ (den (Γ.snoc t) t'
          (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (den Γ t γ)) x))))
  | _, Γ, .letE _ v e', γ => den Γ (e'.inst v) γ
  | _, _, .const η ls, _ => H.const η fun i => (ls i).eval ν
  | _, Γ, .ind η s ls ps is, γ =>
      H.ind η s (fun i => (ls i).eval ν) (fun p => den Γ (ps p) γ) (fun i => den Γ (is i) γ)
  | _, Γ, .ctor η s c ls ps fds recFds, γ =>
      H.ctor η s c (fun i => (ls i).eval ν) (fun p => den Γ (ps p) γ) (fun f => den Γ (fds f) γ)
        (fun f => den Γ (recFds f) γ)
  | _, Γ, .recr η s ls l ps ms mins is maj, γ =>
      H.recr η s (fun i => (ls i).eval ν) (l.eval ν) (fun p => den Γ (ps p) γ)
        (fun t => den Γ (ms t) γ) (fun t c => den Γ (mins t c) γ) (fun i => den Γ (is i) γ)
        (den Γ maj γ)
  | _, Γ, .quot η l α r, γ => H.quot η (l.eval ν) (den Γ α γ) (den Γ r γ)
  | _, Γ, .quotMk η l α r a, γ => H.quotMk η (l.eval ν) (den Γ α γ) (den Γ r γ) (den Γ a γ)
  | _, Γ, .quotLift η l₁ l₂ α r β f h a, γ =>
      H.quotLift η (l₁.eval ν) (l₂.eval ν) (den Γ α γ) (den Γ r γ) (den Γ β γ) (den Γ f γ)
        (den Γ h γ) (den Γ a γ)
  | _, Γ, .quotInd η l α r β f a, γ =>
      H.quotInd η (l.eval ν) (den Γ α γ) (den Γ r γ) (den Γ β γ) (den Γ f γ) (den Γ a γ)
termination_by _ _ e => e.measure
decreasing_by
  all_goals first
    | exact Expr.measure_inst ..
    | exact Expr.measure_ind_param ..
    | exact measure_ind_index ..
    | exact measure_ctor_param ..
    | exact measure_ctor_field ..
    | exact measure_ctor_recField ..
    | exact Expr.measure_recr_param ..
    | exact Expr.measure_recr_motive ..
    | exact Expr.measure_recr_case ..
    | exact Expr.measure_recr_index ..
    | exact Expr.measure_recr_major ..
    | exact Expr.measure_lt (by simp [Expr.headRank]) (by simp [Expr.size, Expr.sizeWith, Var]; omega)

variable {E M H ν} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → M.Obj}

@[simp] theorem den_var (v : Var n) : den E M H ν Γ (.var v) γ = γ v := by rw [den]

@[simp] theorem den_sort (l : Level ℓ) : den E M H ν Γ (.sort l) γ = sortVal M ν l := by rw [den]

@[simp] theorem den_app (f a : Expr ζ ℓ n) :
    den E M H ν Γ (.app f a) γ = M.app (den E M H ν Γ f γ) (den E M H ν Γ a γ) := by rw [den]

@[simp] theorem den_lam (t : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    den E M H ν Γ (.lam t e') γ =
      M.lam (M.decode (den E M H ν Γ t γ)) ((bodyLevel E (Γ.snoc t) e').eval ν)
        fun x => den E M H ν (Γ.snoc t) e' (Fin.snoc (α := fun _ => M.Obj) γ x) := by rw [den]

@[simp] theorem den_forallE (t : Expr ζ ℓ n) (t' : Expr ζ ℓ (n + 1)) :
    den E M H ν Γ (.forallE t t') γ =
      M.tyVal (M.piTy (M.decode (den E M H ν Γ t γ)) ((tyLevel E (Γ.snoc t) t').eval ν) fun x =>
        M.decodeAt _ (den E M H ν (Γ.snoc t) t'
          (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (den E M H ν Γ t γ)) x)))) := by
  rw [den]

@[simp] theorem den_letE (t v : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    den E M H ν Γ (.letE t v e') γ = den E M H ν Γ (e'.inst v) γ := by rw [den]

@[simp] theorem den_const {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl))
    (ls : Fin nl → Level ℓ) : den E M H ν Γ (.const η ls) γ = H.const η fun i => (ls i).eval ν := by
  rw [den]

@[simp] theorem den_ind {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) :
    den E M H ν Γ (.ind η s ls ps is) γ =
      H.ind η s (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ)
        (fun i => den E M H ν Γ (is i) γ) := by
  rw [den]

@[simp] theorem den_ctor {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
    den E M H ν Γ (.ctor η s c ls ps fds recFds) γ =
      H.ctor η s c (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ)
        (fun f => den E M H ν Γ (fds f) γ) (fun f => den E M H ν Γ (recFds f) γ) := by
  rw [den]

@[simp] theorem den_recr {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    den E M H ν Γ (.recr η s ls l ps ms mins is maj) γ =
      H.recr η s (fun i => (ls i).eval ν) (l.eval ν) (fun p => den E M H ν Γ (ps p) γ)
        (fun t => den E M H ν Γ (ms t) γ) (fun t c => den E M H ν Γ (mins t c) γ)
        (fun i => den E M H ν Γ (is i) γ) (den E M H ν Γ maj γ) := by
  rw [den]

@[simp] theorem den_quot (η : Head ζ .quot) (l : Level ℓ) (α r : Expr ζ ℓ n) :
    den E M H ν Γ (.quot η l α r) γ = H.quot η (l.eval ν) (den E M H ν Γ α γ) (den E M H ν Γ r γ) := by
  rw [den]

@[simp] theorem den_quotMk (η : Head ζ .quot) (l : Level ℓ) (α r a : Expr ζ ℓ n) :
    den E M H ν Γ (.quotMk η l α r a) γ =
      H.quotMk η (l.eval ν) (den E M H ν Γ α γ) (den E M H ν Γ r γ) (den E M H ν Γ a γ) := by
  rw [den]

@[simp] theorem den_quotLift (η : Head ζ .quot) (l₁ l₂ : Level ℓ) (α r β f h a : Expr ζ ℓ n) :
    den E M H ν Γ (.quotLift η l₁ l₂ α r β f h a) γ =
      H.quotLift η (l₁.eval ν) (l₂.eval ν) (den E M H ν Γ α γ) (den E M H ν Γ r γ)
        (den E M H ν Γ β γ) (den E M H ν Γ f γ) (den E M H ν Γ h γ) (den E M H ν Γ a γ) := by
  rw [den]

@[simp] theorem den_quotInd (η : Head ζ .quot) (l : Level ℓ) (α r β f a : Expr ζ ℓ n) :
    den E M H ν Γ (.quotInd η l α r β f a) γ =
      H.quotInd η (l.eval ν) (den E M H ν Γ α γ) (den E M H ν Γ r γ) (den E M H ν Γ β γ)
        (den E M H ν Γ f γ) (den E M H ν Γ a γ) := by
  rw [den]

variable (E M H ν)

/-- Valuations of a context: each variable is a member of the value of its type. -/
def CtxVal : {n : Nat} → Ctx ζ ℓ 0 n → (Fin n → M.Obj) → Prop
  | _, .nil, _ => True
  | _, .snoc Γ t, γ =>
      CtxVal Γ (Fin.init γ) ∧ M.Mem (γ (Fin.last _)) (M.decode (den E M H ν Γ t (Fin.init γ)))

end Metalean.StructSemantics
