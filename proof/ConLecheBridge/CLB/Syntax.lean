import CLB.Rel
import MetaleanExt.Compat.OldSet.SetSemantics.Soundness

open Metalean.OldSet

/-!
# The displayed model on Metalean's syntax

The relation of the bridge, by recursion on Metalean's (closed-level, `ℓ = 0`) terms.

* `CAtoms V ζ`: con-leche's values of Metalean's atoms (constants, inductive formers,
  constructors, recursors, quotient formers), one field per atom kind, as Metalean's own
  `Atom ζ ℓ → ZFSet` does for its model. Of a con-leche `model : Name → List Nat → V` they are the
  values of the constants the translation names (`Statement.lean`).
* `cden A e γ`: con-leche's reading of the Metalean term `e`, with `piV`/`lamV` for the binders,
  `univ` for the sorts and `SetTheory.app` for application: the same clauses as con-leche's
  `Expr.eval`, on Metalean's syntax.
* `Slot V`: a variable of the displayed model: its Metalean value, its con-leche value, and its
  relation (read when the variable is a type).
* `rel ε A D t δ`: the relation of the type `t` in the displayed environment `δ`. Sorts relate
  their members (the universe relation `univRel`, which relates codes; a code's decoding is the
  relation of the code's own term, `rel e δ`, or a variable's slot); a Π relates functions that
  send related arguments to related values, for every slot of the bound variable that is a
  correspondence when the domain is a universe (`SlotOK`); an inductive type is related by its
  displayed atom `D.ind`, which receives its parameters and indices as slots. Every other former
  is related by no pair: the formers outside the pilot. Each clause carries membership on both
  sides.
* `rel_subst`: the relation of a substituted type is the relation at the substituted environment,
  the displayed model's substitution law.
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type v} [ConLeche.SetTheory V] {ζ : Sigs}

/-- The closed level assignment (the pilot has no universe parameter). -/
abbrev ν₀ : Param 0 → Nat := ![]

/-- The value of a closed level. -/
abbrev lev (l : Level 0) : Nat := l.eval ν₀

/-- **con-leche's values of Metalean's atoms**, given the values of their arguments. -/
structure CAtoms (V : Type v) (ζ : Sigs) where
  const : ∀ {kind : ConstKind} {nlevels : Nat}, Head ζ (.const kind nlevels) →
    (Fin nlevels → Nat) → V
  ind : ∀ {ι : IndSig}, Head ζ (.inductive ι) → (s : Fin ι.nsorts) → (Fin ι.nlevels → Nat) →
    (Fin ι.nparams → V) → (Fin (ι.nindices s) → V) → V
  ctor : ∀ {ι : IndSig}, Head ζ (.inductive ι) → (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) →
    (Fin ι.nlevels → Nat) → (Fin ι.nparams → V) → (Fin (ι.ctors s c).nfields → V) →
    (Fin (ι.ctors s c).nrecFields → V) → V
  recr : ∀ {ι : IndSig}, Head ζ (.inductive ι) → (s : Fin ι.nsorts) → (Fin ι.nlevels → Nat) →
    Nat → (Fin ι.nparams → V) → (Fin ι.nsorts → V) → ((t : Fin ι.nsorts) → Fin (ι.nctors t) → V) →
    (Fin (ι.nindices s) → V) → V → V
  quot : Head ζ .quot → Nat → V → V → V
  quotMk : Head ζ .quot → Nat → V → V → V → V
  quotLift : Head ζ .quot → Nat → Nat → V → V → V → V → V → V → V
  quotInd : Head ζ .quot → Nat → V → V → V → V → V → V

/-- **con-leche's reading of a Metalean term**: the clauses of `ConLeche.Expr.eval` on
Metalean's syntax (Metalean's variables are de Bruijn levels, `γ` assigns them their values). -/
noncomputable def cden (A : CAtoms V ζ) {n : Nat} (γ : Fin n → V) : Expr ζ 0 n → V
  | .var v => γ v
  | .sort l => univ (lev l)
  | .const η ls => A.const η fun i => lev (ls i)
  | .ind η s ls ps is => A.ind η s (fun i => lev (ls i)) (fun i => cden A γ (ps i))
      fun i => cden A γ (is i)
  | .ctor η s c ls ps fds recFds => A.ctor η s c (fun i => lev (ls i))
      (fun i => cden A γ (ps i)) (fun i => cden A γ (fds i)) fun i => cden A γ (recFds i)
  | .recr η s ls l ps ms mins is maj => A.recr η s (fun i => lev (ls i)) (lev l)
      (fun i => cden A γ (ps i)) (fun t => cden A γ (ms t)) (fun t c => cden A γ (mins t c))
      (fun i => cden A γ (is i)) (cden A γ maj)
  | .quot η l α r => A.quot η (lev l) (cden A γ α) (cden A γ r)
  | .quotMk η l α r a => A.quotMk η (lev l) (cden A γ α) (cden A γ r) (cden A γ a)
  | .quotLift η l₁ l₂ α r β f h a => A.quotLift η (lev l₁) (lev l₂) (cden A γ α) (cden A γ r)
      (cden A γ β) (cden A γ f) (cden A γ h) (cden A γ a)
  | .quotInd η l α r β f a => A.quotInd η (lev l) (cden A γ α) (cden A γ r) (cden A γ β)
      (cden A γ f) (cden A γ a)
  | .app f a => SetTheory.app (cden A γ f) (cden A γ a)
  | .lam t b => lamV (cden A γ t) fun y => cden A (Fin.snoc γ y) b
  | .forallE t b => piV (cden A γ t) fun y => cden A (Fin.snoc γ y) b
  | .letE _ value b => cden A (Fin.snoc γ (cden A γ value)) b

/-! ## Substitution in con-leche's reading -/

section CdenSubst

variable (A : CAtoms V ζ)

theorem cden_snoc_lift {m n : Nat} (γ : Fin n → V) (σ : Subst ζ 0 m n) (y : V)
    (hwk : ∀ e : Expr ζ 0 n, cden A (Fin.snoc γ y) e.wk = cden A γ e) :
    (fun v => cden A (Fin.snoc γ y) (σ.lift v)) = Fin.snoc (fun v => cden A γ (σ v)) y := by
  funext v
  cases v using Fin.lastCases with
  | last => simp [cden]
  | cast v => simp [hwk]

/-- con-leche's reading of a renamed term (variables only). -/
theorem cden_rename {m n : Nat} (γ : Fin n → V) (ρ : Ren m n) (e : Expr ζ 0 m) :
    cden A γ (e.rename ρ) = cden A (γ ∘ ρ) e := by
  rw [← Expr.subst_vars]
  induction e generalizing n with
  | var v => simp only [Expr.subst, cden, Function.comp]
  | lam t b iht ihb =>
    simp only [Expr.subst, cden]
    rw [iht]
    congr 1
    funext y
    rw [show (Subst.lift fun v => Expr.var (ρ v)) = fun v => .var (ρ.lift v) from ?_, ihb]
    · congr 1; funext v; cases v using Fin.lastCases <;> simp
    · funext v; cases v using Fin.lastCases <;> simp [Expr.wk, Expr.wkFrom]
  | forallE t b iht ihb =>
    simp only [Expr.subst, cden]
    rw [iht]
    congr 1
    funext y
    rw [show (Subst.lift fun v => Expr.var (ρ v)) = fun v => .var (ρ.lift v) from ?_, ihb]
    · congr 1; funext v; cases v using Fin.lastCases <;> simp
    · funext v; cases v using Fin.lastCases <;> simp [Expr.wk, Expr.wkFrom]
  | letE t value b iht ihv ihb =>
    simp only [Expr.subst, cden]
    rw [ihv, show (Subst.lift fun v => Expr.var (ρ v)) = fun v => .var (ρ.lift v) from ?_, ihb]
    · congr 1; funext v; cases v using Fin.lastCases <;> simp
    · funext v; cases v using Fin.lastCases <;> simp [Expr.wk, Expr.wkFrom]
  | _ => simp only [Expr.subst, cden, *]

@[simp] theorem cden_wk {n : Nat} (γ : Fin n → V) (y : V) (e : Expr ζ 0 n) :
    cden A (Fin.snoc γ y) e.wk = cden A γ e := by
  rw [Expr.wk, Expr.wkFrom, cden_rename]
  congr 1
  funext v
  simp [Ren.wkFrom]

/-- con-leche's reading of a substituted term. -/
theorem cden_subst {m n : Nat} (γ : Fin n → V) (σ : Subst ζ 0 m n) (e : Expr ζ 0 m) :
    cden A γ (e.subst σ) = cden A (fun v => cden A γ (σ v)) e := by
  induction e generalizing n with
  | var v => simp [cden]
  | lam t b iht ihb =>
    simp only [Expr.subst, cden, iht]
    congr 1; funext y; rw [ihb, cden_snoc_lift A γ σ y (cden_wk A γ y)]
  | forallE t b iht ihb =>
    simp only [Expr.subst, cden, iht]
    congr 1; funext y; rw [ihb, cden_snoc_lift A γ σ y (cden_wk A γ y)]
  | letE t value b iht ihv ihb =>
    simp only [Expr.subst, cden, ihv]
    rw [ihb, cden_snoc_lift A γ σ _ (cden_wk A γ _)]
  | _ => simp [cden, *]

theorem cden_inst {n : Nat} (γ : Fin n → V) (b : Expr ζ 0 (n + 1)) (a : Expr ζ 0 n) :
    cden A γ (b.inst a) = cden A (Fin.snoc γ (cden A γ a)) b := by
  rw [Expr.inst, cden_subst]
  congr 1
  funext v
  cases v using Fin.lastCases <;> simp [Subst.id, cden]

end CdenSubst

/-! ## The displayed environments and the relation of a type -/

/-- A variable of the displayed model: its Metalean value, its con-leche value, its relation. -/
structure Slot (V : Type v) where
  ml : ZFSet.{u}
  cl : V
  rel : Rel.{u} V

/-- The slot of a bound variable at `x`, `y` with relation `R`, restricted to the members. -/
def Slot.of (x : ZFSet.{u}) (y : V) (R : Rel.{u} V) : Slot.{u} V :=
  ⟨x, y, fun a b => a ∈ x ∧ b ∈ˢ y ∧ R a b⟩

/-- The Metalean values of a displayed environment. -/
abbrev mlEnv {n : Nat} (δ : Fin n → Slot.{u} V) : Fin n → ZFSet.{u} := fun v => (δ v).ml

/-- The con-leche values of a displayed environment. -/
abbrev clEnv {n : Nat} (δ : Fin n → Slot.{u} V) : Fin n → V := fun v => (δ v).cl

/-- **The displayed atoms**: the relation of each inductive type, given its parameters and indices
as slots. -/
structure DAtoms (V : Type v) (ζ : Sigs) where
  ind : ∀ {ι : IndSig}, Head ζ (.inductive ι) → (s : Fin ι.nsorts) → (Fin ι.nlevels → Nat) →
    (Fin ι.nparams → Slot.{u} V) → (Fin (ι.nindices s) → Slot.{u} V) → Rel.{u} V

/-- **The universe relation**: codes of the same level. A code's decoding is not a function of the
pair of codes (the same set encodes many types); it is the relation of the code's term. -/
def univRel (k : Nat) : Rel.{u} V := fun X Y => X ∈ ZFSet.sort k ∧ Y ∈ˢ (univ k : V)

/-- A slot is admissible for a binder whose domain has relation `RA`: when the domain is a
universe, the slot's relation is a correspondence between the two codes' members. -/
def SlotOK (RA : Rel.{u} V) (s : Slot.{u} V) : Prop :=
  ∀ k, RA = univRel k → Corr s.ml s.cl s.rel

variable (ε : Atom ζ 0 → ZFSet.{u}) (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)

/-- **The relation of a type**, by recursion on the type (see the module docstring). A type-level
application of an abstraction (a recursor's motive at its major premise) is related as the body
at the argument's slot. -/
noncomputable def rel {n : Nat} : (Fin n → Slot.{u} V) → Expr ζ 0 n → Rel.{u} V
  | δ, .var v => fun a b => a ∈ (δ v).ml ∧ b ∈ˢ (δ v).cl ∧ (δ v).rel a b
  | _, .sort l => univRel (lev l)
  | δ, .forallE t b => fun f g =>
      f ∈ Expr.denote ε ν₀ (mlEnv δ) (.forallE t b) ∧ g ∈ˢ cden A (clEnv δ) (.forallE t b) ∧
      ∀ x y, rel δ t x y → ∀ R, SlotOK (rel δ t) (Slot.of x y R) →
        rel (Fin.snoc δ (Slot.of x y R)) b (ZFSet.Aczel.app f x) (SetTheory.app g y)
  | δ, .ind η s ls ps is => fun a b =>
      a ∈ Expr.denote ε ν₀ (mlEnv δ) (.ind η s ls ps is) ∧
      b ∈ˢ cden A (clEnv δ) (.ind η s ls ps is) ∧
      D.ind η s (fun i => lev (ls i))
        (fun i => ⟨Expr.denote ε ν₀ (mlEnv δ) (ps i), cden A (clEnv δ) (ps i), rel δ (ps i)⟩)
        (fun i => ⟨Expr.denote ε ν₀ (mlEnv δ) (is i), cden A (clEnv δ) (is i), rel δ (is i)⟩) a b
  | δ, .app (.lam t b) a => fun x y =>
      x ∈ Expr.denote ε ν₀ (mlEnv δ) (.app (.lam t b) a) ∧
      y ∈ˢ cden A (clEnv δ) (.app (.lam t b) a) ∧
      rel (Fin.snoc δ (Slot.of (Expr.denote ε ν₀ (mlEnv δ) a) (cden A (clEnv δ) a) (rel δ a))) b x y
  | _, _ => fun _ _ => False

/-- Related values are members of the two interpretations. -/
theorem rel_mem {n : Nat} {δ : Fin n → Slot.{u} V} {t : Expr ζ 0 n} {a : ZFSet.{u}} {b : V}
    (h : rel ε A D δ t a b) :
    a ∈ Expr.denote ε ν₀ (mlEnv δ) t ∧ b ∈ˢ cden A (clEnv δ) t := by
  cases t with
  | var v => exact ⟨h.1, h.2.1⟩
  | sort l => exact h
  | forallE t b => exact ⟨h.1, h.2.1⟩
  | ind η s ls ps is => exact ⟨h.1, h.2.1⟩
  | app f a' =>
    cases f with
    | lam t b => exact ⟨h.1, h.2.1⟩
    | _ => exact h.elim
  | _ => exact h.elim

/-- The environment a substitution produces. -/
noncomputable def substEnv {m n : Nat} (σ : Subst ζ 0 m n) (δ : Fin n → Slot.{u} V) :
    Fin m → Slot.{u} V := fun v =>
  ⟨Expr.denote ε ν₀ (mlEnv δ) (σ v), cden A (clEnv δ) (σ v), rel ε A D δ (σ v)⟩

/-! ## Renaming and substitution in the relation -/

/-- `P` holds of the body, if `e` is an abstraction (the induction's second component: the body
of an abstraction is not a direct subterm of an application of it). -/
def OnLamBody (P : ∀ {k : Nat}, Expr ζ 0 (k + 1) → Prop) : {n : Nat} → Expr ζ 0 n → Prop
  | _, .lam _ b => P b
  | _, _ => True

/-- Not an abstraction. -/
def NotLam : {n : Nat} → Expr ζ 0 n → Prop
  | _, .lam _ _ => False
  | _, _ => True

theorem lift_vars {m n : Nat} (ρ : Ren m n) :
    (Subst.lift fun v => (Expr.var (ρ v) : Expr ζ 0 n)) = fun v => .var (ρ.lift v) := by
  funext v; cases v using Fin.lastCases <;> simp [Expr.wk, Expr.wkFrom]

theorem snoc_comp_lift {α : Type*} {m n : Nat} (δ : Fin n → α) (ρ : Ren m n) (s : α) :
    Fin.snoc δ s ∘ ρ.lift = Fin.snoc (δ ∘ ρ) s := by
  funext v; cases v using Fin.lastCases <;> simp

/-- Two slots with the same values whose relations agree on members. -/
def SlotEquiv (s s' : Slot.{u} V) : Prop :=
  s.ml = s'.ml ∧ s.cl = s'.cl ∧ ∀ a b, a ∈ s.ml → b ∈ˢ s.cl → (s.rel a b ↔ s'.rel a b)

theorem SlotEquiv.rfl' (s : Slot.{u} V) : SlotEquiv s s := ⟨rfl, rfl, fun _ _ _ _ => Iff.rfl⟩

/-- The statement of `rel_rename_equiv`, for the induction. -/
def RenameStmt {m : Nat} (e : Expr ζ 0 m) : Prop :=
  ∀ {n : Nat} (ρ : Ren m n) (δ' : Fin n → Slot.{u} V) (δ : Fin m → Slot.{u} V),
    (∀ v, SlotEquiv (δ' (ρ v)) (δ v)) →
    rel ε A D δ' (e.subst fun v => .var (ρ v)) = rel ε A D δ e

theorem slotEquiv_lift {m n : Nat} {ρ : Ren m n} {δ' : Fin n → Slot.{u} V} {δ : Fin m → Slot.{u} V}
    (h : ∀ v, SlotEquiv (δ' (ρ v)) (δ v)) (s : Slot.{u} V) :
    ∀ v, SlotEquiv ((Fin.snoc δ' s : Fin (n + 1) → Slot.{u} V) (ρ.lift v))
      ((Fin.snoc δ s : Fin (m + 1) → Slot.{u} V) v) := fun v => by
  cases v using Fin.lastCases with
  | last => simp only [Ren.lift_last, Fin.snoc_last]; exact SlotEquiv.rfl' _
  | cast v => simp only [Ren.lift_castSucc, Fin.snoc_castSucc]; exact h v

theorem rel_rename_aux {m : Nat} (e : Expr ζ 0 m) :
    RenameStmt ε A D e ∧ OnLamBody (fun b => RenameStmt ε A D b) e := by
  induction e with
  | var v =>
    refine ⟨fun ρ δ' δ h => ?_, trivial⟩
    funext a b
    simp only [Expr.subst, rel]
    obtain ⟨h1, h2, h3⟩ := h v
    rw [h1, h2]
    exact propext ⟨fun ⟨ha, hb, hr⟩ => ⟨ha, hb, (h3 a b (h1 ▸ ha) (h2 ▸ hb)).mp hr⟩,
      fun ⟨ha, hb, hr⟩ => ⟨ha, hb, (h3 a b (h1 ▸ ha) (h2 ▸ hb)).mpr hr⟩⟩
  | sort l => exact ⟨fun _ _ _ _ => rfl, trivial⟩
  | forallE t b iht ihb =>
    refine ⟨fun ρ δ' δ h => ?_, trivial⟩
    have hml : (fun v => (δ' (ρ v)).ml) = mlEnv δ := funext fun v => (h v).1
    have hcl : (fun v => (δ' (ρ v)).cl) = clEnv δ := funext fun v => (h v).2.1
    simp only [Expr.subst, rel]
    rw [show Expr.forallE (Expr.subst (fun v => Expr.var (ρ v)) t)
        (Expr.subst (Subst.lift fun v => Expr.var (ρ v)) b) =
        (Expr.forallE t b).subst (fun v => .var (ρ v)) from rfl, Expr.denote_subst, cden_subst,
      lift_vars]
    funext f g
    simp only [iht.1 ρ δ' δ h, fun x y R => ihb.1 ρ.lift _ (Fin.snoc δ (Slot.of x y R))
      (slotEquiv_lift h _)]
    simp only [Expr.denote, cden, hml, hcl]
  | ind η s ls ps is ihps ihis =>
    refine ⟨fun ρ δ' δ h => ?_, trivial⟩
    have hml : (fun v => (δ' (ρ v)).ml) = mlEnv δ := funext fun v => (h v).1
    have hcl : (fun v => (δ' (ρ v)).cl) = clEnv δ := funext fun v => (h v).2.1
    simp only [Expr.subst, rel]
    rw [show Expr.ind η s ls (fun i => Expr.subst (fun v => Expr.var (ρ v)) (ps i))
        (fun i => Expr.subst (fun v => Expr.var (ρ v)) (is i)) =
        (Expr.ind η s ls ps is).subst (fun v => .var (ρ v)) from rfl, Expr.denote_subst, cden_subst]
    funext a b
    simp only [fun i => (ihps i).1 ρ δ' δ h, fun i => (ihis i).1 ρ δ' δ h,
      Expr.denote_subst, cden_subst]
    simp only [Expr.denote, cden, hml, hcl]
  | lam t b _ ihb => exact ⟨fun _ _ _ _ => rfl, ihb.1⟩
  | app f a ihf iha =>
    refine ⟨fun ρ δ' δ h => ?_, trivial⟩
    have hml : (fun v => (δ' (ρ v)).ml) = mlEnv δ := funext fun v => (h v).1
    have hcl : (fun v => (δ' (ρ v)).cl) = clEnv δ := funext fun v => (h v).2.1
    cases f with
    | lam t b =>
      simp only [Expr.subst, rel]
      rw [show Expr.app (Expr.lam (Expr.subst (fun v => Expr.var (ρ v)) t)
          (Expr.subst (Subst.lift fun v => Expr.var (ρ v)) b)) (Expr.subst (fun v => .var (ρ v)) a) =
          (Expr.app (.lam t b) a).subst (fun v => .var (ρ v)) from rfl, Expr.denote_subst,
        cden_subst, Expr.denote_subst, cden_subst, iha.1 ρ δ' δ h, lift_vars]
      funext x y
      simp only [ihf.2 ρ.lift _ _ (slotEquiv_lift h _)]
      simp only [Expr.denote, cden, hml, hcl]
    | _ => rfl
  | _ => exact ⟨fun _ _ _ _ => rfl, trivial⟩

/-- **Renaming**: the relation of a renamed type is the relation at the renamed environment, up
to slots that agree on members. -/
theorem rel_rename_equiv {m n : Nat} (ρ : Ren m n) (δ' : Fin n → Slot.{u} V)
    (δ : Fin m → Slot.{u} V) (h : ∀ v, SlotEquiv (δ' (ρ v)) (δ v)) (e : Expr ζ 0 m) :
    rel ε A D δ' (e.rename ρ) = rel ε A D δ e := by
  rw [← Expr.subst_vars]
  exact (rel_rename_aux ε A D e).1 ρ δ' δ h

theorem rel_rename {m n : Nat} (ρ : Ren m n) (δ : Fin n → Slot.{u} V) (e : Expr ζ 0 m) :
    rel ε A D δ (e.rename ρ) = rel ε A D (δ ∘ ρ) e :=
  rel_rename_equiv ε A D ρ δ (δ ∘ ρ) (fun _ => SlotEquiv.rfl' _) e

theorem rel_congr {n : Nat} (δ' δ : Fin n → Slot.{u} V) (h : ∀ v, SlotEquiv (δ' v) (δ v))
    (e : Expr ζ 0 n) : rel ε A D δ' e = rel ε A D δ e := by
  have := rel_rename_equiv ε A D Ren.id δ' δ h e
  rwa [Expr.rename_id] at this

@[simp] theorem rel_wk {n : Nat} (δ : Fin n → Slot.{u} V) (s : Slot.{u} V) (e : Expr ζ 0 n) :
    rel ε A D (Fin.snoc δ s) e.wk = rel ε A D δ e := by
  rw [Expr.wk, Expr.wkFrom, rel_rename]
  congr 1
  funext v
  simp [Ren.wkFrom]

omit [ConLeche.SetTheory V] in
@[simp] theorem mlEnv_snoc {n : Nat} (δ : Fin n → Slot.{u} V) (s : Slot.{u} V) :
    mlEnv (Fin.snoc δ s) = Fin.snoc (mlEnv δ) s.ml := by
  funext v; cases v using Fin.lastCases <;> simp [mlEnv]

omit [ConLeche.SetTheory V] in
@[simp] theorem clEnv_snoc {n : Nat} (δ : Fin n → Slot.{u} V) (s : Slot.{u} V) :
    clEnv (Fin.snoc δ s) = Fin.snoc (clEnv δ) s.cl := by
  funext v; cases v using Fin.lastCases <;> simp [clEnv]

theorem substEnv_lift {m n : Nat} (σ : Subst ζ 0 m n) (δ : Fin n → Slot.{u} V)
    (x : ZFSet.{u}) (y : V) (R : Rel.{u} V) :
    substEnv ε A D σ.lift (Fin.snoc δ (Slot.of x y R)) =
      Fin.snoc (substEnv ε A D σ δ) (Slot.of x y R) := by
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp only [substEnv, Subst.lift_last, Fin.snoc_last, rel, Expr.denote, cden, mlEnv_snoc,
      clEnv_snoc]
    simp only [Slot.of]
    congr 1
    funext a b
    exact propext ⟨fun h => h.2.2, fun h => ⟨h.1, h.2.1, h⟩⟩
  | cast v =>
    simp only [substEnv, Subst.lift_castSucc, Fin.snoc_castSucc, rel_wk, mlEnv_snoc, clEnv_snoc,
      Expr.denote_wk, cden_wk]

/-- A substitution that substitutes no abstraction (a type-level application of a variable stays
unrelated, as it was). -/
def NoLam {m n : Nat} (σ : Subst ζ 0 m n) : Prop := ∀ v, NotLam (σ v)

theorem NoLam.lift {m n : Nat} {σ : Subst ζ 0 m n} (h : NoLam σ) : NoLam σ.lift := fun v => by
  cases v using Fin.lastCases with
  | last => simp [NotLam]
  | cast v =>
    simp only [Subst.lift_castSucc]
    have := h v
    revert this
    cases σ v <;> simp [NotLam, Expr.wk, Expr.wkFrom, ← Expr.subst_vars]

/-- The statement of `rel_subst`, for the induction. -/
def SubstStmt {m : Nat} (e : Expr ζ 0 m) : Prop :=
  ∀ {n : Nat} (σ : Subst ζ 0 m n) (δ : Fin n → Slot.{u} V), NoLam σ →
    rel ε A D δ (e.subst σ) = rel ε A D (substEnv ε A D σ δ) e

theorem rel_subst_aux {m : Nat} (e : Expr ζ 0 m) :
    SubstStmt ε A D e ∧ OnLamBody (fun b => SubstStmt ε A D b) e := by
  induction e with
  | var v =>
    refine ⟨fun σ δ _ => ?_, trivial⟩
    funext a b
    simp only [Expr.subst, rel, substEnv]
    exact propext ⟨fun h => ⟨(rel_mem ε A D h).1, (rel_mem ε A D h).2, h⟩, fun h => h.2.2⟩
  | sort l => exact ⟨fun _ _ _ => rfl, trivial⟩
  | forallE t b iht ihb =>
    refine ⟨fun σ δ hσ => ?_, trivial⟩
    simp only [Expr.subst, rel]
    rw [show Expr.forallE (Expr.subst σ t) (Expr.subst σ.lift b) =
        (Expr.forallE t b).subst σ from rfl, Expr.denote_subst, cden_subst]
    funext f g
    simp only [iht.1 σ δ hσ, fun x y R => ihb.1 σ.lift (Fin.snoc δ (Slot.of x y R)) hσ.lift,
      substEnv_lift]
    rfl
  | ind η s ls ps is ihps ihis =>
    refine ⟨fun σ δ hσ => ?_, trivial⟩
    simp only [Expr.subst, rel]
    rw [show Expr.ind η s ls (fun i => Expr.subst σ (ps i)) (fun i => Expr.subst σ (is i)) =
        (Expr.ind η s ls ps is).subst σ from rfl, Expr.denote_subst, cden_subst]
    funext a b
    simp only [fun i => (ihps i).1 σ δ hσ, fun i => (ihis i).1 σ δ hσ, Expr.denote_subst,
      cden_subst]
    rfl
  | lam t b _ ihb => exact ⟨fun _ _ _ => rfl, ihb.1⟩
  | app f a ihf iha =>
    refine ⟨fun σ δ hσ => ?_, trivial⟩
    cases f with
    | lam t b =>
      simp only [Expr.subst, rel]
      rw [show Expr.app (Expr.lam (Expr.subst σ t) (Expr.subst σ.lift b)) (Expr.subst σ a) =
          (Expr.app (.lam t b) a).subst σ from rfl, Expr.denote_subst, cden_subst,
        Expr.denote_subst, cden_subst, iha.1 σ δ hσ]
      funext x y
      simp only [ihf.2 σ.lift _ hσ.lift, substEnv_lift]
      rfl
    | var v =>
      have := hσ v
      simp only [Expr.subst]
      revert this
      cases σ v <;> intro h <;> first | exact h.elim | rfl
    | _ => rfl
  | _ => exact ⟨fun _ _ _ => rfl, trivial⟩

/-- **Substitution**: the relation of a substituted type is the relation at the environment of
the substitution: each variable gets the two values and the relation of the term substituted. -/
theorem rel_subst {m n : Nat} (σ : Subst ζ 0 m n) (δ : Fin n → Slot.{u} V) (hσ : NoLam σ)
    (e : Expr ζ 0 m) : rel ε A D δ (e.subst σ) = rel ε A D (substEnv ε A D σ δ) e :=
  (rel_subst_aux ε A D e).1 σ δ hσ

/-- **Instantiation** with a term that is not an abstraction: the relation of `b.inst a` is the
relation of `b` with the bound variable at `a`'s two values and `a`'s relation. -/
theorem rel_inst {n : Nat} (δ : Fin n → Slot.{u} V) (b : Expr ζ 0 (n + 1)) (a : Expr ζ 0 n)
    (ha : NotLam a) :
    rel ε A D δ (b.inst a) = rel ε A D
      (Fin.snoc δ ⟨Expr.denote ε ν₀ (mlEnv δ) a, cden A (clEnv δ) a, rel ε A D δ a⟩) b := by
  rw [Expr.inst, rel_subst ε A D _ δ (fun v => by
    cases v using Fin.lastCases with
    | last => simpa [Subst.extend] using ha
    | cast v => simp [Subst.extend, Subst.id, NotLam])]
  refine rel_congr ε A D _ _ (fun v => ?_) b
  cases v using Fin.lastCases with
  | last => simp only [substEnv, Subst.extend_last, Fin.snoc_last]; exact SlotEquiv.rfl' _
  | cast v =>
    simp only [substEnv, Subst.extend_castSucc, Fin.snoc_castSucc, Subst.id]
    refine ⟨rfl, rfl, fun a b ha hb => ?_⟩
    exact ⟨fun h => h.2.2, fun h => ⟨ha, hb, h⟩⟩

end CLB
