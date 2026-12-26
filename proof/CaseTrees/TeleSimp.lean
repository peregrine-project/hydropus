import Metalean.Syntax.Inductive.Recursor
import Mathlib.Tactic.FinCases

/- Not a module, though Mathlib is: `allowNonModules` in the lakefile (Lean 4.37). -/

/-!
# A simp set for concrete telescopes

Metalean defines the case telescope of a constructor (`Inductive.caseTele`) through
`Ctor.fieldTele` (`Ctx.substN` of the level-instantiated ordinary-field telescope, appended to the
`Ctx.ofTypes` of the recursive fields' `RecField.instantiatedType`) and `Ctor.ihTele`
(`Ctx.ofTypes` of `RecField.ihType`). For a concrete block these reduce to an explicit chain of
`snoc`s, but `simp` does not get there with Metalean's own simp lemmas, for three reasons:

* the indices of the telescopes are unnormalised (`n + (ι.ctors s c).nfields + …`), and the
  `HAppend` instance of `Ctx` carries them as instance arguments, which `simp`/`dsimp` do not
  rewrite; Metalean's `Tele.append_snoc` then does not unify with the instance at reducible
  transparency. `Ctx.append_eq_tele` replaces `++` by `Tele.append` *before* the indices are
  normalised (the instance's indices are then unified with metavariables), after which the
  indices sit in implicit arguments, which `dsimp` normalises;
* `Ctx.substN σ (k + 1) (Γ.snoc t)` and `InstLevel.inst ls` on `Ctx` have no simp lemmas in the
  form needed (`substN_snoc`, `Ctx.inst_snoc` is stated for `Tele.snoc`);
* compositions `(e.wkN a).wkN b` are not combined (`wkN_wkN_one` … `wkN_wkN_four`; a general
  `(e.wkN a).wkN b = e.wkN (a + b)` is not type-correct, `n + a + b` and `n + (a + b)` being
  only propositionally equal for variable `b`), and `wkN` does not commute with `app`, `lam`,
  `forallE`, `ctor` by simp (`wkN_app`, `wkN_lam`, `wkN_forallE`, `wkN_ctor`).

The tactic `tele_simp [lemmas]` performs four phases: `simp only` with the unfolding equations of
`caseTele`, `fieldTele`, `ihTele` and with `append_eq_tele`, `inst_eq_instL` (before the indices
are normalised); `dsimp only` with the signature reductions (`if_one_eq_zero`, …) and `lemmas`
(the block's signature `abbrev`s, `Matrix.cons_val_*` where the constructors are given by a
vector); `simp only` with the lemmas of this file, Metalean's unfolding equations, the
arithmetic simprocs and `lemmas` (the block's fold lemmas for its type formers); and a final
`Fin.zero_eta`, `Fin.mk_one`. Tests: `CaseTrees/TeleSimpTest.lean` (the `Tree` block's `leaf`
and `node`) and `CaseTrees/TeleSimpTestM2.lean` (the blocks `Nat`, `Fin`, `Vec`, `Eq`).
-/

namespace CaseTrees.TeleSimp

open Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-! ## Telescopes -/

/-- `++` on `Ctx` is `Tele.append`; stated with the `Ctx` instance, whose indices are unified
with metavariables, so that it applies before the indices are normalised. -/
theorem append_eq_tele {a b c : Nat} (Γ : Ctx ζ ℓ a b) (Δ : Ctx ζ ℓ b c) :
    Γ ++ Δ = Tele.append Γ Δ := rfl

theorem tele_append_snoc {T : Nat → Type} {a b c : Nat} (Γ : Tele T a b) (Δ : Tele T b c)
    (t : T c) : Tele.append Γ (Δ.snoc t) = (Tele.append Γ Δ).snoc t := rfl

theorem tele_append_nil {T : Nat → Type} {a b : Nat} (Γ : Tele T a b) :
    Tele.append Γ Tele.nil = Γ := rfl

theorem substN_snoc {m n k : Nat} (σ : Subst ζ ℓ m n) (Γ : Ctx ζ ℓ m (m + k))
    (t : Expr ζ ℓ (m + k)) :
    Ctx.substN σ (k + 1) (Γ.snoc t) = (Ctx.substN σ k Γ).snoc (t.subst (σ.liftN k)) := rfl

/-- Level instantiation of a `Ctx` is `Ctx.instL`; stated with the instance's indices as
metavariables (as `append_eq_tele`). -/
theorem inst_eq_instL {ℓ' a b : Nat} (ls : Param ℓ → Level ℓ') (Γ : Ctx ζ ℓ a b) :
    InstLevel.inst ls Γ = Ctx.instL ls Γ := rfl

theorem instL_snoc {ℓ' a b : Nat} (ls : Param ℓ → Level ℓ') (Γ : Ctx ζ ℓ a b)
    (t : Expr ζ ℓ b) : Ctx.instL ls (Γ.snoc t) = (Ctx.instL ls Γ).snoc t{ls} := rfl

theorem instL_nil {ℓ' a : Nat} (ls : Param ℓ → Level ℓ') :
    Ctx.instL ls (Tele.nil : Ctx ζ ℓ a a) = (Tele.nil : Ctx ζ ℓ' a a) := rfl

theorem inst_snoc' {ℓ' a b : Nat} (ls : Param ℓ → Level ℓ') (Γ : Ctx ζ ℓ a b)
    (t : Expr ζ ℓ b) :
    InstLevel.inst ls (Tele.snoc Γ t : Ctx ζ ℓ a (b + 1)) = Tele.snoc (InstLevel.inst ls Γ) t{ls} :=
  rfl

theorem inst_nil' {ℓ' a : Nat} (ls : Param ℓ → Level ℓ') :
    InstLevel.inst ls (Tele.nil : Ctx ζ ℓ a a) = (Tele.nil : Ctx ζ ℓ' a a) := rfl

theorem pi_nil {a : Nat} (e : Expr ζ ℓ a) : Ctx.pi e (Tele.nil : Ctx ζ ℓ a a) = e := rfl

theorem lam_nil {a : Nat} (e : Expr ζ ℓ a) : Ctx.lam e (Tele.nil : Ctx ζ ℓ a a) = e := rfl

theorem pi_snoc {a b : Nat} (Γ : Ctx ζ ℓ a b) (t : Expr ζ ℓ b) (e : Expr ζ ℓ (b + 1)) :
    Ctx.pi e (Γ.snoc t) = Ctx.pi (.forallE t e) Γ := rfl

theorem lam_snoc {a b : Nat} (Γ : Ctx ζ ℓ a b) (t : Expr ζ ℓ b) (e : Expr ζ ℓ (b + 1)) :
    Ctx.lam e (Γ.snoc t) = Ctx.lam (.lam t e) Γ := rfl

/-! ## Signatures

Signatures given by `if c.val = 0 then … else …` leave `if 1 = 0 then … else …` in the indices
after `dsimp`; these are definitional reductions, usable by `dsimp`. -/

theorem if_one_eq_zero {α : Sort _} (a b : α) : (if (1 : Nat) = 0 then a else b) = b := rfl

theorem if_zero_eq_zero {α : Sort _} (a b : α) : (if (0 : Nat) = 0 then a else b) = a := rfl

/-! ## Weakening, substitution, variables -/

theorem wkN_zero {n : Nat} (e : Expr ζ ℓ n) : e.wkN 0 = e := rfl

theorem liftN_zero {m n : Nat} (σ : Subst ζ ℓ m n) : σ.liftN 0 = σ := rfl

theorem applyBound_zero {n : Nat} (e : Expr ζ ℓ n) : e.applyBound 0 = e := rfl

theorem wkN_one {n : Nat} (e : Expr ζ ℓ n) : e.wkN 1 = e.wk := rfl

theorem wkN_wkN_one {n : Nat} (e : Expr ζ ℓ n) (a : Nat) : (e.wkN a).wkN 1 = e.wkN (a + 1) :=
  rfl

theorem wkN_wkN_two {n : Nat} (e : Expr ζ ℓ n) (a : Nat) : (e.wkN a).wkN 2 = e.wkN (a + 2) :=
  rfl

theorem wkN_wkN_three {n : Nat} (e : Expr ζ ℓ n) (a : Nat) :
    (e.wkN a).wkN 3 = e.wkN (a + 3) := rfl

theorem wkN_wkN_four {n : Nat} (e : Expr ζ ℓ n) (a : Nat) : (e.wkN a).wkN 4 = e.wkN (a + 4) :=
  rfl

theorem wk_wkN {n : Nat} (e : Expr ζ ℓ n) (a : Nat) : (e.wkN a).wk = e.wkN (a + 1) := rfl

theorem wkN_wk_one {n : Nat} (e : Expr ζ ℓ n) : e.wk.wkN 1 = e.wkN 2 := rfl

theorem wkN_wk_two {n : Nat} (e : Expr ζ ℓ n) : e.wk.wkN 2 = e.wkN 3 := rfl

theorem wkN_wk_three {n : Nat} (e : Expr ζ ℓ n) : e.wk.wkN 3 = e.wkN 4 := rfl

theorem wk_wk {n : Nat} (e : Expr ζ ℓ n) : e.wk.wk = e.wkN 2 := rfl

theorem wkN_app {n : Nat} (f a : Expr ζ ℓ n) (k : Nat) :
    (Expr.app f a).wkN k = .app (f.wkN k) (a.wkN k) := by
  simp [Expr.wkN_eq_rename, Expr.rename]

theorem wkN_forallE {n : Nat} (t : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) (k : Nat) :
    (Expr.forallE t b).wkN k = .forallE (t.wkN k) (b.rename ((Ren.wkN k).lift)) := by
  simp [Expr.wkN_eq_rename, Expr.rename]

theorem wkN_ctor {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) (k : Nat) :
    (Expr.ctor η s c ls ps fds recFds).wkN k =
      .ctor η s c ls (fun i => (ps i).wkN k) (fun i => (fds i).wkN k)
        (fun i => (recFds i).wkN k) := by
  simp [Expr.wkN_eq_rename, Expr.rename]

theorem wkN_ind {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (k : Nat) :
    (Expr.ind η s ls ps is).wkN k =
      .ind η s ls (fun i => (ps i).wkN k) (fun i => (is i).wkN k) :=
  Expr.wkN_ind η s ls ps is k

theorem var_wk {n : Nat} (v : Fin n) : (Expr.var v : Expr ζ ℓ n).wk = .var v.castSucc := by
  exact Expr.var_wkN (ζ := ζ) (ℓ := ℓ) v 1

theorem boundVars_apply (ambient count suffix : Nat) (i : Fin count) :
    (Expr.boundVars ambient count suffix i : Expr ζ ℓ _) =
      .var ⟨ambient + i.val, by omega⟩ := rfl

theorem apps_one {n : Nat} (e : Expr ζ ℓ n) (args : Fin 1 → Expr ζ ℓ n) :
    e.apps args = .app e (args 0) := by
  rw [Expr.apps_last, Expr.apps_zero]; rfl

theorem subst_var {m n : Nat} (σ : Subst ζ ℓ m n) (v : Fin m) : (Expr.var v).subst σ = σ v :=
  rfl

/-- `Subst.liftN` at a variable below the lifted binders. -/
theorem liftN_below {m n k : Nat} (σ : Subst ζ ℓ m n) (i : Nat) (h : i < m) (h' : i < m + k) :
    σ.liftN k ⟨i, h'⟩ = (σ ⟨i, h⟩).wkN k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (σ.liftN k).lift ⟨i, h'⟩ = ((σ ⟨i, h⟩).wkN k).wk
    rw [← ih (by omega)]
    simp [Subst.lift, show i < m + k by omega]

/-- `Subst.liftN` at a lifted binder. -/
theorem liftN_above {m n k : Nat} (σ : Subst ζ ℓ m n) (i : Nat) (h : m ≤ i) (h' : i < m + k) :
    σ.liftN k ⟨i, h'⟩ = .var ⟨n + (i - m), by omega⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    show (σ.liftN k).lift ⟨i, h'⟩ = _
    by_cases hi : i < m + k
    · simp only [Subst.lift, hi, ↓reduceDIte]
      rw [ih hi, wk_var_mk]
    · have : i = m + k := by omega
      subst this
      simp [Subst.lift]
      rfl
where
  wk_var_mk {p : Nat} (j : Nat) (hj : j < p) :
      (Expr.var ⟨j, hj⟩ : Expr ζ ℓ p).wk = .var ⟨j, by omega⟩ := by
    rw [var_wk]; rfl

/-- `Fin.append` at a concrete index. -/
theorem append_mk {α : Type _} {a b : Nat} (u : Fin a → α) (v : Fin b → α) (i : Nat)
    (h : i < a + b) :
    Fin.append u v ⟨i, h⟩ = if hi : i < a then u ⟨i, hi⟩ else v ⟨i - a, by omega⟩ := by
  split
  · exact Fin.append_left u v ⟨i, by assumption⟩
  · have := Fin.append_right u v ⟨i - a, by omega⟩
    simp only [Fin.natAdd_mk] at this
    rw [← this]
    congr 1
    ext; simp; omega

/-! ## Recursor telescopes -/

theorem instantiatedType_nil {n nfields : Nat} {ι : IndSig} {target : Fin ι.nsorts}
    (fd : RecField ζ ι nfields 0 target) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (σ : Subst ζ ℓ (ι.nparams + nfields) n) :
    fd.instantiatedType η ls ps σ =
      .ind η target ls ps (fun i => (fd.indices i){ls}.subst σ) := rfl

theorem instantiatedIndices_eq {n nfields arity : Nat} {ι : IndSig} {target : Fin ι.nsorts}
    (fd : RecField ζ ι nfields arity target) (ls : Fin ι.nlevels → Level ℓ)
    (σ : Subst ζ ℓ (ι.nparams + nfields) n) :
    fd.instantiatedIndices ls σ = fun i => (fd.indices i){ls}.subst (σ.liftN arity) := rfl

theorem ihType_nil {n nfields : Nat} {ι : IndSig} {target : Fin ι.nsorts}
    (fd : RecField ζ ι nfields 0 target) (ls : Fin ι.nlevels → Level ℓ)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (σ : Subst ζ ℓ (ι.nparams + nfields) n) (r : Expr ζ ℓ n) :
    fd.ihType ls ms σ r =
      .app ((ms target).apps (fun i => (fd.indices i){ls}.subst σ)) r := rfl

end CaseTrees.TeleSimp

/-- `tele_simp [lemmas]`: normalise a concrete case telescope (see the module docstring).
`lemmas` are the block's signature lemmas (signature `abbrev`s, `Matrix.cons_val_*`, …) and
fold lemmas for its type formers. -/
syntax (name := teleSimp) "tele_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| tele_simp $[ [ $ls,* ] ]?) => do
    let ls : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) :=
      match ls with
      | some ls => ls.getElems
      | none => #[]
    `(tactic| (
      simp only [Metalean.Inductive.caseTele, Metalean.Ctor.fieldTele, Metalean.Ctor.ihTele, Metalean.Ctor.ordinaryFieldTele,
        Metalean.Ctor.ordinaryFieldTeleAux, Metalean.Ctor.recursiveFieldTeleAux, CaseTrees.TeleSimp.append_eq_tele,
        CaseTrees.TeleSimp.inst_eq_instL]
      dsimp (config := { decide := true }) only [Metalean.Ctor.ordinaryTeleAux,
        Metalean.Ctx.ofTypes, Fin.isValue, Fin.val_one, Fin.val_zero, ↓reduceIte, ↓reduceDIte,
        CaseTrees.TeleSimp.if_one_eq_zero, CaseTrees.TeleSimp.if_zero_eq_zero, $ls,*]
      simp only [Metalean.Ctx.ofTypes, CaseTrees.TeleSimp.inst_snoc', CaseTrees.TeleSimp.inst_nil',
        CaseTrees.TeleSimp.inst_eq_instL, CaseTrees.TeleSimp.instL_snoc, CaseTrees.TeleSimp.instL_nil,
        Nat.add_zero, Nat.add_assoc,
        Metalean.Ctx.inst_snoc, Metalean.Ctx.inst_nil, CaseTrees.TeleSimp.substN_snoc, Metalean.Ctx.substN_zero,
        CaseTrees.TeleSimp.append_eq_tele, CaseTrees.TeleSimp.tele_append_snoc,
        CaseTrees.TeleSimp.tele_append_nil, CaseTrees.TeleSimp.wkN_zero,
        CaseTrees.TeleSimp.liftN_zero, CaseTrees.TeleSimp.applyBound_zero, Metalean.Expr.inst_var,
        Metalean.Expr.inst_ind, Metalean.Expr.inst_ctor, Metalean.Expr.inst_sort, Metalean.Expr.subst,
        CaseTrees.TeleSimp.instantiatedType_nil, CaseTrees.TeleSimp.ihType_nil,
        Metalean.RecField.instantiatedType, Metalean.RecField.instantiatedTelescope, Metalean.RecField.instantiatedIndices,
        CaseTrees.TeleSimp.instantiatedIndices_eq,
        Metalean.Ctx.pi, Tele.foldr_nil, Metalean.Ctor.ihType, Metalean.Ctor.ihTypeWith, Metalean.Inductive.motiveResult,
        Metalean.Ctx.ofEntries,
        Metalean.Expr.apps_zero, CaseTrees.TeleSimp.apps_one, Metalean.CtorSig.fieldRecursive, Metalean.CtorSig.fieldParams, Metalean.CtorSig.fieldOrdinary,
        CaseTrees.TeleSimp.wkN_wkN_one, CaseTrees.TeleSimp.wkN_wkN_two,
        CaseTrees.TeleSimp.wkN_wkN_three, CaseTrees.TeleSimp.wkN_wkN_four,
        CaseTrees.TeleSimp.wkN_app, CaseTrees.TeleSimp.wkN_ctor, CaseTrees.TeleSimp.wkN_ind,
        Metalean.Expr.var_wkN, CaseTrees.TeleSimp.boundVars_apply, CaseTrees.TeleSimp.append_mk,
        CaseTrees.TeleSimp.liftN_below, CaseTrees.TeleSimp.liftN_above,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.lt_irrefl, Nat.add_sub_cancel_left,
        Nat.lt_add_one, ↓reduceDIte, ↓reduceIte, Fin.natAdd_mk, Fin.castAdd_mk, Fin.last,
        Fin.castSucc_mk, Fin.castLE_mk, Fin.isValue, $ls,*]
      try simp only [Fin.zero_eta, Fin.mk_one]))
