import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import MetaleanExt.Compat.Typing.TypeEq
import MetaleanExt.Compat.Typing.Inversion
import MetaleanExt.Compat.Frontend.Translate
import MetaleanExt.Compat.Frontend.Rename
import MetaleanExt.Compat.Metatheory.Injectivity
import MetaleanExt.Compat.Metatheory.SubjectReduction
import MetaleanExt.Compat.Metatheory.Unique
import MetaleanExt.Compat.Semantics.Inversion
import Metalean.Syntax.Reduction
import Metalean.Syntax.Structure
import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Substitution
import Metalean.Typing.Defs
import Metalean.Typing.Env
import Metalean.Typing.InstLevel
import Metalean.Typing.Inversion
import Metalean.Typing.Substitution
import Metalean.Typing.TypeEq
import CLAccept.Carve.Compat
import CLAccept.Carve.MathlibBase

/-!
# Metalean lemmas about constructor and inductive terms

Lemmas about Metalean's syntax, typing and front end (`Metalean.Frontend.ctorTerm`, `indTerm`,
`permute?`, instantiation and weakening of the environment) that the con-leche acceptance proof
uses. MetaRocq/CertiRocq counterpart: none.
-/

namespace CLStandalone.EP

section
open Metalean
variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m k : Nat}
namespace ML
/-- Peeling the first argument off an application spine. Stated and proved as here in Metalean
`9407ba4`, `Metalean/Syntax/Expr/Application.lean:50` (`Expr.apps_succ`). -/
theorem Expr.apps_succ (η : Metalean.Expr ζ ℓ n) (args : Fin (k + 1) → Metalean.Expr ζ ℓ n) :
    η.apps args = (η.app (args 0)).apps fun i => args i.succ :=
  Fin.foldl_succ ..
end ML
end

section
open Metalean
variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m k : Nat}
namespace ML
/-- Level instantiation commutes with the motive binders of a recursor. Stated and proved as here
in Metalean `9407ba4`, `Metalean/Syntax/Inductive/Recursor.lean:346`
(`Inductive.motiveBinders_instL`). -/
@[simp] theorem Inductive.motiveBinders_instL {ι : IndSig} {I : Metalean.Inductive ζ ι}
    {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
    {ls' : Param ℓ → Metalean.Level ℓ'} :
    (I.motiveBinders η ls l){ls'} = I.motiveBinders η ls{ls'} l{ls'} := by
  simp! [Metalean.Inductive.motiveBinders, InstLevel.inst_tuple]
end ML
end

section
open Lean
open Metalean (WHRed WHRedS)
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {n : Nat}
/-- A successful `Fin.mapM` in `Option` (`ML Control.lean:46`) has every component. -/
theorem mapM_option_eq_some : ∀ {k : Nat} {α : Fin k → Type} {f : ∀ i, Option (α i)}
    {g : ∀ i, α i}, Fin.mapM (m := Option) (α := α) f = some g → ∀ i, f i = some (g i)
  | 0, _, _, _, _, i => i.elim0
  | k + 1, α, f, g, h, i => by
    simp only [Fin.mapM] at h
    cases h0 : f 0 with
    | none => simp [h0, Seq.seq] at h
    | some a =>
      cases ht : Fin.mapM (m := Option) (α := fun i => α i.succ) (fun i : Fin k => f i.succ) with
      | none => simp [h0, ht, Seq.seq] at h
      | some r =>
        simp [h0, ht] at h
        subst h
        obtain ⟨_ | j, hj⟩ := i
        · exact h0
        · exact mapM_option_eq_some ht ⟨j, by omega⟩
end

section
open Lean
open Metalean (WHRed WHRedS)
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {n : Nat}
/-- Applying to a list of arguments built by `List.ofFn` is applying to the tuple. -/
theorem appList_ofFn {ℓ k : Nat} (e : Metalean.Expr ζ ℓ n) (g : Fin k → Metalean.Expr ζ ℓ n) :
    e.appList (List.ofFn g) = e.apps g := by
  induction k generalizing e with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, Metalean.Expr.appList_cons, ih, ML.Expr.apps_succ]
end

section
open Lean
variable {ζ : Metalean.Sigs} {ℓ n m : Nat}
/-- A successful `Fin.mapM` in `Option` from its components. -/
theorem mapM_option_of_eq_some : ∀ {k : Nat} {α : Fin k → Type} {f : ∀ i, Option (α i)}
    {g : ∀ i, α i}, (∀ i, f i = some (g i)) → Fin.mapM (m := Option) (α := α) f = some g
  | 0, _, _, g, _ => by
    simp only [Fin.mapM]
    congr; funext i; exact i.elim0
  | k + 1, α, f, g, h => by
    simp only [Fin.mapM, h 0, mapM_option_of_eq_some (α := fun i => α i.succ)
      (f := fun i : Fin k => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)]
    exact congrArg some (funext fun i => by obtain ⟨_ | j, hj⟩ := i <;> rfl)
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- `Fin.mapM` in `Option` after mapping every component. -/
theorem mapM_option_map : ∀ {k : Nat} {α β : Fin k → Type} (g : ∀ i, α i → β i)
    (f : ∀ i, Option (α i)),
    Fin.mapM (m := Option) (α := β) (fun i => (f i).map (g i)) =
      (Fin.mapM (m := Option) (α := α) f).map (fun h i => g i (h i))
  | 0, _, _, _, _ => by simp only [Fin.mapM]; exact congrArg some (funext fun i => i.elim0)
  | k + 1, α, β, g, f => by
    have ih := mapM_option_map (α := fun i => α i.succ) (β := fun i => β i.succ)
      (fun i => g i.succ) (fun i : Fin k => f i.succ)
    simp only [Fin.mapM] at ih ⊢
    rw [ih]
    cases f 0 <;> cases Fin.mapM (m := Option) (α := fun i => α i.succ) (fun i : Fin k => f i.succ) <;>
      try rfl
    exact congrArg some (funext fun i => by obtain ⟨_ | j, hj⟩ := i <;> rfl)
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- Partial renaming (`Expr.rename?`, `ML Frontend/Rename.lean:22`) commutes with universe
instantiation. -/
theorem rename?_instL (ls : Fin ℓ → Metalean.Level ℓ') :
    ∀ {m n : Nat} (e : Metalean.Expr ζ ℓ m) (ρ : Fin m → Option (Fin n)),
      (e{ls}).rename? ρ = (e.rename? ρ).map (·{ls}) := by
  intro m n e ρ
  induction e generalizing n with
  | var v => simp only [Metalean.Expr.inst_var, Metalean.Expr.rename?, Option.map_map]; rfl
  | _ =>
    simp only [Metalean.Expr.rename?, Metalean.Expr.inst_ind, Metalean.Expr.inst_ctor,
      Metalean.Expr.inst_recr, Metalean.Expr.inst_quot, Metalean.Expr.inst_quotMk,
      Metalean.Expr.inst_quotLift, Metalean.Expr.inst_quotInd, Metalean.Expr.instL_app,
      Metalean.Expr.inst_lam, Metalean.Expr.inst_forallE, Metalean.Expr.inst_letE,
      Metalean.Expr.inst_sort, Metalean.Expr.inst_const, Metalean.InstLevel.inst_apply, *,
      mapM_option_map, Option.bind_eq_bind, Option.map_bind, Option.bind_map, Option.map_some,
      Function.comp_def]
    all_goals rfl
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- The successor equation of `Ctx.permuteAux?` (`ML Frontend/Rename.lean:69`), by definitional
unfolding. -/
theorem permuteAux?_succ {a b k : Nat} (hb : b = a + k) (π πinv : Fin k → Option (Fin k))
    (Δ : Metalean.Ctx ζ ℓ a b) (j : Nat) (hj : j + 1 ≤ k) :
    Metalean.Ctx.permuteAux? hb π πinv Δ (j + 1) hj =
      (do
        let Γ ← Metalean.Ctx.permuteAux? hb π πinv Δ j (by omega)
        let o ← π ⟨j, by omega⟩
        let t' ← (Δ.entry (p := a + o.val) (by omega) (by omega)).rename?
          (Metalean.Ctx.permuteMap? a j πinv o)
        some (Γ.snoc t')) := rfl
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- `Ctx.permuteAux?` (`ML Frontend/Rename.lean:69`) commutes with universe instantiation. -/
theorem permuteAux?_instL (ls : Fin ℓ → Metalean.Level ℓ') {a b k : Nat} (hb : b = a + k)
    (π πinv : Fin k → Option (Fin k)) (Δ : Metalean.Ctx ζ ℓ a b) :
    ∀ (j : Nat) (hj : j ≤ k), Metalean.Ctx.permuteAux? hb π πinv (Δ{ls}) j hj =
      (Metalean.Ctx.permuteAux? hb π πinv Δ j hj).map (·{ls})
  | 0, _ => rfl
  | j + 1, hj => by
    rw [permuteAux?_succ, permuteAux?_succ, permuteAux?_instL ls hb π πinv Δ j (by omega)]
    rcases Metalean.Ctx.permuteAux? hb π πinv Δ j (by omega) with _ | Γ
    · rfl
    rcases π ⟨j, by omega⟩ with _ | o
    · rfl
    have he := Metalean.Ctx.entry_instL ls Δ (p := a + o.val) (by omega) (by omega)
    dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    rw [← he, rename?_instL]
    rcases (Δ.entry (p := a + o.val) (by omega) (by omega)).rename?
      (Metalean.Ctx.permuteMap? a j πinv o) with _ | t'
    · rfl
    · rfl
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- `Ctx.permute?` (`ML Frontend/Rename.lean:79`) commutes with universe instantiation. -/
theorem permute?_instL (ls : Fin ℓ → Metalean.Level ℓ') {a b k : Nat} (hb : b = a + k)
    (π πinv : Fin k → Option (Fin k)) (Δ : Metalean.Ctx ζ ℓ a b) :
    Metalean.Ctx.permute? hb π πinv (Δ{ls}) = (Metalean.Ctx.permute? hb π πinv Δ).map (·{ls}) :=
  permuteAux?_instL ls hb π πinv Δ k le_rfl
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- `wrapCase` (`ML Frontend/Translate.lean:84`) commutes with universe instantiation. -/
theorem wrapCase_instL {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Metalean.Level ℓ) {n : Nat}
    (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n) (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n)
    (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) (mo : List Nat) {minor w : Metalean.Expr ζ ℓ n}
    (ls' : Fin ℓ → Metalean.Level ℓ')
    (hw : Metalean.Frontend.wrapCase I η ls ps ms t c mo minor = .ok w) :
    Metalean.Frontend.wrapCase I η ls{ls'} ps{ls'} ms{ls'} t c mo minor{ls'} = .ok w{ls'} := by
  unfold Metalean.Frontend.wrapCase at hw ⊢
  dsimp only at hw ⊢
  by_cases hid : Metalean.Frontend.isIdentityOrder mo
      ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) = true
  · rw [ite_eq_left hid] at hw ⊢
    cases hw
    rfl
  · rw [ite_eq_right hid] at hw ⊢
    rcases hπ : Metalean.Frontend.orderMaps? mo
        ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) with _ | ⟨π, snd⟩
    · rw [hπ] at hw; cases hw
    · rw [hπ] at hw
      dsimp only at hw ⊢
      obtain ⟨x, hx⟩ : ∃ x, Fin.mapM (m := Option) (fun j => (π j).map fun o =>
          (Metalean.Expr.var ⟨n + o.val, by omega⟩ : Metalean.Expr ζ ℓ
            (n + (ι.ctors t c).nfields + (ι.ctors t c).nrecFields + (ι.ctors t c).nrecFields))) = x :=
        ⟨_, rfl⟩
      rw [hx] at hw
      rcases x with _ | fieldVars
      · cases hw
      · dsimp only at hw
        cases hw
        have hfv := mapM_option_eq_some hx
        rw [mapM_option_of_eq_some (g := fun j => (fieldVars j){ls'}) fun j => ?_]
        · dsimp only
          simp only [Metalean.Ctx.lam_instL, Metalean.Inductive.caseTele_instL,
            Metalean.Expr.instL_apps, Metalean.Expr.wkN_instL]
          congr 3
          funext i
          cases i using Fin.addCases with
          | left j => simp
          | right r => simp
        · have h := hfv j
          simp only [Option.map_eq_some_iff] at h ⊢
          obtain ⟨o, ho, hvar⟩ := h
          exact ⟨o, ho, by rw [← hvar]; rfl⟩
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- `indTerm` (`ML Frontend/Translate.lean:103`) commutes with universe instantiation. -/
theorem indTerm_instL {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Metalean.Level ℓ)
    (ls' : Fin ℓ → Metalean.Level ℓ') :
    (Metalean.Frontend.indTerm I η s ls){ls'} = Metalean.Frontend.indTerm I η s ls{ls'} := by
  unfold Metalean.Frontend.indTerm
  simp only [Metalean.Ctx.lam_instL, Metalean.Ctx.instL_instL, Metalean.Expr.inst_ind]
  rfl
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- `ctorTerm` (`ML Frontend/Translate.lean:109`) commutes with universe instantiation. -/
theorem ctorTerm_instL {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (mo : List Nat) {t₀ : Metalean.Expr ζ ℓ 0}
    (ls' : Fin ℓ → Metalean.Level ℓ')
    (h : Metalean.Frontend.ctorTerm I η s c ls mo = .ok t₀) :
    Metalean.Frontend.ctorTerm I η s c ls{ls'} mo = .ok t₀{ls'} := by
  unfold Metalean.Frontend.ctorTerm at h ⊢
  dsimp only at h ⊢
  rcases hπ : Metalean.Frontend.orderMaps? mo
        ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) with _ | ⟨π, πinv⟩
  · rw [hπ] at h; cases h
  · rw [hπ] at h
    dsimp only at h ⊢
    have hf : ∀ stop, (I.ctors s c).fieldTele η ls{ls'}
        (fun p => (Metalean.Expr.var p : Metalean.Expr ζ ℓ' ι.nparams)) stop =
        ((I.ctors s c).fieldTele η ls (fun p => .var p) stop){ls'} := fun stop => by
      exact (Metalean.Ctor.fieldTele_instL (I.ctors s c) η ls (fun p => .var p) ls' stop).symm
    rw [hf, permute?_instL]
    obtain ⟨x, hx⟩ : ∃ x, Metalean.Ctx.permute? (k := (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
        (by simp [Nat.add_assoc]) π πinv ((I.ctors s c).fieldTele η ls (fun p => .var p)) = x := ⟨_, rfl⟩
    rw [hx] at h ⊢
    rcases x with _ | fields'
    · cases h
    rw [Option.map_some]
    dsimp only at h ⊢
    obtain ⟨y, hy⟩ : ∃ y, Fin.mapM (m := Option) (fun f : Fin (ι.ctors s c).nfields =>
        (do let j ← πinv (Fin.castAdd (ι.ctors s c).nrecFields f)
            some (Metalean.Expr.var ⟨ι.nparams + j.val, by omega⟩ : Metalean.Expr ζ ℓ
              (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))))) = y := ⟨_, rfl⟩
    have hy' : Fin.mapM (m := Option) (fun f : Fin (ι.ctors s c).nfields =>
        (do let j ← πinv (Fin.castAdd (ι.ctors s c).nrecFields f)
            some (Metalean.Expr.var ⟨ι.nparams + j.val, by omega⟩ : Metalean.Expr ζ ℓ'
              (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))))) =
        y.map (fun g i => (g i){ls'}) := by
      rw [← hy, ← mapM_option_map (fun _ x => x{ls'})]
      congr 1; funext f; cases πinv _ <;> rfl
    obtain ⟨z, hz⟩ : ∃ z, Fin.mapM (m := Option) (fun r : Fin (ι.ctors s c).nrecFields =>
        (do let j ← πinv (Fin.natAdd (ι.ctors s c).nfields r)
            some (Metalean.Expr.var ⟨ι.nparams + j.val, by omega⟩ : Metalean.Expr ζ ℓ
              (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))))) = z := ⟨_, rfl⟩
    have hz' : Fin.mapM (m := Option) (fun r : Fin (ι.ctors s c).nrecFields =>
        (do let j ← πinv (Fin.natAdd (ι.ctors s c).nfields r)
            some (Metalean.Expr.var ⟨ι.nparams + j.val, by omega⟩ : Metalean.Expr ζ ℓ'
              (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))))) =
        z.map (fun g i => (g i){ls'}) := by
      rw [← hz, ← mapM_option_map (fun _ x => x{ls'})]
      congr 1; funext f; cases πinv _ <;> rfl
    rw [hy, hz] at h
    rw [hy', hz']
    rcases y with _ | fds
    · cases h
    rcases z with _ | recFds
    · cases h
    rw [Option.map_some]
    dsimp only at h ⊢
    cases h
    show Except.ok _ = Except.ok _
    congr 1
    simp only [Metalean.Ctx.lam_instL, Metalean.Ctx.instL_append, Metalean.Ctx.instL_instL,
      Metalean.Expr.inst_ctor]
    rfl
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- `leanCaseType` (`ML Frontend/Translate.lean:130`) commutes with universe instantiation. -/
theorem leanCaseType_instL {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Metalean.Level ℓ) {n : Nat}
    (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n) (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n)
    (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) (mo : List Nat) {w : Metalean.Expr ζ ℓ n}
    (ls' : Fin ℓ → Metalean.Level ℓ')
    (h : Metalean.Frontend.leanCaseType I η ls ps ms t c mo = .ok w) :
    Metalean.Frontend.leanCaseType I η ls{ls'} ps{ls'} ms{ls'} t c mo = .ok w{ls'} := by
  unfold Metalean.Frontend.leanCaseType at h ⊢
  dsimp only at h ⊢
  rcases hπ : Metalean.Frontend.orderMaps? mo
        ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) with _ | ⟨π, πinv⟩
  · rw [hπ] at h; cases h
  · rw [hπ] at h
    dsimp only at h ⊢
    obtain ⟨x, hx⟩ : ∃ x, Metalean.Ctx.permute?
        (k := (ι.ctors t c).nfields + (ι.ctors t c).nrecFields + (ι.ctors t c).nrecFields)
        (by omega)
        (fun j => if h : j.val < (ι.ctors t c).nfields + (ι.ctors t c).nrecFields then
            Option.map (Fin.castAdd (ι.ctors t c).nrecFields) (π ⟨j.val, h⟩) else some j)
        (fun o => if h : o.val < (ι.ctors t c).nfields + (ι.ctors t c).nrecFields then
            Option.map (Fin.castAdd (ι.ctors t c).nrecFields) (πinv ⟨o.val, h⟩) else some o)
        (I.caseTele η ls ps ms t c) = x := ⟨_, rfl⟩
    rw [hx] at h
    rw [← Metalean.Inductive.caseTele_instL, permute?_instL, hx]
    rcases x with _ | tele
    · cases h
    rw [Option.map_some]
    dsimp only at h ⊢
    obtain ⟨y, hy⟩ : ∃ y, Metalean.Expr.rename?
        (fun v : Fin (n + (ι.ctors t c).nfields + (ι.ctors t c).nrecFields + (ι.ctors t c).nrecFields) =>
          if h : v.val < n then some (⟨v.val, by omega⟩ : Fin (n + ((ι.ctors t c).nfields +
            (ι.ctors t c).nrecFields + (ι.ctors t c).nrecFields)))
          else Option.map (fun j => ⟨n + j.val, by omega⟩)
            (if h : v.val - n < (ι.ctors t c).nfields + (ι.ctors t c).nrecFields then
              Option.map (Fin.castAdd (ι.ctors t c).nrecFields) (πinv ⟨v.val - n, h⟩)
            else some ⟨v.val - n, by omega⟩))
        (I.caseType η ls ps ms t c) = y := ⟨_, rfl⟩
    rw [hy] at h
    rw [← Metalean.Inductive.caseType_instL, rename?_instL, hy]
    rcases y with _ | concl
    · cases h
    rw [Option.map_some]
    dsimp only at h ⊢
    cases h
    show Except.ok _ = Except.ok _
    rw [Metalean.Ctx.pi_instL]
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- An `Except` whose option is `some a` is `.ok a`. -/
theorem toOption_eq_some {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) :
    x = .ok a := by
  rcases x with e | b
  · cases h
  · cases h; rfl
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- A successful bind in `Except` has a successful first step. -/
theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  rcases x with e | a
  · cases h
  · exact ⟨a, rfl, h⟩
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- The successor equation of `leanCaseBinders` (`ML Frontend/Translate.lean:156`), by definitional
unfolding. -/
theorem leanCaseBinders_succ {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Metalean.Level ℓ)
    (mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat) (count : Nat)
    (h : count + 1 ≤ Fin.sum ι.nctors) :
    Metalean.Frontend.leanCaseBinders I η ls mo (count + 1) h =
      (match Fin.decodeSigma ι.nctors ⟨count, by omega⟩ with
      | ⟨t, c⟩ => do
        let Γ ← Metalean.Frontend.leanCaseBinders I η ls mo count (by omega)
        let ty ← Metalean.Frontend.leanCaseType I η ls
          (fun param => Metalean.Expr.var (param.castLE (by omega)))
          (fun t => Metalean.Expr.var ⟨ι.nparams + t.val, by omega⟩) t c (mo t c)
        pure (Γ.snoc ty)) := rfl
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- `leanCaseBinders` (`ML Frontend/Translate.lean:156`) commutes with universe instantiation. -/
theorem leanCaseBinders_instL {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Metalean.Level ℓ)
    (mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat) (ls' : Fin ℓ → Metalean.Level ℓ') :
    ∀ (count : Nat) (h : count ≤ Fin.sum ι.nctors) {Γ},
      Metalean.Frontend.leanCaseBinders I η ls mo count h = .ok Γ →
      Metalean.Frontend.leanCaseBinders I η ls{ls'} mo count h = .ok Γ{ls'}
  | 0, h, Γ, hΓ => by cases hΓ; rfl
  | count + 1, h, Γ, hΓ => by
    rw [leanCaseBinders_succ] at hΓ ⊢
    rcases hd : Fin.decodeSigma ι.nctors ⟨count, by omega⟩ with ⟨t, c⟩
    rw [hd] at hΓ
    dsimp only at hΓ ⊢
    obtain ⟨Γ₀, h₀, hΓ⟩ := except_bind_eq_ok hΓ
    obtain ⟨ty, hty, hΓ⟩ := except_bind_eq_ok hΓ
    cases hΓ
    rw [leanCaseBinders_instL I η ls mo ls' count (by omega) h₀]
    have : Metalean.Frontend.leanCaseType I η ls{ls'}
        (fun param => Metalean.Expr.var (param.castLE (by omega)))
        (fun t => Metalean.Expr.var ⟨ι.nparams + t.val, by omega⟩) t c (mo t c) = .ok ty{ls'} :=
      leanCaseType_instL I η ls _ _ t c (mo t c) ls' hty
    rw [this]
    rfl
end

section
open Lean
open Metalean (InstLevel Ctx Expr IndSig Inductive)
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}
/-- `recrTerm` (`ML Frontend/Translate.lean:171`) commutes with universe instantiation. -/
theorem recrTerm_instL {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Metalean.Level ℓ)
    (l : Metalean.Level ℓ) (mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat)
    {t₀ : Metalean.Expr ζ ℓ 0} (ls' : Fin ℓ → Metalean.Level ℓ')
    (h : Metalean.Frontend.recrTerm I η s ls l mo = .ok t₀) :
    Metalean.Frontend.recrTerm I η s ls{ls'} l{ls'} mo = .ok t₀{ls'} := by
  unfold Metalean.Frontend.recrTerm at h ⊢
  obtain ⟨cs, hcs, h⟩ := except_bind_eq_ok h
  rw [leanCaseBinders_instL I η ls mo ls' _ _ hcs]
  dsimp only at h
  obtain ⟨m, hm⟩ : ∃ m, Fin.mapM (m := Option)
      (α := fun t => (c : Fin (ι.nctors t)) → Metalean.Expr ζ ℓ (ι.recrEnd s))
      (fun t => Fin.mapM (m := Option) (α := fun _ => Metalean.Expr ζ ℓ (ι.recrEnd s)) fun c =>
        (Metalean.Frontend.wrapCase I η ls
          (fun p => .var (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
          (fun t => .var (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) t c (mo t c)
          (.var (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve)).toOption) = m := ⟨_, rfl⟩
  rw [hm] at h
  rcases m with _ | minsB
  · cases h
  dsimp only at h
  cases h
  have hw : ∀ t c, Metalean.Frontend.wrapCase I η ls
      (fun p => .var (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
      (fun t => .var (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) t c (mo t c)
      (.var (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve) = .ok (minsB t c) :=
    fun t c => toOption_eq_some (mapM_option_eq_some (mapM_option_eq_some hm t) c)
  dsimp only
  rw [mapM_option_of_eq_some (g := fun t c => (minsB t c){ls'})
    (f := fun t => Fin.mapM (m := Option) (α := fun _ => Metalean.Expr ζ ℓ' (ι.recrEnd s)) fun c =>
        (Metalean.Frontend.wrapCase I η ls{ls'}
          (fun p => .var (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
          (fun t => .var (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) t c (mo t c)
          (.var (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve)).toOption) fun t =>
    mapM_option_of_eq_some fun c =>
      congrArg Except.toOption (wrapCase_instL _ _ _ _ _ _ _ _ ls' (hw t c))]
  show Except.ok _ = Except.ok _
  congr 1
  simp only [Metalean.Ctx.lam_instL, Metalean.Ctx.inst_snoc, Metalean.Ctx.instL_append,
    Metalean.Ctx.instL_instL, ML.Inductive.motiveBinders_instL,
    Metalean.Inductive.indexTele_instL, Metalean.Expr.inst_recr, Metalean.Expr.inst_ind,
    Metalean.Expr.wkN_instL, Metalean.InstLevel.inst_tuple, Metalean.Expr.inst_var]
end

section
open Lean CategoryTheory
/-- `Fin.mapM` in `Option` commutes with mapping the results. -/
theorem Fin.mapM_option_map {k : Nat} {α β : Fin k → Type} (f : (i : Fin k) → Option (α i))
    (g : (i : Fin k) → α i → β i) :
    (Fin.mapM (m := Option) (α := β) fun i => (f i).map (g i)) =
      (Fin.mapM (m := Option) (α := α) f).map fun h i => g i (h i) := by
  induction k with
  | zero => simp [Fin.mapM]; funext i; exact i.elim0
  | succ k ih =>
    simp only [Fin.mapM]
    rw [ih (α := fun i => α i.succ) (β := fun i => β i.succ) (fun i => f i.succ) fun i => g i.succ]
    cases f 0 <;> cases Fin.mapM (m := Option) (α := fun i => α i.succ) (fun i => f i.succ) <;>
      first
      | rfl
      | (show some _ = some _
         congr 1; funext i
         match i with
         | ⟨0, _⟩ => rfl
         | ⟨j + 1, _⟩ => rfl)
end

section
open Lean CategoryTheory
variable {ζ₁ ζ₂ : Metalean.Sigs}
/-- Partial renaming commutes with weakening along the environment. -/
theorem rename?_map (pre : ζ₁ ⟶ ζ₂) {ℓ m n : Nat} (e : Metalean.Expr ζ₁ ℓ m)
    (ρ : Fin m → Option (Fin n)) :
    (e.map pre).rename? ρ = (e.rename? ρ).map (·.map pre) := by
  induction e generalizing n with
  | var v => simp [Metalean.Expr.rename?]; cases ρ v <;> rfl
  | _ => simp [Metalean.Expr.rename?, Fin.mapM_option_map, Option.bind_map, Option.map_bind,
      Function.comp_def, *]
end

section
open Lean CategoryTheory
variable {ζ₁ ζ₂ : Metalean.Sigs}
/-- One step of `Ctx.permuteAux?` (definitional). -/
theorem permuteAux?_succ_wk {ζ : Metalean.Sigs} {ℓ a b k : Nat} (hb : b = a + k)
    (π πinv : Fin k → Option (Fin k)) (Δ : Metalean.Ctx ζ ℓ a b) (j : Nat) (hj : j + 1 ≤ k) :
    Metalean.Ctx.permuteAux? hb π πinv Δ (j + 1) hj =
      (do
        let Γ ← Metalean.Ctx.permuteAux? hb π πinv Δ j (by omega)
        let o ← π ⟨j, by omega⟩
        let t := Δ.entry (p := a + o.val) (by omega) (by omega)
        let t' ← t.rename? (Metalean.Ctx.permuteMap? a j πinv o)
        some (Γ.snoc t')) :=
  rfl
end

section
open Lean CategoryTheory
variable {ζ₁ ζ₂ : Metalean.Sigs}
/-- Permuting a telescope commutes with weakening along the environment. -/
theorem permuteAux?_map (pre : ζ₁ ⟶ ζ₂) {ℓ a b k : Nat} (hb : b = a + k)
    (π πinv : Fin k → Option (Fin k)) (Δ : Metalean.Ctx ζ₁ ℓ a b) (j : Nat) (hj : j ≤ k) :
    Metalean.Ctx.permuteAux? hb π πinv (Δ.map pre) j hj =
      (Metalean.Ctx.permuteAux? hb π πinv Δ j hj).map (·.map pre) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [permuteAux?_succ_wk, permuteAux?_succ_wk, ih (by omega)]
    rcases Metalean.Ctx.permuteAux? hb π πinv Δ j (by omega) with _ | Γ
    · rfl
    · simp [Option.bind_map, Option.map_bind, Function.comp_def, ← Metalean.Ctx.entry_map,
        rename?_map]
end

section
open Lean CategoryTheory
variable {ζ₁ ζ₂ : Metalean.Sigs}
/-- `Ctx.permute?` commutes with weakening along the environment. -/
theorem permute?_map (pre : ζ₁ ⟶ ζ₂) {ℓ a b k : Nat} (hb : b = a + k)
    (π πinv : Fin k → Option (Fin k)) (Δ : Metalean.Ctx ζ₁ ℓ a b) :
    Metalean.Ctx.permute? hb π πinv (Δ.map pre) =
      (Metalean.Ctx.permute? hb π πinv Δ).map (·.map pre) :=
  permuteAux?_map pre hb π πinv Δ k le_rfl
end

section
open Lean CategoryTheory
variable {ζ₁ ζ₂ : Metalean.Sigs}
open Metalean in
/-- `indTerm` commutes with weakening along the environment. -/
theorem indTerm_map (pre : ζ₁ ⟶ ζ₂) {ι : IndSig} {ℓ : Nat} (I : Inductive ζ₁ ι)
    (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) :
    (Frontend.indTerm I η s ls).map pre = Frontend.indTerm (I.map pre) (η.map pre) s ls := by
  delta Frontend.indTerm
  simp [Inductive.argTele, Inductive.map]
end

section
open Lean CategoryTheory
variable {ζ₁ ζ₂ : Metalean.Sigs}
/-- A bind into `some` is a map. -/
theorem option_bind_some {α β : Type} (o : Option α) (f : α → β) :
    (o >>= fun a => some (f a)) = o.map f := by
  cases o <;> rfl
end

section
open Lean CategoryTheory
variable {ζ₁ ζ₂ : Metalean.Sigs}
/-- The field variables of `ctorTerm`, as a map of the field order's inverse. -/
theorem fieldVars_eq {ζ : Metalean.Sigs} {ℓ m k p : Nat} (πi : Fin k → Option (Fin k))
    (g : Fin m → Fin k) :
    (Fin.mapM (m := Option) fun f => do
      let j ← πi (g f)
      some (Metalean.Expr.var ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ :
        Metalean.Expr ζ ℓ (p + k))) =
      (Fin.mapM (m := Option) fun f => πi (g f)).map
        fun h f => Metalean.Expr.var ⟨p + (h f).val, Nat.add_lt_add_left (h f).isLt p⟩ := by
  simp only [option_bind_some, Fin.mapM_option_map]
end

section
open Lean CategoryTheory
variable {ζ₁ ζ₂ : Metalean.Sigs}
open Metalean in
/-- `ctorTerm` commutes with weakening along the environment. -/
theorem ctorTerm_map (pre : ζ₁ ⟶ ζ₂) {ι : IndSig} {ℓ : Nat} (I : Inductive ζ₁ ι)
    (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) (mo : List Nat) :
    Frontend.ctorTerm (I.map pre) (η.map pre) s c ls mo =
      (Frontend.ctorTerm I η s c ls mo).map (·.map pre) := by
  delta Frontend.ctorTerm
  dsimp only
  cases Frontend.orderMaps? mo ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) with
  | none => rfl
  | some pp =>
    obtain ⟨π, πi⟩ := pp
    have hf : ((I.map pre).ctors s c).fieldTele (η.map pre) ls (fun p => Expr.var p) =
        ((I.ctors s c).fieldTele η ls (fun p => Expr.var p)).map pre := by
      rw [Ctor.fieldTele_map]; rfl
    dsimp only
    rw [hf, permute?_map]
    cases Ctx.permute? _ π πi ((I.ctors s c).fieldTele η ls (fun p => Expr.var p)) with
    | none => rfl
    | some f' =>
      dsimp only
      rw [fieldVars_eq, fieldVars_eq, fieldVars_eq, fieldVars_eq]
      cases Fin.mapM (m := Option) fun f => πi (Fin.castAdd (ι.ctors s c).nrecFields f) with
      | none => rfl
      | some h1 =>
        cases Fin.mapM (m := Option) fun r => πi (Fin.natAdd (ι.ctors s c).nfields r) with
        | none => rfl
        | some h2 =>
          show Except.ok _ = Except.ok _
          congr 1
          simp [Inductive.map]
end

section
open Lean
open Metalean (WHRed WHRedS)
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {ℓ : Nat}
namespace TrApps
/-- Application to two lists in turn. -/
theorem appList_append {n : Nat} (e : Metalean.Expr ζ ℓ n) (l₁ l₂ : List (Metalean.Expr ζ ℓ n)) :
    e.appList (l₁ ++ l₂) = (e.appList l₁).appList l₂ :=
  List.foldl_append ..
end TrApps
end

section
open Lean
open Metalean (WHRed WHRedS)
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {ℓ : Nat}
namespace TrApps
/-- A list with at least `K` entries is its first `K` entries followed by the rest. -/
theorem ofFn_take {α : Type} (args : List α) (K : Nat) (h : K ≤ args.length) :
    args = List.ofFn (fun i : Fin K => args[i.val]) ++ args.drop K := by
  conv => lhs; rw [← List.take_append_drop K args]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro i h₁ h₂
  simp
end TrApps
end

section
open Lean
open Metalean (WHRed WHRedS)
open TrApps
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {ℓ : Nat}
variable {lps : List Name}
/-- The inverse map of `orderMaps?` (`ML Frontend/Translate.lean:73`) reads the order. -/
theorem orderMaps_inv {mo : List Nat} {k : Nat} {π πinv : Fin k → Option (Fin k)}
    (h : Metalean.Frontend.orderMaps? mo k = some (π, πinv)) :
    mo.length = k ∧ ∀ o j, πinv o = some j → mo[o.val]? = some j.val := by
  unfold Metalean.Frontend.orderMaps? at h
  split at h
  · rename_i hl
    cases h
    refine ⟨hl, fun o j hj => ?_⟩
    simp only [Option.bind_eq_some_iff] at hj
    obtain ⟨j', hj', hj⟩ := hj
    split at hj
    · cases hj; exact hj'
    · cases hj
  · cases h
end

section
open Lean
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace InstPre
/-- The head and the arguments of a typed application spine are typed. -/
theorem appList_inv {n : Nat} {R : Ctx ζ ℓ 0 n} :
    ∀ {f : Expr ζ ℓ n} {as : List (Expr ζ ℓ n)} {T : Expr ζ ℓ n}, E[R] ⊢ f.appList as : T →
      (∃ F, E[R] ⊢ f : F) ∧ ∀ a ∈ as, ∃ A, E[R] ⊢ a : A
  | _, [], _, h => ⟨⟨_, h⟩, by simp⟩
  | _, a :: as, _, h => by
    obtain ⟨⟨F, hf⟩, has⟩ := appList_inv (as := as) h
    obtain ⟨A, B', hf', ha, -⟩ := hf.app_inv
    refine ⟨⟨_, hf'⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, ha⟩
    · exact has x hx
end InstPre
end

section
open Lean
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace InstPre
/-- A typed λ-telescope: the extended context is well formed and the body is typed. -/
theorem ctxLam_inv {m : Nat} {R : Ctx ζ ℓ 0 m} (hR : E[R] ⊢ ok) :
    ∀ {m' : Nat} (Θ : Ctx ζ ℓ m m') {body : Expr ζ ℓ m'} {T : Expr ζ ℓ m}, E[R] ⊢ Θ.lam body : T →
      E[R ++ Θ] ⊢ ok ∧ ∃ T', E[R ++ Θ] ⊢ body : T'
  | _, .nil, _, _, h => ⟨hR, _, h⟩
  | _, .snoc Θ A, body, _, h => by
    obtain ⟨hΘ, _, hl⟩ := ctxLam_inv hR Θ (body := .lam A body) h
    obtain ⟨B, -, hb, hT⟩ := hl.lam_inv
    obtain ⟨_, hfa⟩ := hT.right
    obtain ⟨_, _, hA, -, -⟩ := hfa.forallE_ty_inv
    exact ⟨.snoc hΘ ⟨_, hA⟩, _, hb⟩
end InstPre
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- A closed λ-telescope, weakened into a context and applied to arguments that are
definitionally equal to a well-typed substitution for its binders, is definitionally equal to
its body under the substitution. -/
theorem closed_lam_apps {n : Nat} {R : Ctx ζ ℓ 0 n} :
    ∀ {k : Nat} (Θ : Ctx ζ ℓ 0 k) {body T : Expr ζ ℓ k} {xs₁ xs₂ : Fin k → Expr ζ ℓ n},
      E[Θ] ⊢ ok → E[Θ] ⊢ body : T → E[R] ⊢ xs₁ ≡ xs₂ ⊣ Θ →
      E[R] ⊢ (Θ.lam body).wkClosed.apps xs₂ ≡ body.subst xs₁ : T.subst xs₁
  | 0, .nil, body, T, xs₁, xs₂, _, hb, _ => by
    simp only [Expr.apps_zero, Expr.subst_closed]
    exact hb.wkClosed
  | k + 1, .snoc Θ A, body, T, xs₁, xs₂, hΘ, hb, hxs => by
    have hΘ' : E[Θ] ⊢ ok := Tele.Forall.init hΘ
    obtain ⟨u, hA⟩ := Tele.Forall.last hΘ
    have ⟨_, hT⟩ := hb.regular
    have hlam : E[Θ] ⊢ .lam A body : .forallE A T := .lamDF hA hT hT hb hb
    have hsx : ∀ xs : Fin (k + 1) → Expr ζ ℓ n,
        Subst.extend (fun i : Fin k => xs i.castSucc) (xs (Fin.last k)) = xs :=
      fun xs => Fin.snoc_init_self xs
    have hinit : E[R] ⊢ (fun i : Fin k => xs₁ i.castSucc) ≡ (fun i : Fin k => xs₂ i.castSucc) ⊣ Θ :=
      fun v => by
        have h := hxs v.castSucc
        rw [Ctx.get_castSucc, ← hsx xs₁, Expr.wk_subst_extend] at h
        simpa using h
    have ih := closed_lam_apps Θ hΘ' hlam hinit
    have hx : E[R] ⊢ xs₂ (Fin.last k) ≡ xs₁ (Fin.last k) :
        A.subst fun i : Fin k => xs₁ i.castSucc := by
      have h := hxs (Fin.last k)
      rw [Ctx.get_last, ← hsx xs₁, Expr.wk_subst_extend] at h
      simpa using h.symm
    have hinitL : E[R] ⊢ (fun i : Fin k => xs₁ i.castSucc) ⊣ Θ := SubstEq.left hinit
    have hAσ := hA.substitution hinitL
    have hlift := SubstWF.lift ⟨u, hA⟩ hinitL
    have hTσ := hT.substitution hlift
    have hbσ := hb.substitution hlift
    have happ := Defeq.appDF hAσ hTσ ih hx (hTσ.inst_congr hx)
    have hbeta := Defeq.beta hAσ hTσ hbσ hx.right (hTσ.inst_congr hx.right)
      (hbσ.inst_congr hx.right)
    have hty := hTσ.inst_congr hx
    rw [Expr.inst_subst_lift, Expr.inst_subst_lift, hsx] at hbeta
    rw [Expr.inst_subst_lift, Expr.inst_subst_lift, hsx] at hty
    rw [Expr.inst_subst_lift] at happ
    rw [Expr.apps_last]
    exact (TypeEq.ofDefEq hty).conv happ |>.trans hbeta
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- Substitution by the identity leaves a telescope unchanged. -/
theorem substN_id {m k : Nat} (Δ : Ctx ζ ℓ m (m + k)) : Δ.substN Subst.id k = Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih => simp only [Ctx.substN, Subst.liftN_id, Expr.subst_id, ih]
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- The telescope of `indTerm`: the parameters, then the indices over the parameters' variables. -/
theorem argTele_eq {ι : IndSig} (I : Inductive ζ ι) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) :
    (I.argTele s){ls} = I.params{ls} ++ I.indexTele ls s Subst.id := by
  rw [Inductive.argTele, Ctx.instL_append, Inductive.indexTele, substN_id]
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- `indTerm` applied to the arguments of a typed inductive-type node is definitionally equal to
the node. -/
theorem indEta_defeq (hE : EnvWF E) {n : Nat} {R : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (ht : E[R] ⊢ .ind η s ls ps is : T) :
    ∃ U, E[R] ⊢ (Frontend.indTerm (E.get η).block η s ls).wkClosed.apps (Fin.append ps is) ≡
      .ind η s ls ps is : U := by
  have hB := (hE.entryWF η).block
  obtain ⟨hps, his⟩ := Defeq.ind_typed hE ht
  have hσ : E[R] ⊢ Fin.append ps is ⊣ ((E.get η).block.argTele s){ls} :=
    (Inductive.indexSubstEq hps his).left
  have hP : E[(E.get η).block.params{ls}] ⊢ ok := hB.paramClosedWF ls
  have hvars (p : Fin ι.nparams) : E[(E.get η).block.params{ls}] ⊢ Expr.var p :
      (E.get η).block.paramType ls Expr.var p := by
    simpa using hP.var p
  have hm := hB.motiveTele (s := s) hP hvars
  have hidx : TeleWF E (fun _ => True) _ _ := Tele.Forall.init hm
  obtain ⟨u, _, hbody⟩ := Tele.Forall.last hm
  have hΘ : E[((E.get η).block.argTele s){ls}] ⊢ ok := by
    rw [argTele_eq]; exact hidx.appendCtxWF hP
  rw [argTele_eq] at hσ hΘ
  have hb' : E[(E.get η).block.params{ls} ++ (E.get η).block.indexTele ls s Subst.id] ⊢
      (.ind η s ls (fun p => .var ⟨p.val, by omega⟩)
        fun i => .var ⟨ι.nparams + i.val, by omega⟩ : Expr ζ ℓ (ι.nparams + ι.nindices s)) :
      .sort u := by
    convert hbody using 2
    all_goals first
      | rfl
      | funext p; simp [Expr.wkN_eq_rename]; rfl
  unfold Frontend.indTerm
  simp only [argTele_eq]
  have hc := closed_lam_apps _ hΘ hb' hσ
  have heq : (Expr.ind η s ls (fun p => .var ⟨p.val, by omega⟩)
      (fun i => .var ⟨ι.nparams + i.val, by omega⟩) :
        Expr ζ ℓ (ι.nparams + ι.nindices s)).subst (Fin.append ps is) = .ind η s ls ps is := by
    simp only [Expr.subst]
    congr 1 <;> funext i
    · exact Fin.append_left ps is i
    · exact Fin.append_right ps is i
  rw [heq] at hc
  exact ⟨_, hc⟩
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- `liftMap?` (`ML Frontend/Rename.lean:17`) preserves the agreement of a partial renaming with two
substitutions under one binder. -/
theorem liftMap?_ok {m n k : Nat} {ρ : Fin m → Option (Fin n)} {σ : Subst ζ ℓ m k}
    {τ : Subst ζ ℓ n k} (hρ : ∀ v w, ρ v = some w → τ w = σ v) :
    ∀ v w, liftMap? ρ v = some w → τ.lift w = σ.lift v := by
  intro v w h
  simp only [liftMap?] at h
  split at h
  · rename_i hv
    obtain ⟨w₀, hw₀, rfl⟩ := Option.map_eq_some_iff.mp h
    have : v = (⟨v.val, hv⟩ : Fin m).castSucc := Fin.ext rfl
    rw [this, Subst.lift_castSucc, Subst.lift_castSucc, hρ _ _ hw₀]
  · rename_i hv
    cases h
    have : v = Fin.last m := Fin.ext (by have := v.isLt; simp; omega)
    rw [this, Subst.lift_last, Subst.lift_last]
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- Partial renaming is substitution: when `e.rename? ρ = some e'` (`ML Frontend/Rename.lean:22`) and
`τ (ρ v) = σ v` wherever `ρ` is defined, `e'.subst τ = e.subst σ`. -/
theorem rename?_subst : ∀ {m n k : Nat} (e : Expr ζ ℓ m) {ρ : Fin m → Option (Fin n)}
    {σ : Subst ζ ℓ m k} {τ : Subst ζ ℓ n k} {e' : Expr ζ ℓ n},
    (∀ v w, ρ v = some w → τ w = σ v) → e.rename? ρ = some e' → e'.subst τ = e.subst σ := by
  intro m n k e
  induction e generalizing n k with
  | var v =>
    intro ρ σ τ e' hρ h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Expr.subst, hρ v w hw]
  | sort l => intro ρ σ τ e' hρ h; cases h; rfl
  | const η ls => intro ρ σ τ e' hρ h; cases h; rfl
  | ind η s ls ps is ihp ihi =>
    intro ρ σ τ e' hρ h
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨gp, hp, gi, hi, rfl⟩ := h
    simp only [Expr.subst]
    congr 1
    · funext p; exact ihp p hρ (mapM_option_eq_some hp p)
    · funext i; exact ihi i hρ (mapM_option_eq_some hi i)
  | ctor η s c ls ps fds recFds ihp ihf ihr =>
    intro ρ σ τ e' hρ h
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨gp, hp, gf, hf, gr, hr, rfl⟩ := h
    simp only [Expr.subst]
    congr 1
    · funext p; exact ihp p hρ (mapM_option_eq_some hp p)
    · funext i; exact ihf i hρ (mapM_option_eq_some hf i)
    · funext i; exact ihr i hρ (mapM_option_eq_some hr i)
  | recr η s ls l ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
    intro ρ σ τ e' hρ h
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨gp, hp, gm, hm, gmin, hmin, gi, hi, gmaj, hmaj, rfl⟩ := h
    simp only [Expr.subst]
    congr 1
    · funext p; exact ihp p hρ (mapM_option_eq_some hp p)
    · funext i; exact ihm i hρ (mapM_option_eq_some hm i)
    · funext t c
      have h1 := mapM_option_eq_some hmin t
      exact ihmin t c hρ (mapM_option_eq_some h1 c)
    · funext i; exact ihi i hρ (mapM_option_eq_some hi i)
    · exact ihmaj hρ hmaj
  | quot η l α r iha ihr =>
    intro ρ σ τ e' hρ h
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, r', hr', rfl⟩ := h
    simp only [Expr.subst, iha hρ ha, ihr hρ hr']
  | quotMk η l α r x iha ihr ihx =>
    intro ρ σ τ e' hρ h
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, r', hr', x', hx', rfl⟩ := h
    simp only [Expr.subst, iha hρ ha, ihr hρ hr', ihx hρ hx']
  | quotLift η l₁ l₂ α r β f h x iha ihr ihb ihf ihh ihx =>
    intro ρ σ τ e' hρ hh
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hh
    obtain ⟨a, ha, r', hr', b', hb', f', hf', h', hh', x', hx', rfl⟩ := hh
    simp only [Expr.subst, iha hρ ha, ihr hρ hr', ihb hρ hb', ihf hρ hf', ihh hρ hh', ihx hρ hx']
  | quotInd η l α r β f x iha ihr ihb ihf ihx =>
    intro ρ σ τ e' hρ h
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, r', hr', b', hb', f', hf', x', hx', rfl⟩ := h
    simp only [Expr.subst, iha hρ ha, ihr hρ hr', ihb hρ hb', ihf hρ hf', ihx hρ hx']
  | app f a ihf iha =>
    intro ρ σ τ e' hρ h
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', rfl⟩ := h
    simp only [Expr.subst, ihf hρ hf', iha hρ ha']
  | lam A b ihA ihb =>
    intro ρ σ τ e' hρ h
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨A', hA', b', hb', rfl⟩ := h
    simp only [Expr.subst, ihA hρ hA', ihb (liftMap?_ok hρ) hb']
  | forallE A b ihA ihb =>
    intro ρ σ τ e' hρ h
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨A', hA', b', hb', rfl⟩ := h
    simp only [Expr.subst, ihA hρ hA', ihb (liftMap?_ok hρ) hb']
  | letE T v b ihT ihv ihb =>
    intro ρ σ τ e' hρ h
    simp only [Expr.rename?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨T', hT', v', hv', b', hb', rfl⟩ := h
    simp only [Expr.subst, ihT hρ hT', ihv hρ hv', ihb (liftMap?_ok hρ) hb']
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- The entries of a permuted telescope (`Ctx.permuteAux?`, `ML Frontend/Rename.lean:65`): entry `j`
is the renamed entry `π j` of the original telescope. -/
theorem permuteAux?_entry {a b k : Nat} (hb : b = a + k) (π πinv : Fin k → Option (Fin k))
    (Δ : Ctx ζ ℓ a b) : ∀ (J : Nat) (hJ : J ≤ k) {Γ : Ctx ζ ℓ a (a + J)},
    Ctx.permuteAux? hb π πinv Δ J hJ = some Γ → ∀ (j : Nat) (hj : j < J),
    ∃ o : Fin k, π ⟨j, by omega⟩ = some o ∧
      (Δ.entry (p := a + o.val) (by omega) (by omega)).rename? (Ctx.permuteMap? a j πinv o) =
        some (Γ.entry (p := a + j) (by omega) (by omega))
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | J + 1, hJ, Γ, h, j, hj => by
    rw [permuteAux?_succ] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨Γ₀, h0, o, ho, t', ht', rfl⟩ := h
    by_cases hjJ : j = J
    · subst hjJ
      exact ⟨o, ho, by rw [Ctx.entry_snoc_self]; exact ht'⟩
    · obtain ⟨o', ho', h'⟩ := permuteAux?_entry hb π πinv Δ J (by omega) h0 j (by omega)
      exact ⟨o', ho', by rw [Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]; exact h'⟩
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- The maps of `orderMaps?` (`ML Frontend/Translate.lean:73`) are inverse where the first is
defined. -/
theorem orderMaps?_inv {mo : List Nat} {k : Nat} {π πinv : Fin k → Option (Fin k)}
    (h : Frontend.orderMaps? mo k = some (π, πinv)) {j o : Fin k} (hj : π j = some o) :
    πinv o = some j := by
  unfold Frontend.orderMaps? at h
  split at h
  · cases h
    simp only [Option.bind_eq_some_iff] at hj ⊢
    obtain ⟨o', ho', hlt⟩ := hj
    split at hlt
    · cases hlt
      refine ⟨j.val, ?_, by simp⟩
      obtain ⟨hl, heq, -⟩ := List.idxOf?_eq_some_iff.mp ho'
      simp [List.getElem?_eq_getElem hl, heq]
    · cases hlt
  · cases h
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- The arguments of a typed constructor node are a well-typed substitution for the parameters and
the field telescope in Metalean's order (`Ctor.fieldTele`, `ML Syntax/Inductive/Ctor.lean:245`),
by `Defeq.ctor_typed` (`ML Typing/Env.lean:196`). -/
theorem ctor_fieldSubst (hE : EnvWF E) {n : Nat} {R : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (ht : E[R] ⊢ .ctor η s c ls ps fds recFds : T) :
    E[R] ⊢ Fin.append (Fin.append ps fds) recFds ⊣
      (E.get η).block.params{ls} ++
        ((E.get η).block.ctors s c).fieldTele η ls (fun p => .var p) := by
  obtain ⟨hps, hfds, hrec⟩ := Defeq.ctor_typed hE ht
  intro v
  rw [Ctor.fieldTele, ← Tele.append_assoc]
  cases v using Fin.addCases with
  | left v =>
    rw [Ctx.get_append, Fin.append_left, Expr.wkN_subst_append]
    have hO : ((E.get η).block.ctors s c).ordinaryFieldTele η ls (fun p => .var p) =
        ((E.get η).block.ctors s c).ordinaryTele{ls} := by
      simp only [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux]
      exact SatTyped.substN_id _
    rw [hO, ← Ctx.instL_append]
    exact Ctor.forall_ordinarySubst (ps₂ := ps) (fds₂ := fds) (motive := fun a _ T => E[R] ⊢ a : T) le_rfl hps
      (fun f => by simpa [Ctor.ordinaryFieldExpr] using hfds f) v
  | right r =>
    rw [Ctor.recursiveFieldTeleAux, Ctx.get_append_ofTypes, Fin.append_right,
      Expr.wkN_subst_append]
    convert hrec r using 1
    simp only [RecField.instantiatedType_subst, Ctor.recursiveFieldExpr, Fin.castLE_refl]
    congr 1
    · funext i; simp
    · funext v; cases v using Fin.addCases <;> simp [Subst.comp, Expr.boundVars]
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- A nested `Fin.append` at an index past its first block. -/
theorem append_append_natAdd {α : Type} {a b c : Nat} (x : Fin a → α) (y : Fin b → α)
    (z : Fin c → α) (o : Fin (b + c)) (h : a + o.val < a + b + c) :
    Fin.append (Fin.append x y) z ⟨a + o.val, h⟩ = Fin.append y z o := by
  cases o using Fin.addCases with
  | left f =>
    have : (⟨a + (Fin.castAdd c f).val, h⟩ : Fin (a + b + c)) =
        Fin.castAdd c (Fin.natAdd a f) := Fin.ext rfl
    rw [this, Fin.append_left, Fin.append_right, Fin.append_left]
  | right r =>
    have : (⟨a + (Fin.natAdd b r).val, h⟩ : Fin (a + b + c)) = Fin.natAdd (a + b) r :=
      Fin.ext (by simp; omega)
    rw [this, Fin.append_right, Fin.append_right]
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- A nested `Fin.append` at an index inside its first block. -/
theorem append_append_lt {α : Type} {a b c : Nat} (x : Fin a → α) (y : Fin b → α)
    (z : Fin c → α) (v : Nat) (h : v < a + b + c) (hv : v < a) :
    Fin.append (Fin.append x y) z ⟨v, h⟩ = x ⟨v, hv⟩ := by
  have : (⟨v, h⟩ : Fin (a + b + c)) = Fin.castAdd c (Fin.castAdd b ⟨v, hv⟩) := Fin.ext rfl
  rw [this, Fin.append_left, Fin.append_left]
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF WHRed WHRedS)
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
namespace SatTyped
/-- `ctorTerm` (`ML Frontend/Translate.lean:109`), when typed in the empty context, applied to the
parameters and the fields of a typed constructor node in Lean's order, is definitionally equal to
the node: its telescope is the field telescope permuted by the order, and the fields in Lean's
order are a well-typed substitution for it (`rename?_subst`, `permuteAux?_entry`,
`ctor_fieldSubst`). -/
theorem ctorEta_defeq (hE : EnvWF E) {n : Nat} {R : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level ℓ} {order : List Nat} {t₀ T₀ : Expr ζ ℓ 0}
    (h₀ : Frontend.ctorTerm (E.get η).block η s c ls order = .ok t₀) (ht₀ : E[.nil] ⊢ t₀ : T₀)
    {ps : Fin ι.nparams → Expr ζ ℓ n} {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (ht : E[R] ⊢ .ctor η s c ls ps fds recFds : T)
    (fsF : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) → Expr ζ ℓ n)
    (hrel : ∀ (o j : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)),
      order[o.val]? = some j.val → fsF j = Fin.append fds recFds o) :
    ∃ U, E[R] ⊢ t₀.wkClosed.apps (Fin.append ps fsF) ≡ .ctor η s c ls ps fds recFds : U := by
  unfold Frontend.ctorTerm at h₀
  dsimp only at h₀
  split at h₀ <;> try cases h₀
  rename_i π πinv hπ
  split at h₀ <;> try cases h₀
  rename_i fields' hperm
  split at h₀ <;> try cases h₀
  rename_i fds₀ hfds₀
  split at h₀ <;> try cases h₀
  rename_i recFds₀ hrecFds₀
  have hinv := (orderMaps_inv hπ).2
  obtain ⟨hps, -, -⟩ := Defeq.ctor_typed hE ht
  have hmeta := ctor_fieldSubst hE ht
  obtain ⟨hΘ, B, hb⟩ := InstPre.ctxLam_inv (R := .nil) .nil _ ht₀
  rw [Tele.nil_append] at hΘ hb
  have hσ : E[R] ⊢ Fin.append ps fsF ⊣ ((E.get η).block.params{ls} ++ fields') := by
    intro v
    cases v using Fin.addCases with
    | left p =>
      rw [Ctx.get_append, Expr.wkN_subst_append, Fin.append_left, ← Ctx.get_instL,
        Inductive.paramType_eq_get_subst]
      exact hps p
    | right j =>
      rw [Fin.append_right, Ctx.get_subst _ _ _ (ι.nparams + j.val) (by omega) (by simp),
        Ctx.entry_append_right _ _ (by omega) (by omega) (by omega)]
      obtain ⟨o, ho, hren⟩ := permuteAux?_entry _ π πinv _ _ _ hperm j.val j.isLt
      have hj : (⟨j.val, j.isLt⟩ : Fin _) = j := rfl
      rw [hj] at ho
      have hoj := hinv o j (orderMaps?_inv hπ ho)
      rw [rename?_subst (σ := fun v : Fin (ι.nparams + o.val) =>
          Fin.append (Fin.append ps fds) recFds (v.castLE (by omega))) _ ?_ hren]
      · have h1 := hmeta ⟨ι.nparams + o.val, by first | omega | (simp only [Fin.val_mk] at *; omega)⟩
        rw [Ctx.get_subst _ _ _ (ι.nparams + o.val) (by first | omega | (simp only [Fin.val_mk] at *; omega)) rfl,
          Ctx.entry_append_right _ _ (by omega) (by omega) (by first | omega | (simp only [Fin.val_mk] at *; omega)),
          append_append_natAdd] at h1
        rw [hrel o j hoj]
        exact h1
      · intro v w hvw
        simp only [Ctx.permuteMap?] at hvw
        split at hvw
        · rename_i hv
          cases hvw
          have e1 : ∀ h1 h2, (Fin.castLE h1 (⟨v.val, h2⟩ : Fin (ι.nparams + j.val)) :
              Fin (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) =
                Fin.castAdd _ ⟨v.val, hv⟩ := fun _ _ => Fin.ext rfl
          rw [e1, Fin.append_left]
          exact (append_append_lt _ _ _ _ _ hv).symm
        · rename_i hv
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvw
          obtain ⟨j', hj', hw⟩ := hvw
          split at hw
          · cases hw
            have e1 : ∀ h1 h2, (Fin.castLE h1 (⟨ι.nparams + j'.val, h2⟩ :
                Fin (ι.nparams + j.val)) :
                  Fin (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) =
                  Fin.natAdd _ j' := fun _ _ => Fin.ext rfl
            rw [e1, Fin.append_right]
            have e2 : ∀ h1, (Fin.castLE h1 v : Fin (ι.nparams + (ι.ctors s c).nfields +
                (ι.ctors s c).nrecFields)) = ⟨ι.nparams + (v.val - ι.nparams), by omega⟩ :=
              fun _ => Fin.ext (by simp; omega)
            rw [e2]
            exact (hrel _ _ (hinv _ _ hj')).trans
              (append_append_natAdd ps fds recFds ⟨v.val - ι.nparams, by omega⟩ _).symm
          · cases hw
  have hc := SatTyped.closed_lam_apps _ hΘ hb hσ
  refine ⟨B.subst (Fin.append ps fsF), ?_⟩
  convert hc using 2
  simp only [Expr.subst]
  congr 1
  · funext p
    show ps p = Fin.append ps fsF ⟨p.val, _⟩
    exact (Fin.append_left ps fsF p).symm
  · funext f
    have h1 := mapM_option_eq_some hfds₀ f
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨j, hj, hf⟩ := h1
    have hf' : fds₀ f = Expr.var ⟨ι.nparams + j.val, by omega⟩ := by
      exact (Option.some.inj hf).symm
    rw [hf']
    show fds f = Fin.append ps fsF ⟨ι.nparams + j.val, _⟩
    have e : ∀ h, (⟨ι.nparams + j.val, h⟩ :
        Fin (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) =
          Fin.natAdd _ j := fun _ => rfl
    rw [e, Fin.append_right, hrel _ _ (hinv _ _ hj), Fin.append_left]
  · funext r
    have h1 := mapM_option_eq_some hrecFds₀ r
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨j, hj, hf⟩ := h1
    have hf' : recFds₀ r = Expr.var ⟨ι.nparams + j.val, by omega⟩ := by
      exact (Option.some.inj hf).symm
    rw [hf']
    show recFds r = Fin.append ps fsF ⟨ι.nparams + j.val, _⟩
    have e : ∀ h, (⟨ι.nparams + j.val, h⟩ :
        Fin (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) =
          Fin.natAdd _ j := fun _ => rfl
    rw [e, Fin.append_right, hrel _ _ (hinv _ _ hj), Fin.append_right]
end SatTyped
end

section
open Lean
open Metalean (Defeq TypeEq EnvWF)
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {ℓ : Nat}
namespace RegisterInd
/-- A λ-telescope over a typed body is typed at the Π-telescope over the body's type. -/
theorem lam_typed : ∀ {k : Nat} (Θ : Metalean.Ctx ζ ℓ 0 k) {body T : Metalean.Expr ζ ℓ k},
    E[Θ] ⊢ ok → E[Θ] ⊢ body : T → E[.nil] ⊢ Θ.lam body : Θ.pi T
  | 0, .nil, _, _, _, hb => hb
  | _ + 1, .snoc Θ A, _, _, hΘ, hb => by
    obtain ⟨_, hA⟩ := Tele.Forall.last hΘ
    obtain ⟨_, hT⟩ := hb.regular
    exact lam_typed Θ (Tele.Forall.init hΘ) (.lamDF hA hT hT hb hb)
end RegisterInd
end

section
open CategoryTheory
open Metalean
open Metalean.Inductive Metalean.Inductive.IsStructure
variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}
variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
namespace CtorInv
/-- The ι rule of a structure projection on a constructor application whose parameters `ps`
are definitionally equal to the parameters `ps₁` of its type. -/
theorem struct_proj_ctor (hst : (E.get η).block.IsStructure s c)
    (hB : InductiveWF E (E.get η).block) (hΔ : E[Δ] ⊢ ok) {ps₁ : Fin ι.nparams → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hps₁ : ∀ p, E[Δ] ⊢ ps₁ p ≡ ps p : (E.get η).block.paramType ls ps₁ p)
    (hmaj : E[Δ] ⊢ .ctor η s c ls ps fds recFds : .ind η s ls ps₁ hst.indices)
    (f : Fin (ι.ctors s c).nfields) :
    E[Δ] ⊢ hst.projTerm η ls ps₁ f (.ctor η s c ls ps fds recFds) ≡ fds f :
      hst.projType η ls ps₁ f (.ctor η s c ls ps fds recFds) := by
  have hfdsT : ∀ current, E[Δ] ⊢ fds current :
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds current := by
    have .ctor _ hps hfds _ _ := hmaj.generation
    intro current
    exact (TypeEq.ofDefEq ((hB.ctors s c).ordinaryFieldExpr_congr hB.params current hps
      fun g _ => hfds g)).conv (hfds current).right
  rw [hst.recursive_eq recFds] at hmaj ⊢
  have hpsT : ∀ p, E[Δ] ⊢ ps p : (E.get η).block.paramType ls ps p :=
    fun p => Inductive.paramType_conv hB p hps₁
  have hindT : E[Δ] ⊢ .ind η s ls ps₁ hst.indices ≡ .ind η s ls ps hst.indices typ :=
    TypeEq.ofDefEq (Defeq.indDF hps₁ hst.no_indices.elim)
  have hmaj' := hindT.conv hmaj
  have hι := hst.projTerm_ctor hB f fds hΔ hpsT hmaj' hfdsT
  have hc := hst.projTerm_congr hB f hps₁ hmaj
  have hty := hst.projType_congr hB f hps₁ hmaj
  exact hc.trans (hty.symm.conv hι)
end CtorInv
end

end CLStandalone.EP
