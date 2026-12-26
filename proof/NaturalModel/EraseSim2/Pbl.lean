import NaturalModel.EraseSim.Terms

/-!
# `PB` with `let`

`PBL lenv tb`: `PB` (constructor parameters of the emitted term are `□`) with a rule
for `letIn`. Decidable on the emitted program; `PB` implies it (`PB.toPBL`).
-/

namespace NaturalModel.EraseSim2

open EraseProof NaturalModel.EraseSim

/-- Left `let`-bound values that evaluate at every closing instance by values: λs, `□`,
variables, and constructors applied (within their arity) to such. -/
inductive LValL (lenv : GlobalDeclarations) : LBTerm → Prop
  | lam (na : BinderName) (b : LBTerm) : LValL lenv (.lambda na b)
  | box : LValL lenv .box
  | bvar (i : Nat) : LValL lenv (.bvar i)
  | ctor {ind : InductiveId} {c : Nat} {args : List LBTerm} {mdecl : MutualInductiveBody}
      {idecl : OneInductiveBody} {cdecl : ConstructorBody} :
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) → args.length ≤ mdecl.npars + cdecl.nargs →
      (∀ a ∈ args, LValL lenv a) → LValL lenv (mkApps (.construct ind c List.nil) args)

/-- Heads of application spines through whose arguments `SApp` may pass in any position: all
except constructors, `case`, `let` and fixpoints. -/
def strictHeadOK : LBTerm → Bool
  | .construct .. | .case .. | .letIn .. | .fix .. => false
  | _ => true

/-- `e` occurs in `b` at a position evaluated by every evaluation of `b`. -/
inductive StrictAt (e : LBTerm) : LBTerm → Prop
  | here : StrictAt e e
  | appL {f a : LBTerm} : StrictAt e f → StrictAt e (.app f a)
  | appR {f a : LBTerm} : StrictAt e a → StrictAt e (.app f a)
  | letV {na : BinderName} {v c : LBTerm} : StrictAt e v → StrictAt e (.letIn na v c)
  | caseD {ip : InductiveId × Nat} {d : LBTerm} {brs : List (List BinderName × LBTerm)} :
      StrictAt e d → StrictAt e (.case ip d brs)
  | projD {p : ProjectionInfo} {d : LBTerm} : StrictAt e d → StrictAt e (.proj p d)

/-- The function parts `f` of applications `f a` through whose argument `SApp` may pass: heads
allowed by `strictHeadOK`, and constructor spines at a field position (at least the parameters
applied). -/
def AppROK (lenv : GlobalDeclarations) (f : LBTerm) : Prop :=
  strictHeadOK (headOf f) = true ∨
    ∃ ind c l, f = mkApps (.construct ind c List.nil) l ∧ npOf lenv ind ≤ l.length

/-- The bound variable `j` at a strict position: through applications (an argument is entered only
below a function part allowed by `AppROK`) and `let`s (into the bound value when the inner local
is itself strict in the body, or into the body with the index shifted). -/
inductive SApp (lenv : GlobalDeclarations) : Nat → LBTerm → Prop
  | here (j : Nat) : SApp lenv j (.bvar j)
  | appL {j : Nat} {f a : LBTerm} : SApp lenv j f → SApp lenv j (.app f a)
  | appR {j : Nat} {f a : LBTerm} : AppROK lenv f → SApp lenv j a → SApp lenv j (.app f a)
  | letV {j : Nat} {na : BinderName} {v b : LBTerm} : SApp lenv j v → SApp lenv 0 b →
      SApp lenv j (.letIn na v b)
  | letB {j : Nat} {na : BinderName} {v b : LBTerm} : SApp lenv (j + 1) b →
      SApp lenv j (.letIn na v b)

/-- Constructor parameters in `LValL`, and `let`-bound values in `LValL` except at the top level
(`top = true`: no λ entered, not inside an argument), or when the local occurs strictly in the
body (`SApp`). -/
inductive PBL (lenv : GlobalDeclarations) : Bool → LBTerm → Prop
  | ctor {top : Bool} {ind : InductiveId} {c : Nat} {args : List LBTerm} :
      (∀ x ∈ args.take (npOf lenv ind), LValL lenv x) → (∀ x ∈ args, PBL lenv false x) →
      PBL lenv top (mkApps (.construct ind c List.nil) args)
  | app {top : Bool} {f a : LBTerm} : (∀ ind c, headOf f ≠ .construct ind c List.nil) →
      PBL lenv top f → PBL lenv false a → PBL lenv top (.app f a)
  | lambda {top : Bool} {b : LBTerm} (na : BinderName) : PBL lenv false b →
      PBL lenv top (.lambda na b)
  | letIn {top : Bool} {v b : LBTerm} (na : BinderName) : (top = true ∨ LValL lenv v ∨ SApp lenv 0 b ∨ ∃ k, v = .const k) →
      PBL lenv top v → PBL lenv top b → PBL lenv top (.letIn na v b)
  | box {top : Bool} : PBL lenv top .box
  | bvar {top : Bool} (i : Nat) : PBL lenv top (.bvar i)
  | const {top : Bool} (k : Kername) : PBL lenv top (.const k)

variable {lenv : GlobalDeclarations}

theorem PB.toPBL {t : LBTerm} (h : PB lenv t) : ∀ top, PBL lenv top t := by
  induction h with
  | ctor hpar _ ih => intro top; exact .ctor (fun x hx => by rw [hpar x hx]; exact .box) (fun x hx => ih x hx false)
  | app hh _ _ ihf iha => intro top; exact .app hh (ihf top) (iha false)
  | lambda na _ ih => intro top; exact .lambda na (ih false)
  | box => intro top; exact .box
  | bvar i => intro top; exact .bvar i
  | const k => intro top; exact .const k

theorem PBL.app_inv {top : Bool} {f a : LBTerm} (h : PBL lenv top (.app f a)) :
    PBL lenv top f ∧ PBL lenv false a := by
  generalize he : LBTerm.app f a = t at h
  cases h with
  | @ctor _ ind c args hpar hargs =>
    obtain ⟨init, rfl, rfl⟩ := mkApps_construct_eq_app he.symm
    refine ⟨.ctor (fun x hx => hpar x ?_) (fun x hx => hargs x (by simp [hx])), hargs a (by simp)⟩
    rw [List.take_append]
    exact List.mem_append_left _ hx
  | app _ hf ha => cases he; exact ⟨hf, ha⟩
  | _ => cases he

theorem PBL.lambda_inv {top : Bool} {na : BinderName} {b : LBTerm} (h : PBL lenv top (.lambda na b)) :
    PBL lenv false b := by
  generalize he : LBTerm.lambda na b = t at h
  cases h with
  | @ctor _ ind c args _ _ =>
    rcases List.eq_nil_or_concat args with rfl | ⟨init, x, rfl⟩
    · cases he
    · rw [List.concat_eq_append, es_mkApps_snoc] at he; cases he
  | lambda _ hb => cases he; exact hb
  | _ => cases he

theorem PBL.letIn_inv {top : Bool} {na : BinderName} {v b : LBTerm}
    (h : PBL lenv top (.letIn na v b)) :
    (top = true ∨ LValL lenv v ∨ SApp lenv 0 b ∨ ∃ k, v = .const k) ∧ PBL lenv top v ∧ PBL lenv top b := by
  generalize he : LBTerm.letIn na v b = t at h
  cases h with
  | @ctor _ ind c args _ _ =>
    rcases List.eq_nil_or_concat args with rfl | ⟨init, x, rfl⟩
    · cases he
    · rw [List.concat_eq_append, es_mkApps_snoc] at he; cases he
  | letIn _ hl hv hb => cases he; exact ⟨hl, hv, hb⟩
  | _ => cases he

theorem PBL.spine_inv {top : Bool} {ind : InductiveId} {c : Nat} {l : List LBTerm}
    (h : PBL lenv top (mkApps (.construct ind c List.nil) l)) :
    (∀ x ∈ l.take (npOf lenv ind), LValL lenv x) ∧ ∀ x ∈ l, PBL lenv false x := by
  generalize he : mkApps (LBTerm.construct ind c List.nil) l = t at h
  cases h with
  | ctor hpar hargs =>
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_construct_inj he.symm
    exact ⟨hpar, hargs⟩
  | @app _ f a hh _ _ =>
    exfalso
    rcases List.eq_nil_or_concat l with rfl | ⟨init, x, rfl⟩
    · cases he
    · rw [List.concat_eq_append, es_mkApps_snoc] at he
      cases he
      exact hh ind c (headOf_mkApps_construct init)
  | _ =>
    rcases List.eq_nil_or_concat l with rfl | ⟨init, x, rfl⟩
    · cases he
    · rw [List.concat_eq_append, es_mkApps_snoc] at he; cases he

end NaturalModel.EraseSim2
