import LcnfProof.LBEnv.Semantics
import NaturalModel.LBEvalFuel.MachineSubst
import EraseProof.Test.LBEval

/-!
# Lemmas for relations between λ□env values and λ□ terms

A relation `R` between values and terms extends pointwise to lists by `List.Forall₂ R`. This file
proves how `List.Forall₂` behaves under length, implication, membership, indexing, append, reverse,
drop and replicate, for any two types. If every value of an environment denotes a closed term, then
the list of denoted terms is closed (`allClosed_of_forall₂`). An applied constructor determines the
constructor and its arguments (`mkApps_ctor_inj`) and differs from a term with another head
(`mkApps_ctor_ne`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.LBEvalFuel

namespace LcnfProof.LBEnv

/-- The value `v` denotes the closed λ□ term `t`. -/
inductive Repr : EVal → LBTerm → Prop
  | box : Repr .box .box
  | prim (p : PrimVal) : Repr (.prim p) (.prim p)
  /-- A closure denotes its λ with the environment substituted for the indices `1, 2, …`. -/
  | clos {ρ : List EVal} {ts : List LBTerm} {na : BinderName} {b : LBTerm} :
      List.Forall₂ Repr ρ ts → closedn (ρ.length + 1) b = true →
      Repr (.clos ρ na b) (.lambda na (substlAt 1 ts b))
  /-- A fixpoint closure denotes its fixpoint with the environment substituted below the
  `mfix.length` fixpoint binders. -/
  | cfix {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)} {idx : Nat} :
      List.Forall₂ Repr ρ ts → closednD (ρ.length + mfix.length) mfix = true →
      Repr (.cfix ρ mfix idx) (.fix (substlAtD mfix.length ts mfix) idx)
  /-- A constructor value denotes the constructor applied to what its arguments denote. -/
  | con {ind : InductiveId} {c : Nat} {vs : List EVal} {ts : List LBTerm} :
      List.Forall₂ Repr vs ts → Repr (.con ind c vs) (mkApps (.construct ind c []) ts)

/-- Induction on `Repr` with the motive on the nested `List.Forall₂` premises. -/
theorem Repr.ind {motive : (v : EVal) → (t : LBTerm) → Repr v t → Prop}
    (box : motive .box .box .box)
    (prim : ∀ p, motive (.prim p) (.prim p) (.prim p))
    (clos : ∀ {ρ : List EVal} {ts : List LBTerm} {na : BinderName} {b : LBTerm}
      (h₁ : List.Forall₂ Repr ρ ts) (h₂ : closedn (ρ.length + 1) b = true),
      List.Forall₂ (fun v t => ∃ h : Repr v t, motive v t h) ρ ts →
      motive (.clos ρ na b) (.lambda na (substlAt 1 ts b)) (.clos h₁ h₂))
    (cfix : ∀ {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)} {idx : Nat}
      (h₁ : List.Forall₂ Repr ρ ts) (h₂ : closednD (ρ.length + mfix.length) mfix = true),
      List.Forall₂ (fun v t => ∃ h : Repr v t, motive v t h) ρ ts →
      motive (.cfix ρ mfix idx) (.fix (substlAtD mfix.length ts mfix) idx) (.cfix h₁ h₂))
    (con : ∀ {ind : InductiveId} {c : Nat} {vs : List EVal} {ts : List LBTerm}
      (h₁ : List.Forall₂ Repr vs ts),
      List.Forall₂ (fun v t => ∃ h : Repr v t, motive v t h) vs ts →
      motive (.con ind c vs) (mkApps (.construct ind c []) ts) (.con h₁))
    {v : EVal} {t : LBTerm} (h : Repr v t) : motive v t h :=
  Repr.rec (motive_1 := motive)
    (motive_2 := fun vs ts _ => List.Forall₂ (fun v t => ∃ h : Repr v t, motive v t h) vs ts)
    box prim (fun h₁ h₂ ih => clos h₁ h₂ ih) (fun h₁ h₂ ih => cfix h₁ h₂ ih) (fun h₁ ih => con h₁ ih)
    .nil (fun h _ ih ihs => .cons ⟨h, ih⟩ ihs) h

theorem forall₂_length {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [forall₂_length h]

theorem forall₂_imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → List.Forall₂ S as bs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (hRS _ _ h) (forall₂_imp hRS hs)

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ b ∈ bs, ∃ a ∈ as, R a b
  | _, _, .nil, _, hb => by cases hb
  | a :: _, _, .cons h hs, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_mem_right hs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ {i : Nat} {a : α}, as[i]? = some a →
      ∃ b, bs[i]? = some b ∧ R a b
  | _, _, .nil, _, _, h => by cases h
  | _, b :: _, .cons hr _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact ⟨b, rfl, hr⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact forall₂_getElem? hs h

theorem forall₂_getElem?_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ {i : Nat} {b : β}, bs[i]? = some b →
      ∃ a, as[i]? = some a ∧ R a b
  | _, _, .nil, _, _, h => by cases h
  | a :: _, _, .cons hr _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact ⟨a, rfl, hr⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact forall₂_getElem?_right hs h

theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} {as' : List α} {bs' : List β},
      List.Forall₂ R as bs → List.Forall₂ R as' bs' → List.Forall₂ R (as ++ as') (bs ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h hs, h' => .cons h (forall₂_append hs h')

theorem forall₂_reverse {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs →
      List.Forall₂ R as.reverse bs.reverse
  | _, _, .nil => .nil
  | _, _, .cons h hs => by
    simp only [List.reverse_cons]
    exact forall₂_append (forall₂_reverse hs) (.cons h .nil)

theorem forall₂_drop {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {as : List α} {bs : List β}, List.Forall₂ R as bs →
      List.Forall₂ R (as.drop n) (bs.drop n)
  | 0, _, _, h => by simpa using h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ hs => by simpa using forall₂_drop n hs

theorem forall₂_replicate {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    ∀ n : Nat, List.Forall₂ R (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => .cons h (forall₂_replicate h n)

/-! ## Closedness -/

theorem allClosed_of_forall₂ {ρ : List EVal} {ts : List LBTerm} {P : EVal → LBTerm → Prop}
    (h : List.Forall₂ (fun v t => ∃ _ : P v t, closedn 0 t = true) ρ ts) : AllClosed ts :=
  fun t ht => by
    obtain ⟨_, _, _, h1⟩ := forall₂_mem_right h t ht
    exact h1

/-- A represented term is closed. -/
theorem Repr.closed {v : EVal} {t : LBTerm} (h : Repr v t) : closedn 0 t = true := by
  induction h using Repr.ind with
  | box => rfl
  | prim => rfl
  | clos h₁ hb ih =>
    rename_i ρ ts na b
    have hts := allClosed_of_forall₂ ih
    have e : LBTerm.lambda na (substlAt 1 ts b) = substl ts (.lambda na b) := by
      rw [substl_eq_substlAt, substlAt_lambda]
    rw [e]
    apply closedn_substl _ _ 0 hts
    simpa [← forall₂_length ih, closedn, Nat.add_comm] using hb
  | cfix h₁ hd ih =>
    rename_i ρ ts mfix idx
    have hts := allClosed_of_forall₂ ih
    have e : LBTerm.fix (substlAtD mfix.length ts mfix) idx = substl ts (.fix mfix idx) := by
      rw [substl_eq_substlAt, substlAt_fix, Nat.zero_add]
    rw [e]
    apply closedn_substl _ _ 0 hts
    simpa [← forall₂_length ih, closedn] using hd
  | con h₁ ih =>
    rename_i ind c vs ts
    have hts := allClosed_of_forall₂ ih
    exact closedn_mkApps'.mpr ⟨rfl, fun a ha => hts a ha⟩

theorem allClosed_of_repr {ρ : List EVal} {ts : List LBTerm} (h : List.Forall₂ Repr ρ ts) :
    AllClosed ts :=
  allClosed_of_forall₂ (P := Repr) (forall₂_imp (fun _ _ h => ⟨h, h.closed⟩) h)

/-! ## Finality -/

/-- `t` evaluates (unguarded) only to itself. -/
def Final (lenv : GlobalDeclarations) (t : LBTerm) : Prop :=
  ∀ t', LBEval unguardedFlags lenv t t' → t' = t

theorem isConstructApp_app {h a : LBTerm} : isConstructApp (.app h a) = isConstructApp h := rfl

theorem final_app_ctor {lenv : GlobalDeclarations} {h a : LBTerm}
    (hh : isConstructApp h = true) (fh : Final lenv h) (fa : Final lenv a) :
    Final lenv (.app h a) := by
  intro t' hev
  cases hev with
  | box h1 _ => cases fh _ h1; simp [isConstructApp, headOf] at hh
  | beta h1 _ _ => cases fh _ h1; simp [isConstructApp, headOf] at hh
  | fix h0 => simp [unguardedFlags] at h0
  | fixValue h0 => simp [unguardedFlags] at h0
  | fix' _ h1 => cases fh _ h1; simp [isConstructApp, headOf] at hh
  | construct _ _ h3 _ h5 => rw [fh _ h3, fa _ h5]
  | appCong h1 h2 h3 =>
    cases fh _ h1
    simp [hh] at h2
  | atom h0 => simp [lbAtom] at h0

theorem final_mkApps_ctor {lenv : GlobalDeclarations} :
    ∀ {h : LBTerm} {ts : List LBTerm}, isConstructApp h = true → Final lenv h →
      (∀ t ∈ ts, Final lenv t) → Final lenv (mkApps h ts)
  | _, [], _, fh, _ => fh
  | _, a :: as, hh, fh, fa =>
    final_mkApps_ctor (h := .app _ a) (ts := as) hh
      (final_app_ctor hh fh (fa a List.mem_cons_self)) (fun t ht => fa t (List.mem_cons_of_mem _ ht))

/-- A represented term evaluates only to itself. -/
theorem Repr.final {lenv : GlobalDeclarations} {v : EVal} {t : LBTerm} (h : Repr v t) :
    Final lenv t := by
  induction h using Repr.ind with
  | box => intro t' hev; cases hev with
    | atom => rfl
  | prim => intro t' hev; cases hev with
    | prim => rfl
    | atom => rfl
  | clos => intro t' hev; cases hev with
    | atom => rfl
  | cfix => intro t' hev; cases hev with
    | atom => rfl
  | con h₁ ih =>
    rename_i ind c vs ts
    refine final_mkApps_ctor (by simp [isConstructApp, headOf]) ?_ ?_
    · intro t' hev
      cases hev with
      | constructBlock h0 => simp [unguardedFlags] at h0
      | atom => rfl
    · intro t ht
      obtain ⟨_, _, _, h1⟩ := forall₂_mem_right ih t ht
      exact h1

/-! ## Inversions -/

theorem mkApps_ctor_ne {ind : InductiveId} {c : Nat} {ts : List LBTerm} {t : LBTerm}
    (ht : headOf t ≠ .construct ind c []) : mkApps (.construct ind c []) ts ≠ t := by
  intro e
  have := congrArg headOf e
  rw [headOf_mkApps] at this
  exact ht (by simpa [headOf] using this.symm)

theorem mkApps_ctor_inj {ind ind' : InductiveId} {c c' : Nat} {ts ts' : List LBTerm}
    (h : mkApps (.construct ind c []) ts = mkApps (.construct ind' c' []) ts') :
    ind = ind' ∧ c = c' ∧ ts = ts' :=
  EraseProof.Test.LBEval.mkApps_construct_inj h

theorem Repr.inv_box {v : EVal} (h : Repr v .box) : v = .box := by
  generalize e : LBTerm.box = t at h
  cases h with
  | box => rfl
  | prim => cases e
  | clos => cases e
  | cfix => cases e
  | con => exact absurd e.symm (mkApps_ctor_ne (by simp [headOf]))

theorem Repr.inv_lambda {v : EVal} {na : BinderName} {b : LBTerm} (h : Repr v (.lambda na b)) :
    ∃ ρ ts b0, v = .clos ρ na b0 ∧ List.Forall₂ Repr ρ ts ∧ closedn (ρ.length + 1) b0 = true ∧
      b = substlAt 1 ts b0 := by
  generalize e : LBTerm.lambda na b = t at h
  cases h with
  | box => cases e
  | prim => cases e
  | clos hr hb => cases e; exact ⟨_, _, _, rfl, hr, hb, rfl⟩
  | cfix => cases e
  | con => exact absurd e.symm (mkApps_ctor_ne (by simp [headOf]))

theorem Repr.inv_fix {v : EVal} {mfix : List (@FixDef LBTerm)} {idx : Nat}
    (h : Repr v (.fix mfix idx)) :
    ∃ ρ ts mfix0, v = .cfix ρ mfix0 idx ∧ List.Forall₂ Repr ρ ts ∧
      closednD (ρ.length + mfix0.length) mfix0 = true ∧ mfix = substlAtD mfix0.length ts mfix0 := by
  generalize e : LBTerm.fix mfix idx = t at h
  cases h with
  | box => cases e
  | prim => cases e
  | clos => cases e
  | cfix hr hd => cases e; exact ⟨_, _, _, rfl, hr, hd, rfl⟩
  | con => exact absurd e.symm (mkApps_ctor_ne (by simp [headOf]))

theorem Repr.inv_ctor {v : EVal} {ind : InductiveId} {c : Nat} {ts : List LBTerm}
    (h : Repr v (mkApps (.construct ind c []) ts)) :
    ∃ vs, v = .con ind c vs ∧ List.Forall₂ Repr vs ts := by
  generalize e : mkApps (.construct ind c []) ts = t at h
  cases h with
  | box => exact absurd e (mkApps_ctor_ne (by simp [headOf]))
  | prim => exact absurd e (mkApps_ctor_ne (by simp [headOf]))
  | clos => exact absurd e (mkApps_ctor_ne (by simp [headOf]))
  | cfix => exact absurd e (mkApps_ctor_ne (by simp [headOf]))
  | con hr =>
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj e
    exact ⟨_, rfl, hr⟩

/-- The head of a represented term is `□`, a primitive value, a λ, a fixpoint or a constructor;
the side condition of `appCong` fails on it. -/
theorem Repr.not_appCong {v : EVal} {t : LBTerm} (h : Repr v t) :
    (isLambdaT t || (if unguardedFlags.with_guarded_fix then isFixApp t else isFixT t) ||
      isBoxT t || isConstructApp t || isPrimApp t) = true := by
  cases h with
  | box => rfl
  | prim => simp [isPrimApp, headOf]
  | clos => rfl
  | cfix => simp [unguardedFlags, isFixT]
  | con =>
    rename_i ind c vs ts _
    have : isConstructApp (mkApps (.construct ind c []) ts) = true := by
      simp [isConstructApp, headOf_mkApps, headOf]
    simp [this]

end LcnfProof.LBEnv
