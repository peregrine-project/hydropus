import CLB.Rules.Nat

open Metalean.OldSet

/-!
# Rules: `Nat`'s recursor at a constant motive

`valid_natRec`: Metalean's `recrDF` at a `Nat` head whose block is the standard one
(`natBlockE`) and whose motive is constant, `fun _ : Nat => C`. The two recursors, applied to
related minor premises, send the related numerals `k` to values related at `C`, by induction on
`k` (`natRec_rel`), given that each model's recursor computes on numerals (`NatRecHyp`: the ι rules,
which hold in Metalean's model by `Inductive.SemRules.iota` and in con-leche's by the recursor's
`RuleHolds` clause). The relation of the minor premises' types is computed from Metalean's case
telescopes: the zero case is related at `C`, the successor case sends a related numeral and a
value related at `C` to a value related at `C`.
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type v} [ConLeche.SetTheory V] {ζ : Sigs}
  (ε : Atom ζ 0 → ZFSet.{u}) (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)
  (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop)

/-- **The standard `Nat` block**: `inductive Nat | zero | succ (n : Nat)`. -/
@[reducible] def natBlockE : Inductive ζ EraseProof.natSig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors _ c := match c with
    | ⟨0, _⟩ => { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
                  targetIndices := fun i => i.elim0 }
    | ⟨1, _⟩ => { ordinary := fun f => f.elim0,
                  recursive := fun f => match f with | ⟨0, _⟩ => ⟨.nil, fun i => i.elim0⟩,
                  targetIndices := fun i => i.elim0 }

/-- A constant motive `fun _ : tm => C`. -/
def motC {n : Nat} (tm C : Expr ζ 0 n) : Expr ζ 0 n := .lam tm C.wk

theorem motC_rename {m n : Nat} (ρ : Ren m n) (tm C : Expr ζ 0 m) :
    (motC tm C).rename ρ = .lam (tm.rename ρ) ((C.rename ρ).wk) := by
  simp only [motC, ← Expr.subst_vars, Expr.subst, lift_vars]
  congr 1
  rw [Expr.subst_vars, Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom, Expr.subst_vars,
    Expr.rename_rename, Expr.rename_rename]
  congr 1
  funext v
  simp [Ren.wkFrom, Ren.comp]

/-- The relation of a constant motive at an argument, under a renaming: the relation of `C`. -/
theorem rel_app_motC {m n : Nat} (ρ : Ren m n) (δ : Fin n → Slot.{u} V) (tm C : Expr ζ 0 m)
    (a : Expr ζ 0 n) :
    rel ε A D δ (.app ((motC tm C).rename ρ) a) = fun x y =>
      x ∈ Expr.denote ε ν₀ (mlEnv δ) (.app ((motC tm C).rename ρ) a) ∧
      y ∈ˢ cden A (clEnv δ) (.app ((motC tm C).rename ρ) a) ∧ rel ε A D (δ ∘ ρ) C x y := by
  rw [motC_rename]
  funext x y
  simp only [rel, rel_wk, rel_rename]

omit [ConLeche.SetTheory V] in
theorem dml_app_motC {m n : Nat} (ρ : Ren m n) (δ : Fin n → Slot.{u} V) (tm C : Expr ζ 0 m)
    (a : Expr ζ 0 n) (ha : dml ε δ a ∈ dml ε (δ ∘ ρ) tm) :
    dml ε δ (.app ((motC tm C).rename ρ) a) = dml ε (δ ∘ ρ) C := by
  rw [motC_rename]
  show ZFSet.Aczel.app (ZFSet.Aczel.lam _ _) _ = _
  rw [ml_app_lam (show _ ∈ Expr.denote ε ν₀ (mlEnv δ) (tm.rename ρ) by
    rw [Expr.denote_rename]; exact ha), Expr.denote_wk, Expr.denote_rename]
  rfl

theorem dcl_app_motC {m n : Nat} (ρ : Ren m n) (δ : Fin n → Slot.{u} V) (tm C : Expr ζ 0 m)
    (a : Expr ζ 0 n) (ha : dcl A δ a ∈ˢ dcl A (δ ∘ ρ) tm) :
    dcl A δ (.app ((motC tm C).rename ρ) a) = dcl A (δ ∘ ρ) C := by
  rw [motC_rename]
  show SetTheory.app (lamV _ _) _ = _
  rw [app_lamV (show _ ∈ˢ cden A (clEnv δ) (tm.rename ρ) by rw [cden_rename]; exact ha), cden_wk,
    cden_rename]
  rfl

theorem motC_wk {n : Nat} (tm C : Expr ζ 0 n) : (motC tm C).wk = motC tm.wk C.wk := by
  rw [Expr.wk, Expr.wkFrom, motC_rename]
  rfl

/-- `Nat` at the head `ηN`, in any context. -/
abbrev natTyN {n : Nat} (ηN : Head ζ (.inductive EraseProof.natSig)) : Expr ζ 0 n :=
  .ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0

/-- The minor premises and the motive of a `Nat` recursion at a constant motive are typed in
both models (members of their types' values). -/
def NatRecTyped (E : Env ζ) (ηN : Head ζ (.inductive EraseProof.natSig)) {n : Nat}
    (δ : Fin n → Slot.{u} V) (ls : Fin 0 → Level 0) (l : Level 0) (ps : Fin 0 → Expr ζ 0 n)
    (C : Expr ζ 0 n)
    (mins : (s : Fin EraseProof.natSig.nsorts) → Fin (EraseProof.natSig.nctors s) → Expr ζ 0 n) :
    Prop :=
  (∀ s c, dml ε δ (mins s c) ∈
      dml ε δ ((E.get ηN).block.caseFnType ηN ls ps (fun _ => motC (natTyN ηN) C) s c) ∧
    dcl A δ (mins s c) ∈ˢ
      dcl A δ ((E.get ηN).block.caseFnType ηN ls ps (fun _ => motC (natTyN ηN) C) s c)) ∧
  dml ε δ (motC (natTyN ηN) C) ∈ dml ε δ ((E.get ηN).block.motiveType ηN ls ps l 0) ∧
  dcl A δ (motC (natTyN ηN) C) ∈ˢ dcl A δ ((E.get ηN).block.motiveType ηN ls ps l 0)

/-- **The two models' recursors at `Nat` compute on numerals** (the ι rules), at typed minor
premises and a typed constant motive: Metalean's `Inductive.SemRules.iota`, con-leche's
`RuleHolds` clause of `Nat.rec`. -/
structure NatRecHyp (E : Env ζ) (ηN : Head ζ (.inductive EraseProof.natSig)) : Prop where
  hb : (E.get ηN).block = natBlockE
  recm0 : ∀ {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins (is : Fin 0 → Expr ζ 0 n),
    NatRecTyped ε A E ηN δ ls l ps C mins →
    ε (.recr ηN 0 ls l (fun i => dml ε δ (ps i)) (fun _ => dml ε δ (motC (natTyN ηN) C))
      (fun s c => dml ε δ (mins s c)) (fun i => dml ε δ (is i)) (zm ε ηN 0)) = dml ε δ (mins 0 0)
  recm : ∀ {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins (is : Fin 0 → Expr ζ 0 n) k,
    NatRecTyped ε A E ηN δ ls l ps C mins →
    ε (.recr ηN 0 ls l (fun i => dml ε δ (ps i)) (fun _ => dml ε δ (motC (natTyN ηN) C))
      (fun s c => dml ε δ (mins s c)) (fun i => dml ε δ (is i)) (zm ε ηN (k + 1))) =
      ZFSet.Aczel.app (ZFSet.Aczel.app (dml ε δ (mins 0 1)) (zm ε ηN k))
        (ε (.recr ηN 0 ls l (fun i => dml ε δ (ps i)) (fun _ => dml ε δ (motC (natTyN ηN) C))
          (fun s c => dml ε δ (mins s c)) (fun i => dml ε δ (is i)) (zm ε ηN k)))
  recc0 : ∀ {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins (is : Fin 0 → Expr ζ 0 n),
    NatRecTyped ε A E ηN δ ls l ps C mins →
    A.recr ηN 0 (fun i => lev (ls i)) (lev l) (fun i => dcl A δ (ps i))
      (fun _ => dcl A δ (motC (natTyN ηN) C)) (fun s c => dcl A δ (mins s c))
      (fun i => dcl A δ (is i)) (zc A ηN 0) = dcl A δ (mins 0 0)
  recc : ∀ {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins (is : Fin 0 → Expr ζ 0 n) k,
    NatRecTyped ε A E ηN δ ls l ps C mins →
    A.recr ηN 0 (fun i => lev (ls i)) (lev l) (fun i => dcl A δ (ps i))
      (fun _ => dcl A δ (motC (natTyN ηN) C)) (fun s c => dcl A δ (mins s c))
      (fun i => dcl A δ (is i)) (zc A ηN (k + 1)) =
      SetTheory.app (SetTheory.app (dcl A δ (mins 0 1)) (zc A ηN k))
        (A.recr ηN 0 (fun i => lev (ls i)) (lev l) (fun i => dcl A δ (ps i))
          (fun _ => dcl A δ (motC (natTyN ηN) C)) (fun s c => dcl A δ (mins s c))
          (fun i => dcl A δ (is i)) (zc A ηN k))

variable {ε A D}

theorem rel_app_motC_id {n : Nat} (δ : Fin n → Slot.{u} V) (tm C a : Expr ζ 0 n) :
    rel ε A D δ (.app (motC tm C) a) = fun x y =>
      x ∈ Expr.denote ε ν₀ (mlEnv δ) (.app (motC tm C) a) ∧
      y ∈ˢ cden A (clEnv δ) (.app (motC tm C) a) ∧ rel ε A D δ C x y := by
  funext x y
  simp only [motC, rel, rel_wk]

/-- **The zero case**: a value related at the zero case's type is related at `C`. -/
theorem zero_minor_rel {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hb : (E.get ηN).block = natBlockE) {n : Nat} (δ : Fin n → Slot.{u} V) (C : Expr ζ 0 n)
    (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n) {a : ZFSet.{u}} {b : V}
    (h : rel ε A D δ ((E.get ηN).block.caseFnType ηN ls ps (fun _ => motC (natTyN ηN) C) 0 0) a b) :
    rel ε A D δ C a b := by
  obtain rfl : ls = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : ps = Fin.elim0 := Subsingleton.elim _ _
  rw [hb] at h
  simp [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
    Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.recursiveFieldTeleAux,
    Ctor.ordinaryFieldTeleAux, Expr.wkN, Expr.apps_zero, Ctx.ofTypes] at h
  rw [rel_app_motC_id] at h
  exact h.2.2

/-- **The successor case**: a value related at the successor case's type sends a numeral and a
value related at `C` to a value related at `C`, when `C` is small. -/
theorem succ_minor_rel {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hN : NatHyp ε A D E ηN) (hb : (E.get ηN).block = natBlockE) {n : Nat}
    (δ : Fin n → Slot.{u} V) (C : Expr ζ 0 n) (hCc : Corr (dml ε δ C) (dcl A δ C) (rel ε A D δ C))
    (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n) {f : ZFSet.{u}} {g : V}
    (h : rel ε A D δ ((E.get ηN).block.caseFnType ηN ls ps (fun _ => motC (natTyN ηN) C) 0 1) f g)
    (k : Nat) {a : ZFSet.{u}} {b : V} (hab : rel ε A D δ C a b) :
    rel ε A D δ C (ZFSet.Aczel.app (ZFSet.Aczel.app f (zm ε ηN k)) a)
      (SetTheory.app (SetTheory.app g (zc A ηN k)) b) := by
  obtain rfl : ls = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : ps = Fin.elim0 := Subsingleton.elim _ _
  rw [hb] at h
  simp [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
    Ctor.fieldTele, Ctor.ihTele, Ctor.ihType, Ctor.ihTypeWith, RecField.ihType,
    Ctor.ordinaryFieldTele, Ctor.recursiveFieldTeleAux, RecField.instantiatedTelescope,
    RecField.instantiatedType, Ctor.ordinaryFieldTeleAux, Tele.foldr, Expr.wkN, Expr.apps_zero,
    motC_wk, Ctx.ofTypes, Ctx.substN, Expr.applyBound] at h
  obtain ⟨-, -, h3⟩ := h
  have hx : ∀ (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n) is,
      rel ε A D δ (.ind ηN 0 ls ps is) (zm ε ηN k) (zc A ηN k) := by
    intro ls ps is
    rw [hN.rel_ind]
    have hX := hN.hX ls (fun i => Expr.denote ε ν₀ (mlEnv δ) (ps i))
      (fun i => Expr.denote ε ν₀ (mlEnv δ) (is i)) (fun i => lev (ls i))
      (fun i => cden A (clEnv δ) (ps i)) (fun i => cden A (clEnv δ) (is i))
    exact ⟨(hX.memm _).mpr ⟨k, rfl⟩, (hX.memc _).mpr ⟨k, rfl⟩, natRel_numeral _ _ k⟩
  obtain ⟨-, -, h5⟩ := h3 _ _ (hx _ _ _) noRel (slotOK_of_corr (hN.corr δ _ _ _) _)
  have hvar : dml ε (Fin.snoc δ (Slot.of (zm ε ηN k) (zc A ηN k) noRel))
      (EraseProof.natSuccSig.fieldRecursive (ζ₁ := ζ) (ℓ := 0) (n := n) 0) = zm ε ηN k := by
    rw [dml, mlEnv_snoc]
    exact Fin.snoc_last (α := fun _ => ZFSet.{u}) (p := mlEnv δ) _
  have hvarc : dcl A (Fin.snoc δ (Slot.of (zm ε ηN k) (zc A ηN k) noRel))
      (EraseProof.natSuccSig.fieldRecursive (ζ₁ := ζ) (ℓ := 0) (n := n) 0) = zc A ηN k := by
    rw [dcl, clEnv_snoc]
    exact Fin.snoc_last (α := fun _ => V) (p := clEnv δ) _
  have hm := rel_mem ε A D hab
  have hXk := hN.hX Fin.elim0 (fun i => Expr.denote ε ν₀ (mlEnv δ) (Fin.elim0 i : Expr ζ 0 n))
    (fun i => Expr.denote ε ν₀ (mlEnv δ) (Fin.elim0 i : Expr ζ 0 n)) (fun i => lev (Fin.elim0 i))
    (fun i => cden A (clEnv δ) (Fin.elim0 i : Expr ζ 0 n))
    (fun i => cden A (clEnv δ) (Fin.elim0 i : Expr ζ 0 n))
  have hdml : dml ε (Fin.snoc δ (Slot.of (zm ε ηN k) (zc A ηN k) noRel))
      (.app (motC (natTyN ηN).wk C.wk) (EraseProof.natSuccSig.fieldRecursive 0)) = dml ε δ C := by
    show ZFSet.Aczel.app (ZFSet.Aczel.lam _ _) _ = _
    rw [show Expr.denote ε ν₀ _ (EraseProof.natSuccSig.fieldRecursive 0) = zm ε ηN k from hvar]
    rw [ml_app_lam (by
      rw [mlEnv_snoc, Expr.denote_wk]
      exact (hXk.memm _).mpr ⟨k, rfl⟩)]
    simp [dml, Slot.of]
  have hdcl : dcl A (Fin.snoc δ (Slot.of (zm ε ηN k) (zc A ηN k) noRel))
      (.app (motC (natTyN ηN).wk C.wk) (EraseProof.natSuccSig.fieldRecursive 0)) = dcl A δ C := by
    show SetTheory.app (lamV _ _) _ = _
    rw [show cden A _ (EraseProof.natSuccSig.fieldRecursive 0) = zc A ηN k from hvarc]
    rw [app_lamV (by
      rw [clEnv_snoc, cden_wk]
      exact (hXk.memc _).mpr ⟨k, rfl⟩)]
    simp [dcl, Slot.of]
  have hT1rel : rel ε A D (Fin.snoc δ (Slot.of (zm ε ηN k) (zc A ηN k) noRel))
      (.app (motC (natTyN ηN).wk C.wk) (EraseProof.natSuccSig.fieldRecursive 0)) =
      fun x y => x ∈ dml ε δ C ∧ y ∈ˢ dcl A δ C ∧ rel ε A D δ C x y := by
    rw [rel_app_motC_id]
    funext x y
    rw [show Expr.denote ε ν₀ _ _ = dml ε _ _ from rfl, hdml,
      show cden A _ _ = dcl A _ _ from rfl, hdcl, rel_wk]
  have hT1 : rel ε A D (Fin.snoc δ (Slot.of (zm ε ηN k) (zc A ηN k) noRel))
      (.app (motC (natTyN ηN).wk C.wk) (EraseProof.natSuccSig.fieldRecursive 0)) a b := by
    rw [hT1rel]; exact ⟨hm.1, hm.2, hab⟩
  have hok : SlotOK (rel ε A D (Fin.snoc δ (Slot.of (zm ε ηN k) (zc A ηN k) noRel))
      (.app (motC (natTyN ηN).wk C.wk) (EraseProof.natSuccSig.fieldRecursive 0)))
      (Slot.of a b noRel) := by
    rw [hT1rel]; exact slotOK_of_corr hCc.restrict _
  have h6 := h5 a b hT1 noRel hok
  rw [rel_app_motC_id] at h6
  simpa only [rel_wk] using h6.2.2

omit [ConLeche.SetTheory V] in
theorem dml_app_motC_id {n : Nat} (δ : Fin n → Slot.{u} V) (tm C a : Expr ζ 0 n)
    (ha : dml ε δ a ∈ dml ε δ tm) : dml ε δ (.app (motC tm C) a) = dml ε δ C := by
  show ZFSet.Aczel.app (ZFSet.Aczel.lam _ _) _ = _
  rw [ml_app_lam ha, Expr.denote_wk]

theorem dcl_app_motC_id {n : Nat} (δ : Fin n → Slot.{u} V) (tm C a : Expr ζ 0 n)
    (ha : dcl A δ a ∈ˢ dcl A δ tm) : dcl A δ (.app (motC tm C) a) = dcl A δ C := by
  show SetTheory.app (lamV _ _) _ = _
  rw [app_lamV ha, cden_wk]

variable (ε A D)

/-- **`Nat`'s recursor at a constant motive `fun _ => C`, `C` small.** -/
theorem valid_natRec {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hN : NatHyp ε A D E ηN) (hR : NatRecHyp ε A E ηN) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {ls : Fin 0 → Level 0} {l : Level 0} {ps₁ ps₂ : Fin 0 → Expr ζ 0 n}
    {mins₁ mins₂ : (s : Fin EraseProof.natSig.nsorts) → Fin (EraseProof.natSig.nctors s) → Expr ζ 0 n}
    {is₁ is₂ : Fin 0 → Expr ζ 0 n} {maj₁ maj₂ C : Expr ζ 0 n} (hsC : Small si C)
    (hC : Valid ε A D si Γ C C (.sort l))
    (hms : Valid ε A D si Γ (motC (natTyN ηN) C) (motC (natTyN ηN) C)
      ((E.get ηN).block.motiveType ηN ls ps₁ l 0))
    (hmaj : Valid ε A D si Γ maj₁ maj₂ (.ind ηN 0 ls ps₁ is₁))
    (hmins : ∀ s c, Valid ε A D si Γ (mins₁ s c) (mins₂ s c)
      ((E.get ηN).block.caseFnType ηN ls ps₁ (fun _ => motC (natTyN ηN) C) s c)) :
    Valid ε A D si Γ (.recr ηN 0 ls l ps₁ (fun _ => motC (natTyN ηN) C) mins₁ is₁ maj₁)
      (.recr ηN 0 ls l ps₂ (fun _ => motC (natTyN ηN) C) mins₂ is₂ maj₂)
      (Inductive.motiveResult (motC (natTyN ηN) C) is₁ maj₁) := by
  intro δ hδ
  have hps : ps₁ = ps₂ := Subsingleton.elim _ _
  have his : is₁ = is₂ := Subsingleton.elim _ _
  subst hps his
  obtain ⟨mml, mcl, mrel, -⟩ := hmaj δ hδ
  rw [hN.rel_ind] at mrel
  obtain ⟨k, hk1, hk2⟩ := mrel.2.2
  have hCc := ((hC δ hδ).2.2.2 (lev l) rfl).2 hsC
  have htyped : NatRecTyped ε A E ηN δ ls l ps₁ C mins₁ :=
    ⟨fun s c => rel_mem ε A D (hmins s c δ hδ).2.2.1, rel_mem ε A D (hms δ hδ).2.2.1⟩
  have hml : dml ε δ (.recr ηN 0 ls l ps₁ (fun _ => motC (natTyN ηN) C) mins₁ is₁ maj₁) =
      dml ε δ (.recr ηN 0 ls l ps₁ (fun _ => motC (natTyN ηN) C) mins₂ is₁ maj₂) := by
    show ε _ = ε _
    congr 2
    · funext s c; exact (hmins s c δ hδ).1
  have hcl : dcl A δ (.recr ηN 0 ls l ps₁ (fun _ => motC (natTyN ηN) C) mins₁ is₁ maj₁) =
      dcl A δ (.recr ηN 0 ls l ps₁ (fun _ => motC (natTyN ηN) C) mins₂ is₁ maj₂) := by
    show A.recr _ _ _ _ _ _ _ _ _ = A.recr _ _ _ _ _ _ _ _ _
    congr 1
    · funext s c; exact (hmins s c δ hδ).2.1
  refine ⟨hml, hcl, ?_, fun _ _ => ⟨rfl, False.elim⟩⟩
  -- the recursor's values on the numerals are related at `C`
  let vps := fun i => Expr.denote ε ν₀ (mlEnv δ) (ps₁ i)
  let vms := fun (_ : Fin EraseProof.natSig.nsorts) =>
    Expr.denote ε ν₀ (mlEnv δ) (motC (natTyN ηN) C)
  let vmins := fun s c => Expr.denote ε ν₀ (mlEnv δ) (mins₁ s c)
  let vis := fun i => Expr.denote ε ν₀ (mlEnv δ) (is₁ i)
  let cps := fun i => cden A (clEnv δ) (ps₁ i)
  let cms := fun (_ : Fin EraseProof.natSig.nsorts) => cden A (clEnv δ) (motC (natTyN ηN) C)
  let cmins := fun s c => cden A (clEnv δ) (mins₁ s c)
  let cis := fun i => cden A (clEnv δ) (is₁ i)
  let rm := fun j => ε (.recr ηN 0 ls l vps vms vmins vis (zm ε ηN j))
  let rc := fun j => A.recr ηN 0 (fun i => lev (ls i)) (lev l) cps cms cmins cis (zc A ηN j)
  have hrecs : ∀ j, rel ε A D δ C (rm j) (rc j) := by
    refine natRec_rel (RM := fun _ => rel ε A D δ C)
      (sm := fun j a => ZFSet.Aczel.app (ZFSet.Aczel.app (vmins 0 1) (zm ε ηN j)) a)
      (sc := fun j b => SetTheory.app (SetTheory.app (cmins 0 1) (zc A ηN j)) b) ?_ ?_ ?_ ?_
    · show rel ε A D δ C (ε _) (A.recr _ _ _ _ _ _ _ _ _)
      rw [hR.recm0 δ ls l ps₁ C mins₁ is₁ htyped, hR.recc0 δ ls l ps₁ C mins₁ is₁ htyped]
      exact zero_minor_rel hR.hb δ C ls ps₁ (hmins 0 0 δ hδ).2.2.1
    · intro j a b hab
      exact succ_minor_rel hN hR.hb δ C hCc ls ps₁ (hmins 0 1 δ hδ).2.2.1 j hab
    · intro j; exact hR.recm δ ls l ps₁ C mins₁ is₁ j htyped
    · intro j; exact hR.recc δ ls l ps₁ C mins₁ is₁ j htyped
  have hval : dml ε δ (.recr ηN 0 ls l ps₁ (fun _ => motC (natTyN ηN) C) mins₁ is₁ maj₁) = rm k := by
    show ε _ = ε _
    rw [show Expr.denote ε ν₀ (mlEnv δ) maj₁ = dml ε δ maj₁ from rfl, hk1]
  have hvalc : dcl A δ (.recr ηN 0 ls l ps₁ (fun _ => motC (natTyN ηN) C) mins₁ is₁ maj₁) =
      rc k := by
    show A.recr _ _ _ _ _ _ _ _ _ = A.recr _ _ _ _ _ _ _ _ _
    rw [show cden A (clEnv δ) maj₁ = dcl A δ maj₁ from rfl, hk2]
  have hmaj_mem : dml ε δ maj₁ ∈ dml ε δ (natTyN ηN) ∧ dcl A δ maj₁ ∈ˢ dcl A δ (natTyN ηN) := by
    have hX := hN.hX Fin.elim0 (fun i => Expr.denote ε ν₀ (mlEnv δ) (Fin.elim0 i : Expr ζ 0 n))
      (fun i => Expr.denote ε ν₀ (mlEnv δ) (Fin.elim0 i : Expr ζ 0 n)) (fun i => lev (Fin.elim0 i))
      (fun i => cden A (clEnv δ) (Fin.elim0 i : Expr ζ 0 n))
      (fun i => cden A (clEnv δ) (Fin.elim0 i : Expr ζ 0 n))
    exact ⟨hk1 ▸ (hX.memm _).mpr ⟨k, rfl⟩, hk2 ▸ (hX.memc _).mpr ⟨k, rfl⟩⟩
  have hres := hrecs k
  have hm := rel_mem ε A D hres
  simp only [Inductive.motiveResult, Expr.apps_zero]
  rw [rel_app_motC_id, show Expr.denote ε ν₀ (mlEnv δ) (.app (motC (natTyN ηN) C) maj₁) =
      dml ε δ (.app (motC (natTyN ηN) C) maj₁) from rfl,
    dml_app_motC_id δ _ C maj₁ hmaj_mem.1,
    show cden A (clEnv δ) (.app (motC (natTyN ηN) C) maj₁) =
      dcl A δ (.app (motC (natTyN ηN) C) maj₁) from rfl,
    dcl_app_motC_id δ _ C maj₁ hmaj_mem.2, hval, hvalc]
  exact ⟨hm.1, hm.2, hres⟩

end CLB
