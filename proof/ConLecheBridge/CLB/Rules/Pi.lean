import CLB.Rules.Core

open Metalean.OldSet

/-!
# Rules of the set model:Π formation

`valid_forallE`: Metalean's `forallEDF` over a small domain. Both models' function spaces are
equal for equal domains and fibres, they lie in `Sort (imax l₁ l₂)` (into `Prop` they are truth
values, over an empty domain too), and their relation is the relational function space of
`CLB.Rel`, a correspondence when the codomain is small and does not read the bound variable's
relation (`Corr.pi`).
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type v} [ConLeche.SetTheory V] {ζ : Sigs}
  (ε : Atom ζ 0 → ZFSet.{u}) (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)
  (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop)

/-- The relation that relates nothing (the slot of a variable that is not a type). -/
def noRel : Rel.{u} V := fun _ _ => False

theorem dml_snoc {n : Nat} (δ : Fin n → Slot.{u} V) (x : ZFSet.{u}) (y : V) (R : Rel.{u} V)
    (e : Expr ζ 0 (n + 1)) :
    dml ε (Fin.snoc δ (Slot.of x y R)) e = Expr.denote ε ν₀ (Fin.snoc (mlEnv δ) x) e := by
  simp [dml, Slot.of]

theorem dcl_snoc {n : Nat} (δ : Fin n → Slot.{u} V) (x : ZFSet.{u}) (y : V) (R : Rel.{u} V)
    (e : Expr ζ 0 (n + 1)) :
    dcl A (Fin.snoc δ (Slot.of x y R)) e = cden A (Fin.snoc (clEnv δ) y) e := by
  simp [dcl, Slot.of]

/-- Under a small domain, the relation of the body does not depend on the bound variable's slot
relation, when the body does not read it. -/
theorem rel_snoc_indep {n : Nat} (δ : Fin n → Slot.{u} V) (x : ZFSet.{u}) (y : V)
    (R R' : Rel.{u} V) (b : Expr ζ 0 (n + 1)) (hb : TyFree (Fin.last n) b) :
    rel ε A D (Fin.snoc δ (Slot.of x y R)) b = rel ε A D (Fin.snoc δ (Slot.of x y R')) b :=
  rel_tyFree ε A D (Fin.last n) b hb _ _ (by simp [Slot.of]) (by simp [Slot.of]) fun w hw => by
    cases w using Fin.lastCases with
    | last => exact absurd rfl hw
    | cast w => simp only [Fin.snoc_castSucc]; exact SlotEquiv.rfl' _

/-- **forallE** over a small domain. -/
theorem valid_forallE {n : Nat} {Γ : Ctx ζ 0 0 n} {l₁ l₂ : Level 0} {t₁ t₂ : Expr ζ 0 n}
    {t₁' t₂' : Expr ζ 0 (n + 1)} (hs₁ : Small si t₁)
    (ht : Valid ε A D si Γ t₁ t₂ (.sort l₁))
    (hb₁ : Valid ε A D si (Γ.snoc t₁) t₁' t₂' (.sort l₂)) :
    Valid ε A D si Γ (.forallE t₁ t₁') (.forallE t₂ t₂') (.sort (l₁.imax l₂)) := by
  intro δ hδ
  obtain ⟨eml, ecl, hr, h4⟩ := ht δ hδ
  obtain ⟨hrel, C1⟩ := h4 (lev l₁) rfl
  have C1 := C1 hs₁
  -- the body at a related argument
  have body : ∀ x y R, rel ε A D δ t₁ x y →
      dml ε (Fin.snoc δ (Slot.of x y R)) t₁' = dml ε (Fin.snoc δ (Slot.of x y R)) t₂' ∧
      dcl A (Fin.snoc δ (Slot.of x y R)) t₁' = dcl A (Fin.snoc δ (Slot.of x y R)) t₂' ∧
      rel ε A D (Fin.snoc δ (Slot.of x y R)) (.sort l₂)
        (dml ε (Fin.snoc δ (Slot.of x y R)) t₁') (dcl A (Fin.snoc δ (Slot.of x y R)) t₁') ∧
      ∀ k, rel ε A D (Fin.snoc δ (Slot.of x y R)) (.sort l₂) = univRel k →
        rel ε A D (Fin.snoc δ (Slot.of x y R)) t₁' = rel ε A D (Fin.snoc δ (Slot.of x y R)) t₂' ∧
        (Small si t₁' → Corr (dml ε (Fin.snoc δ (Slot.of x y R)) t₁')
          (dcl A (Fin.snoc δ (Slot.of x y R)) t₁') (rel ε A D (Fin.snoc δ (Slot.of x y R)) t₁')) :=
    fun x y R hxy => hb₁ _ (hδ.snoc ε A D hxy (slotOK_of_corr C1 _))
  have hml : dml ε δ (.forallE t₁ t₁') = dml ε δ (.forallE t₂ t₂') := by
    show ZFSet.Aczel.pi _ _ = ZFSet.Aczel.pi _ _
    rw [show Expr.denote ε ν₀ (mlEnv δ) t₁ = dml ε δ t₁ from rfl, eml]
    refine ZFSet.Aczel.pi_congr fun x hx => ?_
    obtain ⟨y, hxy⟩ := C1.total x (eml ▸ hx)
    have := (body x y noRel hxy).1
    rwa [dml_snoc, dml_snoc] at this
  have hcl : dcl A δ (.forallE t₁ t₁') = dcl A δ (.forallE t₂ t₂') := by
    show piV _ _ = piV _ _
    rw [show cden A (clEnv δ) t₁ = dcl A δ t₁ from rfl, ecl]
    refine piV_congr fun y hy => ?_
    obtain ⟨x, hxy⟩ := C1.surj y (ecl ▸ hy)
    have := (body x y noRel hxy).2.1
    rwa [dcl_snoc, dcl_snoc] at this
  refine ⟨hml, hcl, ⟨?_, ?_⟩, fun k _ => ⟨?_, ?_⟩⟩
  · -- Metalean: the function space is in `Sort (imax l₁ l₂)`
    show ZFSet.Aczel.pi _ _ ∈ ZFSet.sort (lev (l₁.imax l₂))
    rw [lev, Level.eval_imax]
    refine ZFSet.pi_mem_sort_imax hr.1 fun x hx => ?_
    obtain ⟨y, hxy⟩ := C1.total x hx
    have := (body x y noRel hxy).2.2.1.1
    rwa [dml_snoc] at this
  · -- con-leche: the function space is in `univ (imax l₁ l₂)`
    show piV _ _ ∈ˢ (univ (lev (l₁.imax l₂)) : V)
    rw [lev, Level.eval_imax, Nat.imax]
    refine piV_mem_univ hr.2 fun y hy => ?_
    obtain ⟨x, hxy⟩ := C1.surj y hy
    have := (body x y noRel hxy).2.2.1.2
    rwa [dcl_snoc] at this
  · -- the two sides decode to the same relation
    funext f g
    simp only [rel]
    rw [show Expr.denote ε ν₀ (mlEnv δ) (.forallE t₁ t₁') = dml ε δ (.forallE t₁ t₁') from rfl,
      show Expr.denote ε ν₀ (mlEnv δ) (.forallE t₂ t₂') = dml ε δ (.forallE t₂ t₂') from rfl,
      show cden A (clEnv δ) (.forallE t₁ t₁') = dcl A δ (.forallE t₁ t₁') from rfl,
      show cden A (clEnv δ) (.forallE t₂ t₂') = dcl A δ (.forallE t₂ t₂') from rfl, hml, hcl, ← hrel]
    refine propext (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      forall_congr' fun y => forall_congr' fun hxy => forall_congr' fun R =>
        imp_congr Iff.rfl ?_)))
    rw [((body x y R hxy).2.2.2 (lev l₂) rfl).1]
  · -- a small Π is a correspondence
    rintro ⟨-, hs₁', hfree⟩
    have hrelpi : rel ε A D δ (.forallE t₁ t₁') =
        piRel (dml ε δ t₁) (dcl A δ t₁) (fun x => Expr.denote ε ν₀ (Fin.snoc (mlEnv δ) x) t₁')
          (fun y => cden A (Fin.snoc (clEnv δ) y) t₁') (rel ε A D δ t₁)
          (fun x y => rel ε A D (Fin.snoc δ (Slot.of x y noRel)) t₁') := by
      funext f g
      simp only [rel, piRel]
      refine propext (and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h x y hxy => ?_,
        fun h x y hxy R _ => ?_⟩))
      · exact h x y hxy noRel (slotOK_of_corr C1 _)
      · rw [rel_snoc_indep ε A D δ x y R noRel t₁' hfree]; exact h x y hxy
    rw [hrelpi]
    refine Corr.pi C1 (fun x y hxy => ?_) (fun y hy => ?_)
    · have := ((body x y noRel hxy).2.2.2 (lev l₂) rfl).2 hs₁'
      rwa [dml_snoc, dcl_snoc] at this
    · obtain ⟨x, hxy⟩ := C1.surj y hy
      have := (body x y noRel hxy).2.2.1.2
      rw [dcl_snoc] at this
      exact IsTy_of_mem_univ this

end CLB
