import CLB.Rules.Pi

open Metalean.OldSet

/-!
# The bridge's rules for λ, application, β, η

`valid_lam` (`lamDF`) and `valid_eta` (`eta`) over a small domain, `valid_app` (`appDF`) when the
domain is small or a universe applied to a small code, `valid_beta` (`beta`) at a small result
type. The relational content is `CLB.Rel`'s: an abstraction whose body sends related arguments to
related values is related (`piRel_lam`), β and η hold on both sides (`ml_app_lam` and the β law of
`lamV`, `ml_eta`/`lamV_eta`); the substitution law `rel_inst` turns the relation of the instantiated
codomain into the relation of the codomain at the argument's slot.
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type v} [ConLeche.SetTheory V] {ζ : Sigs}
  (ε : Atom ζ 0 → ZFSet.{u}) (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)
  (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop)

/-- **lam** over a small domain. -/
theorem valid_lam {n : Nat} {Γ : Ctx ζ 0 0 n} {l₁ l₂ : Level 0} {t₁ t₂ : Expr ζ 0 n}
    {t' e₁' e₂' : Expr ζ 0 (n + 1)} (hs₁ : Small si t₁)
    (ht : Valid ε A D si Γ t₁ t₂ (.sort l₁))
    (ht' : Valid ε A D si (Γ.snoc t₁) t' t' (.sort l₂))
    (he : Valid ε A D si (Γ.snoc t₁) e₁' e₂' t') :
    Valid ε A D si Γ (.lam t₁ e₁') (.lam t₂ e₂') (.forallE t₁ t') := by
  intro δ hδ
  obtain ⟨eml, ecl, -, h4⟩ := ht δ hδ
  have C1 := (h4 (lev l₁) rfl).2 hs₁
  have env : ∀ x y R, rel ε A D δ t₁ x y →
      EnvRel ε A D (Γ.snoc t₁) (Fin.snoc δ (Slot.of x y R)) :=
    fun x y R hxy => hδ.snoc ε A D hxy (slotOK_of_corr C1 _)
  refine ⟨?_, ?_, ⟨?_, ?_, fun x y hxy R _ => ?_⟩, fun _ _ => ⟨rfl, False.elim⟩⟩
  · show ZFSet.Aczel.lam _ _ = ZFSet.Aczel.lam _ _
    rw [show Expr.denote ε ν₀ (mlEnv δ) t₁ = dml ε δ t₁ from rfl, eml]
    refine ZFSet.Aczel.lam_congr fun x hx => ?_
    obtain ⟨y, hxy⟩ := C1.total x (eml ▸ hx)
    have := (he _ (env x y noRel hxy)).1
    rwa [dml_snoc, dml_snoc] at this
  · show lamV _ _ = lamV _ _
    rw [show cden A (clEnv δ) t₁ = dcl A δ t₁ from rfl, ecl]
    refine lamV_congr fun y hy => ?_
    obtain ⟨x, hxy⟩ := C1.surj y (ecl ▸ hy)
    have := (he _ (env x y noRel hxy)).2.1
    rwa [dcl_snoc, dcl_snoc] at this
  · refine ml_lam_mem_pi fun x hx => ?_
    obtain ⟨y, hxy⟩ := C1.total x hx
    have := (rel_mem ε A D (he _ (env x y noRel hxy)).2.2.1).1
    simpa [Slot.of, dml, dcl] using this
  · refine lamV_mem (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨x, hxy⟩ := C1.surj y hy
      have := (rel_mem ε A D (he _ (env x y noRel hxy)).2.2.1).2
      simpa [Slot.of, dml, dcl] using this
    · obtain ⟨x, hxy⟩ := C1.surj y hy
      have := (ht' _ (env x y noRel hxy)).2.2.1.2
      rw [dcl_snoc] at this
      exact IsTy_of_mem_univ this
  · have hm := rel_mem ε A D hxy
    show rel ε A D _ t' (ZFSet.Aczel.app (ZFSet.Aczel.lam _ _) x)
      (SetTheory.app (lamV _ _) y)
    rw [ml_app_lam hm.1, app_lamV hm.2]
    have := (he _ (env x y R hxy)).2.2.1
    rwa [dml_snoc, dcl_snoc] at this

/-- The slot a bound variable gets when it is instantiated with `a`. -/
theorem rel_inst_slot {n : Nat} (δ : Fin n → Slot.{u} V) (t' : Expr ζ 0 (n + 1))
    (a : Expr ζ 0 n) (ha : NotLam a) :
    rel ε A D (Fin.snoc δ (Slot.of (dml ε δ a) (dcl A δ a) (rel ε A D δ a))) t' =
      rel ε A D δ (t'.inst a) := by
  rw [rel_inst ε A D δ t' a ha]
  refine rel_congr ε A D _ _ (fun v => ?_) t'
  cases v using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last, Slot.of]
    exact ⟨rfl, rfl, fun a b ha hb => ⟨fun h => h.2.2, fun h => ⟨ha, hb, h⟩⟩⟩
  | cast v => simp only [Fin.snoc_castSucc]; exact SlotEquiv.rfl' _

/-- The relation of an application whose head is not an abstraction relates nothing. -/
theorem rel_app_notLam {n : Nat} (δ : Fin n → Slot.{u} V) {f : Expr ζ 0 n} (hf : NotLam f)
    (a : Expr ζ 0 n) : rel ε A D δ (.app f a) = fun _ _ => False := by
  cases f <;> first | exact hf.elim | rfl

/-- **app**, when the domain is small, or a universe and the argument a small code; neither the
heads nor the argument are abstractions (a type-level abstraction is reduced by β first). -/
theorem valid_app {n : Nat} {Γ : Ctx ζ 0 0 n} {l₁ : Level 0}
    {f₁ f₂ a₁ a₂ t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)}
    (hlam : NotLam f₁ ∧ NotLam f₂ ∧ NotLam a₁)
    (hside : Small si t ∨ ((∃ l, t = .sort l) ∧ Small si a₁))
    (ht : Valid ε A D si Γ t t (.sort l₁))
    (hf : Valid ε A D si Γ f₁ f₂ (.forallE t t'))
    (ha : Valid ε A D si Γ a₁ a₂ t) :
    Valid ε A D si Γ (.app f₁ a₁) (.app f₂ a₂) (t'.inst a₁) := by
  intro δ hδ
  obtain ⟨fml, fcl, frel, -⟩ := hf δ hδ
  obtain ⟨aml, acl, arel, a4⟩ := ha δ hδ
  have hok : SlotOK (rel ε A D δ t) (Slot.of (dml ε δ a₁) (dcl A δ a₁) (rel ε A D δ a₁)) := by
    rcases hside with hs | ⟨⟨l, rfl⟩, hsa⟩
    · exact slotOK_of_corr ((ht δ hδ).2.2.2 (lev l₁) rfl |>.2 hs) _
    · intro k hk
      exact ((a4 k hk).2 hsa).restrict
  refine ⟨?_, ?_, ?_, fun _ _ => ⟨by rw [rel_app_notLam ε A D δ hlam.1,
    rel_app_notLam ε A D δ hlam.2.1], False.elim⟩⟩
  · show ZFSet.Aczel.app _ _ = ZFSet.Aczel.app _ _
    exact congrArg₂ _ fml aml
  · show SetTheory.app _ _ = SetTheory.app _ _
    exact congrArg₂ _ fcl acl
  · rw [← rel_inst_slot ε A D δ t' a₁ hlam.2.2]
    exact frel.2.2 _ _ arel _ hok

/-- **β**, at a small result type. -/
theorem valid_beta {n : Nat} {Γ : Ctx ζ 0 0 n} {l₂ : Level 0} {e t : Expr ζ 0 n}
    {e' t' : Expr ζ 0 (n + 1)} (hsm : Small si (t'.inst e))
    (he : Valid ε A D si Γ e e t)
    (hti : Valid ε A D si Γ (t'.inst e) (t'.inst e) (.sort l₂))
    (hei : Valid ε A D si Γ (e'.inst e) (e'.inst e) (t'.inst e)) :
    Valid ε A D si Γ (.app (.lam t e') e) (e'.inst e) (t'.inst e) := by
  intro δ hδ
  obtain ⟨-, -, erel, -⟩ := he δ hδ
  have hm := rel_mem ε A D erel
  have hml : dml ε δ (.app (.lam t e') e) = dml ε δ (e'.inst e) := by
    show ZFSet.Aczel.app (ZFSet.Aczel.lam _ _) _ = _
    rw [ml_app_lam hm.1]
    show _ = Expr.denote ε ν₀ (mlEnv δ) (e'.inst e)
    rw [Expr.denote_inst]
  have hcl : dcl A δ (.app (.lam t e') e) = dcl A δ (e'.inst e) := by
    show SetTheory.app (lamV _ _) _ = _
    rw [app_lamV hm.2]
    show _ = cden A (clEnv δ) (e'.inst e)
    rw [cden_inst]
  have hC := ((hti δ hδ).2.2.2 (lev l₂) rfl).2 hsm
  refine ⟨hml, hcl, hml ▸ hcl ▸ (hei δ hδ).2.2.1, fun k hk => ?_⟩
  exact absurd (hk ▸ hC) (not_corr_univRel k)

/-- **η**, at a small function type. -/
theorem valid_eta {n : Nat} {Γ : Ctx ζ 0 0 n} {l₂ : Level 0} {e t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} (hsm : Small si (.forallE t t'))
    {l₁ : Level 0} (ht : Valid ε A D si Γ t t (.sort l₁))
    (ht' : Valid ε A D si (Γ.snoc t) t' t' (.sort l₂))
    (hpi : Valid ε A D si Γ (.forallE t t') (.forallE t t') (.sort (l₁.imax l₂)))
    (he : Valid ε A D si Γ e e (.forallE t t')) :
    Valid ε A D si Γ (.lam t (.app e.wk (.var (Fin.last n)))) e (.forallE t t') := by
  intro δ hδ
  obtain ⟨-, -, erel, -⟩ := he δ hδ
  have C1 := ((ht δ hδ).2.2.2 (lev l₁) rfl).2 hsm.1
  have hml : dml ε δ (.lam t (.app e.wk (.var (Fin.last n)))) = dml ε δ e := by
    show ZFSet.Aczel.lam _ _ = _
    simp only [Expr.denote, Expr.denote_wk, Fin.snoc_last]
    exact ml_eta erel.1
  have hcl : dcl A δ (.lam t (.app e.wk (.var (Fin.last n)))) = dcl A δ e := by
    show lamV _ _ = _
    simp only [cden, cden_wk, Fin.snoc_last]
    refine lamV_eta erel.2.1 fun y hy => ?_
    obtain ⟨x, hxy⟩ := C1.surj y hy
    have := (ht' _ (hδ.snoc ε A D hxy (slotOK_of_corr C1 (Slot.of x y noRel)))).2.2.1.2
    rw [dcl_snoc] at this
    exact IsTy_of_mem_univ this
  have hC := ((hpi δ hδ).2.2.2 _ rfl).2 hsm
  refine ⟨hml, hcl, hml ▸ hcl ▸ erel, fun k hk => ?_⟩
  exact absurd (hk ▸ hC) (not_corr_univRel k)

end CLB
