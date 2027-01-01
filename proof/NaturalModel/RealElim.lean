import NaturalModel.RealDisp

/-!
# Eliminators in the realizability display: W-type recursion and quotient lifting

W-types. `wrel_rec`: a λ□ program `t` that maps every realised node to a realizer of
the fold, given that it does so on the children (`step`), maps every realised tree to a realizer
of the fold; in particular its evaluation terminates on realised trees. The proof is induction
on `WRel`, the relation whose induction principle is the field `WD_ind` of `realDisp`.
`fix_app` and `fix_app_inv` are the evaluation of a λ□ fixpoint applied to an argument (the rule
`eval_fix` with no accumulated arguments, and its inversion); `fix_realises_fold` combines them:
the fixpoint `fix mfix idx` realises the fold on realised trees when its unfolding `fn` realises
one step of the fold (`HMinor`: the erased minor premise realises the minor, given realizers of the
recursive results).

Quotients. `quotLift_comp`: `Quot.lift f h q` erases to `f q`; a realizer of `f` at the
displayed `Π`-type with a non-dependent displayed codomain, applied to a realizer of `q`,
computes a realizer of the lift, with no hypothesis beyond the defining equation of the lift.
`quotDep_comp`: the dependent eliminator (`Quot.ind`, `Quot.rec`) needs no extra hypothesis
either: a displayed element of a class is a realizer with a proof-irrelevant representative that
it realises, so the displayed codomain at the class is, definitionally, the displayed codomain at
the class of that representative.
-/

namespace NaturalModel.SetModel.Real

open ZFSet EraseProof

universe u

variable (ρ : RParams)

/-! ## W-types -/

section W

variable {k : Nat} {P : setModel.{u}.Poly k} (PD : RPolyD P)

/-- **Recursion on realised trees.** -/
theorem wrel_rec (t : LBTerm → LBTerm)
    (F : ∀ i, RTm PD.ID i → setModel.El (setModel.W P i) → LBTerm → Prop)
    (step : ∀ i (id : RTm PD.ID i) (a : setModel.El (P.A i)) (ad : RTm (PD.AD i id) a)
      (f : setModel.El (setModel.pi (P.B i a) fun b => setModel.W P (P.src i a b))) (vk : LBTerm),
      (∀ (b) (bd : RTm (PD.BD i id a ad) b), ∃ w, Ev ρ (.app vk (rz _ bd)) w) →
      (∀ (b) (bd : RTm (PD.BD i id a ad) b) (w), Ev ρ (.app vk (rz _ bd)) w →
        WRel ρ PD (P.src i a b) (PD.srcD i id a ad b bd) (setModel.piEquiv _ _ f b) w) →
      (∀ (b) (bd : RTm (PD.BD i id a ad) b) (w), Ev ρ (.app vk (rz _ bd)) w →
        (∃ r, Ev ρ (t w) r) ∧
          ∀ r, Ev ρ (t w) r → F _ (PD.srcD i id a ad b bd) (setModel.piEquiv _ _ f b) r) →
      (∃ r, Ev ρ (t (ρ.nodeV (rz _ ad) vk)) r) ∧
        ∀ r, Ev ρ (t (ρ.nodeV (rz _ ad) vk)) r → F i id (setModel.sup P a (setModel.piEquiv _ _ f)) r) :
    ∀ i id x v, WRel ρ PD i id x v → (∃ r, Ev ρ (t v) r) ∧ ∀ r, Ev ρ (t v) r → F i id x r := by
  intro i id x v h
  induction h with
  | sup id ad vk hex hk ih => exact step _ id _ ad _ vk hex hk ih

/-- `realDisp`'s `WD_ind`, with the motive read off realizers. -/
theorem wrel_of_tm {i : setModel.El P.I} {id : RTm PD.ID i} {x : setModel.El (setModel.W P i)}
    (xd : (realDisp ρ).Tm ((realDisp ρ).WD PD i id) x) : WRel ρ PD i id x xd.down.1 :=
  xd.down.2

end W

/-! ## Fixpoints -/

theorem mkApps_construct_ne_fix (ind : InductiveId) (c : Nat) (mfix : List (@FixDef LBTerm))
    (idx : Nat) : ∀ (args : List LBTerm) (h : LBTerm), (h = .construct ind c [] ∨ ∃ p q, h = .app p q) →
    mkApps h args ≠ .fix mfix idx
  | [], h, hh => by
    rcases hh with rfl | ⟨p, q, rfl⟩ <;> simp [mkApps]
  | a :: as, h, _ => mkApps_construct_ne_fix ind c mfix idx as (.app h a) (.inr ⟨h, a, rfl⟩)

theorem mkApps_app_ne_fix (mfix : List (@FixDef LBTerm)) (idx : Nat) :
    ∀ (args : List LBTerm) (p q : LBTerm), mkApps (.app p q) args ≠ .fix mfix idx
  | [], _, _ => by simp [mkApps]
  | a :: as, p, q => mkApps_app_ne_fix mfix idx as (.app p q) a

theorem mkApps_fix_eq {mfix : List (@FixDef LBTerm)} {idx : Nat} :
    ∀ (args : List LBTerm) (h : LBTerm), mkApps h args = .fix mfix idx → args = [] ∧ h = .fix mfix idx
  | [], _, e => ⟨rfl, e⟩
  | a :: as, h, e => absurd e (mkApps_app_ne_fix mfix idx as h a)

/-- A fixpoint evaluates only to itself. -/
theorem ev_fix_inv {mfix : List (@FixDef LBTerm)} {idx : Nat} {w : LBTerm}
    (h : Ev ρ (.fix mfix idx) w) : w = .fix mfix idx := by
  cases h.inv with
  | atom _ => rfl

/-- `eval_fix` with no accumulated arguments. -/
theorem fix_app {mfix : List (@FixDef LBTerm)} {idx : Nat} {fn a av res : LBTerm}
    (hg : ρ.fl.with_guarded_fix = true) (hu : cunfoldFix mfix idx = some (0, fn))
    (ha : Ev ρ a av) (hr : Ev ρ (.app fn av) res) : Ev ρ (.app (.fix mfix idx) a) res :=
  Ev.fix (argsv := []) hg (Ev.atom (by simp [lbAtom])) ha hu hr

/-- Inversion of the evaluation of a fixpoint applied to an argument (principal argument `0`). -/
theorem fix_app_inv {mfix : List (@FixDef LBTerm)} {idx : Nat} {fn a res : LBTerm}
    (hg : ρ.fl.with_guarded_fix = true) (hu : cunfoldFix mfix idx = some (0, fn))
    (h : Ev ρ (.app (.fix mfix idx) a) res) : ∃ av, Ev ρ a av ∧ Ev ρ (.app fn av) res := by
  cases h.inv with
  | box hf _ => cases ev_fix_inv ρ hf
  | beta hf _ _ => cases ev_fix_inv ρ hf
  | fix _ hf ha hu' hr =>
    have e := ev_fix_inv ρ hf
    obtain ⟨rfl, e'⟩ := mkApps_fix_eq _ _ e
    cases e'
    rw [hu] at hu'
    cases hu'
    exact ⟨_, ha, hr⟩
  | fixValue _ hf _ hu' hlt =>
    have e := ev_fix_inv ρ hf
    obtain ⟨rfl, e'⟩ := mkApps_fix_eq _ _ e
    cases e'
    rw [hu] at hu'
    cases hu'
    simp at hlt
  | fix' hg' _ _ _ _ => rw [hg] at hg'; cases hg'
  | construct _ _ hf _ _ =>
    exact absurd (ev_fix_inv ρ hf).symm (fun e => mkApps_construct_ne_fix _ _ _ _ _ _ (.inl rfl) e.symm)
  | appCong hf hc _ =>
    have e := ev_fix_inv ρ hf
    subst e
    simp [hg, isFixApp, headOf, isFixT] at hc
  | atom ha => simp [lbAtom] at ha
  | axApp hf hx _ _ =>
    rw [ev_fix_inv ρ hf] at hx
    exact absurd rfl ((Ev.ax_ne hx).2.2.1 mfix idx [])

/-- The minor-premise hypothesis of the recursor: the unfolding `fn` of the fixpoint, applied to
the value of a realised node, computes a realizer of the fold at the node, given that the
fixpoint computes realizers of the fold at the children. -/
def HMinor {k : Nat} {P : setModel.{u}.Poly k} (PD : RPolyD P) (rec fn : LBTerm)
    (F : ∀ i, RTm PD.ID i → setModel.El (setModel.W P i) → LBTerm → Prop) : Prop :=
  ∀ i (id : RTm PD.ID i) (a : setModel.El (P.A i)) (ad : RTm (PD.AD i id) a)
    (f : setModel.El (setModel.pi (P.B i a) fun b => setModel.W P (P.src i a b))) (vk : LBTerm),
    (∀ (b) (bd : RTm (PD.BD i id a ad) b) (w), Ev ρ (.app vk (rz _ bd)) w →
      (∃ r, Ev ρ (.app rec w) r) ∧
        ∀ r, Ev ρ (.app rec w) r → F _ (PD.srcD i id a ad b bd) (setModel.piEquiv _ _ f b) r) →
    (∃ av, Ev ρ (ρ.nodeV (rz _ ad) vk) av) ∧
    ∀ av, Ev ρ (ρ.nodeV (rz _ ad) vk) av →
      (∃ r, Ev ρ (.app fn av) r) ∧
        ∀ r, Ev ρ (.app fn av) r → F i id (setModel.sup P a (setModel.piEquiv _ _ f)) r

/-- **The erased recursor realises the fold.** A λ□ fixpoint whose unfolding realises one step of
the fold (`HMinor`) terminates on every realised tree and computes a realizer of the fold. -/
theorem fix_realises_fold {k : Nat} {P : setModel.{u}.Poly k} (PD : RPolyD P)
    {mfix : List (@FixDef LBTerm)} {idx : Nat} {fn : LBTerm}
    (hg : ρ.fl.with_guarded_fix = true) (hu : cunfoldFix mfix idx = some (0, fn))
    (F : ∀ i, RTm PD.ID i → setModel.El (setModel.W P i) → LBTerm → Prop)
    (hmin : HMinor ρ PD (.fix mfix idx) fn F) :
    ∀ i id x v, WRel ρ PD i id x v →
      (∃ r, Ev ρ (.app (.fix mfix idx) v) r) ∧ ∀ r, Ev ρ (.app (.fix mfix idx) v) r → F i id x r := by
  refine wrel_rec ρ PD (fun v => .app (.fix mfix idx) v) F ?_
  intro i id a ad f vk _ _ ih
  obtain ⟨⟨av, hav⟩, hall⟩ := hmin i id a ad f vk ih
  obtain ⟨⟨r, hr⟩, _⟩ := hall av hav
  refine ⟨⟨r, fix_app ρ hg hu hav hr⟩, fun r' h' => ?_⟩
  obtain ⟨av', hav', hr'⟩ := fix_app_inv ρ hg hu h'
  exact (hall av' hav').2 r' hr'

/-! ## Quotients -/

theorem comp_congr {ℓ : Nat} {A : SU.{u} ℓ} {T : RTy A} {y y' : SEl A} {t : LBTerm}
    (h : Comp ρ T y t) (e : y = y') : Comp ρ T y' t := e ▸ h

section Quot

variable {ℓ ℓ' : Nat} {A : setModel.{u}.U ℓ} {r : setModel.El A → setModel.El A → setModel.U 0}

/-- The class of a representative in the set model. -/
noncomputable abbrev qmk (A : setModel.{u}.U ℓ) (r : setModel.El A → setModel.El A → setModel.U 0)
    (a : setModel.El A) : setModel.El (setModel.quot A r) :=
  (setModel.quotEquiv A r).symm (Quot.mk _ a)

/-- **Non-dependent quotient elimination.** `Quot.lift f h q` erases to `f q`. If `vf` realises
`f` with a displayed codomain `BD'` that does not depend on the argument, and `v` realises the
class `q`, then `vf v` computes a realizer of the lift at `q`. -/
theorem quotLift_comp {β : setModel.{u}.U ℓ'} (AD : RTy A) (BD' : RTy β)
    {f : setModel.El (setModel.pi A fun _ => β)} {vf : LBTerm}
    (hf : piRel ρ AD (fun _ _ => BD') f vf)
    (g : setModel.El (setModel.quot A r) → setModel.El β)
    (hg : ∀ a, g (qmk A r a) = setModel.piEquiv _ _ f a)
    {q : setModel.El (setModel.quot A r)} {v : LBTerm} (hq : quotRel AD q v) :
    Comp ρ BD' (g q) (.app vf v) := by
  obtain ⟨a, ad, rfl, rfl⟩ := hq
  exact comp_congr ρ (hf a ad) (hg a).symm

/-- **Dependent quotient elimination** (`Quot.ind`, `Quot.rec`). No hypothesis beyond the defining
equation is needed: a displayed element of a class is a realizer together with a (proof-irrelevant)
representative that it realises, so the displayed codomain at the class is, definitionally, the
displayed codomain at the class of that representative. -/
theorem quotDep_comp {β : setModel.El (setModel.quot A r) → setModel.{u}.U ℓ'} (AD : RTy A)
    (BD : ∀ q, RTm (.rel (quotRel AD) : RTy (setModel.quot A r)) q → RTy (β q))
    {f : setModel.El (setModel.pi A fun a => β (qmk A r a))} {vf : LBTerm}
    (hf : piRel ρ AD (fun a ad => BD (qmk A r a) ⟨⟨rz AD ad, a, ad, rfl, rfl⟩⟩) f vf)
    (g : (q : setModel.El (setModel.quot A r)) → setModel.El (β q))
    (hg : ∀ a, g (qmk A r a) = setModel.piEquiv _ _ f a)
    (q : setModel.El (setModel.quot A r))
    (qd : RTm (.rel (quotRel AD) : RTy (setModel.quot A r)) q) :
    Comp ρ (BD q qd) (g q) (.app vf (rz _ qd)) := by
  obtain ⟨⟨v, a, ad, e, hv⟩⟩ := qd
  subst e hv
  exact comp_congr ρ (hf a ad) (hg a).symm

end Quot

end NaturalModel.SetModel.Real
