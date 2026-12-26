import NaturalModel.EraseSim2.TermsD

/-!
# Fixpoints

`vrel_fix`: two closed fixpoint blocks of the same length with the same principal arguments whose
bodies are related (`CR j`) under every pair of `VRel j`-related closed value substitutions of the
recursive references are `VRel k`-related at every index and every entry. The proof is by strong
induction on the index (the recursive references are substituted by the blocks themselves, at
smaller indices). `cr_app`, `cr_mkApps`: application at a fixed index, from `or_app`/`or_mkApps`
with the substitution relation of the empty substitution below that index.
-/

namespace NaturalModel.EraseSim2

open EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- The empty substitution, at indices up to `j`. -/
def SNil (j : Nat) (k : Nat) (σl σr : List LBTerm) : Prop := k ≤ j ∧ σl = [] ∧ σr = []

theorem SNil.ok (j : Nat) : SubOK fl lenv (SNil j) 0 0 where
  mono := fun ⟨h₁, h₂, h₃⟩ hk => ⟨by omega, h₂, h₃⟩
  left := fun ⟨_, h₂, _⟩ => by subst h₂; simp
  right := fun ⟨_, _, h₃⟩ => by subst h₃; simp

theorem or_snil {j : Nat} {a b : LBTerm} (h : CR fl lenv j a b) : OR fl lenv (SNil j) a b := by
  intro k σl σr ⟨hk, h₂, h₃⟩
  subst h₂ h₃
  exact cr_mono h hk

theorem cr_of_or_snil {j : Nat} {a b : LBTerm} (h : OR fl lenv (SNil j) a b) : CR fl lenv j a b :=
  h j List.nil List.nil ⟨Nat.le_refl _, rfl, rfl⟩

theorem cr_app (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {j : Nat} {f f' a a' : LBTerm}
    (hcf : closedn 0 f = true) (hca : closedn 0 a = true) (hcf' : closedn 0 f' = true)
    (hca' : closedn 0 a' = true) (hf : CR fl lenv j f f') (ha : CR fl lenv j a a') :
    CR fl lenv j (.app f a) (.app f' a') :=
  cr_of_or_snil (or_app hcl hfl (SNil.ok j) hcf hca hcf' hca' (or_snil hf) (or_snil ha))

theorem cr_mkApps (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {j : Nat} {as bs : List LBTerm}
    (hab : List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ CR fl lenv j a b) as bs)
    {f f' : LBTerm} (hcf : closedn 0 f = true) (hcf' : closedn 0 f' = true)
    (hf : CR fl lenv j f f') : CR fl lenv j (mkApps f as) (mkApps f' bs) :=
  cr_of_or_snil (or_mkApps hcl hfl (SNil.ok j)
    (hab.imp fun _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, or_snil h₃⟩) hcf hcf' (or_snil hf))

theorem fixSubst_get {m : List (@FixDef LBTerm)} {t : LBTerm} (ht : t ∈ fixSubst m) :
    ∃ i, t = .fix m i := by
  simp only [fixSubst, List.mem_map, List.mem_reverse, List.mem_range] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact ⟨i, rfl⟩

theorem forall₂_fixSubst {R : LBTerm → LBTerm → Prop} {m m' : List (@FixDef LBTerm)}
    (hlen : m.length = m'.length) (h : ∀ i, R (.fix m i) (.fix m' i)) :
    List.Forall₂ R (fixSubst m) (fixSubst m') := by
  simp only [fixSubst, hlen]
  generalize (List.range m'.length).reverse = l
  induction l with
  | nil => exact .nil
  | cons i l ih => exact .cons (h i) ih

/-- **Fixpoint blocks.** -/
theorem vrel_fix (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {m m' : List (@FixDef LBTerm)}
    (hlen : m.length = m'.length)
    (hcm : closednD m.length m = true) (hcm' : closednD m'.length m' = true)
    (hpa : ∀ (i : Nat) (d d' : @FixDef LBTerm), m[i]? = some d → m'[i]? = some d' → d.principalArgIdx = d'.principalArgIdx)
    (hbody : ∀ j ρl ρr, List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧
        LBEval fl lenv a a ∧ LBEval fl lenv b b ∧ VRel fl lenv j a b) ρl ρr →
      ρl.length = m.length → ∀ (i : Nat) (d d' : @FixDef LBTerm), m[i]? = some d → m'[i]? = some d' →
        CR fl lenv j (substl ρl d.body) (substl ρr d'.body)) :
    ∀ k idx, VRel fl lenv k (.fix m idx) (.fix m' idx) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro idx
  rw [vrel_eq]
  refine .fix0 fun narg fn' hu => ?_
  simp only [cunfoldFix, Option.map_eq_some_iff, Prod.mk.injEq] at hu
  obtain ⟨d', hd', rfl, rfl⟩ := hu
  obtain ⟨d, hd⟩ : ∃ d, m[idx]? = some d := by
    have := (List.getElem?_eq_some_iff.mp hd').1
    exact ⟨m[idx], List.getElem?_eq_getElem (by omega)⟩
  refine ⟨substl (fixSubst m) d.body, by simp [cunfoldFix, hd, hpa idx d d' hd hd'], ?_⟩
  intro j hj argsl argsr av wv hargs hav hwv hav' hwv' hr i hi w hw
  have hfixc : ∀ i, closedn 0 (LBTerm.fix m i) = true := fun i => by simpa [closedn] using hcm
  have hfixc' : ∀ i, closedn 0 (LBTerm.fix m' i) = true := fun i => by simpa [closedn] using hcm'
  have hρ : List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧
      LBEval fl lenv a a ∧ LBEval fl lenv b b ∧ VRel fl lenv j a b) (fixSubst m) (fixSubst m') :=
    forall₂_fixSubst hlen fun i => ⟨hfixc i, hfixc' i, .atom rfl, .atom rfl, ih j hj i⟩
  have hfn : CR fl lenv j (substl (fixSubst m) d.body) (substl (fixSubst m') d'.body) :=
    hbody j _ _ hρ (by simp [fixSubst]) idx d d' hd hd'
  have hcfn := cl_cunfoldFix (hfixc idx)
    (by simp [cunfoldFix, hd] : cunfoldFix m idx = some (d.principalArgIdx, substl (fixSubst m) d.body))
  have hcfn' := cl_cunfoldFix (hfixc' idx)
    (by simp [cunfoldFix, hd'] : cunfoldFix m' idx = some (d'.principalArgIdx, substl (fixSubst m') d'.body))
  have happ := cr_mkApps hcl hfl (j := j)
    (hargs.imp fun _ _ ⟨x₁, x₂, x₃, x₄, x₅⟩ => ⟨x₁, x₂, cr_of_vrel x₃ x₄ (dite_lt_iff.mp x₅).2⟩) hcfn hcfn' hfn
  have hcl₁ : closedn 0 (mkApps (substl (fixSubst m) d.body) argsl) = true :=
    cl_mkApps.mpr ⟨hcfn, fun a ha => (forall₂_mem_left hargs a ha).choose_spec.1⟩
  have hcl₂ : closedn 0 (mkApps (substl (fixSubst m') d'.body) argsr) = true :=
    cl_mkApps.mpr ⟨hcfn', fun b hb => (forall₂_mem_left hargs.flip b hb).choose_spec.2.1⟩
  obtain ⟨v, hv, hrel⟩ := cr_app hcl hfl hcl₁ hav hcl₂ hwv happ
    (cr_of_vrel hav' hwv' (dite_lt_iff.mp hr).2) i hi w hw
  exact ⟨v, hv, dite_lt_iff.mpr ⟨by omega, hrel⟩⟩

/-- `vrel_fix` from bodies related as open terms (`ORel` with one variable per entry). -/
theorem vrel_fix_of_orel (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {m m' : List (@FixDef LBTerm)} (hlen : m.length = m'.length)
    (hcm : closednD m.length m = true) (hcm' : closednD m'.length m' = true)
    (hpa : ∀ (i : Nat) (d d' : @FixDef LBTerm), m[i]? = some d → m'[i]? = some d' →
      d.principalArgIdx = d'.principalArgIdx)
    (hb : ∀ (i : Nat) (d d' : @FixDef LBTerm), m[i]? = some d → m'[i]? = some d' →
      ORel fl lenv m.length d.body d'.body) :
    ∀ k idx, VRel fl lenv k (.fix m idx) (.fix m' idx) := by
  refine vrel_fix hcl hfl hlen hcm hcm' hpa fun j ρl ρr hρ hl i d d' hd hd' => ?_
  exact (hb i d d' hd hd').2.2 j ρl ρr hl
    (hρ.imp fun _ _ ⟨x₁, x₂, x₃, x₄, x₅⟩ => ⟨x₁, x₂, x₃, cr_of_vrel x₃ x₄ x₅⟩)

/-- Closed related fixpoints are related under every substitution. -/
theorem or_fix {S : Nat → List LBTerm → List LBTerm → Prop} {m m' : List (@FixDef LBTerm)}
    {idx : Nat} (hcm : closedn 0 (.fix m idx) = true) (hcm' : closedn 0 (.fix m' idx) = true)
    (h : ∀ k, VRel fl lenv k (.fix m idx) (.fix m' idx)) :
    OR fl lenv S (.fix m idx) (.fix m' idx) :=
  or_closed hcm hcm' fun k => cr_of_vrel (.atom rfl) (.atom rfl) (h k)

end NaturalModel.EraseSim2
