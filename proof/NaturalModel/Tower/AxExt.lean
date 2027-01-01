import NaturalModel.Tower.Value

/-!
# Environments with justified axioms

`AxExt E E' pre`: the environment `E'` extends `E`, and each axiom that it adds is justified. An axiom is justified if

* it is `propext`, `Quot.sound` or `Classical.choice` of `ClassicalEnv.E`, for blocks `Eq`, `Iff`, `Nonempty` at any place; or
* its type has an element in an environment that extends the current one by justified axioms (`AxExt.inhab`).

The second case contains the axioms whose type is one of the three up to conversion (`AxExt.conv`), and also those that speak of a
block that is not literally the one of `ClassicalEnv.E`, if the classical axiom for a copy of the block gives an element.

`AxExt.models`: a model extends along justified axioms. `towerModels_of_axOK`: an environment with justified axioms only has a model
in every assembly tower. The order of the declarations plays no role, and `E` does not have to begin with `ClassicalEnv.E`.
-/

set_option autoImplicit false

namespace NaturalModel.Tower.Cmp

open CategoryTheory Metalean Metalean.StructSemantics Metalean.ClassicalEnv
open NaturalModel.Struct3 (asmTower asmQuot models_snoc_opaque)
open NaturalModel.Struct3.PropAx (models_snoc_propext models_snoc_quotSound)
open NaturalModel.Struct3.SK (structInterpK_classical asmSmallKK)

universe u

/-- **`E'` extends `E`, and each axiom that it adds is justified.** -/
inductive AxExt : {ζ ζ' : Sigs} → (E : Env ζ) → (E' : Env ζ') → (E.as ⟶ E'.as) → Prop
  | refl {ζ : Sigs} (E : Env ζ) : AxExt E E Env.Prefix.refl
  /-- An entry that is not an axiom. -/
  | entry {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {pre : E.as ⟶ E'.as} {sig : Sig} {e : Entry ζ' sig} :
      AxExt E E' pre → ¬ IsAxiom e → AxExt E (E'.snoc e) (Env.Prefix.step pre)
  | propext {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {pre : E.as ⟶ E'.as} {ηeq : Head ζ' (.inductive Eq.sig)}
      {ηiff : Head ζ' (.inductive Iff.sig)} : AxExt E E' pre → (E'.get ηeq).block = Eq.block →
      (E'.get ηiff).block = Iff.block → AxExt E (E'.snoc (.axiom (propextType ηeq ηiff))) (Env.Prefix.step pre)
  | quotSound {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {pre : E.as ⟶ E'.as} {ηeq : Head ζ' (.inductive Eq.sig)}
      {ηquot : Head ζ' .quot} : AxExt E E' pre → (E'.get ηeq).block = Eq.block →
      AxExt E (E'.snoc (.axiom (quotSoundType ηeq ηquot))) (Env.Prefix.step pre)
  | choice {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {pre : E.as ⟶ E'.as} {ηne : Head ζ' (.inductive Nonempty.sig)} :
      AxExt E E' pre → (E'.get ηne).block = Nonempty.block →
      AxExt E (E'.snoc (.axiom (classicalChoiceType ηne))) (Env.Prefix.step pre)
  /-- An axiom whose type has the element `a` in the extension `F`. -/
  | inhab {ζ ζ' ξ : Sigs} {E : Env ζ} {E' : Env ζ'} {F : Env ξ} {pre : E.as ⟶ E'.as} {q : E'.as ⟶ F.as} {nl : ℕ}
      {T : Expr ζ' nl 0} {a : Expr ξ nl 0} : AxExt E E' pre → AxExt E' F q → EnvWF F → F[.nil] ⊢ a : T.map q.sigs →
      AxExt E (E'.snoc (.axiom T)) (Env.Prefix.step pre)

/-- **All axioms of the environment are justified.** This does not say that they are the three classical ones: by `AxExt.inhab` an axiom of
any type that has an element is admitted, for example an axiom of the type `Nat`. No axiom of a false proposition is
(`towerModels_of_axOK`). -/
def AxOK {ζ : Sigs} (E : Env ζ) : Prop := ∃ pre : E₀.as ⟶ E.as, AxExt E₀ E pre

/-- **A model extends along justified axioms.** -/
theorem AxExt.models {M : StructModel.{u}} {Q : QuotModel M} {Ind : IndInterp M} (CI : ClassicalInterp Ind) {ζ ζ' : Sigs}
    {E : Env ζ} {E' : Env ζ'} {pre : E.as ⟶ E'.as} (h : AxExt E E' pre) :
    EnvWF E' → ∀ {H : HeadSem ζ M}, Models Q Ind E H → ∃ H' : HeadSem ζ' M, Models Q Ind E' H' ∧ H.ExtendsP pre.sigs H' := by
  induction h with
  | refl E => exact fun _ H hM => ⟨H, hM, HeadSem.ExtendsP.refl H⟩
  | @entry ζ ζ' E E' pre sig e _ hax ih =>
    intro hE H hM
    have hE' := envWF_of_snoc hE
    obtain ⟨H', hM', hX⟩ := ih hE' hM
    cases e with
    | «axiom» T => exact (hax (by constructor)).elim
    | «opaque» T =>
      obtain ⟨b, hb⟩ : ∃ b, E'[.nil] ⊢ b : T := by
        cases entryWF_of_snoc hE with | «opaque» h _ => exact ⟨_, h⟩
      exact ⟨_, models_snoc_opaque hM' hE' hb, .step hX (HeadSem.extends_snoc _ _)⟩
    | «def» T b => exact ⟨_, hM'.defn, .step hX (HeadSem.extends_snoc _ _)⟩
    | «inductive» I => exact ⟨_, hM'.ind, .step hX (HeadSem.extends_snoc _ _)⟩
    | quot η => exact ⟨_, hM'.quot, .step hX (HeadSem.extends_snoc _ _)⟩
  | propext _ heq hiff ih =>
    intro hE H hM
    obtain ⟨H', hM', hX⟩ := ih (envWF_of_snoc hE) hM
    exact ⟨_, models_snoc_propext CI hM' (envWF_of_snoc hE) heq hiff, .step hX (HeadSem.extends_snoc _ _)⟩
  | quotSound _ heq ih =>
    intro hE H hM
    obtain ⟨H', hM', hX⟩ := ih (envWF_of_snoc hE) hM
    exact ⟨_, models_snoc_quotSound hM' (envWF_of_snoc hE) heq, .step hX (HeadSem.extends_snoc _ _)⟩
  | @choice _ _ _ _ _ ηne _ hne ih =>
    intro hE H hM
    have hE' := envWF_of_snoc hE
    obtain ⟨H', hM', hX⟩ := ih hE' hM
    exact ⟨_, hM'.val (choiceVal _ _ _ ηne) (by decide) fun us => choice_valid hE' hne
      (CI.nonemptyValid _ hE' ((hM'.ok hE').ind _) hne) us, .step hX (HeadSem.extends_snoc _ _)⟩
  | @inhab ζ ζ' ξ E E' F pre q nl T a _ _ hF ha ih ih' =>
    intro hE H hM
    have hE' := envWF_of_snoc hE
    obtain ⟨H', hM', hX⟩ := ih hE' hM
    obtain ⟨HF, hMF, hXF⟩ := ih' hF hM'
    obtain ⟨l, hT⟩ : ∃ l, E'[.nil] ⊢ T : .sort l := by
      cases entryWF_of_snoc hE with | «axiom» h => exact h
    refine ⟨_, hM'.val (entry := .axiom T) (fun us => den F M HF us .nil a Fin.elim0) (by decide) fun us => ?_,
      .step hX (HeadSem.extends_snoc _ _)⟩
    have h := (soundness_env M HF us hF (headSound_of_ok hF (hMF.ok hF) us) ha .nil Fin.elim0 trivial).2
    have e := den_map (ν := us) q hXF hF (Γ := .nil) .nil hT Fin.elim0
    exact e ▸ h

/-! ## The axioms up to conversion -/

section conv

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {pre : E.as ⟶ E'.as}

/-- An axiom whose type is that of a justified axiom, up to conversion. -/
theorem AxExt.conv {nl : ℕ} {T T' : Expr ζ' nl 0} {l : Level nl} (h : AxExt E E' pre)
    (h' : AxExt E' (E'.snoc (.axiom T')) (Env.Prefix.step Env.Prefix.refl)) (hE : EnvWF (E'.snoc (.axiom T')))
    (hc : E'[.nil] ⊢ T ≡ T' : .sort l) : AxExt E (E'.snoc (.axiom T)) (Env.Prefix.step pre) := by
  let ps : Fin nl → Level nl := fun i => .param i
  refine .inhab (a := .const .here ps) h h' hE ?_
  have hc' := Defeq.map (Env.Prefix.step Env.Prefix.refl : Env.Prefix E' (E'.snoc (.axiom T'))) hc
  obtain ⟨_, hT⟩ := EntryWF.constType (Γ := (.nil : Ctx (ζ'.snoc (.const .axiom nl)) nl 0 0)) (hE.entryWF .here) ps
  have h1 := Defeq.constDF hT
  have e : (((E'.snoc (.axiom T')).get .here).constType{ps}).wkClosed (n := 0) = T'.map stepP := by
    rw [show ps = fun i => .param i from rfl, Expr.instL_param]
    rfl
  exact Defeq.defeqDF hc'.symm (e ▸ h1)

end conv

/-! ## The models -/

/-- **An environment with justified axioms only has a model in every assembly tower.** -/
theorem towerModels_of_axOK {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ζ : Sigs} {E : Env ζ}
    (h : AxOK E) (hE : EnvWF E) : TowerModels hm hi E := by
  intro Λ hΛ P W
  obtain ⟨pre, h⟩ := h
  obtain ⟨H, hM, -⟩ := h.models (structInterpK_classical (asmSmallKK hm hi hΛ P W)) hE
    (Models.nil (Q := asmQuot hm hi hΛ P))
  exact ⟨H, hM⟩

/-- `ClassicalEnv.E` has justified axioms. -/
theorem axOK_classical : AxOK ClassicalEnv.E := by
  have h1 := (AxExt.refl E₀).entry (e := .inductive Eq.block) nofun
  have h2 := h1.entry (e := .quot .here) nofun
  have h3 := h2.entry (e := .inductive Iff.block) nofun
  have h4 := h3.entry (e := .inductive Nonempty.block) nofun
  have h5 := h4.quotSound (ηeq := Head.here.there.there.there) (ηquot := Head.here.there.there)
    (by simp! [Env.get, Entry.block])
  have h6 := h5.propext (ηeq := Head.here.there.there.there.there) (ηiff := Head.here.there.there)
    (by simp! [Env.get, Entry.block]) (by simp! [Env.get, Entry.block])
  have h7 := h6.choice (ηne := Head.here.there.there) (by simp! [Env.get, Entry.block])
  exact ⟨_, h7⟩

/-- An extension without a new axiom. -/
theorem AxOK.of_forall {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} (h : AxOK E) (pre : E.as ⟶ E'.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) : AxOK E' := by
  induction hax with
  | refl => exact h
  | step _ hx ih => obtain ⟨p, hp⟩ := ih h; exact ⟨_, hp.entry hx⟩

end NaturalModel.Tower.Cmp
