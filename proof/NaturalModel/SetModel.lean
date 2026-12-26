import NaturalModel.SetW

/-!
# Metalean's set model is a `LeanModel`

`setModel` is the `LeanModel` whose codes of level `ℓ` are the elements of Metalean's set
`ZFSet.sort ℓ` (written `S_ ℓ`), decoded by membership, with the type formers of `SetCodes.lean` and the W-types
of `SetW.lean`. The constructor map of a W-type is the encoding of `IPFunctor.W.mk` (`ssup`); it
is a good algebra because the members of the W-set are the trees (`wsetEquiv`).
-/

namespace NaturalModel.SetModel

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

section W

variable {k : Nat} (P : IPoly (fun ℓ (A : SU.{u} ℓ) => SEl A) k)

/-- The W-type code. -/
noncomputable def sW (i : SEl P.I) : SU.{u} (k + 1) := ⟨wset P i, wset_mem P i⟩

/-- The constructor map of the W-type. -/
noncomputable def ssup {i : SEl P.I} (a : SEl (P.A i))
    (f : (b : SEl (P.B i a)) → SEl (sW P (P.src i a b))) : SEl (sW P i) :=
  (wsetEquiv P i).symm (.mk (P := P.toIPF) a fun b => wsetEquiv P _ (f b))

theorem ssup_good : IPFunctor.W.IsGood (P := P.toIPF) (X := fun i => SEl (sW P i)) (ssup P) where
  inj := by
    intro i a a' f f' h
    have h' := (wsetEquiv P i).symm.injective h
    injection h' with h1 h2 h3
    subst h2
    refine ⟨rfl, heq_of_eq (funext fun b => ?_)⟩
    exact (wsetEquiv P _).injective (congrFun (eq_of_heq h3) b)
  ind := by
    intro C hC
    have key : ∀ i (w : IPFunctor.W P.toIPF i), C i ((wsetEquiv P i).symm w) := by
      intro i w
      induction w with
      | @mk i a g ih =>
        have h := hC i a (fun b => (wsetEquiv P _).symm (g b)) ih
        have hg : (fun b => wsetEquiv P _ ((wsetEquiv P _).symm (g b))) = g :=
          funext fun b => Equiv.apply_symm_apply _ _
        unfold ssup at h
        rw [hg] at h
        exact h
    intro i x
    have := key i (wsetEquiv P i x)
    exact (congrArg (C i) ((wsetEquiv P i).symm_apply_apply x)).mp this

end W

/-- **Metalean's set model as a `LeanModel`.**
The model assumes a tower of universes: its universes `ZFSet.sort ℓ` rest on Metalean's axiom
`Cardinal.exists_inaccessibles`. -/
noncomputable def setModel : LeanModel.{u + 1} where
  U := SU.{u}
  El A := SEl A
  univ := suniv
  univEquiv _ := Equiv.refl _
  pi := spi
  piEquiv := spiEquiv
  sig := ssig
  sigEquiv := ssigEquiv
  prop_subsingleton := sprop_subsingleton
  trunc := strunc
  trunc_iff := strunc_iff
  eq := seq
  eq_iff := seq_iff
  quot := squot
  quotEquiv := squotEquiv
  fin := sfin
  finEquiv := sfinEquiv
  W := sW
  sup := ssup
  sup_good := ssup_good

theorem setModel_U (ℓ : Nat) : setModel.{u}.U ℓ = {A : ZFSet.{u} // A ∈ S_ ℓ} := rfl

theorem setModel_El {ℓ : Nat} (A : setModel.{u}.U ℓ) : setModel.El A = ↥A.1 := rfl

/-- The `Π`-code of the set model is Metalean's denotation of `∀`: `Aczel.pi`. -/
theorem setModel_pi_val {ℓ ℓ' : Nat} (A : setModel.{u}.U ℓ) (B : setModel.El A → setModel.U ℓ') :
    (setModel.pi A B).1 = Aczel.pi A.1 (ext A fun x => (B x).1) := rfl

/-- The universe codes of the set model are Metalean's denotations of `Sort ℓ`. -/
theorem setModel_univ_val (ℓ : Nat) : (setModel.{u}.univ ℓ).1 = S_ ℓ := rfl

/-- The set model validates `propext` and `Classical.choice`. -/
theorem setModel_classical : setModel.{u}.Classical where
  propext p q h := by
    apply Subtype.ext
    have hp := mem_truth.mp p.2
    have hq := mem_truth.mp q.2
    have hne : ∀ r : SU.{u} 0, Nonempty (SEl r) ↔ r.1 = verum := by
      intro r
      constructor
      · rintro ⟨z, hz⟩
        exact eq_verum_of_mem r.2 hz
      · intro hr
        exact ⟨⟨proof, hr ▸ proof_mem_verum⟩⟩
    have h' : p.1 = verum ↔ q.1 = verum := (hne p).symm.trans (h.trans (hne q))
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · rw [hp, hq]
    · exact absurd (h'.mpr hq) (by rw [hp]; exact falsum_ne_verum)
    · exact absurd (h'.mp hp) (by rw [hq]; exact falsum_ne_verum)
    · rw [hp, hq]
  choice A := by
    classical
    refine ⟨(setModel.piEquiv _ _).symm fun t => ?_⟩
    have : Nonempty (SEl A) := (strunc_iff A).mp ⟨t⟩
    exact Classical.choice this

end NaturalModel.SetModel
