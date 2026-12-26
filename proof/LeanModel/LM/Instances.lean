import LM.Interface
import MetaleanExt.StructSemantics.BlockInterp
import Metalean.SetTheory.Cardinal.Inaccessible

/-!
# The fields of `LM.LeanModel` are satisfiable

`ofStruct M S Q` is a `LeanModel` built from a structural model `M` (Metalean's `StructModel`:
`Π`, universes, `Ω`), a universe chain `S` (Metalean's `SmallModel`: what each universe
classifies) and quotient codes `Q`. The universe chain is the parameter `S`: the other formers
are derived from it as the codes of their universal objects in `Type` (`Σ`, finite enumerations,
indexed W-types), and from `Ω` (truncation, equality). `ofStruct_piMono`: such a model satisfies
the extension `PiMono`.

`towerLeanModel κ hm hi` is the instance at the tower model of a strictly increasing sequence of
inaccessible cardinals (Metalean's `towerModel`, `towerSmallI`, `towerQuot`), and
`exists_leanModel` gives one from Metalean's axiom `Cardinal.exists_inaccessibles`.

A trivial model (every type a singleton) does not exist: `fin 0` decodes to `Fin 0`.
-/

namespace LM

open Metalean.StructSemantics

universe w

variable (M : StructModel.{w}) (S : SmallModel M) (Q : QuotModel M)

namespace OfStruct

/-- A level `m ≥ 1` is the successor of `m - 1`. -/
theorem succ_pred_of_pos {m : Nat} (h : 1 ≤ m) : m - 1 + 1 = m := Nat.sub_add_cancel h

/-- The code at level `m ≥ 1` of a type small at `m - 1`. -/
noncomputable def codeAt {m : Nat} (h : 1 ≤ m) {X : Type w} (hX : S.Small (m - 1) X) : M.U m :=
  M.castU (succ_pred_of_pos h) (S.code hX)

noncomputable def codeAtEquiv {m : Nat} (h : 1 ≤ m) {X : Type w} (hX : S.Small (m - 1) X) :
    M.El (codeAt M S h hX) ≃ X :=
  (M.toModelCore.elCast _ _).trans (S.codeEquiv hX)

/-- `Σ` at level `max 1 (max ℓ ℓ')`. -/
noncomputable def sig {ℓ ℓ' : Nat} (A : M.U ℓ) (B : M.El A → M.U ℓ') :
    M.U (max 1 (max ℓ ℓ')) :=
  codeAt M S (le_max_left _ _)
    (S.sigma (S.el (by omega) A) fun x => S.el (by omega) (B x))

noncomputable def sigEquiv {ℓ ℓ' : Nat} (A : M.U ℓ) (B : M.El A → M.U ℓ') :
    M.El (sig M S A B) ≃ Σ x, M.El (B x) :=
  codeAtEquiv M S _ _

/-- W-types: the code of the indexed W-type of the decoded polynomial. -/
noncomputable def W {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : M.U ℓ) => M.El A) k)
    (i : M.El P.I) : M.U (k + 1) :=
  S.code (S.iw (A := fun i => M.El (P.A i)) (B := fun i a => M.El (P.B i a)) (src := P.src)
    (fun _ => S.el P.hA _) (fun _ _ => S.el P.hB _) i)

noncomputable def wEquiv {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : M.U ℓ) => M.El A) k)
    (i : M.El P.I) :
    M.El (W M S P i) ≃ IW (fun i => M.El (P.A i)) (fun i a => M.El (P.B i a)) P.src i :=
  S.codeEquiv _

noncomputable def sup {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : M.U ℓ) => M.El A) k)
    {i : M.El P.I} (a : M.El (P.A i))
    (f : (b : M.El (P.B i a)) → M.El (W M S P (P.src i a b))) : M.El (W M S P i) :=
  (wEquiv M S P i).symm (.sup i a fun b => wEquiv M S P _ (f b))

theorem sup_good {k : Nat} (P : NaturalModel.IPoly (fun ℓ (A : M.U ℓ) => M.El A) k) :
    IPFunctor.W.IsGood (P := P.toIPF) (X := fun i => M.El (W M S P i)) (sup M S P) where
  inj := by
    intro i a a' f f' h
    have h' := (wEquiv M S P i).symm.injective h
    injection h' with _ h2 h3
    subst h2
    refine ⟨rfl, heq_of_eq (funext fun b => ?_)⟩
    exact (wEquiv M S P _).injective (congrFun (eq_of_heq h3) b)
  ind := by
    intro C hC
    have key : ∀ i (w : IW (fun i => M.El (P.A i)) (fun i a => M.El (P.B i a)) P.src i),
        C i ((wEquiv M S P i).symm w) := by
      intro i w
      induction w with
      | sup i a g ih =>
        have hg : (fun b => wEquiv M S P (P.src i a b) ((wEquiv M S P (P.src i a b)).symm (g b))) =
            g := funext fun b => Equiv.apply_symm_apply _ _
        have h := hC i a (fun b => (wEquiv M S P _).symm (g b)) ih
        have e : sup M S P a (fun b => (wEquiv M S P _).symm (g b)) =
            (wEquiv M S P i).symm (.sup i a g) :=
          congrArg (fun f => (wEquiv M S P i).symm (IW.sup (A := fun i => M.El (P.A i))
            (B := fun i a => M.El (P.B i a)) (src := P.src) i a f)) hg
        exact e ▸ h
    intro i x
    have := key i (wEquiv M S P i x)
    exact (congrArg (C i) ((wEquiv M S P i).symm_apply_apply x)).mp this

end OfStruct

open OfStruct in
/-- **A `LeanModel` from a structural model, a universe chain and quotients.** -/
noncomputable def ofStruct : LeanModel.{w} where
  toModelCore := M.toModelCore
  sig := sig M S
  sigEquiv := sigEquiv M S
  trunc A := M.propEquiv.symm ⟨Nonempty (M.El A)⟩
  trunc_iff A := by rw [M.prop_nonempty_iff, Equiv.apply_symm_apply]
  eq A a b := M.propEquiv.symm ⟨a = b⟩
  eq_iff A a b := by rw [M.prop_nonempty_iff, Equiv.apply_symm_apply]
  quot A r := Q.quot A fun a b => Nonempty (M.El (r a b))
  quotEquiv A r := Q.quotEquiv A _
  fin n := S.code (S.fin 0 n)
  finEquiv n := (S.codeEquiv _).trans Equiv.ulift
  W := W M S
  sup := sup M S
  sup_good := sup_good M S
  omega := M.propEquiv
  omega_spec := M.prop_nonempty_iff
  Small := S.Small
  small_el := S.el
  small_ofInjective := S.ofInjective
  small_sigma := S.sigma
  small_punit := S.punit
  small_fin := S.fin
  small_iw := S.iw
  code := S.code
  codeEquiv := S.codeEquiv

/-- A model built from a structural model has injective `Π`-codes. -/
theorem ofStruct_piMono : (ofStruct M S Q).PiMono := ⟨M.pi_inj⟩

/-- **The instance at a tower of inaccessibles**: the universe chain is the tower. -/
noncomputable def towerLeanModel (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) : LeanModel.{w} :=
  ofStruct (towerModel κ hm hi) (towerSmallI κ hm hi) (towerQuot κ hm hi)

/-- In the tower instance, `Small k X` is `#X < κ k`. -/
theorem towerLeanModel_small (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (k : Nat) (X : Type w) :
    (towerLeanModel κ hm hi).Small k X ↔ Cardinal.mk X < κ k := Iff.rfl

/-- A `LeanModel` with injective `Π`-codes exists, from `Cardinal.exists_inaccessibles`. -/
theorem exists_leanModel : ∃ M : LeanModel.{w}, M.PiMono := by
  obtain ⟨κ, hm, hi⟩ := Cardinal.exists_inaccessibles.{w}
  exact ⟨towerLeanModel κ hm hi, ofStruct_piMono _ _ _⟩

end LM
