import NaturalModel.Struct3.AsmTower
import MetaleanExt.StructSemantics.Axioms
import EraseProof.Target

/-!
# Assembly structure on a structural set model

`AsmStruct M P` is the extra structure that makes a `StructModel` `M` (Metalean's structural
interface, the fields that `NaturalModel.LeanModel` and Metalean share) an assembly model: a
realizer relation `Rel c` on the decoding of every code, with

* `rel_zero`: a proposition has the total relation;
* `rel_univ`: an element of a universe is realised by `P.univR` (λ□: `□`);
* `rel_pi`: a `Π`-code of positive level has the relation `P.piR` of the relations of its domain
  and family.

`M`'s fields are not repeated; `AsmStruct` is a mixin in the manner of `QuotModel`
and `SmallModel`.

The λ□ instance of `RealizerAlg` (Kleene realizability) is in `Kleene.lean`.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof

universe u

/-- **Assembly structure** on a structural set model. -/
structure AsmStruct (M : StructModel.{u}) {Λ : Type} (P : RealizerAlg.{u} Λ) where
  /-- The realizer relation of a code. -/
  Rel : {ℓ : Nat} → (c : M.U ℓ) → M.El c → Λ → Prop
  /-- A proposition has the total relation. -/
  rel_zero : ∀ (p : M.U 0) (x : M.El p) (v : Λ), Rel p x v
  /-- The relation of a universe. -/
  rel_univ : ∀ (n : Nat) (x : M.El (M.univ n)) (v : Λ), Rel (M.univ n) x v ↔ P.univR v
  /-- The relation of a `Π`-code of positive level. -/
  rel_pi : ∀ {ℓ ℓ' : Nat} (A : M.U ℓ) (B : M.El A → M.U ℓ'), ℓ' ≠ 0 →
    ∀ (f : M.El (M.pi A B)) (v : Λ),
      Rel (M.pi A B) f v ↔ P.piR (Rel A) (fun x => Rel (B x)) (M.piEquiv A B f) v

namespace AsmStruct

variable {M : StructModel.{u}} {Λ : Type} {P : RealizerAlg.{u} Λ} (S : AsmStruct M P)

/-- `v` realises the value `o` as an element of `A`. -/
def RelO (A : M.Ty) (o : M.Obj) (v : Λ) : Prop := ∃ x : M.Elt A, M.enc A x = o ∧ S.Rel A.2 x v

theorem relO_mem {A : M.Ty} {o : M.Obj} {v : Λ} (h : S.RelO A o v) : M.Mem o A :=
  let ⟨x, hx, _⟩ := h; ⟨x, hx⟩

theorem relO_enc {A : M.Ty} {x : M.Elt A} {v : Λ} : S.RelO A (M.enc A x) v ↔ S.Rel A.2 x v :=
  ⟨fun ⟨_, hy, h⟩ => M.enc_inj A hy ▸ h, fun h => ⟨x, rfl, h⟩⟩

/-- At a proposition the realizers are all terms. -/
theorem relO_zero {A : M.Ty} (hA : A.1 = 0) {o : M.Obj} (v : Λ) : S.RelO A o v ↔ M.Mem o A := by
  obtain ⟨l, c⟩ := A
  simp only at hA
  subst hA
  exact ⟨S.relO_mem, fun ⟨x, hx⟩ => ⟨x, hx, S.rel_zero c x v⟩⟩

/-- An element of a universe is realised by `P.univR`. -/
theorem relO_univ {n : Nat} {o : M.Obj} {v : Λ} :
    S.RelO ⟨n + 1, M.univ n⟩ o v ↔ M.Mem o ⟨n + 1, M.univ n⟩ ∧ P.univR v :=
  ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, (S.rel_univ n x v).1 h⟩,
    fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, (S.rel_univ n x v).2 h⟩⟩

/-- A value of a type `tyVal A` is realised by `P.univR`. -/
theorem relO_tyVal {A : M.Ty} {v : Λ} (h : P.univR v) :
    S.RelO ⟨A.1 + 1, M.univ A.1⟩ (M.tyVal A) v :=
  ⟨_, rfl, (S.rel_univ _ _ v).2 h⟩

/-- **`propext` is realised by every term**, in every environment in which Metalean's
`propext_valid` holds. -/
theorem propext_realized {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E)
    {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}
    (heq : (E.get ηeq).block = Eq.block) (hiff : (E.get ηiff).block = Iff.block)
    (hEq : EqValid H ηeq) (hIff : IffValid H ηiff) (us : Param 0 → Nat) (v : Λ) :
    S.RelO (M.decode (den E M H us .nil (propextType ηeq ηiff) Fin.elim0)) none v := by
  have h := propext_valid (M := M) hE heq hiff hEq hIff us
  obtain ⟨c, hc, _⟩ := h
  have h0 : (M.decode (den E M H us .nil (propextType ηeq ηiff) Fin.elim0)).1 = 0 := by
    rw [hc, M.decode_tyVal]
  exact (S.relO_zero h0 v).2 (propext_valid (M := M) hE heq hiff hEq hIff us).mem_none

end AsmStruct

/-! ## The obstruction's identification fails -/

section Obstruction

variable (M : StructModel.{u})

/-- **The identification used by `propCode_obstruction` fails**: for every domain `A`, empty
ones included, the type `A → N` (level `lN ≠ 0`) is neither the proposition `A → True` nor any
other proposition. (At an empty domain all families are equal as functions, so `A → N` and
`A → N'` are the same type; what separates the type from the proposition is the level.) -/
theorem obstruction_identification_fails (A : M.Ty) {lN : Nat} (hN : lN ≠ 0) (N : M.U lN)
    (p : M.U 0) :
    M.piTy A lN (fun _ => N) ≠ ⟨0, p⟩ ∧
      M.piTy A lN (fun _ => N) ≠ M.piTy A 0 (fun _ => M.propEquiv.symm ⟨True⟩) := by
  refine ⟨M.piTy_ne_prop A hN _ p, fun h => ?_⟩
  exact M.piTy_ne_zero A hN _ ((congrArg Sigma.fst h).trans (M.piTy_zero A _))

end Obstruction

end NaturalModel.Struct3

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof

universe u'

/-! ## The assembly tower is an assembly model -/

section TowerInstance

open AsmTower Tower

variable {Λ : Type} {κ : ℕ → Cardinal.{u'}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (hΛ : Cardinal.lift.{u'} (Cardinal.mk Λ) < κ 0) (P : RealizerAlg.{u'} Λ)

theorem rel_piAt (d : PiData (U κ) (El κ)) :
    ∀ (k : ℕ) (h : Nat.imax d.l₁ d.l₂ = k), k ≠ 0 → ∀ f v,
      AsmTower.Rel hm hi hΛ (piAt hm hi hΛ P k d h) f v ↔
        P.piR (AsmTower.Rel hm hi hΛ d.A) (fun x => AsmTower.Rel hm hi hΛ (d.B x))
          (piAtE hm hi hΛ P k d h f) v
  | 0, _, h0, _, _ => absurd rfl h0
  | _ + 1, _, _, f, v => rel_mk hm hi hΛ _ _ _ f v

/-- **The assembly tower with its relations.** -/
noncomputable def asmTowerStruct : AsmStruct (asmTower κ hm hi hΛ P) P where
  Rel := AsmTower.Rel hm hi hΛ
  rel_zero _ _ _ := trivial
  rel_univ _ x v := rel_mk hm hi hΛ _ _ _ x v
  rel_pi {ℓ ℓ'} A B hl f v :=
    rel_piAt hm hi hΛ P ⟨ℓ, ℓ', A, B⟩ _ rfl (ModelCore.imax_ne_zero hl) f v

end TowerInstance


end NaturalModel.Struct3
