import NaturalModel.Struct3.HeadOC

set_option autoImplicit false

/-!
# Universe-polymorphic definitions realised by one closed term

`defRealC_snoc_poly`: a definition `c.{u₁ … u_nl} : T := b` added to `E` whose erasure is a closed
term `t` has `DefRealC`, when at every universe argument `ls` at which `T{ls}` is not a proposition
`t` realises the value of `b{ls}`.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)

universe u

variable {ζ : Sigs} {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ))

theorem defRealC_snoc_poly {E : Env ζ} {H : HeadSem ζ M} {nl : Nat} {T b : Expr ζ nl 0}
    {Ep₂ : ErParams (ζ.snoc (.const .def nl))} (hE₂ : EnvWF (E.snoc (.def T b))) {t : LBTerm}
    (hcst : Ep₂.cst .here = t)
    (hb : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ T{ls} : .sort u → u.eval ν0 ≠ 0 →
      Comp S (M.decode (den E M H ν0 .nil (T{ls}) Fin.elim0)) (den E M H ν0 .nil (b{ls}) Fin.elim0) t) :
    DefRealC (E.snoc (.def T b)) (H.snoc (defSem E M H b)) S Ep₂ .here := by
  intro ls u hT hu
  have hEW := entryWF_of_snoc hE₂
  obtain ⟨u₀, hT0⟩ := hEW.type
  have hT0' : E[.nil] ⊢ T : .sort u₀ := hT0
  have hT0ls : E[.nil] ⊢ T{ls} : .sort (u₀{ls}) := by simpa using hT0'.instLevel ls
  have hV0 : E[.nil] ⊢ b : T := hEW.value
  have hV : E[.nil] ⊢ b{ls} : T{ls} := hV0.instLevel ls
  change (E.snoc (.def T b))[.nil] ⊢ ((Entry.def T b).map stepP).constType{ls} : .sort u at hT
  rw [Entry.constType_map', ← Expr.map_instL] at hT
  have hTm : (E.snoc (.def T b))[.nil] ⊢ (T{ls}).map stepP : .sort (u₀{ls}) :=
    Defeq.map (Env.Prefix.step Env.Prefix.refl) hT0ls
  have heq := TypeEq.sort_inj hE₂ .nil (Defeq.uniqTy hE₂ .nil hT hTm)
  subst heq
  have C := hb ls _ hT0ls hu
  rw [hcst]
  change Comp S (M.decode (den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 .nil
      (((Entry.def T b).map stepP).constType{ls}) Fin.elim0))
    (den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 .nil
      (((Entry.def T b).map stepP).defValue{ls}) Fin.elim0) t
  rw [Entry.constType_map', Entry.defValue_map', ← Expr.map_instL, ← Expr.map_instL]
  change Comp S (M.decode (den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 .nil
      ((T{ls}).map stepP) Fin.elim0))
    (den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 .nil ((b{ls}).map stepP) Fin.elim0) t
  rw [den_snoc_closed hE₂ (H.extends_snoc _) hT0ls, den_snoc_closed hE₂ (H.extends_snoc _) hV]
  exact C

end NaturalModel.Struct3
