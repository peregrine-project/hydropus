import NaturalModel.Struct3.SK.GenRecR
import NaturalModel.Struct3.SK.GenDepRecr

/-!
# Blocks with recursive fields: the relation of a tree

`genSigR N k j`: one sort, no indices, constructor `c` with `k c` ordinary fields and `j c`
recursive fields of arity `0`. `RGtR`: the relation of a tree, by recursion along the tree: a
realizer is the λ□ constructor applied to realizers `ws` of the ordinary fields (each at the
value of its type in the field telescope) and `rs` of the children (each in the relation of its
child). The realizability of the recursor `recGR` (`GenRecR.lean`) by induction along trees is not
done.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

/-- One sort, no indices, constructor `c` with `k c` ordinary and `j c` recursive fields of
arity `0`. -/
abbrev genSigR (nl np N : Nat) (k j : Fin N → Nat) : IndSig where
  nlevels := nl
  nparams := np
  nsorts := 1
  nindices _ := 0
  nctors _ := N
  ctors _ c :=
    { nfields := k c, nrecFields := j c, recursiveArity := fun _ => 0, recursiveTarget := fun _ => 0 }

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {nl np N : Nat} {k j : Fin N → Nat}

/-- **The relation of a tree with children**, by recursion along the tree. -/
noncomputable def RGtR {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρG N (fun c => k c + j c)))}
    {I : Inductive ζ (genSigR nl np N k j)} {us : Fin nl → ℕ}
    {pv : Fin np → (MR hm hi (ρG N (fun c => k c + j c))).Obj}
    {x : IdxSet (MR hm hi (ρG N (fun c => k c + j c))) (genSigR nl np N k j)}
    (t : Block.Tree E (MR hm hi (ρG N (fun c => k c + j c))) H I us pv x) : LBTerm → Prop :=
  IW.rec (motive := fun _ _ => LBTerm → Prop)
    (fun _ a _ ih v => Val (ρG N (fun c => k c + j c)) v ∧
      ∃ (ws : Fin (k a.1) → LBTerm) (rs : Fin (j a.1) → LBTerm),
        v = mkApps (.construct iidG a.1.val List.nil) (List.ofFn ws ++ List.ofFn rs) ∧
        (∀ f, Val (ρG N (fun c => k c + j c)) (ws f) ∧
          (SR hm hi (ρG N (fun c => k c + j c))).RelO
            ((MR hm hi (ρG N (fun c => k c + j c))).decode
              (den E (MR hm hi (ρG N (fun c => k c + j c))) H us
                (I.params ++ (I.ctors 0 a.1).ordinaryTeleAux f.val f.isLt.le)
                ((I.ctors 0 a.1).ordinary f).type
                (Fin.append pv (fun i : Fin f.val => a.2.1 (i.castLE f.isLt.le))))) (a.2.1 f) (ws f)) ∧
        ∀ b, ih b (rs b.1))
    t

section values

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M}
  {I : Inductive ζ (genSigR nl np N k j)} {us : Fin nl → Nat} {pv : Fin np → M.Obj}
  {S : SmallModelK M}

/-- `lamLv` over a telescope of length `0`. -/
theorem lamLv_zero {ℓ : Nat} {ν : Param ℓ → Nat} {n : Nat} (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n (n + 0))
    (u : Nat) (γ : Fin n → M.Obj) (B : (Fin 0 → M.Obj) → M.Obj) :
    lamLv E M H ν Γ Δ u γ B = B Fin.elim0 := by
  obtain rfl := eq_of_heq (Tele.heq_nil Δ le_rfl)
  rfl

/-- **The value of a recursive field of arity `0`** is the value of the child. -/
theorem recFieldVals_zeroArity (x : IdxSet M (genSigR nl np N k j))
    (a : Metalean.StructSemantics.Block.Shape E M H I us pv x)
    (ch : (b : Metalean.StructSemantics.Block.Pos E M H I us pv x a) →
      Metalean.StructSemantics.Block.Tree E M H I us pv
        (Metalean.StructSemantics.Block.src E M H I us pv x a b))
    (f : Fin (j a.1))
    (h : CtxVal E M H us (Metalean.StructSemantics.Block.fieldCtx I x.1 a.1 ++
      ((I.ctors x.1 a.1).recursive f).tele) (Fin.append (Fin.append pv a.2.1) Fin.elim0)) :
    Block.recFieldVals E M H I us pv S x a ch f =
      Block.treeVal E M H I us pv S _ (ch ⟨f, Fin.elim0, h⟩) := by
  unfold Block.recFieldVals
  rw [lamLv_zero]
  exact dite_eq_left h

/-- **The induction hypothesis at a recursive field of arity `0`** is the value at the child. -/
theorem ihVals_zeroArity (u : Nat) (x : IdxSet M (genSigR nl np N k j))
    (a : Metalean.StructSemantics.Block.Shape E M H I us pv x)
    (ih : Metalean.StructSemantics.Block.Pos E M H I us pv x a → M.Obj) (f : Fin (j a.1))
    (h : CtxVal E M H us (Metalean.StructSemantics.Block.fieldCtx I x.1 a.1 ++
      ((I.ctors x.1 a.1).recursive f).tele) (Fin.append (Fin.append pv a.2.1) Fin.elim0)) :
    Metalean.StructSemantics.Block.ihVals E M H I us pv u x a ih f = ih ⟨f, Fin.elim0, h⟩ := by
  unfold Metalean.StructSemantics.Block.ihVals
  rw [lamLv_zero]
  exact dite_eq_left h

/-- **The recursor at a tree with children** of arity `0`: the minor premise applied to the
fields, the values of the children and the recursor at the children. -/
theorem recVal_supR (u : Nat) (mins : (s : Fin 1) → Fin N → M.Obj)
    (x : IdxSet M (genSigR nl np N k j)) (a : Metalean.StructSemantics.Block.Shape E M H I us pv x)
    (ch : (b : Metalean.StructSemantics.Block.Pos E M H I us pv x a) →
      Metalean.StructSemantics.Block.Tree E M H I us pv
        (Metalean.StructSemantics.Block.src E M H I us pv x a b))
    (h : ∀ f : Fin (j a.1), CtxVal E M H us (Metalean.StructSemantics.Block.fieldCtx I x.1 a.1 ++
      ((I.ctors x.1 a.1).recursive f).tele) (Fin.append (Fin.append pv a.2.1) Fin.elim0)) :
    Block.recVal E M H I us pv S u mins x (.sup x a ch) = appChain (mins x.1 a.1)
      (Fin.append (Fin.append a.2.1 fun f => Block.treeVal E M H I us pv S _ (ch ⟨f, Fin.elim0, h f⟩))
        fun f => Block.recVal E M H I us pv S u mins _ (ch ⟨f, Fin.elim0, h f⟩)) := by
  rw [Block.recVal_sup]
  congr 2
  · congr 1
    funext f
    exact recFieldVals_zeroArity x a ch f (h f)
  · funext f
    exact ihVals_zeroArity u x a _ f (h f)

end values

end NaturalModel.Struct3.SK.GP
