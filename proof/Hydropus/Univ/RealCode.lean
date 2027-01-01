import Middle.E2E.RealDataCmd
import Hydropus.Univ.TowerTransport
import MetaleanExt.StructSemantics.SetUniverse

/-!
# The end theorems for functions between types of data, without the axiom on inaccessible cardinals

`KleeneReal.code_of_realizes` states no set and no cardinal, but its proof makes a code of the set model for each type of data, and the codes
are in the universes of `Cardinal.exists_inaccessibles`. Only the first universe is needed. Here the proof takes `V_κ` with `κ` the
cardinality of `Type` in `ZFSet.{1}`, which needs no assumption.

* `code_of_realizes`: the theorem with this proof, and no axiom but those of Lean.
* `code_of_denotesD`, `code_of_runsD_tower`: the same statements as `KleeneReal.code_of_denotesD` and `KleeneReal.code_of_runsD`, with this lemma.
* `code_of_runsD`: with the premise `InfiniteChain`.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

universe u

tower_transport_mono ZFSet.type

theorem SetUniverses.TwM.ZFSet.type_mono (κ : ℕ → Cardinal.{u}) (hm : Monotone κ) (hi : ∀ n, (κ n).IsInaccessible) {n m : Nat} (h : m ≤ n) :
    SetUniverses.TwM.ZFSet.type κ hm hi m ⊆ SetUniverses.TwM.ZFSet.type κ hm hi n :=
  ZFSet.vonNeumann_subset_of_le (Cardinal.ord_le_ord.mpr (hm h))

tower_transport_mono KleeneReal.elEquiv KleeneReal.comp_code KleeneReal.foData_exact RealCode.realizable_code_data

namespace SetUniverses
open Cardinal

/-- The constant sequence of the cardinality of `Type`. -/
noncomputable def oneCard : ℕ → Cardinal.{1} := fun _ => univ.{0, 1}
theorem oneCard_mono : Monotone oneCard := monotone_const
theorem oneCard_inacc (n : ℕ) : (oneCard n).IsInaccessible := .univ

open Lean (ConstantInfo Name)
open Erasure (ErasureConfig EnvView)
open EraseProof NaturalModel.E4 NaturalModel.E4.Gen KleeneReal
open PureVeir.WeakForm (CntLinked)
open PureVeir.Proof.RcMain.Free (NumM LiveB NumRt)
open Veir (TypeAttr)
open PureVeir.Compiler (MTy)
open LcnfProof.PassB
open LcnfProof.LBEnv (rbE)
open NaturalModel.SetModel.Real (RParams)

/-- **`KleeneReal.code_of_realizes` with the proof over one universe.** -/
theorem code_of_realizes : type_of% @KleeneReal.code_of_realizes := by
  intro _ _ _ T Cs Bs ρ tb out ι X ev hb hf ht i j f hx hρ hcl hwl hc hw hout hin H fi fuel n ds K word
  let cd := @TwM.KleeneReal.dataCode.{1} oneCard oneCard_mono oneCard_inacc
  let eqv := @TwM.KleeneReal.dataEquiv.{1} oneCard oneCard_mono oneCard_inacc
  let el := @TwM.KleeneReal.elEquiv.{1} oneCard oneCard_mono oneCard_inacc ι ρ X (fun i x => rbE (ev i x)) hb (.arr (.data i) (.data j))
  let A := cd fun x => rbE (ev i x)
  let B := cd fun x => rbE (ev j x)
  let F : TwM.NaturalModel.Asm.AEl oneCard oneCard_mono oneCard_inacc
    (TwM.NaturalModel.Asm.api oneCard oneCard_mono oneCard_inacc ρ A fun _ => B) := el.symm f
  have hC : TwM.NaturalModel.Asm.Comp oneCard oneCard_mono oneCard_inacc ρ
    (TwM.NaturalModel.Asm.api oneCard oneCard_mono oneCard_inacc ρ A fun _ => B) F tb := (@TwM.KleeneReal.comp_code.{1} oneCard oneCard_mono oneCard_inacc ι ρ X (fun i x => rbE (ev i x)) hb
    (.arr (.data i) (.data j)) f tb).2 hx
  let dA : TwM.RealCode.FoData oneCard oneCard_mono oneCard_inacc ρ out A :=
    @TwM.KleeneReal.foData.{1} oneCard oneCard_mono oneCard_inacc ρ out _ (ev i) (hb i) (hf i) (ht i)
  let dB : TwM.RealCode.FoData oneCard oneCard_mono oneCard_inacc ρ out B := @TwM.KleeneReal.foData.{1} oneCard oneCard_mono oneCard_inacc ρ out _ (ev j) (hb j) (hf j) (ht j)
  let fn := fun x => TwM.RealCode.fn oneCard oneCard_mono oneCard_inacc F x
  have hF : ∀ x : X i, eqv (hb j) (fn ((eqv (hb i)).symm x)) = f x := by
    intro x
    exact congrFun (el.apply_symm_apply f) x
  have eA : ∀ x : X i, TwM.RealCode.FoData.enc oneCard oneCard_mono oneCard_inacc dA ((eqv (hb i)).symm x) = word i x := fun x => by
    show E2E.toPV (img (ev i (eqv (hb i) _))) = _
    rw [Equiv.apply_symm_apply]
  have eB : ∀ x : X i, TwM.RealCode.FoData.enc oneCard oneCard_mono oneCard_inacc dB (fn ((eqv (hb i)).symm x)) = word j (f x) := fun x => by
    show E2E.toPV (img (ev j (eqv (hb j) _))) = _
    rw [hF]
  obtain ⟨g, h1, h2, h3, h4⟩ := TwM.RealCode.realizable_code_data oneCard oneCard_mono oneCard_inacc hρ hcl hwl hc hw hout hin hC dA
    (fun _ => dB) (fun _ => TwM.KleeneReal.foData_exact oneCard oneCard_mono oneCard_inacc (hb j) (hf j) (ht j)) H fi fuel n
  refine ⟨g, h1, fun x => ?_, h3, fun x {w c y k Tx r} hg hy hT hbu hK => ?_⟩
  · have := h2 ((eqv (hb i)).symm x)
    rwa [eA, eB] at this
  · have := h4 ((eqv (hb i)).symm x) (w := w) (c := c) (y := y) (k := k) (Tx := Tx) (r := r) hg (by rw [eA]; exact hy) hT
      (by rw [eA]; exact hbu) hK
    rwa [eB] at this

copy_with code_of_denotesD := KleeneReal.code_of_denotesD, KleeneReal.code_of_realizes => SetUniverses.code_of_realizes
copy_with code_of_runsD_tower := KleeneReal.code_of_runsD, KleeneReal.code_of_denotesD => SetUniverses.code_of_denotesD

/-- **`KleeneReal.code_of_runsD` with a chain of universes of sets**, and without the axiom on inaccessible cardinals. -/
theorem code_of_runsD {X Y : Type} [NumM] [LiveB] [NumRt] {T : MTy → TypeAttr} {Cs Bs : List Name} (hU : InfiniteChain.{u}) {k₀ : Nat}
    {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {c : Name} {lenv : GlobalDeclarations} {tb : LBTerm} {out : PassBOut}
    {a : DTy X} {b : DTy Y} {f : X → Y} (hacc : realAcceptD k₀ P view cfg (.const c .nil) (two a b) fnTy = .ok (lenv, tb))
    (hrun : RunsToD P c a b f) (hp : PassesD lenv tb (idOf P) (headsOf (two a b)) out)
    (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) :
    ComputesD T out.decls.toList Cs Bs (idOf P) a b f fi fuel n :=
  hU.elim fun _ hm hi => code_of_runsD_tower hm hi hacc hrun hp H fi fuel n

end SetUniverses
