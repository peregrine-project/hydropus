import Hydropus.Univ.PartialSKRec
import Hydropus.Univ.PartialAsm
import Hydropus.Univ.PartialInv
import NaturalModel.Struct3.SK.AsmK
import NaturalModel.Struct3.BlockKB

/-!
# The model with realizers, from finitely many universes

`EnvP.exists_jsoundK`: from `k + 1` universes of sets, one assembly tower over the realizers `kleene ρ`, with a chosen relation on the trees of
each block, in which each set of judgements that all have derivations at levels `≤ k` is sound (`JSound`). The sequence of cardinals continues
with the last one. The levels above `k` have no universe there, and the rule for `Sort` is not sound at them (`not_sound_sort`).
-/

set_option autoImplicit false
set_option Elab.async false

universe u w

open Metalean

partial_source NaturalModel.Struct3.SK.AsmK skip structInterpK structInterpK_classical asmSmallKK rel_codeKK asmIndKK asmKK_models_of_extension
    asmKK_models_of_classical_extension with
  "open Metalean Metalean.StructSemantics Cardinal Set\n" =>
    "open Metalean Metalean.StructSemantics Cardinal Set\nopen _root_.Metalean.StructSemantics (small_code)\n"
  "open AsmTower Tower\n" => "open AsmTower _root_.NaturalModel.Struct3.AsmTower Tower _root_.Metalean.StructSemantics.Tower\nopen _root_.NaturalModel.Struct3 (RealizerAlg)\n"
  "(hm : StrictMono κ)" => "(hm : Monotone κ)"

/-! ## Valid heads, for codes that depend on the block

`HeadOKK Q S E H W`, `HeadOKK.rules`, `HeadOKK.sound`, `exists_headOKK`: the text of `HeadOKP` and `EnvP.exists_model`, with `SmallModelK`. -/

partial_source Hydropus.Univ.PartialEnv skip TeleP tgtSubst srcSubst BlockP Insts.prev EnvP TeleP.snd BlockP.snd constMem_there constMem_here
    quotEq_there with
  "namespace Pm.Metalean.StructSemantics" => "namespace NaturalModel.Struct3.SK\nopen Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3"
  "/-! ## The theorems -/" => "end NaturalModel.Struct3.SK\n#exit"
  "end Pm.Metalean.StructSemantics" => "end NaturalModel.Struct3.SK"
  "partial_transport Metalean.StructSemantics.QuotHeadOK.there" => ""
  "SmallModel M" => "SmallModelK M"
  "HeadOKP" => "HeadOKK"
  "theorem EnvP.exists_model" => "theorem exists_headOKK"

namespace Pm.NaturalModel.Struct3.SK

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.Struct3.AsmTower Cardinal
open _root_.Metalean.StructSemantics (small_code iwBound)
open _root_.NaturalModel.Struct3 (RealizerAlg kleene ν0)
open _root_.NaturalModel.SetModel.Real (RParams)

section small

variable {Λ : Type} {κ : ℕ → Cardinal.{u}} (hm : Monotone κ) (hi : ∀ n, (κ n).IsInaccessible) (hΛ : Cardinal.lift.{u} #Λ < κ 0)
  (P : RealizerAlg.{u} Λ)

/-- The small types of the assembly tower. The relation of their codes is full. -/
noncomputable def asmSmall : SmallModel (asmTower κ hm hi hΛ P) :=
  let S := towerSmall κ hm hi
  ⟨fun k X => #X < κ k, S.el, S.ofInjective, S.sigma, S.punit, S.fin, S.iw, fun h => smallCode hm hi hΛ (fun _ => True) h,
    fun {k X} h => (Classical.choose_spec (small_code (κ := κ k) X h)).some⟩

/-- **Small types whose tree codes carry the relation of their block.** -/
noncomputable def asmSmallKK (W : TreeRelK (asmTower κ hm hi hΛ P) Λ) : SmallModelK (asmTower κ hm hi hΛ P) :=
  ⟨asmSmall hm hi hΛ P, fun h => codeKA hm hi hΛ P W h, fun h => (Classical.choose_spec (small_code _ h)).some⟩

/-- **The relation of a tree code** is the relation of its block at its arguments. -/
theorem rel_codeKK (W : TreeRelK (asmTower κ hm hi hΛ P) Λ) {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (asmTower κ hm hi hΛ P)} {ι : IndSig}
    {I : Inductive ζ ι} {us : Fin ι.nlevels → ℕ} {pv : Fin ι.nparams → (asmTower κ hm hi hΛ P).Obj} {x : IdxSet (asmTower κ hm hi hΛ P) ι}
    {k : ℕ} (h : (asmSmallKK hm hi hΛ P W).Small k (Block.Tree E (asmTower κ hm hi hΛ P) H I us pv x))
    (y : (asmTower κ hm hi hΛ P).El ((asmSmallKK hm hi hΛ P W).codeK h)) (v : Λ) :
    (asmTowerStruct hm hi hΛ P).Rel ((asmSmallKK hm hi hΛ P W).codeK h) y v ↔ W E H I us pv x ((asmSmallKK hm hi hΛ P W).codeKEquiv h y) v :=
  rel_mk hm hi hΛ _ _ _ y v

end small

/-! ## The finite chain -/

/-- The cardinals of `k + 1` universes of sets, continued with the last one: the levels `≤ k` are good, those above are not. -/
theorem exists_chainSeq {k : ℕ} {U : ℕ → ZFSet.{u}} (h : SetUniverses.SetChain (k + 1) U) :
    ∃ κ : ℕ → Cardinal.{u}, Monotone κ ∧ (∀ n, (κ n).IsInaccessible) ∧ ∀ ℓ, GoodAt κ ℓ ↔ ℓ ≤ k := by
  choose κ hκ hU using fun n : ℕ => (h.universe_at (min n k) (by omega)).eq_vonNeumann
  have hlt : ∀ n < k, κ n < κ (n + 1) := fun n hn => by
    have := h.mem_succ n (by omega)
    have e1 := hU n
    have e2 := hU (n + 1)
    rw [Nat.min_eq_left (by omega)] at e1 e2
    rw [e1, e2, ZFSet.vonNeumann_mem_vonNeumann_iff] at this
    exact ord_lt_ord.1 this
  have heq : ∀ n, k ≤ n → κ n = κ (n + 1) := fun n hn =>
    have := (hU n).symm.trans ((congrArg U (by omega)).trans (hU (n + 1)))
    le_antisymm (ord_le_ord.1 (ZFSet.vonNeumann_subset_vonNeumann_iff.1 this.subset))
      (ord_le_ord.1 (ZFSet.vonNeumann_subset_vonNeumann_iff.1 this.symm.subset))
  refine ⟨κ, monotone_nat_of_le_succ fun n => ?_, hκ, fun ℓ => ⟨fun hg => ?_, fun hℓ j hj => hlt j (by omega)⟩⟩
  · exact (lt_or_ge n k).elim (fun hn => (hlt n hn).le) fun hn => (heq n hn).le
  · by_contra hℓ
    obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
    exact (hg j rfl).ne (heq j (by omega))

variable {κ : ℕ → Cardinal.{u}} (hm : Monotone κ) (hi : ∀ n, (κ n).IsInaccessible) (ρ : RParams)

/-- The assembly tower over the realizers of the program `ρ`. -/
noncomputable abbrev MR : StructModel.{u} := asmTower κ hm hi (_root_.NaturalModel.Struct3.LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ)

/-- Its relations. -/
noncomputable abbrev SR : AsmStruct (MR hm hi ρ) (kleene.{u} ρ) := asmTowerStruct hm hi (_root_.NaturalModel.Struct3.LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ)

/-- Its quotient codes. -/
noncomputable abbrev QR : QuotModel (MR hm hi ρ) := asmQuot hm hi (_root_.NaturalModel.Struct3.LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ)

/-- Its small types, with the relation `T` on the trees. -/
noncomputable abbrev KR (T : TreeRelK (MR hm hi ρ) LBTerm) : SmallModelK (MR hm hi ρ) :=
  asmSmallKK hm hi (_root_.NaturalModel.Struct3.LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ) T

/-- **The judgements in the bound are sound in one assembly tower**, from `k + 1` universes of sets. As `EnvP.exists_jsound`, with the realizers
`kleene ρ` and any relation `T` on the trees of the blocks. -/
theorem _root_.Pm.Metalean.StructSemantics.EnvP.exists_jsoundK {k : ℕ} {U : ℕ → ZFSet.{u}} (hU : SetUniverses.SetChain (k + 1) U) {ζ : Sigs}
    {E : Env ζ} {W : Insts ζ} (h : EnvP (· ≤ k) E W) (hE : EnvWF E) (ρ : RParams)
    (T : ∀ {κ : ℕ → Cardinal.{u}} (hm : Monotone κ) (hi : ∀ n, (κ n).IsInaccessible), TreeRelK (MR hm hi ρ) LBTerm) : ∃ (κ : ℕ → Cardinal.{u})
      (hm : Monotone κ) (hi : ∀ n, (κ n).IsInaccessible) (H : HeadSem ζ (MR hm hi ρ)),
      (∀ ℓ, (MR hm hi ρ).Good ℓ ↔ ℓ ≤ k) ∧ HeadOKK (QR hm hi ρ) (KR hm hi ρ (T hm hi)) E H W ∧ ∀ J : Pm.NaturalModel.E4.Gen.Judg ζ,
        (∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → DG E (· ≤ k) W ν0 Γ a b t) → Pm.NaturalModel.E4.Gen.JSound E H J := by
  obtain ⟨κ, hm, hi, hg⟩ := exists_chainSeq hU
  have hG : ∀ ℓ, ℓ ≤ k → (MR hm hi ρ).Good ℓ := fun ℓ => (hg ℓ).2
  obtain ⟨H, hok⟩ := exists_headOKK (Q := QR hm hi ρ) (S := KR hm hi ρ (T hm hi)) hG h hE
  exact ⟨κ, hm, hi, H, hg, hok, fun J hJ => ⟨fun h => (hJ h).defeq, fun h => hok.sound hE hG ν0 (hJ h)⟩⟩

/-- **What fails above the bound**: at a level that is not good, no type is a member of its sort. The rule `Sort l : Sort (l + 1)` is not
sound there. A judgement with levels `≤ k` does not use it (`EnvP.exists_jsoundK`). -/
theorem not_sound_sort {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ℓ : ℕ} {ν : Param ℓ → ℕ} {l : Level ℓ}
    (hl : ¬ M.Good (l.eval ν + 1)) : ¬ Sound E M H ν .nil (.sort l) (.sort l) (.sort l.succ) := fun h => by
  have hm := (h Fin.elim0 trivial).2
  rw [den_sort (l := l.succ), sortVal, M.decode_tyVal, Level.eval_succ] at hm
  exact M.not_mem_univ hl _ hm

end Pm.NaturalModel.Struct3.SK

/-- info: 'Pm.Metalean.StructSemantics.EnvP.exists_jsoundK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pm.Metalean.StructSemantics.EnvP.exists_jsoundK
