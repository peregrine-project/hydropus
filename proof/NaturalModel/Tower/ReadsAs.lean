import NaturalModel.Tower.LitInj
import NaturalModel.AdeqUni.Eval

/-!
# The value theorem for the set models of the adequacy statement

`Certd.reads`: in a certified environment, the erasure of a closed term `t` of type `Nat` evaluates to the
encoding of a number `k`, and the denotation of `t` reads back to `k` (`NatReading`) in every model of the
environment in every model `metaleanModel C` of Lean in sets. This is the conclusion `ReadsAs` of
`Middle/AllProg/Kernel.lean`, for the erasure `erS` of the certificate.
-/

set_option autoImplicit false

namespace NaturalModel.Tower.Cmp

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.Struct3 (ν0 Certd HeadClass Allow Uses ProofOracle OracleOK erS)
open NaturalModel.Struct3.SK (TreeRelK)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.NT (NatAt)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi (QL)
open NaturalModel.SetModel.Real (RParams ErParams Ev)
open AsmNat (enc)

universe u

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive nSig)}

/-- A model of `E` in a model of Lean is one of the set models of the value theorem. -/
noncomputable def SetModelOf.ofLean (M : LM.LeanModel.{u}) {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) : SetModelOf.{u} E :=
  ⟨M.tagged, M.taggedQuot, M.blocksT, H, hM⟩

/-- The type of numbers is not a proposition. -/
theorem natAbove_of_block (hn : (E.get η).block = nBlock) : LM.Init.NatAbove E η := by
  unfold LM.Init.NatAbove
  rw [hn]
  exact Nat.succ_ne_zero _

/-- The value in the set model of a model of Lean is the closed denotation of the adequacy statement. -/
theorem SetModelOf.ofLean_val (M : LM.LeanModel.{u}) {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (t : Expr ζ 0 0) :
    (SetModelOf.ofLean M hM).val t = LM.denC M E H t := by
  have hν : (ν0 : Fin 0 → ℕ) = fun _ => 0 := Subsingleton.elim _ _
  unfold SetModelOf.val LM.denC
  rw [hν]
  rfl

variable {κ : ℕ → Cardinal.{u}} {hm : StrictMono κ} {hi : ∀ n, (κ n).IsInaccessible} {ρ : RParams}
  {W : TreeRelK (MR hm hi ρ) LBTerm} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} {C : HeadClass ζ}

/-- **The value theorem in the form of the adequacy statement.** -/
theorem _root_.NaturalModel.Struct3.Certd.reads
    (h : Certd (SR hm hi ρ) (QL hm hi ρ) (NaturalModel.Struct3.SK.structInterpK (SKX hm hi W)) E H Ep C)
    (hT : TowerModels hm hi E) (hN : NatAt hm hi W E H η)
    {A : Allow ζ} (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) (hL : InLang E pf A η) {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : mN η)
    (hu : Uses pf A .nil t) :
    ∃ k : ℕ, Ev ρ (erS Ep pf .nil t) (enc k) ∧
      ∀ (M : LM.LeanModel.{u}) (H' : HeadSem ζ M.tagged), Models M.taggedQuot M.blocksT E H' →
        LM.Init.NatReading M E H' η (LM.denC M E H' t) k := by
  obtain ⟨k, hk, hv⟩ := h.value hT hN hA hpf hL ht hu
  exact ⟨k, hk, fun M H' hM => LM.Init.natReading_of_eq M hM h.wf (natAbove_of_block hN.1)
    ((SetModelOf.ofLean_val M hM t).symm.trans
      ((hv (.ofLean M hM)).trans (SetModelOf.ofLean_val M hM (natLitM η k))))⟩

/-- `Certd.reads` at the set models `metaleanModel C`, as in `ReadsAs`. A chain of cardinals in universe `u`
gives a model in universe `u + 1`, so the certificate is over that universe. -/
theorem _root_.NaturalModel.Struct3.Certd.readsAs
    {κ : ℕ → Cardinal.{u + 1}} {hm : StrictMono κ} {hi : ∀ n, (κ n).IsInaccessible}
    {W : TreeRelK (MR hm hi ρ) LBTerm} {H : HeadSem ζ (MR hm hi ρ)}
    (h : Certd (SR hm hi ρ) (QL hm hi ρ) (NaturalModel.Struct3.SK.structInterpK (SKX hm hi W)) E H Ep C)
    (hT : TowerModels hm hi E) (hN : NatAt hm hi W E H η)
    {A : Allow ζ} (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) (hL : InLang E pf A η) {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : mN η)
    (hu : Uses pf A .nil t) :
    ∃ k : ℕ, Ev ρ (erS Ep pf .nil t) (enc k) ∧
      ∀ (S : LM.SetInst.SetChain.{u}) (H' : HeadSem ζ (LM.SetInst.metaleanModel S).tagged),
        Models (LM.SetInst.metaleanModel S).taggedQuot (LM.SetInst.metaleanModel S).blocksT E H' →
        LM.Init.NatReading (LM.SetInst.metaleanModel S) E H' η
          (LM.denC (LM.SetInst.metaleanModel S) E H' t) k := by
  obtain ⟨k, hk, hv⟩ := h.reads hT hN hA hpf hL ht hu
  exact ⟨k, hk, fun S H' hM => hv _ H' hM⟩

end NaturalModel.Tower.Cmp
