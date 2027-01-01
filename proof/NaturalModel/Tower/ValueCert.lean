import NaturalModel.Tower.LitInj

/-!
# The value theorem in the model of the certificate

`Certd.value_cert`: the erasure of a closed term `t` of type `Nat` evaluates to `enc k`, `t` denotes `k` in the model
of the certificate, and if the environment proves `t = n` for a literal `n`, then `n = k`.

Compared with `Certd.value` it says nothing about other set models. In exchange it does not need `InLang` or
`TowerModels`: it holds for every head with a certificate, so also for blocks with parameters and for quotients.
-/

set_option autoImplicit false

namespace NaturalModel.Tower.Cmp

open Metalean Metalean.StructSemantics
open EraseProof (natLitM)
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.SetModel.Real (RParams ErParams Ev)
open NaturalModel.Struct3 (ν0 Certd HeadClass Allow Uses ProofOracle OracleOK erS snd)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi (QL)
open NaturalModel.Struct3.SK (TreeRelK)
open NaturalModel.Struct3.SK.NT (NatAt relO_nat natLit_typed)
open NaturalModel.Struct3.SK.GP
open AsmNat (enc)

universe u

variable {κ : ℕ → Cardinal.{u}} {hm : StrictMono κ} {hi : ∀ n, (κ n).IsInaccessible} {ρ : RParams}
  {W : TreeRelK (MR hm hi ρ) LBTerm} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
  {Ep : ErParams ζ} {C : HeadClass ζ} {η : Head ζ (.inductive nSig)}

/-- **The value theorem for every certified head**: the value of the run is the number that `t` denotes in the
model of the certificate, and the only number that the environment can prove equal to `t`. -/
theorem _root_.NaturalModel.Struct3.Certd.value_cert
    (h : Certd (SR hm hi ρ) (QL hm hi ρ) (NaturalModel.Struct3.SK.structInterpK (SKX hm hi W)) E H Ep C)
    (hN : NatAt hm hi W E H η)
    {A : Allow ζ} (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : mN η) (hu : Uses pf A .nil t) :
    ∃ k : ℕ, Ev ρ (erS Ep pf .nil t) (enc k) ∧
      (∀ j : ℕ, den E (MR hm hi ρ) H ν0 .nil t Fin.elim0 =
        den E (MR hm hi ρ) H ν0 .nil (natLitM η j) Fin.elim0 ↔ j = k) ∧
      ∀ (ηeq : Head ζ (.inductive Eq.sig)), (E.get ηeq).block = Eq.block → ∀ (p : Expr ζ 0 0) (n : ℕ),
        E[.nil] ⊢ p : Quot.eqApp ηeq (.succ .zero) (mN η) t (natLitM η n) → n = k := by
  obtain ⟨⟨v, hv⟩, hR⟩ := h.real hA hpf ht hu
  obtain ⟨k, hk, rfl⟩ := (relO_nat hm hi h.wf (h.sound ν0) hN .nil trivial).1 (hR v hv).2
  let N : SetModelOf.{u} E := ⟨_, _, _, H, h.model⟩
  have key : ∀ j : ℕ, N.val t = N.val (natLitM η j) ↔ j = k := fun j =>
    ⟨fun hj => lit_inj h.wf hN.1 N _ _ (hj.symm.trans hk), fun hj => hj ▸ hk⟩
  exact ⟨k, hv, key, fun ηeq heq p n hp => (key n).1
    (val_eq_of_proof h.wf heq (EraseProof.Test.NVL.mN_typed hN.1) ht (natLit_typed hN.1 n) hp N)⟩

end NaturalModel.Tower.Cmp
