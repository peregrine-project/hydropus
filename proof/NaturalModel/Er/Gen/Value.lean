import NaturalModel.Er.Gen.Cert
import NaturalModel.Tower.LitInj

/-!
# The value of an erased closed term of type `Nat`

* `nat_canon`: from the laws of the blocks alone, a realizer of an element of `Nat` is the numeral in
  the emitted constructors, and the element is this numeral. So the premise `NatReal` of
  `value_erG`, which does not say that the realizer is a value, is not needed.
* `value_nat`: **the value theorem**. An erasure of a closed term of type `Nat` over a certificate runs
  to the numeral that the term denotes, and to no other. `value_nat_lit`: if the kernel computes the term to
  the literal `k`, the erasure runs to the numeral `k`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock mN mZ mS mN_typed)
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Tower.Cmp (vnum den_lit den_ctor0 den_ctor1 ind_mN)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)}

/-- The emitted constructors of `Nat` have no parameters, and `succ` has its argument. -/
structure NatNames (N : Names ζ) (η : Head ζ (.inductive nSig)) : Prop where
  z : (N.ctor η 0 0).npars = 0 ∧ (N.ctor η 0 0).order = List.nil
  s : (N.ctor η 0 1).npars = 0 ∧ (N.ctor η 0 1).order = 0 :: List.nil

/-- The numeral `k` in the emitted constructors. -/
def numG (N : Names ζ) (η : Head ζ (.inductive nSig)) : ℕ → LBTerm
  | 0 => .construct (N.ctor η 0 0).ind (N.ctor η 0 0).tag List.nil
  | k + 1 => .app (.construct (N.ctor η 0 1).ind (N.ctor η 0 1).tag List.nil) (numG N η k)

/-- The value of the type `Nat` does not depend on the context. -/
theorem den_mN {η : Head ζ (.inductive nSig)} {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} :
    den E M H ν0 Γ (mN η) γ = den E M H ν0 .nil (mN η) Fin.elim0 := by
  unfold mN
  rw [den_ind, den_ind]
  congr 1 <;> funext i <;> exact i.elim0

/-- **A realizer of an element of `Nat` is the numeral of this element.** -/
theorem nat_canon (hE : EnvWF E) {N : Names ζ} {A : AllowG ζ} (HB : BlockLaws E H S N A)
    {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock) (hA : A.cas η (zpat Fin.elim0))
    (hN : NatNames N η) : ∀ (s : Nat) (w : LBTerm) (o : M.Obj), sizeOf w ≤ s → Val ρ w →
      S.RelO (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) o w → ∃ k, w = numG N η k ∧ o = vnum H η k := by
  intro s
  induction s with
  | zero => intro w o hs; cases w <;> simp at hs
  | succ s ih =>
    intro w o hs hv hr
    obtain ⟨c, tps, ws, rs, fv, rv, htl, rfl, hγ, ho, -, -, hrs⟩ :=
      HB.caseInv (Γ := .nil) (γ := Fin.elim0) .nil (by exact trivial) η 0 Fin.elim0 Fin.elim0 Fin.elim0
        (.succ .zero) hA (mN_typed hn) (by simp) o w hv hr
    have hc : c = (0 : Fin 2) ∨ c = (1 : Fin 2) := by
      have : c.val < 2 := c.isLt
      rcases (by omega : c.val = 0 ∨ c.val = 1) with h | h
      · exact .inl (Fin.ext h)
      · exact .inr (Fin.ext h)
    rcases hc with rfl | rfl
    · refine ⟨0, ?_, ho.trans (den_ctor0 _ _ _ _)⟩
      have h0 : tps = List.nil := List.length_eq_zero_iff.1 (htl.trans hN.z.1)
      subst h0
      show ctorTerm (N.ctor η 0 0) _ _ = _
      unfold ctorTerm
      rw [hN.z.2]
      rfl
    · have h0 : tps = List.nil := List.length_eq_zero_iff.1 (htl.trans hN.s.1)
      subst h0
      have e : ctorTerm (N.ctor η 0 1) List.nil (List.ofFn ws ++ List.ofFn rs) =
          .app (.construct (N.ctor η 0 1).ind (N.ctor η 0 1).tag List.nil) (rs (0 : Fin 1)) := by
        unfold ctorTerm
        rw [hN.s.2]
        rfl
      have hty : E[(Ctx.nil : Ctx ζ 0 0 0) ++ ((E.get η).block.ctors 0 (1 : Fin 2)).fieldTele η (Fin.elim0 : Fin 0 → Level 0)
            (Fin.elim0 : Fin 0 → Expr ζ 0 0)] ⊢
          (nSig.ctors 0 (1 : Fin 2)).fieldRecursive (0 : Fin 1) : mN η := by
        have h := ((hE.entryWF η).block.ctors 0 (1 : Fin 2)).fieldRecursive (η := η) 
          (ls := (Fin.elim0 : Fin 0 → Level 0)) (ps := (Fin.elim0 : Fin 0 → Expr ζ 0 0)) (Γ := .nil) (0 : Fin 1) .nil (fun p => p.elim0)
        rw [← ind_mN Fin.elim0 _ _]
        rw [hn] at h ⊢
        exact h
      obtain ⟨hv', hr'⟩ := hrs (0 : Fin 1) _ hty
      rw [den_mN] at hr'
      obtain ⟨k, h1, h2⟩ := ih _ _ (by
        have hs' := (Nat.le_of_eq (congrArg sizeOf e).symm).trans hs
        simp only [LBTerm.app.sizeOf_spec] at hs'
        omega) hv' hr'
      refine ⟨k + 1, e.trans (by rw [h1]; rfl),ho.trans (den_ctor1 _ _ _ _ ?_)⟩
      rw [← h2]
      unfold CtorSig.fieldRecursive
      rw [den_var, Fin.append_right]

variable {L : Type} {R : Measure M L}

/-- **The value theorem of the general relation**: an erasure of a closed term of type `Nat` runs to the
numeral that the term denotes, and to no other. -/
theorem value_nat {X : Sys ζ L} {G : GivenSet ζ} (C : CertG E H S R X G)
    {Q : QuotModel M} {Ind : IndInterp M} (hM : Models Q Ind E H)
    {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock) (hA : X.A.cas η (zpat Fin.elim0))
    (hN : NatNames X.N η) {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : mN η) {tb : LBTerm}
    (he : ErG E X Cx.nil t tb) :
    ∃ k : ℕ, (∀ v, Ev ρ tb v ↔ v = numG X.N η k) ∧
      ∀ j : ℕ, den E M H ν0 .nil t Fin.elim0 = den E M H ν0 .nil (natLitM η j) Fin.elim0 ↔ j = k := by
  obtain ⟨⟨w, hw⟩, hR⟩ := erG_closed S C.wf C.sound C.sys
    (headLaws_of_src C.wf C.sound C.sys C.blocks C.given C.src) he ht
  obtain ⟨k, rfl, hk⟩ := nat_canon C.wf C.blocks hn hA hN _ _ _ (Nat.le_refl _) (hR w hw).1 (hR w hw).2
  refine ⟨k, fun v => ⟨fun hv => Ev.det hv hw, fun hv => hv ▸ hw⟩, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · exact NaturalModel.Tower.Cmp.lit_inj C.wf hn ⟨M, Q, Ind, H, hM⟩ j k
      (hj.symm.trans (hk.trans (den_lit k).symm))
  · rw [hk, hj, den_lit]

/-- **If the kernel computes the term to the literal `k`, its erasure runs to the numeral `k`.** -/
theorem value_nat_lit {X : Sys ζ L} {G : GivenSet ζ} (C : CertG E H S R X G)
    {Q : QuotModel M} {Ind : IndInterp M} (hM : Models Q Ind E H)
    {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock) (hA : X.A.cas η (zpat Fin.elim0))
    (hN : NatNames X.N η) {t : Expr ζ 0 0} {k : ℕ} (ht : E[.nil] ⊢ t ≡ natLitM η k : mN η)
    {tb : LBTerm} (he : ErG E X Cx.nil t tb) (v : LBTerm) : Ev ρ tb v ↔ v = numG X.N η k := by
  obtain ⟨j, h1, h2⟩ := value_nat C hM hn hA hN ht.left he
  have : k = j := (h2 k).1 (snd C.wf C.sound .nil ht (γ := Fin.elim0) trivial).1
  subst this
  exact h1 v

end NaturalModel.E4.Gen
