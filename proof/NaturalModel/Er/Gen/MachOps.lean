import NaturalModel.Er.Gen.MachPar
import NaturalModel.Tower.Given
import Pipeline.Spec.Machine

/-!
# The operations of `Nat` are realised by their constants of λ□

`comp_lits`: let `f` be a closed term whose applications to `k` literals are realised by the results of an operation. Then the
partial application of the constant realises `f`. The type of `f` is not inspected: a realizer of an element of `Nat` is a
numeral (`nat_canon`), so the values at literals suffice.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock mN mN_typed)
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Tower.Cmp (vnum den_lit)
open AsmNat (NatOp)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)}

theorem imax_zero {a b : Nat} (h : b = 0) : Nat.imax a b = 0 := by subst h; rfl

/-- **The constant realises a function whose values at literals are realised by the results.** -/
theorem comp_lits (hE : EnvWF E) (HS : HeadSound E M H ν0) {N : Names ζ} {A : AllowG ζ} (HB : BlockLaws E H S N A)
    {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock) (hA : A.cas η (zpat Fin.elim0)) (hN : NatNames N η)
    (hnum : ∀ k, numG N η k = numP k) {c : Kername} {op : NatOp} (hc : OpValU ρ c op) :
    ∀ (k : Nat) (f T : Expr ζ 0 0) (xs : List Nat), xs.length + k = op.ar → E[.nil] ⊢ f : T → pfL2 E .nil f = false →
      (∀ ys : List Nat, ys.length = k → ∃ U, E[.nil] ⊢ f.appList (ys.map (natLitM η)) : U ∧
        Comp S (M.decode (den E M H ν0 .nil U Fin.elim0)) (den E M H ν0 .nil (f.appList (ys.map (natLitM η))) Fin.elim0)
          (resU (op.f (xs ++ ys)))) →
      Comp S (M.decode (den E M H ν0 .nil T Fin.elim0)) (den E M H ν0 .nil f Fin.elim0)
        (mkApps (.const c) (xs.map numP))
  | 0, f, T, xs, hl, hf, _, hr => by
    obtain ⟨U, hU, h⟩ := hr List.nil rfl
    rw [List.append_nil] at h
    have h' : Comp S (M.decode (den E M H ν0 .nil U Fin.elim0)) (den E M H ν0 .nil f Fin.elim0) (resU (op.f xs)) := h
    rw [den_types_eq hE HS .nil hf hU (γ := Fin.elim0) trivial]
    -- the result is a value
    have hv := hc.full xs (by simpa using hl)
    have hvv : Ev ρ (resU (op.f xs)) (resU (op.f xs)) := ρ.sys.idem hv
    refine compR_fwd (fun r hr => ?_) h'
    obtain rfl := NaturalModel.SetModel.Real.Ev.det hr hvv
    exact hv
  | k + 1, f, T, xs, hl, hf, hp, hr => by
    -- the type of `f`
    obtain ⟨U₀, hU₀, -⟩ := hr (List.replicate (k + 1) 0) (by simp)
    obtain ⟨⟨F, hF⟩, -⟩ := InstPre.appList_inv
      (show E[.nil] ⊢ (Expr.app f (natLitM η 0)).appList ((List.replicate k 0).map (natLitM η)) : U₀ from hU₀)
    obtain ⟨t, t', hft, h0t, -⟩ := hF.app_inv
    obtain ⟨_, hπ⟩ := hft.regular
    obtain ⟨l₁, l₂, ht, ht', -⟩ := hπ.forallE_ty_inv
    have hP : E[.nil] ⊢ .forallE t t' : .sort (l₁.imax l₂) := .forallEDF ht ht' ht'
    have hl₂ : l₂.eval ν0 ≠ 0 := fun h => Bool.false_ne_true (hp.symm.trans
      ((pfL2_ok hE _ _ _ _ .nil hft hP).2 (by rw [Level.eval_imax]; exact imax_zero h)))
    have hlit : ∀ a, E[.nil] ⊢ (natLitM η a : Expr ζ 0 0) : mN η := NaturalModel.Struct3.SK.NT.natLit_typed hn
    have hNt : E[.nil] ⊢ t ≡ mN η typ := Defeq.uniqTy hE .nil h0t (hlit 0)
    have hv := hc.part xs (by omega)
    rw [den_types_eq hE HS .nil hf hft (γ := Fin.elim0) trivial]
    refine compR_val ρ hv ((relO_forallE_iff hE HS .nil ht ht' hl₂ (γ := Fin.elim0) trivial
      (snd hE HS .nil hft (γ := Fin.elim0) trivial).2 _).2 ⟨hv, fun x vx hvx hx => ?_⟩)
    -- the argument is a numeral
    rw [den_of_typeEq hE HS .nil hNt (γ := Fin.elim0) trivial] at hx
    obtain ⟨a, rfl, rfl⟩ := nat_canon hE HB hn hA hN _ _ _ (Nat.le_refl _) hvx hx
    rw [hnum a, ← den_lit (E := E) (Γ := .nil) (γ := Fin.elim0) a]
    have hat : E[.nil] ⊢ natLitM η a : t := hNt.symm.conv (hlit a)
    have hfa : E[.nil] ⊢ .app f (natLitM η a) : t'.inst (natLitM η a) := .app hft hat
    have IH := comp_lits hE HS HB hn hA hN hnum hc k (.app f (natLitM η a)) _ (xs ++ (a :: List.nil))
      (by simp; omega) hfa
      (Bool.eq_false_iff.2 fun h => hl₂ ((pfL2_ok hE _ _ _ _ .nil hfa (ht'.inst_congr hat)).1 h))
      (fun ys hys => by
        obtain ⟨U, hU, h⟩ := hr (a :: ys) (by simp [hys])
        rw [List.append_assoc]
        exact ⟨U, hU, h⟩)
    rw [List.map_append, List.map_cons, List.map_nil, LcnfProof.Sim.mkApps_snoc,
      (substFacts hE).inst .nil ht' hat Fin.elim0, den_app] at IH
    exact IH

end NaturalModel.E4.Gen.Mach
