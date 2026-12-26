import LM.ConLeche.Model
import LM.ConLeche.NatW
import CLB.Rules.NatRecIsModel

open Metalean.OldSet

/-!
# con-leche's values of first-order terms in the interface

con-leche's `IsModel` reads a declaration stream into sets (`Expr.eval`). Over the instance
`conlecheModel V` these sets are the instance's own codes and elements, so con-leche's
interpretation of a declaration is read directly in the interface, with no relation between two
semantics:

* **The type `Nat`** of a stream that declares con-leche's prelude `Nat` (`NatPrelude`) denotes a
  code of level `1` of the instance (`clNat`), whose members are exactly con-leche's numerals
  `natLitVal model n`, all distinct (`clNum_bijective`, from `CLB.natCl_surj` and
  `natCl_inj` of the con-leche bridge, which use only `IsModel`). With con-leche's `Nat.zero` and `Nat.succ` it is an
  initial algebra of `1 + X` in the instance: the unique algebra map into the interface's W-type
  `natW` (`clNatIso`, `clNatIso_unique`) is a bijection sending numeral `n` to the interface's
  numeral `numW n`.
* **A first-order observation of an accepted stream.** If the stream declares `r : Nat` and an
  equation `obs : r = n` (the observation, checked by con-leche), then in every model of the
  stream `⟦r⟧ = natLitVal model n` (`cl_value_of_obs`), and in the
  interface `clNatIso ⟦r⟧ = numW n` (`cl_value_interface`): con-leche's first-order value of `r` is
  the interface's numeral `n` of the instance. A definition's body has the same value
  (`cl_value_of_obs_defn`).

The interface's interpretation of Metalean's syntax over the instance's tagged model gives the
same observation for the same program (`LM/ConLeche/Observation.lean`).
-/

namespace LM.CL

open _root_.ConLeche _root_.ConLeche.SetTheory _root_.ConLeche.SetModel

universe u

variable {V : Type (u + 1)} [_root_.ConLeche.SetTheory V] {model : _root_.ConLeche.Name → List Nat → V}
  {R : _root_.ConLeche.ConstantInfo → Prop}

/-- The stream declares con-leche's prelude `Nat` (type, constructors, recursor) and `Eq`. -/
structure NatPrelude (R : _root_.ConLeche.ConstantInfo → Prop) : Prop where
  eq : DeclaresEq R
  nat : R natA
  zero : R natZeroA
  succ : R natSuccA
  recr : R natRecA

variable (h : IsModel V model R) (hp : NatPrelude R)
include h hp

/-- **con-leche's `Nat` as a code of the instance** (level `1`). -/
def clNat : U (V := V) 1 := ⟨model natName List.nil, (h natA hp.nat List.nil rfl).1⟩

/-- con-leche's numerals. -/
noncomputable def clNum (n : Nat) : El (clNat h hp) := ⟨natLitVal model n, CLB.natLitVal_mem h hp.zero hp.succ n⟩

theorem clNum_bijective : Function.Bijective (clNum h hp) :=
  ⟨fun _ _ hij => CLB.natCl_inj h hp.eq hp.nat hp.recr hp.zero hp.succ
      (congrArg Subtype.val hij),
    fun y => by
      obtain ⟨k, hk⟩ := CLB.natCl_surj h hp.recr hp.zero hp.succ y.2
      exact ⟨k, Subtype.ext hk.symm⟩⟩

/-- con-leche's `Nat.succ`, on the code. -/
noncomputable def clSucc (x : El (clNat h hp)) : El (clNat h hp) :=
  ⟨app (model natSuccName List.nil) x.1, app_mem_piV (B := fun _ => model natName List.nil)
    (h natSuccA hp.succ List.nil rfl).1 x.2⟩

theorem clNum_succ (n : Nat) : clNum h hp (n + 1) = clSucc h hp (clNum h hp n) :=
  Subtype.ext (by simp only [clNum, clSucc, natLitVal])

/-- **con-leche's natural numbers are the interface's**: the algebra isomorphism from con-leche's
`Nat` (with `Nat.zero`, `Nat.succ`) to the interface's W-type `natW` of the instance. -/
noncomputable def clNatIso : El (clNat h hp) ≃ (conlecheModel V).El (conlecheModel V).natW :=
  (Equiv.ofBijective _ (clNum_bijective h hp)).symm.trans (conlecheModel V).natWEquiv

theorem clNatIso_num (n : Nat) : clNatIso h hp (clNum h hp n) = (conlecheModel V).numW n := by
  simp only [clNatIso, Equiv.trans_apply]
  rw [Equiv.ofBijective_symm_apply_apply]
  rfl

theorem clNatIso_zero : clNatIso h hp (clNum h hp 0) = (conlecheModel V).zeroW :=
  clNatIso_num h hp 0

theorem clNatIso_succ (x : El (clNat h hp)) :
    clNatIso h hp (clSucc h hp x) = (conlecheModel V).succW (clNatIso h hp x) := by
  obtain ⟨n, rfl⟩ := (clNum_bijective h hp).2 x
  rw [← clNum_succ, clNatIso_num, clNatIso_num]
  rfl

/-- **Initiality**: the isomorphism is the only map respecting zero and successor. -/
theorem clNatIso_unique (ψ : El (clNat h hp) → (conlecheModel V).El (conlecheModel V).natW)
    (h0 : ψ (clNum h hp 0) = (conlecheModel V).zeroW)
    (hs : ∀ x, ψ (clSucc h hp x) = (conlecheModel V).succW (ψ x)) (x : El (clNat h hp)) :
    ψ x = clNatIso h hp x := by
  obtain ⟨n, rfl⟩ := (clNum_bijective h hp).2 x
  rw [clNatIso_num]
  exact (conlecheModel V).natW_unique (fun n => ψ (clNum h hp n)) h0
    (fun n => by rw [clNum_succ]; exact hs _) n

/-- The membership of a declared constant of type `Nat`. -/
theorem mem_clNat_of_decl {r : _root_.ConLeche.Name}
    (hr : HasConstant R r List.nil (.const natName List.nil)) : model r List.nil ∈ˢ (clNat h hp).1 := by
  have := h.mem_of_hasRecord hr List.nil rfl
  simp only [Expr.eval, List.map_nil] at this
  exact this

/-- **A first-order observation in con-leche's model.** If the stream declares `r : Nat` and an
equation `obs : @Eq.{1} Nat r n`, then `r` denotes con-leche's numeral `n`. -/
theorem cl_value_of_obs {r obs : _root_.ConLeche.Name} {n : Nat}
    (hr : HasConstant R r List.nil (.const natName List.nil))
    (hobs : HasConstant R obs List.nil
      (eqApp (.succ .zero) (.const natName List.nil) (.const r List.nil) (.lit (.natVal n)))) :
    model r List.nil = natLitVal model n := by
  have hm := h.mem_of_hasRecord hobs List.nil rfl
  simp only [eqApp, Expr.eval, List.map_cons, List.map_nil] at hm
  have hN : model natName List.nil ∈ˢ (univ (Level.eval (Level.assign List.nil List.nil) (.succ .zero)) : V) := by
    have hN1 : model natName List.nil ∈ˢ (univ 1 : V) := (h natA hp.nat List.nil rfl).1
    simpa [Level.eval] using hN1
  rw [h.eq_eqv hp.eq hN (mem_clNat_of_decl h hp hr) (CLB.natLitVal_mem h hp.zero hp.succ n)] at hm
  exact eq_of_mem_eqv hm

/-- The same for a definition: its body denotes con-leche's numeral `n`. -/
theorem cl_value_of_obs_defn {r obs : _root_.ConLeche.Name} {n : Nat} {body : Expr}
    {hint : _} (hr : R (.defnInfo ⟨r, List.nil, .const natName List.nil⟩ body hint))
    (hobs : HasConstant R obs List.nil
      (eqApp (.succ .zero) (.const natName List.nil) (.const r List.nil) (.lit (.natVal n)))) :
    Expr.eval model (Level.assign List.nil List.nil) σ₀ ρ₀ body = natLitVal model n := by
  have hd := (h _ hr List.nil rfl).2
  rw [← cl_value_of_obs h hp ⟨_, hr, rfl⟩ hobs]
  exact hd.symm

/-- **con-leche's first-order value in the interface**: the value of `r` in con-leche's model,
read in the instance's natural numbers, is the interface's numeral `n`. -/
theorem cl_value_interface {r obs : _root_.ConLeche.Name} {n : Nat}
    (hr : HasConstant R r List.nil (.const natName List.nil))
    (hobs : HasConstant R obs List.nil
      (eqApp (.succ .zero) (.const natName List.nil) (.const r List.nil) (.lit (.natVal n)))) :
    clNatIso h hp ⟨model r List.nil, mem_clNat_of_decl h hp hr⟩ = (conlecheModel V).numW n := by
  have e : (⟨model r List.nil, mem_clNat_of_decl h hp hr⟩ : El (clNat h hp)) = clNum h hp n :=
    Subtype.ext (cl_value_of_obs h hp hr hobs)
  rw [e, clNatIso_num]

end LM.CL
