import Middle.ComposeK.Iface13.TrMRepl
import Middle.ComposeK.Iface7.EtaView
import EraseProof.Machine.Iface8.EtaId
import Middle.FrontProg.InstData

/-!
# `PreDefsOK` under the passed view

`PreDefsOK` asks, for every declaration with a compiled pre-definition (`preDef?`: the value of
its `_unsafe_rec` companion with the `@[macro_inline]` definitions inlined), that the
pre-definition is a typed Lean form over the Metalean environment. Under the passed view
(`etaSuccView`) the pre-definition is the original one when the pass keeps the companion and every
`@[macro_inline]` definition of the view (`preDef?_etaSuccView`), so `PreDefsOK` transfers to the
passed declarations over a passed environment that agrees with the original up to definitionally
equal values (`preDefsOK_passed`).

* `macroBody?_etaSuccView`, `inlineMacros_congr`, `preDef?_etaSuccView`: the pre-definitions
  under the passed view.
* `findDecl_map_etaSuccCI_isSome`: the pass keeps the names.
* `preDefsOK_passed`: the transfer.
* `macroEta_viewOf`: the condition on the macros, decided on a view built by `viewOf`.

Counterpart: none.
-/

open Lean Erasure EraseProof Pipeline

namespace Middle.ComposeK.Iface13

open EraseProof.Machine.Iface6 Middle.ComposeK.Iface7 EraseProof.Machine.Iface8

/-- The `@[macro_inline]` definitions of a view are kept by the pass. -/
def MacroEta (view : EnvView) : Prop :=
  ∀ c, view.inlineAttr? c = some .macroInline → (view.find? c).all etaIdCIB

/-- **The macro bodies of the passed view are the original ones.** Counterpart: none. -/
theorem macroBody?_etaSuccView {view : EnvView} (h : MacroEta view) (c : Name)
    (us : List Level) : macroBody? (etaSuccView view) c us = macroBody? view c us := by
  unfold macroBody?
  show (match view.inlineAttr? c, (view.find? c).map etaSuccCI with
    | some .macroInline, some (.defnInfo d) => some (Pure.instLevels d.levelParams us d.value)
    | _, _ => none) = _
  cases ha : view.inlineAttr? c with
  | none => rfl
  | some k =>
    cases k with
    | macroInline =>
      have hc := h c ha
      cases hf : view.find? c with
      | none => rfl
      | some ci =>
        rw [hf] at hc
        simp only [Option.all_some] at hc
        simp only [Option.map_some, etaSuccCI_eq_self hc]
        rfl
    | _ => rfl

/-- **`inlineMacros` reads the view only through the macro bodies.** Counterpart: none. -/
theorem inlineMacros_congr {v₁ v₂ : EnvView}
    (h : ∀ c us, macroBody? v₁ c us = macroBody? v₂ c us) :
    ∀ (fuel : Nat) (e : Lean.Expr), inlineMacros v₁ fuel e = inlineMacros v₂ fuel e
  | 0, _ => rfl
  | fuel + 1, e => by
    have ih : inlineMacros v₁ fuel = inlineMacros v₂ fuel := funext (inlineMacros_congr h fuel)
    unfold inlineMacros
    split
    · rename_i c us _
      rw [h c us]
      split
      · rename_i b _
        exact inlineMacros_congr h fuel _
      · rw [ih]
    · rw [ih]

/-- The passed view finds the passed declarations. -/
theorem etaSuccView_find (view : EnvView) (n : Name) :
    (etaSuccView view).find? n = (view.find? n).map etaSuccCI := rfl

/-- **The pre-definition of a declaration under the passed view is the original one** when the
pass keeps its `_unsafe_rec` companion and the macros. Counterpart: none. -/
theorem preDef?_etaSuccView {view : EnvView} (cfg : ErasureConfig) (hm : MacroEta view)
    (ci : ConstantInfo)
    (hu : (view.find? (Compiler.mkUnsafeRecName ci.name)).all etaIdCIB = true) :
    preDef? (etaSuccView view) cfg (etaSuccCI ci) = preDef? view cfg ci := by
  cases ci with
  | defnInfo d =>
    have hi := inlineMacros_congr (macroBody?_etaSuccView hm) macroInlineFuel
    cases hf : view.find? (Compiler.mkUnsafeRecName d.name) with
    | none =>
      rw [show etaSuccCI (.defnInfo d) = .defnInfo { d with value := etaSucc d.value } from rfl]
      simp only [preDef?, etaSuccView_find, hf, Option.map_none]
    | some u =>
      change (view.find? (Compiler.mkUnsafeRecName d.name)).all etaIdCIB = true at hu
      rw [hf, Option.all_some] at hu
      have hu' := etaSuccCI_eq_self hu
      rw [show etaSuccCI (.defnInfo d) = .defnInfo { d with value := etaSucc d.value } from rfl]
      simp only [preDef?, etaSuccView_find, hf, Option.map_some, hu', hi]
  | thmInfo _ => rfl
  | opaqueInfo _ => rfl
  | axiomInfo _ => rfl
  | quotInfo _ => rfl
  | inductInfo _ => rfl
  | ctorInfo _ => rfl
  | recInfo _ => rfl

/-- The pass keeps the names a declaration list binds. -/
theorem findDecl_map_etaSuccCI_isSome (P : List ConstantInfo) (c : Name) :
    (findDecl (P.map etaSuccCI) c).isSome = (findDecl P c).isSome := by
  induction P with
  | nil => rfl
  | cons ci P ih =>
    simp only [List.map_cons, findDecl, List.find?_cons, name_etaSuccCI] at ih ⊢
    split <;> simp_all

/-- **`PreDefsOK` of the passed declarations under the passed view**, over an environment that
agrees with the original up to definitionally equal values, when the pass keeps every
`_unsafe_rec` companion and the macros. Counterpart: none. -/
theorem preDefsOK_passed {ζ : Metalean.Sigs} {E E' : Metalean.Env ζ} {B : Binds ζ}
    {view : EnvView} {cfg : ErasureConfig} {P : List ConstantInfo} (hR : EnvRepl E E')
    (hm : MacroEta view)
    (hu : ∀ ci ∈ P, (view.find? (Compiler.mkUnsafeRecName ci.name)).all etaIdCIB = true)
    (h : PreDefsOK E B view cfg P) :
    PreDefsOK E' B (etaSuccView view) cfg (P.map etaSuccCI) := by
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨ci, hci, he⟩ := List.mem_map.1 hd
    cases ci with
    | defnInfo v => cases he; exact h.single v hci
    | _ => cases he
  intro P₁ ci' P₀ pre hP hpre
  obtain ⟨Q₁, rest, rfl, hQ₁, hrest⟩ := List.map_eq_append_iff.1 hP
  obtain ⟨ci, Q₀, rfl, hci, hQ₀⟩ := List.map_eq_cons_iff.1 hrest
  subst hci hQ₀
  have hmem : ci ∈ Q₁ ++ ci :: Q₀ := List.mem_append_right _ (List.mem_cons_self ..)
  rw [preDef?_etaSuccView cfg hm ci (hu ci hmem)] at hpre
  obtain ⟨hin, hat, p, T, hp, hT, hty⟩ := h Q₁ ci Q₀ pre rfl hpre
  refine ⟨?_, ?_, ?_⟩
  · rw [name_etaSuccCI]
    refine NonRec.ConstsIn_mono ?_ hin
    intro c hc
    rcases hc with hc | hc
    · exact .inl hc
    · exact .inr (by rw [findDecl_map_etaSuccCI_isSome]; exact hc)
  · rw [name_etaSuccCI, levelParams_etaSuccCI]; exact hat
  · rw [levelParams_etaSuccCI, type_etaSuccCI]
    exact ⟨p, T, trM_envRepl hR hp, trM_envRepl hR hT, defeq_envRepl hR hty⟩

/-- **The condition on the macros, on a view built by `viewOf`**: every name with the attribute
`@[macro_inline]` names a declaration the pass keeps. -/
theorem macroEta_viewOf {D : List ConstantInfo} {ext : List Name}
    {inl : List (Name × Compiler.InlineAttributeKind)}
    (h : inl.all (fun p => p.2 != .macroInline || (Erasure.findConst D p.1).all etaIdCIB) = true) :
    MacroEta (Middle.FrontProg.Inst.viewOf D ext inl) := by
  intro c hc
  simp only [Middle.FrontProg.Inst.viewOf, Option.map_eq_some_iff] at hc
  obtain ⟨⟨c', k⟩, hf, rfl⟩ := hc
  have hm := List.mem_of_find?_eq_some hf
  have hn := List.find?_some hf
  simp only [beq_iff_eq] at hn
  subst hn
  have := List.all_eq_true.1 h _ hm
  exact this

end Middle.ComposeK.Iface13
