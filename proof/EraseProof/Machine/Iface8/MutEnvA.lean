import EraseProof.Machine.Iface8.MutEnvCheck

/-!
# Conditions on the declarations that `visitMutual` reads

`MutEnvMRA` collects what the traversal needs of a closure `decls`: distinct kernames, well-formed
compiled pre-definitions, and conditions on the pre-definitions and values that are read. An
axiomatized declaration is exempt from the conditions on pre-definitions and values: `visitMutual`
takes the axiom branch first and never reads them, and the pre-definition of an axiomatized
operation can mention constants outside the closure. `AxNames` is the set of these exempt names.

`preConstsAB` is a Boolean check of the field `preConsts`; `preConstsA_of_B` proves it sound.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Closed

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

/-- The names of the axiomatized declarations of the closure. -/
def AxNames (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name) : Prop :=
  ∃ ci, findDecl decls c = some ci ∧ axiomatized view cfg ci = true

/-- **The conditions on the declarations of a closure**, with the axiomatized ones exempt from
`preConsts`, `preRead` and `readQ`. Counterpart: none. -/
structure MutEnvMRA {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig)
    (Q : Lean.Expr → Prop) : Prop where
  inj : KernameInj decls
  pre : PreDefsB E B view cfg P
  preConsts : ∀ ci ∈ decls, axiomatized view cfg ci = false → ∀ p, preDef? view cfg ci = some p →
    (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
    ConstsIn (fun c => (findDecl decls c).isSome) p
  preRead : ∀ ci ∈ decls, ¬ AxNames view cfg decls ci.name → ∀ p, preDef? view cfg ci = some p →
    (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
    ConstsIn (fun c => (findDecl decls c).isSome) p ∧ FVarsIn (fun _ => False) p ∧ Q p ∧
      FrameM.MachineFreeM cfg p
  readQ : ∀ ci ∈ decls, ¬ AxNames view cfg decls ci.name → ∀ x, ReadExpr decls ci x →
    (preDef? view cfg ci = none ∨ x = ci.type) → Q x

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- `MutEnvMR` at `X := ∅` gives `MutEnvMRA`. Counterpart: none. -/
theorem MutEnvMR.toA (hP : ProgEnv P ζ E B) (h : MutEnvMR E B P decls view cfg (fun _ => False) Q) :
    MutEnvMRA E B P decls view cfg Q :=
  ⟨h.inj, h.pre.toB hP, fun ci hci _ p hp hcs => h.preConsts ci hci p hp hcs,
    fun ci hci _ p hp hcs => h.preRead ci hci id p hp hcs, fun ci hci _ x hx _ => h.readQ ci hci id x hx⟩

/-- **The declarations of `decls` after a declaration of the program form a scope up to the
axiomatized ones**, in a program without blocks of several functions (`PreDefsOK`; with such a block the names after a member are
no scope, `Iface6/PreScopeB.lean` has the statement for blocks): `suffixScopeMR` at the exempt set `AxNames`, from
`MutEnvMRA`, without
`DepClosed`. Counterpart: `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem suffixScopeMRA (hG : CoreEnvM E B P decls view cfg) (hM : MutEnvMRA E B P decls view cfg Q)
    (hpre : PreDefsOK E B view cfg P) {pre post : List ConstantInfo} {ci : ConstantInfo} (hsplit : P = pre ++ ci :: post) :
    ScopeOKX view cfg decls (AxNames view cfg decls)
      (fun d => (findDecl decls d).isSome ∧ d ∈ post.map (·.name)) := by
  have hnd := ProgEnv.fresh hG.prog
  rintro d ⟨hds, hdp⟩
  obtain ⟨cd, hcd⟩ := Option.isSome_iff_exists.1 hds
  refine ⟨cd, hcd, fun hnx w hw hthm' hcs' d' hd' => ?_⟩
  have hax : axiomatized view cfg cd = false := by
    cases h : axiomatized view cfg cd
    · rfl
    · exact absurd ⟨cd, hcd, h⟩ hnx
  obtain ⟨cd', hcd', hn'⟩ := List.mem_map.1 hdp
  obtain ⟨hmP, hnP⟩ := findDecl_eq_some (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hcd)
  have heq : cd' = cd := List.inj_on_of_nodup_map hnd
    (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hcd')) hmP
    (hn'.trans hnP.symm)
  subst heq
  obtain ⟨post₁, post₂, hpost⟩ := List.append_of_mem hcd'
  have hsplit' : P = (pre ++ ci :: post₁) ++ cd' :: post₂ := by rw [hsplit, hpost]; simp
  have hin : d' ∈ post₂.map (·.name) → d' ∈ post.map (·.name) := fun h => by
    rw [hpost]
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    exact .inr (.inr h)
  rw [TravFrame.declView_value] at hw
  rcases hp : preDef? view cfg cd' with _ | p
  · rw [hp] at hw
    exact ⟨ConstsIn.nameOccurs (value_constsM hG hcd hw hthm' hcs' hax hp).1 hd',
      hin (ConstsIn.nameOccurs (ProgEnv.value_suffix hG.prog hw hthm' _ post₂ hsplit') hd')⟩
  · rw [hp] at hw
    cases hw
    have hcsn : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ cd'.name).isNone := by
      simp [EvalEnv.casesOn?, hnP, hcs']
    have hpd := hM.preConsts cd' (findDecl_eq_some hcd).1 hax _ hp hcsn
    obtain ⟨hcons, -⟩ := hpre _ _ _ _ hsplit' hp
    refine ⟨ConstsIn.nameOccurs hpd hd', ?_⟩
    rcases ConstsIn.nameOccurs hcons hd' with h | h
    · rw [h, hnP]; exact hdp
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨hz1, hz2⟩ := findDecl_eq_some hz
      exact hin (hz2 ▸ List.mem_map_of_mem hz1)

/-- The value of a non-axiomatized declaration of `decls` that `visitMutual` erases has a scope
up to the axiomatized declarations that does not hold the declaration: `valueScopeMR`
at the exempt set, without `DepClosed`. Counterpart: `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem valueScopeMRA (hG : CoreEnvM E B P decls view cfg) (hM : MutEnvMRA E B P decls view cfg Q)
    (hpre : PreDefsOK E B view cfg P)
    {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    (hax : axiomatized view cfg ci = false) (hp : preDef? view cfg ci = none) {v : Lean.Expr}
    (hv : ci.value? (allowOpaque := true) = some v)
    (hthm : IsThm ci = false) (hcs : casesInfo? decls c = none) :
    ∃ S', ScopeOKX view cfg decls (AxNames view cfg decls) S' ∧
      (∀ d, nameOccurs d v = true → S' d) ∧ ¬ S' c := by
  obtain ⟨hm, hn⟩ := findDecl_eq_some (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci)
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm
  refine ⟨_, suffixScopeMRA hG hM hpre hsplit, fun d hd => ?_,
    fun h => not_mem_postM hG hsplit (hn ▸ h.2)⟩
  exact ⟨ConstsIn.nameOccurs (value_constsM hG hci hv hthm hcs hax hp).1 hd,
    ConstsIn.nameOccurs (ProgEnv.value_suffix hG.prog hv hthm pre post hsplit) hd⟩

/-- The compiled pre-definition of a non-axiomatized declaration of `decls` has a scope up to the
axiomatized declarations that does not hold the declaration, apart from the declaration itself:
`preScopeMR` at the exempt set, without `DepClosed`. Counterpart:
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem preScopeMRA (hG : CoreEnvM E B P decls view cfg) (hM : MutEnvMRA E B P decls view cfg Q)
    (hpre : PreDefsOK E B view cfg P)
    {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    (hax : axiomatized view cfg ci = false) {p : Lean.Expr} (hp : preDef? view cfg ci = some p)
    (hcs : casesInfo? decls c = none) :
    ∃ S', ScopeOKX view cfg decls (AxNames view cfg decls) S' ∧
      (∀ d, nameOccurs d p = true → d = c ∨ S' d) ∧ ¬ S' c := by
  obtain ⟨hm, hn⟩ := findDecl_eq_some (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci)
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm
  have hcsn : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone := by
    simp [EvalEnv.casesOn?, hn, hcs]
  have hpd := hM.preConsts ci (findDecl_eq_some hci).1 hax p hp hcsn
  obtain ⟨hcons, -⟩ := hpre _ _ _ _ hsplit hp
  refine ⟨_, suffixScopeMRA hG hM hpre hsplit, fun d hd => ?_,
    fun h => not_mem_postM hG hsplit (hn ▸ h.2)⟩
  rcases ConstsIn.nameOccurs hcons hd with h | h
  · exact .inl (h.trans hn)
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hz1, hz2⟩ := findDecl_eq_some hz
    exact .inr ⟨ConstsIn.nameOccurs hpd hd, hz2 ▸ List.mem_map_of_mem hz1⟩

end

/-- The check of `MutEnvMRA.preConsts`. -/
def preConstsAB (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) : Bool :=
  decls.all fun ci => axiomatized view cfg ci || match preDef? view cfg ci with
    | some p => !(EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone ||
        Iface7.constsInB (fun c => (findDecl decls c).isSome) p
    | none => true

/-- The check gives `MutEnvMRA.preConsts`. Counterpart: none. -/
theorem preConstsA_of_B {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (h : preConstsAB decls view cfg = true) :
    ∀ ci ∈ decls, axiomatized view cfg ci = false → ∀ p, preDef? view cfg ci = some p →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      ConstsIn (fun c => (findDecl decls c).isSome) p := by
  intro ci hci hax p hp hcs
  have h1 := List.all_eq_true.1 h ci hci
  simp only [hax, hp, hcs, Bool.false_or, Bool.not_true] at h1
  exact constsIn_of_B h1

/-- The check at the closures of a front source. -/
def frontPreConstsAB (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => preConstsAB D s.view s.cfg
  | .error _ => false

set_option maxHeartbeats 0 in
/-- **`MutEnvMRA.preConsts` at the front source of `Nat.ble 1 2`** (kernel evaluation).
Counterpart: none. -/
theorem frontPreConstsA_ble : frontPreConstsAB bleS = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- **`MutEnvMRA.preConsts` at the front source of `k1ops 2`** (kernel evaluation). Counterpart:
none. -/
theorem frontPreConstsA_ops : frontPreConstsAB opsS = true := by decide +kernel

end EraseProof.Machine.Iface8
