import EraseProof.Machine.Iface8.DeclsCheck
import EraseProof.Machine.Iface8.KnAllI

/-!
# Four facts of a closure as a Boolean check

`shadowFactsB decls` checks four facts of a list of declarations: no declaration is a quotient
constant (`noQuotB`); `Nat.rec`, if declared, emits no λ□ constant (`natRecB`); `Nat.add`, if
declared, emits a λ□ constant and is no theorem (`natAddB`); no recursor has the kername of an
inductive's block (`recNotBlockB`). Each check has a soundness theorem (`noQuot_of_B`,
`natRec_of_B`, `natAdd_of_B`, `recNotBlock_of_B`).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Closed

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Iface7

/-- The check that no declaration of the closure is a quotient constant. -/
def noQuotB (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => match ci with
    | .quotInfo _ => false
    | .axiomInfo _ | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .inductInfo _ | .ctorInfo _
    | .recInfo _ => true

theorem noQuot_of_B {decls : List ConstantInfo} (h : noQuotB decls = true) :
    ∀ n q, findConst decls n ≠ some (.quotInfo q) := by
  intro n q hq
  have hmem := (findDecl_eq_some (show findDecl decls n = some (.quotInfo q) from hq)).1
  have := List.all_eq_true.1 h _ hmem
  cases this

/-- The check that `Nat.rec`, if declared, emits no λ□ constant. -/
def natRecB (decls : List ConstantInfo) : Bool :=
  match findDecl decls ``Nat.rec with
  | some ci => !EmitsConst ci
  | none => true

theorem natRec_of_B {decls : List ConstantInfo} (h : natRecB decls = true) :
    ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false := by
  intro ci hci
  simp only [natRecB, hci, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact h

/-- The check that `Nat.add`, if declared, emits a λ□ constant and is no theorem. -/
def natAddB (decls : List ConstantInfo) : Bool :=
  match findDecl decls ``Nat.add with
  | some ci => EmitsConst ci && !IsThm ci
  | none => true

theorem natAdd_of_B {decls : List ConstantInfo} (h : natAddB decls = true) :
    ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false := by
  intro ci hci
  simp only [natAddB, hci, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact h

/-- The check that no recursor of the closure has the kername of an inductive's block. -/
def recNotBlockB (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => match ci with
    | .recInfo r => decls.all fun cj => match cj with
      | .inductInfo iv => toKername r.name != blockKername iv
      | .axiomInfo _ | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .quotInfo _ | .ctorInfo _
      | .recInfo _ => true
    | .axiomInfo _ | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .quotInfo _ | .inductInfo _
    | .ctorInfo _ => true

theorem recNotBlock_of_B {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (h : recNotBlockB decls = true) :
    ∀ c r, findDecl decls c = some (.recInfo r) → KnNotBlock (evalEnvOf view cfg decls) c := by
  intro c r hc iv ⟨cj, hcj, hiv⟩ heq
  obtain ⟨hmem, hn⟩ := findDecl_eq_some hc
  have h1 := List.all_eq_true.1 h _ hmem
  have h2 := List.all_eq_true.1 h1 _ hcj
  subst hiv
  have hn' : r.name = c := hn
  rw [hn'] at h2
  simp only [bne_iff_ne, ne_eq] at h2
  exact h2 heq

/-- **The conjunction of the four checks.** -/
def shadowFactsB (decls : List ConstantInfo) : Bool :=
  noQuotB decls && natRecB decls && natAddB decls && recNotBlockB decls

/-- The check at the closures of a front source. -/
def frontShadowB (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => shadowFactsB D
  | .error _ => false

set_option maxHeartbeats 0 in
/-- **The check at the front source of `Nat.ble 1 2`** (kernel evaluation). Counterpart: none. -/
theorem frontShadow_ble : frontShadowB bleS = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- **The check at the front source of `k1ops 2`** (kernel evaluation). Counterpart: none. -/
theorem frontShadow_ops : frontShadowB opsS = true := by decide +kernel

/-- **The four closure facts at every closure of `Nat.ble 1 2`.** Counterpart: none. -/
theorem shadowFacts_ble (D : List ConstantInfo)
    (hD : collectDepsMachine bleS.view bleS.cfg bleS.e = .ok D) :
    (∀ n q, findConst D n ≠ some (.quotInfo q)) ∧
    (∀ ci, findDecl D ``Nat.rec = some ci → EmitsConst ci = false) ∧
    (∀ ci, findDecl D ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false) ∧
    (∀ c r, findDecl D c = some (.recInfo r) → KnNotBlock (evalEnvOf bleS.view bleS.cfg D) c) := by
  have h := frontShadow_ble
  simp only [frontShadowB, hD, shadowFactsB, Bool.and_eq_true] at h
  exact ⟨noQuot_of_B h.1.1.1, natRec_of_B h.1.1.2, natAdd_of_B h.1.2, recNotBlock_of_B h.2⟩

/-- **The four closure facts at every closure of `k1ops 2`.** Counterpart: none. -/
theorem shadowFacts_ops (D : List ConstantInfo)
    (hD : collectDepsMachine opsS.view opsS.cfg opsS.e = .ok D) :
    (∀ n q, findConst D n ≠ some (.quotInfo q)) ∧
    (∀ ci, findDecl D ``Nat.rec = some ci → EmitsConst ci = false) ∧
    (∀ ci, findDecl D ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false) ∧
    (∀ c r, findDecl D c = some (.recInfo r) → KnNotBlock (evalEnvOf opsS.view opsS.cfg D) c) := by
  have h := frontShadow_ops
  simp only [frontShadowB, hD, shadowFactsB, Bool.and_eq_true] at h
  exact ⟨noQuot_of_B h.1.1.1, natRec_of_B h.1.1.2, natAdd_of_B h.1.2, recNotBlock_of_B h.2⟩

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

open EraseProof.Machine.Trav.M Steps EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 in
/-- **`hns` at the closures of `Nat.ble 1 2` from the bundles' facts**: `noShadow_of_factsE` with
the four closure facts from `shadowFacts_ble`. Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_ble_of (D : List ConstantInfo)
    (hD : collectDepsMachine bleS.view bleS.cfg bleS.e = .ok D) {e : Lean.Expr}
    (hG : CoreEnvM E B P D bleS.view bleS.cfg)
    {Q : Lean.Expr → Prop} (hM : MutEnvMR E B P D bleS.view bleS.cfg (fun _ => False) Q)
    (hinj : KernameInj D) (hax : AxDeclOKM E B (evalEnvOf bleS.view bleS.cfg D))
    (hm : bleS.cfg.nat = .machine) (hpa : bleS.cfg.extern = .preferAxiom)
    (hirr : bleS.cfg.remove_irrel_constr_args = false) (hrax : RealisedAxV bleS.view bleS.cfg D)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst D d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨D, bleS.view⟩ bleS.cfg ``Int.neg)
    (hdum0 : findConst D `_inhabitedExprDummy = none)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf bleS.view bleS.cfg D))
    (hbeq : (findDecl D ``Nat.beq).isSome)
    (hbeqB : KnNotBlock (evalEnvOf bleS.view bleS.cfg D) ``Nat.beq)
    (hsub : (findDecl D ``Nat.sub).isSome)
    (hsubB : KnNotBlock (evalEnvOf bleS.view bleS.cfg D) ``Nat.sub) :
    ∀ (pr : Program) (inl : List Kername), erasePureD bleS.view bleS.cfg D e = .ok (pr, inl) →
      ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv :=
  have h := shadowFacts_ble D hD
  noShadow_of_factsE hG hM hinj hax hm hpa hirr hrax hall hint hdum0 hbd hbeq hbeqB hsub hsubB
    h.1 h.2.1 h.2.2.1 h.2.2.2

open EraseProof.Machine.Trav.M Steps EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 in
/-- **`hns` at the closures of `k1ops 2` from the bundles' facts.** Counterpart: `fresh_global`
(MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_ops_of (D : List ConstantInfo)
    (hD : collectDepsMachine opsS.view opsS.cfg opsS.e = .ok D) {e : Lean.Expr}
    (hG : CoreEnvM E B P D opsS.view opsS.cfg)
    {Q : Lean.Expr → Prop} (hM : MutEnvMR E B P D opsS.view opsS.cfg (fun _ => False) Q)
    (hinj : KernameInj D) (hax : AxDeclOKM E B (evalEnvOf opsS.view opsS.cfg D))
    (hm : opsS.cfg.nat = .machine) (hpa : opsS.cfg.extern = .preferAxiom)
    (hirr : opsS.cfg.remove_irrel_constr_args = false) (hrax : RealisedAxV opsS.view opsS.cfg D)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst D d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨D, opsS.view⟩ opsS.cfg ``Int.neg)
    (hdum0 : findConst D `_inhabitedExprDummy = none)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf opsS.view opsS.cfg D))
    (hbeq : (findDecl D ``Nat.beq).isSome)
    (hbeqB : KnNotBlock (evalEnvOf opsS.view opsS.cfg D) ``Nat.beq)
    (hsub : (findDecl D ``Nat.sub).isSome)
    (hsubB : KnNotBlock (evalEnvOf opsS.view opsS.cfg D) ``Nat.sub) :
    ∀ (pr : Program) (inl : List Kername), erasePureD opsS.view opsS.cfg D e = .ok (pr, inl) →
      ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv :=
  have h := shadowFacts_ops D hD
  noShadow_of_factsE hG hM hinj hax hm hpa hirr hrax hall hint hdum0 hbd hbeq hbeqB hsub hsubB
    h.1 h.2.1 h.2.2.1 h.2.2.2

end

end EraseProof.Machine.Iface8
