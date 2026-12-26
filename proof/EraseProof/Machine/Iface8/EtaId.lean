import EraseProof.Machine.Iface6.SuccEta

/-!
# The pass `etaSucc` is the identity off the non-λ successor alternatives

`etaSucc` changes a term only at a `Nat.casesOn` spine with four arguments whose last
argument (the successor alternative) is no λ (`fixSucc`). `etaIdB e`: no such spine occurs in `e`
at the positions the pass visits; then `etaSucc e = e` (`etaSucc_eq_self`), the pass keeps a
declaration whose value passes the check (`etaSuccCI_eq_self`), a program whose declarations and
main term pass it (`map_etaSuccCI_eq_self`), and every translation of the term
(`trM_etaSucc_of_id`). This is the case in which `TrM`, `ProgEnv` and the evaluation of
the passed program are those of the original; the case of a spine the pass changes needs the
congruence of `SatTr` in one argument up to `Defeq` (A10, A21).

Counterpart: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`).
-/

open Lean Erasure EraseProof Pipeline.Spec

namespace EraseProof.Machine.Iface8

open EraseProof.Machine.Iface6

/-- **No node the pass changes**: no application `f a` that is a `Nat.casesOn` spine with four
arguments and `a` no λ, at the positions `etaSucc` visits. Counterpart: none. -/
def etaIdB : Lean.Expr → Bool
  | .app f a => etaIdB f && etaIdB a && !(natCases4B (.app f a) && !a.isLambda)
  | .lam _ t b _ => etaIdB t && etaIdB b
  | .forallE _ t b _ => etaIdB t && etaIdB b
  | .letE _ t v b _ => etaIdB t && etaIdB v && etaIdB b
  | .mdata _ e => etaIdB e
  | .proj _ _ e => etaIdB e
  | .bvar _ => true
  | .fvar _ => true
  | .mvar _ => true
  | .sort _ => true
  | .const _ _ => true
  | .lit _ => true

/-- **The pass is the identity on a term without a node it changes.** Counterpart: none. -/
theorem etaSucc_eq_self : ∀ {e : Lean.Expr}, etaIdB e = true → etaSucc e = e
  | .app f a, h => by
    simp only [etaIdB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨hf, ha⟩, hn⟩ := h
    rw [etaSucc, etaSucc_eq_self hf, etaSucc_eq_self ha, fixSucc, hn]
    rfl
  | .lam _ t b _, h => by
    simp only [etaIdB, Bool.and_eq_true] at h
    rw [etaSucc, etaSucc_eq_self h.1, etaSucc_eq_self h.2]
  | .forallE _ t b _, h => by
    simp only [etaIdB, Bool.and_eq_true] at h
    rw [etaSucc, etaSucc_eq_self h.1, etaSucc_eq_self h.2]
  | .letE _ t v b _, h => by
    simp only [etaIdB, Bool.and_eq_true] at h
    rw [etaSucc, etaSucc_eq_self h.1.1, etaSucc_eq_self h.1.2, etaSucc_eq_self h.2]
  | .mdata _ e, h => by
    simp only [etaIdB] at h
    rw [etaSucc, etaSucc_eq_self h]
  | .proj _ _ e, h => by
    simp only [etaIdB] at h
    rw [etaSucc, etaSucc_eq_self h]
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .mvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl

/-- The check on a declaration: its value, if any, has no node the pass changes. -/
def etaIdCIB (ci : ConstantInfo) : Bool :=
  match ci.value? (allowOpaque := true) with
  | some v => etaIdB v
  | none => true

/-- **The pass keeps a declaration whose value has no node it changes.** Counterpart: none. -/
theorem etaSuccCI_eq_self : ∀ {ci : ConstantInfo}, etaIdCIB ci = true → etaSuccCI ci = ci
  | .defnInfo v, h => by
    simp only [etaIdCIB, ConstantInfo.value?] at h
    simp only [etaSuccCI, etaSucc_eq_self h]
  | .thmInfo v, h => by
    simp only [etaIdCIB, ConstantInfo.value?] at h
    simp only [etaSuccCI, etaSucc_eq_self h]
  | .opaqueInfo v, h => by
    simp only [etaIdCIB, ConstantInfo.value?] at h
    simp only [etaSuccCI, etaSucc_eq_self h]
  | .axiomInfo _, _ => rfl
  | .quotInfo _, _ => rfl
  | .inductInfo _, _ => rfl
  | .ctorInfo _, _ => rfl
  | .recInfo _, _ => rfl

/-- **The pass keeps a program whose declarations have no node it changes.** Counterpart:
none. -/
theorem map_etaSuccCI_eq_self {P : List ConstantInfo} (h : P.all etaIdCIB = true) :
    P.map etaSuccCI = P := by
  rw [List.all_eq_true] at h
  conv => rhs; rw [← List.map_id P]
  exact List.map_congr_left fun ci hci => etaSuccCI_eq_self (h ci hci)

/-- **`TrM` of the passed term at a term without a node the pass changes**: the translation of
the original. Counterpart: none. -/
theorem trM_etaSucc_of_id {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {t : Metalean.Expr ζ lps.length n} (h : etaIdB e = true) (ht : TrM E B lps Γ Δ e t) :
    TrM E B lps Γ Δ (etaSucc e) t := by
  rw [etaSucc_eq_self h]
  exact ht

end EraseProof.Machine.Iface8
