import EraseProof.Machine.DeclareDeps
import EraseProof.Machine.Trav.ToM
import EraseProof.Core.StepsCtor

/-!
# The traversal on `Nat` literals at `.machine`

Consider a successful run of `visitLiteral` (`LeanToLambdaBox/Erasure.lean`) at the pure backend,
under a configuration with `nat := .machine`, on the literal `k`. If `k` is at most
`machineMaxLiteral`, the result is the machine integer `primN k` and the state does not change
(`visitLiteral_small_run`). If `k` is larger, the run is that of `visitExpr` on the limb split
`natLimbSplit k` (`visitLiteral_big_run`).

Counterpart: the per-construct cases of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`);
the `.machine` encoding of `Nat` has none in MetaRocq.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Trav

open Steps TravFrame

variable {pc : PureCtx} {tc : TravCtx} {a : Lean.Expr}

theorem visitLiteral_small_run {f k : Nat} {st : ErasureState} {tc : TravCtx} {ps : PureState}
    {r : LBTerm} {st' : ErasureState} {ps' : PureState} (hm : tc.config.nat = .machine)
    (hk : k ≤ machineMaxLiteral)
    (h : (visitLiteral (m := PureM) (f + 1) (.natVal k)).runPure st tc pc ps = .ok ((r, st'), ps')) :
    r = primN k ∧ st' = st ∧ ps' = ps := by
  rw [visitLiteral, TravFrame.runPure_read_bind, hm] at h
  simp only [hk, ↓reduceIte] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem visitLiteral_big_run {f k : Nat} {st : ErasureState} {tc : TravCtx} {ps : PureState}
    {r : LBTerm} {st' : ErasureState} {ps' : PureState} (hm : tc.config.nat = .machine)
    (hk : machineMaxLiteral < k)
    (h : (visitLiteral (m := PureM) (f + 1) (.natVal k)).runPure st tc pc ps = .ok ((r, st'), ps')) :
    (visitExpr (m := PureM) f (natLimbSplit k)).runPure st tc pc ps = .ok ((r, st'), ps') := by
  rw [visitLiteral, TravFrame.runPure_read_bind, hm] at h
  simp only [show ¬ k ≤ machineMaxLiteral by omega, ↓reduceIte] at h
  exact h

theorem visitConstructor_zero_run {f : Nat} {st : ErasureState} {tc : TravCtx} {ps : PureState}
    {r : LBTerm} {st' : ErasureState} {ps' : PureState} (hm : tc.config.nat = .machine)
    (hext : (pc.view.isExtern ``Nat.zero && tc.config.1 == .preferAxiom) = false)
    (hrun : (visitConstructor (m := PureM) (f + 1) ``Nat.zero #[]).runPure st tc pc ps =
      .ok ((r, st'), ps')) :
    r = primN 0 ∧ ∃ iv rr ps₁, (register_inductive (m := PureM) iv).runPure st tc pc ps =
      .ok ((rr, st'), ps₁) := by
  rw [visitConstructor, runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfc, h1, h2⟩ := getConst_run hci
  subst st₁ ps₁
  cases ci with
  | ctorInfo cv =>
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨hfi, h1, h2⟩ := getConst_run hci
    subst st₁ ps₁
    cases ci with
    | inductInfo iv =>
      dsimp only at hrun
      rw [runPure_bind] at hrun
      obtain ⟨⟨⟨rr, st₁⟩, ps₁⟩, hreg, hrun⟩ := OracleWhnf.ok_of_bind hrun
      have h1 : ps₁ = ps := KeepsPS.register_inductive iv _ _ _ _ _ _ hreg
      subst ps₁
      dsimp only at hrun
      rw [runPure_bind] at hrun
      obtain ⟨⟨⟨mask, st₂⟩, ps₂⟩, hmask, hrun⟩ := OracleWhnf.ok_of_bind hrun
      obtain ⟨hmk, h1, h2⟩ := getOrFail_run hmask
      subst st₂ ps₂
      dsimp only at hrun
      rw [runPure_bind, isExtern_runPure, ok_bind'] at hrun
      dsimp only at hrun
      rw [runPure_read_bind] at hrun
      rw [hext, ite_eq_right Bool.false_ne_true, runPure_read_bind, hm] at hrun
      simp only [Array.size_empty, beq_self_eq_true, ↓reduceIte] at hrun
      cases f with
      | zero => rw [visitLiteral] at hrun; cases hrun
      | succ g =>
        obtain ⟨rfl, rfl, -⟩ := visitLiteral_small_run hm (by decide) hrun
        exact ⟨rfl, iv, rr, ps, hreg⟩
    | _ => dsimp only at hrun; cases hrun
  | _ => dsimp only at hrun; cases hrun

theorem visitConstructor_succ_run {f : Nat} {st : ErasureState} {tc : TravCtx} {ps : PureState}
    {r : LBTerm} {st' : ErasureState} {ps' : PureState} (hm : tc.config.nat = .machine)
    (hext : (pc.view.isExtern ``Nat.succ && tc.config.1 == .preferAxiom) = false)
    (hrun : (visitConstructor (m := PureM) (f + 1) ``Nat.succ #[a]).runPure st tc pc ps =
      .ok ((r, st'), ps')) :
    ∃ iv rr st₁, (register_inductive (m := PureM) iv).runPure st tc pc ps = .ok ((rr, st₁), ps) ∧
      (do let nat_add ← visitConst (m := PureM) f (.const ``Nat.add List.nil)
          visitAppArgs (m := PureM) f nat_add #[a, .lit (.natVal 1)]).runPure st₁ tc pc ps =
        .ok ((r, st'), ps') := by
  rw [visitConstructor, runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfc, h1, h2⟩ := getConst_run hci
  subst st₁ ps₁
  cases ci with
  | ctorInfo cv =>
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨hfi, h1, h2⟩ := getConst_run hci
    subst st₁ ps₁
    cases ci with
    | inductInfo iv =>
      dsimp only at hrun
      rw [runPure_bind] at hrun
      obtain ⟨⟨⟨rr, st₁⟩, ps₁⟩, hreg, hrun⟩ := OracleWhnf.ok_of_bind hrun
      have h1 : ps₁ = ps := KeepsPS.register_inductive iv _ _ _ _ _ _ hreg
      subst ps₁
      dsimp only at hrun
      rw [runPure_bind] at hrun
      obtain ⟨⟨⟨mask, st₂⟩, ps₂⟩, hmask, hrun⟩ := OracleWhnf.ok_of_bind hrun
      obtain ⟨hmk, h1, h2⟩ := getOrFail_run hmask
      subst st₂ ps₂
      dsimp only at hrun
      rw [runPure_bind, isExtern_runPure, ok_bind'] at hrun
      dsimp only at hrun
      rw [runPure_read_bind] at hrun
      rw [hext, ite_eq_right Bool.false_ne_true, runPure_read_bind, hm] at hrun
      simp only [List.size_toArray, List.length_singleton, beq_self_eq_true, ↓reduceIte] at hrun
      exact ⟨iv, rr, _, hreg, hrun⟩
    | _ => dsimp only at hrun; cases hrun
  | _ => dsimp only at hrun; cases hrun

/-- The λ□ entry of the `.machine` constant `Nat.rec` over the inductive id `bid` of `Bool`. -/
def natRecEntry (bid : InductiveId) : Kername × GlobalDecl :=
  (toKername ``Nat.rec, .constantDecl
    ⟨some (natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid)⟩)

/-- `ensureNatRecMachine` at a registered `Nat.rec`, or at another recursor, or outside
`.machine`: the state is unchanged. -/
theorem ensureNatRecMachine_keep {rv : RecursorVal} {s u s'}
    (hk : (rv.name == ``Nat.rec && tc.config.nat.isMachine) = false ∨ s.constants.contains ``Nat.rec = true)
    (h : RunsP tc pc (ensureNatRecMachine (m := PureM) rv) s u s') : s' = s := by
  unfold ensureNatRecMachine at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  rcases hk with hk | hk
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at k1
    exact k1.pure.2
  · split at k1
    · obtain ⟨st, s2, h2, k2⟩ := k1.bind
      obtain ⟨rfl, rfl⟩ := h2.get
      simp only [hk, ↓reduceIte] at k2
      exact k2.pure.2
    · exact k1.pure.2

/-- **`ensureNatRecMachine` at an unregistered `Nat.rec` under `.machine`** (the `natRec` branch of
`visitRec`): the axioms `Nat.beq`, `Nat.sub` (unless registered), the inductive `Bool`, then the
λ□ constant `Nat.rec` with body `natRecMachineBody` on top, so that its lookup is that body. -/
theorem ensureNatRecMachine_fresh {rv : RecursorVal} {s u s'} (hm : tc.config.nat = .machine)
    (hn : rv.name = ``Nat.rec) (hc : s.constants.contains ``Nat.rec = false)
    (h : RunsP tc pc (ensureNatRecMachine (m := PureM) rv) s u s') :
    ∃ s₁ s₂ s₃ bool bid masks, RunsP tc pc (ensureAxiom (m := PureM) ``Nat.beq) s () s₁ ∧
      RunsP tc pc (ensureAxiom (m := PureM) ``Nat.sub) s₁ () s₂ ∧
      findConst pc.decls ``Bool = some (.inductInfo bool) ∧
      RunsP tc pc (register_inductive (m := PureM) bool) s₂ (bid, masks) s₃ ∧
      s'.gdecls = natRecEntry bid :: s₃.gdecls ∧
      s'.constants = s₃.constants.insert ``Nat.rec (toKername ``Nat.rec) ∧
      lookupConst s'.gdecls (toKername ``Nat.rec) =
        some ⟨some (natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid)⟩ := by
  unfold ensureNatRecMachine at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  simp only [hn, hm, beq_self_eq_true, Config.Nat.isMachine, Bool.and_self, ↓reduceIte] at k1
  obtain ⟨st, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.get
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at k2
  unfold addNatRecMachine at k2
  obtain ⟨u1, sa, ha, k3⟩ := k2.bind
  obtain ⟨u2, sb, hb, k4⟩ := k3.bind
  obtain ⟨ci, sc, hci, k5⟩ := k4.bind
  obtain ⟨rfl, hfc⟩ := hci.getConst
  cases ci with
  | inductInfo bool =>
    obtain ⟨⟨bid, masks⟩, s3, hr, k6⟩ := k5.bind
    have := k6.modify
    subst this
    cases u1
    cases u2
    refine ⟨sa, sc, s3, bool, bid, masks, ha, hb, hfc, hr, rfl, rfl, ?_⟩
    simp [lookupConst]
  | _ => exact k5.fail.elim

/-! ## The erasure rules of the branches -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
  {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}

/-- The small literal step: the result erases the literal (`litSmall`), its dependencies are
trivial, the state is kept. -/
theorem step_litSmall {f k : Nat} {st : ErasureState} {tc : TravCtx} {ps : PureState}
    {r : LBTerm} {st' : ErasureState} {ps' : PureState} (hm : tc.config.nat = .machine)
    (hk : k ≤ machineMaxLiteral)
    (h : (visitLiteral (m := PureM) (f + 1) (.natVal k)).runPure st tc pc ps = .ok ((r, st'), ps')) :
    ErasesM E B lps σ Γ Δ (.lit (.natVal k)) r ∧ (∀ L, ErasesDepsM E B σ L r) ∧ st' = st ∧
      ps' = ps := by
  obtain ⟨rfl, rfl, rfl⟩ := visitLiteral_small_run hm hk h
  exact ⟨.litSmall hk, fun _ => .prim, rfl, rfl⟩

/-- The large literal step: an erasure of the limb split (the induction hypothesis on the run of
`visitExpr` on it) is an erasure of the literal (`litBig`). -/
theorem step_litBig {f k : Nat} {st : ErasureState} {tc : TravCtx} {ps : PureState}
    {r : LBTerm} {st' : ErasureState} {ps' : PureState} (hm : tc.config.nat = .machine)
    (hk : machineMaxLiteral < k)
    (ih : (visitExpr (m := PureM) f (natLimbSplit k)).runPure st tc pc ps = .ok ((r, st'), ps') →
      ErasesM E B lps σ Γ Δ (natLimbSplit k) r)
    (h : (visitLiteral (m := PureM) (f + 1) (.natVal k)).runPure st tc pc ps = .ok ((r, st'), ps')) :
    ErasesM E B lps σ Γ Δ (.lit (.natVal k)) r :=
  .litBig hk (ih (visitLiteral_big_run hm hk h))

/-- The `Nat.zero` step: `primN 0` erases `Nat.zero` (`natZero`). -/
theorem step_natZero {f : Nat} {us : List Level} {st : ErasureState} {tc : TravCtx}
    {ps : PureState} {r : LBTerm} {st' : ErasureState} {ps' : PureState}
    (hm : tc.config.nat = .machine)
    (hext : (pc.view.isExtern ``Nat.zero && tc.config.1 == .preferAxiom) = false)
    (hrun : (visitConstructor (m := PureM) (f + 1) ``Nat.zero #[]).runPure st tc pc ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps σ Γ Δ (.const ``Nat.zero us) r ∧ (∀ L, ErasesDepsM E B σ L r) := by
  obtain ⟨rfl, -⟩ := visitConstructor_zero_run hm hext hrun
  exact ⟨.natZero, fun _ => .prim⟩

/-- The `Nat.succ` step: when `visitConst` returns the λ□ constant `Nat.add` and the argument
`1` erases to `primN 1`, the result `Nat.add a' 1` erases `Nat.succ a` (`natSucc`). -/
theorem step_natSucc {us : List Level} {a' : LBTerm} (ha : ErasesM E B lps σ Γ Δ a a') :
    ErasesM E B lps σ Γ Δ (.app (.const ``Nat.succ us) a)
      (.app (.app (.const (toKername ``Nat.add)) a') (primN 1)) :=
  .natSucc ha

end

end EraseProof.Machine.Trav
