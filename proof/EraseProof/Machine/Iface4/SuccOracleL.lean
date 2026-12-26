import EraseProof.Machine.Iface3.SuccOracle

/-!
# The oracle on the terms that the `Nat.casesOn` branch synthesizes

Under `nat := .machine` the traversal erases a `Nat.casesOn` with successor alternative `s` through
the terms `Nat.beq n 0`, `Nat.sub n 1` and `s (Nat.sub n 1)`, where `n : Nat` is a new local. The
structure `CasesNatOracleMW` states that the erasability oracle, when it returns an answer, answers
`false` on these three terms. It asks this under the locals of a well-formed traversal context
(`CtxOK`), extended by `n` for a variable that they do not bind. The restriction to such locals is
needed: the statement for `s (Nat.sub n 1)` is false for some `s` with free variables under
arbitrary lists of locals, namely when a local has a proposition as type.

Counterpart: MetaRocq's `is_erasableb` (`MR E/ErasureFunction.v:894`), decided in the context of
the term.
-/

open Lean Erasure EraseProof AsmNat
open EraseProof.OracleAgree EraseProof.Machine.Iface3

namespace EraseProof.Machine.Iface4

/-- The test on the codomain `B` of the successor alternative's type under the locals `ls`. -/
def codOKL (cx : Pure.Ctx) (ls : List Local) (B : Lean.Expr) : Bool :=
  looseFree 0 B && okFalse (Pure.isArity cx oracleFuel ls B) &&
    okSortNZ (Pure.inferType cx oracleFuel ls List.nil B >>= fun U => Pure.whnf cx oracleFuel ls U)

/-- The test on the whnf of the successor alternative's type under the locals `ls`. -/
def piCodOKL (cx : Pure.Ctx) (ls : List Local) : Except EraseError Lean.Expr → Bool
  | .ok (.forallE _ _ B _) => codOKL cx ls B
  | .ok (.sort _) => false
  | .ok (.bvar _) => false
  | .ok (.fvar _) => false
  | .ok (.mvar _) => false
  | .ok (.const _ _) => false
  | .ok (.app _ _) => false
  | .ok (.lam _ _ _ _) => false
  | .ok (.letE _ _ _ _ _) => false
  | .ok (.lit _) => false
  | .ok (.mdata _ _) => false
  | .ok (.proj _ _ _) => false
  | .error _ => false

/-- **The check on a successor alternative under the locals `ls`**: a λ (possibly with free
variables) whose type, computed by the oracle under `ls`, is a non-dependent Π-type whose codomain
the oracle keeps. Decidable for given locals. Reference: none (the oracle's tests of
`MR E/ErasureFunction.v:894 is_erasableb` on the branch's type, in the term's context). -/
def succAltLB (cx : Pure.Ctx) (ls : List Local) (s : Lean.Expr) : Bool :=
  match s with
  | .lam _ _ _ _ => piCodOKL cx ls
      (Pure.inferType cx oracleFuelP ls List.nil s >>= fun T => Pure.whnf cx oracleFuelP ls T)
  | .bvar _ => false
  | .fvar _ => false
  | .mvar _ => false
  | .sort _ => false
  | .const _ _ => false
  | .app _ _ => false
  | .forallE _ _ _ _ => false
  | .letE _ _ _ _ _ => false
  | .lit _ => false
  | .mdata _ _ => false
  | .proj _ _ _ => false

theorem piCodOKL_nil (cx : Pure.Ctx) (R : Except EraseError Lean.Expr) :
    piCodOKL cx List.nil R = piCodOK cx R := by
  rcases R with e | w
  · rfl
  · cases w <;> rfl

/-- The closed check is the instance at the empty list of locals. -/
theorem succAltLB_of_succAltB {cx : Pure.Ctx} {s : Lean.Expr} (h : succAltB cx s = true) :
    succAltLB cx List.nil s = true := by
  cases s with
  | lam n t b bi =>
    simp only [succAltB, Bool.and_eq_true] at h
    simp only [succAltLB, piCodOKL_nil]
    exact h.2
  | _ => simp [succAltB] at h

/-- The components of `succAltLB`. -/
theorem succAltLB_spec {cx : Pure.Ctx} {ls : List Local} {s : Lean.Expr}
    (hs : succAltLB cx ls s = true) :
    (∃ n t b bi, s = .lam n t b bi) ∧
      ∃ T₀ n' t' B bi', Pure.inferType cx oracleFuelP ls List.nil s = .ok T₀ ∧
        Pure.whnf cx oracleFuelP ls T₀ = .ok (.forallE n' t' B bi') ∧ codOKL cx ls B = true := by
  cases s with
  | lam n t b bi =>
    simp only [succAltLB] at hs
    refine ⟨⟨n, t, b, bi, rfl⟩, ?_⟩
    generalize hR : Pure.inferType cx oracleFuelP ls List.nil (.lam n t b bi) = R at hs
    rcases R with e | T₀
    · simp [piCodOKL, bind, Except.bind] at hs
    · generalize hW : Pure.whnf cx oracleFuelP ls T₀ = W at hs
      simp only [bind, Except.bind, hW] at hs
      rcases W with e | w
      · simp [piCodOKL] at hs
      · cases w <;> simp [piCodOKL] at hs
        grind
  | _ => simp [succAltLB] at hs

/-- **The oracle keeps `s a` under every list of locals that agrees with `ls` on a support of
`s`**, when `s` passes `succAltLB` under `ls`, in declarations whose read expressions are closed.
The proof of `isErasable_app_of_succAltB` with the support `S` in place of the empty one.
Reference: none (`MR E/ErasureFunction.v:894 is_erasableb`). -/
theorem isErasable_app_of_succAltLB {decls : List ConstantInfo} (hcl : ClosedDecls decls)
    {S : FVarId → Prop} {ls ls₂ : List Local} (hsup : LocalsSupport S ls)
    (hag : LocalsAgree S ls ls₂) {s : Lean.Expr} (hS : FVarsIn S s)
    (hs : succAltLB ⟨decls⟩ ls s = true) (a : Lean.Expr) :
    ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel ls₂ (.app s a) = .ok b → b = false := by
  intro b h
  obtain ⟨⟨n, t, bd, bi, rfl⟩, T₀, n', t', B, bi', hR, hW, hcod⟩ := succAltLB_spec hs
  simp only [codOKL, Bool.and_eq_true] at hcod
  obtain ⟨⟨hlf, har⟩, hsort⟩ := hcod
  have ⟨iT, fT⟩ := inferType_agree (cx := ⟨decls⟩) hcl hsup hag oracleFuelP List.nil _ hS
    (by simp)
  have hT₀ := fT T₀ hR
  have ⟨iW, fW⟩ := whnf_agree (cx := ⟨decls⟩) hcl hsup hag oracleFuelP T₀ hT₀
  have hB : FVarsIn S B := (fW _ hW).2
  have hR' : Pure.inferType ⟨decls⟩ oracleFuelP ls₂ List.nil (.lam n t bd bi) = .ok T₀ := iT ▸ hR
  have hW' : Pure.whnf ⟨decls⟩ oracleFuelP ls₂ T₀ = .ok (.forallE n' t' B bi') := iW ▸ hW
  have hApp : Pure.inferType ⟨decls⟩ oracleFuel ls₂ List.nil (.app (.lam n t bd bi) a) = .ok B := by
    rw [Iface3.oracleFuel_eq]
    simp only [Pure.inferType, hR', hW', bind, Except.bind, pure, Except.pure]
    rw [instantiate1'_looseFree a hlf]
  have har' : Pure.isArity ⟨decls⟩ oracleFuel ls₂ B = .ok false := by
    rw [← isArity_agree (cx := ⟨decls⟩) hcl hsup hag oracleFuel B hB]
    revert har
    rcases Pure.isArity ⟨decls⟩ oracleFuel ls B with e | c
    · simp [okFalse]
    · cases c <;> simp [okFalse]
  have ⟨iU, fU⟩ := inferType_agree (cx := ⟨decls⟩) hcl hsup hag oracleFuel List.nil B hB (by simp)
  generalize hUr : Pure.inferType ⟨decls⟩ oracleFuel ls List.nil B = UR at hsort iU fU
  rcases UR with e | U
  · simp [okSortNZ, bind, Except.bind] at hsort
  obtain ⟨iw, -⟩ := whnf_agree (cx := ⟨decls⟩) hcl hsup hag oracleFuel U (fU U rfl)
  simp only [bind, Except.bind] at hsort
  generalize hwr : Pure.whnf ⟨decls⟩ oracleFuel ls U = WR at hsort iw
  rcases WR with e | w
  · simp [okSortNZ] at hsort
  cases w <;> simp [okSortNZ] at hsort
  rename_i u
  have hsp : spine (Lean.Expr.app (.lam n t bd bi) a) = (Lean.Expr.lam n t bd bi, [a]) := rfl
  simp only [Pure.isErasable, hsp, hApp, har', ← iU, ← iw, bind, Except.bind, pure, Except.pure,
    hsort] at h
  simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at h
  exact h.symm

/-- **The lemma as the closed instance** (`S := ∅`, `ls := []`) of
`isErasable_app_of_succAltLB`. -/
theorem isErasable_app_of_succAltB' {decls : List ConstantInfo} (hcl : ClosedDecls decls)
    {s : Lean.Expr} (hs : succAltB ⟨decls⟩ s = true) (ls : List Local) (a : Lean.Expr) :
    ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel ls (.app s a) = .ok b → b = false :=
  isErasable_app_of_succAltLB hcl (localsSupport_empty List.nil) (localsAgree_empty List.nil ls)
    (succAltB_spec hs).2.1 (succAltLB_of_succAltB hs) a

/-- The locals that a list binds. -/
def BoundIn (ls : List Local) (y : FVarId) : Prop := (Pure.findLocal ls y).isSome = true

/-- **A list of locals and its extension by a local it does not bind agree on the variables it
binds.** -/
theorem localsAgree_cons_fresh {ls : List Local} {l : Local}
    (hx : Pure.findLocal ls l.fvarId = none) : LocalsAgree (BoundIn ls) ls (l :: ls) := by
  intro y hy
  have hne : (l.fvarId == y) = false := by
    cases h : l.fvarId == y with
    | false => rfl
    | true =>
      have := beq_iff_eq.1 h
      subst this
      unfold BoundIn at hy
      rw [hx] at hy
      cases hy
  simp only [Pure.findLocal, List.find?_cons, hne]

/-- A list of locals and its extension by a local it does not bind agree on every support of
variables the list binds. -/
theorem localsAgree_cons_freshS {ls : List Local} {l : Local} {S : FVarId → Prop}
    (hSB : ∀ y, S y → BoundIn ls y) (hx : Pure.findLocal ls l.fvarId = none) :
    LocalsAgree S ls (l :: ls) :=
  fun y hy => localsAgree_cons_fresh hx y (hSB y hy)

/-- **The successor member under `n : Nat :: ls`** from the check under `ls`, for an alternative
with a support `S` of variables that `ls` binds, closed under the locals' types and values, and a
variable `x` that `ls` does not bind. Reference: none. -/
theorem succMember_of_succAltLB {decls : List ConstantInfo} (hcl : ClosedDecls decls)
    {ls : List Local} {S : FVarId → Prop} (hsup : LocalsSupport S ls)
    (hSB : ∀ y, S y → BoundIn ls y) {x : FVarId}
    (hx : Pure.findLocal ls x = none) {s : Lean.Expr} (hS : FVarsIn S s)
    (hs : succAltLB ⟨decls⟩ ls s = true) :
    ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls)
      (.app s (mkAppN (.const ``Nat.sub List.nil)
        (List.toArray [.fvar x, .lit (.natVal 1)]))) = .ok b → b = false :=
  isErasable_app_of_succAltLB hcl hsup
    (localsAgree_cons_freshS (l := ⟨x, `n, .const ``Nat List.nil, none⟩) hSB hx) hS hs _

/-- The codomain test reads the locals on a support of the codomain only. -/
theorem codOKL_agree {decls : List ConstantInfo} (hcl : ClosedDecls decls) {S : FVarId → Prop}
    {ls₁ ls₂ : List Local} (hsup : LocalsSupport S ls₁) (hag : LocalsAgree S ls₁ ls₂)
    {B : Lean.Expr} (hB : FVarsIn S B) : codOKL ⟨decls⟩ ls₁ B = codOKL ⟨decls⟩ ls₂ B := by
  unfold codOKL
  rw [isArity_agree (cx := ⟨decls⟩) hcl hsup hag oracleFuel B hB]
  have ⟨iU, fU⟩ := inferType_agree (cx := ⟨decls⟩) hcl hsup hag oracleFuel List.nil B hB (by simp)
  rw [← iU]
  cases hU : Pure.inferType ⟨decls⟩ oracleFuel ls₁ List.nil B with
  | error e => rfl
  | «ok» U =>
    obtain ⟨iW, -⟩ := whnf_agree (cx := ⟨decls⟩) hcl hsup hag oracleFuel U (fU U hU)
    simp only [bind, Except.bind]
    rw [iW]

/-- **The check reads the locals on a support of the alternative only.** -/
theorem succAltLB_agree {decls : List ConstantInfo} (hcl : ClosedDecls decls) {S : FVarId → Prop}
    {ls₁ ls₂ : List Local} (hsup : LocalsSupport S ls₁) (hag : LocalsAgree S ls₁ ls₂)
    {s : Lean.Expr} (hS : FVarsIn S s) : succAltLB ⟨decls⟩ ls₁ s = succAltLB ⟨decls⟩ ls₂ s := by
  cases s with
  | lam n t b bi =>
    simp only [succAltLB]
    have ⟨iT, fT⟩ := inferType_agree (cx := ⟨decls⟩) hcl hsup hag oracleFuelP List.nil
      (.lam n t b bi) hS (by simp)
    rw [← iT]
    cases hR : Pure.inferType ⟨decls⟩ oracleFuelP ls₁ List.nil (.lam n t b bi) with
    | error e => rfl
    | «ok» T =>
      have ⟨iW, fW⟩ := whnf_agree (cx := ⟨decls⟩) hcl hsup hag oracleFuelP T (fT T hR)
      simp only [bind, Except.bind]
      rw [← iW]
      cases hW : Pure.whnf ⟨decls⟩ oracleFuelP ls₁ T with
      | error e => rfl
      | «ok» w =>
        cases w with
        | forallE n' t' B bi' =>
          exact codOKL_agree hcl hsup hag (fW _ hW).2
        | _ => rfl
  | _ => rfl

/-! ## The structure with the locals of a well-formed context -/

section
variable {ζ : Metalean.Sigs}

/-- **The oracle hypothesis of the `casesNat` branch**: the oracle keeps the
synthesized terms of the `casesNat` branch under the locals of a traversal context with `CtxOK`,
extended by `n : Nat` for a variable `x` they do not bind. Reference: none. -/
structure CasesNatOracleMW (E : Metalean.Env ζ) (B : Binds ζ) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (Q : Lean.Expr → Prop) : Prop where
  oracle : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {ps : PureState},
    Steps.CtxOK E B lps Γ Δ cfg tc ps →
    ∀ (x : FVarId), Pure.findLocal tc.locals x = none →
    ∀ (us : List Level) (as : List Lean.Expr),
    Q (mkAppN (.const ``Nat.casesOn us) as.toArray) →
    ∀ T ∈ [mkAppN (.const ``Nat.beq List.nil) (List.toArray [.fvar x, .lit (.natVal 0)]),
        mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)])] ++
        (as[3]?.toList.map fun s => Lean.Expr.app s
          (mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)]))),
      ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel
        (⟨x, `n, .const ``Nat List.nil, none⟩ :: tc.locals) T = .ok b → b = false

/-- The structure over every list of locals implies the one over well-formed contexts. -/
theorem _root_.EraseProof.Machine.Trav.M.CasesNatOracleM.toW {E : Metalean.Env ζ} {B : Binds ζ}
    {cfg : ErasureConfig} {decls : List ConstantInfo} {Q : Lean.Expr → Prop}
    (h : Trav.M.CasesNatOracleM decls Q) : CasesNatOracleMW E B cfg decls Q where
  oracle {_ _ _ _ tc _} _ x _ us as hq T hT b hb := h.oracle tc.locals x us as hq T hT b hb

/-- **The premise on the fragment, with the locals of a well-formed context**: in every traversal
context with `CtxOK`, the successor alternative of every `Nat.casesOn` spine of `Q` has a support
`S` of variables the locals bind, closed under the locals' types and values, and passes
`succAltLB` under the locals. Reference: none. -/
def SuccAltsLQ (E : Metalean.Env ζ) (B : Binds ζ) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (Q : Lean.Expr → Prop) : Prop :=
  ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {tc : TravCtx} {ps : PureState}, Steps.CtxOK E B lps Γ Δ cfg tc ps →
    ∀ (us : List Level) (as : List Lean.Expr), Q (mkAppN (.const ``Nat.casesOn us) as.toArray) →
    ∀ s, as[3]? = some s →
      ∃ S : FVarId → Prop, LocalsSupport S tc.locals ∧ (∀ y, S y → BoundIn tc.locals y) ∧
        FVarsIn S s ∧ succAltLB ⟨decls⟩ tc.locals s = true

/-- **The closed premise implies the premise with the locals** (`S := ∅`; the check under
the context's locals equals the check under no local, `succAltLB_agree`). -/
theorem succAltsLQ_of_succAltsQ {E : Metalean.Env ζ} {B : Binds ζ} {cfg : ErasureConfig}
    {decls : List ConstantInfo} {Q : Lean.Expr → Prop} (hcl : ClosedDecls decls)
    (hQ : SuccAltsQ decls Q) : SuccAltsLQ E B cfg decls Q := by
  intro _ _ _ _ tc _ _ us as hq s hs
  have h := hQ us as hq s hs
  have hS := (succAltB_spec h).2.1
  refine ⟨fun _ => False, localsSupport_empty tc.locals, fun _ hy => hy.elim, hS, ?_⟩
  rw [← succAltLB_agree hcl (localsSupport_empty List.nil) (localsAgree_empty List.nil tc.locals) hS]
  exact succAltLB_of_succAltB h

/-- **`CasesNatOracleMW` from `SuccAltsLQ`**: the operation members (`OpTypes`) with the
successor member from the check under the context's locals (`succMember_of_succAltLB`).
Reference: none. -/
theorem casesNatOracleMW_of_succAltsLQ {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hG : Trav.M.CoreEnvM E B P decls view cfg) (hD : Trav.FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hNv : Trav.M.NatEnvM E B) (hOp : Pipeline.Spec.OpTypes E B)
    (hlB : ∀ ηB : Metalean.Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηB 0) →
      (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} ≠ .zero)
    (hQ : SuccAltsLQ E B cfg decls Q) : CasesNatOracleMW E B cfg decls Q where
  oracle {_ _ _ _ tc _} hctx x hx us as hq T hT b h := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
      Option.mem_toList] at hT
    rcases hT with rfl | rfl | ⟨s, hs, rfl⟩
    · exact Iface2.isErasable_beq_natCase hG hD hNv hOp hlB x tc.locals b h
    · exact Iface2.isErasable_sub_natCase hG hD hNv hOp hlB x tc.locals b h
    · obtain ⟨S, hsup, hSB, hS, hsl⟩ := hQ hctx us as hq s (Option.mem_def.mp hs)
      exact succMember_of_succAltLB hD.closed hsup hSB hx hS hsl b h

/-- **`SuccAltsLQ` at `k1nvCases`'s fragment** (`succAltsQ_k1nvCases`), under
`ClosedDecls` of the program's declarations. -/
theorem succAltsLQ_k1nvCases {E : Metalean.Env ζ} {B : Binds ζ} {cfg : ErasureConfig}
    (hcl : ClosedDecls NV.casesS.P) : SuccAltsLQ E B cfg NV.casesS.P QCases :=
  succAltsLQ_of_succAltsQ hcl succAltsQ_k1nvCases

end

end EraseProof.Machine.Iface4
