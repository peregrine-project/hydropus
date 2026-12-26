import EraseProof.Machine.Iface2.OracleOps
import EraseProof.Oracle.Agree
import EraseProof.Machine.NV.Progs

/-!
# Terms without free variables, and agreement of lists of locals

The erasability oracle reads the types of a term's free variables from a list of locals. On a term
without free variables its answer does not depend on that list. This file has the premises of that
argument:

* `fvarFree`: the check that a term has no free variable; `fvarsIn_of_fvarFree`: if it answers `true`,
  the free variables of the term lie in the empty set;
* `localsSupport_empty`, `localsAgree_empty`: for the empty set of free variables, every list of
  locals is a support, and any two lists agree.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open EraseProof.OracleAgree

namespace EraseProof.Machine.Iface3

/-! ## The check -/

/-- No free variable (`FVarsIn (fun _ => False)`, as a `Bool`). -/
def fvarFree : Lean.Expr → Bool
  | .fvar _ => false
  | .app f a => fvarFree f && fvarFree a
  | .lam _ t b _ => fvarFree t && fvarFree b
  | .forallE _ t b _ => fvarFree t && fvarFree b
  | .letE _ t v b _ => fvarFree t && fvarFree v && fvarFree b
  | .mdata _ e => fvarFree e
  | .proj _ _ e => fvarFree e
  | .bvar _ => true
  | .mvar _ => true
  | .sort _ => true
  | .const _ _ => true
  | .lit _ => true

/-- No loose bound variable at index `d` or above (the indices `instantiate1' · · d` rewrites). -/
def looseFree (d : Nat) : Lean.Expr → Bool
  | .bvar i => decide (i < d)
  | .app f a => looseFree d f && looseFree d a
  | .lam _ t b _ => looseFree d t && looseFree (d + 1) b
  | .forallE _ t b _ => looseFree d t && looseFree (d + 1) b
  | .letE _ t v b _ => looseFree d t && looseFree d v && looseFree (d + 1) b
  | .mdata _ e => looseFree d e
  | .proj _ _ e => looseFree d e
  | .fvar _ => true
  | .mvar _ => true
  | .sort _ => true
  | .const _ _ => true
  | .lit _ => true

/-- `true` on `.ok false` (the oracle's test answered "no"). -/
def okFalse : Except EraseError Bool → Bool
  | .ok b => !b
  | .error _ => false

/-- `true` on `.ok (.sort u)` with `u` not always zero. -/
def okSortNZ : Except EraseError Lean.Expr → Bool
  | .ok (.sort u) => !Pure.alwaysZero u
  | .ok (.bvar _) => false
  | .ok (.fvar _) => false
  | .ok (.mvar _) => false
  | .ok (.const _ _) => false
  | .ok (.app _ _) => false
  | .ok (.lam _ _ _ _) => false
  | .ok (.forallE _ _ _ _) => false
  | .ok (.letE _ _ _ _ _) => false
  | .ok (.lit _) => false
  | .ok (.mdata _ _) => false
  | .ok (.proj _ _ _) => false
  | .error _ => false

/-- The test on the codomain `B` of the successor alternative's type. -/
def codOK (cx : Pure.Ctx) (B : Lean.Expr) : Bool :=
  looseFree 0 B && okFalse (Pure.isArity cx oracleFuel List.nil B) &&
    okSortNZ (Pure.inferType cx oracleFuel List.nil List.nil B >>= fun U => Pure.whnf cx oracleFuel List.nil U)

/-- The test on the whnf of the successor alternative's type: a Π-type with a codomain passing
`codOK`. -/
def piCodOK (cx : Pure.Ctx) : Except EraseError Lean.Expr → Bool
  | .ok (.forallE _ _ B _) => codOK cx B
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

/-- The fuel of the oracle's inner calls on an application (`oracleFuel = oracleFuelP + 1`). -/
def oracleFuelP : Nat := 2 ^ 20 - 1

theorem oracleFuel_eq : oracleFuel = oracleFuelP + 1 := rfl

/-- **The check on a successor alternative** `s` of a `Nat.casesOn` spine: a closed λ whose type,
computed by the oracle in the empty context, is a non-dependent Π-type whose codomain the oracle
keeps. Decidable; evaluated per spine. Reference: none (the oracle's tests of
`MR E/ErasureFunction.v:894 is_erasableb` on the branch's type). -/
def succAltB (cx : Pure.Ctx) (s : Lean.Expr) : Bool :=
  match s with
  | .lam _ _ _ _ => fvarFree s &&
      piCodOK cx (Pure.inferType cx oracleFuelP List.nil List.nil s >>= fun T => Pure.whnf cx oracleFuelP List.nil T)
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

/-! ## Soundness -/

theorem fvarsIn_of_fvarFree : ∀ {e : Lean.Expr}, fvarFree e = true → FVarsIn (fun _ => False) e
  | .fvar _, h => by simp [fvarFree] at h
  | .app f a, h => by
    simp only [fvarFree, Bool.and_eq_true] at h
    exact ⟨fvarsIn_of_fvarFree h.1, fvarsIn_of_fvarFree h.2⟩
  | .lam _ t b _, h => by
    simp only [fvarFree, Bool.and_eq_true] at h
    exact ⟨fvarsIn_of_fvarFree h.1, fvarsIn_of_fvarFree h.2⟩
  | .forallE _ t b _, h => by
    simp only [fvarFree, Bool.and_eq_true] at h
    exact ⟨fvarsIn_of_fvarFree h.1, fvarsIn_of_fvarFree h.2⟩
  | .letE _ t v b _, h => by
    simp only [fvarFree, Bool.and_eq_true] at h
    exact ⟨fvarsIn_of_fvarFree h.1.1, fvarsIn_of_fvarFree h.1.2, fvarsIn_of_fvarFree h.2⟩
  | .mdata _ e, h => fvarsIn_of_fvarFree (e := e) h
  | .proj _ _ e, h => fvarsIn_of_fvarFree (e := e) h
  | .bvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .const _ _, _ => trivial
  | .lit _, _ => trivial

/-- `instantiate1'` at depth `d` is the identity on a term without loose bound variables at `d` or
above. -/
theorem instantiate1'_looseFree (a : Lean.Expr) :
    ∀ {e : Lean.Expr} {d : Nat}, looseFree d e = true → e.instantiate1' a d = e
  | .bvar i, d, h => by
    simp only [looseFree, decide_eq_true_eq] at h
    simp [Lean.Expr.instantiate1', h]
  | .app f x, d, h => by
    simp only [looseFree, Bool.and_eq_true] at h
    simp only [Lean.Expr.instantiate1', instantiate1'_looseFree a h.1, instantiate1'_looseFree a h.2]
  | .lam _ t b _, d, h => by
    simp only [looseFree, Bool.and_eq_true] at h
    simp only [Lean.Expr.instantiate1', instantiate1'_looseFree a h.1, instantiate1'_looseFree a h.2]
  | .forallE _ t b _, d, h => by
    simp only [looseFree, Bool.and_eq_true] at h
    simp only [Lean.Expr.instantiate1', instantiate1'_looseFree a h.1, instantiate1'_looseFree a h.2]
  | .letE _ t v b _, d, h => by
    simp only [looseFree, Bool.and_eq_true] at h
    simp only [Lean.Expr.instantiate1', instantiate1'_looseFree a h.1.1,
      instantiate1'_looseFree a h.1.2, instantiate1'_looseFree a h.2]
  | .mdata _ e, d, h => by
    simp only [Lean.Expr.instantiate1', instantiate1'_looseFree a (e := e) h]
  | .proj _ _ e, d, h => by
    simp only [Lean.Expr.instantiate1', instantiate1'_looseFree a (e := e) h]
  | .fvar _, _, _ => rfl
  | .mvar _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .lit _, _, _ => rfl

theorem localsSupport_empty (ls : List Local) : LocalsSupport (fun _ => False) ls :=
  fun _ h => h.elim

theorem localsAgree_empty (ls₁ ls₂ : List Local) : LocalsAgree (fun _ => False) ls₁ ls₂ :=
  fun _ h => h.elim

/-- The components of `succAltB`: the alternative is a closed λ, its type `T₀` in the empty context
has the whnf `∀ _ : _, B`, and `B` passes `codOK`. -/
theorem succAltB_spec {cx : Pure.Ctx} {s : Lean.Expr} (hs : succAltB cx s = true) :
    (∃ n t b bi, s = .lam n t b bi) ∧ FVarsIn (fun _ => False) s ∧
      ∃ T₀ n' t' B bi', Pure.inferType cx oracleFuelP List.nil List.nil s = .ok T₀ ∧
        Pure.whnf cx oracleFuelP List.nil T₀ = .ok (.forallE n' t' B bi') ∧ codOK cx B = true := by
  cases s with
  | lam n t b bi =>
    simp only [succAltB, Bool.and_eq_true] at hs
    obtain ⟨hfree, hpi⟩ := hs
    refine ⟨⟨n, t, b, bi, rfl⟩, fvarsIn_of_fvarFree hfree, ?_⟩
    generalize hR : Pure.inferType cx oracleFuelP List.nil List.nil (.lam n t b bi) = R at hpi
    rcases R with e | T₀
    · simp [piCodOK, bind, Except.bind] at hpi
    · generalize hW : Pure.whnf cx oracleFuelP List.nil T₀ = W at hpi
      simp only [bind, Except.bind, hW] at hpi
      rcases W with e | w
      · simp [piCodOK] at hpi
      · cases w <;> simp [piCodOK] at hpi
        grind
  | _ => simp [succAltB] at hs

/-- **The oracle keeps `s a` under every list of locals** when the successor alternative `s`
passes `succAltB`, in declarations whose read expressions are closed: the oracle's type
computations on the closed `s` and on the codomain read no local (`inferType_agree`, `whnf_agree`,
`isArity_agree` with the empty support), and the branch's type is the codomain whatever `a`
(`instantiate1'_looseFree`). Reference: none (`MR E/ErasureFunction.v:894 is_erasableb`). -/
theorem isErasable_app_of_succAltB {decls : List ConstantInfo} (hcl : ClosedDecls decls)
    {s : Lean.Expr} (hs : succAltB ⟨decls⟩ s = true) (ls : List Local) (a : Lean.Expr) :
    ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel ls (.app s a) = .ok b → b = false := by
  intro b h
  obtain ⟨⟨n, t, bd, bi, rfl⟩, hS, T₀, n', t', B, bi', hR, hW, hcod⟩ := succAltB_spec hs
  simp only [codOK, Bool.and_eq_true] at hcod
  obtain ⟨⟨hlf, har⟩, hsort⟩ := hcod
  have ⟨iT, fT⟩ := inferType_agree (cx := ⟨decls⟩) hcl (localsSupport_empty List.nil)
    (localsAgree_empty List.nil ls) oracleFuelP List.nil _ hS (by simp)
  have hT₀ := fT T₀ hR
  have ⟨iW, fW⟩ := whnf_agree (cx := ⟨decls⟩) hcl (localsSupport_empty List.nil)
    (localsAgree_empty List.nil ls) oracleFuelP T₀ hT₀
  have hB : FVarsIn (fun _ => False) B := (fW _ hW).2
  have hR' : Pure.inferType ⟨decls⟩ oracleFuelP ls List.nil (.lam n t bd bi) = .ok T₀ := iT ▸ hR
  have hW' : Pure.whnf ⟨decls⟩ oracleFuelP ls T₀ = .ok (.forallE n' t' B bi') := iW ▸ hW
  have hApp : Pure.inferType ⟨decls⟩ oracleFuel ls List.nil (.app (.lam n t bd bi) a) = .ok B := by
    rw [oracleFuel_eq]
    simp only [Pure.inferType, hR', hW', bind, Except.bind, pure, Except.pure]
    rw [instantiate1'_looseFree a hlf]
  have har' : Pure.isArity ⟨decls⟩ oracleFuel ls B = .ok false := by
    rw [← isArity_agree (cx := ⟨decls⟩) hcl (localsSupport_empty List.nil)
      (localsAgree_empty List.nil ls) oracleFuel B hB]
    revert har
    rcases Pure.isArity ⟨decls⟩ oracleFuel List.nil B with e | c
    · simp [okFalse]
    · cases c <;> simp [okFalse]
  have ⟨iU, fU⟩ := inferType_agree (cx := ⟨decls⟩) hcl (localsSupport_empty List.nil)
    (localsAgree_empty List.nil ls) oracleFuel List.nil B hB (by simp)
  generalize hUr : Pure.inferType ⟨decls⟩ oracleFuel List.nil List.nil B = UR at hsort iU fU
  rcases UR with e | U
  · simp [okSortNZ, bind, Except.bind] at hsort
  obtain ⟨iw, -⟩ := whnf_agree (cx := ⟨decls⟩) hcl (localsSupport_empty List.nil)
    (localsAgree_empty List.nil ls) oracleFuel U (fU U rfl)
  simp only [bind, Except.bind] at hsort
  generalize hwr : Pure.whnf ⟨decls⟩ oracleFuel List.nil U = WR at hsort iw
  rcases WR with e | w
  · simp [okSortNZ] at hsort
  cases w <;> simp [okSortNZ] at hsort
  rename_i u
  have hsp : spine (Lean.Expr.app (.lam n t bd bi) a) = (Lean.Expr.lam n t bd bi, [a]) := rfl
  simp only [Pure.isErasable, hsp, hApp, har', ← iU, ← iw, bind, Except.bind, pure, Except.pure,
    hsort] at h
  simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at h
  exact h.symm

/-! ## The premise on the fragment and the member -/

/-- **The premise on the fragment `Q`**: the successor alternative of every `Nat.casesOn` spine of
`Q` passes `succAltB`. A property of the spines of `Q`, decided per spine. Reference: none. -/
def SuccAltsQ (decls : List ConstantInfo) (Q : Lean.Expr → Prop) : Prop :=
  ∀ (us : List Level) (as : List Lean.Expr), Q (mkAppN (.const ``Nat.casesOn us) as.toArray) →
    ∀ s, as[3]? = some s → succAltB ⟨decls⟩ s = true

/-- **The successor member of `CasesNatOracleM` under `SuccAltsQ`** (the hypothesis `hS` of
`casesNatOracleM_of_succ`), in declarations whose read expressions are closed. -/
theorem succMember_of_succAltsQ {decls : List ConstantInfo} {Q : Lean.Expr → Prop}
    (hcl : ClosedDecls decls) (hQ : SuccAltsQ decls Q) :
    ∀ (ls : List Local) (x : FVarId) (us : List Level) (as : List Lean.Expr),
      Q (mkAppN (.const ``Nat.casesOn us) as.toArray) → ∀ s, as[3]? = some s →
      ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls)
        (.app s (mkAppN (.const ``Nat.sub List.nil)
          (List.toArray [.fvar x, .lit (.natVal 1)]))) = .ok b → b = false :=
  fun _ _ us as hq s hs => isErasable_app_of_succAltB hcl (hQ us as hq s hs) _ _

/-- **`CasesNatOracleM` under `SuccAltsQ`**: `casesNatOracleM_of_succ` (the operation
members from the types of decision 8, `OpTypes`) with the successor member from the decidable
premise (`succMember_of_succAltsQ`; `ClosedDecls` is the field `closed` of `DeclsOK`). Reference:
none. -/
theorem casesNatOracleM_of_succAltsQ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hG : Trav.M.CoreEnvM E B P decls view cfg) (hD : Trav.FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hNv : Trav.M.NatEnvM E B) (hOp : Pipeline.Spec.OpTypes E B)
    (hlB : ∀ ηB : Metalean.Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηB 0) →
      (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} ≠ .zero)
    (hQ : SuccAltsQ decls Q) : Trav.M.CasesNatOracleM decls Q :=
  Iface2.casesNatOracleM_of_succ hG hD hNv hOp hlB (succMember_of_succAltsQ hD.closed hQ)

/-! ## Witness at K1-NV's program `k1nvCases 3` -/

/-- The successor alternative of the `Nat.casesOn` spine in the body of `k1nvCases`, read from the
program's declarations (`none` when the shape differs). -/
def k1nvCasesSucc : Option Lean.Expr :=
  match findDecl NV.casesS.P ``NV.k1nvCases with
  | some (.defnInfo d) =>
    match d.value with
    | .lam _ _ b _ => (spine b).2[3]?
    | _ => none
  | _ => none

/-- The successor alternative of `k1nvCases`, as elaborated (`fun m => m`). -/
def sK : Lean.Expr := k1nvCasesSucc.getD (.bvar 0)

/-- `k1nvCases`'s body is a `Nat.casesOn` spine with a successor alternative (kernel). -/
theorem k1nvCasesSucc_isSome : k1nvCasesSucc.isSome = true := by decide +kernel

/-- **The premise holds at `k1nvCases`** (kernel): its successor alternative `fun m => m : Nat →
Nat` is closed, its type is the non-dependent `Nat → Nat`, and the oracle keeps `Nat`. -/
theorem succAltB_k1nvCases : succAltB ⟨NV.casesS.P⟩ sK = true := by
  decide +kernel

/-- The fragment of the `Nat.casesOn` spines of `k1nvCases`'s body: the spine of its body with any
motive, zero alternative and free variable as the major premise, and `k1nvCases`'s successor
alternative. -/
def QCases (e : Lean.Expr) : Prop :=
  ∃ (us : List Level) (mot z : Lean.Expr) (y : FVarId),
    e = mkAppN (.const ``Nat.casesOn us) (List.toArray [mot, .fvar y, z, sK])

/-- **`SuccAltsQ` at `k1nvCases`'s fragment.** -/
theorem succAltsQ_k1nvCases : SuccAltsQ NV.casesS.P QCases := by
  intro us as hq s hs
  obtain ⟨us', mot, z, y, he⟩ := hq
  have has := congrArg Pipeline.Spec.spineArgs he
  rw [Pipeline.Spec.spineArgs_mkAppN, Pipeline.Spec.spineArgs_mkAppN] at has
  subst has
  cases hs
  exact succAltB_k1nvCases

/-- **The successor member at `k1nvCases`'s fragment**, under `ClosedDecls` of the program's
declarations (the field `closed` of `DeclsOK`). -/
theorem succMember_k1nvCases (hcl : ClosedDecls NV.casesS.P) :
    ∀ (ls : List Local) (x : FVarId) (us : List Level) (as : List Lean.Expr),
      QCases (mkAppN (.const ``Nat.casesOn us) as.toArray) → ∀ s, as[3]? = some s →
      ∀ b, Pure.isErasable ⟨NV.casesS.P⟩ oracleFuel (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls)
        (.app s (mkAppN (.const ``Nat.sub List.nil)
          (List.toArray [.fvar x, .lit (.natVal 1)]))) = .ok b → b = false :=
  succMember_of_succAltsQ hcl succAltsQ_k1nvCases

end EraseProof.Machine.Iface3
