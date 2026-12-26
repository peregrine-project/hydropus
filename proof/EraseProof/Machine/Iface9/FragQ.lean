import EraseProof.Machine.Iface8.FrameE
import EraseProof.Machine.Iface8.MutEnvA
import EraseProof.Machine.Trav.M.CasesNatInd

/-!
# A decidable fragment `Q` and its closure conditions

The bundles quantify over a fragment `Q : Lean.Expr → Prop` with closure conditions (`hQm`, `hQl`,
`hQv`, `hQb`, `hQp`, `hsplit`, `hQfv`, `hQapp`, `hQfvapp`, `hhead`, `hsucc`, `hrecQ`, `htypR`,
`FragLAM`, the conditions on `Nat.casesOn` spines, the oracle condition of that branch) and the
facts `hq` (the main term) and `MutEnvMRA`'s
`preRead`, `readQ` (the values the traversal reads). `fragQB decls`: a structural test, one arm per
constructor of `Lean.Expr`, admitting

* variables, sorts, applications, λs, Π-types, metadata and projections;
* literals up to `machineMaxLiteral` (so `hsplit` is vacuous);
* the constants of the closure that are neither recursors nor quotient constants nor `Nat.succ`,
  `Nat.casesOn`, `Int.casesOn` (`constQB`; so `hrecQ`, `htypR`, `hsucc`, the fields `natLam`
  and `natMF` of the `Nat.casesOn` spine conditions, and the oracle condition are vacuous);

and no `let` (so `hQv` and `hQb` are vacuous) and no metavariable. `QF decls` is `fragQB decls · =
true`. Every closure condition holds of `QF decls` at every closure (`hQl_QF` by
`fragQB_instantiate1'`); `hhead_QF` derives `hhead` from `CoreEnvM` (the oracle never answers `false`
at a theorem or an inductive, `noHeads_of_false`).

`hsucc` and `hQapp` together exclude every `Nat.succ` application from a fragment (`Q (.app
(.const Nat.succ us) a)` gives `Q (.const Nat.succ us)`, whose spine has no argument), so a
`Nat.succ`-free test is forced.

Counterpart: the fragment test of the eraser (`Erasure.declExclusion`, `Erasure.closureStep`); none
in CertiRocq or MetaRocq.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface9

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame
  EraseProof.Machine.Iface4

/-- The constants the fragment admits: those of the closure other than recursors, quotient
constants, `Nat.succ`, `Nat.casesOn` and `Int.casesOn`. -/
def constQB (decls : List ConstantInfo) (c : Name) : Bool :=
  match findDecl decls c with
  | some (.recInfo _) => false
  | some (.quotInfo _) => false
  | some _ => decide (c ≠ ``Nat.succ) && decide (c ≠ ``Nat.casesOn) && decide (c ≠ ``Int.casesOn)
  | none => false

/-- **The fragment test**, one arm per constructor of `Lean.Expr`. -/
def fragQB (decls : List ConstantInfo) : Lean.Expr → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .mvar _ => false
  | .sort _ => true
  | .const c _ => constQB decls c
  | .app f a => fragQB decls f && fragQB decls a
  | .lam _ t b _ => fragQB decls t && fragQB decls b
  | .forallE _ t b _ => fragQB decls t && fragQB decls b
  | .letE .. => false
  | .lit (.natVal k) => decide (k ≤ machineMaxLiteral)
  | .lit (.strVal _) => false
  | .mdata _ e => fragQB decls e
  | .proj _ _ b => fragQB decls b

/-- The fragment of the test. -/
def QF (decls : List ConstantInfo) (e : Lean.Expr) : Prop := fragQB decls e = true

section
variable {decls : List ConstantInfo}

/-- The test does not see the difference between a bound and a free variable. -/
theorem fragQB_instantiate1' (y : FVarId) :
    ∀ (b : Lean.Expr) (d : Nat), fragQB decls (b.instantiate1' (.fvar y) d) = fragQB decls b := by
  intro b
  induction b with
  | bvar i =>
    intro d
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split
      · rfl
      · rfl
  | fvar _ => intro d; rfl
  | mvar _ => intro d; rfl
  | sort _ => intro d; rfl
  | const _ _ => intro d; rfl
  | app f a ihf iha => intro d; simp only [Lean.Expr.instantiate1', fragQB, ihf, iha]
  | lam _ t b _ iht ihb => intro d; simp only [Lean.Expr.instantiate1', fragQB, iht, ihb]
  | forallE _ t b _ iht ihb => intro d; simp only [Lean.Expr.instantiate1', fragQB, iht, ihb]
  | letE _ t v b _ _ _ _ => intro d; rfl
  | lit _ => intro d; rfl
  | mdata _ e ih => intro d; simp only [Lean.Expr.instantiate1', fragQB, ih]
  | proj _ _ e ih => intro d; simp only [Lean.Expr.instantiate1', fragQB, ih]

/-- The head of a term of the fragment is admitted. -/
theorem constQB_of_getAppFn {e : Lean.Expr} {c : Name} {us : List Level}
    (h : fragQB decls e = true) (he : e.getAppFn = .const c us) : constQB decls c = true := by
  induction e with
  | const c' us' =>
    simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  | app f a ihf _ =>
    simp only [fragQB, Bool.and_eq_true] at h
    exact ihf h.1 (by simpa [Lean.Expr.getAppFn] using he)
  | _ => simp [Lean.Expr.getAppFn] at he

theorem hQm_QF : ∀ {d e}, QF decls (.mdata d e) → QF decls e := by
  intro d e h
  exact h

theorem hQl_QF : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    QF decls (.lam x A b bi) → QF decls (b.instantiate1' (.fvar y)) := by
  intro x A b bi y h
  simp only [QF, fragQB, Bool.and_eq_true] at h
  show fragQB decls _ = true
  rw [fragQB_instantiate1']
  exact h.2

theorem hQv_QF {cfg : ErasureConfig} : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool},
    QF decls (.letE x T v b nd) → QF decls v ∧ FrameM.MachineFreeM cfg v := by
  intro x T v b nd h
  simp [QF, fragQB] at h

theorem hQb_QF : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId},
    QF decls (.letE x T v b nd) → QF decls (b.instantiate1' (.fvar y)) := by
  intro x T v b nd y h
  simp [QF, fragQB] at h

theorem hQp_QF : ∀ {s i b}, QF decls (.proj s i b) → QF decls b := by
  intro s i b h
  exact h

theorem hQfv_QF : ∀ x, QF decls (.fvar x) := by
  intro x
  rfl

theorem hQapp_QF : ∀ f a, QF decls (.app f a) → QF decls f ∧ QF decls a := by
  intro f a h
  simpa [QF, fragQB] using h

theorem hQfvapp_QF : ∀ f x, QF decls f → QF decls (.app f (.fvar x)) := by
  intro f x h
  simpa [QF, fragQB] using h

theorem hsplit_QF {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} :
    ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → QF decls (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        QF decls (natLimbSplit k) ∧ ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧
          ∃ T, E[Γ] ⊢ t' : T := by
  intro lps n Γ Δ k t hk hq
  simp only [QF, fragQB, decide_eq_true_eq] at hq
  omega

theorem hsucc_QF : ∀ e us, QF decls e → e.getAppFn = .const ``Nat.succ us →
    (Steps.spineArgs e).length = 1 ∧ QF decls (.lit (.natVal 1)) := by
  intro e us h he
  have hc := constQB_of_getAppFn h he
  unfold constQB at hc
  split at hc <;> simp at hc

theorem hrecQ_QF : ∀ e c us rv (ls : List Erasure.Local), QF decls e → e.getAppFn = .const c us →
    findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
    c = ``Nat.rec ∧
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ (Steps.spineArgs e).length ∧
    ∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → motiveErasableB decls m = true := by
  intro e c us rv ls h he hrv _
  have hc := constQB_of_getAppFn h he
  simp [constQB, hrv] at hc

theorem htypR_QF {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} :
    ∀ e c us rv (ls : List Erasure.Local), QF decls e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
        {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A := by
  intro e c us rv ls h he hrv _
  have hc := constQB_of_getAppFn h he
  simp [constQB, hrv] at hc

theorem fragLAM_QF : FragLAM (QF decls) := by
  exact ⟨hQl_QF, hQapp_QF⟩

theorem fragCasesNM_QF {cfg : ErasureConfig} : FragCasesNM cfg (QF decls) := by
  refine ⟨hQfvapp_QF, fun c us xs0 h => ?_, fun us xs0 h => ?_, fun us xs0 h => ?_⟩
  · have hc := constQB_of_getAppFn h (Pipeline.Spec.getAppFn_mkAppN_const' c us xs0)
    unfold constQB at hc
    split at hc <;> simp_all
  · have hc := constQB_of_getAppFn h (Pipeline.Spec.getAppFn_mkAppN_const' _ us xs0)
    unfold constQB at hc
    split at hc <;> simp at hc
  · have hc := constQB_of_getAppFn h (Pipeline.Spec.getAppFn_mkAppN_const' _ us xs0)
    unfold constQB at hc
    split at hc <;> simp at hc

theorem casesNatOracleM_QF : CasesNatOracleM decls (QF decls) := by
  refine ⟨fun ls x us as h => ?_⟩
  have hc := constQB_of_getAppFn h (Pipeline.Spec.getAppFn_mkAppN_const' _ us as)
  unfold constQB at hc
  split at hc <;> simp at hc

/-- **`hhead` at the fragment from `CoreEnvM`**: a head the oracle keeps is neither a theorem nor an
inductive (`noHeads_of_false`); the fragment admits no recursor and no quotient constant, and
`ctorArity? = none` excludes a constructor, so the head is a definition, an opaque or an axiom of
the closure, which emits a λ□ constant. Counterpart: `is_erasableb` (`MR E/ErasureFunction.v:894`). -/
theorem hhead_QF {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} (hG : CoreEnvM E B P decls view cfg) :
    ∀ e c us (ls : List Erasure.Local), QF decls e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true := by
  intro e c us ls hq he hcs hca hqv hrv hf
  have hc := constQB_of_getAppFn hq he
  obtain ⟨hnt, hni⟩ := EraseProof.Machine.Iface8.noHeads_of_false (pc := ⟨decls, view⟩) hG ⟨ls, hf⟩
  cases hci : findDecl decls c with
  | none => simp [constQB, hci] at hc
  | some ci =>
    refine ⟨fun v hv => hnt c us v he (hci.trans hv), ci, rfl, ?_⟩
    cases ci with
    | defnInfo _ => rfl
    | opaqueInfo _ => rfl
    | axiomInfo _ => rfl
    | thmInfo v => exact absurd hci (hnt c us v he)
    | inductInfo iv => exact absurd hci (hni c us iv he)
    | ctorInfo cv =>
      simp only [ctorArity?, show findConst decls c = findDecl decls c from rfl, hci] at hca
      cases hca
    | recInfo rv => exact absurd hci (hrv rv)
    | quotInfo q => simp [constQB, hci] at hc

end

end EraseProof.Machine.Iface9
