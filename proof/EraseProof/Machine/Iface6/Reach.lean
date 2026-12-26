import EraseProof.Machine.Iface6.ScopeT
import EraseProof.Machine.Iface4.EnvFields

/-!
# The closed scope of a value: the constants that do not reach the constant

To show that the run on the value `v` of a constant `c` does not register `c`, one needs a set
`T ⊇ NatIntX` closed up to the axiom branch (`TClosedA`) that holds the constants of `v` and not
`c`. `DepEdge` is the dependency relation of `visitMutual`: a constant that does not take the axiom
branch and is no theorem (the constant step does not come to a theorem, `ConstVisited`) depends on the members of its block and on the constants of its values, as `declInfo?` returns
them. The constants that do not reach `c` through `DepEdge` are closed (`tClosedA_notReach`). They
are such a set `T` under three conditions (`hT_of_noReach`, `not_reaches_natIntX`): `c` is not in
`NatIntX`, no constant of `NatIntX` reaches `c` (the realised operations under
`RealisedAxV` take the axiom branch and reach nothing but themselves), and no constant of `v` reaches `c` (the acyclicity of the dependencies through `c`).

Counterpart: MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`), where the
environment is erased in its order, so the dependencies of a declaration's body precede it.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps TravFrame EraseProof.Machine.Iface5

/-- **An edge of `visitMutual`'s dependencies**: from a constant that does not take the axiom
branch, and to which the constant step can come (`ConstVisited`: no theorem), to a member of its block
(as registered, `remove_unsafe_rec`) or a constant of its value, of its `value!`, or of a member's
`value!`, for the declarations `declInfo?` returns. -/
def DepEdge (pc : PureCtx) (cfg : ErasureConfig) (d e : Name) : Prop :=
  ¬ AxBranch pc cfg d ∧ ConstVisited pc.decls d ∧ ∃ ci ps ps', ((Backend.declInfo? (m := PureM) cfg d).run pc).run ps =
    .ok (some ci, ps') ∧
    ((∃ n ∈ ci.all, e = remove_unsafe_rec (m := PureM) n) ∨
      (∃ v, ci.value? (allowOpaque := true) = some v ∧ nameOccurs e v = true) ∨
      nameOccurs e (ci.value! (allowOpaque := true)) = true ∨
      ∃ n ∈ ci.all, ∃ ci', (∃ ps ps', ((Backend.declInfo? (m := PureM) cfg n).run pc).run ps =
        .ok (some ci', ps')) ∧ nameOccurs e (ci'.value! (allowOpaque := true)) = true)

/-- The reflexive-transitive closure of `DepEdge`. -/
inductive Reaches (pc : PureCtx) (cfg : ErasureConfig) : Name → Name → Prop
  | refl (d : Name) : Reaches pc cfg d d
  | step {d e f : Name} : DepEdge pc cfg d e → Reaches pc cfg e f → Reaches pc cfg d f

/-- **The constants that do not reach `c` form a scope closed up to the axiom branch.** -/
theorem tClosedA_notReach {pc : PureCtx} {cfg : ErasureConfig} {c : Name} :
    TClosedA pc cfg (fun d => ¬ Reaches pc cfg d c) := by
  intro d hd
  by_cases hax : AxBranch pc cfg d
  · exact .inl hax
  by_cases hvis : ConstVisited pc.decls d
  swap
  · exact .inr (.inl hvis)
  · refine .inr (.inr fun ci ps ps' hci => ⟨fun n hn hr => hd (.step ⟨hax, hvis, ci, ps, ps', hci,
      .inl ⟨n, hn, rfl⟩⟩ hr), fun v hv e he hr => hd (.step ⟨hax, hvis, ci, ps, ps', hci,
      .inr (.inl ⟨v, hv, he⟩)⟩ hr), fun e he hr => hd (.step ⟨hax, hvis, ci, ps, ps', hci,
      .inr (.inr (.inl he))⟩ hr), fun n hn ci' hci' e he hr => hd (.step ⟨hax, hvis, ci, ps, ps', hci,
      .inr (.inr (.inr ⟨n, hn, ci', hci', he⟩))⟩ hr)⟩)

/-- **A closed scope for a value, from the acyclicity through `c`**: if no
constant of `NatIntX` and no constant of the value reaches `c`, the constants that do not reach
`c` are a closed scope holding `NatIntX` and the value, without `c`. -/
theorem hT_of_noReach {pc : PureCtx} {cfg : ErasureConfig} {c : Name} {v : Lean.Expr}
    (hX : ∀ d, NatIntX d → ¬ Reaches pc cfg d c)
    (hv : ∀ d, nameOccurs d v = true → ¬ Reaches pc cfg d c) :
    ∃ T : Name → Prop, (∀ d, NatIntX d → T d) ∧ TClosedA pc cfg T ∧ InT T v ∧ ¬ T c :=
  ⟨fun d => ¬ Reaches pc cfg d c, hX, tClosedA_notReach, hv, fun h => h (.refl c)⟩

/-- **A constant that takes the axiom branch reaches only itself.** -/
theorem reaches_of_axBranch {pc : PureCtx} {cfg : ErasureConfig} {d f : Name}
    (hax : AxBranch pc cfg d) (h : Reaches pc cfg d f) : d = f := by
  cases h with
  | refl => rfl
  | step he _ => exact absurd hax he.1

/-- **The realised operations of `NatIntX` under the axiom branch**: a constant of `NatIntX` that
takes the axiom branch reaches `c` only if it is `c`. -/
theorem not_reaches_natIntX {pc : PureCtx} {cfg : ErasureConfig} {c : Name}
    (hc : ¬ NatIntX c) (hax : ∀ d, NatIntX d → AxBranch pc cfg d) :
    ∀ d, NatIntX d → ¬ Reaches pc cfg d c :=
  fun d hd hr => hc (reaches_of_axBranch (hax d hd) hr ▸ hd)

theorem not_natRegX_of {c : Name} (hc : ¬ NatIntX c) (hcr : c ≠ ``Nat.rec) : ¬ NatRegX c := by
  rintro (h | h | h | h | h)
  · exact hc (.inl h)
  · exact hc (.inr (.inl h))
  · exact hc (.inr (.inr (.inr (.inl h))))
  · exact hc (.inr (.inr (.inl h)))
  · exact hcr h

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`MutualSpecN` from the acyclicity through the constant**: `mutualSpecN_of_scopeT` with the
closed scope of `hT_of_noReach`, for a constant outside `NatIntX` when every constant of
`NatIntX` takes the axiom branch (`hax`; under `RealisedAxV` the realised operations do) and no
constant of the value reaches `c` (`hv`). The scope of the pre-definition runs stays a premise.
Counterpart: `erase_global_deps` (`MR E/ErasureFunction.v:1602`) with
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem mutualSpecN_of_noReach {σ : EvalEnv} (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    {Q : Lean.Expr → Prop} (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none) (hcX : ¬ NatIntX c)
    (hnat : cfg.nat = .machine)
    (hdecls : decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? decls n = some ci → ∀ iv,
      findConst decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst decls c = some (.ctorInfo cv) →
          (indexFields iv.numParams cv.type).all Option.isNone = true)
    (hax : ∀ d, NatIntX d → AxBranch ⟨decls, view⟩ cfg d)
    (hv : ∀ v, ci.value? (allowOpaque := true) = some v →
      ∀ d, nameOccurs d v = true → ¬ Reaches ⟨decls, view⟩ cfg d c)
    (hRp : ∀ p, preDef? view cfg ci = some p → ∀ S', ScopeOK view cfg decls S' →
      (∀ d, nameOccurs d p = true → d = c ∨ S' d) →
      RegScopeN E B view cfg decls (fun tc => FixBound tc c ∧ tc.config = cfg) fuel p
        (fun d => S' d ∨ NatRegX d)) :
    MutualSpecN E B view cfg decls (fuel + 1) c :=
  mutualSpecN_of_scopeT hG hdc hM hD ih hci hem hnt hcr hcs (not_natRegX_of hcX hcr) hnat hdecls hirr
    hext hnd hbool hnoidx (fun v hvv => hT_of_noReach (not_reaches_natIntX hcX hax) (hv v hvv))
    hRp

end

/-! ### The axiom branch of the realised operations -/

/-- The declaration `declInfo?` returns (the compiled pre-definition as the value of a definition
that has one). -/
def declInfoOf (view : EnvView) (cfg : ErasureConfig) (ci : ConstantInfo) : ConstantInfo :=
  match ci, preDef? view cfg ci with
  | .defnInfo dv, some pre => .defnInfo { dv with value := pre }
  | ci, _ => ci

theorem declInfo?_run {pc : PureCtx} {cfg : ErasureConfig} {d : Name} {ps : PureState} :
    ((Backend.declInfo? (m := PureM) cfg d).run pc).run ps =
      .ok ((findConst pc.decls d).map (declInfoOf pc.view cfg), ps) := rfl

theorem declInfoOf_all {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo} :
    (declInfoOf view cfg ci).all = ci.all := by
  unfold declInfoOf
  split <;> rfl

theorem declInfoOf_value_none {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo}
    (h : ci.value? (allowOpaque := true) = none) :
    (declInfoOf view cfg ci).value? (allowOpaque := true) = none := by
  unfold declInfoOf
  split
  · cases h
  · exact h

/-- **A realised operation takes the axiom branch under `RealisedAxV`**: a constant whose kername
names a realised operation (`natOpOf`) and whose declarations have a block of one member: without
value it is an axiom; with a value, `RealisedAxV` makes it `axiomatized` (`@[extern]` under
`.preferAxiom`). Counterpart: none. -/
theorem axBranch_of_realisedAxV {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {d : Name} (hax : RealisedAxV view cfg decls)
    (hop : (LcnfProof.PassB.N.natOpOf (toKername d)).isSome = true)
    (hall : ∀ ci, findConst decls d = some ci → ci.all.length = 1) :
    AxBranch ⟨decls, view⟩ cfg d := by
  intro ci ps ps' h
  rw [declInfo?_run] at h
  have h' : (findConst decls d).map (declInfoOf view cfg) = some ci := by
    injection h with h
    injection h with h
  obtain ⟨ci0, hf, rfl⟩ := Option.map_eq_some_iff.1 h'
  have hmem : ci0 ∈ decls := List.mem_of_find?_eq_some hf
  have hname : ci0.name = d := by
    have := List.find?_some hf
    simpa using this
  refine ⟨by rw [declInfoOf_all]; exact hall ci0 hf, ?_⟩
  rcases hv0 : ci0.value? (allowOpaque := true) with _ | v0
  · exact .inl (declInfoOf_value_none hv0)
  · have hx := hax ci0 hmem (by rw [hname]; exact hop) (by rw [hv0]; rfl)
    simp only [axiomatized, Bool.and_eq_true, beq_iff_eq] at hx
    refine .inr ⟨?_, ?_⟩
    · show view.isExtern d = true
      rw [← hname]
      exact hx.1.2
    · have h2 := hx.2
      cases hce : cfg.extern
      · rw [hce] at h2
        exact absurd h2 (by decide)
      · rfl

/-- **The realised operations among the built constants** (kernel): `Nat.add`, `Nat.shiftLeft`,
`Nat.sub`, `Nat.beq`, `Nat.succ` and `Nat.ble` are operations of `natOps`. -/
theorem natOpOf_natIntX :
    [``Nat.add, ``Nat.shiftLeft, ``Nat.sub, ``Nat.beq, ``Nat.succ, ``Nat.ble].all
      (fun d => (LcnfProof.PassB.N.natOpOf (toKername d)).isSome) = true := by
  decide +kernel

/-- **Every built constant takes the axiom branch** under `RealisedAxV`, when the realised
operations' declarations have blocks of one member, and `Int.neg` and the constant of
`default : Expr` take it (both are premises: `Int.neg` is no realised operation; the latter is
declared by no Lean program). -/
theorem axBranch_natIntX {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (hax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg)
    (hdum : AxBranch ⟨decls, view⟩ cfg `_inhabitedExprDummy) :
    ∀ d, NatIntX d → AxBranch ⟨decls, view⟩ cfg d := by
  have hop := natOpOf_natIntX
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hop
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hop
  intro d hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact axBranch_of_realisedAxV hax h1 (hall _ (.inl rfl) (by decide) (by decide))
  · exact axBranch_of_realisedAxV hax h2 (hall _ (.inr (.inl rfl)) (by decide) (by decide))
  · exact axBranch_of_realisedAxV hax h3 (hall _ (.inr (.inr (.inl rfl))) (by decide) (by decide))
  · exact axBranch_of_realisedAxV hax h4
      (hall _ (.inr (.inr (.inr (.inl rfl)))) (by decide) (by decide))
  · exact hint
  · exact axBranch_of_realisedAxV hax h5
      (hall _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide) (by decide))
  · exact axBranch_of_realisedAxV hax h6
      (hall _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by decide) (by decide))
  · exact hdum

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`MutualSpecN` under `RealisedAxV`**: `mutualSpecN_of_noReach` with the axiom branch of the
built constants from `RealisedAxV` (a premise of the end-to-end statement, in `SatSideFR`), the
one-member blocks of the realised operations, and the axiom branch of `Int.neg` and of the
constant of `default : Expr`. Open premises: the acyclicity `hv`, the pre-definition scope
`hRp`, `hnoidx`. Counterpart: `erase_global_deps` (`MR E/ErasureFunction.v:1602`) with
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem mutualSpecN_of_noReachV {σ : EvalEnv} (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    {Q : Lean.Expr → Prop} (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none) (hcX : ¬ NatIntX c)
    (hnat : cfg.nat = .machine)
    (hdecls : decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? decls n = some ci → ∀ iv,
      findConst decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst decls c = some (.ctorInfo cv) →
          (indexFields iv.numParams cv.type).all Option.isNone = true)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg)
    (hdum : AxBranch ⟨decls, view⟩ cfg `_inhabitedExprDummy)
    (hv : ∀ v, ci.value? (allowOpaque := true) = some v →
      ∀ d, nameOccurs d v = true → ¬ Reaches ⟨decls, view⟩ cfg d c)
    (hRp : ∀ p, preDef? view cfg ci = some p → ∀ S', ScopeOK view cfg decls S' →
      (∀ d, nameOccurs d p = true → d = c ∨ S' d) →
      RegScopeN E B view cfg decls (fun tc => FixBound tc c ∧ tc.config = cfg) fuel p
        (fun d => S' d ∨ NatRegX d)) :
    MutualSpecN E B view cfg decls (fuel + 1) c :=
  mutualSpecN_of_noReach hG hdc hM hD ih hci hem hnt hcr hcs hcX hnat hdecls hirr hext hnd hbool hnoidx
    (axBranch_natIntX hrax hall hint hdum) hv hRp

end

end EraseProof.Machine.Iface6
