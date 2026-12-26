import EraseProof.Machine.Iface6.Step

/-!
# The registration scope of the traversal at a closed scope

The fuel induction `RegIn.visitExpr_allB` instantiated at the terms whose constants lie in a set
`T` (`InT T`, the positions `nameOccurs` reads: the ones the traversal erases):

* `termClosed_inT`: `InT T` has the closure conditions `TermClosed` when `T` holds the constants
  the arms build (`NatIntX`: `Nat.add`, `Nat.shiftLeft`, `Nat.sub`, `Nat.beq`, `Nat.succ` and the
  `Int` encoding's `Int.neg`, `Nat.ble`); `nameOccurs` is invariant under opening a binder at a
  free variable (`nameOccurs_instantiate1'_fvar`).
* `TClosedA`: every constant of `T` that `declInfo?` finds either is declared as an axiom by
  `visitMutual` (`AxBranch`), or is a theorem, to which the constant step does not come, or has its
  block's members in `T` and its value and its members' values in `InT T` (the hypothesis of
  `RegIn.visitMutualB`).
* `RegIn.visitConst_TA`: the constant step from the runs of `visitExpr` below its fuel.
* `regIn_scopeTA`: every run of `visitExpr`, at every fuel, on a term of `InT T`, in a context of
  the configuration, registers only constants of `T` or of `NatRegX`.

`T` must hold `NatIntX`. In particular `Int.neg` and `Nat.ble` are in `T` because the `Int` arm of
`visitCasesOn` visits them. The `Int` arm is reached only at a view where `Int`'s constructors are
not `@[extern]`, since `collectDepsMachine` rejects an `@[extern]` constructor under
`.preferAxiom`.

Counterpart: MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps TravFrame EraseProof.Machine.Iface5

/-- The terms whose constants, at the positions the traversal erases (`nameOccurs`), lie in
`T`. -/
def InT (T : Name → Prop) (e : Lean.Expr) : Prop := ∀ d, nameOccurs d e = true → T d

/-- **Opening a binder at a free variable adds and removes no constant** (`instantiate1'`, the
pure backend's `instantiate1`). -/
theorem nameOccurs_instantiate1'_fvar (d : Name) (y : FVarId) :
    ∀ (e : Lean.Expr) (k : Nat), nameOccurs d (e.instantiate1' (.fvar y) k) = nameOccurs d e
  | .bvar i, k => by
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split
      · simp [Lean.Expr.liftLooseBVars', nameOccurs]
      · simp [nameOccurs]
  | .app f a, k => by
    simp only [Lean.Expr.instantiate1', nameOccurs, nameOccurs_instantiate1'_fvar d y f k,
      nameOccurs_instantiate1'_fvar d y a k]
  | .lam _ t b _, k => by
    simp only [Lean.Expr.instantiate1', nameOccurs, nameOccurs_instantiate1'_fvar d y b (k + 1)]
  | .forallE _ t b _, k => by simp only [Lean.Expr.instantiate1', nameOccurs]
  | .letE _ t v b _, k => by
    simp only [Lean.Expr.instantiate1', nameOccurs, nameOccurs_instantiate1'_fvar d y v k,
      nameOccurs_instantiate1'_fvar d y b (k + 1)]
  | .mdata _ b, k => by
    simp only [Lean.Expr.instantiate1', nameOccurs, nameOccurs_instantiate1'_fvar d y b k]
  | .proj _ _ b, k => by
    simp only [Lean.Expr.instantiate1', nameOccurs, nameOccurs_instantiate1'_fvar d y b k]
  | .const _ _, _ | .sort _, _ | .fvar _, _ | .mvar _, _ | .lit _, _ => rfl

/-- **The constants that the arms of `visitExpr` build** at `nat := .machine`: `Nat.add` and
`Nat.shiftLeft` (the limb split, `Nat.succ`), `Nat.sub` and `Nat.beq` (the `Nat` encoding of
`visitCasesOn`), `Int.neg`, `Nat.succ` and `Nat.ble` (its `Int` encoding), and the constant of
`default : Expr` (`_inhabitedExprDummy`), which `visitConstructor` reads as `args[0]!` of `Nat.succ`
when the array is empty (after `withAppEtaToMinArity` it is not). -/
def NatIntX (d : Name) : Prop :=
  d = ``Nat.add ∨ d = ``Nat.shiftLeft ∨ d = ``Nat.sub ∨ d = ``Nat.beq ∨ d = ``Int.neg ∨
    d = ``Nat.succ ∨ d = ``Nat.ble ∨ d = `_inhabitedExprDummy

/-- **`InT T` has the closure conditions of the traversal** when `T` holds the constants the arms
build. -/
theorem termClosed_inT {T : Name → Prop} (hX : ∀ d, NatIntX d → T d) : TermClosed (InT T) where
  app f a h := ⟨fun d hd => h d (by simp [nameOccurs, hd]), fun d hd => h d (by simp [nameOccurs, hd])⟩
  proj s i b h := fun d hd => h d (by simpa [nameOccurs] using hd)
  mdata m b h := fun d hd => h d (by simpa [nameOccurs] using hd)
  opn := ⟨fun x A b bi y h d hd => h d (by
      have : nameOccurs d (b.instantiate1' (.fvar y) 0) = true := hd
      rw [nameOccurs_instantiate1'_fvar] at this
      simpa [nameOccurs] using this),
    fun e y h d hd => h d (by simpa [nameOccurs] using hd)⟩
  letv x A v b nd h := fun d hd => h d (by simp [nameOccurs, hd])
  letb x A v b nd y h := fun d hd => h d (by
      have : nameOccurs d (b.instantiate1' (.fvar y) 0) = true := hd
      rw [nameOccurs_instantiate1'_fvar] at this
      simp [nameOccurs, this])
  fvar y := fun d hd => by simp [nameOccurs] at hd
  sort0 := fun d hd => by simp [nameOccurs, Lean.mkSort] at hd
  dflt := fun d hd => by
    have h : d = `_inhabitedExprDummy := by simpa [nameOccurs, default] using hd
    exact hX d (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
  one := fun d hd => by simp [nameOccurs] at hd
  limb n := fun d hd => by
    have h : d = ``Nat.add ∨ d = ``Nat.shiftLeft := by
      simpa [natLimbSplit, Lean.mkApp2, nameOccurs] using hd
    rcases h with h | h
    · exact hX d (.inl h)
    · exact hX d (.inr (.inl h))
  add := fun d hd => hX d (.inl (by simpa [nameOccurs] using hd))
  succ a y h := fun d hd => by
    have h' : nameOccurs d a = true ∨ d = ``Nat.sub := by
      simpa [Lean.mkAppN, nameOccurs, or_comm] using hd
    rcases h' with h' | h'
    · exact h d h'
    · exact hX d (.inr (.inr (.inl h')))
  beq y := fun d hd => by
    have h' : d = ``Nat.beq := by simpa [Lean.mkAppN, nameOccurs] using hd
    exact hX d (.inr (.inr (.inr (.inl h'))))
  int := ⟨fun d hd => hX d (.inr (.inr (.inr (.inr (.inl (by simpa [nameOccurs] using hd)))))),
    fun d hd => hX d (.inr (.inr (.inr (.inr (.inr (.inl (by simpa [nameOccurs] using hd))))))),
    fun y d hd => by
      have h' : d = ``Nat.ble := by simpa [Lean.mkAppN, nameOccurs] using hd
      exact hX d (.inr (.inr (.inr (.inr (.inr (.inr (.inl h')))))))⟩

/-- **A scope closed for the registration frame**: every constant of `T` that `declInfo?` finds
has the members of its block in `T` (their names as `visitMutual` registers them,
`remove_unsafe_rec`), and its value, its `value!` and the values of its members' declarations in
`InT T` (the hypothesis `hmem` of `RegIn.visitMutualB`). Counterpart: the closure of
the dependencies `term_global_deps` (`MR E/EAstUtils.v:406`) that `erase_global_deps`
(`MR E/ErasureFunction.v:1602`) follows. -/
def TClosed (pc : PureCtx) (cfg : ErasureConfig) (T : Name → Prop) : Prop :=
  ∀ c, T c → ∀ ci ps ps', ((Backend.declInfo? (m := PureM) cfg c).run pc).run ps =
    .ok (some ci, ps') → (∀ n ∈ ci.all, T (remove_unsafe_rec (m := PureM) n)) ∧
      (∀ v, ci.value? (allowOpaque := true) = some v → InT T v) ∧
      InT T (ci.value! (allowOpaque := true)) ∧
      ∀ n ∈ ci.all, ∀ ci', (∃ ps ps', ((Backend.declInfo? (m := PureM) cfg n).run pc).run ps =
        .ok (some ci', ps')) → InT T (ci'.value! (allowOpaque := true))

section
variable {pc : PureCtx}

/-- **The constant step at a closed scope**: `visitConst n` on a constant of `T` registers only
constants of `S ⊇ T` when the runs of `visitExpr` below `n` on terms of `InT T` do (the run of
`visitMutual` two fuels below, `RegIn.visitMutualB`). Counterpart: the `tConst` case of
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitConst_T {cfg : ErasureConfig} {T S : Name → Prop} (hT : TClosed pc cfg T)
    (hS : ∀ c, T c → S c) {n : Nat}
    (ih : ∀ j < n, ∀ x, InT T x →
      RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) j x))
    {c : Name} {us : List Level} (hc : InT T (.const c us)) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitConst (m := PureM) n (.const c us)) := by
  have hcT : T c := hc c (by simp [nameOccurs])
  refine RegIn.visitConst fun i hi st tc ps st' ps' hC hn hv => ?_
  cases i with
  | zero => rw [Erasure.visitMutual] at hv; cases hv
  | succ i =>
    refine RegIn.visitMutualB (B := InT T) (hS c hcT) (fun ci ps ps' hci => ?_)
      (ih i (by omega)) _ _ _ _ _ _ hC hv
    obtain ⟨hm, hv', hv!, hmv⟩ := hT c hcT ci ps ps' hci
    exact ⟨fun n hn => hS _ (hm n hn), hv', hv!, hmv⟩

/-- **The registration scope at a closed scope** (the claim of the fuel induction): in a context
of a configuration with `nat := .machine`, under the premises of `RegIn.register_inductive`, with
no index field on a constructor of a recognized `casesOn` (`hnoidx`), for a set `T` that holds
the constants the arms build (`NatIntX`) and is closed (`TClosed`), every run of `visitExpr` at
every fuel on a term whose constants lie in `T` registers only constants of `T` or of `NatRegX`.
Counterpart: `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem regIn_scopeT {cfg : ErasureConfig} {σ : EvalEnv} {T : Name → Prop}
    (hX : ∀ d, NatIntX d → T d) (hT : TClosed pc cfg T) (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? pc.decls n = some ci → ∀ iv,
      findConst pc.decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst pc.decls c = some (.ctorInfo cv) →
          (indexFields iv.numParams cv.type).all Option.isNone = true) :
    ∀ n e, InT T e → RegIn pc (fun tc => tc.config = cfg) (fun d => T d ∨ NatRegX d)
      (visitExpr (m := PureM) n e) :=
  RegIn.visitExpr_allB (termClosed_inT hX) hnat hdecls hirr hext hnd hbool hnoidx
    (fun r => (RegIn.ensureNatRecMachine hdecls hirr hext
      (fun _ h => hnd _ _ h) r).mono fun _ h => .inr h)
    (fun _ ih _ _ hc _ => RegIn.visitConst_T hT (fun _ h => .inl h) ih hc)

end

/-! ### The axiom branch of `visitMutual` -/

/-- A run of the pure backend's `isExtern` returns the view's `isExtern`. -/
theorem isExtern_of_run {pc : PureCtx} {C : TravCtx → Prop} {n : Name} {b : Bool}
    (hx : ∃ st tc ps st' ps', C tc ∧
      (_root_.liftM (Backend.isExtern (m := PureM) n) : EraseT PureM Bool).runPure
        st tc pc ps = .ok ((b, st'), ps')) :
    pc.view.isExtern n = b := by
  obtain ⟨st, tc, ps, st', ps', -, h⟩ := hx
  obtain ⟨-, ps₁, ps₁', h1⟩ := EraseProof.Machine.RunsP.liftM (tc := tc) (pc := pc) ⟨ps, ps', h⟩
  cases h1
  rfl

/-- The axiom branch of `visitMutual` at a constant: `declInfo?` finds a single declaration
without value, or with a value and `@[extern]` under `.preferAxiom` (`axiomatized`). -/
def AxBranch (pc : PureCtx) (cfg : ErasureConfig) (name : Name) : Prop :=
  ∀ ci ps ps', ((Backend.declInfo? (m := PureM) cfg name).run pc).run ps = .ok (some ci, ps') →
    ci.all.length = 1 ∧ (ci.value? (allowOpaque := true) = none ∨
      (pc.view.isExtern name = true ∧ cfg.extern = .preferAxiom))

/-- **The axiom branch of `visitMutual` registers only the constant** (`addAxiom`,
`LeanToLambdaBox/Erasure.lean:1487-1495`). Counterpart: none (MetaRocq erases an axiom to an axiom
without a value, MetaRocq's `erase_constant_body`, `MR E/ErasureFunction.v:1309`). -/
theorem RegIn.visitMutual_axiom {pc : PureCtx} {S : Name → Prop} {cfg : ErasureConfig}
    {fuel : Nat} {name : Name} (hname : S name) (hax : AxBranch pc cfg name) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitMutual (m := PureM) (fuel + 1) name) := by
  rw [Erasure.visitMutual]
  refine RegIn.read_bind fun tc hC => ?_
  dsimp only
  refine RegIn.bind_run RegIn.liftM fun o ho => ?_
  refine RegIn.bind_run (RegIn.getOrFail _ _) fun ci hci => ?_
  have hci' : ∃ ps ps', ((Backend.declInfo? (m := PureM) cfg name).run pc).run ps =
      .ok (some ci, ps') := by
    obtain ⟨st, tc', ps, st', ps', -, h⟩ := ho
    obtain ⟨-, ps₁, ps₁', h1⟩ := EraseProof.Machine.RunsP.liftM (tc := tc') (pc := pc) ⟨ps, ps', h⟩
    obtain ⟨st₂, tc₂, ps₂, st₂', ps₂', -, h2⟩ := hci
    obtain ⟨-, rfl⟩ := RegisterInd.HT.getOrFail (tc := tc₂) (pc := pc) (I := fun _ => True) o _
      st₂ ps₂ ci st₂' ps₂' trivial h2
    rw [hC] at h1
    exact ⟨_, _, h1⟩
  obtain ⟨ps₀, ps₀', hd⟩ := hci'
  obtain ⟨hlen, hval⟩ := hax ci ps₀ ps₀' hd
  clear ho hci hd
  refine RegIn.bind RegIn.liftM fun _ => RegIn.bind RegIn.liftM fun _ => ?_
  have hl1 : (ci.all.length == 1) = true := by simp [hlen]
  simp only [hl1, ↓reduceIte]
  refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
  · refine RegIn.bind RegIn.liftM fun _ => ?_
    refine RegIn.bind (RegIn.of_keepsCG (KeepsCG.modify fun _ => ⟨rfl, rfl, rfl⟩)) fun _ => ?_
    refine RegIn.bind_run RegIn.liftM fun b hb => ?_
    have hb' := isExtern_of_run hb
    clear hb
    refine RegIn.read_bind fun tc' hC' => ?_
    split
    · exact RegIn.bind RegIn.liftM fun _ => RegIn.addAxiom hname
    · exfalso
      rcases hval with h | ⟨h1, -⟩ <;> simp_all
    · exact RegIn.bind RegIn.liftM fun _ => RegIn.addAxiom hname
    · exfalso
      rcases hval with h | ⟨-, h2⟩ <;> simp_all
  · refine RegIn.bind_run RegIn.liftM fun b hb => ?_
    have hb' := isExtern_of_run hb
    clear hb
    refine RegIn.read_bind fun tc' hC' => ?_
    split
    · exact RegIn.bind RegIn.liftM fun _ => RegIn.addAxiom hname
    · exfalso
      rcases hval with h | ⟨h1, -⟩ <;> simp_all
    · exact RegIn.bind RegIn.liftM fun _ => RegIn.addAxiom hname
    · exfalso
      rcases hval with h | ⟨-, h2⟩ <;> simp_all
/-- **A scope closed up to the axiom branch**: every constant of `T` either takes the axiom branch
of `visitMutual` (`AxBranch`; its value is not visited), or is a theorem, to which the constant step
does not come (`ConstVisited`; its value is not visited either), or has its block's
members in `T` and its values and its members' values in `InT T`. -/
def TClosedA (pc : PureCtx) (cfg : ErasureConfig) (T : Name → Prop) : Prop :=
  ∀ c, T c → AxBranch pc cfg c ∨ ¬ ConstVisited pc.decls c ∨
    ∀ ci ps ps', ((Backend.declInfo? (m := PureM) cfg c).run pc).run ps =
      .ok (some ci, ps') → (∀ n ∈ ci.all, T (remove_unsafe_rec (m := PureM) n)) ∧
        (∀ v, ci.value? (allowOpaque := true) = some v → InT T v) ∧
        InT T (ci.value! (allowOpaque := true)) ∧
        ∀ n ∈ ci.all, ∀ ci', (∃ ps ps', ((Backend.declInfo? (m := PureM) cfg n).run pc).run ps =
          .ok (some ci', ps')) → InT T (ci'.value! (allowOpaque := true))

theorem TClosed.toA {pc : PureCtx} {cfg : ErasureConfig} {T : Name → Prop} (h : TClosed pc cfg T) :
    TClosedA pc cfg T := fun c hc => .inr (.inr (h c hc))

/-- **The constant step at a scope closed up to the axiom branch**, at a constant that it can reach. -/
theorem RegIn.visitConst_TA {pc : PureCtx} {cfg : ErasureConfig} {T S : Name → Prop}
    (hT : TClosedA pc cfg T) (hS : ∀ c, T c → S c) {n : Nat}
    (ih : ∀ j < n, ∀ x, InT T x →
      RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) j x))
    {c : Name} {us : List Level} (hc : InT T (.const c us)) (hvis : ConstVisited pc.decls c) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitConst (m := PureM) n (.const c us)) := by
  have hcT : T c := hc c (by simp [nameOccurs])
  refine RegIn.visitConst fun i hi st tc ps st' ps' hC hn hv => ?_
  cases i with
  | zero => rw [Erasure.visitMutual] at hv; cases hv
  | succ i =>
    rcases hT c hcT with hax | hnv | hcl
    · exact RegIn.visitMutual_axiom (hS c hcT) hax _ _ _ _ _ _ hC hv
    · exact absurd hvis hnv
    · refine RegIn.visitMutualB (B := InT T) (hS c hcT) (fun ci ps ps' hci => ?_)
        (ih i (by omega)) _ _ _ _ _ _ hC hv
      obtain ⟨hm, hv', hv!, hmv⟩ := hcl ci ps ps' hci
      exact ⟨fun n hn => hS _ (hm n hn), hv', hv!, hmv⟩

/-- **The registration scope at a scope closed up to the axiom branch**: every run of
`visitExpr` on a term of `InT T`, in a context of the configuration, registers only constants of `T`
or of `NatRegX`. A constant of `T` that `visitMutual` declares as an axiom (a realised
operation under `RealisedAxV`, a declaration without value) needs no closure of its value, nor does a
theorem.
Counterpart: MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem regIn_scopeTA {pc : PureCtx} {cfg : ErasureConfig} {σ : EvalEnv} {T : Name → Prop}
    (hX : ∀ d, NatIntX d → T d) (hT : TClosedA pc cfg T) (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? pc.decls n = some ci → ∀ iv,
      findConst pc.decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst pc.decls c = some (.ctorInfo cv) →
          (indexFields iv.numParams cv.type).all Option.isNone = true) :
    ∀ n e, InT T e → RegIn pc (fun tc => tc.config = cfg) (fun d => T d ∨ NatRegX d)
      (visitExpr (m := PureM) n e) :=
  RegIn.visitExpr_allB (termClosed_inT hX) hnat hdecls hirr hext hnd hbool hnoidx
    (fun r => (RegIn.ensureNatRecMachine hdecls hirr hext
      (fun _ h => hnd _ _ h) r).mono fun _ h => .inr h)
    (fun _ ih _ _ hc hvis => RegIn.visitConst_TA hT (fun _ h => .inl h) ih hc hvis)

/-! ### `MutualSpecN` from a closed scope -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`MutualSpecN` from a closed scope that does not hold the constant**:
`mutualSpecN_of_regScope` with the registration scope of the value run given by `regIn_scopeTA`
at a set `T ⊇ NatIntX` closed up to the axiom branch that holds the value's constants and not `c` (premise `hT`), for a
constant outside `NatRegX`. The scope of the pre-definition runs (contexts binding `c` as a fix
variable) stays a premise, as in `mutualSpecN_of_regScopeAll`. Counterpart: `erase_global_deps`
(`MR E/ErasureFunction.v:1602`) with `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem mutualSpecN_of_scopeT {σ : EvalEnv} (hG : CoreEnvM E B P decls view cfg)
    (hdc : DepClosed decls)
    {Q : Lean.Expr → Prop} (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none) (hxc : ¬ NatRegX c)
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
    (hT : ∀ v, ci.value? (allowOpaque := true) = some v → ∃ T : Name → Prop,
      (∀ d, NatIntX d → T d) ∧ TClosedA ⟨decls, view⟩ cfg T ∧ InT T v ∧ ¬ T c)
    (hRp : ∀ p, preDef? view cfg ci = some p → ∀ S', ScopeOK view cfg decls S' →
      (∀ d, nameOccurs d p = true → d = c ∨ S' d) →
      RegScopeN E B view cfg decls (fun tc => FixBound tc c ∧ tc.config = cfg) fuel p
        (fun d => S' d ∨ NatRegX d)) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  have hthm : IsThm ci = false := by
    cases ci with
    | thmInfo v => exact absurd hci (hnt v)
    | _ => rfl
  refine mutualSpecN_ofT hG hM hD ih hci hem hnt hcr hcs ?_ ?_
  · intro v hv sb st₂ tc' p₀ p₂ t hc hok hnew hrun
    obtain ⟨T, hX, hTc, hvT, hcT⟩ := hT v hv
    have hR := regIn_scopeTA (pc := ⟨decls, view⟩) hX hTc hnat hdecls hirr hext hnd hbool hnoidx
      fuel v hvT
    exact stay_of_regScope (regScopeN_of_regIn hR) (fun h => h.elim hcT hxc) hc hok hnew hrun
  · intro p hp sb st₂ tc' p₀ p₂ t hfb hc hok hnew hrun
    obtain ⟨S', hS'ok, hocc, hnS'⟩ := preScopeMR hG hdc hM hci hp hcs
    exact stay_of_regScope (hRp p hp S' hS'ok hocc) (fun h => h.elim hnS' hxc) ⟨hfb, hc⟩ hok hnew
      hrun

end


end EraseProof.Machine.Iface6
