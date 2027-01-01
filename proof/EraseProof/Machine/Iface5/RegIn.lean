import EraseProof.Machine.Iface5.ScopeN

/-!
# The registration frame of the traversal's runs

`RegScopeN` (`ScopeN.lean`) is the registration scope of the runs of `visitExpr`: the constants
a run registers lie in a given set. This file gives the vocabulary for proving it at the level of
the monadic code, independent of the erasure relations:

* `RegIn pc C S x`: every run of `x` in a context satisfying `C` registers only constants of `S`;
* `RegIn.of_keepsCG` (a run that keeps the registered constants registers nothing), `RegIn.pure`,
  `RegIn.bind`, `RegIn.read_bind`, `RegIn.ite`, `RegIn.mono`, `RegIn.insert` (a step that
  registers one constant of `S`);
* `regScopeN_of_regIn`: `RegIn` of `visitExpr fuel e` at the contexts `C` gives `RegScopeN` there
  (`RegScopeN` asks it only of start states with `StateOKMX`).
* `RegIn.ensureAxiom`: `ensureAxiom n` registers only `n` (the declaration of the realiser's
  axioms, `NatRegX`); `RegIn.register_inductive`: `register_inductive` registers no constant when
  no constructor of the closure is `@[extern]` under `.preferAxiom`; `RegIn.addNatRecMachine`:
  the `Nat.rec` step registers `Nat.beq`, `Nat.sub`, `Nat.rec` only, the members of `NatRegX`;
  `RegIn.ensureNatRecMachine` (the step `visitRec` runs before a `Nat.rec` that stays a constant)
  and `RegIn.declareNatMachineDeps` (the first step of `visitTop`) register members of `NatRegX`
  only. `NewIn S s s'` is the conclusion for one run, with `NewIn.trans` for sequences of runs.
* `RegIn.get_constant_kername`, `RegIn.visitConst`: the constant step registers what the run of
  `visitMutual` from a state without the constant registers (a fix variable nothing).
* `RegIn.visitMutualB`: `visitMutual` registers the members of its block and
  what the runs of `visitExpr` on the block's values register; the glue (`RegIn.of_HT`,
  `withReader`, `liftM`, `getOrFail`, `addAxiom`, `mapM`, `forIn_list`,
  `modify_insert`, `getDeclInfo`, `mkDef`, `etaFixBody`).

* The arms of `visitExpr`: `RegIn.visitExpr_succ` (the dispatch), `RegIn.visitLambda`,
  `RegIn.visitLet`, `RegIn.visitProj`, `RegIn.visitLiteral` (`nat := .machine`),
  `RegIn.visitApp_head` (an application whose head is no constant) with `RegIn.visitAppArgs`:
  each registers what the runs on its immediate subterms register.
* `RegIn.visitConstApp` (an application whose head is a constant: `casesOn`, constructors,
  `Quot.mk`, `Quot.lift`, recursors, other constants) with `RegIn.withAppEtaToMinArity`,
  `RegIn.visitConstructor` and `RegIn.visitRec`.

* `RegScopeAllN`: the claim of the fuel induction (every run of `visitExpr` at the fuel, from a
  term whose constants lie in a closed scope `S'`, registers only constants of `S'` or `NatRegX`);
  `mutualSpecN_of_regScopeAll`: `MutualSpecN` from it, with the scope of the pre-definition runs
  as a premise; `regScopeAllN_zero`: its base case.

* `RegIn.visitAlt` (an alternative opened to its arity, for a term predicate `B` closed under the
  openings, `OpenClosed`, and under replacement) with `RegIn.lambdaOrIntroToArity`,
  `RegIn.lambdaMonocularOrIntro`, `RegIn.mkAlt`.

* `RegIn.visitCasesOn` (the `Nat`, `Int` and general branches; the do-notation's join point is
  extracted with `extract_lets` so that the branches are walked once each) with `RegIn.mkLetIn`.

* `HT_forIn_list`: a loop over a list with an invariant of the loop state and the erasure
  state (`RegisterInd.HT`), for the loops of `visitCases`.

Counterpart: MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface5

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps
  TravFrame

/-- **The registration frame of a run**: every constant that a run of `x`, in a context
satisfying `C`, registers is in `S`. Counterpart: none. -/
def RegIn (pc : PureCtx) (C : TravCtx → Prop) (S : Name → Prop) {α : Type}
    (x : EraseT PureM α) : Prop :=
  ∀ st tc ps r st' ps', C tc → x.runPure st tc pc ps = .ok ((r, st'), ps') →
    ∀ c kn, st.constants[c]? = none → st'.constants[c]? = some kn → S c

section
variable {pc : PureCtx} {C : TravCtx → Prop} {S : Name → Prop}

/-- A run that keeps the registered constants registers nothing. -/
theorem RegIn.of_keepsCG {α : Type} {x : EraseT PureM α} (h : KeepsCG pc x) : RegIn pc C S x := by
  intro st tc ps r st' ps' _ hr c kn hn hs
  rw [(h st tc ps r st' ps' hr).1, hn] at hs
  cases hs

theorem RegIn.mono {α : Type} {x : EraseT PureM α} {S' : Name → Prop} (h : RegIn pc C S x)
    (hS : ∀ c, S c → S' c) : RegIn pc C S' x :=
  fun st tc ps r st' ps' hC hr c kn hn hs => hS c (h st tc ps r st' ps' hC hr c kn hn hs)

theorem RegIn.pure {α : Type} (a : α) : RegIn pc C S (Pure.pure a : EraseT PureM α) :=
  RegIn.of_keepsCG (KeepsCG.pure a)

/-- **Sequencing**: the constants registered by `x >>= k` are those registered by `x` and by
`k a`. -/
theorem RegIn.bind {α β : Type} {x : EraseT PureM α} {k : α → EraseT PureM β}
    (hx : RegIn pc C S x) (hk : ∀ a, RegIn pc C S (k a)) : RegIn pc C S (x >>= k) := by
  intro st tc ps r st' ps' hC h c kn hn hs
  rw [runPure_bind] at h
  obtain ⟨⟨⟨a, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
  cases h₁ : st₁.constants[c]? with
  | none => exact hk a _ _ _ _ _ _ hC h2 c kn h₁ hs
  | some kn₁ => exact hx _ _ _ _ _ _ hC h1 c kn₁ hn h₁

theorem RegIn.read_bind {α : Type} {k : TravCtx → EraseT PureM α}
    (hk : ∀ tc, C tc → RegIn pc C S (k tc)) : RegIn pc C S (read >>= k) := by
  intro st tc ps r st' ps' hC h
  rw [runPure_read_bind] at h
  exact hk tc hC _ _ _ _ _ _ hC h

theorem RegIn.ite {α : Type} {c : Prop} [Decidable c] {a b : EraseT PureM α}
    (ha : c → RegIn pc C S a) (hb : ¬c → RegIn pc C S b) : RegIn pc C S (if c then a else b) := by
  split
  · exact ha ‹c›
  · exact hb ‹¬c›

/-- **A step that registers one constant of `S`**: a state update whose new registrations are
only `d`, with `S d`. -/
theorem RegIn.insert {f : ErasureState → ErasureState} {d : Name}
    (hf : ∀ s c kn, s.constants[c]? = none → (f s).constants[c]? = some kn → c = d) (hd : S d) :
    RegIn pc C S (_root_.modify f : EraseT PureM PUnit) := by
  intro st tc ps r st' ps' _ h c kn hn hs
  cases h
  rw [hf st c kn hn hs]
  exact hd

/-- `RegIn` of the runs of `visitExpr fuel e` at the contexts `C` gives the registration scope
`RegScopeN` at them. -/
theorem regScopeN_of_regIn {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {fuel : Nat}
    {e : Lean.Expr} (h : RegIn ⟨decls, view⟩ C S (visitExpr (m := PureM) fuel e)) :
    RegScopeN E B view cfg decls C fuel e S :=
  fun hC _ hrun d kn hn hs => h _ _ _ _ _ _ hC hrun d kn hn hs

/-- **`ensureAxiom n` registers only `n`** (`addAxiom` when `n` is unregistered). -/
theorem RegIn.ensureAxiom {n : Name} (hn : S n) :
    RegIn pc C S (Erasure.ensureAxiom (m := PureM) n) := by
  intro st tc ps r st' ps' _ hr c kn hc hs
  have h : EraseProof.Machine.RunsP tc pc (Erasure.ensureAxiom (m := PureM) n) st r st' :=
    ⟨ps, ps', hr⟩
  unfold Erasure.ensureAxiom at h
  obtain ⟨st0, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.get
  cases hcn : s1.constants.contains n
  · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at k1
    unfold Erasure.addAxiom at k1
    obtain ⟨st2, s2, h2, k2⟩ := k1.bind
    obtain ⟨rfl, rfl⟩ := h2.get
    simp only [hcn, Bool.false_eq_true, ↓reduceIte] at k2
    have := k2.modify
    subst this
    simp only at hs
    rw [Erasure.AssocMap.getElem?_insert] at hs
    split at hs
    · rename_i hnc
      rw [← beq_iff_eq.1 hnc]
      exact hn
    · rw [hc] at hs
      cases hs
  · simp only [hcn, ↓reduceIte] at k1
    obtain ⟨-, rfl⟩ := k1.pure
    rw [hc] at hs
    cases hs

/-- **Sequencing with the producing run**: as `RegIn.bind`, with the continuation asked only at
results that a run of `x` produces. -/
theorem RegIn.bind_run {α β : Type} {x : EraseT PureM α} {k : α → EraseT PureM β}
    (hx : RegIn pc C S x)
    (hk : ∀ a, (∃ st tc ps st' ps', C tc ∧ x.runPure st tc pc ps = .ok ((a, st'), ps')) →
      RegIn pc C S (k a)) : RegIn pc C S (x >>= k) := by
  intro st tc ps r st' ps' hC h c kn hn hs
  rw [runPure_bind] at h
  obtain ⟨⟨⟨a, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
  cases h₁ : st₁.constants[c]? with
  | none => exact hk a ⟨_, _, _, _, _, hC, h1⟩ _ _ _ _ _ _ hC h2 c kn h₁ hs
  | some kn₁ => exact hx _ _ _ _ _ _ hC h1 c kn₁ hn h₁

/-- **`register_inductive` registers no constant** when no constructor of the closure is
`@[extern]` under `.preferAxiom` (the premise `hext` of `RegisterInd.register_inductive_run`;
otherwise it emits such a constructor as an axiom, `addAxiom`). -/
theorem RegIn.register_inductive {cfg : ErasureConfig} {σ : EvalEnv} {iv : InductiveVal}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false) (hnd : iv.all.Nodup) :
    RegIn pc (fun tc => tc.config = cfg) S (register_inductive (m := PureM) iv) := by
  intro st tc ps r st' ps' hC hr c kn hn hs
  subst hC
  rcases RegisterInd.register_inductive_run (tc := tc) (pc := pc) hdecls hirr hext hnd st
      st ps r st' ps' rfl hr with ⟨-, rfl⟩ | ⟨-, s₁, bodies, hreg, -, -, rfl⟩
  · rw [hn] at hs; cases hs
  · have hc : s₁.constants = st.constants := hreg.1
    simp only at hs
    rw [hc, hn] at hs
    cases hs

/-- **The `Nat.rec` step registers `Nat.beq`, `Nat.sub` and `Nat.rec` only**
(`addNatRecMachine`, `LeanToLambdaBox/Erasure.lean:675`), under the premises of
`RegIn.register_inductive` for `Bool`. -/
theorem RegIn.addNatRecMachine {cfg : ErasureConfig} {σ : EvalEnv}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ iv : InductiveVal, findConst pc.decls ``Bool = some (.inductInfo iv) → iv.all.Nodup)
    (hb : S ``Nat.beq) (hsb : S ``Nat.sub) (hr : S ``Nat.rec) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.addNatRecMachine (m := PureM)) := by
  unfold Erasure.addNatRecMachine
  refine RegIn.bind (RegIn.ensureAxiom hb) fun _ => ?_
  refine RegIn.bind (RegIn.ensureAxiom hsb) fun _ => ?_
  refine RegIn.bind_run (x := Erasure.getConst (m := PureM) ``Bool) ?_ fun ci hci => ?_
  · intro st tc ps r st' ps' _ h c kn hn hs
    obtain ⟨rfl, -⟩ := EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩
    rw [hn] at hs
    cases hs
  · obtain ⟨st, tc, ps, st', ps', -, h⟩ := hci
    have hfc := (EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩).2
    split
    · rename_i bool
      refine RegIn.bind (RegIn.register_inductive hdecls hirr hext (hnd bool hfc)) fun r => ?_
      exact RegIn.insert (d := ``Nat.rec) (fun s c kn h1 h2 => by
        simp only at h2
        rw [Erasure.AssocMap.getElem?_insert] at h2
        split at h2
        · rename_i hcc
          exact (beq_iff_eq.1 hcc).symm
        · rw [h1] at h2
          cases h2) hr
    · intro st tc ps r st' ps' _ h
      obtain ⟨-, ps₁, ps₁', h'⟩ :=
        EraseProof.Machine.RunsP.liftM (tc := tc) (pc := pc) (s := st) (a := r) (s' := st')
          ⟨ps, ps', h⟩
      cases h'

/-- **The new registrations from `s` to `s'` lie in `S`** (the conclusion of `RegIn` for one run).
Counterpart: none. -/
def NewIn (S : Name → Prop) (s s' : ErasureState) : Prop :=
  ∀ c kn, s.constants[c]? = none → s'.constants[c]? = some kn → S c

theorem NewIn.refl {s : ErasureState} : NewIn S s s := fun _ _ hn hs => by
  rw [hn] at hs; cases hs

theorem NewIn.trans {s₁ s₂ s₃ : ErasureState} (h₁ : NewIn S s₁ s₂) (h₂ : NewIn S s₂ s₃) :
    NewIn S s₁ s₃ := by
  intro c kn hn hs
  cases h : s₂.constants[c]? with
  | none => exact h₂ c kn h hs
  | some kn₂ => exact h₁ c kn₂ hn h

theorem RegIn.newIn {α : Type} {x : EraseT PureM α} (h : RegIn pc C S x) {tc : TravCtx}
    (hC : C tc) {s : ErasureState} {a : α} {s' : ErasureState}
    (hr : EraseProof.Machine.RunsP tc pc x s a s') : NewIn S s s' := by
  obtain ⟨ps, ps', hr⟩ := hr
  exact h _ _ _ _ _ _ hC hr

/-- **`ensureNatRecMachine` registers members of `NatRegX` only** (`Nat.rec`, `Nat.beq`,
`Nat.sub`; `LeanToLambdaBox/Erasure.lean:687`), under the premises of `RegIn.register_inductive`
for `Bool`. Counterpart: none (the machine encoding of `Nat.rec`). -/
theorem RegIn.ensureNatRecMachine {cfg : ErasureConfig} {σ : EvalEnv}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ iv : InductiveVal, findConst pc.decls ``Bool = some (.inductInfo iv) → iv.all.Nodup)
    (rv : RecursorVal) :
    RegIn pc (fun tc => tc.config = cfg) NatRegX (Erasure.ensureNatRecMachine (m := PureM) rv) := by
  have hA := RegIn.addNatRecMachine (S := NatRegX) hdecls hirr hext hnd natRegX_beq_sub_rec.1
    natRegX_beq_sub_rec.2.1 natRegX_beq_sub_rec.2.2
  intro st tc ps r st' ps' hC hr
  have h : EraseProof.Machine.RunsP tc pc (Erasure.ensureNatRecMachine (m := PureM) rv) st r st' :=
    ⟨ps, ps', hr⟩
  show NewIn NatRegX st st'
  unfold Erasure.ensureNatRecMachine at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  split at k1
  · obtain ⟨s2, s3, h2, k2⟩ := k1.bind
    obtain ⟨rfl, rfl⟩ := h2.get
    split at k2
    · obtain ⟨-, rfl⟩ := k2.pure
      exact NewIn.refl
    · exact hA.newIn hC k2
  · obtain ⟨-, rfl⟩ := k1.pure
    exact NewIn.refl

/-- **`declareNatMachineDeps` registers members of `NatRegX` only** (`Nat.add`, `Nat.shiftLeft`,
`Nat.beq`, `Nat.sub`; `LeanToLambdaBox/Erasure.lean:700`), when no constructor of the
declarations is `@[extern]` under `.preferAxiom` and the inductive blocks have distinct names
(the premises of `declare_run`, at every start state). Counterpart: none. -/
theorem RegIn.declareNatMachineDeps {cfg : ErasureConfig} {σ : EvalEnv}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup) :
    RegIn pc (fun tc => tc.config = cfg) NatRegX
      (Erasure.declareNatMachineDeps (m := PureM)) := by
  have hReg : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      RegIn pc (fun tc => tc.config = cfg) NatRegX (Erasure.register_inductive (m := PureM) iv) :=
    fun n iv h => RegIn.register_inductive hdecls hirr hext (hnd n iv h)
  have hadd : NatRegX ``Nat.add := .inl rfl
  have hshl : NatRegX ``Nat.shiftLeft := .inr (.inl rfl)
  intro st tc ps r st' ps' hC hr
  have h : EraseProof.Machine.RunsP tc pc (Erasure.declareNatMachineDeps (m := PureM)) st r st' :=
    ⟨ps, ps', hr⟩
  show NewIn NatRegX st st'
  unfold Erasure.declareNatMachineDeps at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  split at k1
  · obtain ⟨ctx2, s2, h2, k2⟩ := k1.bind
    obtain ⟨rfl, rfl⟩ := h2.read
    have tail : ∀ {tc' : TravCtx} {s a s'}, tc'.config = cfg → EraseProof.Machine.RunsP tc' pc (do
        Erasure.ensureAxiom (m := PureM) ``Nat.beq
        Erasure.ensureAxiom (m := PureM) ``Nat.sub
        let .inductInfo bool ← Erasure.getConst (m := PureM) ``Bool
          | Backend.fail (m := PureM) "declareNatMachineDeps: Bool is not an inductive type"
        discard <| Erasure.register_inductive (m := PureM) bool
        if let some (.inductInfo dec) ← Backend.findConst? (m := PureM) ``Decidable then
          discard <| Erasure.register_inductive (m := PureM) dec) s a s' → NewIn NatRegX s s' := by
      intro tc' s a s' hC' k
      obtain ⟨u1, s3, h3, k3⟩ := k.bind
      have n3 := (RegIn.ensureAxiom (pc := pc) (C := fun tc => tc.config = cfg)
        natRegX_beq_sub_rec.1).newIn hC' h3
      obtain ⟨u2, s4, h4, k4⟩ := k3.bind
      have n4 := (RegIn.ensureAxiom (pc := pc) (C := fun tc => tc.config = cfg)
        natRegX_beq_sub_rec.2.1).newIn hC' h4
      obtain ⟨ci, s5, h5, k5⟩ := k4.bind
      obtain ⟨rfl, hci⟩ := h5.getConst
      split at k5
      · rename_i bool
        obtain ⟨u5, s8, h8, k8⟩ := k5.bind
        obtain ⟨r1, h8'⟩ := h8.discard
        have n8 := (hReg _ _ hci).newIn hC' h8'
        obtain ⟨d, s9, h9, k9⟩ := k8.bind
        obtain ⟨rfl, rfl⟩ := h9.findConst
        split at k9
        · rename_i dec hdec
          obtain ⟨r2, k9'⟩ := k9.discard
          exact ((n3.trans n4).trans n8).trans ((hReg _ _ hdec).newIn hC' k9')
        · obtain ⟨-, rfl⟩ := k9.pure
          exact (n3.trans n4).trans n8
      · obtain ⟨-, ps, ps', h⟩ := k5.liftM
        cases h
    split at k2
    · obtain ⟨u1, s3, h3, k3⟩ := k2.bind
      have n3 := (RegIn.ensureAxiom (pc := pc) (C := fun tc => tc.config = cfg) hadd).newIn hC h3
      obtain ⟨u2, s4, h4, k4⟩ := k3.bind
      have n4 := (RegIn.ensureAxiom (pc := pc) (C := fun tc => tc.config = cfg) hshl).newIn hC h4
      exact (n3.trans n4).trans (tail hC k4)
    · exact tail hC k2
  · obtain ⟨-, rfl⟩ := k1.pure
    exact NewIn.refl

/-- **`get_constant_kername` registers what `visitMutual` registers** from the states in which
the constant is unregistered (otherwise nothing). Counterpart: none. -/
theorem RegIn.get_constant_kername {fuel : Nat} {n : Name}
    (hM : ∀ st tc ps st' ps', C tc → st.constants[n]? = none →
      (visitMutual (m := PureM) fuel n).runPure st tc pc ps = .ok (((), st'), ps') →
      NewIn S st st') :
    RegIn pc C S (Erasure.get_constant_kername (m := PureM) (fuel + 1) n) := by
  intro st tc ps r st' ps' hC hr
  show NewIn S st st'
  rcases (get_constant_kername_ok hr).1 with ⟨-, rfl, -⟩ | ⟨hn, hv⟩
  · exact NewIn.refl
  · exact hM _ _ _ _ _ hC hn hv

/-- **The constant step registers what `visitMutual` registers** (`visitConst`,
`LeanToLambdaBox/Erasure.lean:1123`): a fix variable registers nothing, any other constant what
the run of `visitMutual` from a state without it registers. Counterpart: the `tConst` case of
MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitConst {j : Nat} {c : Name} {us : List Level}
    (hM : ∀ i, i + 2 ≤ j → ∀ st tc ps st' ps', C tc → st.constants[c]? = none →
      (visitMutual (m := PureM) i c).runPure st tc pc ps = .ok (((), st'), ps') →
      NewIn S st st') :
    RegIn pc C S (Erasure.visitConst (m := PureM) j (.const c us)) := by
  intro st tc ps r st' ps' hC hrun
  show NewIn S st st'
  cases j with
  | zero => rw [Erasure.visitConst] at hrun; cases hrun
  | succ i =>
  rw [Erasure.visitConst] at hrun
  rw [runPure_read_bind] at hrun
  cases hfx : (tc.fixvars.bind fun m => m[c]?) with
  | some id =>
    rw [hfx] at hrun
    dsimp only at hrun
    cases hrun
    exact NewIn.refl
  | none =>
  rw [hfx] at hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨kn, st₁⟩, ps₁⟩, hk, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  cases i with
  | zero => rw [Erasure.get_constant_kername] at hk; cases hk
  | succ i =>
  exact RegIn.get_constant_kername (fun st tc ps st' ps' hC hn hv =>
    hM i (by omega) _ _ _ _ _ hC hn hv) _ _ _ _ _ _ hC hk

/-! ### The frame of the monadic glue of `visitMutual` -/

/-- **`RegIn` as a triple**: the runs of `x` from a state whose new registrations since `s₀` lie
in `S` end in such a state (`RegisterInd.HT` with the invariant `NewIn S s₀`). -/
theorem RegIn.toHT {α : Type} {x : EraseT PureM α} (h : RegIn pc C S x) {tc : TravCtx}
    (hC : C tc) (s₀ : ErasureState) :
    RegisterInd.HT tc pc (NewIn S s₀) x (fun _ s => NewIn S s₀ s) :=
  fun _ _ _ _ _ hI hr => hI.trans (h _ _ _ _ _ _ hC hr)

theorem RegIn.of_HT {α : Type} {x : EraseT PureM α}
    (h : ∀ tc, C tc → ∀ s₀, RegisterInd.HT tc pc (NewIn S s₀) x (fun _ s => NewIn S s₀ s)) :
    RegIn pc C S x :=
  fun st tc ps _ _ ps' hC hr => h tc hC st st ps _ _ ps' NewIn.refl hr

theorem RegIn.withReader {C' : TravCtx → Prop} {α : Type} {f : TravCtx → TravCtx}
    {x : EraseT PureM α} (hf : ∀ tc, C tc → C' (f tc)) (hx : RegIn pc C' S x) :
    RegIn pc C S (withReader f x) := by
  intro st tc ps r st' ps' hC h
  rw [runPure_withReader] at h
  exact hx _ _ _ _ _ _ (hf tc hC) h

theorem RegIn.liftM {α : Type} {x : PureM α} : RegIn pc C S (_root_.liftM x : EraseT PureM α) := by
  intro st tc ps r st' ps' _ h
  obtain ⟨rfl, -⟩ := EraseProof.Machine.RunsP.liftM (tc := tc) (pc := pc) ⟨ps, ps', h⟩
  exact NewIn.refl

theorem RegIn.getOrFail {γ : Type} [Inhabited γ] (o : Option γ) (msg : String) :
    RegIn pc C S (getOrFail (m := PureM) o msg) := by
  intro st tc ps r st' ps' _ h
  obtain ⟨rfl, -⟩ := RegisterInd.HT.getOrFail (tc := tc) (pc := pc) (I := (· = st)) o msg st ps r
    st' ps' rfl h
  exact NewIn.refl

/-- **`addAxiom n` registers only `n`.** -/
theorem RegIn.addAxiom {n : Name} (hn : S n) : RegIn pc C S (Erasure.addAxiom (m := PureM) n) := by
  intro st tc ps r st' ps' _ hr
  have h : EraseProof.Machine.RunsP tc pc (Erasure.addAxiom (m := PureM) n) st r st' :=
    ⟨ps, ps', hr⟩
  show NewIn S st st'
  unfold Erasure.addAxiom at h
  obtain ⟨st2, s2, h2, k2⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h2.get
  cases hcn : s2.constants.contains n
  · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at k2
    have := k2.modify
    subst this
    intro c kn hc hs
    simp only at hs
    rw [Erasure.AssocMap.getElem?_insert] at hs
    split at hs
    · rename_i hnc
      rw [← beq_iff_eq.1 hnc]
      exact hn
    · rw [hc] at hs
      cases hs
  · simp only [hcn, ↓reduceIte] at k2
    obtain ⟨u, s3, h3, -⟩ := k2.bind
    obtain ⟨-, ps₁, ps₁', h'⟩ := h3.liftM
    cases h'

/-- **`List.mapM` registers what its steps register.** -/
theorem RegIn.mapM {α β : Type} {f : α → EraseT PureM β} {L : List α}
    (hf : ∀ a ∈ L, RegIn pc C S (f a)) : RegIn pc C S (L.mapM f) := by
  refine RegIn.of_HT fun tc hC s₀ => ?_
  have := RegisterInd.HT.mapM (tc := tc) (pc := pc) (f := f) (P := fun _ _ => True)
    (I := fun _ => NewIn S s₀) (L := L) (fun pre a rest h => by
      have ha : a ∈ L := by rw [← h]; simp
      intro st ps b st' ps' hI hr
      exact ⟨hI.trans (hf a ha _ _ _ _ _ _ hC hr), trivial⟩) L List.nil rfl
  intro st ps bs st' ps' hI hr
  exact (this st ps bs st' ps' hI hr).1

/-- **A loop over a list (`forIn`) registers what its steps register.** -/
theorem RegIn.forIn_list {α β : Type} {L : List α} {f : α → β → EraseT PureM (ForInStep β)}
    (hf : ∀ a ∈ L, ∀ b, RegIn pc C S (f a b)) (b : β) : RegIn pc C S (forIn L b f) := by
  induction L generalizing b with
  | nil => exact RegIn.pure b
  | cons a L ih =>
    rw [List.forIn_cons]
    refine RegIn.bind (hf a (by simp) b) fun r => ?_
    cases r with
    | done b' => exact RegIn.pure _
    | yield b' => exact ih (fun a' ha' => hf a' (by simp [ha'])) b'

/-- **A state update that registers one constant `d` of `S`** (and changes the other fields
arbitrarily). -/
theorem RegIn.modify_insert {d : Name} {kn : Kername} {f : ErasureState → ErasureState}
    (hd : S d) (hf : ∀ s, (f s).constants = s.constants.insert d kn) :
    RegIn pc C S (_root_.modify f : EraseT PureM PUnit) :=
  RegIn.insert (fun s c kn' h1 h2 => by
    rw [hf s, Erasure.AssocMap.getElem?_insert] at h2
    split at h2
    · rename_i hcc
      exact (beq_iff_eq.1 hcc).symm
    · rw [h1] at h2
      cases h2) hd

/-- `getDeclInfo` registers nothing. -/
theorem RegIn.getDeclInfo {n : Name} : RegIn pc C S (Erasure.getDeclInfo (m := PureM) n) := by
  unfold Erasure.getDeclInfo
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | split

/-- `mkDef` registers nothing. -/
theorem RegIn.mkDef {n : Name} {fx : List Name} {b : LBTerm} :
    RegIn pc C S (Erasure.mkDef (m := PureM) n fx b) := by
  unfold Erasure.mkDef
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.forIn_list (fun _ _ _ => ?_) _

/-- `etaFixBody` registers nothing. -/
theorem RegIn.etaFixBody {n : Name} {ty e : Lean.Expr} {t : LBTerm} :
    RegIn pc C S (Erasure.etaFixBody (m := PureM) n ty e t) := by
  unfold Erasure.etaFixBody
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)

-- `visitMutual`'s body is a long chain of binds, matches and join points; the combinator loop
-- below walks it step by step and needs more than the default heartbeats.
set_option maxHeartbeats 2000000 in
/-- **`visitMutual` registers the members of its block and what the runs of `visitExpr` on their
values register** (`LeanToLambdaBox/Erasure.lean:1468`): the axiom branch `name` (`addAxiom`), the
value branch `name`, the fixpoint branch the members' names (`remove_unsafe_rec`). Here every run
of `visitExpr` at the fuel is asked to stay in `S`. Counterpart: `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitMutual {cfg : ErasureConfig} {fuel : Nat} {name : Name}
    (hname : S name)
    (hmem : ∀ ci ps ps', ((Backend.declInfo? (m := PureM) cfg name).run pc).run ps =
      .ok (some ci, ps') → ∀ n ∈ ci.all, S (remove_unsafe_rec (m := PureM) n))
    (hV : ∀ x, RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) fuel x)) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitMutual (m := PureM) (fuel + 1) name) := by
  rw [Erasure.visitMutual]
  refine RegIn.read_bind fun tc hC => ?_
  dsimp only
  refine RegIn.bind_run RegIn.liftM fun o ho => ?_
  refine RegIn.bind_run (RegIn.getOrFail _ _) fun ci hci => ?_
  have hm : ∀ n ∈ ci.all, S (remove_unsafe_rec (m := PureM) n) := by
    obtain ⟨st, tc', ps, st', ps', -, h⟩ := ho
    obtain ⟨-, ps₁, ps₁', h1⟩ := EraseProof.Machine.RunsP.liftM (tc := tc') (pc := pc) ⟨ps, ps', h⟩
    obtain ⟨st₂, tc₂, ps₂, st₂', ps₂', -, h2⟩ := hci
    obtain ⟨-, rfl⟩ := RegisterInd.HT.getOrFail (tc := tc₂) (pc := pc) (I := fun _ => True) o _
      st₂ ps₂ ci st₂' ps₂' trivial h2
    rw [hC] at h1
    exact hmem ci _ _ h1
  have hfix : ∀ a ∈ (ci.all.map (remove_unsafe_rec (m := PureM))).zipIdx, S a.1 := by
    intro a ha
    obtain ⟨n, hn, he⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx ha)
    rw [← he]
    exact hm n hn
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | exact RegIn.getOrFail _ _
    | exact RegIn.getDeclInfo
    | exact RegIn.mkDef
    | exact RegIn.etaFixBody
    | exact RegIn.addAxiom hname
    | exact RegIn.modify_insert hname (fun _ => rfl)
    | exact RegIn.modify_insert (hfix _ (by assumption)) (fun _ => rfl)
    | exact hV _
    | exact RegIn.of_keepsCG KeepsCG.get
    | exact RegIn.of_keepsCG (KeepsCG.modify fun _ => ⟨rfl, rfl, rfl⟩)
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
    | refine RegIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
    | refine RegIn.mapM fun _ _ => ?_
    | refine RegIn.forIn_list (fun _ _ _ => ?_) _
    | split

/-- A run of `getDeclInfo n` returns what `Backend.declInfo?` returns at the context's
configuration. -/
theorem getDeclInfo_declInfo {n : Name} {st : ErasureState} {tc : TravCtx} {ps : PureState}
    {ci : ConstantInfo} {st' : ErasureState} {ps' : PureState}
    (h : (Erasure.getDeclInfo (m := PureM) n).runPure st tc pc ps = .ok ((ci, st'), ps')) :
    ∃ ps₁ ps₁', ((Backend.declInfo? (m := PureM) tc.config n).run pc).run ps₁ =
      .ok (some ci, ps₁') := by
  have h' : EraseProof.Machine.RunsP tc pc (Erasure.getDeclInfo (m := PureM) n) st ci st' :=
    ⟨ps, ps', h⟩
  unfold Erasure.getDeclInfo at h'
  obtain ⟨r, s1, h1, k1⟩ := h'.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  obtain ⟨o, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, ps₁, ps₁', h3⟩ := h2.liftM
  split at k2
  · obtain ⟨rfl, -⟩ := k2.pure
    exact ⟨_, _, h3⟩
  · obtain ⟨-, ps₂, ps₂', h4⟩ := k2.liftM
    cases h4

-- Every bind keeps its run (`RegIn.bind_run`), so that the bodies
-- can be traced to the block's values; the larger contexts need more heartbeats.
set_option maxHeartbeats 4000000 in
/-- **`visitMutual` registers the members of its block and what the runs on the block's values
register**. The hypothesis on the runs of `visitExpr` is asked of the terms in `B`, and `B` holds
the value of the declaration that `Backend.declInfo?` returns for `name` (the value branch) and the
values of the declarations it returns for the members of the block (the fixpoint branch;
`ci.value!`). The scope induction takes for `B` the set of terms whose constants lie in a closed
scope. Counterpart: MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitMutualB {cfg : ErasureConfig} {fuel : Nat} {name : Name}
    {B : Lean.Expr → Prop} (hname : S name)
    (hmem : ∀ ci ps ps', ((Backend.declInfo? (m := PureM) cfg name).run pc).run ps =
      .ok (some ci, ps') → (∀ n ∈ ci.all, S (remove_unsafe_rec (m := PureM) n)) ∧
        (∀ v, ci.value? (allowOpaque := true) = some v → B v) ∧ B (ci.value! (allowOpaque := true)) ∧
        ∀ n ∈ ci.all, ∀ ci', (∃ ps ps', ((Backend.declInfo? (m := PureM) cfg n).run pc).run ps =
          .ok (some ci', ps')) → B (ci'.value! (allowOpaque := true)))
    (hV : ∀ x, B x → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) fuel x)) :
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
  obtain ⟨hm, hBv, hB!, hBm⟩ := hmem ci _ _ hci'.choose_spec.choose_spec
  have hfix : ∀ a ∈ (ci.all.map (remove_unsafe_rec (m := PureM))).zipIdx, S a.1 := by
    intro a ha
    obtain ⟨n, hn, he⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx ha)
    rw [← he]
    exact hm n hn
  clear ho hci hci'
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | exact RegIn.getOrFail _ _
    | exact RegIn.getDeclInfo
    | exact RegIn.mkDef
    | exact RegIn.etaFixBody
    | exact RegIn.addAxiom hname
    | exact RegIn.modify_insert hname (fun _ => rfl)
    | exact RegIn.modify_insert (hfix _ (by assumption)) (fun _ => rfl)
    | exact RegIn.of_keepsCG KeepsCG.get
    | exact RegIn.of_keepsCG (KeepsCG.modify fun _ => ⟨rfl, rfl, rfl⟩)
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind_run ?_ fun _ _ => ?_
    | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
    | refine RegIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
    | refine RegIn.mapM fun _ _ => ?_
    | refine RegIn.forIn_list (fun _ _ _ => ?_) _
    | split
  all_goals
    obtain ⟨_, _, _, _, _, _, hpr⟩ := ‹∃ st tc ps st' ps', _ ∧
      EraseT.runPure (_root_.liftM (Backend.prepare _ _)) st tc pc ps = _›
    obtain ⟨-, _, _, hpr'⟩ := EraseProof.Machine.RunsP.liftM ⟨_, _, hpr⟩
    cases hpr'
    refine hV _ ?_
    first
      | (obtain ⟨_, _, _, _, _, _, hp⟩ := ‹∃ st tc ps st' ps', _ ∧
           (Pure.pure ci : EraseT PureM ConstantInfo).runPure st tc pc ps = _›
         cases hp
         exact hB!)
      | (obtain ⟨_, _, _, _, _, hcd, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
           (Erasure.getDeclInfo (m := PureM) _).runPure st tc pc ps = _›
         have hd := getDeclInfo_declInfo hg
         rw [hcd] at hd
         exact hBm _ ‹_ ∈ ci.all› _ hd)
      | (obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
           (Erasure.getOrFail (m := PureM) (ci.value? true) _).runPure st tc pc ps = _›
         obtain ⟨-, hv⟩ := RegisterInd.HT.getOrFail (I := fun _ => True) _ _ _ _ _ _ _ trivial hg
         exact hBv _ hv)

/-! ### The arms of `visitExpr` -/

/-- `fvar_to_name` registers nothing. -/
theorem RegIn.fvar_to_name {x : FVarId} : RegIn pc C S (Erasure.fvar_to_name (m := PureM) x) := by
  unfold Erasure.fvar_to_name
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.getOrFail _ _
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_

/-- **The λ step registers what the run on the opened body registers** (`visitLambda`,
`LeanToLambdaBox/Erasure.lean:1080`). Counterpart: the `tLambda` case of
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitLambda {cfg : ErasureConfig} {fuel : Nat} {x : Name} {A b : Lean.Expr}
    {bi : BinderInfo}
    (hV : ∀ y : FVarId, RegIn pc (fun tc => tc.config = cfg) S
      (visitExpr (m := PureM) fuel (Backend.instantiate1 (m := PureM) b (.fvar y)))) :
    RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitLambda (m := PureM) (fuel + 1) (.lam x A b bi)) := by
  rw [Erasure.visitLambda]
  unfold Erasure.lambdaMonocular Erasure.withLocalDecl Erasure.mkLambda
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | exact hV _
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
    | exact RegIn.fvar_to_name

/-- **The let step registers what the runs on the value and the opened body register**
(`visitLet`, `LeanToLambdaBox/Erasure.lean:1085`). Counterpart: the `tLetIn` case of
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitLet {cfg : ErasureConfig} {fuel : Nat} {x : Name} {A v b : Lean.Expr}
    {nd : Bool} (hv : RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) fuel v))
    (hV : ∀ y : FVarId, RegIn pc (fun tc => tc.config = cfg) S
      (visitExpr (m := PureM) fuel (Backend.instantiate1 (m := PureM) b (.fvar y)))) :
    RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitLet (m := PureM) (fuel + 1) (.letE x A v b nd)) := by
  rw [Erasure.visitLet]
  unfold Erasure.letMonocular Erasure.withLocalDef Erasure.mkLetIn
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | exact hV _
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
    | exact hv
    | exact RegIn.fvar_to_name

/-- **The projection step registers what the run on the structure registers** (`visitProj`,
`LeanToLambdaBox/Erasure.lean:1095`; `register_inductive` registers no constant under the
premises of `RegIn.register_inductive`). Counterpart: the `tProj` case of
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitProj {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat} {s : Name} {i : Nat}
    {e : Lean.Expr} (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hV : RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) fuel e)) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitProj (m := PureM) (fuel + 1) s i e) := by
  rw [Erasure.visitProj]
  refine RegIn.bind_run ?_ fun ci hci => ?_
  · intro st tc ps r st' ps' _ h
    obtain ⟨rfl, -⟩ := EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩
    exact NewIn.refl
  · obtain ⟨st, tc, ps, st', ps', -, h⟩ := hci
    have hfc := (EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩).2
    split
    · rename_i iv
      refine RegIn.bind (RegIn.register_inductive hdecls hirr hext (hnd _ _ hfc)) fun _ => ?_
      dsimp only
      repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegIn.getOrFail _ _
        | exact hV
        | refine RegIn.bind ?_ fun _ => ?_
    · exact RegIn.liftM

/-- **The literal step at `nat := .machine` registers what the run on the limb split registers**
(`visitLiteral`, `LeanToLambdaBox/Erasure.lean:1051`). Counterpart: none (the `.machine`
encoding of literals is specific to `.machine`). -/
theorem RegIn.visitLiteral {cfg : ErasureConfig} (hnat : cfg.nat = .machine) {fuel : Nat}
    {l : Literal}
    (hV : ∀ n, RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) fuel (natLimbSplit n))) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitLiteral (m := PureM) (fuel + 1) l) := by
  rw [Erasure.visitLiteral]
  refine RegIn.read_bind fun tc hC => ?_
  rw [hC, hnat]
  cases l with
  | natVal n =>
    dsimp only
    split
    · exact RegIn.pure _
    · exact hV n
  | strVal _ => exact RegIn.pure _

/-- **A left fold over a list registers what its steps register.** -/
theorem RegIn.foldlM_list {α β : Type} {f : β → α → EraseT PureM β} {L : List α}
    (hf : ∀ a ∈ L, ∀ b, RegIn pc C S (f b a)) (b : β) : RegIn pc C S (L.foldlM f b) := by
  induction L generalizing b with
  | nil => exact RegIn.pure b
  | cons a L ih =>
    rw [List.foldlM_cons]
    exact RegIn.bind (hf a (by simp) b) fun b' => ih (fun a' ha' => hf a' (by simp [ha'])) b'

/-- **The arguments of an application register what their runs register** (`visitAppArgs`,
`LeanToLambdaBox/Erasure.lean:1255`). -/
theorem RegIn.visitAppArgs {fuel : Nat} {f : LBTerm} {args : Array Lean.Expr}
    (hV : ∀ a ∈ args, RegIn pc C S (visitExpr (m := PureM) fuel a)) :
    RegIn pc C S (Erasure.visitAppArgs (m := PureM) (fuel + 1) f args) := by
  rw [Erasure.visitAppArgs, ← Array.foldlM_toList]
  refine RegIn.foldlM_list (fun a ha b => ?_) f
  exact RegIn.bind (hV a (Array.mem_toList_iff.1 ha)) fun _ => RegIn.pure _

/-- **An application whose head is no constant registers what the runs on the head and the
arguments register** (`visitApp`, `LeanToLambdaBox/Erasure.lean:1111`, second branch); the
arguments are those of the spine (`FrameM.withApp_args`). Counterpart: the `tApp` case of
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitApp_head {fuel : Nat} {e : Lean.Expr} {Q : Lean.Expr → Prop}
    (hnc : ∀ c us, e.getAppFn ≠ .const c us) (hQ0 : Q (mkSort .zero)) (hsp : FrameM.SpineArgs Q e)
    (hf : RegIn pc C S (visitExpr (m := PureM) (fuel + 1) e.getAppFn))
    (ha : ∀ a, Q a → RegIn pc C S (visitExpr (m := PureM) fuel a)) :
    RegIn pc C S (Erasure.visitApp (m := PureM) (fuel + 2) e) := by
  rw [Erasure.visitApp]
  split
  · rename_i c us h
    exact absurd h (hnc c us)
  · rw [FrameM.withApp_eq]
    refine RegIn.bind hf fun t => ?_
    exact RegIn.visitAppArgs (fun a ha' => ha a (FrameM.withApp_args hQ0 hsp a ha'))

/-- **The dispatch of `visitExpr`** (`LeanToLambdaBox/Erasure.lean:1035`): a run registers what
the run of the arm for the term's constructor registers (an erasable term, a free variable and
the failing arms nothing). -/
theorem RegIn.visitExpr_succ {fuel : Nat} {e : Lean.Expr}
    (happ : ∀ f a, e = .app f a → RegIn pc C S (Erasure.visitApp (m := PureM) fuel e))
    (hconst : ∀ c us, e = .const c us → RegIn pc C S (Erasure.visitApp (m := PureM) fuel e))
    (hproj : ∀ s i b, e = .proj s i b → RegIn pc C S (Erasure.visitProj (m := PureM) fuel s i b))
    (hmd : ∀ d b, e = .mdata d b → RegIn pc C S (visitExpr (m := PureM) fuel b))
    (hlam : ∀ x A b bi, e = .lam x A b bi → RegIn pc C S (Erasure.visitLambda (m := PureM) fuel e))
    (hlet : ∀ x A v b nd, e = .letE x A v b nd → RegIn pc C S (Erasure.visitLet (m := PureM) fuel e))
    (hlit : ∀ l, e = .lit l → RegIn pc C S (Erasure.visitLiteral (m := PureM) fuel l)) :
    RegIn pc C S (visitExpr (m := PureM) (fuel + 1) e) := by
  rw [Erasure.visitExpr.eq_def]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
  cases e with
  | app f a => exact happ f a rfl
  | const c us => exact hconst c us rfl
  | proj s i b => exact hproj s i b rfl
  | mdata d b => exact hmd d b rfl
  | lam x A b bi => exact hlam x A b bi rfl
  | letE x A v b nd => exact hlet x A v b nd rfl
  | lit l => exact hlit l rfl
  | fvar _ => exact RegIn.pure _
  | forallE _ _ _ _ => exact RegIn.liftM
  | mvar _ => exact RegIn.liftM
  | bvar _ => exact RegIn.liftM
  | sort _ => exact RegIn.liftM

/-- `forallMonocular` registers what its continuation registers. -/
theorem RegIn.forallMonocular {cfg : ErasureConfig} {α : Type} {t : Lean.Expr}
    {k : FVarId → Lean.Expr → EraseT PureM α}
    (hk : ∀ y b, RegIn pc (fun tc => tc.config = cfg) S (k y b)) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.forallMonocular (m := PureM) t k) := by
  unfold Erasure.forallMonocular Erasure.withLocalDecl
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | exact hk _ _
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
    | refine RegIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
    | split

theorem RegIn.withAppEtaToMinArity_go {cfg : ErasureConfig} {arity : Nat} {f : Lean.Expr}
    {k : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm} {P : Array Lean.Expr → Prop}
    (hP : ∀ args y, P args → P (args.push (.fvar y)))
    (hk : ∀ args, P args → RegIn pc (fun tc => tc.config = cfg) S (k f args)) :
    ∀ (fuel : Nat) (T : Lean.Expr) (args : Array Lean.Expr), P args →
      RegIn pc (fun tc => tc.config = cfg) S
        (Erasure.withAppEtaToMinArity.go (m := PureM) arity k fuel T f args)
  | 0, _, _, _ => by rw [Erasure.withAppEtaToMinArity.go]; exact RegIn.liftM
  | fuel + 1, T, args, h => by
    rw [Erasure.withAppEtaToMinArity.go]
    refine RegIn.ite (fun _ => hk args h) fun _ => RegIn.forallMonocular fun y b => ?_
    refine RegIn.bind (RegIn.withAppEtaToMinArity_go hP hk fuel b _ (hP args y h)) fun _ => ?_
    unfold Erasure.mkLambda
    exact RegIn.bind RegIn.fvar_to_name fun _ => RegIn.pure _

/-- **`withAppEtaToMinArity` registers what its continuation registers** at the term's head and
arguments: those of the spine (`FrameM.withApp_args`) and the fresh variables of the
η-expansion. -/
theorem RegIn.withAppEtaToMinArity {cfg : ErasureConfig} {fuel arity : Nat} {e : Lean.Expr}
    {k : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm} {Q : Lean.Expr → Prop}
    (hQ0 : Q (mkSort .zero)) (hQv : ∀ y, Q (.fvar y)) (hsp : FrameM.SpineArgs Q e)
    (hk : ∀ args, (∀ a ∈ args, Q a) →
      RegIn pc (fun tc => tc.config = cfg) S (k e.getAppFn args)) :
    RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.withAppEtaToMinArity (m := PureM) fuel e arity k) := by
  rw [Erasure.withAppEtaToMinArity]
  repeat' with_reducible_and_instances first
    | exact RegIn.liftM
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
  rw [FrameM.withApp_eq]
  refine RegIn.withAppEtaToMinArity_go (P := fun args => ∀ a ∈ args, Q a) ?_ hk fuel _ _
    (FrameM.withApp_args hQ0 hsp)
  intro args y h a ha
  rcases Array.mem_push.1 ha with ha | rfl
  · exact h a ha
  · exact hQv y

/-- **The dispatch of an application whose head is a constant** (`visitConstApp`,
`LeanToLambdaBox/Erasure.lean:1142`): a run registers what the runs of `visitCases`,
`visitConstructor`, `visitRec`, the constant step and the runs on the spine's arguments (and the
fresh variables of the η-expansion) register. Counterpart: the `tApp`, `tCase`, `tConstruct`
cases of `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitConstApp {cfg : ErasureConfig} {k : Nat} {e : Lean.Expr}
    {Q : Lean.Expr → Prop} {c : Name} {us : List Level} (hhead : e.getAppFn = .const c us)
    (hQ0 : Q (mkSort .zero)) (hQv : ∀ y, Q (.fvar y)) (hsp : FrameM.SpineArgs Q e)
    (hcases : ∀ ci args, (∀ a ∈ args, Q a) →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitCases (m := PureM) (k + 1) ci args))
    (hctor : ∀ args, (∀ a ∈ args, Q a) →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitConstructor (m := PureM) (k + 1) c args))
    (hrec : ∀ r, RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitRec (m := PureM) (k + 1) r e))
    (hconst : RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitConst (m := PureM) (k + 1) (.const c us)))
    (hV1 : ∀ a, Q a → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) (k + 1) a))
    (hV0 : ∀ a, Q a → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) k a)) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitConstApp (m := PureM) (k + 2) e) := by
  rw [Erasure.visitConstApp, FrameM.withApp_eq, hhead]
  have hargs := FrameM.withApp_args hQ0 hsp
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.liftM
    | exact hrec _
    | exact hcases _ _ ‹_›
    | exact hctor _ ‹_›
    | exact hconst
    | exact RegIn.visitAppArgs fun a ha' => hV0 a (hargs a ha')
    | exact RegIn.visitAppArgs fun a ha' => hV0 a (ha a (FrameM.mem_extract' ha'))
    | refine RegIn.withAppEtaToMinArity (k := fun _ args => _) hQ0 hQv hsp fun args ha => ?_
    | refine RegIn.bind_run (RegIn.getOrFail _ _) fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | split
  all_goals
    refine hV1 _ ?_
    obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
      (Erasure.getOrFail (m := PureM) (α := Lean.Expr) _ _).runPure st tc pc ps = _›
    obtain ⟨-, hs⟩ := RegisterInd.HT.getOrFail (I := fun _ => True) _ _ _ _ _ _ _ trivial hg
    exact ha _ (Array.mem_of_getElem? hs)

/-- `getConst` registers nothing. -/
theorem RegIn.getConst {n : Name} : RegIn pc C S (Erasure.getConst (m := PureM) n) := by
  intro st tc ps r st' ps' _ h
  obtain ⟨rfl, -⟩ := EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩
  exact NewIn.refl

/-- `panic` registers nothing. -/
theorem RegIn.panic {msg : String} : RegIn pc C S (_root_.panic msg : EraseT PureM PUnit) := by
  intro st tc ps r st' ps' _ h
  unfold _root_.panic _root_.panicCore at h
  cases h
  exact NewIn.refl

/-- **A constructor application registers what the runs on its arguments register**
(`visitConstructor`, `LeanToLambdaBox/Erasure.lean:1221`), with the constant step of `Nat.add`
(`Nat.succ` at `nat := .machine`) and the literal `0` (`Nat.zero`); `register_inductive`
registers no constant under the premises of `RegIn.register_inductive`. Counterpart: the
`tConstruct` case of `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitConstructor {cfg : ErasureConfig} {σ : EvalEnv} {k : Nat} {c : Name}
    {args : Array Lean.Expr} {Q : Lean.Expr → Prop}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hargs : ∀ a ∈ args, Q a) (hQd : Q default) (hQ1 : Q (.lit (.natVal 1)))
    (hadd : RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitConst (m := PureM) (k + 1) (.const ``Nat.add List.nil)))
    (hlit : RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitLiteral (m := PureM) (k + 1) (.natVal 0)))
    (hV : ∀ a, Q a → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) k a)) :
    RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitConstructor (m := PureM) (k + 2) c args) := by
  have h0 : Q args[0]! := by
    by_cases hs : 0 < args.size
    · rw [getElem!_pos args 0 hs]
      exact hargs _ (Array.getElem_mem hs)
    · rw [getElem!_neg args 0 hs]
      exact hQd
  rw [Erasure.visitConstructor]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.panic
    | exact RegIn.visitAppArgs fun a ha => hV a (by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact h0
        · exact hQ1)
    | exact RegIn.visitAppArgs fun a ha => hV a (by
        simp only [Array.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · exact hargs a (FrameM.mem_extract' ha)
        · exact hargs a (FrameM.mem_extract' (FrameM.mem_filter ha))
        · exact hargs a (FrameM.mem_extract' ha))
    | exact RegIn.liftM
    | exact RegIn.getOrFail _ _
    | exact hadd
    | exact hlit
    | exact RegIn.visitAppArgs fun a ha => hV a (hargs a ha)
    | refine RegIn.bind_run RegIn.getConst fun _ _ => ?_
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
    | split
  obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
    (Erasure.getConst (m := PureM) _).runPure st tc pc ps =
      Except.ok ((ConstantInfo.inductInfo _, st'), ps')›
  exact RegIn.register_inductive hdecls hirr hext
    (hnd _ _ (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2)

/-- **A term predicate closed under the openings of `lambdaMonocularOrIntro`**: the body of a λ
instantiated with a free variable, and a term applied to a free variable. -/
def OpenClosed (B : Lean.Expr → Prop) : Prop :=
  (∀ x A b bi y, B (.lam x A b bi) → B (Backend.instantiate1 (m := PureM) b (.fvar y))) ∧
    ∀ e y, B e → B (.app e (.fvar y))

/-- `lambdaMonocularOrIntro` registers what its continuation registers, at an opened term. -/
theorem RegIn.lambdaMonocularOrIntro {cfg : ErasureConfig} {α : Type} [Inhabited α]
    {e type : Lean.Expr} {k : Lean.Expr → Lean.Expr → FVarId → EraseT PureM α}
    {B : Lean.Expr → Prop} (hB : OpenClosed B) (he : B e)
    (hk : ∀ x t y, B x → RegIn pc (fun tc => tc.config = cfg) S (k x t y)) :
    RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.lambdaMonocularOrIntro (m := PureM) e type k) := by
  unfold Erasure.lambdaMonocularOrIntro
  refine RegIn.forallMonocular fun y t => ?_
  split
  · exact hk _ _ _ (hB.1 _ _ _ _ _ he)
  · exact hk _ _ _ (hB.2 _ _ he)

/-- `lambdaOrIntroToArity` registers what its continuation registers, at an opened term. -/
theorem RegIn.lambdaOrIntroToArity {cfg : ErasureConfig} {α : Type} [Inhabited α]
    {B : Lean.Expr → Prop} (hB : OpenClosed B) :
    ∀ (n : Nat) (e type : Lean.Expr) (k : Lean.Expr → List FVarId → EraseT PureM α),
      (∀ x ys, B x → RegIn pc (fun tc => tc.config = cfg) S (k x ys)) → B e →
      RegIn pc (fun tc => tc.config = cfg) S
        (Erasure.lambdaOrIntroToArity (m := PureM) e type n k)
  | 0, e, _, k, hk, he => by
    rw [Erasure.lambdaOrIntroToArity]
    exact hk e List.nil he
  | n + 1, e, type, k, hk, he => by
    rw [Erasure.lambdaOrIntroToArity]
    exact RegIn.lambdaMonocularOrIntro hB he fun x t y hx =>
      RegIn.lambdaOrIntroToArity hB n x t _ (fun x' ys hx' => hk x' (y :: ys) hx') hx

/-- `mkAlt` registers nothing. -/
theorem RegIn.mkAlt {xs : List FVarId} {b : LBTerm} :
    RegIn pc C S (Erasure.mkAlt (m := PureM) xs b) := by
  unfold Erasure.mkAlt
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.fvar_to_name
    | refine RegIn.mapM fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.forIn_list (fun _ _ _ => ?_) _

/-- **An alternative registers what the run on its opened body registers** (`visitAlt`,
`LeanToLambdaBox/Erasure.lean:1445`): the body of the alternative opened to the arity, with the
fields' index values substituted, for a term predicate `B` closed under the openings and under
replacing subterms by terms of `B`. Counterpart: the branches of the `tCase` case of
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitAlt {cfg : ErasureConfig} {k numFields : Nat} {argmask : ConstructorArgMask}
    {vals : List (Option Lean.Expr)} {e : Lean.Expr} {B : Lean.Expr → Prop}
    (hB : OpenClosed B) (he : B e)
    (hrep : ∀ x (f : Lean.Expr → Option Lean.Expr), B x → (∀ z w, f z = some w → B w) →
      B (x.replace f))
    (hvals : ∀ v, some v ∈ vals → B v)
    (hV : ∀ x, B x → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) k x)) :
    RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitAlt (m := PureM) (k + 1) numFields argmask vals e) := by
  rw [Erasure.visitAlt]
  repeat' with_reducible_and_instances first
    | exact RegIn.liftM
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
  refine RegIn.lambdaOrIntroToArity hB numFields e _ _ (fun x ys hx => ?_) he
  dsimp only
  refine RegIn.bind (hV _ ?_) fun _ => RegIn.mkAlt
  split
  · exact hx
  · refine hrep x _ hx fun z w hzw => ?_
    split at hzw
    · obtain ⟨⟨a, b⟩, hmem, hfs⟩ := List.exists_of_findSome?_eq_some hzw
      dsimp only at hfs
      split at hfs
      · subst hfs
        exact hvals _ (List.of_mem_zip hmem).2
      · cases hfs
    · cases hzw

/-- An element of the second list of `Forall₂` has a partner in the first. -/
theorem forall₂_mem_right {α β : Type} {P : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ P l l' → ∀ {b : β}, b ∈ l' → ∃ a ∈ l, P a b
  | _, _, .nil, _, h => nomatch h
  | a :: _, _ :: _, .cons hab h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_mem_right h hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- **A recursor application registers what the runs on its arguments register**
(`visitRec`, `LeanToLambdaBox/Erasure.lean:1186`), with `ensureNatRecMachine` and the constant
step of the recursor when it stays a constant (`recStaysConstant`); `register_inductive` on the
block's inductives (found by `getConst`, `HT.mapM`) registers no constant. Counterpart: none
(MetaRocq erases no recursor: `tFix` with `tCase`). -/
theorem RegIn.visitRec {cfg : ErasureConfig} {σ : EvalEnv} {j : Nat} {r : RecursorVal}
    {e : Lean.Expr} {Q : Lean.Expr → Prop}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hQ0 : Q (mkSort .zero)) (hQv : ∀ y, Q (.fvar y)) (hsp : FrameM.SpineArgs Q e)
    (hnr : RegIn pc (fun tc => tc.config = cfg) S (Erasure.ensureNatRecMachine (m := PureM) r))
    (hconst : RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitConst (m := PureM) (j + 1) e.getAppFn))
    (hV1 : ∀ a, Q a → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) (j + 1) a))
    (hV0 : ∀ a, Q a → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) j a)) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitRec (m := PureM) (j + 2) r e) := by
  rw [Erasure.visitRec]
  refine RegIn.bind_run (RegIn.mapM fun t _ => ?_) fun ivs hivs => ?_
  · refine RegIn.bind RegIn.getConst fun ci => ?_
    split
    · exact RegIn.pure _
    · exact RegIn.liftM
  have hnd' : ∀ iv ∈ ivs, iv.all.Nodup := by
    obtain ⟨st, tc, ps, st', ps', -, h⟩ := hivs
    have := RegisterInd.HT.mapM (tc := tc) (pc := pc) (I := fun _ _ => True)
      (P := fun t iv => findConst pc.decls t = some (.inductInfo iv)) (L := r.all)
      (fun pre a rest _ => by
        intro s ps0 b s' ps0' _ hr
        refine ⟨trivial, ?_⟩
        have hr' : EraseProof.Machine.RunsP tc pc _ s b s' := ⟨ps0, ps0', hr⟩
        obtain ⟨ci, s1, h1, k1⟩ := hr'.bind
        obtain ⟨rfl, hci⟩ := h1.getConst
        split at k1
        · obtain ⟨rfl, -⟩ := k1.pure
          exact hci
        · obtain ⟨-, _, _, h⟩ := k1.liftM
          cases h) r.all List.nil rfl st ps ivs st' ps' trivial h
    intro iv hiv
    obtain ⟨t, -, ht⟩ := forall₂_mem_right this.2 hiv
    exact hnd t iv ht
  clear hivs
  have hargs := FrameM.withApp_args hQ0 hsp
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | exact RegIn.getOrFail _ _
    | exact hnr
    | refine RegIn.mapM fun _ _ => ?_
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
    | refine RegIn.forIn_list (fun _ _ _ => ?_) _
    | split
  all_goals first
    | exact RegIn.getConst
    | (rw [FrameM.withApp_eq]
       exact RegIn.bind hconst fun _ => RegIn.ite
         (fun _ => RegIn.withAppEtaToMinArity hQ0 hQv hsp fun _ ha =>
           RegIn.visitAppArgs fun a ha' => hV0 a (ha a ha'))
         (fun _ => RegIn.visitAppArgs fun a ha => hV0 a (hargs a ha)))
    | exact RegIn.register_inductive hdecls hirr hext (hnd' _ (by assumption))
    | (refine RegIn.withAppEtaToMinArity (k := fun _ args => _) hQ0 hQv hsp fun args ha => ?_
       repeat' first
         | exact RegIn.mapM fun a ha' =>
             hV1 a (ha a (FrameM.mem_extract' (Array.mem_toList_iff.1 ha')))
         | exact RegIn.visitAppArgs fun a ha' => hV0 a (ha a (FrameM.mem_extract' ha'))
         | with_reducible_and_instances first
           | exact RegIn.liftM
           | exact RegIn.getOrFail _ _
           | refine RegIn.read_bind fun _ _ => ?_
           | refine RegIn.bind ?_ fun _ => ?_)

end

/-! ### The claim of the fuel induction -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The registration scope of the runs of `visitExpr` at a fuel** (the claim of the fuel
induction, `Iface4` A16): in a context of the configuration, for every closed scope `S'` and every
term whose constants lie in `S'`, a run registers only constants of `S'` or of `NatRegX`. The arm
lemmas of this file give its step for every arm but `visitCases`. Counterpart:
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
def RegScopeAllN (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)
    (fuel : Nat) : Prop :=
  ∀ S', Trav.M.ScopeOK view cfg decls S' → ∀ e : Lean.Expr, (∀ d, nameOccurs d e = true → S' d) →
    RegIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (fun d => S' d ∨ NatRegX d)
      (visitExpr (m := PureM) fuel e)

/-- **The base case of the fuel induction**: `visitExpr 0` fails, so it registers nothing. -/
theorem regScopeAllN_zero : RegScopeAllN view cfg decls 0 := by
  intro S' _ e _
  rw [Erasure.visitExpr]
  exact RegIn.liftM

/-- **`MutualSpecN` from `RegScopeAllN`**: `mutualSpecN_of_regScope` with the registration scope
of the value runs given by `RegScopeAllN` at the fuel. The scope of the pre-definition runs stays
a premise: their terms mention the constant, which the context binds as a fix variable.
Counterpart: `erase_global_deps` (`MR E/ErasureFunction.v:1602`) with
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem mutualSpecN_of_regScopeAll (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none)
    (hx : ¬ NatRegX c ∨ (preDef? view cfg ci = none ∧
      (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true)))
    (hR : RegScopeAllN view cfg decls fuel)
    (hRp : ∀ p, preDef? view cfg ci = some p → ∀ S', Trav.M.ScopeOK view cfg decls S' →
      (∀ d, nameOccurs d p = true → d = c ∨ S' d) →
      RegScopeN E B view cfg decls (fun tc => FixBound tc c ∧ tc.config = cfg) fuel p
        (fun d => S' d ∨ NatRegX d)) :
    MutualSpecN E B view cfg decls (fuel + 1) c :=
  mutualSpecN_of_regScope hG hdc hM hD ih hci hem hnt hcr hcs hx
    (fun v _ S' hS hocc => regScopeN_of_regIn (hR S' hS v hocc)) hRp

end

section
variable {pc : PureCtx} {C : TravCtx → Prop} {S : Name → Prop}

/-- `mkLetIn` registers nothing. -/
theorem RegIn.mkLetIn {x : FVarId} {v b : LBTerm} :
    RegIn pc C S (Erasure.mkLetIn (m := PureM) x v b) := by
  unfold Erasure.mkLetIn
  exact RegIn.bind RegIn.fvar_to_name fun _ => RegIn.pure _

-- `visitCasesOn` has three branches (`Nat`, `Int`, the others); the combinator loop walks each
-- after the join points are extracted (`extract_lets`), which needs more than the default
-- heartbeats.
set_option maxHeartbeats 4000000 in
/-- **The `case` of `visitCases` registers what the runs on its alternatives, catch-all and the
terms of the `Nat` and `Int` encodings register** (`visitCasesOn`,
`LeanToLambdaBox/Erasure.lean:1355`), for a term predicate `B` closed under the openings and
replacement (`RegIn.visitAlt`). Counterpart: the `tCase` case of `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitCasesOn {cfg : ErasureConfig} {σ : EvalEnv} {k : Nat} {iv : InductiveVal}
    {ctorAlts : Erasure.AssocMap Name (Nat × Lean.Expr)}
    {idxVals : Erasure.AssocMap Name (List (Option Lean.Expr))}
    {catchAll : Option (Nat × Lean.Expr)} {dnt : LBTerm} {B : Lean.Expr → Prop}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hB : OpenClosed B)
    (hrep : ∀ x (f : Lean.Expr → Option Lean.Expr), B x → (∀ z w, f z = some w → B w) →
      B (x.replace f))
    (halts : ∀ (c : Name) (n : Nat) (a : Lean.Expr), ctorAlts[c]? = some (n, a) → B a)
    (hidx : ∀ c v, some v ∈ idxVals.getD c List.nil → B v)
    (hcatch : ∀ n a, catchAll = some (n, a) → B a)
    (hsucc : ∀ a y, B a →
      B (.app a (mkAppN (.const ``Nat.sub List.nil) #[.fvar y, .lit (.natVal 1)])))
    (hbeq : ∀ y, B (mkAppN (.const ``Nat.beq List.nil) #[.fvar y, .lit (.natVal 0)]))
    (hint : B (.const ``Int.neg List.nil) ∧ B (.const ``Nat.succ List.nil) ∧
      ∀ y, B (mkAppN (.const ``Nat.ble List.nil) #[.lit (.natVal 0), .fvar y]))
    (hV : ∀ x, B x → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) k x))
    (hV1 : ∀ x, B x → RegIn pc (fun tc => tc.config = cfg) S
      (visitExpr (m := PureM) (k + 1) x)) :
    RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitCasesOn (m := PureM) (k + 2) iv ctorAlts idxVals catchAll dnt) := by
  rw [Erasure.visitCasesOn.eq_def]
  dsimp -zeta only
  extract_lets alts jp
  have hjp : ∀ x, RegIn pc (fun tc => tc.config = cfg) S (jp x) := by
    intro x
    simp only [jp]
    refine RegIn.read_bind fun tc hC => ?_
    split
    · repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegIn.liftM
        | exact RegIn.mkAlt
        | refine RegIn.bind_run RegIn.getConst fun _ _ => ?_
        | refine RegIn.bind ?_ fun _ => ?_
        | refine RegIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
        | exact RegIn.mkLetIn
        | (unfold Erasure.withLocalDecl; dsimp only)
        | split
      all_goals first
        | (with_reducible refine hV1 _ ?_
           first
             | exact halts _ _ _ ‹_›
             | exact hsucc _ _ (halts _ _ _ ‹_›)
             | exact hbeq _)
        | (with_reducible refine RegIn.register_inductive hdecls hirr hext ?_
           obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
             (Erasure.getConst (m := PureM) ``Bool).runPure st tc pc ps = _›
           exact hbool _ (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2)
    · repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegIn.liftM
        | exact RegIn.mkAlt
        | exact RegIn.register_inductive hdecls hirr hext hnd
        | refine RegIn.read_bind fun _ _ => ?_
        | refine RegIn.bind_run RegIn.getConst fun _ _ => ?_
        | refine RegIn.bind ?_ fun _ => ?_
        | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
        | refine RegIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
        | refine RegIn.forIn_list (fun _ _ _ => ?_) _
        | exact RegIn.mkLetIn
        | (unfold Erasure.withLocalDecl; dsimp only)
        | split
      all_goals first
        | (with_reducible refine hV1 _ ?_
           first
             | exact halts _ _ _ ‹_›
             | exact hint.1
             | exact hint.2.1
             | exact hint.2.2 _)
        | (with_reducible refine RegIn.visitAlt hB ?_ hrep (hidx _) hV
           exact halts _ _ _ ‹_›)
        | (with_reducible refine RegIn.register_inductive hdecls hirr hext ?_
           obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
             (Erasure.getConst (m := PureM) ``Bool).runPure st tc pc ps = _›
           exact hbool _ (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2)
    · repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegIn.register_inductive hdecls hirr hext hnd
        | refine RegIn.bind ?_ fun _ => ?_
        | refine RegIn.forIn_list (fun _ _ _ => ?_) _
        | split
      with_reducible refine RegIn.visitAlt hB ?_ hrep (hidx _) hV
      exact halts _ _ _ ‹_›
  split
  · exact RegIn.bind (hV1 _ (hcatch _ _ rfl)) fun _ => RegIn.bind (RegIn.pure _) fun _ => hjp _
  · exact hjp _

/-- **A loop over a list (`forIn`) with an invariant of the loop state and the erasure state**
(`RegisterInd.HT`). It is used for the loops of `visitCases`, whose loop states hold the
alternatives, the index values and the catch-all alternative. -/
theorem HT_forIn_list {tc : TravCtx} {α β : Type} {L : List α}
    {f : α → β → EraseT PureM (ForInStep β)} {I : β → ErasureState → Prop}
    (hf : ∀ a ∈ L, ∀ b, RegisterInd.HT tc pc (I b) (f a b) (fun r s => I r.value s)) :
    ∀ b, RegisterInd.HT tc pc (I b) (forIn L b f) (fun r s => I r s) := by
  induction L with
  | nil => intro b; exact RegisterInd.HT.pure fun _ h => h
  | cons a L ih =>
    intro b
    rw [List.forIn_cons]
    refine RegisterInd.HT.bind (hf a (by simp) b) fun r => ?_
    cases r with
    | done b' => exact RegisterInd.HT.pure fun _ h => h
    | yield b' => exact ih (fun a' ha' => hf a' (by simp [ha'])) b'

end

end EraseProof.Machine.Iface5
