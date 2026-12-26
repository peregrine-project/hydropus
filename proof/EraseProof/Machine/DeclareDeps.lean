import EraseProof.Machine.FrontD
import EraseProof.Core.RegisterInd

/-!
# The declarations of `declareNatMachineDeps`

From the empty state, under `nat := .machine` and `extern := .preferAxiom`, a successful run of
`declareNatMachineDeps` (the first step of `erasePureD`, `visitTop`) declares `Nat.add`,
`Nat.shiftLeft`, `Nat.beq` and `Nat.sub` as axioms, in that order, and then only mutual blocks, whose
kernames are root kernames (`declare_run`). In an environment of this shape the lookup of each of the
four names finds its axiom, since no later entry hides it (`lookup_natAx`).

Counterpart: none (MetaRocq's `erase_global_deps` declares what the term reaches).
-/

open Lean Erasure EraseProof AsmNat

namespace EraseProof.Machine

variable {tc : TravCtx} {pc : PureCtx}

/-- `x` run from `s` returns `a` in `s'` (some counter of fresh variables). -/
def RunsP (tc : TravCtx) (pc : PureCtx) {α : Type} (x : EraseT PureM α) (s : ErasureState) (a : α)
    (s' : ErasureState) : Prop :=
  ∃ ps ps', x.runPure s tc pc ps = .ok ((a, s'), ps')

theorem RunsP.bind {α β : Type} {x : EraseT PureM α} {k : α → EraseT PureM β} {s b s''}
    (h : RunsP tc pc (x >>= k) s b s'') : ∃ a s', RunsP tc pc x s a s' ∧ RunsP tc pc (k a) s' b s'' := by
  obtain ⟨ps, ps', h⟩ := h
  rw [TravFrame.runPure_bind] at h
  rcases hx : x.runPure s tc pc ps with _ | ⟨⟨a, s'⟩, ps₁⟩
  · rw [hx] at h; cases h
  · rw [hx] at h
    exact ⟨a, s', ⟨ps, ps₁, hx⟩, ⟨ps₁, ps', h⟩⟩

theorem RunsP.pure {α : Type} {a b : α} {s s'} (h : RunsP tc pc (Pure.pure a : EraseT PureM α) s b s') :
    b = a ∧ s' = s := by
  obtain ⟨ps, ps', h⟩ := h
  cases h; exact ⟨rfl, rfl⟩

theorem RunsP.read {s a s'} (h : RunsP tc pc (MonadReader.read : EraseT PureM TravCtx) s a s') :
    a = tc ∧ s' = s := by
  obtain ⟨ps, ps', h⟩ := h
  cases h; exact ⟨rfl, rfl⟩

theorem RunsP.get {s a s'} (h : RunsP tc pc (MonadState.get : EraseT PureM ErasureState) s a s') :
    a = s ∧ s' = s := by
  obtain ⟨ps, ps', h⟩ := h
  cases h; exact ⟨rfl, rfl⟩

theorem RunsP.modify {f : ErasureState → ErasureState} {s a s'}
    (h : RunsP tc pc (_root_.modify f : EraseT PureM PUnit) s a s') : s' = f s := by
  obtain ⟨ps, ps', h⟩ := h
  cases h; rfl

theorem RunsP.fail {α : Type} [Inhabited α] {msg : String} {s a s'}
    (h : RunsP tc pc (Backend.fail (m := PureM) msg : EraseT PureM α) s a s') : False := by
  obtain ⟨ps, ps', h⟩ := h
  cases h

/-- The λ□ axiom of `n`. -/
def axEntry (n : Name) : Kername × GlobalDecl := (toKername n, .constantDecl ⟨none⟩)

/-- `ensureAxiom n` from a state without `n` declares the axiom of `n` on top. -/
theorem ensureAxiom_run {n : Name} {s u s'} (hn : s.constants.contains n = false)
    (h : RunsP tc pc (ensureAxiom (m := PureM) n) s u s') :
    s'.gdecls = axEntry n :: s.gdecls ∧
      s'.constants = s.constants.insert n (toKername n) := by
  unfold ensureAxiom at h
  obtain ⟨st, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.get
  simp only [hn, Bool.false_eq_true, ↓reduceIte] at k1
  unfold addAxiom at k1
  obtain ⟨st, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.get
  simp only [hn, Bool.false_eq_true, ↓reduceIte] at k2
  have := k2.modify
  subst this
  exact ⟨rfl, rfl⟩

theorem RunsP.liftM {α : Type} {x : PureM α} {s a s'}
    (h : RunsP tc pc (_root_.liftM x : EraseT PureM α) s a s') :
    s' = s ∧ ∃ ps ps', (x.run pc).run ps = .ok (a, ps') := by
  obtain ⟨ps, ps', h⟩ := h
  rw [TravFrame.runPure_liftM] at h
  rcases hx : (x.run pc).run ps with _ | ⟨b, ps1⟩ <;> rw [hx] at h <;> cases h
  exact ⟨rfl, _, _, hx⟩

theorem RunsP.discard {α : Type} {x : EraseT PureM α} {s u s'}
    (h : RunsP tc pc (Functor.discard x : EraseT PureM PUnit) s u s') : ∃ a, RunsP tc pc x s a s' := by
  rw [show (Functor.discard x : EraseT PureM PUnit) = (x >>= fun _ => Pure.pure PUnit.unit) from
    rfl] at h
  obtain ⟨a, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := k1.pure
  exact ⟨a, h1⟩

/-- `register_inductive` (without extern constructors, all fields kept) adds at most a mutual
block, whose kername is a root kername, on top of the environment. -/
theorem register_run {iv : InductiveVal} (hirr : tc.config.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl pc.decls cn = some (.ctorInfo cv) →
      tc.config.1 = .preferAxiom → pc.view.isExtern cn = false)
    (hnd : iv.all.Nodup) {s r s'} (h : RunsP tc pc (register_inductive (m := PureM) iv) s r s') :
    ∃ bs : GlobalDeclarations, (∀ e ∈ bs, e.1.mp = .MPfile []) ∧ s'.gdecls = bs ++ s.gdecls := by
  obtain ⟨ps, ps', hr⟩ := h
  have := RegisterInd.register_inductive_run (tc := tc) (pc := pc)
    (σ := ⟨pc.decls, fun _ => false, fun _ => none⟩) rfl hirr hext hnd s s ps r s' ps' rfl hr
  rcases this with ⟨-, rfl⟩ | ⟨-, s1, bodies, ⟨-, hg, -⟩, -, -, rfl⟩
  · exact ⟨[], by simp, rfl⟩
  · refine ⟨[(mutualBlockKername iv.all, .inductiveDecl { npars := iv.numParams, bodies })], ?_, ?_⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      rfl
    · simp [hg]

theorem RunsP.getConst {n : Name} {s ci s'}
    (h : RunsP tc pc (Erasure.getConst (m := PureM) n) s ci s') :
    s' = s ∧ findConst pc.decls n = some ci := by
  obtain ⟨ps, ps', h⟩ := h
  exact RegisterInd.HT.getConst (I := (· = s)) n s ps ci s' ps' rfl h

theorem RunsP.findConst {n : Name} {s a s'}
    (h : RunsP tc pc (_root_.liftM (Backend.findConst? (m := PureM) n) : EraseT PureM _) s a s') :
    s' = s ∧ a = findConst pc.decls n := by
  obtain ⟨rfl, ps, ps', h⟩ := h.liftM
  cases h
  exact ⟨rfl, rfl⟩

/-- The four axioms on the bottom of the environment, last declared first. -/
def natAxEntries : GlobalDeclarations :=
  [axEntry ``Nat.sub, axEntry ``Nat.beq, axEntry ``Nat.shiftLeft, axEntry ``Nat.add]

/-- **The run of `declareNatMachineDeps` from the empty state**: the four axioms, then only
entries with root kernames (mutual blocks). -/
theorem declare_run (hm : tc.config.nat = .machine) (hpa : tc.config.extern = .preferAxiom)
    (hirr : tc.config.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl pc.decls cn = some (.ctorInfo cv) →
      tc.config.1 = .preferAxiom → pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup) {u s'}
    (h : RunsP tc pc (declareNatMachineDeps (m := PureM)) {} u s') :
    ∃ bs : GlobalDeclarations, (∀ e ∈ bs, e.1.mp = .MPfile []) ∧ s'.gdecls = bs ++ natAxEntries := by
  unfold declareNatMachineDeps at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  simp only [hm, Config.Nat.isMachine, ↓reduceIte] at k1
  obtain ⟨ctx2, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.read
  simp only [hpa] at k2
  obtain ⟨u1, s3, h3, k3⟩ := k2.bind
  obtain ⟨g3, c3⟩ := ensureAxiom_run (by simp) h3
  obtain ⟨u2, s4, h4, k4⟩ := k3.bind
  obtain ⟨g4, c4⟩ := ensureAxiom_run (by rw [c3]; rfl) h4
  obtain ⟨u3, s5, h5, k5⟩ := k4.bind
  obtain ⟨g5, c5⟩ := ensureAxiom_run (by rw [c4, c3]; rfl) h5
  obtain ⟨u4, s6, h6, k6⟩ := k5.bind
  obtain ⟨g6, c6⟩ := ensureAxiom_run (by rw [c5, c4, c3]; rfl) h6
  have hax : s6.gdecls = natAxEntries := by
    rw [g6, g5, g4, g3]; rfl
  obtain ⟨ci, s7, h7, k7⟩ := k6.bind
  obtain ⟨rfl, hci⟩ := h7.getConst
  split at k7
  · rename_i bool
    obtain ⟨u5, s8, h8, k8⟩ := k7.bind
    obtain ⟨r1, h8'⟩ := h8.discard
    obtain ⟨bs1, hbs1, g8⟩ := register_run hirr hext (hnd _ _ hci) h8'
    obtain ⟨d, s9, h9, k9⟩ := k8.bind
    obtain ⟨rfl, rfl⟩ := h9.findConst
    split at k9
    · rename_i dec hdec
      obtain ⟨r2, k9'⟩ := k9.discard
      obtain ⟨bs2, hbs2, g9⟩ := register_run hirr hext (hnd _ _ hdec) k9'
      refine ⟨bs2 ++ bs1, fun e he => ?_, ?_⟩
      · rcases List.mem_append.mp he with he | he
        · exact hbs2 e he
        · exact hbs1 e he
      · rw [g9, g8, hax, List.append_assoc]
    · obtain ⟨rfl, rfl⟩ := k9.pure
      exact ⟨bs1, hbs1, by rw [g8, hax]⟩
  · obtain ⟨-, ps, ps', h⟩ := k7.liftM
    cases h

/-- The names of the four axioms. -/
def natAxNames : List Name := [``Nat.add, ``Nat.shiftLeft, ``Nat.beq, ``Nat.sub]

theorem beq_root_false {k : Kername} (hk : k.mp = .MPfile []) {n : Name} (hn : n ∈ natAxNames) :
    (k == toKername n) = false := by
  obtain ⟨mp, id⟩ := k
  simp only at hk
  subst hk
  simp only [natAxNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> rfl

/-- **In an environment of `declare_run`'s shape the four axioms are found.** -/
theorem lookup_natAx {bs : GlobalDeclarations} (hbs : ∀ e ∈ bs, e.1.mp = .MPfile [])
    {n : Name} (hn : n ∈ natAxNames) :
    lookupConst (bs ++ natAxEntries) (toKername n) = some ⟨none⟩ := by
  unfold lookupConst
  rw [List.find?_append, List.find?_eq_none.mpr (fun e he => by
    simp only [beq_root_false (hbs e he) hn, Bool.false_eq_true, not_false_eq_true])]
  simp only [natAxNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> rfl

/-- **The missing lemma of the environment part of E17**: a run of the traversal keeps the
lookups of the four axioms (in a closure without two constants of one kername). It is false
(`Trav.not_travKeepsAx`: from a state with the axiom entry of `Nat.sub` but without its
registration, the traversal puts the definition's body on top). It is replaced by
`Trav.travKeeps_core`, the same conclusion under the state
invariant `StateOK`; `Trav.erasePureD_axioms_plain` is `erasePureD_axioms_of` without this
hypothesis, on the fragment of the `.peano` proof. -/
def TravKeepsAx : Prop :=
  ∀ (tc : TravCtx) (pc : PureCtx) (e : Lean.Expr) (s : ErasureState) (t : LBTerm)
    (s' : ErasureState), KernameInj pc.decls →
    RunsP tc pc (visitExpr (m := PureM) travFuel e) s t s' →
    ∀ n ∈ natAxNames, lookupConst s.gdecls (toKername n) = some ⟨none⟩ →
      lookupConst s'.gdecls (toKername n) = some ⟨none⟩

/-- **`erasePureD` declares the four axioms**, given the traversal lemma `TravKeepsAx` (false,
`Trav.not_travKeepsAx`; the form without it is `Trav.erasePureD_axioms_plain`): the
conjuncts `MachineLenv.add`, `MachineLenv.shl` (and the axioms `Nat.beq`, `Nat.sub` of
`MachineLenv.cases`) of `erasePureD_erasesM_statement'` for every program without extern
constructors, all fields kept and nodup mutual blocks. -/
theorem erasePureD_axioms_of (hT : TravKeepsAx) {view : EnvView} {cfg : ErasureConfig}
    {decls : List ConstantInfo} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername} (hm : cfg.nat = .machine) (hpa : cfg.extern = .preferAxiom)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hinj : KernameInj decls)
    (h : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    ∀ n ∈ natAxNames, lookupConst lenv (toKername n) = some ⟨none⟩ := by
  unfold erasePureD at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  obtain ⟨⟨t, s⟩, ps'⟩ := r
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, ASTType.untyped.injEq] at h
  obtain ⟨⟨rfl, -⟩, -⟩ := h
  have hr' : RunsP { «config» := cfg } ⟨decls, view⟩ (visitTop (m := PureM) travFuel e) {} t s :=
    ⟨{}, ps', hr⟩
  unfold visitTop at hr'
  obtain ⟨u, s1, h1, k1⟩ := hr'.bind
  obtain ⟨bs, hbs, g1⟩ := declare_run hm hpa hirr (fun cn cv hc _ => hext cn cv hc) hnd h1
  intro n hn
  exact hT _ _ e s1 t s hinj k1 n hn (by rw [g1]; exact lookup_natAx hbs hn)

end EraseProof.Machine
