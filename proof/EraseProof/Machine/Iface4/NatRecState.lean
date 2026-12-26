import EraseProof.Machine.Trav.M.DeclareM
import EraseProof.Machine.Iota.MR.Base

/-!
# The λ□ constant `Nat.rec` of the `.machine` erasure: its entry and its body

At `nat := .machine`, `visitRec` keeps an application of `Nat.rec` as a constant
(`recStaysConstant`) and calls `ensureNatRecMachine`, which declares the λ□ constant `Nat.rec`
with the body `natRecMachineBody` over the axioms `Nat.beq`, `Nat.sub` and the inductive `Bool`
(`addNatRecMachine`, `LeanToLambdaBox/Erasure.lean`). The registered body is not an erasure of
the recursor's declaration: `ErasesDeclM` asks a recursor, which has no value, for an empty
body. The state invariant `StateOKMX` (`StateX.lean`) has an exception for this entry.

* `natRecEntry`: the λ□ entry of `Nat.rec`.
* `erasesDepsMR_natRecMachineBody`: its body has erased dependencies (`ErasesDepsMR`), in a λ□
  environment with the axioms `Nat.beq`, `Nat.sub` and the erasure of `Bool`.
* `natRecMachineBody_closed`: its body is closed and has no free variable.
* `ensureAxiom_constants`: `ensureAxiom n` registers `n` and changes no other registration.
* `cb_eq_none_of_erasesDeclM`, `erasesDeclMR_none_of_M`: a declaration that erases to a λ□ axiom has
  no other erasure, and also erases to it in the relation `ErasesDeclMR`.

Counterpart: none (MetaRocq has no recursors; its `tCase` and `tFix` take their place).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {tc : TravCtx}
  {pc : PureCtx}

/-- The λ□ entry of `Nat.rec` that `addNatRecMachine` declares. -/
def natRecEntry (bid : InductiveId) : Kername × GlobalDecl :=
  (toKername ``Nat.rec,
    .constantDecl ⟨some (natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid)⟩)

/-- A declaration that erases to a λ□ axiom has no other erasure with a body. -/
theorem cb_eq_none_of_erasesDeclM {ci : ConstantInfo} {cb : ConstantBody}
    (h0 : ErasesDeclM E B σ ci ⟨none⟩) (h : ErasesDeclM E B σ ci cb) : cb = ⟨none⟩ := by
  obtain ⟨b⟩ := cb
  unfold ErasesDeclM at h0 h
  split at h0
  · rename_i hv
    rw [hv] at h
    simp only at h
    rw [h]
  · rename_i v hv
    rw [hv] at h
    simp only at h h0
    rcases h0 with ⟨hax, -⟩ | ⟨-, -, b', hb', -⟩ | ⟨-, pre, x, b'', t, -, hb'', -⟩
    · rcases h with ⟨-, hb⟩ | ⟨hax', -⟩ | ⟨hax', -⟩
      · rw [hb]
      · rw [hax] at hax'; cases hax'
      · rw [hax] at hax'; cases hax'
    · cases hb'
    · cases hb''

/-- In a state with `StateOKM`, a registered operation of `natAxNames` has the λ□ axiom as entry,
when the closure declares the operations as λ□ axioms (`AxDeclOKM`). -/
theorem lookup_natAx_of_reg {st : ErasureState} (hok : StateOKM E B σ st)
    (hax : AxDeclOKM E B σ) {n : Name} (hn : n ∈ natAxNames) {kn : Kername}
    (hc : st.constants[n]? = some kn) :
    lookupConst st.gdecls (toKername n) = some ⟨none⟩ := by
  obtain ⟨rfl, ci, cb, hf, -, hl, hd, -⟩ := hok.registered n kn hc
  obtain ⟨ci', hf', hd', -⟩ := hax n hn
  rw [hf] at hf'
  cases hf'
  rw [hl, cb_eq_none_of_erasesDeclM hd' hd]

/-- `ensureAxiom n` registers `n` and changes no other registration. -/
theorem ensureAxiom_constants {n : Name} {s u s'}
    (h : RunsP tc pc (ensureAxiom (m := PureM) n) s u s') :
    (∃ kn, s'.constants[n]? = some kn) ∧ ∀ c, c ≠ n → s'.constants[c]? = s.constants[c]? := by
  cases hcn : s.constants.contains n
  · obtain ⟨-, hc⟩ := ensureAxiom_run hcn h
    refine ⟨⟨toKername n, by rw [hc]; exact AssocMap.getElem?_insert_self⟩, fun c hne => ?_⟩
    rw [hc, AssocMap.getElem?_insert]
    split
    · rename_i hcc
      exact absurd (beq_iff_eq.1 hcc).symm hne
    · rfl
  · unfold ensureAxiom at h
    obtain ⟨st, s1, h1, k1⟩ := h.bind
    obtain ⟨rfl, rfl⟩ := h1.get
    simp only [hcn, ↓reduceIte] at k1
    obtain ⟨-, rfl⟩ := k1.pure
    refine ⟨?_, fun _ _ => rfl⟩
    rw [AssocMap.contains_eq_isSome_getElem?] at hcn
    exact Option.isSome_iff_exists.1 hcn

theorem natRec_ne_beq : (``Nat.rec : Name) ≠ ``Nat.beq := by decide

theorem natRec_ne_sub : (``Nat.rec : Name) ≠ ``Nat.sub := by decide

theorem beq_mem_natAxNames : ``Nat.beq ∈ natAxNames := by simp [natAxNames]

theorem sub_mem_natAxNames : ``Nat.sub ∈ natAxNames := by simp [natAxNames]

/-- **`addNatRecMachine` from `StateOKM`** (the T10, the state half): from a state with
`StateOKM` in which `Nat.rec` is not registered, the run ends in a state `s0` with `StateOKM`,
which extends the start state freshly and does not register `Nat.rec`, extended by the entry of
`Nat.rec` (`natRecEntry`); in the end state the λ□ constant `Nat.rec` is related by the rule
`natRec` of `ErasesDepsMR`. The premises are those of `declare_okM` and the recursor's declaration
in the closure with a kername that is no block name. Counterpart: none. -/
theorem addNatRecMachine_okN {P : List ConstantInfo} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOKM E B σ) (hok : StateOKM E B σ s)
    {cr : ConstantInfo} (hcr : findDecl σ.decls ``Nat.rec = some cr) (hnb : KnNotBlock σ ``Nat.rec)
    (hnew : s.constants[``Nat.rec]? = none)
    (h : RunsP tc pc (addNatRecMachine (m := PureM)) s u s') :
    ∃ s0 bid, StateOKM E B σ s0 ∧ LenvExt s.gdecls s0.gdecls ∧ s0.constants[``Nat.rec]? = none ∧
      s' = { s0 with
        constants := s0.constants.insert ``Nat.rec (toKername ``Nat.rec)
        gdecls := natRecEntry bid :: s0.gdecls } ∧
      ErasesDepsMR E B σ s'.gdecls (.const (toKername ``Nat.rec)) := by
  have hfd : ∀ {n : Name} {ci : ConstantInfo}, findConst pc.decls n = some ci →
      findDecl σ.decls n = some ci := fun h => by rw [← hdecls]; exact h
  unfold addNatRecMachine at h
  obtain ⟨u1, s1, h1, k1⟩ := h.bind
  obtain ⟨o1, e1⟩ := ensureAxiom_okM hok hinj (hax _ beq_mem_natAxNames) h1
  obtain ⟨⟨kb, hkb⟩, hc1⟩ := ensureAxiom_constants h1
  obtain ⟨u2, s2, h2, k2⟩ := k1.bind
  obtain ⟨o2, e2⟩ := ensureAxiom_okM o1 hinj (hax _ sub_mem_natAxNames) h2
  obtain ⟨⟨ks, hks⟩, hc2⟩ := ensureAxiom_constants h2
  obtain ⟨ci, s3, h3, k3⟩ := k2.bind
  obtain ⟨rfl, hci⟩ := h3.getConst
  split at k3
  swap
  · obtain ⟨-, ps, ps', h⟩ := k3.liftM
    cases h
  rename_i bool
  have hbool : findDecl σ.decls bool.name = some (.inductInfo bool) := by
    have h' := hfd hci
    have hn : bool.name = ``Bool := (findDecl_eq_some h').2
    rw [hn]
    exact h'
  have hbn' : bool.name = ``Bool := (findDecl_eq_some (hfd hci)).2
  have hirrB := hirr _ ⟨_, (findDecl_eq_some hbool).1, rfl⟩
  obtain ⟨r, s4, h4, k4⟩ := k3.bind
  obtain ⟨ps4, ps4', hr4⟩ := h4
  obtain ⟨o4, e4, hcs4, hid4, -⟩ :=
    register_inductive_okM henv hE hsub o2 hdecls hirrB hph hbn hbool hr4
  have hmem := Steps.register_inductive_mem henv hsub hdecls hirrB hph hbool hr4
  have hEI4 : ErasesInd E B σ s4.gdecls ``Bool := by
    have := (o4.inductives _ _ hmem).2.1
    rwa [hbn'] at this
  obtain ⟨bid, masks⟩ := r
  dsimp only at k4
  have hm := k4.modify
  subst hm
  -- `Nat.rec` is still unregistered, and the operations keep their λ□ axioms
  have hnew4 : s4.constants[``Nat.rec]? = none := by
    rw [hcs4, hc2 _ natRec_ne_sub, hc1 _ natRec_ne_beq, hnew]
  have hkb4 : s4.constants[``Nat.beq]? = some kb := by
    rw [hcs4, hc2 _ (by decide)]
    exact hkb
  have hks4 : s4.constants[``Nat.sub]? = some ks := by
    rw [hcs4]
    exact hks
  have hfresh := StateOKM.fresh o4 hinj hcr hnb hnew4
  have hx : LenvExt s4.gdecls (natRecEntry bid :: s4.gdecls) := by
    refine ⟨[natRecEntry bid], rfl, fun kn hkn => ?_⟩
    rw [List.map_cons, List.map_nil, List.mem_singleton] at hkn
    rw [hkn]
    exact hfresh
  refine ⟨s4, bid, o4, LenvExt.trans e1 (LenvExt.trans e2 e4), hnew4, rfl, ?_⟩
  refine .natRec lookupConst_cons_self ?_ (StateLemmas.ErasesInd.ext hx hEI4)
    (lookupConst_ext hx (lookup_natAx_of_reg o4 hax beq_mem_natAxNames hkb4))
    (lookupConst_ext hx (lookup_natAx_of_reg o4 hax sub_mem_natAxNames hks4))
  rw [← hbn']
  exact hid4

/-- **The traversal's state invariant at `.machine` with the exception for `Nat.rec`**
(the T10): a state with `StateOKM` that does not register `Nat.rec`, or such a state
extended by the entry of `Nat.rec` that `addNatRecMachine` declares, which `ErasesDepsMR` relates
by its rule `natRec`. Counterpart: none. -/
def StateOKMN (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv) (st : ErasureState) : Prop :=
  (st.constants[``Nat.rec]? = none ∧ StateOKM E B σ st) ∨
  ∃ s0 bid, StateOKM E B σ s0 ∧ s0.constants[``Nat.rec]? = none ∧
    st = { s0 with
      constants := s0.constants.insert ``Nat.rec (toKername ``Nat.rec)
      gdecls := natRecEntry bid :: s0.gdecls } ∧
    ErasesDepsMR E B σ st.gdecls (.const (toKername ``Nat.rec))

/-- **`ensureNatRecMachine` keeps `StateOKMN`**, and the λ□ constant `Nat.rec` is related by
`ErasesDepsMR` whenever the end state registers `Nat.rec`. Counterpart: none. -/
theorem ensureNatRecMachine_okN {P : List ConstantInfo} {r : RecursorVal} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOKM E B σ)
    {cr : ConstantInfo} (hcr : findDecl σ.decls ``Nat.rec = some cr) (hnb : KnNotBlock σ ``Nat.rec)
    (hok : StateOKMN E B σ s)
    (h : RunsP tc pc (ensureNatRecMachine (m := PureM) r) s u s') :
    StateOKMN E B σ s' ∧ ∀ kn, s'.constants[``Nat.rec]? = some kn →
      ErasesDepsMR E B σ s'.gdecls (.const (toKername ``Nat.rec)) := by
  have hreg : ∀ {st : ErasureState}, StateOKMN E B σ st → ∀ kn,
      st.constants[``Nat.rec]? = some kn →
      ErasesDepsMR E B σ st.gdecls (.const (toKername ``Nat.rec)) := by
    intro st hst kn hkn
    rcases hst with ⟨hn, -⟩ | ⟨s0, bid, -, -, -, hd⟩
    · rw [hn] at hkn; cases hkn
    · exact hd
  unfold ensureNatRecMachine at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  split at k1
  swap
  · obtain ⟨-, rfl⟩ := k1.pure
    exact ⟨hok, hreg hok⟩
  obtain ⟨st, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.get
  cases hcn : s2.constants.contains ``Nat.rec
  · simp only [hcn] at k2
    have hnew : s2.constants[``Nat.rec]? = none := by
      rw [AssocMap.contains_eq_isSome_getElem?] at hcn
      exact Option.not_isSome_iff_eq_none.1 (by rw [hcn]; decide)
    have hok0 : StateOKM E B σ s2 := by
      rcases hok with ⟨-, h0⟩ | ⟨s0, bid, -, -, rfl, -⟩
      · exact h0
      · simp [AssocMap.getElem?_insert_self] at hnew
    obtain ⟨s0, bid, o0, -, hn0, rfl, hd⟩ :=
      addNatRecMachine_okN henv hE hsub hinj hdecls hirr hph hbn hax hok0 hcr hnb hnew k2
    exact ⟨.inr ⟨s0, bid, o0, hn0, rfl, hd⟩, fun _ _ => hd⟩
  · simp only [hcn] at k2
    obtain ⟨-, rfl⟩ := k2.pure
    exact ⟨hok, hreg hok⟩

/-! ## The registered body: erased dependencies and closedness -/

/-- A declaration erased to a λ□ axiom by `ErasesDeclM` is erased to it by `ErasesDeclMR` (the
relations differ only on bodies). -/
theorem erasesDeclMR_none_of_M {ci : ConstantInfo} (h : ErasesDeclM E B σ ci ⟨none⟩) :
    ErasesDeclMR E B σ ci ⟨none⟩ := by
  unfold ErasesDeclM at h
  unfold ErasesDeclMR
  split at h <;> rename_i heq <;> simp only [heq]
  rcases h with h | ⟨-, -, b', hb', -⟩ | ⟨-, pre, x, b, t, -, hb, -⟩
  · exact .inl ⟨h.1, trivial⟩
  · cases hb'
  · cases hb

theorem toKername_beq_ne_rec : toKername ``Nat.beq ≠ toKername ``Nat.rec := by decide

theorem toKername_sub_ne_rec : toKername ``Nat.sub ≠ toKername ``Nat.rec := by decide

/-- **The body `natRecMachineBody` has erased dependencies** (`ErasesDepsMR`) in a λ□ environment
with the axioms `Nat.beq`, `Nat.sub` of the closure (erased to λ□ axioms) and the erasure of
`Bool`. Counterpart: none. -/
theorem erasesDepsMR_natRecMachineBody {lenv : GlobalDeclarations} {bid : InductiveId}
    {cbq csb : ConstantInfo} (hfq : findDecl σ.decls ``Nat.beq = some cbq)
    (hdq : ErasesDeclMR E B σ cbq ⟨none⟩)
    (hlq : lookupConst lenv (toKername ``Nat.beq) = some ⟨none⟩)
    (hfs : findDecl σ.decls ``Nat.sub = some csb) (hds : ErasesDeclMR E B σ csb ⟨none⟩)
    (hls : lookupConst lenv (toKername ``Nat.sub) = some ⟨none⟩)
    (hid : IndIdOf σ ``Bool = some bid) (hind : ErasesInd E B σ lenv ``Bool) :
    ErasesDepsMR E B σ lenv
      (natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid) := by
  have hq : ErasesDepsMR E B σ lenv (.const (toKername ``Nat.beq)) :=
    .const hfq hlq hdq (fun b hb => by cases hb) toKername_beq_ne_rec
  have hs : ErasesDepsMR E B σ lenv (.const (toKername ``Nat.sub)) :=
    .const hfs hls hds (fun b hb => by cases hb) toKername_sub_ne_rec
  refine .fix fun d hd => ?_
  simp only [List.mem_singleton] at hd
  subst hd
  refine .lambda (.lambda (.lambda (.lambda (.case hid hind (.app (.app hq .bvar) .prim) ?_))))
  intro br hbr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
  rcases hbr with rfl | rfl
  · exact .letIn (.app (.app hs .bvar) .prim)
      (.app (.app .bvar .bvar) (.app (.app (.app (.app .bvar .bvar) .bvar) .bvar) .bvar))
  · exact .bvar

/-- The body `natRecMachineBody` is closed and has no free variable (kernel). -/
theorem natRecMachineBody_closed (bid : InductiveId) :
    closedn 0 (natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid) = true ∧
      ∀ x, hasFVar x (natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid) = false :=
  ⟨rfl, fun _ => rfl⟩

/-- **The entry of `Nat.rec` after `addNatRecMachine` satisfies the clauses of `StateOKM`'s
registration other than `ErasesDeclM`**: its body has erased dependencies (`ErasesDepsMR`) and is
closed. With `addNatRecMachine_okN`, the clause that the exception replaces is the only one
`StateOKM` asks of the entry and it fails. Counterpart: none. -/
theorem addNatRecMachine_body {P : List ConstantInfo} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOKM E B σ) (hok : StateOKM E B σ s)
    {cr : ConstantInfo} (hcr : findDecl σ.decls ``Nat.rec = some cr) (hnb : KnNotBlock σ ``Nat.rec)
    (hnew : s.constants[``Nat.rec]? = none)
    (h : RunsP tc pc (addNatRecMachine (m := PureM)) s u s') :
    ∃ b, lookupConst s'.gdecls (toKername ``Nat.rec) = some ⟨some b⟩ ∧
      ErasesDepsMR E B σ s'.gdecls b ∧ closedn 0 b = true ∧ ∀ x, hasFVar x b = false := by
  obtain ⟨s0, bid, -, -, -, rfl, hd⟩ :=
    addNatRecMachine_okN henv hE hsub hinj hdecls hirr hph hbn hax hok hcr hnb hnew h
  generalize hk : (LBTerm.const (toKername ``Nat.rec)) = tk at hd
  cases hd with
  | natRec hl hid hind hlq hls =>
    refine ⟨_, hl, ?_, natRecMachineBody_closed _⟩
    obtain ⟨cbq, hfq, hdq, -⟩ := hax _ beq_mem_natAxNames
    obtain ⟨csb, hfs, hds, -⟩ := hax _ sub_mem_natAxNames
    exact erasesDepsMR_natRecMachineBody hfq (erasesDeclMR_none_of_M hdq) hlq hfs
      (erasesDeclMR_none_of_M hds) hls hid hind
  | const _ _ _ _ hne =>
    exact absurd (LBTerm.const.inj hk).symm hne
  | _ => cases hk

/-- **`StateOKM` fails after the registration of `Nat.rec`** (the T10, the reason for
`StateOKMN`): in a closure that declares `Nat.rec` as a recursor (no value), `ErasesDeclM` asks the
λ□ entry of a registered `Nat.rec` for no body, while `addNatRecMachine` stores
`natRecMachineBody`. Counterpart: none. -/
theorem not_stateOKM_of_natRec_body {st : ErasureState} {rv : RecursorVal} {kn : Kername}
    {b : LBTerm} (hrc : findDecl σ.decls ``Nat.rec = some (.recInfo rv))
    (hreg : st.constants[``Nat.rec]? = some kn)
    (hl : lookupConst st.gdecls kn = some ⟨some b⟩) : ¬ StateOKM E B σ st := by
  intro hok
  obtain ⟨-, ci, cb, hf, -, hl', hd, -⟩ := hok.registered _ kn hreg
  rw [hrc] at hf
  cases hf
  rw [hl] at hl'
  cases hl'
  unfold ErasesDeclM at hd
  simp [ConstantInfo.value?] at hd

/-- At the end of `addNatRecMachine` (`addNatRecMachine_okN`), `StateOKM` fails when the closure
declares `Nat.rec` as a recursor. -/
theorem not_stateOKM_after_addNatRecMachine {st : ErasureState} {s0 : ErasureState}
    {bid : InductiveId} {rv : RecursorVal}
    (hrc : findDecl σ.decls ``Nat.rec = some (.recInfo rv))
    (hst : st = { s0 with
      constants := s0.constants.insert ``Nat.rec (toKername ``Nat.rec)
      gdecls := natRecEntry bid :: s0.gdecls }) : ¬ StateOKM E B σ st := by
  subst hst
  exact not_stateOKM_of_natRec_body hrc AssocMap.getElem?_insert_self lookupConst_cons_self

end EraseProof.Machine.Iface4
