import LcnfProof.Sim.AdequacyBase
import LcnfProof.Sim.Basic

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

/-- The parameters of the invariant that concern inductives: inductives known to be registered
(`lo`), the declarations of the oracle `isPropFormerType` (`decls`), and the inductives that the
code of each constant meets (`met`; they are registered once the constant is translated), and the
constructors whose registration adds their axiom (`xa`: the constructors tagged
`@[extern]` under `extern := .preferAxiom`). -/
structure InvX where
  lo : Name → Prop
  decls : List ConstantInfo
  met : Name → Name → Prop
  xa : Name → Prop

variable {tc : TravCtx} {pc : PureCtx} {K : Name → Prop} {GD : Name → GlobalDecl → Prop}
  {P0 : Name → Prop} {X : InvX} {ic : Bool}

theorem knOf_spec {fix : Std.HashMap Name FVarId} {n : Name} {s h s'}
    (hr : Runs tc pc (knOf fix n : EraseT LcnfPureM LBTerm) s h s') :
    s' = s ∧ ((∃ x, fix[n]? = some x ∧ h = .fvar x) ∨
      (fix[n]? = none ∧ ∃ kn, s.constants[n]? = some kn ∧ h = .const kn)) := by
  unfold knOf at hr
  split at hr
  · obtain ⟨rfl, rfl⟩ := hr.pure; exact ⟨rfl, .inl ⟨_, by assumption, rfl⟩⟩
  · obtain ⟨st, s1, hg, hr2⟩ := hr.bind
    obtain ⟨rfl, rfl⟩ := hg.get
    split at hr2
    · obtain ⟨rfl, rfl⟩ := hr2.pure
      refine ⟨rfl, .inr ⟨?_, _, by assumption, rfl⟩⟩
      rename_i hfix _ _ _
      cases hx : fix[n]? with
      | none => rfl
      | some x => exact absurd hx (hfix x)
    · exact hr2.error.elim

/-- A literal that `primInt` translates is below `natBound`. -/
theorem lt_natBound_of_le_max {n : Nat} (h : n ≤ machineMaxLiteral) : n < natBound := by
  unfold machineMaxLiteral at h; unfold natBound; omega

theorem primInt_spec {n : Nat} {s h s'}
    (hr : Runs tc pc (primInt n : EraseT LcnfPureM LBTerm) s h s') :
    s' = s ∧ n ≤ machineMaxLiteral ∧ h = natTerm n := by
  unfold primInt at hr
  split at hr
  · rename_i t ht
    obtain ⟨rfl, rfl⟩ := hr.pure
    unfold primIntOfNat? at ht
    split at ht
    · cases ht
      rename_i hle
      exact ⟨rfl, hle, by rw [natTerm_lt (lt_natBound_of_le_max hle)]; simp [BitVec.ofNatLT_eq_ofNat]⟩
    · cases ht
  · exact hr.error.elim


/-- `natLitM` gives the translation of a literal, at every depth of the split, and leaves the state. `hH`: what `knOf` finds for `Nat.add` and
`Nat.shiftLeft` is a head of the builtin. -/
theorem natLitM_spec {Γ : Ctx} {fix : Std.HashMap Name FVarId} {s : ErasureState}
    (hH : ∀ c ∈ builtinNames, ∀ b, ((∃ x, fix[c]? = some x ∧ b = .fvar x) ∨
      (fix[c]? = none ∧ ∃ kn, s.constants[c]? = some kn ∧ b = .const kn)) → Γ.H c b) :
    ∀ (n : Nat) {t s'}, Runs tc pc (natLitM fix n : EraseT LcnfPureM LBTerm) s t s' → s' = s ∧ NatLitT Γ n t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t s' hr
    unfold natLitM at hr
    split at hr
    · obtain ⟨rfl, hn, rfl⟩ := primInt_spec hr
      exact ⟨rfl, .small hn⟩
    · rename_i hgt
      obtain ⟨b6, s6, h6, k6⟩ := hr.bind
      obtain ⟨rfl, hk6⟩ := knOf_spec h6
      obtain ⟨b7, s7, h7, k7⟩ := k6.bind
      obtain ⟨rfl, hk7⟩ := knOf_spec h7
      obtain ⟨b8, s8, h8, k8⟩ := k7.bind
      obtain ⟨rfl, hhi⟩ := ih _ (by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_self (by unfold machineMaxLiteral at hgt; omega) (by unfold natLimbBits; decide)) h8
      obtain ⟨b9, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, -, rfl⟩ := primInt_spec h9
      obtain ⟨b10, s10, h10, k10⟩ := k9.bind
      obtain ⟨rfl, -, rfl⟩ := primInt_spec h10
      obtain ⟨rfl, rfl⟩ := k10.pure
      exact ⟨rfl, .split (hH _ (by simp [builtinNames]) _ hk6) (hH _ (by simp [builtinNames]) _ hk7) hhi⟩

theorem Runs.mapM {α β} {f : α → EraseT LcnfPureM β} (P : ErasureState → Prop)
    (Q : α → β → Prop) : ∀ (l : List α) {s bs s'},
    (∀ a ∈ l, ∀ s b s', P s → Runs tc pc (f a) s b s' → P s' ∧ Q a b) →
    Runs tc pc (l.mapM f) s bs s' → P s → P s' ∧ List.Forall₂ Q l bs
  | [], s, bs, s', _, hr, hP => by
    obtain ⟨rfl, rfl⟩ := hr.pure; exact ⟨hP, .nil⟩
  | a :: l, s, bs, s', hf, hr, hP => by
    rw [List.mapM_cons] at hr
    obtain ⟨b, s1, h1, hr⟩ := hr.bind
    obtain ⟨bs', s2, h2, hr⟩ := hr.bind
    obtain ⟨rfl, rfl⟩ := hr.pure
    obtain ⟨hP1, hQ⟩ := hf a (.head _) _ _ _ hP h1
    obtain ⟨hP2, hQs⟩ := Runs.mapM P Q l (fun a ha => hf a (.tail _ ha)) h2 hP1
    exact ⟨hP2, .cons hQ hQs⟩

/-- `Runs.mapM` with an invariant indexed by the elements already processed. -/
theorem Runs.mapM_pre {α β} {f : α → EraseT LcnfPureM β} (P : List α → ErasureState → Prop)
    (Q : α → β → Prop) : ∀ (l pre : List α) {s bs s'},
    (∀ a ∈ l, ∀ pre s b s', P pre s → Runs tc pc (f a) s b s' → P (pre ++ [a]) s' ∧ Q a b) →
    Runs tc pc (l.mapM f) s bs s' → P pre s → P (pre ++ l) s' ∧ List.Forall₂ Q l bs
  | [], pre, s, bs, s', _, hr, hP => by
    obtain ⟨rfl, rfl⟩ := hr.pure; exact ⟨by simpa using hP, .nil⟩
  | a :: l, pre, s, bs, s', hf, hr, hP => by
    rw [List.mapM_cons] at hr
    obtain ⟨b, s1, h1, hr⟩ := hr.bind
    obtain ⟨bs', s2, h2, hr⟩ := hr.bind
    obtain ⟨rfl, rfl⟩ := hr.pure
    obtain ⟨hP1, hQ⟩ := hf a (.head _) _ _ _ _ hP h1
    obtain ⟨hP2, hQs⟩ := Runs.mapM_pre P Q l (pre ++ [a]) (fun a ha => hf a (.tail _ ha)) h2 hP1
    exact ⟨by simpa using hP2, .cons hQ hQs⟩

theorem getConst_spec {n : Name} {s c s'}
    (hr : Runs tc pc (getConst n : EraseT LcnfPureM ConstantInfo) s c s') :
    findConst pc.decls n = some c ∧ s' = s := by
  unfold getConst at hr
  obtain ⟨a, s1, h1, k1⟩ := hr.bind
  obtain ⟨rfl, rfl⟩ := h1.find
  split at k1
  · obtain ⟨rfl, rfl⟩ := k1.pure; exact ⟨by assumption, rfl⟩
  · obtain ⟨ls, ls', k1⟩ := k1; cases k1

theorem getOrFail_spec {α} [Inhabited α] {o : Option α} {msg : String} {s a s'}
    (hr : Runs tc pc (getOrFail o msg : EraseT LcnfPureM α) s a s') : o = some a ∧ s' = s := by
  unfold getOrFail at hr
  split at hr
  · obtain ⟨rfl, rfl⟩ := hr.pure; exact ⟨rfl, rfl⟩
  · exact hr.fail.elim

theorem Runs.log {msg : String} {s a s'}
    (h : Runs tc pc (Backend.log (m := LcnfPureM) msg : EraseT LcnfPureM Unit) s a s') : s' = s := by
  obtain ⟨ls, ls', h⟩ := h
  cases h; rfl

theorem Runs.isPropFormerType {e : Expr} {s a s'}
    (h : Runs tc pc (Backend.isPropFormerType (m := LcnfPureM) e : EraseT LcnfPureM Bool) s a s') :
    s' = s := (Runs.lift h).1

theorem Runs.isPropFormerType_val {e : Expr} {s a s'}
    (h : Runs tc pc (Backend.isPropFormerType (m := LcnfPureM) e : EraseT LcnfPureM Bool) s a s') :
    Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] e = .ok a := by
  obtain ⟨-, ls, ls', hy⟩ := Runs.lift h
  change liftPure (PureM.isPropFormerType e) pc ls = _ at hy
  unfold liftPure at hy
  split at hy
  · rename_i b ps heq
    cases hy
    change (match Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] e with
      | .ok b => (Pure.pure b : PureM Bool)
      | .error err => throw err) pc _ = _ at heq
    rcases hp : Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] e with err | b' <;>
      rw [hp] at heq <;> cases heq
    rfl
  · cases hy

/-! ## The invariant of the translation state -/

/-- The number of fields of a constructor. -/
def ctorFields (F : Name → Option ConstantInfo) (c : Name) : Nat :=
  match F c with
  | some (.ctorInfo ci) => ci.numFields
  | _ => 0

/-- The λ□ inductive of an inductive name, as `ctorTab` computes it. -/
def indIdOf (F : Name → Option ConstantInfo) (n : Name) : Option InductiveId :=
  match F n with
  | some (.inductInfo iv) => some ⟨mutualBlockKername iv.all, iv.all.idxOf n⟩
  | _ => none

/-- The argument masks of an inductive with every field kept. -/
def masksOf (F : Name → Option ConstantInfo) (n : Name) : Option InductiveArgMasks :=
  match F n with
  | some (.inductInfo iv) => some (iv.ctors.map fun c => Array.replicate (ctorFields F c) .keep)
  | _ => none

/-- The λ□ block `mib` describes the mutual block `all`: the parameters, for each member the
numbers of fields of its constructors (every field kept), and `propositional` as the oracle
`isPropFormerType` computes it on the member's type. -/
def BlockOk (F : Name → Option ConstantInfo) (decls : List ConstantInfo) (all : List Name)
    (mib : MutualInductiveBody) : Prop :=
  ∀ (idx : Nat) (n : Name) (iv : InductiveVal), all[idx]? = some n →
    F n = some (.inductInfo iv) → mib.npars = iv.numParams ∧ ∃ oib : OneInductiveBody, mib.bodies[idx]? = some oib ∧
      oib.ctors.map (·.nargs) = iv.ctors.map (ctorFields F) ∧
      Pure.isPropFormerType ⟨decls⟩ oracleFuel [] iv.type = .ok oib.propositional

/-- The inductive `n` is registered in the state `s`. -/
def Reg (s : ErasureState) (n : Name) : Prop := ∃ p, s.inductives[n]? = some p

/-- The invariant of the state: every constant is translated to its own kername, and every
registered inductive has the λ□ identifier of `ctorTab` and masks that keep every field, and its
block is in the environment. -/
structure Inv (F : Name → Option ConstantInfo) (K : Name → Prop) (GD : Name → GlobalDecl → Prop)
    (P0 : Name → Prop) (X : InvX) (s : ErasureState) : Prop where
  const : ∀ n kn, s.constants[n]? = some kn → kn = toKername n
  /-- The translated constants satisfy `K` (in the proof of the main theorem: they are the
  constants of the components translated so far, or constructors). -/
  keys : ∀ n kn, s.constants[n]? = some kn → K n
  ind : ∀ n p, s.inductives[n]? = some p → indIdOf F n = some p.1 ∧ masksOf F n = some p.2
  /-- Every entry of the environment is a mutual block, with a content that `BlockOk`
  describes, or the entry of a translated constant `n`, with a content that `GD n` describes. -/
  gd : ∀ e ∈ s.gdecls, (∃ n iv mib, F n = some (.inductInfo iv) ∧
      e = (mutualBlockKername iv.all, .inductiveDecl mib) ∧ BlockOk F X.decls iv.all mib) ∨
    (∃ n, K n ∧ e.1 = toKername n ∧ GD n e.2)
  /-- Every translated constant has an entry. -/
  ex : ∀ (n : Name) (kn : Kername), s.constants[n]? = some kn →
    ∃ cb : ConstantBody, (kn, GlobalDecl.constantDecl cb) ∈ s.gdecls
  /-- The constants of `P0` are translated. -/
  pres : ∀ n, P0 n → ∃ kn, s.constants[n]? = some kn
  /-- The block of a registered inductive is in the environment. -/
  blkIn : ∀ n p, s.inductives[n]? = some p → ∀ iv, F n = some (.inductInfo iv) →
    ∃ mib, (mutualBlockKername iv.all, GlobalDecl.inductiveDecl mib) ∈ s.gdecls
  /-- The inductives of `X.lo` are registered. -/
  lo : ∀ n, X.lo n → Reg s n
  /-- The inductives that the code of a translated constant meets are registered. -/
  met : ∀ m kn, s.constants[m]? = some kn → ∀ n, X.met m n → Reg s n
  /-- The constructors of `X.xa` of a registered inductive are translated
  (`register_inductive` adds their axioms). -/
  xreg : ∀ n p, s.inductives[n]? = some p → ∀ iv, F n = some (.inductInfo iv) →
    ∀ c ∈ iv.ctors, X.xa c → ∃ kn, s.constants[c]? = some kn

/-- Every registered inductive may be added to `X.lo`. -/
theorem Inv.withReg {F} {s : ErasureState} (hI : Inv F K GD P0 X s) (L : Name → Prop)
    (hL : ∀ n, L n → Reg s n) : Inv F K GD P0 ⟨fun n => X.lo n ∨ L n, X.decls, X.met, X.xa⟩ s :=
  ⟨hI.const, hI.keys, hI.ind, hI.gd, hI.ex, hI.pres, hI.blkIn,
    fun n h => h.elim (hI.lo n) (hL n), hI.met, hI.xreg⟩

/-- `X.lo` and `X.met` may be weakened. -/
theorem Inv.weakLo {F} {X' : InvX} {s : ErasureState} (hI : Inv F K GD P0 X' s)
    (hd : X'.decls = X.decls) (hl : ∀ n, X.lo n → X'.lo n)
    (hm : ∀ m n, X.met m n → X'.met m n) (hxa : ∀ c, X.xa c → X'.xa c) : Inv F K GD P0 X s :=
  ⟨hI.const, hI.keys, hI.ind, hd ▸ hI.gd, hI.ex, hI.pres, hI.blkIn, fun n h => hI.lo n (hl n h),
    fun m kn h n hn => hI.met m kn h n (hm m n hn),
    fun n p hn iv hiv c hc hx => hI.xreg n p hn iv hiv c hc (hxa c hx)⟩

/-- The registered inductives stay registered across a run that keeps the invariant for every
`X.lo`. -/
theorem Inv.reg_mono {F} {s s' : ErasureState} (hI : Inv F K GD P0 X s)
    (hrun : ∀ X' : InvX, X'.decls = X.decls → X'.met = X.met → X'.xa = X.xa →
      Inv F K GD P0 X' s → Inv F K GD P0 X' s')
    {n : Name} (hn : Reg s n) : Reg s' n :=
  (hrun ⟨fun m => X.lo m ∨ m = n, X.decls, X.met, X.xa⟩ rfl rfl rfl
    (hI.withReg (fun m => m = n) (fun m h => h ▸ hn))).lo n (Or.inr rfl)

/-- The mutual blocks of the environment are consistent: an inductive is in its own block, the
block has no repetition, every member has the same block and the same number of parameters, and
two blocks with the same kername are the same block (`toKername` is not injective). -/
def BlocksOk (F : Name → Option ConstantInfo) : Prop :=
  ∀ n iv, F n = some (.inductInfo iv) → iv.all.Nodup ∧ n ∈ iv.all ∧
    (∀ m iv', m ∈ iv.all → F m = some (.inductInfo iv') →
      iv'.all = iv.all ∧ iv'.numParams = iv.numParams) ∧
    (∀ m iv', F m = some (.inductInfo iv') →
      mutualBlockKername iv'.all = mutualBlockKername iv.all → iv'.all = iv.all)

theorem modPath_beq_self : ∀ m : ModPath, (m == m) = true
  | .MPfile dp => by
    show instBEqModPath.beq (ModPath.MPfile dp) (ModPath.MPfile dp) = true
    unfold instBEqModPath.beq
    simp
  | .MPdot m i => by
    have : instBEqModPath.beq m m = true := modPath_beq_self m
    show instBEqModPath.beq (m.MPdot i) (m.MPdot i) = true
    unfold instBEqModPath.beq
    simp [this]
theorem kername_beq_self (k : Kername) : (k == k) = true := by
  cases k
  show instBEqKername.beq _ _ = true
  unfold instBEqKername.beq
  simp [modPath_beq_self]

theorem modPath_eq_of_beq : ∀ {m m' : ModPath}, (m == m') = true → m = m'
  | .MPfile a, .MPfile b, h => by
    change instBEqModPath.beq _ _ = true at h
    unfold instBEqModPath.beq at h
    simp at h; rw [h]
  | .MPdot m i, .MPdot m' i', h => by
    change instBEqModPath.beq _ _ = true at h
    unfold instBEqModPath.beq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have := modPath_eq_of_beq (m := m) (m' := m') h.1
    rw [this, h.2]
  | .MPfile a, .MPdot m i, h => by
    change instBEqModPath.beq _ _ = true at h
    unfold instBEqModPath.beq at h
    simp at h
  | .MPdot m i, .MPfile a, h => by
    change instBEqModPath.beq _ _ = true at h
    unfold instBEqModPath.beq at h
    simp at h
theorem kername_eq_of_beq {k k' : Kername} (h : (k == k') = true) : k = k' := by
  cases k; cases k'
  change instBEqKername.beq _ _ = true at h
  unfold instBEqKername.beq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [modPath_eq_of_beq h.1, h.2]

theorem kername_beq_false {k k' : Kername} (h : k ≠ k') : (k == k') = false := by
  cases hb : (k == k')
  · rfl
  · exact absurd (kername_eq_of_beq hb) h

theorem Inv.addConst {F} {s s' : ErasureState} (hI : Inv F K GD P0 X s) {n : Name} {cb : ConstantBody}
    (hK : K n) (hG : GD n (.constantDecl cb)) (hmet : ∀ m, X.met n m → Reg s m)
    (hc : s'.constants = s.constants.insert n (toKername n)) (hi : s'.inductives = s.inductives)
    (hg : s'.gdecls = (toKername n, .constantDecl cb) :: s.gdecls) : Inv F K GD P0 X s' := by
  refine ⟨fun m kn hm => ?_, fun m kn hm => ?_, fun m p hm => hI.ind m p (hi ▸ hm),
    fun e he => ?_, fun m kn hm => ?_, fun m hm => ?_, fun m p hm iv hiv => ?_,
    fun m hm => by unfold Reg; rw [hi]; exact hI.lo m hm, fun m kn hm j hj => ?_,
    fun m p hm iv hiv c hc' hx => ?_⟩
  · rw [hc] at hm
    simp only [Erasure.AssocMap.getElem?_insert] at hm
    split at hm
    · cases hm; rename_i h; simp at h; subst h; rfl
    · exact hI.const m kn hm
  · rw [hc] at hm
    simp only [Erasure.AssocMap.getElem?_insert] at hm
    split at hm
    · rename_i h; simp at h; subst h; exact hK
    · exact hI.keys m kn hm
  · rw [hg] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact .inr ⟨n, hK, rfl, hG⟩
    · exact hI.gd e he
  · rw [hg]
    rw [hc] at hm
    simp only [Erasure.AssocMap.getElem?_insert] at hm
    split at hm
    · cases hm; exact ⟨cb, .head _⟩
    · obtain ⟨cb', h'⟩ := hI.ex m kn hm
      exact ⟨cb', .tail _ h'⟩
  · rw [hc, Erasure.AssocMap.getElem?_insert]
    split
    · exact ⟨_, rfl⟩
    · exact hI.pres m hm
  · obtain ⟨mib, h⟩ := hI.blkIn m p (hi ▸ hm) iv hiv
    exact ⟨mib, hg ▸ .tail _ h⟩
  · unfold Reg; rw [hi]
    rw [hc] at hm
    simp only [Erasure.AssocMap.getElem?_insert] at hm
    split at hm
    · rename_i h; simp at h; subst h; exact hmet j hj
    · exact hI.met m kn hm j hj
  · obtain ⟨kn, h⟩ := hI.xreg m p (hi ▸ hm) iv hiv c hc' hx
    rw [hc, Erasure.AssocMap.getElem?_insert]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨kn, h⟩

theorem addAxiom_spec {F} {n : Name} {s a s'} (hI : Inv F K GD P0 X s) (hK : K n)
    (hG : GD n (.constantDecl ⟨none⟩)) (hmet : ∀ m, X.met n m → Reg s m)
    (hr : Runs tc pc (addAxiom n : EraseT LcnfPureM Unit) s a s') : Inv F K GD P0 X s' := by
  unfold addAxiom at hr
  obtain ⟨st, s1, h1, k1⟩ := hr.bind
  obtain ⟨rfl, rfl⟩ := h1.get
  dsimp only at k1
  split at k1
  · obtain ⟨u, s2, h2, k2⟩ := k1.bind
    exact h2.fail.elim
  · rw [k1.modify]
    exact hI.addConst hK hG hmet rfl rfl rfl

/-- The run of `addAxiom n`: `n` was not translated, and the state gains its constant and its
axiom entry. -/
theorem addAxiom_run {n : Name} {s a s'}
    (hr : Runs tc pc (addAxiom n : EraseT LcnfPureM Unit) s a s') :
    s.constants.contains n = false ∧
    s' = { s with constants := s.constants.insert n (toKername n),
                  gdecls := (toKername n, .constantDecl ⟨none⟩) :: s.gdecls } := by
  unfold addAxiom at hr
  obtain ⟨st, s1, h1, k1⟩ := hr.bind
  obtain ⟨rfl, rfl⟩ := h1.get
  dsimp only at k1
  split at k1
  · obtain ⟨u, s2, h2, k2⟩ := k1.bind
    exact h2.fail.elim
  · rename_i hc
    refine ⟨by simpa using hc, ?_⟩
    rw [k1.modify]

/-- The step of `register_inductive` at a constructor: the state is unchanged, or, for a
constructor tagged `@[extern]` (under `extern := .preferAxiom`), `addAxiom` adds its
axiom. -/
theorem register_ctor_step {F} (hF : F = findConst pc.decls)
    (hcfg : tc.config.remove_irrel_constr_args = false) (ind_name ctor_name : Name) {s r s'}
    (hr : Runs tc pc (do
      let __do_lift ← liftM (Backend.isExtern (m := LcnfPureM) ctor_name)
      let __do_lift_1 ← read
      have __do_jp : Unit → EraseT LcnfPureM (ConstructorBody × ConstructorArgMask) :=
        fun __r => do
        let __x ← getConst ctor_name
        match __x with
          | ConstantInfo.ctorInfo ci => do
            let __do_lift ← read
            have __do_jp :
              ConstructorArgMask → EraseT LcnfPureM (ConstructorBody × ConstructorArgMask) :=
              fun argmask =>
              have nargs := Array.count ConstructorArgRelevance.keep argmask;
              pure ({ name := nameToString ctor_name, nargs := nargs }, argmask)
            if __do_lift.config.remove_irrel_constr_args = true then do
                let __do_lift ← read
                let argmask ← liftM (Backend.argMask (m := LcnfPureM) __do_lift.lctx ci)
                __do_jp argmask
              else do
                let argmask ← pure (Array.replicate ci.numFields ConstructorArgRelevance.keep)
                __do_jp argmask
          | x =>
            liftM
              (Backend.fail (m := LcnfPureM)
                (toString "register_inductive: " ++ toString ctor_name ++
                  toString " is not a constructor"))
      if (__do_lift && __do_lift_1.config.extern == Config.Extern.preferAxiom) = true then do
          liftM
              (Backend.log (m := LcnfPureM)
                (toString "Constructor " ++ toString ctor_name ++ toString " of type " ++
                    toString ind_name ++
                  toString " is marked @[extern], emitting axiom."))
          let __r ← addAxiom ctor_name
          __do_jp __r
        else __do_jp ()) s r s') :
    (s' = s ∧ (pc.view.isExtern ctor_name && tc.config.extern == .preferAxiom) = false ∨
      pc.view.isExtern ctor_name = true ∧
      Runs tc pc (addAxiom ctor_name : EraseT LcnfPureM Unit) s () s') ∧
      r.1.nargs = ctorFields F ctor_name ∧
      r.2 = Array.replicate (ctorFields F ctor_name) .keep := by
  obtain ⟨b1, s1, h1, k1⟩ := hr.bind
  obtain ⟨hb1, rfl⟩ := h1.isExtern
  obtain ⟨b2, s2, h2, k2⟩ := k1.bind
  obtain ⟨hb2, rfl⟩ := h2.read
  rw [hb2, hb1] at k2
  have hjp : ∀ s0 r0 s0', Runs tc pc (do
        let __x ← getConst ctor_name
        match __x with
          | ConstantInfo.ctorInfo ci => do
            let __do_lift ← read
            have __do_jp :
              ConstructorArgMask → EraseT LcnfPureM (ConstructorBody × ConstructorArgMask) :=
              fun argmask =>
              have nargs := Array.count ConstructorArgRelevance.keep argmask;
              pure ({ name := nameToString ctor_name, nargs := nargs }, argmask)
            if __do_lift.config.remove_irrel_constr_args = true then do
                let __do_lift ← read
                let argmask ← liftM (Backend.argMask (m := LcnfPureM) __do_lift.lctx ci)
                __do_jp argmask
              else do
                let argmask ← pure (Array.replicate ci.numFields ConstructorArgRelevance.keep)
                __do_jp argmask
          | x =>
            liftM
              (Backend.fail (m := LcnfPureM)
                (toString "register_inductive: " ++ toString ctor_name ++
                  toString " is not a constructor"))) s0 r0 s0' →
      s0' = s0 ∧ r0.1.nargs = ctorFields F ctor_name ∧
        r0.2 = Array.replicate (ctorFields F ctor_name) .keep := by
    intro s0 r0 s0' h0
    obtain ⟨c, s3, h3, k3⟩ := h0.bind
    obtain ⟨hc, rfl⟩ := getConst_spec h3
    split at k3
    · rename_i ci
      obtain ⟨b4, s4, h4, k4⟩ := k3.bind
      obtain ⟨hb4, rfl⟩ := h4.read
      rw [hb4] at k4
      dsimp only at k4
      rw [hcfg] at k4
      obtain ⟨b5, s5, h5, k5⟩ := k4.bind
      obtain ⟨rfl, rfl⟩ := h5.pure
      obtain ⟨rfl, rfl⟩ := k5.pure
      refine ⟨rfl, ?_, ?_⟩
      · simp only [ctorFields, hF, hc]
        rw [Array.count_eq_countP, ← Array.countP_toList, Array.toList_replicate,
          List.countP_replicate]
        simp [show (ConstructorArgRelevance.keep == ConstructorArgRelevance.keep) = true by decide]
      · simp only [ctorFields, hF, hc]
    · exact k3.fail.elim
  dsimp only at k2
  split at k2
  · rename_i hx
    obtain ⟨u, s3, h3, k3⟩ := k2.bind
    have := h3.log; subst this
    obtain ⟨u2, s4, h4, k4⟩ := k3.bind
    obtain ⟨e1, e2, e3⟩ := hjp _ _ _ k4
    subst e1
    refine ⟨.inr ⟨?_, h4⟩, e2, e3⟩
    simp only [Bool.and_eq_true] at hx
    exact hx.1
  · rename_i hx
    obtain ⟨e1, e2, e3⟩ := hjp _ _ _ k2
    exact ⟨.inl ⟨e1, by simpa using hx⟩, e2, e3⟩

theorem unzip_snd_of_forall₂ {α β γ} {g : α → γ} :
    ∀ {l : List α} {ps : List (β × γ)}, List.Forall₂ (fun a p => p.2 = g a) l ps →
    ps.unzip.2 = l.map g
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [List.unzip_cons, List.map_cons, unzip_snd_of_forall₂ hs, h]

theorem unzip_fst_of_forall₂ {α β γ δ} {f : β → δ} {g : α → δ} :
    ∀ {l : List α} {ps : List (β × γ)}, List.Forall₂ (fun a p => f p.1 = g a) l ps →
    ps.unzip.1.map f = l.map g
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [List.unzip_cons, List.map_cons, unzip_fst_of_forall₂ hs, h]

theorem forall₂_imp {α β} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons r rs => .cons (h _ _ r) (forall₂_imp h rs)

theorem forall₂_getElem? {α β} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ {k : Nat} {a : α}, l₁[k]? = some a → ∃ b, l₂[k]? = some b ∧ R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons h _, 0, _, ha => by simp at ha; subst ha; exact ⟨_, rfl, h⟩
  | _, _, .cons _ hs, k + 1, _, ha => by simpa using forall₂_getElem? hs (by simpa using ha)

theorem modify_prop_pure {β} {f : ErasureState → ErasureState} {e : Expr} {g : Bool → β} {s b s'}
    (h : Runs tc pc (do
      modify f
      let p ← liftM (Backend.isPropFormerType (m := LcnfPureM) e)
      pure (g p) : EraseT LcnfPureM β) s b s') :
    s' = f s ∧ ∃ p, Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] e = .ok p ∧ b = g p := by
  obtain ⟨u, s6, h6, k6⟩ := h.bind
  have := h6.modify; subst this
  obtain ⟨b7, s7, h7, k7⟩ := k6.bind
  have hv := h7.isPropFormerType_val
  have := h7.isPropFormerType; subst this
  obtain ⟨rfl, rfl⟩ := k7.pure
  exact ⟨rfl, _, hv, rfl⟩

/-- `c` is a constructor tagged `@[extern]`: under `extern := .preferAxiom`
`register_inductive` adds its axiom and `ctorTerm` applies that axiom. -/
def ExtC (pc : PureCtx) (c : Name) : Prop :=
  ∃ ci, findConst pc.decls c = some (.ctorInfo ci) ∧ pc.view.isExtern c = true

/-- The registration of an inductive keeps the invariant and registers it. Its constructors
tagged `@[extern]` (`ExtC`) become axioms (`hxK`: they are keys of the invariant with an axiom
entry, and no code is attached to them). -/
theorem register_spec {F} (hF : F = findConst pc.decls) (hX : X.decls = pc.decls) (hB : BlocksOk F)
    (hcfg : tc.config.remove_irrel_constr_args = false)
    (hpa : tc.config.extern = .preferAxiom) (hxa : ∀ c, X.xa c → ExtC pc c)
    (hctors : ∀ n inf, F n = some (.inductInfo inf) → ∀ c ∈ inf.ctors,
      ∃ ci, F c = some (.ctorInfo ci))
    (hxK : ∀ c, ExtC pc c → K c ∧ GD c (.constantDecl ⟨none⟩) ∧ ∀ m, ¬ X.met c m)
    (iv : InductiveVal)
    (hiv : F iv.name = some (.inductInfo iv)) {s r s'} (hI : Inv F K GD P0 X s)
    (hr : Runs tc pc (register_inductive iv : EraseT LcnfPureM _) s r s') :
    Inv F K GD P0 X s' ∧ indIdOf F iv.name = some r.1 ∧ masksOf F iv.name = some r.2 ∧
      Reg s' iv.name := by
  unfold register_inductive at hr
  obtain ⟨st, s1, h1, k1⟩ := hr.bind
  obtain ⟨rfl, hs1⟩ := h1.get
  subst s1
  split at k1
  · obtain ⟨rfl, rfl⟩ := k1.pure
    rename_i iid h
    rw [Erasure.AssocMap.get?_eq_getElem?] at h
    exact ⟨hI, (hI.ind _ _ h).1, (hI.ind _ _ h).2, _, h⟩
  · dsimp only at k1
    obtain ⟨bodies, s2, h2, k2⟩ := k1.bind
    obtain ⟨hnd, -, hall, hkd⟩ := hB _ _ hiv
    let LI : ErasureState → Prop := fun (s' : ErasureState) =>
      (∀ (n : Name) (kn : Kername), s'.constants[n]? = some kn →
        st.constants[n]? = some kn ∨ (ExtC pc n ∧ kn = toKername n)) ∧
      (∀ (n : Name) (kn : Kername), st.constants[n]? = some kn → s'.constants[n]? = some kn) ∧
      (∀ e ∈ s'.gdecls, e ∈ st.gdecls ∨ ∃ n, ExtC pc n ∧ e = (toKername n, .constantDecl ⟨none⟩)) ∧
      (∀ e ∈ st.gdecls, e ∈ s'.gdecls) ∧
      (∀ (n : Name) (kn : Kername), s'.constants[n]? = some kn →
        ∃ cb, (kn, GlobalDecl.constantDecl cb) ∈ s'.gdecls) ∧
      (∀ n, Reg st n → Reg s' n) ∧
      (∀ n p, s'.inductives[n]? = some p → (Reg st n ∨ n ∈ iv.all) ∧
        indIdOf F n = some p.1 ∧ masksOf F n = some p.2) ∧
      ∀ n p, s'.inductives[n]? = some p → Reg st n ∨ ∀ inf, F n = some (.inductInfo inf) →
        ∀ c ∈ inf.ctors, X.xa c → ∃ kn, s'.constants[c]? = some kn
    have hax : ∀ (s0 : ErasureState) (c : Name), LI s0 → ExtC pc c →
        s0.constants.contains c = false →
        LI { s0 with constants := s0.constants.insert c (toKername c),
                     gdecls := (toKername c, .constantDecl ⟨none⟩) :: s0.gdecls } := by
      intro s0 c ⟨hA, hB', hC, hD, hE', hF', hG', hH'⟩ hxc hnc
      refine ⟨fun n kn hn => ?_, fun n kn hn => ?_, fun e he => ?_,
        fun e he => .tail _ (hD e he), fun n kn hn => ?_, hF', hG', fun n p hn => ?_⟩
      · simp only [Erasure.AssocMap.getElem?_insert] at hn
        split at hn
        · cases hn; rename_i h; simp at h; subst h; exact .inr ⟨hxc, rfl⟩
        · exact hA n kn hn
      · have h0 := hB' n kn hn
        simp only [Erasure.AssocMap.getElem?_insert]
        split
        · rename_i h; simp at h; subst h
          rw [Erasure.AssocMap.contains_eq_isSome_getElem?, h0] at hnc
          cases hnc
        · exact h0
      · rcases List.mem_cons.mp he with rfl | he
        · exact .inr ⟨c, hxc, rfl⟩
        · exact hC e he
      · simp only [Erasure.AssocMap.getElem?_insert] at hn
        split at hn
        · cases hn; exact ⟨_, .head _⟩
        · obtain ⟨cb, h⟩ := hE' n kn hn
          exact ⟨cb, .tail _ h⟩
      · rcases hH' n p hn with h | h
        · exact .inl h
        · refine .inr fun inf hinf c' hc' hx => ?_
          obtain ⟨kn, hk⟩ := h inf hinf c' hc' hx
          simp only [Erasure.AssocMap.getElem?_insert]
          split
          · exact ⟨_, rfl⟩
          · exact ⟨kn, hk⟩
    let BQ : Name × Nat → OneInductiveBody → Prop := fun a b =>
      ∃ inf, F a.1 = some (.inductInfo inf) ∧
        b.ctors.map (·.nargs) = inf.ctors.map (ctorFields F) ∧
        Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] inf.type = .ok b.propositional
    have hLQ : LI s2 ∧ List.Forall₂ BQ iv.all.zipIdx bodies := by
      refine Runs.mapM LI BQ _ (fun a ha s0 b s0' hP h => ?_) h2
        ⟨fun n kn h => .inl h, fun n kn h => h, fun e he => .inl he, fun e he => he, hI.ex,
          fun n h => h, fun n p h => ⟨.inl ⟨p, h⟩, hI.ind n p h⟩, fun n p h => .inl ⟨p, h⟩⟩
      obtain ⟨ind_name, idx⟩ := a
      dsimp only at h
      obtain ⟨c, s3, h3, k3⟩ := h.bind
      obtain ⟨hc, hs3⟩ := getConst_spec h3
      subst s3
      split at k3
      · rename_i inf
        obtain ⟨ps, s4, h4, k4⟩ := k3.bind
        obtain ⟨⟨hL4, hpre4⟩, hQ⟩ := Runs.mapM_pre
          (fun pre s0 => LI s0 ∧ ∀ c ∈ pre, X.xa c → ∃ kn, s0.constants[c]? = some kn)
          (fun c (p : ConstructorBody × ConstructorArgMask) =>
            p.1.nargs = ctorFields F c ∧ p.2 = Array.replicate (ctorFields F c) .keep) _ []
          (fun a ham pre s0 b s0' ⟨hP, hpre⟩ h => by
            obtain ⟨e1, e2, e3⟩ := register_ctor_step hF hcfg ind_name a h
            refine ⟨?_, e2, e3⟩
            rcases e1 with ⟨rfl, hne⟩ | ⟨hxa', hra⟩
            · refine ⟨hP, fun c hcm hx => ?_⟩
              rcases List.mem_append.mp hcm with hcm | hcm
              · exact hpre c hcm hx
              · rw [List.mem_singleton] at hcm; subst hcm
                obtain ⟨ci, -, he⟩ := hxa c hx
                rw [he, hpa] at hne; cases hne
            · obtain ⟨hnc, rfl⟩ := addAxiom_run hra
              obtain ⟨ci, hci⟩ := hctors _ _ (hF ▸ hc) a ham
              refine ⟨hax s0 a hP ⟨ci, hF ▸ hci, hxa'⟩ hnc, fun c hcm hx => ?_⟩
              simp only [Erasure.AssocMap.getElem?_insert]
              split
              · exact ⟨_, rfl⟩
              · rename_i hne
                rcases List.mem_append.mp hcm with hcm | hcm
                · exact hpre c hcm hx
                · rw [List.mem_singleton] at hcm; subst hcm; simp at hne) h4 ⟨hP, by simp⟩
        have hmasks := unzip_snd_of_forall₂ (forall₂_imp (fun _ _ h => h.2) hQ)
        have hnargs := unzip_fst_of_forall₂ (f := (·.nargs)) (g := ctorFields F)
          (forall₂_imp (fun _ _ h => h.1) hQ)
        generalize ps.unzip = pr at k4 hmasks hnargs
        obtain ⟨ind_ctors, ind_argmasks⟩ := pr
        dsimp only at k4 hmasks hnargs
        subst hmasks
        obtain ⟨hlt0, hlt, hget⟩ := List.mem_zipIdx ha
        simp only [Nat.sub_zero, Nat.zero_add] at hget hlt
        have hmem : ind_name ∈ iv.all := hget ▸ List.getElem_mem hlt
        rw [← hF] at hc
        have hinf := (hall _ _ hmem hc).1
        have hfin : ∀ s5 s6 (b : OneInductiveBody), LI s5 →
            (∀ c ∈ inf.ctors, X.xa c → ∃ kn, s5.constants[c]? = some kn) →
            s6.constants = s5.constants →
            s6.gdecls = s5.gdecls →
            s6.inductives = s5.inductives.insert ind_name
              (⟨mutualBlockKername iv.all, idx⟩,
                inf.ctors.map fun c => Array.replicate (ctorFields F c) .keep) →
            b.ctors = ind_ctors →
            Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] inf.type = .ok b.propositional →
            LI s6 ∧ BQ (ind_name, idx) b := by
          intro s5 s6 b hL5 hX5 hc6 hg6 hi6 hbc hbp
          obtain ⟨hA5, hB5, hC5, hD5, hE5, hr5, hi5, hx5⟩ := hL5
          refine ⟨⟨fun n kn hn => hA5 n kn (hc6 ▸ hn), fun n kn hn => hc6 ▸ hB5 n kn hn,
            fun e he => hC5 e (hg6 ▸ he), fun e he => hg6 ▸ hD5 e he,
            fun n kn hn => hg6 ▸ hE5 n kn (hc6 ▸ hn), fun n hn => ?_, fun m p hm => ?_,
            fun m p hm => ?_⟩,
            ⟨inf, hc, by rw [hbc]; exact hnargs, hbp⟩⟩
          · obtain ⟨p, hp⟩ := hr5 n hn
            unfold Reg
            rw [hi6, Erasure.AssocMap.getElem?_insert]
            split
            · exact ⟨_, rfl⟩
            · exact ⟨p, hp⟩
          · rw [hi6] at hm
            simp only [Erasure.AssocMap.getElem?_insert] at hm
            split at hm
            · cases hm
              rename_i hnm
              simp only [beq_iff_eq] at hnm; subst hnm
              refine ⟨.inr hmem, ?_⟩
              simp only [indIdOf, masksOf, hc, hinf, Option.some.injEq, and_true]
              rw [hget, hnd.idxOf_getElem]
            · exact hi5 m p hm
          · rw [hi6] at hm
            simp only [Erasure.AssocMap.getElem?_insert] at hm
            split at hm
            · rename_i hnm
              simp only [beq_iff_eq] at hnm; subst hnm
              refine .inr fun inf' hinf' c hcm hx => ?_
              rw [hc] at hinf'; cases hinf'
              rw [hc6]; exact hX5 c hcm hx
            · rcases hx5 m p hm with h | h
              · exact .inl h
              · exact .inr fun inf' hinf' c hcm hx => by rw [hc6]; exact h inf' hinf' c hcm hx
        split at k4
        · obtain ⟨b5, s5, h5, k5⟩ := k4.bind
          obtain ⟨-, rfl⟩ := getOrFail_spec h5
          obtain ⟨b6, s6, h6, k6⟩ := k5.bind
          obtain ⟨rfl, rfl⟩ := h6.pure
          obtain ⟨rfl, p, hp, rfl⟩ := modify_prop_pure k6
          exact hfin _ _ _ hL4 (fun c hcm => hpre4 c (by simpa using hcm)) rfl rfl rfl rfl hp
        · obtain ⟨b6, s6, h6, k6⟩ := k4.bind
          obtain ⟨rfl, rfl⟩ := h6.pure
          obtain ⟨rfl, p, hp, rfl⟩ := modify_prop_pure k6
          exact hfin _ _ _ hL4 (fun c hcm => hpre4 c (by simpa using hcm)) rfl rfl rfl rfl hp
      · exact k3.fail.elim
    obtain ⟨⟨hA2, hB2, hC2, hD2, hE2, hreg2, hind2, hx2⟩, hQ⟩ := hLQ
    obtain ⟨u, s3, h3, k3⟩ := k2.bind
    have := h3.modify; subst this
    obtain ⟨hs, rfl⟩ := getOrFail_spec k3
    have hblock : BlockOk F X.decls iv.all { npars := iv.numParams, bodies := bodies } := by
      intro idx m ivm hm hivm
      refine ⟨((hall m ivm (List.mem_of_getElem? hm) hivm).2).symm, ?_⟩
      have hz : iv.all.zipIdx[idx]? = some (m, idx) := by
        simp [List.getElem?_zipIdx, hm]
      obtain ⟨b, hb, inf, hinf, h1, h2⟩ := forall₂_getElem? hQ hz
      rw [hinf] at hivm; cases hivm
      exact ⟨b, hb, h1, hX ▸ h2⟩
    refine ⟨⟨fun m kn hm => ?_, fun m kn hm => ?_,
      fun m p hm => (hind2 m p hm).2, fun e he => ?_, fun m kn hm => ?_,
      fun m hm => ?_, fun m p hm ivm hivm => ?_, fun m hm => hreg2 m (hI.lo m hm),
      fun m kn hm j hj => ?_, fun m p hm ivm hivm c hcm hx => ?_⟩,
      (hind2 _ _ hs).2.1, (hind2 _ _ hs).2.2, _, hs⟩
    · rcases hA2 m kn hm with h | ⟨-, rfl⟩
      · exact hI.const m kn h
      · rfl
    · rcases hA2 m kn hm with h | ⟨hx, -⟩
      · exact hI.keys m kn h
      · exact (hxK m hx).1
    · rcases List.mem_cons.mp he with rfl | he
      · exact .inl ⟨iv.name, iv, _, hiv, rfl, hblock⟩
      · rcases hC2 e he with he | ⟨n, hx, rfl⟩
        · exact hI.gd e he
        · exact .inr ⟨n, (hxK n hx).1, rfl, (hxK n hx).2.1⟩
    · obtain ⟨cb, h⟩ := hE2 m kn hm
      exact ⟨cb, .tail _ h⟩
    · obtain ⟨kn, h⟩ := hI.pres m hm
      exact ⟨kn, hB2 m kn h⟩
    · rcases (hind2 m p hm).1 with ⟨p', hp'⟩ | hmem
      · obtain ⟨mib, h⟩ := hI.blkIn m p' hp' ivm hivm
        exact ⟨mib, .tail _ (hD2 _ h)⟩
      · have := (hall m ivm hmem hivm).1
        rw [this]; exact ⟨_, .head _⟩
    · rcases hA2 m kn hm with h | ⟨hx, -⟩
      · exact hreg2 j (hI.met m kn h j hj)
      · exact ((hxK m hx).2.2 j hj).elim
    · rcases hx2 m p hm with ⟨p', hp'⟩ | h
      · obtain ⟨kn, hk⟩ := hI.xreg m p' hp' ivm hivm c hcm hx
        exact ⟨kn, hB2 c kn hk⟩
      · exact h ivm hivm c hcm hx

/-! ## Arrays and terms -/

theorem slices3 {α} (args : Array α) (a b : Nat) (h : a ≤ b) :
    args[:a].toArray ++ args[a:b].toArray ++ args[b:].toArray = args := by
  apply Array.toList_inj.mp
  simp only [Array.toList_append]
  simp only [Subarray.toList_eq_drop_take, Array.toSubarray_eq_min, Subarray.start, Subarray.stop,
    Subarray.array, Nat.zero_min, List.drop_zero, Subarray.toList_toArray]
  simp
  have e1 : min a (min b args.size) = min a args.size := by omega
  rw [e1, ← Array.length_toList, List.take_length]
  have : List.take (min a args.toList.length) args.toList =
      List.take (min a args.toList.length) (List.take (min b args.toList.length) args.toList) := by
    rw [List.take_take]; congr 1; omega
  rw [this, ← List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem filter_keep {α} (n : Nat) (arr : Array α) (h : arr.size ≤ n) :
    filter (Array.replicate n .keep) arr = arr := by
  apply Array.toList_inj.mp
  unfold filter
  rw [Array.toList_filterMap, Array.toList_zip, Array.toList_replicate]
  have : ∀ (l : List α) n, l.length ≤ n →
      List.filterMap (fun x => match x.fst with
        | ConstructorArgRelevance.erase => none
        | ConstructorArgRelevance.keep => some x.snd)
        ((List.replicate n ConstructorArgRelevance.keep).zip l) = l := by
    intro l
    induction l with
    | nil => intro n _; simp
    | cons a l ih =>
      intro n hn
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [List.replicate_succ, List.zip_cons_cons, List.filterMap_cons]
        rw [ih n (by simp at hn; omega)]
  exact this _ _ (by simpa using h)

theorem mkApps_eq (f : LBTerm) (a : Array LBTerm) :
    FromLCNF.mkApps f a = EraseProof.mkApps f a.toList := by
  unfold FromLCNF.mkApps
  rw [← Array.foldl_toList]
  generalize a.toList = l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => exact ih _

theorem argTerm_eq (a : Arg .pure) : argTerm a = argT a := by cases a <;> rfl

theorem map_argTerm (args : Array (Arg .pure)) : (args.map argTerm).toList = argsT args := by
  simp [argsT, Array.toList_map, funext argTerm_eq]

theorem findConst_name {decls : List ConstantInfo} {n : Name} {ci : ConstantInfo}
    (h : findConst decls n = some ci) : ci.name = n := by
  unfold findConst at h
  have := List.find?_some h
  simpa using this

/-! ## Well-formedness of the environment and of the code -/

/-- What the adequacy proof needs of the environment `pc`: consistent mutual blocks, constructors
at their index in their inductive with its parameters, `Nat.zero` and `Nat.succ` as Lean declares
them, and every constructor tagged `@[extern]` in `Xc` (the extern constructors
that the translation emits as realised axioms; `EnvWf pc` is the instance at `noX`, no constructor
tagged `@[extern]`). -/
structure EnvWfX (pc : PureCtx) (Xc : Name → Prop) : Prop where
  blocks : BlocksOk (findConst pc.decls)
  ctor : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → ∃ iv,
    findConst pc.decls ci.induct = some (.inductInfo iv) ∧ iv.ctors[ci.cidx]? = some c ∧
    ci.numParams = iv.numParams
  ctors : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.numCtors = iv.ctors.length ∧
    ∀ c ∈ iv.ctors, ∃ ci, findConst pc.decls c = some (.ctorInfo ci) ∧ ci.induct = n
  natZero : ∃ ci, findConst pc.decls ``Nat.zero = some (.ctorInfo ci) ∧ ci.induct = ``Nat ∧
    ci.numParams = 0 ∧ ci.numFields = 0
  natSucc : ∃ ci, findConst pc.decls ``Nat.succ = some (.ctorInfo ci) ∧ ci.induct = ``Nat ∧
    ci.numParams = 0 ∧ ci.numFields = 1
  /-- A constructor tagged `@[extern]` is in `Xc`, and is not `Nat.zero` or `Nat.succ`. -/
  externCtor : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → pc.view.isExtern c = true →
    Xc c ∧ c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ
  /-- `Bool.false` and `Bool.true` are the constructors 0 and 1 of `Bool`. -/
  boolCtors : ∃ cf ct, findConst pc.decls ``Bool.false = some (.ctorInfo cf) ∧ cf.induct = ``Bool ∧
    cf.cidx = 0 ∧ findConst pc.decls ``Bool.true = some (.ctorInfo ct) ∧ ct.induct = ``Bool ∧
    ct.cidx = 1 ∧ cf.numParams = 0 ∧ cf.numFields = 0 ∧ ct.numParams = 0 ∧ ct.numFields = 0
  /-- The builtins are not constructors. -/
  builtinNotCtor : ∀ c ∈ builtinNames, ∀ ci, findConst pc.decls c ≠ some (.ctorInfo ci)

/-- The environment condition without extern constructors. -/
abbrev EnvWf (pc : PureCtx) := EnvWfX pc noX

/-- Under `EnvWf` no constructor is tagged `@[extern]`. -/
theorem EnvWf.noExternCtor {pc : PureCtx} (hE : EnvWf pc) :
    ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → pc.view.isExtern c = false := by
  intro c ci hc
  cases he : pc.view.isExtern c
  · rfl
  · exact (hE.externCtor c ci hc he).1.elim

/-- The constructors of an inductive are constructors. -/
theorem EnvWfX.ctorsF {pc : PureCtx} {Xc : Name → Prop} (hE : EnvWfX pc Xc) :
    ∀ n inf, findConst pc.decls n = some (.inductInfo inf) → ∀ c ∈ inf.ctors,
      ∃ ci, findConst pc.decls c = some (.ctorInfo ci) := fun n inf hn c hc =>
  let ⟨ci, hci, _⟩ := (hE.ctors n inf hn).2 c hc
  ⟨ci, hci⟩

/-- Under `EnvWf` there is no constructor tagged `@[extern]`, so `register_spec`'s condition on
them holds for every `K`, `GD`, `X`. -/
theorem EnvWf.xK {pc : PureCtx} (hE : EnvWf pc) {K : Name → Prop} {GD : Name → GlobalDecl → Prop}
    {X : InvX} : ∀ c, ExtC pc c → K c ∧ GD c (.constantDecl ⟨none⟩) ∧ ∀ m, ¬ X.met c m :=
  fun c ⟨ci, hci, he⟩ => by rw [hE.noExternCtor c ci hci] at he; cases he

/-- The extern constructors of `Xc` have no code that the invariant follows: no inductive is
met by them (`InvX.met`). -/
structure MetX (pc : PureCtx) (Xc : Name → Prop) (X : InvX) : Prop where
  nomet : ∀ c m, ExtC pc c → Xc c → ¬ X.met c m
  /-- The constructors of `X.xa` are tagged `@[extern]`, so that their registration adds their
  axioms (`Inv.xreg`). -/
  xa : ∀ c, X.xa c → ExtC pc c

/-- The entry of an extern constructor of `Xc` may be an axiom (`GD`). -/
def GDx (pc : PureCtx) (Xc : Name → Prop) (GD : Name → GlobalDecl → Prop) : Prop :=
  ∀ c, ExtC pc c → Xc c → GD c (.constantDecl ⟨none⟩)

theorem metX_noX {pc : PureCtx} {X : InvX} (hxa : ∀ c, X.xa c → ExtC pc c) : MetX pc noX X :=
  ⟨fun _ _ _ h => h.elim, hxa⟩

theorem gdx_noX {pc : PureCtx} {GD : Name → GlobalDecl → Prop} : GDx pc noX GD :=
  fun _ _ h => h.elim

theorem MetX.ofMet {pc : PureCtx} {Xc : Name → Prop} {X X' : InvX} (hM : MetX pc Xc X)
    (hm : X'.met = X.met) (hx : X'.xa = X.xa) : MetX pc Xc X' :=
  ⟨fun c m hc hx' => hm ▸ hM.nomet c m hc hx', fun c h => hM.xa c (hx ▸ h)⟩

/-- `register_spec`'s condition on the extern constructors, from `EnvWfX`, `GDx` and `MetX`. -/
theorem xK_of {pc : PureCtx} {Xc : Name → Prop} {K : Name → Prop} {GD : Name → GlobalDecl → Prop}
    {X : InvX} (hE : EnvWfX pc Xc) (hK : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → K c)
    (hG : GDx pc Xc GD) (hM : MetX pc Xc X) :
    ∀ c, ExtC pc c → K c ∧ GD c (.constantDecl ⟨none⟩) ∧ ∀ m, ¬ X.met c m := by
  intro c hc
  obtain ⟨ci, hci, he⟩ := hc
  have hx := (hE.externCtor c ci hci he).1
  exact ⟨hK c ci hci, hG c ⟨ci, hci, he⟩ hx, fun m => hM.nomet c m ⟨ci, hci, he⟩ hx⟩

/-- The let values whose translation `TrLet` describes: projections of structures, `Nat.zero`
without arguments, and `Nat.succ` with one. Every Nat literal is translated: up to `machineMaxLiteral` a `primInt`, above it
the front's split `Nat.add (Nat.shiftLeft hi 62) lo` (`NatLitT`). -/
def letWf (F : Name → Option ConstantInfo) : LetValue .pure → Bool
  | .proj s _ _ _ => match inductOf F s with
    | some iv => iv.ctors.length == 1
    | none => false
  | .const c _ args _ =>
    if c == ``Nat.zero then args.isEmpty
    else if c == ``Nat.succ then args.size == 1
    else true
  | _ => true

theorem EnvWf.hext {pc : PureCtx} (hE : EnvWf pc) :
    ∀ n inf, findConst pc.decls n = some (.inductInfo inf) → ∀ c ∈ inf.ctors,
      pc.view.isExtern c = false := by
  intro n inf hn c hc
  obtain ⟨ci, hci, -⟩ := (hE.ctors n inf hn).2 c hc
  exact hE.noExternCtor c ci hci

theorem ctorTab_of {F : Name → Option ConstantInfo} {c : Name} {ci : ConstructorVal}
    {iv : InductiveVal} (hc : F c = some (.ctorInfo ci)) (hi : F ci.induct = some (.inductInfo iv)) :
    ctorTab F c = some (⟨mutualBlockKername iv.all, iv.all.idxOf ci.induct⟩, ci.cidx, ci.numParams,
      ci.numFields) := by
  simp [ctorTab, hc, hi]

/-- The let value `v` applies a constructor of the inductive `n`, or projects a field of a
structure of type `n`. -/
def LetMeets (F : Name → Option ConstantInfo) (v : LetValue .pure) (n : Name) : Prop :=
  (∃ c us args u ci, v = .const c us args u ∧ F c = some (.ctorInfo ci) ∧ ci.induct = n) ∨
    ∃ i x u, v = .proj n i x u

theorem ctorTerm_spec {Γ : Ctx} {Xc : Name → Prop} (hE : EnvWfX pc Xc) (hΓ : Γ.F = findConst pc.decls)
    (hcfg : tc.config = { intCtors := ic }) (hHc : ∀ n, K n → (∀ ci, findConst pc.decls n ≠ some (.ctorInfo ci)) →
      Γ.H n (.const (toKername n)))
    {fix : Std.HashMap Name FVarId} (hHf : ∀ n x, fix[n]? = some x → Γ.H n (.fvar x))
    (hKc : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → K c)
    {info : ConstructorVal} (hinfo : findConst pc.decls info.name = some (.ctorInfo info))
    {us : List Level} {args : Array (Arg .pure)} {u}
    (hwf : letWf (findConst pc.decls) (.const info.name us args u) = true)
    (hX : X.decls = pc.decls) (hG : GDx pc Xc GD) (hM : MetX pc Xc X) (hCc : Γ.C info.name)
    {s t s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (ctorTerm fix info (args.map argTerm) : EraseT LcnfPureM LBTerm) s t s') :
    Inv (findConst pc.decls) K GD P0 X s' ∧ TrLetX Γ Xc (.const info.name us args u) t ∧
      Reg s' info.induct := by
  unfold ctorTerm at hr
  obtain ⟨iv, s1, h1, k1⟩ := hr.bind
  obtain ⟨hiv, rfl⟩ := h1.inductInfo
  have hivn : iv.name = info.induct := findConst_name hiv
  obtain ⟨⟨indid, masks⟩, s2, h2, k2⟩ := k1.bind
  obtain ⟨hI2, hid, hms, hreg⟩ :=
    register_spec rfl hX hE.blocks (by rw [hcfg]) (by rw [hcfg]) hM.xa hE.ctorsF (xK_of hE hKc hG hM) iv (hivn ▸ hiv) hI h2
  rw [hivn] at hid hms hreg
  obtain ⟨b3, s3, h3, k3⟩ := k2.bind
  obtain ⟨rfl, rfl⟩ := h3.isExtern
  obtain ⟨b4, s4, h4, k4⟩ := k3.bind
  obtain ⟨hb4, rfl⟩ := h4.read
  rw [hb4] at k4
  cases hext : pc.view.isExtern info.name
  case true =>
    -- an extern constructor: the axiom `toKername info.name` applied to the arguments
    rw [hext] at k4
    have hpa : (tc.config.extern == Config.Extern.preferAxiom) = true := by rw [hcfg]; rfl
    simp only [Bool.true_and, hpa, ite_true] at k4
    obtain ⟨rfl, rfl⟩ := k4.pure
    obtain ⟨hx, hz, hs⟩ := hE.externCtor _ _ hinfo hext
    refine ⟨hI2, ?_, hreg⟩
    rw [mkApps_eq, map_argTerm]
    exact .ctorX hz hs (hΓ ▸ ctorTab_of (F := findConst pc.decls) hinfo hiv) hCc hx
  rw [hext] at k4
  simp only [Bool.false_and, Bool.false_eq_true, ite_false] at k4
  obtain ⟨b5, s5, h5, k5⟩ := k4.bind
  obtain ⟨hb5, rfl⟩ := h5.read
  rw [hb5, hcfg] at k5
  dsimp only at k5
  obtain ⟨iv', hiv', hcidx, hnp⟩ := hE.ctor _ _ hinfo
  rw [hiv] at hiv'; cases hiv'
  have htab := ctorTab_of (F := findConst pc.decls) hinfo hiv
  simp only [indIdOf, hiv, Option.some.injEq] at hid
  simp only [masksOf, hiv, Option.some.injEq] at hms
  subst hid hms
  simp only [letWf] at hwf
  by_cases hz : info.name = ``Nat.zero
  · have hz' : (info.name == ``Nat.zero) = true := by simp [hz]
    simp only [hz', ite_true] at k5 hwf
    obtain ⟨rfl, -, rfl⟩ := primInt_spec k5
    refine ⟨hI2, ?_, hreg⟩
    have : args = #[] := by simpa using hwf
    subst this; rw [hz]; exact .zero
  have hz' : (info.name == ``Nat.zero) = false := by simp [hz]
  simp only [hz', Bool.false_eq_true, ite_false] at k5 hwf
  by_cases hs : info.name = ``Nat.succ
  · have hs' : (info.name == ``Nat.succ) = true := by simp [hs]
    simp only [hs', ite_true] at k5 hwf
    obtain ⟨b6, s6, h6, k6⟩ := k5.bind
    obtain ⟨rfl, hk⟩ := knOf_spec h6
    obtain ⟨b7, s7, h7, k7⟩ := k6.bind
    obtain ⟨rfl, -, rfl⟩ := primInt_spec h7
    obtain ⟨rfl, rfl⟩ := k7.pure
    refine ⟨hI2, ?_, hreg⟩
    obtain ⟨a, rfl⟩ : ∃ a, args = #[a] := by
      simp only [beq_iff_eq] at hwf
      exact ⟨args[0], Array.ext (by simp [hwf]) (by intro i h1 h2; simp at h2; subst h2; rfl)⟩
    have hb6 : Γ.H ``Nat.add b6 := by
      rcases hk with ⟨x, hx, rfl⟩ | ⟨-, kn, hkn, rfl⟩
      · exact hHf _ _ hx
      · rw [hI2.const _ _ hkn]
        exact hHc _ (hI2.keys _ _ hkn) (hE.builtinNotCtor _ (by simp [builtinNames]))
    rw [hs]
    have : (Array.map argTerm #[a])[0]! = argT a := by simp [argTerm_eq]
    rw [this]
    exact .succ hb6
  have hs' : (info.name == ``Nat.succ) = false := by simp [hs]
  simp only [hs', Bool.false_eq_true, ite_false] at k5
  obtain ⟨rfl, rfl⟩ := k5.pure
  refine ⟨hI2, ?_, hreg⟩
  have hm : (iv.ctors.map fun c => Array.replicate (ctorFields (findConst pc.decls) c)
      ConstructorArgRelevance.keep)[info.cidx]! =
      Array.replicate info.numFields ConstructorArgRelevance.keep := by
    have hlt : info.cidx < iv.ctors.length := by
      rcases List.getElem?_eq_some_iff.mp hcidx with ⟨h, _⟩; exact h
    rw [getElem!_pos _ _ (by simpa using hlt), List.getElem_map]
    rw [(List.getElem?_eq_some_iff.mp hcidx).2]
    simp [ctorFields, hinfo]
  rw [hm, filter_keep _ _ (by
    rw [Std.Slice.size_toArray_eq_size, Subarray.sliceSize_eq_size, Subarray.size_eq]
    simp only [Array.toSubarray_eq_min, Subarray.start, Subarray.stop]
    omega), slices3 _ _ _ (by omega), mkApps_eq, map_argTerm]
  exact .ctor hz hs (hΓ ▸ htab) hCc

theorem count_keep_take (n i : Nat) :
    ((Array.replicate n ConstructorArgRelevance.keep)[:i]).toArray.count .keep = min i n := by
  rw [Array.count_eq_countP, ← Array.countP_toList, Subarray.toList_toArray,
    Subarray.toList_eq_drop_take]
  simp [Array.toSubarray_eq_min, Subarray.start, Subarray.stop, Subarray.array, List.countP_replicate]
  intro h; exact absurd h (by decide)

theorem letValueTerm_specX {Γ : Ctx} {Xc : Name → Prop} (hE : EnvWfX pc Xc) (hΓ : Γ.F = findConst pc.decls)
    (hcfg : tc.config = { intCtors := ic }) (hHc : ∀ n, K n → (∀ ci, findConst pc.decls n ≠ some (.ctorInfo ci)) →
      Γ.H n (.const (toKername n)))
    {fix : Std.HashMap Name FVarId} (hHf : ∀ n x, fix[n]? = some x → Γ.H n (.fvar x))
    (hKc : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → K c)
    {v : LetValue .pure} (hwf : letWf (findConst pc.decls) v = true) (hok : letValueOk v = true)
    (hX : X.decls = pc.decls) (hG : GDx pc Xc GD) (hM : MetX pc Xc X)
    (hCv : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) →
      LetMeets (findConst pc.decls) v ci.induct → Γ.C c)
    {s t s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (letValueTerm fix v : EraseT LcnfPureM LBTerm) s t s') :
    Inv (findConst pc.decls) K GD P0 X s' ∧ TrLetX Γ Xc v t ∧
      ∀ n, LetMeets (findConst pc.decls) v n → Reg s' n := by
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      simp only [letValueTerm, natLit] at hr
      obtain ⟨b, s1, h1, k1⟩ := hr.bind
      obtain ⟨hb, rfl⟩ := h1.read
      rw [hb, hcfg] at k1
      dsimp only at k1
      obtain ⟨rfl, h⟩ := natLitM_spec (Γ := Γ) (fun c hc b hk => by
        rcases hk with ⟨x, hx, rfl⟩ | ⟨-, kn, hkn, rfl⟩
        · exact hHf _ _ hx
        · rw [hI.const _ _ hkn]
          exact hHc _ (hI.keys _ _ hkn) (hE.builtinNotCtor _ hc)) n k1
      exact ⟨hI, .natLit h, fun n h => by rcases h with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h⟩
    | str => 
      simp only [letValueTerm] at hr
      obtain ⟨b, s1, h1, k1⟩ := hr.bind
      have := (Runs.lift h1).1; subst this
      obtain ⟨rfl, rfl⟩ := k1.pure
      exact ⟨hI, .strLit, fun n h => by rcases h with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h⟩
    | _ => simp [letValueOk] at hok
  | erased =>
    simp only [letValueTerm] at hr
    obtain ⟨rfl, rfl⟩ := hr.pure
    exact ⟨hI, .erased, fun n h => by rcases h with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h⟩
  | proj st i x u =>
    simp only [letValueTerm] at hr
    obtain ⟨iv, s1, h1, k1⟩ := hr.bind
    obtain ⟨hiv, rfl⟩ := h1.inductInfo
    have hivn : iv.name = st := findConst_name hiv
    obtain ⟨⟨indid, masks⟩, s2, h2, k2⟩ := k1.bind
    obtain ⟨hI2, hid, hms, hreg2⟩ :=
      register_spec rfl hX hE.blocks (by rw [hcfg]) (by rw [hcfg]) hM.xa hE.ctorsF (xK_of hE hKc hG hM) iv (hivn ▸ hiv) hI h2
    rw [hivn] at hid hms hreg2
    obtain ⟨rfl, rfl⟩ := k2.pure
    refine ⟨hI2, ?_, fun n h => by
      rcases h with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h⟩
      · cases h
      · cases h; exact hreg2⟩
    simp only [letWf, inductOf, hiv] at hwf
    obtain ⟨c, hc⟩ : ∃ c, iv.ctors = [c] := by
      match h : iv.ctors, hwf with
      | [c], _ => exact ⟨c, rfl⟩
    obtain ⟨-, hcs⟩ := hE.ctors _ _ hiv
    obtain ⟨ci, hci, hind⟩ := hcs c (by simp [hc])
    obtain ⟨iv', hiv', hcidx, hnp⟩ := hE.ctor _ _ hci
    rw [hind, hiv] at hiv'; cases hiv'
    rw [hc] at hcidx
    have h0 : ci.cidx = 0 := by
      rcases List.getElem?_eq_some_iff.mp hcidx with ⟨h, _⟩; simp at h; exact h
    have htab := ctorTab_of (F := findConst pc.decls) hci (hind ▸ hiv)
    rw [h0, hind] at htab
    simp only [indIdOf, hiv, Option.some.injEq] at hid
    simp only [masksOf, hiv, hc, Option.some.injEq] at hms
    subst hid hms
    have hmask : ([Array.replicate (ctorFields (findConst pc.decls) c) ConstructorArgRelevance.keep])[0]! =
        Array.replicate ci.numFields .keep := by simp [ctorFields, hci]
    refine .proj (by simp [inductOf, hΓ, hiv]) hc (hΓ ▸ hnp ▸ htab) (fun h => ?_)
    have hm : (List.map (fun c => Array.replicate (ctorFields (findConst pc.decls) c)
        ConstructorArgRelevance.keep) [c])[0]! = Array.replicate ci.numFields .keep := by
      simp [ctorFields, hci]
    rw [hm, count_keep_take]
    omega
  | const n us args u =>
    simp only [letValueTerm] at hr
    obtain ⟨c?, s1, h1, k1⟩ := hr.bind
    obtain ⟨rfl, rfl⟩ := h1.find
    split at k1
    · rename_i info hinfo
      have hn : info.name = n := findConst_name hinfo
      subst hn
      obtain ⟨h1, h2, h3⟩ := ctorTerm_spec hE hΓ hcfg hHc hHf hKc hinfo hwf hX hG hM
        (hCv _ _ hinfo (.inl ⟨_, _, _, _, _, rfl, hinfo, rfl⟩)) hI k1
      refine ⟨h1, h2, fun n hn' => ?_⟩
      rcases hn' with ⟨c', us', args', u', ci', he, hc', hn⟩ | ⟨_, _, _, he⟩
      · cases he; rw [hinfo] at hc'; cases hc'; exact hn ▸ h3
      · cases he
    · rename_i hnc
      obtain ⟨h, s2, h2, k2⟩ := k1.bind
      obtain ⟨rfl, hk⟩ := knOf_spec h2
      obtain ⟨rfl, rfl⟩ := k2.pure
      refine ⟨hI, ?_, fun m hm' => by
        rcases hm' with ⟨c', us', args', u', ci', he, hc', hn⟩ | ⟨_, _, _, he⟩
        · cases he; exact absurd hc' (hnc ci')
        · cases he⟩
      rw [mkApps_eq, map_argTerm]
      refine .global (fun ci h => hnc ci (hΓ ▸ h)) ?_ ?_
      · rintro rfl
        obtain ⟨ci, hci, -⟩ := hE.natSucc
        exact hnc ci hci
      · rcases hk with ⟨x, hx, rfl⟩ | ⟨-, kn, hkn, rfl⟩
        · exact hHf _ _ hx
        · rw [hI.const _ _ hkn]
          exact hHc _ (hI.keys _ _ hkn) (fun ci h => hnc ci h)
  | fvar f args =>
    simp only [letValueTerm] at hr
    obtain ⟨rfl, rfl⟩ := hr.pure
    refine ⟨hI, ?_, fun n h => by rcases h with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h⟩
    rw [mkApps_eq, map_argTerm]
    exact .fvar
  | _ => simp only [letValueTerm] at hr; exact hr.error.elim

/-! ## Alternatives -/

theorem find?_attach {α} (xs : Array α) (p : α → Bool) :
    (xs.attach.find? (fun a => p a.1)).map Subtype.val = xs.find? p := by
  rw [show xs.find? p = (xs.attach.map Subtype.val).find? p by rw [Array.attach_map_subtype_val],
    Array.find?_map]; rfl

/-- The parameters and code of an alternative, as the semantics sees them. -/
def altView (a : Alt .pure) : List FVarId × Code .pure :=
  ((altParts a).1.toList.map (·.fvarId), (altParts a).2)

theorem findSome_alt (n : Name) : ∀ l : List (Alt .pure),
    (l.find? fun a => match a with
      | .alt m _ _ _ => m == n
      | _ => false).map altView =
    l.findSome? fun
      | .alt m ps code _ => if m == n then some (ps.toList.map (·.fvarId), code) else none
      | _ => none
  | [] => rfl
  | a :: l => by
    cases a with
    | alt m ps code h =>
      by_cases hm : m == n
      · simp only [beq_iff_eq] at hm; subst hm
        simp [altView, altParts]
      · simp only [beq_iff_eq] at hm
        simp [hm, findSome_alt n l]
    | ctorAlt _ _ h => cases h
    | default code => simp [findSome_alt n l]

theorem findSome_default : ∀ l : List (Alt .pure),
    (l.find? fun a => match a with
      | .default _ => true
      | _ => false).map altView =
    l.findSome? fun
      | .default code => some ([], code)
      | _ => none
  | [] => rfl
  | a :: l => by
    cases a with
    | alt m ps code h => simp [findSome_default l]
    | ctorAlt _ _ h => cases h
    | default code => simp [altView, altParts]

theorem map_orElse {α β} (o : Option α) (f : Unit → Option α) (g : α → β) :
    (o.orElse f).map g = (o.map g).orElse (fun u => (f u).map g) := by
  cases o <;> rfl

theorem altFor_eq (c : Cases .pure) (n : Name) :
    (Erasure.FromLCNF.altFor c n).map (fun a => altView a.1) = LcnfProof.altFor c.alts.toList n := by
  unfold Erasure.FromLCNF.altFor LcnfProof.altFor
  rw [map_orElse]
  have e1 : ∀ (xs : Array (Alt .pure)) (p : Alt .pure → Bool),
      (xs.attach.find? (fun a => p a.1)).map (fun a => altView a.1) = (xs.toList.find? p).map altView := by
    intro xs p
    rw [Array.find?_toList, ← find?_attach xs p, Option.map_map]; rfl
  congr 1
  · exact (e1 _ _).trans (findSome_alt n _)
  · funext u
    exact (e1 _ _).trans (findSome_default _)


/-! ## Code -/

/-- The alternative of a constructor of `tn`: its constructor belongs to `tn`, and it binds as many
parameters as the constructor has fields. -/
def altWf (F : Name → Option ConstantInfo) (tn : Name) : Alt .pure → Bool
  | .alt n ps _ _ => ctorInduct F n == some tn && ps.size == ctorFields F n
  | _ => true

/-- The `cases` whose translation `TrCode` describes: not on `Int` unless the translation erases
a case on `Int` by its constructors (`ic`, `ErasureConfig.intCtors`), alternatives that agree with
the constructors, and on a proposition-like inductive exactly one alternative, for its
constructor. -/
def casesWf (F : Name → Option ConstantInfo) (c : Cases .pure) (ic : Bool := false) : Bool :=
  (ic || c.typeName != ``Int) && c.alts.all (altWf F c.typeName) &&
    (!propLike F c.typeName || (c.alts.size == 1 && c.alts.all (fun a => a matches .alt ..)))

/-- The code whose translation `TrCode` describes (`letWf`, `casesWf` throughout). -/
def codeWf (F : Name → Option ConstantInfo) (c : Code .pure) (ic : Bool := false) : Bool :=
  match c with
  | .let d k => letWf F d.value && codeWf F k ic
  | .fun d k _ => codeWf F d.value ic && codeWf F k ic
  | .jp d k => codeWf F d.value ic && codeWf F k ic
  | .cases c => casesWf F c ic && c.alts.attach.all fun ⟨alt, _⟩ => codeWf F (altParts alt).2 ic
  | _ => true
termination_by sizeOf c
decreasing_by all_goals lcnf_decreasing

theorem lambdas_Lams (ps : Array (Param .pure)) (t : LBTerm) :
    Lams (ps.toList.map (·.fvarId)) t (lambdas ps t) := by
  unfold lambdas
  rw [← Array.foldr_toList]
  generalize ps.toList = l
  induction l with
  | nil => exact .nil
  | cons p l ih => exact .cons ih

/-- The hypotheses of the adequacy of the translation of code. -/
structure HypsX (tc : TravCtx) (pc : PureCtx) (Γ : Ctx) (Xc : Name → Prop)
    (fix : Std.HashMap Name FVarId) (K : Name → Prop) (ic : Bool := false) : Prop where
  keyC : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → K c
  env : EnvWfX pc Xc
  F : Γ.F = findConst pc.decls
  cfg : tc.config = { intCtors := ic }
  headC : ∀ n, K n → (∀ ci, findConst pc.decls n ≠ some (.ctorInfo ci)) →
    Γ.H n (.const (toKername n))
  headF : ∀ n x, fix[n]? = some x → Γ.H n (.fvar x)
  bool : ∀ b, indIdOf (findConst pc.decls) ``Bool = some b → b = Γ.boolInd
  closedH : ∀ c h, Γ.H c h → closedn 0 h = true

/-- `HypsX` without extern constructors. -/
abbrev Hyps (tc : TravCtx) (pc : PureCtx) (Γ : Ctx) (fix : Std.HashMap Name FVarId)
    (K : Name → Prop) (ic : Bool := false) : Prop := HypsX tc pc Γ noX fix K ic

/-- The inductives that the translation of `c` registers and that the simulation needs: those of
its constructor applications and projections, `Bool` for a `cases` on `Nat`, and the inductive of
a `cases` on another inductive that is not proposition-like, in every part of the code that the translation
visits (for a `cases`, the alternatives of `Nat.zero` and `Nat.succ`, or of the
constructors of its inductive). -/
inductive Meets (F : Name → Option ConstantInfo) : Code .pure → Name → Prop
  | ctor {d : LetDecl .pure} {k : Code .pure} {c us args u} {ci : ConstructorVal} :
      d.value = .const c us args u → F c = some (.ctorInfo ci) → Meets F (.let d k) ci.induct
  | proj {d : LetDecl .pure} {k : Code .pure} {st i x u} :
      d.value = .proj st i x u → Meets F (.let d k) st
  | let_ {d : LetDecl .pure} {k : Code .pure} {n} : Meets F k n → Meets F (.let d k) n
  | funV {d : FunDecl .pure} {k : Code .pure} {h n} : Meets F d.value n → Meets F (.fun d k h) n
  | funK {d : FunDecl .pure} {k : Code .pure} {h n} : Meets F k n → Meets F (.fun d k h) n
  | jpV {d : FunDecl .pure} {k : Code .pure} {n} : Meets F d.value n → Meets F (.jp d k) n
  | jpK {d : FunDecl .pure} {k : Code .pure} {n} : Meets F k n → Meets F (.jp d k) n
  | casesNat {c : Cases .pure} : c.typeName = ``Nat → Meets F (.cases c) ``Bool
  | casesInd {c : Cases .pure} : c.typeName ≠ ``Nat → propLike F c.typeName = false →
      Meets F (.cases c) c.typeName
  | alt {c : Cases .pure} {c' : Name} {ps : List FVarId} {code : Code .pure} {n : Name} :
      (c.typeName = ``Nat ∧ (c' = ``Nat.zero ∨ c' = ``Nat.succ) ∨
        c.typeName ≠ ``Nat ∧ ∃ iv, F c.typeName = some (.inductInfo iv) ∧ c' ∈ iv.ctors) →
      LcnfProof.altFor c.alts.toList c' = some (ps, code) → Meets F code n → Meets F (.cases c) n

/-- The constructors of the inductives that the code `c` meets are in `Γ.C`. -/
def CtorsC (F : Name → Option ConstantInfo) (Γ : Ctx) (c : Code .pure) : Prop :=
  ∀ c' ci, F c' = some (.ctorInfo ci) → Meets F c ci.induct → Γ.C c'

/-- `Γ` with every constructor in `C` (for the invariant alone). -/
def _root_.LcnfProof.Sim.Ctx.allC (Γ : Ctx) : Ctx := { Γ with C := fun _ => True }

theorem HypsX.allC {Γ : Ctx} {Xc : Name → Prop} {fix : Std.HashMap Name FVarId} (H : HypsX tc pc Γ Xc fix K ic) :
    HypsX tc pc Γ.allC Xc fix K ic :=
  ⟨H.keyC, H.env, H.F, H.cfg, H.headC, H.headF, H.bool, H.closedH⟩

/-- The adequacy statement for code of size below `n`: the run keeps the invariant (for every
`X`), returns a translation, and registers the inductives that the code meets. -/
def CodeAdequateX (tc : TravCtx) (pc : PureCtx) (Γ : Ctx) (Xc : Name → Prop)
    (fix : Std.HashMap Name FVarId) (K : Name → Prop) (GD : Name → GlobalDecl → Prop)
    (P0 : Name → Prop) (n : Nat) (ic : Bool := false) : Prop :=
  ∀ c : Code .pure, sizeOf c < n → codeOk c = true → codeWf (findConst pc.decls) c ic = true →
    CtorsC (findConst pc.decls) Γ c →
    ∀ (X : InvX) s t s', X.decls = pc.decls → MetX pc Xc X → Inv (findConst pc.decls) K GD P0 X s →
      Runs tc pc (codeTerm fix c) s t s' →
      Inv (findConst pc.decls) K GD P0 X s' ∧ TrCodeX Γ Xc c t ∧
        ∀ n, Meets (findConst pc.decls) c n → Reg s' n

theorem alt_mem_facts {F : Name → Option ConstantInfo} {c : Cases .pure} {a : Alt .pure}
    (ha : a ∈ c.alts) (hok : codeOk (.cases c) = true) (hwf : codeWf F (.cases c) ic = true) :
    codeOk (altParts a).2 = true ∧ codeWf F (altParts a).2 ic = true ∧ altWf F c.typeName a = true ∧
      sizeOf (altParts a).2 < sizeOf (Code.cases c) := by
  simp only [codeOk] at hok
  simp only [codeWf, casesWf, Bool.and_eq_true] at hwf
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Array.all_eq_true_iff_forall_mem.mp hok ⟨a, ha⟩ (Array.mem_attach _ _)
    simpa using this
  · have := Array.all_eq_true_iff_forall_mem.mp hwf.2 ⟨a, ha⟩ (Array.mem_attach _ _)
    simpa using this
  · exact Array.all_eq_true_iff_forall_mem.mp hwf.1.1.2 a ha
  · have := sizeOf_alt_lt ha; simp; omega

theorem altFor_shape {c : Cases .pure} {n : Name} {a : Alt .pure} {h : a ∈ c.alts}
    (hf : FromLCNF.altFor c n = some ⟨a, h⟩) :
    (∃ ps code h', a = .alt n ps code h') ∨ ∃ code, a = .default code := by
  unfold FromLCNF.altFor at hf
  revert hf
  generalize hx : Array.find? _ (Array.attach c.alts) = o1
  cases o1 with
  | some x =>
    intro hf; cases hf
    have := Array.find?_some hx
    revert this
    rcases a with ⟨m, ps, code, h'⟩ | ⟨_, _, h'⟩ | code
    · intro hm; simp at hm; subst hm; exact .inl ⟨_, _, _, rfl⟩
    · cases h'
    · simp
  | none =>
    intro hf
    simp only [Option.orElse] at hf
    have := Array.find?_some hf
    revert this
    rcases a with ⟨m, ps, code, h'⟩ | ⟨_, _, h'⟩ | code
    · simp
    · cases h'
    · intro _; exact .inr ⟨_, rfl⟩

theorem foldr_boxLets (ps : Array (Param .pure)) (t : LBTerm) :
    ps.foldr (fun p b => LBTerm.letIn BinderName.anon LBTerm.box (abstract p.fvarId b)) t =
      boxLets (ps.toList.map (·.fvarId)) t := by
  rw [← Array.foldr_toList]
  unfold boxLets
  generalize ps.toList = l
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.foldr_cons, List.map_cons, ih]; rfl

theorem withValue_specX {Γ : Ctx} {Xc : Name → Prop} {fix : Std.HashMap Name FVarId}
    {c : Cases .pure} (ih : CodeAdequateX tc pc Γ Xc fix K GD P0 (sizeOf (Code.cases c)) ic)
    (hok : codeOk (.cases c) = true) (hwf : codeWf (findConst pc.decls) (.cases c) ic = true)
    {n : Name} (hn : ctorFields (findConst pc.decls) n ≤ 1) {val : LBTerm}
    (hX : X.decls = pc.decls) (hM : MetX pc Xc X)
    (hCc : ∀ ps code, LcnfProof.altFor c.alts.toList n = some (ps, code) →
      CtorsC (findConst pc.decls) Γ code)
    {s t s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (withValue fix c (FromLCNF.altFor c n) val : EraseT LcnfPureM LBTerm) s t s') :
    Inv (findConst pc.decls) K GD P0 X s' ∧ TrNatX Γ Xc val (LcnfProof.altFor c.alts.toList n) t ∧
      (∀ ps code, LcnfProof.altFor c.alts.toList n = some (ps, code) →
        ps.length = ctorFields (findConst pc.decls) n ∨ ps = []) ∧
      ∀ ps code m, LcnfProof.altFor c.alts.toList n = some (ps, code) →
        Meets (findConst pc.decls) code m → Reg s' m := by
  have he := altFor_eq c n
  unfold withValue at hr
  split at hr
  · rename_i a ha hf
    rw [hf] at he
    simp only [Option.map_some] at he
    rw [← he] at hCc ⊢
    have hCa : CtorsC (findConst pc.decls) Γ (altParts a).2 := hCc _ _ rfl
    obtain ⟨hok', hwf', halt, hsz⟩ := alt_mem_facts ha hok hwf
    have hshape := altFor_shape hf
    have hps : (altParts a).1.size = ctorFields (findConst pc.decls) n ∨ (altParts a).1.size = 0 := by
      rcases hshape with ⟨ps, code, h', rfl⟩ | ⟨code, rfl⟩
      · simp only [altWf, Bool.and_eq_true, beq_iff_eq] at halt
        exact .inl halt.2
      · exact .inr rfl
    have hthird : ∀ ps code, altView a = (ps, code) →
        ps.length = ctorFields (findConst pc.decls) n ∨ ps = [] := by
      intro ps code hv
      simp only [altView, Prod.mk.injEq] at hv
      rw [← hv.1]
      rcases hps with h | h
      · exact .inl (by simp [h])
      · exact .inr (by simp [Array.size_eq_zero_iff.mp h])
    dsimp only at hr
    split at hr
    · rename_i hp1
      obtain ⟨b, s1, h1, k1⟩ := hr.bind
      obtain ⟨hI1, hb, hm1⟩ := ih _ hsz hok' hwf' hCa _ _ _ _ hX hM hI h1
      obtain ⟨rfl, rfl⟩ := k1.pure
      refine ⟨hI1, ?_, fun ps code h => hthird ps code (Option.some.inj h),
        fun ps code m h hm => by cases h; exact hm1 m hm⟩
      have : altView a = ([(altParts a).1[0].fvarId], (altParts a).2) := by
        simp only [altView, Prod.mk.injEq, and_true]
        apply List.ext_getElem (by simp [hp1])
        intro i h1 h2; simp at h2; subst h2; simp
      rw [this]
      exact .one hb
    · rename_i hp1
      obtain ⟨hI1, hb, hm1⟩ := ih _ hsz hok' hwf' hCa _ _ _ _ hX hM hI hr
      refine ⟨hI1, ?_, fun ps code h => hthird ps code (Option.some.inj h),
        fun ps code m h hm => by cases h; exact hm1 m hm⟩
      have h0 : (altParts a).1.size = 0 := by omega
      have : altView a = ([], (altParts a).2) := by
        simp [altView, Array.size_eq_zero_iff.mp h0]
      rw [this]
      exact .other hb
  · obtain ⟨rfl, rfl⟩ := hr.pure
    rename_i hnone
    rw [hnone] at he
    rw [← he]
    exact ⟨hI, .none, fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

theorem Runs.forIn_list {α β} (f : α → β → EraseT LcnfPureM (ForInStep β))
    (I : List α → β → ErasureState → Prop)
    (hstep : ∀ a l b s r s', I (a :: l) b s → Runs tc pc (f a b) s r s' →
      ∃ b', r = .yield b' ∧ I l b' s') :
    ∀ (l : List α) b s r s', I l b s → Runs tc pc (forIn l b f) s r s' → I [] r s'
  | [], b, s, r, s', hI, hr => by
    rw [List.forIn_nil] at hr
    obtain ⟨rfl, rfl⟩ := hr.pure; exact hI
  | a :: l, b, s, r, s', hI, hr => by
    rw [List.forIn_cons] at hr
    obtain ⟨x, s1, h1, k1⟩ := hr.bind
    obtain ⟨b', rfl, hI1⟩ := hstep a l b s x s1 hI h1
    exact Runs.forIn_list f I hstep l b' s1 r s' hI1 k1

theorem foldr_keep (ps : Array (Param .pure)) (n : Nat) (body : LBTerm) :
    Array.foldr (fun (x : Param .pure × ConstructorArgRelevance) b =>
        if (x.snd == ConstructorArgRelevance.erase) = true then
          LBTerm.letIn BinderName.anon LBTerm.box (abstract x.fst.fvarId b)
        else b) body (ps.zip (Array.replicate n .keep)) = body := by
  rw [← Array.foldr_toList]
  have : ∀ x ∈ (ps.zip (Array.replicate n ConstructorArgRelevance.keep)).toList,
      x.2 = ConstructorArgRelevance.keep := by
    intro x hx
    rw [Array.toList_zip, Array.toList_replicate] at hx
    exact List.eq_of_mem_replicate (List.of_mem_zip hx).2
  generalize (ps.zip (Array.replicate n ConstructorArgRelevance.keep)).toList = l at this
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, ih (fun y hy => this y (.tail _ hy)), this x (.head _)]
    rfl

theorem brBody_params (ps : List (Param .pure)) (t : LBTerm) :
    List.foldl (fun b (x : Param .pure × Nat) => toBvar x.fst.fvarId x.snd b) t ps.reverse.zipIdx =
      brBody (ps.map (·.fvarId)) t := by
  unfold brBody
  rw [← List.map_reverse]
  generalize ps.reverse = qs
  suffices ∀ k t, List.foldl (fun b (x : Param .pure × Nat) => toBvar x.fst.fvarId x.snd b) t
      (qs.zipIdx k) = List.foldl (fun b (x : FVarId × Nat) => toBvar x.1 x.2 b) t
      ((qs.map (·.fvarId)).zipIdx k) from this 0 t
  induction qs with
  | nil => intro k t; rfl
  | cons q qs ih => intro k t; simp only [List.zipIdx_cons, List.foldl_cons, List.map_cons]; exact ih _ _

theorem closednB_of {k : Nat} : ∀ (l : List (List BinderName × LBTerm)),
    (∀ x ∈ l, closedn (k + x.1.length) x.2 = true) → closednB k l = true
  | [], _ => rfl
  | (ns, b) :: l, h => by
    simp only [closednB, Bool.and_eq_true]
    exact ⟨h _ (.head _), closednB_of l (fun x hx => h x (.tail _ hx))⟩

theorem TrBranchX.closedn {Γ : Ctx} {Xc : Name → Prop} (hH : ∀ c h, Γ.H c h → closedn 0 h = true) {nf alt ns b}
    (h : TrBranchX Γ Xc nf alt (some (ns, b))) : closedn ns.length b = true := by
  cases h with
  | none => rfl
  | empty _ hc => exact closedn_mono _ 0 _ (TrCodeX.closed hH hc) (Nat.zero_le _)
  | fields hn hp _ hc =>
    rw [hn, ← hp]; exact brBody_closed _ _ (TrCodeX.closed hH hc)

theorem knOf_head {Γ : Ctx} {Xc : Name → Prop} {fix : Std.HashMap Name FVarId} (H : HypsX tc pc Γ Xc fix K ic) {n : Name}
    (hnc : ∀ ci, findConst pc.decls n ≠ some (.ctorInfo ci))
    {s h s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (knOf fix n : EraseT LcnfPureM LBTerm) s h s') : s' = s ∧ Γ.H n h := by
  obtain ⟨rfl, hk⟩ := knOf_spec hr
  refine ⟨rfl, ?_⟩
  rcases hk with ⟨x, hx, rfl⟩ | ⟨-, kn, hkn, rfl⟩
  · exact H.headF _ _ hx
  · rw [hI.const _ _ hkn]; exact H.headC _ (hI.keys _ _ hkn) hnc

theorem boolId_specX {Γ : Ctx} {Xc : Name → Prop} {fix : Std.HashMap Name FVarId} (H : HypsX tc pc Γ Xc fix K ic)
    (hX : X.decls = pc.decls) (hG : GDx pc Xc GD) (hM : MetX pc Xc X) {s b s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (do
      let __do_lift ← liftM (LcnfBackend.inductInfo (m := LcnfPureM) ``Bool)
      let __do_lift ← register_inductive __do_lift
      pure __do_lift.fst : EraseT LcnfPureM InductiveId) s b s') :
    Inv (findConst pc.decls) K GD P0 X s' ∧ b = Γ.boolInd ∧ Reg s' ``Bool := by
  obtain ⟨iv, s1, h1, k1⟩ := hr.bind
  obtain ⟨hiv, rfl⟩ := h1.inductInfo
  obtain ⟨r, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := k2.pure
  have hivn : iv.name = ``Bool := findConst_name hiv
  obtain ⟨hI2, hid, -, hreg⟩ :=
    register_spec rfl hX H.env.blocks (by rw [H.cfg]) (by rw [H.cfg]) hM.xa H.env.ctorsF (xK_of H.env H.keyC hG hM) iv (hivn ▸ hiv) hI h2
  rw [hivn] at hid hreg
  exact ⟨hI2, H.bool _ hid, hreg⟩

theorem casesTerm_spec {Γ : Ctx} {Xc : Name → Prop} {fix : Std.HashMap Name FVarId} (H : HypsX tc pc Γ Xc fix K ic)
    {c : Cases .pure} (ih : CodeAdequateX tc pc Γ Xc fix K GD P0 (sizeOf (Code.cases c)) ic)
    (hok : codeOk (.cases c) = true) (hwf : codeWf (findConst pc.decls) (.cases c) ic = true)
    (hX : X.decls = pc.decls) (hG : GDx pc Xc GD) (hM : MetX pc Xc X)
    (hCc : CtorsC (findConst pc.decls) Γ (.cases c))
    {s t s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (casesTerm fix c : EraseT LcnfPureM LBTerm) s t s') :
    Inv (findConst pc.decls) K GD P0 X s' ∧ TrCodeX Γ Xc (.cases c) t ∧
      ∀ n, Meets (findConst pc.decls) (.cases c) n → Reg s' n := by
  unfold casesTerm at hr
  obtain ⟨ind, s1, h1, k1⟩ := hr.bind
  obtain ⟨hind, rfl⟩ := h1.inductInfo
  obtain ⟨b2, s2, h2, k2⟩ := k1.bind
  obtain ⟨hb2, rfl⟩ := h2.read
  rw [hb2, H.cfg] at k2
  dsimp only at k2
  have hcw := hwf
  simp only [codeWf, casesWf, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcw
  obtain ⟨⟨⟨hnotInt, halts⟩, hprop⟩, -⟩ := hcw
  split at k2
  · -- `cases` on `Nat`
    rename_i hnat
    have hnat : c.typeName = ``Nat := by simpa using hnat
    obtain ⟨z, hz, -, -, hz0⟩ := H.env.natZero
    obtain ⟨sc, hsc, -, -, hs1⟩ := H.env.natSucc
    have hCN : ∀ c', (c' = ``Nat.zero ∨ c' = ``Nat.succ) → ∀ ps code,
        LcnfProof.altFor c.alts.toList c' = some (ps, code) → CtorsC (findConst pc.decls) Γ code :=
      fun c' hc' ps code h c'' ci hci hm => hCc c'' ci hci (.alt (.inl ⟨hnat, hc'⟩) h hm)
    obtain ⟨tz, s3, h3, k3⟩ := k2.bind
    obtain ⟨hI3, htz, hzps, hmz⟩ := withValue_specX ih hok hwf (by simp [ctorFields, hz, hz0]) hX hM
      (hCN _ (.inl rfl)) hI h3
    obtain ⟨hsub, s4, h4, k4⟩ := k3.bind
    obtain ⟨rfl, hsubH⟩ := knOf_head H (H.env.builtinNotCtor _ (by simp [builtinNames])) hI3 h4
    obtain ⟨one, s5, h5, k5⟩ := k4.bind
    obtain ⟨rfl, -, rfl⟩ := primInt_spec h5
    obtain ⟨ts, s6, h6, k6⟩ := k5.bind
    obtain ⟨hI6, hts, -, hms⟩ := withValue_specX ih hok hwf (by simp [ctorFields, hsc, hs1]) hX hM
      (hCN _ (.inr rfl)) hI3 h6
    have m36 := fun m hm => hI3.reg_mono (n := m) (fun X' hd hm' hx' hI' =>
      (withValue_specX ih hok hwf (by simp [ctorFields, hsc, hs1]) (hd.trans hX) (hM.ofMet hm' hx')
        (hCN _ (.inr rfl)) hI' h6).1) hm
    obtain ⟨hbeq, s7, h7, k7⟩ := k6.bind
    obtain ⟨rfl, hbeqH⟩ := knOf_head H (H.env.builtinNotCtor _ (by simp [builtinNames])) hI6 h7
    obtain ⟨zero, s8, h8, k8⟩ := k7.bind
    obtain ⟨rfl, -, rfl⟩ := primInt_spec h8
    obtain ⟨bid, s9, h9, k9⟩ := k8.bind
    obtain ⟨hI9, rfl, hregB⟩ := boolId_specX H hX hG hM hI6 h9
    have m69 := fun m hm => hI6.reg_mono (n := m) (fun X' hd hm' hx' hI' =>
      (boolId_specX H (hd.trans hX) hG (hM.ofMet hm' hx') hI' h9).1) hm
    obtain ⟨rfl, rfl⟩ := k9.pure
    obtain ⟨cf, ct, hcf, hcfi, -, hct, hcti, -⟩ := H.env.boolCtors
    have hCf : Γ.C ``Bool.false := hCc _ _ hcf (hcfi ▸ .casesNat hnat)
    have hCt : Γ.C ``Bool.true := hCc _ _ hct (hcti ▸ .casesNat hnat)
    refine ⟨hI9, .casesNat hnat hbeqH hsubH hCf hCt (fun ps code h => ?_) htz hts, fun m hm => ?_⟩
    · rcases hzps ps code h with h' | h'
      · simpa [ctorFields, hz, hz0] using h'
      · exact h'
    · cases hm with
      | casesNat _ => exact hregB
      | casesInd h _ => exact absurd hnat h
      | alt hcond hal hmc =>
        rcases hcond with ⟨-, rfl | rfl⟩ | ⟨hn, -⟩
        · exact m69 _ (m36 _ (hmz _ _ _ hal hmc))
        · exact m69 _ (hms _ _ _ hal hmc)
        · exact absurd hnat hn
  split at k2
  · rename_i hint
    exact absurd hnotInt (by simp_all)
  have hpl : propLike (findConst pc.decls) c.typeName =
      (mayBeProp ind && ind.numCtors == 1) := by
    simp [propLike, inductOf, hind, Bool.and_comm]
  split at k2
  · -- `cases` on a proposition-like inductive
    rename_i hnat0 hint0 hmp
    have hnatN : c.typeName ≠ ``Nat := by simpa using hnat0
    rw [← hpl] at hmp
    simp only [hmp, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hprop
    obtain ⟨hsize, hallAlt⟩ := hprop
    obtain ⟨a0, hc0⟩ : ∃ a0, c.alts = #[a0] := by
      refine ⟨c.alts[0], Array.ext (by simp [hsize]) (fun i h1 h2 => ?_)⟩
      simp at h2; subst h2; rfl
    have ha0 : a0 ∈ c.alts := by simp [hc0]
    obtain ⟨m, ps, code, hpu, rfl⟩ : ∃ m ps code h, a0 = Alt.alt m ps code h := by
      have := Array.all_eq_true_iff_forall_mem.mp hallAlt a0 ha0
      rcases a0 with ⟨m, ps, code, h⟩ | ⟨_, _, h⟩ | code
      · exact ⟨_, _, _, _, rfl⟩
      · cases h
      · simp at this
    obtain ⟨-, hwf0, halt0, hsz0⟩ := alt_mem_facts ha0 hok hwf
    simp only [altWf, Bool.and_eq_true, beq_iff_eq] at halt0
    obtain ⟨hmind, hmf⟩ := halt0
    obtain ⟨ci, hci, hcind⟩ : ∃ ci, findConst pc.decls m = some (.ctorInfo ci) ∧
        ci.induct = c.typeName := by
      unfold ctorInduct at hmind
      split at hmind
      · simp only [Option.some.injEq] at hmind; exact ⟨_, by assumption, hmind⟩
      · cases hmind
    obtain ⟨iv', hiv', hcidx, hnp⟩ := H.env.ctor _ _ hci
    rw [hcind, hind] at hiv'; cases hiv'
    obtain ⟨hnc, -⟩ := H.env.ctors _ _ hind
    have hmp' := hmp
    rw [hpl] at hmp'
    simp only [Bool.and_eq_true, beq_iff_eq] at hmp'
    obtain ⟨c0, hctors⟩ : ∃ c0, ind.ctors = [c0] := by
      match h : ind.ctors, hnc ▸ hmp'.2 with
      | [c0], _ => exact ⟨c0, rfl⟩
    rw [hctors] at hcidx
    have h0 : ci.cidx = 0 := by
      rcases List.getElem?_eq_some_iff.mp hcidx with ⟨h, _⟩; simp at h; exact h
    rw [h0] at hcidx
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hcidx
    subst hcidx
    have hsem : LcnfProof.altFor c.alts.toList c0 = some (ps.toList.map (·.fvarId), code) := by
      simp [hc0, LcnfProof.altFor]
    have he := altFor_eq c c0
    simp only [hctors] at k2
    have hget : [c0][0]! = c0 := rfl
    rw [hget] at k2
    split at k2
    · rename_i a ha hf
      have : a = Alt.alt c0 ps code hpu := by simpa [hc0] using ha
      subst this
      have hmemc0 : c0 ∈ ind.ctors := by simp [hctors]
      have hCa : CtorsC (findConst pc.decls) Γ code := fun c'' ci hci hm =>
        hCc c'' ci hci (.alt (.inr ⟨hnatN, ind, hind, hmemc0⟩) hsem hm)
      obtain ⟨tb, s3, h3, k3⟩ := k2.bind
      obtain ⟨hI3, htb, hm3⟩ := ih _ hsz0 (alt_mem_facts ha0 hok hwf).1 hwf0 hCa _ _ _ _ hX hM hI h3
      obtain ⟨rfl, rfl⟩ := k3.pure
      refine ⟨hI3, ?_, fun m hm => ?_⟩
      rotate_left
      · cases hm with
        | casesNat h => exact absurd h hnatN
        | casesInd _ hpl0 => rw [hmp] at hpl0; cases hpl0
        | alt hcond hal hmc =>
          rcases hcond with ⟨h, -⟩ | ⟨-, iv2, hiv2, hmem2⟩
          · exact absurd h hnatN
          · rw [hind] at hiv2; cases hiv2
            rw [hctors] at hmem2
            simp only [List.mem_singleton] at hmem2
            subst hmem2
            rw [hsem] at hal
            cases hal
            exact hm3 m hmc
      simp only [altParts]
      rw [foldr_boxLets]
      have htab := ctorTab_of (F := findConst pc.decls) hci (hcind ▸ hind)
      rw [h0] at htab
      refine .casesProp (ind := ⟨mutualBlockKername ind.all, ind.all.idxOf c.typeName⟩)
        (np := ci.numParams) (by rw [H.F]; exact hmp) (by simp [inductOf, H.F, hind]) hctors hsem
        ?_ ?_ htb
      · rw [H.F, htab, hcind]
        simp [hmf, ctorFields, hci]
      · intro a h
        simp only [hc0, Array.toList, onlyAlt] at h
        simpa using h.symm
    · rename_i hnone
      rw [hnone, hsem] at he
      cases he
  -- `cases` on another inductive: one branch per constructor
  rename_i hnat hint hmp
  have hnat : c.typeName ≠ ``Nat := by simpa using hnat
  have hpl' : propLike (findConst pc.decls) c.typeName = false := by
    rw [hpl]; simpa using hmp
  have hindn : ind.name = c.typeName := findConst_name hind
  have hiv : findConst pc.decls ind.name = some (.inductInfo ind) := by
    rw [hindn]; exact hind
  obtain ⟨⟨indid, masks⟩, s3, h3, k3⟩ := k2.bind
  obtain ⟨hI3, hid, hms, hreg3⟩ :=
    register_spec rfl hX H.env.blocks (by rw [H.cfg]) (by rw [H.cfg]) hM.xa H.env.ctorsF (xK_of H.env H.keyC hG hM) ind hiv hI h3
  rw [hindn] at hid hms hreg3
  simp only [indIdOf, hind, Option.some.injEq] at hid
  simp only [masksOf, hind, Option.some.injEq] at hms
  subst hid hms
  dsimp only at k3
  obtain ⟨st, s4, h4, k4⟩ := k3.bind
  obtain ⟨rfl, rfl⟩ := k4.pure
  let F := findConst pc.decls
  let maskOf := fun c => Array.replicate (ctorFields F c) ConstructorArgRelevance.keep
  have hfin := Runs.forIn_list _ (fun (l : List Name)
      (b : Array (List BinderName × LBTerm) × List ConstructorArgMask) s =>
      Inv F K GD P0 X s ∧ b.2 = l.map maskOf ∧ b.1.size + l.length = ind.ctors.length ∧
      l = ind.ctors.drop b.1.size ∧
      (∀ j (h : j < b.1.size), ∃ hj : j < ind.ctors.length,
        TrBranchX Γ Xc (ctorFields F ind.ctors[j]) (LcnfProof.altFor c.alts.toList ind.ctors[j])
          (some b.1[j])) ∧ Reg s c.typeName ∧
      ∀ j c', j < b.1.size → ind.ctors[j]? = some c' → ∀ ps code m,
        LcnfProof.altFor c.alts.toList c' = some (ps, code) → Meets F code m → Reg s m)
      ?_ _ _ _ _ _ ⟨hI3, rfl, by simp, by simp, fun j h => by simp at h, hreg3,
        fun j c' h => by simp at h⟩ h4
  · obtain ⟨hIf, -, hlen, -, hbr, hregT, hreg⟩ := hfin
    simp only [List.length_nil, Nat.add_zero] at hlen
    refine ⟨hIf, ?_, fun m hm => ?_⟩
    rotate_left
    · cases hm with
      | casesNat h => exact absurd h hnat
      | casesInd _ _ => exact hregT
      | alt hcond hal hmc =>
        rcases hcond with ⟨h, -⟩ | ⟨-, iv2, hiv2, hmem2⟩
        · exact absurd h hnat
        · rw [hind] at hiv2; cases hiv2
          obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hmem2
          exact hreg j _ (by omega) (by rw [List.getElem?_eq_getElem hj, hjc]) _ _ _ hal hmc
    have hct : ∀ c' ind' j np' nf, ctorInduct Γ.F c' = some c.typeName →
        ctorTab Γ.F c' = some (ind', j, np', nf) →
        ind' = ⟨mutualBlockKername ind.all, ind.all.idxOf c.typeName⟩ ∧ np' = ind.numParams ∧
        ind.ctors[j]? = some c' ∧ nf = ctorFields F c' := by
      intro c' ind' j np' nf hci htab
      rw [H.F] at hci htab
      unfold ctorInduct at hci
      split at hci
      · rename_i ci hci'
        simp only [Option.some.injEq] at hci
        obtain ⟨iv', hiv', hcidx, hnp⟩ := H.env.ctor _ _ hci'
        rw [hci, hind] at hiv'; cases hiv'
        rw [ctorTab_of hci' (hci ▸ hind), hci] at htab
        simp only [Option.some.injEq, Prod.mk.injEq] at htab
        obtain ⟨rfl, rfl, rfl, rfl⟩ := htab
        exact ⟨rfl, hnp, hcidx, by simp [F, ctorFields, hci']⟩
      · cases hci
    refine .cases (ind := ⟨mutualBlockKername ind.all, ind.all.idxOf c.typeName⟩)
      (np := ind.numParams) hnat (H.F ▸ hpl')
      (fun c' ind' j np' nf h1 h2 => ⟨(hct _ _ _ _ _ h1 h2).1, (hct _ _ _ _ _ h1 h2).2.1⟩)
      (fun c' ind' j np' nf h1 h2 => ?_) ?_
    · obtain ⟨-, -, hj, rfl⟩ := hct _ _ _ _ _ h1 h2
      obtain ⟨hlt, hjc⟩ := List.getElem?_eq_some_iff.mp hj
      obtain ⟨hj2, hb⟩ := hbr j (by omega)
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
      simpa [hjc] using hb
    · refine closednB_of _ (fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [Array.length_toList] at hj
      obtain ⟨hj2, hb⟩ := hbr j hj
      simpa using TrBranchX.closedn H.closedH hb
  · rintro a l ⟨acc, st⟩ s0 r s0' ⟨hI0, hst, hlen, hdrop, hbr, hregT0, hreg0⟩ hstep
    dsimp only at hst hlen hdrop hbr
    subst hst
    have hlt : acc.size < ind.ctors.length := by simp at hlen; omega
    have hca : ind.ctors[acc.size] = a := by
      have := congrArg List.head? hdrop
      simp [List.head?_drop, List.getElem?_eq_getElem hlt] at this
      exact this.symm
    have hdrop' : l = ind.ctors.drop (acc.size + 1) := by
      rw [← List.drop_drop, ← hdrop]; rfl
    have hsem := altFor_eq c a
    -- the branch of `a`
    suffices hB : Runs tc pc (match FromLCNF.altFor c a with
        | none => do
          let branch ← pure (List.replicate (Array.count ConstructorArgRelevance.keep (maskOf a))
            BinderName.anon, LBTerm.box)
          pure (ForInStep.yield (acc.push branch, l.map maskOf))
        | some ⟨alt, _h⟩ =>
          if (altParts alt).fst.isEmpty = true then do
            let __do_lift ← codeTerm fix (altParts alt).snd
            let branch ← pure (List.replicate (Array.count ConstructorArgRelevance.keep (maskOf a))
              BinderName.anon, __do_lift)
            pure (ForInStep.yield (acc.push branch, l.map maskOf))
          else do
            let body ← codeTerm fix (altParts alt).snd
            let branch ←
              pure
                  (List.map (fun x => binder x.binderName) (filter (maskOf a) (altParts alt).fst).toList,
                    List.foldl (fun b x => toBvar x.fst.fvarId x.snd b)
                      (Array.foldr
                        (fun x b =>
                          if (x.snd == ConstructorArgRelevance.erase) = true then
                            LBTerm.letIn BinderName.anon LBTerm.box (abstract x.fst.fvarId b)
                          else b)
                        body ((altParts alt).fst.zip (maskOf a)))
                      (filter (maskOf a) (altParts alt).fst).toList.reverse.zipIdx)
            pure (ForInStep.yield (acc.push branch, l.map maskOf))) s0 r s0' →
        ∃ br b', r = .yield b' ∧ b'.2 = l.map maskOf ∧ b'.1 = acc.push br ∧ Inv F K GD P0 X s0' ∧
          TrBranchX Γ Xc (ctorFields F a) (LcnfProof.altFor c.alts.toList a) (some br) ∧
          (∀ m, Reg s0 m → Reg s0' m) ∧ ∀ ps code m,
            LcnfProof.altFor c.alts.toList a = some (ps, code) → Meets F code m → Reg s0' m by
      obtain ⟨br, ⟨acc', st'⟩, rfl, hst', hacc', hI', hbr', hmono, hnew⟩ := hB hstep
      dsimp only at hst' hacc'
      subst hst' hacc'
      refine ⟨_, rfl, hI', rfl, ?_, ?_, fun j hj => ?_, hmono _ hregT0,
        fun j c' hj hjc ps code m hal hmc => ?_⟩
      · simp at hlen ⊢; omega
      · simpa using hdrop'
      · simp only [Array.size_push] at hj
        refine ⟨by omega, ?_⟩
        by_cases hja : j < acc.size
        · obtain ⟨_, hb⟩ := hbr j hja
          rw [Array.getElem_push_lt hja]; exact hb
        · have : j = acc.size := by omega
          subst this
          rw [Array.getElem_push_eq]
          simp only [hca]; exact hbr'
      · simp only [Array.size_push] at hj
        by_cases hja : j < acc.size
        · exact hmono _ (hreg0 j c' hja hjc ps code m hal hmc)
        · have : j = acc.size := by omega
          subst this
          rw [List.getElem?_eq_getElem hlt, hca] at hjc
          cases hjc
          exact hnew ps code m hal hmc
    have hcount : Array.count ConstructorArgRelevance.keep (maskOf a) = ctorFields F a := by
      simp only [maskOf]
      rw [Array.count_eq_countP, ← Array.countP_toList, Array.toList_replicate,
        List.countP_replicate]
      simp only [show (ConstructorArgRelevance.keep == ConstructorArgRelevance.keep) = true by decide,
        ite_true]
    have hmema : a ∈ ind.ctors := hca ▸ List.getElem_mem hlt
    intro h
    split at h
    · rename_i hnone
      obtain ⟨br, s5, h5, k5⟩ := h.bind
      obtain ⟨rfl, rfl⟩ := h5.pure
      obtain ⟨rfl, rfl⟩ := k5.pure
      rw [hnone] at hsem; rw [← hsem]
      exact ⟨_, _, rfl, rfl, rfl, hI0, .none (by simp [hcount]), fun m h => h,
        fun _ _ _ h => by cases h⟩
    · rename_i alt ha hf
      obtain ⟨hok', hwf', halt, hsz⟩ := alt_mem_facts ha hok hwf
      rw [hf] at hsem; simp only [Option.map_some] at hsem; rw [← hsem]
      have hCa : CtorsC F Γ (altParts alt).2 := fun c'' ci hci hm =>
        hCc c'' ci hci (.alt (.inr ⟨hnat, ind, hind, hmema⟩) hsem.symm hm)
      have hfin5 : ∀ s5 tb, Runs tc pc (codeTerm fix (altParts alt).2) s0 tb s5 →
          Inv F K GD P0 X s5 ∧ TrCodeX Γ Xc (altParts alt).2 tb ∧ (∀ m, Reg s0 m → Reg s5 m) ∧
          ∀ ps code m, some (altView alt) = some (ps, code) → Meets F code m → Reg s5 m := by
        intro s5 tb h5
        obtain ⟨hI5, htb, hm5⟩ := ih _ hsz hok' hwf' hCa _ _ _ _ hX hM hI0 h5
        exact ⟨hI5, htb, fun m hm => hI0.reg_mono (fun X' hd hm' hx' hI' =>
          (ih _ hsz hok' hwf' hCa _ _ _ _ (hd.trans hX) (hM.ofMet hm' hx') hI' h5).1) hm,
          fun ps code m h hm => by cases h; exact hm5 m hm⟩
      split at h
      · rename_i hemp
        obtain ⟨tb, s5, h5, k5⟩ := h.bind
        obtain ⟨hI5, htb, hmono, hnew⟩ := hfin5 _ _ h5
        obtain ⟨br, s6, h6, k6⟩ := k5.bind
        obtain ⟨rfl, rfl⟩ := h6.pure
        obtain ⟨rfl, rfl⟩ := k6.pure
        refine ⟨_, _, rfl, rfl, rfl, hI5, ?_, hmono, hnew⟩
        have : altView alt = ([], (altParts alt).2) := by
          simp [altView, Array.isEmpty_iff.mp (by simpa using hemp)]
        rw [this]
        exact .empty (by simp [hcount]) htb
      · rename_i hne
        obtain ⟨tb, s5, h5, k5⟩ := h.bind
        obtain ⟨hI5, htb, hmono, hnew⟩ := hfin5 _ _ h5
        obtain ⟨br, s6, h6, k6⟩ := k5.bind
        obtain ⟨rfl, rfl⟩ := h6.pure
        obtain ⟨rfl, rfl⟩ := k6.pure
        refine ⟨_, _, rfl, rfl, rfl, hI5, ?_, hmono, hnew⟩
        have hsz' : (altParts alt).1.size = ctorFields F a := by
          rcases altFor_shape hf with ⟨ps, code, h', rfl⟩ | ⟨code, rfl⟩
          · simp only [altWf, Bool.and_eq_true, beq_iff_eq] at halt
            exact halt.2
          · simp [altParts] at hne
        simp only [maskOf]
        rw [foldr_keep, filter_keep _ _ (by omega), brBody_params]
        refine .fields (by simp [hsz']) (by simp [altView, hsz']) ?_ htb
        simp only [altView, ne_eq, List.map_eq_nil_iff, Array.toList_eq_nil_iff]
        simpa using hne

theorem codeTerm_specX {Γ : Ctx} {Xc : Name → Prop} {fix : Std.HashMap Name FVarId} (H : HypsX tc pc Γ Xc fix K ic)
    (hG : GDx pc Xc GD) :
    ∀ n, CodeAdequateX tc pc Γ Xc fix K GD P0 n ic := by
  intro n
  induction n with
  | zero => intro c h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro c hsz hok hwf hCc X s t s' hX hM hI hr
    cases c with
    | «let» d k =>
      simp only [codeTerm] at hr
      simp only [codeOk, Bool.and_eq_true] at hok
      simp only [codeWf, Bool.and_eq_true] at hwf
      obtain ⟨tv, s1, h1, k1⟩ := hr.bind
      have hCv : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) →
          LetMeets (findConst pc.decls) d.value ci.induct → Γ.C c := by
        rintro c ci hc (⟨c', us, args, u, ci', he, hc', hn⟩ | ⟨i, x, u, he⟩)
        · exact hCc c ci hc (hn ▸ .ctor he hc')
        · exact hCc c ci hc (.proj he)
      obtain ⟨hI1, htv, hm1⟩ :=
        letValueTerm_specX H.env H.F H.cfg H.headC H.headF H.keyC hwf.1 hok.1 hX hG hM hCv hI h1
      obtain ⟨tk, s2, h2, k2⟩ := k1.bind
      have hk : sizeOf k < n := by simp at hsz; omega
      have hCk : CtorsC (findConst pc.decls) Γ k := fun c ci hc hm => hCc c ci hc (.let_ hm)
      obtain ⟨hI2, htk, hm2⟩ := ih k hk hok.2 hwf.2 hCk _ _ _ _ hX hM hI1 h2
      obtain ⟨rfl, rfl⟩ := k2.pure
      refine ⟨hI2, .let_ htv htk, fun m hm => ?_⟩
      cases hm with
      | ctor he hc' =>
        exact hI1.reg_mono (fun X' hd hm' hx' hI' =>
          (ih k hk hok.2 hwf.2 hCk _ _ _ _ (hd.trans hX) (hM.ofMet hm' hx') hI' h2).1)
          (hm1 _ (.inl ⟨_, _, _, _, _, he, hc', rfl⟩))
      | proj he =>
        exact hI1.reg_mono (fun X' hd hm' hx' hI' =>
          (ih k hk hok.2 hwf.2 hCk _ _ _ _ (hd.trans hX) (hM.ofMet hm' hx') hI' h2).1)
          (hm1 _ (.inr ⟨_, _, _, he⟩))
      | let_ h => exact hm2 _ h
    | «fun» d k h =>
      simp only [codeTerm, funTerm] at hr
      simp only [codeOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
      simp only [codeWf, Bool.and_eq_true] at hwf
      obtain ⟨tb, s1, h1, k1⟩ := hr.bind
      have hd : sizeOf d.value < n := by
        have := sizeOf_funDecl_value d; simp at hsz; omega
      have hCd : CtorsC (findConst pc.decls) Γ d.value := fun c ci hc hm => hCc c ci hc (.funV hm)
      obtain ⟨hI1, htb, hm1⟩ := ih _ hd hok.1.2 hwf.1 hCd _ _ _ _ hX hM hI h1
      obtain ⟨tk, s2, h2, k2⟩ := k1.bind
      have hk : sizeOf k < n := by simp at hsz; omega
      have hCk : CtorsC (findConst pc.decls) Γ k := fun c ci hc hm => hCc c ci hc (.funK hm)
      obtain ⟨hI2, htk, hm2⟩ := ih k hk hok.2 hwf.2 hCk _ _ _ _ hX hM hI1 h2
      obtain ⟨rfl, rfl⟩ := k2.pure
      refine ⟨hI2, ?_, fun m hm => ?_⟩
      · rw [if_neg (by simpa using hok.1.1)]
        have hne : funParams d ≠ [] := by
          simpa [funParams] using hok.1.1
        exact .fun_ hne htb (lambdas_Lams _ _) htk
      · cases hm with
        | funV h =>
          exact hI1.reg_mono (fun X' hd' hm' hx' hI' =>
            (ih k hk hok.2 hwf.2 hCk _ _ _ _ (hd'.trans hX) (hM.ofMet hm' hx') hI' h2).1) (hm1 _ h)
        | funK h => exact hm2 _ h
    | jp d k =>
      simp only [codeTerm, funTerm] at hr
      simp only [codeOk, Bool.and_eq_true] at hok
      simp only [codeWf, Bool.and_eq_true] at hwf
      obtain ⟨tb, s1, h1, k1⟩ := hr.bind
      have hd : sizeOf d.value < n := by
        have := sizeOf_funDecl_value d; simp at hsz; omega
      have hCd : CtorsC (findConst pc.decls) Γ d.value := fun c ci hc hm => hCc c ci hc (.jpV hm)
      obtain ⟨hI1, htb, hm1⟩ := ih _ hd hok.1 hwf.1 hCd _ _ _ _ hX hM hI h1
      obtain ⟨tk, s2, h2, k2⟩ := k1.bind
      have hk : sizeOf k < n := by simp at hsz; omega
      have hCk : CtorsC (findConst pc.decls) Γ k := fun c ci hc hm => hCc c ci hc (.jpK hm)
      obtain ⟨hI2, htk, hm2⟩ := ih k hk hok.2 hwf.2 hCk _ _ _ _ hX hM hI1 h2
      obtain ⟨rfl, rfl⟩ := k2.pure
      refine ⟨hI2, ?_, fun m hm => ?_⟩
      · by_cases hp : d.params.isEmpty
        · rw [if_pos hp]
          exact .jp0 (by simpa [funParams] using hp) htb htk
        · rw [if_neg hp]
          exact .jp (by simpa [funParams] using hp) htb (lambdas_Lams _ _) htk
      · cases hm with
        | jpV h =>
          exact hI1.reg_mono (fun X' hd' hm' hx' hI' =>
            (ih k hk hok.2 hwf.2 hCk _ _ _ _ (hd'.trans hX) (hM.ofMet hm' hx') hI' h2).1) (hm1 _ h)
        | jpK h => exact hm2 _ h
    | jmp j args =>
      simp only [codeTerm] at hr
      obtain ⟨rfl, rfl⟩ := hr.pure
      refine ⟨hI, ?_, fun m hm => by cases hm⟩
      by_cases ha : args.isEmpty
      · rw [if_pos ha]
        have : args = #[] := by simpa using ha
        subst this; exact .jmp0
      · rw [if_neg ha, mkApps_eq, map_argTerm]
        exact .jmp (by simpa using ha)
    | cases cs =>
      simp only [codeTerm] at hr
      exact casesTerm_spec H (fun c' h' => ih c' (by omega)) hok hwf hX hG hM hCc hI hr
    | «return» x =>
      simp only [codeTerm] at hr
      obtain ⟨rfl, rfl⟩ := hr.pure
      exact ⟨hI, .return_, fun m hm => by cases hm⟩
    | unreach ty =>
      simp only [codeTerm] at hr
      obtain ⟨rfl, rfl⟩ := hr.pure
      exact ⟨hI, .unreach, fun m hm => by cases hm⟩
    | _ => contradiction

/-! ## The statements without extern constructors -/

/-- The adequacy statement for code of size below `n`: the run keeps the invariant (for every
`X`), returns a translation, and registers the inductives that the code meets. -/
def CodeAdequate (tc : TravCtx) (pc : PureCtx) (Γ : Ctx) (fix : Std.HashMap Name FVarId)
    (K : Name → Prop) (GD : Name → GlobalDecl → Prop) (P0 : Name → Prop) (n : Nat)
    (ic : Bool := false) : Prop :=
  ∀ c : Code .pure, sizeOf c < n → codeOk c = true → codeWf (findConst pc.decls) c ic = true →
    CtorsC (findConst pc.decls) Γ c →
    ∀ (X : InvX) s t s', X.decls = pc.decls → (∀ c, X.xa c → ExtC pc c) →
      Inv (findConst pc.decls) K GD P0 X s → Runs tc pc (codeTerm fix c) s t s' →
      Inv (findConst pc.decls) K GD P0 X s' ∧ TrCode Γ c t ∧
        ∀ n, Meets (findConst pc.decls) c n → Reg s' n

theorem CodeAdequate.toX {Γ : Ctx} {fix : Std.HashMap Name FVarId} {n : Nat}
    (h : CodeAdequate tc pc Γ fix K GD P0 n ic) : CodeAdequateX tc pc Γ noX fix K GD P0 n ic :=
  fun c h1 h2 h3 h4 X s t s' hX hM hI hr => h c h1 h2 h3 h4 X s t s' hX hM.xa hI hr

theorem letValueTerm_spec {Γ : Ctx} (hE : EnvWf pc) (hΓ : Γ.F = findConst pc.decls)
    (hcfg : tc.config = { intCtors := ic }) (hHc : ∀ n, K n → (∀ ci, findConst pc.decls n ≠ some (.ctorInfo ci)) →
      Γ.H n (.const (toKername n)))
    {fix : Std.HashMap Name FVarId} (hHf : ∀ n x, fix[n]? = some x → Γ.H n (.fvar x))
    (hKc : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → K c)
    {v : LetValue .pure} (hwf : letWf (findConst pc.decls) v = true) (hok : letValueOk v = true)
    (hX : X.decls = pc.decls) (hxa : ∀ c, X.xa c → ExtC pc c)
    (hCv : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) →
      LetMeets (findConst pc.decls) v ci.induct → Γ.C c)
    {s t s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (letValueTerm fix v : EraseT LcnfPureM LBTerm) s t s') :
    Inv (findConst pc.decls) K GD P0 X s' ∧ TrLet Γ v t ∧
      ∀ n, LetMeets (findConst pc.decls) v n → Reg s' n :=
  letValueTerm_specX hE hΓ hcfg hHc hHf hKc hwf hok hX gdx_noX (metX_noX hxa) hCv hI hr

theorem boolId_spec {Γ : Ctx} {fix : Std.HashMap Name FVarId} (H : Hyps tc pc Γ fix K ic)
    (hX : X.decls = pc.decls) (hxa : ∀ c, X.xa c → ExtC pc c)
    {s b s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (do
      let __do_lift ← liftM (LcnfBackend.inductInfo (m := LcnfPureM) ``Bool)
      let __do_lift ← register_inductive __do_lift
      pure __do_lift.fst : EraseT LcnfPureM InductiveId) s b s') :
    Inv (findConst pc.decls) K GD P0 X s' ∧ b = Γ.boolInd ∧ Reg s' ``Bool :=
  boolId_specX H hX gdx_noX (metX_noX hxa) hI hr

theorem withValue_spec {Γ : Ctx} {fix : Std.HashMap Name FVarId}
    {c : Cases .pure} (ih : CodeAdequate tc pc Γ fix K GD P0 (sizeOf (Code.cases c)) ic)
    (hok : codeOk (.cases c) = true) (hwf : codeWf (findConst pc.decls) (.cases c) ic = true)
    {n : Name} (hn : ctorFields (findConst pc.decls) n ≤ 1) {val : LBTerm}
    (hX : X.decls = pc.decls) (hxa : ∀ c, X.xa c → ExtC pc c)
    (hCc : ∀ ps code, LcnfProof.altFor c.alts.toList n = some (ps, code) →
      CtorsC (findConst pc.decls) Γ code)
    {s t s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (withValue fix c (FromLCNF.altFor c n) val : EraseT LcnfPureM LBTerm) s t s') :
    Inv (findConst pc.decls) K GD P0 X s' ∧ TrNat Γ val (LcnfProof.altFor c.alts.toList n) t ∧
      (∀ ps code, LcnfProof.altFor c.alts.toList n = some (ps, code) →
        ps.length = ctorFields (findConst pc.decls) n ∨ ps = []) ∧
      ∀ ps code m, LcnfProof.altFor c.alts.toList n = some (ps, code) →
        Meets (findConst pc.decls) code m → Reg s' m :=
  withValue_specX ih.toX hok hwf hn hX (metX_noX hxa) hCc hI hr

theorem codeTerm_spec {Γ : Ctx} {fix : Std.HashMap Name FVarId} (H : Hyps tc pc Γ fix K ic) :
    ∀ n, CodeAdequate tc pc Γ fix K GD P0 n ic :=
  fun n c h1 h2 h3 h4 X s t s' hX hxa hI hr =>
    codeTerm_specX H gdx_noX n c h1 h2 h3 h4 X s t s' hX (metX_noX hxa) hI hr

end LcnfProof.Sim.Adequacy
