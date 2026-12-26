import LcnfProof.Sim.Rel

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

variable (tc : TravCtx) (pc : PureCtx)

/-- `x` run in state `s` (with the reader contexts `tc`, `pc` and some counter of fresh variables)
returns `a` in state `s'`. -/
def Runs {α} (x : EraseT LcnfPureM α) (s : ErasureState) (a : α) (s' : ErasureState) : Prop :=
  ∃ ls ls', x s tc pc ls = .ok ((a, s'), ls')

variable {tc pc}

theorem Runs.bind {α β} {x : EraseT LcnfPureM α} {f : α → EraseT LcnfPureM β} {s b s''}
    (h : Runs tc pc (x >>= f) s b s'') : ∃ a s', Runs tc pc x s a s' ∧ Runs tc pc (f a) s' b s'' := by
  obtain ⟨ls, ls', h⟩ := h
  have : (x >>= f) s tc pc ls = (match x s tc pc ls with
      | .ok ((a, s'), ls') => f a s' tc pc ls'
      | .error e => .error e) := by
    show (StateT.bind x f) s tc pc ls = _
    unfold StateT.bind
    show ReaderT.bind (x s) _ tc pc ls = _
    unfold ReaderT.bind
    show ReaderT.bind (x s tc) _ pc ls = _
    unfold ReaderT.bind
    show StateT.bind (x s tc pc) _ ls = _
    unfold StateT.bind
    show Except.bind (x s tc pc ls) _ = _
    rcases x s tc pc ls with _ | ⟨⟨a, s'⟩, ls'⟩ <;> rfl
  rw [this] at h
  split at h
  · exact ⟨_, _, ⟨_, _, by assumption⟩, ⟨_, _, h⟩⟩
  · cases h

theorem Runs.pure {α} {a b : α} {s s'} (h : Runs tc pc (Pure.pure a : EraseT LcnfPureM α) s b s') :
    b = a ∧ s' = s := by
  obtain ⟨ls, ls', h⟩ := h
  simp only [Pure.pure, StateT.pure, ReaderT.pure, Except.pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem Runs.lift {α} {y : LcnfPureM α} {s a s'}
    (h : Runs tc pc (monadLift y : EraseT LcnfPureM α) s a s') :
    s' = s ∧ ∃ ls ls', y pc ls = .ok (a, ls') := by
  obtain ⟨ls, ls', h⟩ := h
  change (Except.bind (y pc ls) fun p => .ok ((p.1, s), p.2)) = _ at h
  rcases hy : y pc ls with _ | ⟨b, ls''⟩ <;> rw [hy] at h <;> cases h
  exact ⟨rfl, _, _, hy⟩

theorem Runs.get {s a s'} (h : Runs tc pc (MonadState.get : EraseT LcnfPureM ErasureState) s a s') :
    a = s ∧ s' = s := by
  obtain ⟨ls, ls', h⟩ := h
  cases h; exact ⟨rfl, rfl⟩

theorem Runs.read {s a s'} (h : Runs tc pc (MonadReader.read : EraseT LcnfPureM TravCtx) s a s') :
    a = tc ∧ s' = s := by
  obtain ⟨ls, ls', h⟩ := h
  cases h; exact ⟨rfl, rfl⟩

theorem Runs.modify {f : ErasureState → ErasureState} {s a s'}
    (h : Runs tc pc (modify f : EraseT LcnfPureM Unit) s a s') : s' = f s := by
  obtain ⟨ls, ls', h⟩ := h
  cases h; rfl

theorem Runs.error {α} {msg : String} {s a s'}
    (h : Runs tc pc (Backend.error (m := LcnfPureM) msg : EraseT LcnfPureM α) s a s') : False := by
  obtain ⟨ls, ls', h⟩ := h
  cases h

theorem Runs.fail {α} [Inhabited α] {msg : String} {s a s'}
    (h : Runs tc pc (Backend.fail (m := LcnfPureM) msg : EraseT LcnfPureM α) s a s') : False := by
  obtain ⟨ls, ls', h⟩ := h
  cases h

theorem Runs.find {n : Name} {s a s'}
    (h : Runs tc pc (Backend.findConst? (m := LcnfPureM) n : EraseT LcnfPureM _) s a s') :
    a = findConst pc.decls n ∧ s' = s := by
  obtain ⟨ls, ls', h⟩ := h
  cases h; exact ⟨rfl, rfl⟩

theorem Runs.isExtern {n : Name} {s a s'}
    (h : Runs tc pc (Backend.isExtern (m := LcnfPureM) n : EraseT LcnfPureM _) s a s') :
    a = pc.view.isExtern n ∧ s' = s := by
  obtain ⟨ls, ls', h⟩ := h
  cases h; exact ⟨rfl, rfl⟩

theorem Runs.inductInfo {n : Name} {s a s'}
    (h : Runs tc pc (LcnfBackend.inductInfo (m := LcnfPureM) n : EraseT LcnfPureM _) s a s') :
    findConst pc.decls n = some (.inductInfo a) ∧ s' = s := by
  obtain ⟨ls, ls', h⟩ := h
  change (Except.bind (LcnfPureM.inductInfo n pc ls) fun p => .ok ((p.1, s), p.2)) = _ at h
  rcases hy : LcnfPureM.inductInfo n pc ls with _ | ⟨b, ls''⟩ <;> rw [hy] at h <;> cases h
  refine ⟨?_, rfl⟩
  change (match findConst pc.decls n with
    | some (.inductInfo iv) => (Pure.pure iv : LcnfPureM _)
    | some _ => throw (EraseError.failed s!"'{n}' is not an inductive type")
    | none => throw (EraseError.outOfFragment s!"unknown constant {n}")) pc ls = _ at hy
  revert hy
  rcases findConst pc.decls n with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _⟩ <;> intro hy <;> cases hy
  rfl

end LcnfProof.Sim.Adequacy
