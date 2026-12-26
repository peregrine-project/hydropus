import LcnfProof.PassBN.FixCode

/-!
#Origins with their code: the invariant of the compilation

`OriginCode`: the code of a lifted global, by origin (`LamCode` for a `λ`, `FixCode` for a
fixpoint definition). `NewCode st st'`: every origin of `st'` is an origin of `st` or has its
code. `Good x`: an action that extends the state (`Mono`) and whose runs add only origins with
their code, in a program `P` with origins `O` that contain those of the final state (`StIn`).
The combinators: `bind`, `mapM`, `forIn`, and the primitives that record no origin.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin} {R : List Kername}

/-- The code of the lifted global `f` with the origin `o`. -/
def OriginCode (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin)
    (R : List Kername) (f : Name) : Origin → Prop
  | .lam n b => LamCode lenv P O R f n b
  | .fix n mfix i => FixCode lenv P O R f n mfix i

/-- The origins of `st'` that are not origins of `st` have their code. -/
def NewCode (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin)
    (R : List Kername) (st st' : St) : Prop :=
  ∀ p ∈ st'.origins, p ∈ st.origins ∨ OriginCode lenv P O R p.1 p.2

theorem NewCode.refl (st : St) : NewCode lenv P O R st st := fun _ h => Or.inl h

theorem NewCode.trans {a b c : St} (h1 : NewCode lenv P O R a b) (h2 : NewCode lenv P O R b c) :
    NewCode lenv P O R a c := by
  intro p hp
  rcases h2 p hp with h | h
  · exact h1 p h
  · exact Or.inr h

theorem NewCode.of_origins {a b : St} (h : b.origins = a.origins) : NewCode lenv P O R a b :=
  fun p hp => Or.inl (h ▸ hp)

/-- An action that extends the state and adds only origins with their code. -/
structure Good {α : Type} (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin)
    (R : List Kername) (x : M α) : Prop where
  le : ∀ st a st', runM x lenv st = .ok (a, st') → St.Le st st'
  code : ∀ st a st', runM x lenv st = .ok (a, st') → StIn P O st' → NewCode lenv P O R st st'

/-- `bind`, where the continuation is needed only at the results of runs of `x`. -/
theorem Good.bind_run {α β : Type} {x : M α} {f : α → M β} (hx : Good lenv P O R x)
    (hf : ∀ a st st', runM x lenv st = .ok (a, st') → Good lenv P O R (f a)) :
    Good lenv P O R (x >>= f) := by
  refine ⟨fun st b st'' h => ?_, fun st b st'' h hst => ?_⟩
  · obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
    exact (hx.le _ _ _ h1).trans ((hf a _ _ h1).le _ _ _ h2)
  · obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
    have le := (hf a _ _ h1).le _ _ _ h2
    exact (hx.code _ _ _ h1 (hst.mono le)).trans ((hf a _ _ h1).code _ _ _ h2 hst)

theorem Good.bind {α β : Type} {x : M α} {f : α → M β} (hx : Good lenv P O R x)
    (hf : ∀ a, Good lenv P O R (f a)) : Good lenv P O R (x >>= f) :=
  Good.bind_run hx fun a _ _ _ => hf a

/-- An action whose runs keep the origins. -/
theorem Good.of_keep {α : Type} {x : M α} (hm : Mono x)
    (hk : ∀ st a st', runM x lenv st = .ok (a, st') → st'.origins = st.origins) :
    Good lenv P O R x :=
  ⟨hm.le lenv, fun st a st' h _ => NewCode.of_origins (hk st a st' h)⟩

theorem Good.pure {α : Type} (a : α) : Good lenv P O R (Pure.pure a : M α) :=
  Good.of_keep (Mono.pure a) fun st b st' h => by
    obtain ⟨-, rfl⟩ := runM_pure_ok.mp h; rfl

theorem Good.throw {α : Type} (e : PassBError) : Good lenv P O R (MonadExcept.throw e : M α) :=
  Good.of_keep (Mono.throw e) fun _ _ _ h => by cases h

theorem Good.throw' {α : Type} (e : PassBError) :
    Good lenv P O R (MonadExceptOf.throw e : M α) :=
  Good.of_keep (Mono.throw' e) fun _ _ _ h => by cases h

theorem Good.read : Good lenv P O R (MonadReader.read : M GlobalDeclarations) :=
  Good.of_keep Mono.read fun _ _ _ h => by cases h; rfl

theorem Good.freshVar : Good lenv P O R freshVar :=
  Good.of_keep Mono.freshVar fun _ _ _ h => by cases h; rfl

theorem Good.freshFun (hint : Name) : Good lenv P O R (PassB.freshFun hint) :=
  Good.of_keep (Mono.freshFun hint) fun _ _ _ h => by cases h; rfl

theorem Good.emitDecl (d : Decl .impure) : Good lenv P O R (PassB.emitDecl d) :=
  Good.of_keep (Mono.emitDecl d) fun _ _ _ h => by cases h; rfl

theorem Good.bindV (v : LetValue .impure) : Good lenv P O R (PassB.bindV v) :=
  Good.bind Good.freshVar fun _ => Good.pure _

theorem Good.mapM {α β : Type} {f : α → M β} (hf : ∀ a, Good lenv P O R (f a)) :
    ∀ l : List α, Good lenv P O R (l.mapM f)
  | [] => by simpa using Good.pure (lenv := lenv) (P := P) (O := O) (R := R) []
  | a :: l => by
    simp only [List.mapM_cons]
    exact Good.bind (hf a) fun _ => Good.bind (Good.mapM hf l) fun _ => Good.pure _

theorem Good.forIn {α β : Type} {f : α → β → M (ForInStep β)} (hf : ∀ a b, Good lenv P O R (f a b)) :
    ∀ (l : List α) (b : β), Good lenv P O R (ForIn.forIn l b f)
  | [], b => by simpa using Good.pure (lenv := lenv) (P := P) (O := O) (R := R) b
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine Good.bind (hf a b) fun r => ?_
    cases r with
    | done b' => exact Good.pure _
    | yield b' => exact Good.forIn hf l b'

/-- One step of a proof of `Good`. -/
macro "ngood_step" : tactic => `(tactic| first
  | exact Good.pure _ | exact Good.freshVar | exact Good.freshFun _ | exact Good.emitDecl _
  | exact Good.read | exact Good.throw _ | exact Good.throw' _ | exact Good.bindV _
  | apply Good.bind | apply Good.mapM | apply Good.forIn | (intro) | split)

theorem Good.ctorArity (ind : InductiveId) (c : Nat) : Good lenv P O R (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity; repeat ngood_step

theorem Good.materialize (a : Atom) : Good lenv P O R (PassB.materialize a) := by
  unfold PassB.materialize; repeat ngood_step

theorem Good.mat (p : Ctx × Atom) : Good lenv P O R (PassB.mat p) := by
  unfold PassB.mat; repeat (first | exact Good.materialize _ | ngood_step)

theorem Good.boxV : Good lenv P O R PassB.boxV := Good.bindV _

theorem Good.boxes : ∀ n, Good lenv P O R (PassB.boxes n)
  | 0 => Good.pure _
  | n + 1 => by
    unfold PassB.boxes
    exact Good.bind Good.boxV fun _ => Good.bind (Good.boxes n) fun _ => Good.pure _

theorem Good.lookupAll (Γ : List FVarId) (is : List Nat) : Good lenv P O R (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll; repeat ngood_step

theorem Good.fixVals (fs : List Name) (qs : List FVarId) : Good lenv P O R (PassB.fixVals fs qs) := by
  unfold PassB.fixVals; repeat ngood_step

theorem Good.fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name) :
    Good lenv P O R (PassB.fixPrelude n fvs fs) := by
  unfold PassB.fixPrelude; repeat (first | exact Good.fixVals _ _ | ngood_step)

end LcnfProof.PassB.N
