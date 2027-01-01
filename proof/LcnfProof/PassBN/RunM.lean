import LcnfProof.PassBN.Spec

/-!
# Runs of the compilation monad of pass B

`runM x lenv st` runs an action of `M` (`PassB/Compile.lean`) from the state `st` in the λ□
environment `lenv`. The equations of `runM` on the primitives of the compiler, the inversion of a
successful `bind`, and the monotonicity of the state (`St.Le`: the declarations and origins only
grow, the variable counter only increases) along every action built from them, in particular along
`compileTerm` (`compileTerm_mono`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

instance : LawfulBEq FVarId where
  eq_of_beq {a b} h := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    have : (a == b) = true := h
    rw [eq_of_beq this]
  rfl {a} := by obtain ⟨a⟩ := a; exact beq_self_eq_true a

/-- A run of an action of `M`. -/
abbrev runM {α : Type} (x : M α) (lenv : GlobalDeclarations) (st : St) :
    Except PassBError (α × St) :=
  (x.run st).run lenv

theorem runM_bind_ok {α β : Type} {x : M α} {f : α → M β} {lenv : GlobalDeclarations}
    {st st'' : St} {b : β} :
    runM (x >>= f) lenv st = .ok (b, st'') ↔
      ∃ a st', runM x lenv st = .ok (a, st') ∧ runM (f a) lenv st' = .ok (b, st'') := by
  simp only [runM, StateT.run_bind]
  show (do let p ← (x.run st).run lenv; ((f p.1).run p.2).run lenv) = _ ↔ _
  cases h : (x.run st).run lenv with
  | error e => simp [bind, Except.bind]
  | «ok» p =>
    obtain ⟨a, st'⟩ := p
    simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨a, st', ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨e1, e2⟩, h⟩ => e1 ▸ e2 ▸ h⟩

theorem runM_pure {α : Type} {a : α} {lenv : GlobalDeclarations} {st : St} :
    runM (pure a : M α) lenv st = .ok (a, st) := rfl

theorem runM_pure_ok {α : Type} {a b : α} {lenv : GlobalDeclarations} {st st' : St} :
    runM (pure a : M α) lenv st = .ok (b, st') ↔ a = b ∧ st = st' := by
  simp [runM_pure]

theorem runM_throw {α : Type} {e : PassBError} {lenv : GlobalDeclarations} {st : St} :
    runM (throw e : M α) lenv st = .error e := rfl

theorem runM_read {lenv : GlobalDeclarations} {st : St} :
    runM (read : M GlobalDeclarations) lenv st = .ok (lenv, st) := rfl

theorem runM_freshVar {lenv : GlobalDeclarations} {st : St} :
    runM freshVar lenv st = .ok (⟨.num `_pb st.nextVar⟩, { st with nextVar := st.nextVar + 1 }) :=
  rfl

theorem runM_freshFun {hint : Name} {lenv : GlobalDeclarations} {st : St} :
    runM (freshFun hint) lenv st = .ok (.num hint st.nextFun, { st with nextFun := st.nextFun + 1 }) :=
  rfl

theorem runM_emitDecl {d : Decl .impure} {lenv : GlobalDeclarations} {st : St} :
    runM (emitDecl d) lenv st = .ok ((), { st with decls := st.decls.push d }) := rfl

theorem runM_recordOrigin {f : Name} {o : Origin} {lenv : GlobalDeclarations} {st : St} :
    runM (recordOrigin f o) lenv st = .ok ((), { st with origins := (f, o) :: st.origins }) := rfl

/-! ## The order of states -/

/-- `st'` extends `st`: more declarations (at the end), more origins (at the front), a larger
variable counter. -/
structure St.Le (st st' : St) : Prop where
  decls : ∃ ds, st'.decls.toList = st.decls.toList ++ ds
  origins : ∃ os, st'.origins = os ++ st.origins
  nextVar : st.nextVar ≤ st'.nextVar

theorem St.Le.refl (st : St) : St.Le st st := ⟨⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _⟩

theorem St.Le.trans {a b c : St} (h1 : St.Le a b) (h2 : St.Le b c) : St.Le a c := by
  obtain ⟨⟨d1, e1⟩, ⟨o1, f1⟩, n1⟩ := h1
  obtain ⟨⟨d2, e2⟩, ⟨o2, f2⟩, n2⟩ := h2
  exact ⟨⟨d1 ++ d2, by rw [e2, e1, List.append_assoc]⟩, ⟨o2 ++ o1, by rw [f2, f1, List.append_assoc]⟩,
    Nat.le_trans n1 n2⟩

/-- Every successful run of `x` extends the state. -/
structure Mono {α : Type} (x : M α) : Prop where
  le : ∀ lenv st a st', runM x lenv st = .ok (a, st') → St.Le st st'

theorem Mono.bind {α β : Type} {x : M α} {f : α → M β} (hx : Mono x) (hf : ∀ a, Mono (f a)) :
    Mono (x >>= f) := by
  constructor
  intro lenv st b st'' h
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  exact (hx.le _ _ _ _ h1).trans ((hf a).le _ _ _ _ h2)

theorem Mono.pure {α : Type} (a : α) : Mono (Pure.pure a : M α) := by
  constructor
  intro lenv st b st' h
  obtain ⟨-, rfl⟩ := runM_pure_ok.mp h
  exact St.Le.refl _

theorem Mono.throw {α : Type} (e : PassBError) : Mono (MonadExcept.throw e : M α) := by
  constructor
  intro lenv st b st' h
  cases h

theorem Mono.throw' {α : Type} (e : PassBError) : Mono (MonadExceptOf.throw e : M α) := by
  constructor
  intro lenv st b st' h
  cases h

theorem Mono.read : Mono (MonadReader.read : M GlobalDeclarations) := by
  constructor
  intro lenv st b st' h
  cases h
  exact St.Le.refl _

theorem Mono.freshVar : Mono freshVar := by
  constructor
  intro lenv st b st' h
  cases h
  exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_succ _⟩

theorem Mono.freshFun (hint : Name) : Mono (PassB.freshFun hint) := by
  constructor
  intro lenv st b st' h
  cases h
  exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _⟩

theorem Mono.emitDecl (d : Decl .impure) : Mono (PassB.emitDecl d) := by
  constructor
  intro lenv st b st' h
  cases h
  exact ⟨⟨[d], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _⟩

theorem Mono.recordOrigin (f : Name) (o : Origin) : Mono (PassB.recordOrigin f o) := by
  constructor
  intro lenv st b st' h
  cases h
  exact ⟨⟨[], by simp⟩, ⟨[(f, o)], by simp⟩, Nat.le_refl _⟩

theorem Mono.bindV (v : LetValue .impure) : Mono (PassB.bindV v) :=
  Mono.bind Mono.freshVar fun _ => Mono.pure _

theorem Mono.mapM {α β : Type} {f : α → M β} (hf : ∀ a, Mono (f a)) :
    ∀ l : List α, Mono (l.mapM f)
  | [] => by simpa using Mono.pure []
  | a :: l => by
    simp only [List.mapM_cons]
    exact Mono.bind (hf a) fun _ => Mono.bind (Mono.mapM hf l) fun _ => Mono.pure _

theorem Mono.forIn {α β : Type} {f : α → β → M (ForInStep β)} (hf : ∀ a b, Mono (f a b)) :
    ∀ (l : List α) (b : β), Mono (ForIn.forIn l b f)
  | [], b => by simpa using Mono.pure b
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine Mono.bind (hf a b) fun r => ?_
    cases r with
    | done b' => exact Mono.pure _
    | yield b' => exact Mono.forIn hf l b'

/-- One step of a monotonicity proof. -/
macro "nmono_step" : tactic => `(tactic| first
  | exact Mono.pure _ | exact Mono.freshVar | exact Mono.freshFun _ | exact Mono.emitDecl _
  | exact Mono.recordOrigin _ _ | exact Mono.read | exact Mono.throw _ | exact Mono.throw' _
  | exact Mono.bindV _
  | apply Mono.bind | apply Mono.mapM | apply Mono.forIn | (intro) | split)

theorem Mono.ctorArity (ind : InductiveId) (c : Nat) : Mono (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity; repeat nmono_step

theorem Mono.materialize (a : Atom) : Mono (PassB.materialize a) := by
  unfold PassB.materialize; repeat nmono_step

theorem Mono.mat (p : Ctx × Atom) : Mono (PassB.mat p) := by
  unfold PassB.mat; repeat (first | exact Mono.materialize _ | nmono_step)

theorem Mono.boxV : Mono PassB.boxV := Mono.bindV _

theorem Mono.boxes : ∀ n, Mono (PassB.boxes n)
  | 0 => Mono.pure _
  | n + 1 => by
    unfold PassB.boxes
    exact Mono.bind Mono.boxV fun _ => Mono.bind (Mono.boxes n) fun _ => Mono.pure _

theorem Mono.lookupAll (Γ : List FVarId) (is : List Nat) : Mono (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll; repeat nmono_step

theorem Mono.fixVals (fs : List Name) (qs : List FVarId) : Mono (PassB.fixVals fs qs) := by
  unfold PassB.fixVals; repeat nmono_step

theorem Mono.fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name) :
    Mono (PassB.fixPrelude n fvs fs) := by
  unfold PassB.fixPrelude; repeat (first | exact Mono.fixVals _ _ | nmono_step)

/-- One step of a monotonicity proof, with the helpers of `compileTerm`. -/
macro "nmono_step'" : tactic => `(tactic| first
  | exact Mono.materialize _ | exact Mono.mat _ | exact Mono.boxV | exact Mono.boxes _
  | exact Mono.lookupAll _ _ | exact Mono.fixPrelude _ _ _ | exact Mono.ctorArity _ _
  | nmono_step)

theorem Mono.appGenK {cf ca : M (Ctx × Atom)} (hf : Mono cf) (ha : Mono ca) :
    Mono (N.appGenK cf ca) := by
  unfold N.appGenK; repeat (first | exact hf | exact ha | nmono_step')

theorem Mono.boolConv (s : FVarId) : Mono (N.boolConv s) := by
  unfold N.boolConv; repeat nmono_step'

theorem Mono.natCall (op : AsmNat.NatOp) (xs : List FVarId) : Mono (N.natCall op xs) := by
  unfold N.natCall; repeat (first | exact Mono.boolConv _ | nmono_step')

theorem Mono.argSnoc {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)} (hs : Mono cs)
    (ha : Mono ca) : Mono (N.argSnoc cs ca) := by
  unfold N.argSnoc; repeat (first | exact hs | exact ha | nmono_step')

theorem Mono.appNat (f : LBTerm) {cs : M (Ctx × List FVarId)} {ca cf : M (Ctx × Atom)}
    (hs : Mono cs) (ha : Mono ca) (hf : Mono cf) : Mono (N.appNat f cs ca cf) := by
  unfold N.appNat
  repeat (first | exact Mono.argSnoc hs ha | exact Mono.natCall _ _ | exact Mono.appGenK hf ha |
    nmono_step')

set_option hygiene false in
/-- A monotonicity step inside the mutual proof for `compileTerm`. -/
macro "nmono_rec" : tactic => `(tactic| repeat (first
  | with_reducible exact compileTerm_mono _ _
  | with_reducible exact compileAlts_mono _ _ _ _ _ _ _
  | with_reducible exact compileFix_mono _ _ _ _ _
  | nmono_step'))

set_option maxHeartbeats 2000000 in
mutual
theorem compileTerm_mono (Γ : List FVarId) : ∀ t, Mono (compileTerm Γ t)
  | .box | .bvar _ | .fvar _ | .prim ⟨.primInt, _⟩ | .const _ | .construct _ _ []
  | .construct _ _ (_ :: _) => by
    simp only [compileTerm]; nmono_rec
  | .lambda _ b => by simp only [compileTerm]; split <;> nmono_rec
  | .letIn _ b0 b1 => by simp only [compileTerm]; nmono_rec
  | .app f a => by
    rw [compileTerm_app]
    exact Mono.appNat f (compileArgs_mono Γ f) (compileTerm_mono Γ a) (compileTerm_mono Γ f)
  | .proj _ d => by simp only [compileTerm]; nmono_rec
  | .case (ind, pars) d [] => by simp only [compileTerm]; nmono_rec
  | .case (ind, pars) d [(ns, f)] => by simp only [compileTerm]; nmono_rec
  | .case (ind, pars) d (b1 :: b2 :: brs) => by simp only [compileTerm]; nmono_rec
  | .fix defs idx => by simp only [compileTerm]; nmono_rec
termination_by t => sizeOf t

theorem compileArgs_mono (Γ : List FVarId) : ∀ t, Mono (compileArgs Γ t)
  | .app f a => by
    rw [compileArgs_app]; exact Mono.argSnoc (compileArgs_mono Γ f) (compileTerm_mono Γ a)
  | .box | .bvar _ | .fvar _ | .prim _ | .lambda _ _ | .letIn _ _ _ | .const _
  | .construct _ _ _ | .case _ _ _ | .proj _ _ | .fix _ _ => by
    rw [compileArgs_nil Γ (by simp)]; exact Mono.pure _
termination_by t => sizeOf t

theorem compileAlts_mono (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId)
    (c : Nat) : ∀ brs, Mono (compileAlts Γ ind pars x j c brs)
  | [] => by simp only [compileAlts]; nmono_rec
  | (ns, t) :: brs => by simp only [compileAlts]; nmono_rec
termination_by brs => sizeOf brs

theorem compileFix_mono (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, Mono (compileFix n fvs fs i defs)
  | [] => by simp only [compileFix]; nmono_rec
  | ⟨na, b, ra⟩ :: ds => by cases b <;> simp only [compileFix] <;> nmono_rec
termination_by defs => sizeOf defs
end

end LcnfProof.PassB.N

namespace LcnfProof.PassB.N

theorem runM_read_bind {α : Type} {f : GlobalDeclarations → M α} {lenv : GlobalDeclarations}
    {st : St} : runM (read >>= f) lenv st = runM (f lenv) lenv st := rfl

/-- An application whose head is not a direct call compiles to the generic code. -/
theorem runM_compileTerm_app_gen {lenv : GlobalDeclarations} {st : St} {Γ : List FVarId}
    {f a : LBTerm} (h : natHead lenv f = none) :
    runM (compileTerm Γ (.app f a)) lenv st =
      runM (N.appGenK (compileTerm Γ f) (compileTerm Γ a)) lenv st := by
  rw [compileTerm_app, N.appNat, runM_read_bind, h]

/-- An application whose head is a realised operation with all arguments but one compiles to the
direct call. -/
theorem runM_compileTerm_app_nat {lenv : GlobalDeclarations} {st : St} {Γ : List FVarId}
    {f a : LBTerm} {op : AsmNat.NatOp} (h : natHead lenv f = some op) :
    runM (compileTerm Γ (.app f a)) lenv st =
      runM (do
        let (c0, xs) ← compileArgs Γ (.app f a)
        let (cr, r) ← natCall op xs
        return (c0 ∘ cr, .var r)) lenv st := by
  rw [compileTerm_app, compileArgs_app, N.appNat, runM_read_bind, h]

end LcnfProof.PassB.N
