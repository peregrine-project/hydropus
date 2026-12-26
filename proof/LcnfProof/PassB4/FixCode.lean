import LcnfProof.PassB4.FixVals

/-!
# The code of a fixpoint global

`fixDeclM n fvs fs i d`: the declaration that `compileFix` emits for definition `i` (`d`) of a
block, in its two shapes (a `λ` body is entered directly; another body is evaluated and applied to
the argument). `runM_compileFix_cons`: `compileFix` on `d :: ds` runs `fixDeclM` and emits its
result. `FixCode`: the global `f` of definition `i` of the block `mfix` compiled in an environment
of length `n` is the output of `fixDeclM` at some state, the globals of the block have the origins
and arities of the block, and the free indices and constants of the block are bounded.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

/-- The declaration of the global of definition `i` (`d`) of a fixpoint block, as `compileFix`
builds it. -/
def fixDeclM (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    @FixDef LBTerm → M (Decl .impure)
  | ⟨_, .lambda _ b, _⟩ => do
    let (qs, x, cv, Γ') ← fixPrelude n fvs fs
    let (cb, r) ← mat (← compileTerm (x :: Γ') b)
    return mkDecl (fs.getD i .anonymous) (qs ++ [x]) (cv (cb (.return r)))
  | d => do
    let (qs, x, cv, Γ') ← fixPrelude n fvs fs
    let (cb, v) ← mat (← compileTerm Γ' d.body)
    let (ca, r) ← bindV (.fvar v (args [x]))
    return mkDecl (fs.getD i .anonymous) (qs ++ [x]) (cv (cb (ca (.return r))))

theorem runM_compileFix_cons {n : Nat} {fvs : List Nat} {fs : List Name} {i : Nat}
    {d : @FixDef LBTerm} {ds : List (@FixDef LBTerm)} {st st' : St} {u : Unit}
    (h : runM (compileFix n fvs fs i (d :: ds)) lenv st = .ok (u, st')) :
    ∃ dcl s1, runM (fixDeclM n fvs fs i d) lenv st = .ok (dcl, s1) ∧
      runM (compileFix n fvs fs (i + 1) ds) lenv { s1 with decls := s1.decls.push dcl } =
        .ok (u, st') := by
  obtain ⟨na, b, ra⟩ := d
  cases b
  case lambda nb bb =>
    simp only [compileFix] at h
    obtain ⟨⟨qs, x, cv, Γ'⟩, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨cb0, st2, h3, h4⟩ := runM_bind_ok.mp h2
    obtain ⟨⟨cb, r⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
    obtain ⟨u1, st4, h7, h8⟩ := runM_bind_ok.mp h6
    rw [runM_emitDecl] at h7
    cases h7
    refine ⟨_, st3, ?_, h8⟩
    simp only [fixDeclM]
    exact runM_bind_ok.mpr ⟨_, st1, h1, runM_bind_ok.mpr ⟨_, st2, h3,
      runM_bind_ok.mpr ⟨_, st3, h5, rfl⟩⟩⟩
  all_goals
    simp only [compileFix] at h
    obtain ⟨⟨qs, x, cv, Γ'⟩, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨cb0, st2, h3, h4⟩ := runM_bind_ok.mp h2
    obtain ⟨⟨cb, v⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
    obtain ⟨⟨ca, r⟩, st4, h7, h8⟩ := runM_bind_ok.mp h6
    obtain ⟨u1, st5, h9, h10⟩ := runM_bind_ok.mp h8
    rw [runM_emitDecl] at h9
    cases h9
    refine ⟨_, st4, ?_, h10⟩
    simp only [fixDeclM]
    exact runM_bind_ok.mpr ⟨_, st1, h1, runM_bind_ok.mpr ⟨_, st2, h3,
      runM_bind_ok.mpr ⟨_, st3, h5, runM_bind_ok.mpr ⟨_, st4, h7, rfl⟩⟩⟩⟩

theorem Mono.fixDeclM (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) (d : @FixDef LBTerm) :
    Mono (PassB.fixDeclM n fvs fs i d) := by
  obtain ⟨na, b, ra⟩ := d
  cases b <;> simp only [PassB.fixDeclM] <;>
    repeat (first | exact compileTerm_mono _ _ | mono_step')

/-! ## Free indices and constants of a block -/

theorem occD_of_getElem? {k i : Nat} :
    ∀ {mfix : List (@FixDef LBTerm)} {d : @FixDef LBTerm}, mfix[i]? = some d →
      occ k d.body = true → occD k mfix = true
  | [], _, h, _ => by simp at h
  | d' :: ds, d, h, ho => by
    cases i with
    | zero =>
      simp at h; subst h
      simp [occD, ho]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simp [occD, occD_of_getElem? (i := i) h ho]

theorem constsOfD_of_getElem? {i : Nat} :
    ∀ {mfix : List (@FixDef LBTerm)} {d : @FixDef LBTerm}, mfix[i]? = some d →
      ∀ kn ∈ constsOf d.body, kn ∈ constsOfD mfix
  | [], _, h, _, _ => by simp at h
  | d' :: ds, d, h, kn, hk => by
    cases i with
    | zero =>
      simp at h; subst h
      simp [constsOfD, hk]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simp [constsOfD, constsOfD_of_getElem? (i := i) h kn hk]

/-! ## The code of a fixpoint global -/

/-- The code of the global `f` of definition `i` of the block `mfix`, compiled in an environment
of length `n`. -/
def FixCode (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin)
    (R : List Kername) (f : Name) (n : Nat) (mfix : List (@FixDef LBTerm)) (i : Nat) : Prop :=
  (∀ k, occD (k + mfix.length) mfix = true → k < n) ∧ (∀ kn ∈ constsOfD mfix, kn ∈ R) ∧
  ∃ (fs : List Name) (d : @FixDef LBTerm) (s s' : St) (dcl : Decl .impure),
    mfix[i]? = some d ∧ fs.length = mfix.length ∧ fs[i]? = some f ∧
    (∀ j < fs.length, O (fs.getD j .anonymous) = some (.fix n mfix j) ∧
      P.arity? (fs.getD j .anonymous) = some ((freeAboveD n mfix.length mfix).length + 1)) ∧
    runM (fixDeclM n (freeAboveD n mfix.length mfix) fs i d) lenv s = .ok (dcl, s') ∧
    StIn P O s' ∧ P.decl? f = some dcl

end LcnfProof.PassB
