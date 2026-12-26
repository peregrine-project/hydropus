import LcnfProof.PassBN.InvTerm
import LcnfProof.PassBN.Prog1

/-!
# Pass B is correct on programs, from the checks and the wrappers

`compileProgramM_good`: the run of `compileProgramM t` records only origins with their code, when
the main term and the bodies of the reachable constants are closed and the reachable constants are
closed under references (the conditions of `progCheck`). So the hypotheses of `passB_correct1` on the
code of the lifted globals follow from `progCheck` (`passB_originCode`). `passB_correct2`: pass B is
correct under `ProgHyp2`, the checks of `progCheck` and the behaviour of the constructor wrappers.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin} {R : List Kername}

theorem Good.forIn_mem {α β : Type} {f : α → β → M (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, Good lenv P O R (f a b)) → ∀ (b : β),
      Good lenv P O R (ForIn.forIn l b f)
  | [], _, b => by simpa using Good.pure (lenv := lenv) (P := P) (O := O) (R := R) b
  | a :: l, hf, b => by
    simp only [List.forIn_cons]
    refine Good.bind (hf a (List.mem_cons_self ..) b) fun r => ?_
    cases r with
    | done b' => exact Good.pure _
    | yield b' => exact Good.forIn_mem l (fun a ha => hf a (List.mem_cons_of_mem _ ha)) b'

theorem Good.wrapDecl (ind : InductiveId) (c : Nat) : Good lenv P O R (PassB.wrapDecl ind c) := by
  unfold PassB.wrapDecl; repeat ngood_step'

theorem Good.boxDecl : Good lenv P O R PassB.boxDecl := by
  unfold PassB.boxDecl; repeat ngood_step'

theorem scoped_of_closedn {t : LBTerm} (h : closedn 0 t = true) : Scoped 0 t := by
  intro i hi
  rw [occ_of_closedn t 0 i h (Nat.zero_le _)] at hi
  cases hi

/-- The compilation of a program records only origins with their code. -/
theorem compileProgramM_good {t : LBTerm} (hcl : closedn 0 t = true)
    (hmain : ∀ kn ∈ constsOf t, kn ∈ reachable lenv t)
    (hreach : ∀ kn ∈ reachable lenv t, ∀ b, (∃ d, lookupConst lenv kn = some d ∧ d.cst_body = some b) →
      closedn 0 b = true ∧ ∀ kn' ∈ constsOf b, kn' ∈ reachable lenv t) :
    Good lenv P O (reachable lenv t) (compileProgramM t) := by
  simp only [compileProgramM]
  refine Good.bind_run Good.read fun l s s' hr => ?_
  cases hr
  refine Good.bind (Good.forIn_mem _ (fun kn hkn _ => ?_) _) fun _ => ?_
  · split
    · rename_i b hl
      obtain ⟨hcb, hcs⟩ := hreach kn hkn b ⟨_, hl, rfl⟩
      have ih := compileTerm_good (lenv := lenv) (P := P) (O := O) (R := reachable lenv t) [] b
        (scoped_of_closedn hcb) hcs
      repeat (first | exact ih | ngood_step')
    · repeat ngood_step'
    · repeat ngood_step'
  · have ih := compileTerm_good (lenv := lenv) (P := P) (O := O) (R := reachable lenv t) [] t
      (scoped_of_closedn hcl) hmain
    repeat (first | exact ih | exact Good.boxDecl | exact Good.wrapDecl _ _ | ngood_step')

theorem originOf_mem {out : PassBOut} {f : Name} {o : Origin} (h : originOf out f = some o) :
    (f, o) ∈ out.origins := by
  simp only [originOf, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have h1 := List.mem_of_find?_eq_some hp
  have h2 := List.find?_some hp
  simp only [beq_iff_eq] at h2
  rw [← h2]; exact h1

/-- Every origin of the output of `passB` has its code, under the checks of `progCheck`. -/
theorem passB_originCode {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hchk : progCheck lenv t out = true) :
    ∀ f o, originOf out f = some o →
      OriginCode lenv (progOfDecls out.decls) (originOf out) (reachable lenv t) f o := by
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  simp only [progCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, memK_iff] at hchk
  obtain ⟨⟨⟨⟨⟨hn, ho⟩, hcl⟩, hmain⟩, hreach⟩, -⟩ := hchk
  have hst := stIn_final hn ho
  have hg := compileProgramM_good (P := progOfDecls s.decls) (O := originOf ⟨s.decls, s.origins⟩)
    hcl hmain (fun kn hkn b ⟨d, hl, hb⟩ => by
      have hr := hreach kn hkn
      rw [hl] at hr
      obtain ⟨bd⟩ := d
      simp only at hb; subst hb
      simpa [Bool.and_eq_true, List.all_eq_true, memK_iff] using hr)
  have hN := hg.code _ _ _ hs hst
  intro f o hf
  rcases hN _ (originOf_mem hf) with h | h
  · simp at h
  · exact h

/-- The hypotheses of `passB_correct2`: the checks and the wrappers. -/
structure ProgHyp2 (lenv : GlobalDeclarations) (t : LBTerm) (out : PassBOut) : Prop where
  check : progCheck lenv t out = true
  wrap : ∀ (ind : InductiveId) (c : Nat) mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) →
    0 < mib.npars + cb.nargs →
    WrapSem (progOfDecls out.decls) (ctorWrapName lenv ind c) (ctorInfo ind c (mib.npars + cb.nargs))

theorem ProgHyp2.toProgHyp1 {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (HP : ProgHyp2 lenv t out) : ProgHyp1 lenv t out :=
  ⟨HP.check, HP.wrap, fun f n b h => passB_originCode hout HP.check f _ h,
    fun f n mfix i h => passB_originCode hout HP.check f _ h⟩

/-- **Pass B is correct on programs** under the checks of `progCheck` and the wrappers. -/
theorem passB_correct2 {lenv : GlobalDeclarations} {t : LBTerm} {v : EVal} {out : PassBOut}
    (h : EvalEnv lenv [] t v) (hout : passBOut lenv t = .ok out) (HP : ProgHyp2 lenv t out) :
    ∃ n w, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      W lenv (originOf out) v w :=
  passB_correct1 h hout (HP.toProgHyp1 hout)

end LcnfProof.PassB.N
