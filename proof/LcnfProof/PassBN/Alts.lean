import LcnfProof.PassBN.SimCase

/-!
# The alternatives of a compiled `case`

`compileAlts` from the constructor `c0` gives one `ctorAlt` per branch, the `i`-th for the tag
`c0 + i` (`compileAlts_inv`). `cases` on the tag `t` selects the first alternative with this tag, or
else the default alternative (`altForTag_eq`, with `altSel`). An alternative binds the fields by `oproj` (`projCtx`, `eval_projCtx`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

/-! ## Fresh variables -/

theorem runM_freshVars : ∀ {α : Type} (l : List α) {st st' : St} {ys : List FVarId},
    runM (l.mapM fun _ => freshVar) lenv st = .ok (ys, st') →
    ys = (List.range l.length).map (fun i => pbVar (st.nextVar + i)) ∧
      st' = { st with nextVar := st.nextVar + l.length }
  | _, [], st, st', ys, h => by
    simp only [List.mapM_nil, runM_pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | _, a :: l, st, st', ys, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h1
    obtain ⟨ys', st2, h3, h4⟩ := runM_bind_ok.mp h2
    simp only [runM_pure_ok] at h4
    obtain ⟨rfl, rfl⟩ := h4
    obtain ⟨rfl, rfl⟩ := runM_freshVars l h3
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Function.comp_def, List.cons.injEq, true_and, List.map_inj_left,
        List.mem_range]
      intro a _; congr 1; omega
    · simp only [List.length_cons]; congr 1; omega

/-! ## Selection of an alternative -/

/-- The selection function of `altForTag`. -/
def altSel (t : Nat) : Alt .impure → Option (Code .impure)
  | .ctorAlt i code _ => if i.cidx == t then some code else none
  | _ => none

theorem altForTag_eq (alts : List (Alt .impure)) (t : Nat) :
    altForTag alts t = (alts.findSome? (altSel t)).orElse fun _ => alts.findSome? fun
      | .default code => some code
      | _ => none := rfl

/-! ## Branches -/

theorem occB_of_getElem? {k : Nat} : ∀ {brs : List (List BinderName × LBTerm)} {c : Nat}
    {ns : List BinderName} {t : LBTerm}, brs[c]? = some (ns, t) → occ (k + ns.length) t = true →
    occB k brs = true
  | [], _, _, _, h, _ => by simp at h
  | (ns', t') :: brs, 0, ns, t, h, ho => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [occB, ho]
  | (ns', t') :: brs, c + 1, ns, t, h, ho => by
    simp only [List.getElem?_cons_succ] at h
    simp [occB, occB_of_getElem? h ho]

theorem constsOfB_of_getElem? : ∀ {brs : List (List BinderName × LBTerm)} {c : Nat}
    {ns : List BinderName} {t : LBTerm} {kn : Kername}, brs[c]? = some (ns, t) →
    kn ∈ constsOf t → kn ∈ constsOfB brs
  | [], _, _, _, _, h, _ => by simp at h
  | (ns', t') :: brs, 0, ns, t, kn, h, ho => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [constsOfB, ho]
  | (ns', t') :: brs, c + 1, ns, t, kn, h, ho => by
    simp only [List.getElem?_cons_succ] at h
    simp [constsOfB, constsOfB_of_getElem? h ho]

/-- The projections of the fields of an alternative. -/
def projCtx (pars : Nat) (x : FVarId) (l : List (Nat × FVarId)) : Ctx :=
  l.foldr (fun p acc => letV p.2 (.oproj (pars + p.1) x) ∘ acc) id

/-- The inversion of `compileAlts`: for branch `c`, the fresh variables of its fields, the
compilation of its body, and its alternative, selected by the tag `c0 + c`. -/
theorem compileAlts_inv {Γ : List FVarId} {ind : InductiveId} {pars : Nat} {x j : FVarId} :
    ∀ (brs : List (List BinderName × LBTerm)) (c0 : Nat) {st st' : St} {alts : List (Alt .impure)},
    runM (compileAlts Γ ind pars x j c0 brs) lenv st = .ok (alts, st') →
    ∀ (c : Nat) (ns : List BinderName) (t : LBTerm), brs[c]? = some (ns, t) →
    ∃ s1 s3 ct0 at0 s4 ct r,
      St.Le st s1 ∧
      runM (compileTerm (((List.range ns.length).map (fun i => pbVar (s1.nextVar + i))).reverse ++ Γ) t)
        lenv { s1 with nextVar := s1.nextVar + ns.length } = .ok ((ct0, at0), s3) ∧
      runM (mat (ct0, at0)) lenv s3 = .ok ((ct, r), s4) ∧ St.Le s4 st' ∧
      alts.findSome? (altSel (c0 + c)) = some (projCtx pars x ((List.range ns.length).zip
        ((List.range ns.length).map (fun i => pbVar (s1.nextVar + i)))) (ct (.jmp j #[.fvar r])))
  | [], _, _, _, _, h, c, _, _, hb => by simp at hb
  | (ns', t') :: brs, c0, st, st', alts, h, c, ns, t, hb => by
    simp only [compileAlts] at h
    obtain ⟨ys, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := runM_freshVars ns' h1
    obtain ⟨⟨ct0, at0⟩, st2, h3, h4⟩ := runM_bind_ok.mp h2
    obtain ⟨⟨ct, r⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
    obtain ⟨rest, st4, h7, h8⟩ := runM_bind_ok.mp h6
    simp only [runM_pure_ok] at h8
    obtain ⟨rfl, rfl⟩ := h8
    cases c with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨st, st2, ct0, at0, st3, ct, r, St.Le.refl _, h3, h5,
        (compileAlts_mono _ _ _ _ _ _ _).le _ _ _ _ h7, ?_⟩
      simp [List.findSome?_cons, altSel, ctorInfo, projCtx]
    | succ c =>
      simp only [List.getElem?_cons_succ] at hb
      obtain ⟨s1, s3, ct0', at0', s4, ct', r', hle1, h9, h10, hle2, hsel⟩ :=
        compileAlts_inv brs (c0 + 1) h7 c ns t hb
      have le0 : St.Le st { st with nextVar := st.nextVar + ns'.length } :=
        ⟨⟨[], by simp⟩, ⟨[], by simp⟩, by simp⟩
      have le1 := (compileTerm_mono _ t').le _ _ _ _ h3
      have le2 := (Mono.mat _).le _ _ _ _ h5
      refine ⟨s1, s3, ct0', at0', s4, ct', r', ((le0.trans le1).trans le2).trans hle1, h9, h10,
        hle2, ?_⟩
      rw [List.findSome?_cons]
      have hne : altSel (c0 + (c + 1)) (.ctorAlt (ctorInfo ind c0 (pars + ns'.length))
          (projCtx pars x ((List.range ns'.length).zip ((List.range ns'.length).map
            (fun i => pbVar (st.nextVar + i)))) (ct (.jmp j #[.fvar r]))) rfl) = none := by
        simp [altSel, ctorInfo]
      simp only [projCtx] at hne hsel ⊢
      rw [hne]
      simpa [Nat.add_assoc, Nat.add_comm 1 c] using hsel

/-! ## The projections of an alternative -/

/-- The bindings of the projections `projCtx` of the fields of `ctor info ws []`. -/
def projEnv (pars : Nat) (ws : List IVal) (l : List (Nat × FVarId)) : IEnv :=
  (l.map fun p => (p.2, ws.getD (pars + p.1) .erased)).reverse

theorem eval_projCtx {pars : Nat} {x : FVarId} {info : CtorInfo} {ws : List IVal} :
    ∀ (l : List (Nat × FVarId)) (σ : IEnv) (k : Code .impure) (m : Nat) (R : IVal),
    IEnv.find? σ x = some (.ctor info ws []) → (∀ p ∈ l, p.2 ≠ x) →
    (∀ p ∈ l, pars + p.1 < ws.length) →
    Impure.evalCode P m (projEnv pars ws l ++ σ) k = .ok R →
    ∃ m', Impure.evalCode P m' σ (projCtx pars x l k) = .ok R
  | [], σ, k, m, R, _, _, _, h => ⟨m, by simpa [projEnv, projCtx] using h⟩
  | p :: l, σ, k, m, R, hx, hne, hlt, h => by
    have hx' : IEnv.find? ((p.2, ws.getD (pars + p.1) .erased) :: σ) x = some (.ctor info ws []) := by
      rw [IEnv.find?_cons_ne (hne p (List.mem_cons_self ..))]; exact hx
    have h' : Impure.evalCode P m (projEnv pars ws l ++ ((p.2, ws.getD (pars + p.1) .erased) :: σ)) k
        = .ok R := by
      simpa [projEnv] using h
    obtain ⟨m1, hm1⟩ := eval_projCtx l _ k m R hx' (fun q hq => hne q (List.mem_cons_of_mem _ hq))
      (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) h'
    have hlet : Impure.evalLet P 1 σ (.oproj (pars + p.1) x) = .ok (ws.getD (pars + p.1) .erased) := by
      have := hlt p (List.mem_cons_self ..)
      simp [Impure.evalLet, hx, Res.ofOption, List.getElem?_eq_getElem this]
    exact evalCode_letV hlet hm1

theorem find?_of_unique {L : IEnv} {y : FVarId} {w : IVal} (hm : (y, w) ∈ L)
    (hu : ∀ q ∈ L, q.1 = y → q.2 = w) : IEnv.find? L y = some w := by
  simp only [IEnv.find?]
  cases hf : List.find? (fun p => p.1 == y) L with
  | none =>
    simp only [List.find?_eq_none, beq_iff_eq] at hf
    exact absurd rfl (hf _ hm)
  | some q =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    simp [hu q h1 h2]

theorem zip_range_map {β : Type} (f : Nat → β) : ∀ n,
    (List.range n).zip ((List.range n).map f) = (List.range n).map (fun i => (i, f i))
  | 0 => rfl
  | n + 1 => by
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [List.zip_append (by simp), zip_range_map f n]
    rfl

end LcnfProof.PassB.N
