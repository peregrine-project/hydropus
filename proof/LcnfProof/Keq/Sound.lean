import LcnfProof.Keq.Impl

/-!
# Soundness of `checkImpl`

`check_sound`: for every fuel, each function of the checker returns `true` only on instances of
the corresponding relation (`Impl`, `AltImpl`, `OpenImpl`, `KConv`). The checker's search strategy
(which alternatives it tries, when it commits) plays no role: every `true` is built from a rule.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof

namespace LcnfProof.Keq

theorem constSpine_eq {e : Expr} {c : Name} {us : List Level} {as : List Expr}
    (h : constSpine? e = some (c, us, as)) : e = mkAppN (.const c us) as.toArray := by
  unfold constSpine? at h
  split at h
  · next c' us' as' hs =>
    cases h
    rw [mkAppN_toArray, ← spine_foldl e, hs]
  · cases h

theorem pairsAll_sound {σ : EvalEnv} {X : Aux} {f : Den → Expr → Bool}
    (hf : ∀ d e, f d e = true → KConv σ X d e) :
    ∀ {ds : List Den} {es : List Expr}, pairsAll f ds es = true → KConvL σ X ds es
  | [], [], _ => .nil
  | d :: ds, e :: es, h => by
    simp only [pairsAll, List.length_cons, Nat.add_right_cancel_iff, beq_iff_eq, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true] at h
    have h' : pairsAll f ds es = true := by
      simp only [pairsAll, beq_iff_eq, Bool.and_eq_true]
      exact ⟨h.1, h.2.2⟩
    exact .cons (hf d e h.2.1) (pairsAll_sound hf h')
  | [], _ :: _, h | _ :: _, [], h => by simp [pairsAll] at h

theorem pairsAll_length {f : Den → Expr → Bool} {ds : List Den} {es : List Expr}
    (h : pairsAll f ds es = true) : ds.length = es.length := by
  simp only [pairsAll, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem split_last {es : List Expr} {np : Nat} {s : Expr} (hl : es.length = np + 1)
    (hs : es[np]? = some s) : es = es.take np ++ [s] := by
  conv => lhs; rw [← List.take_append_drop np es]
  congr 1
  have h1 : (es.drop np).length = 1 := by rw [List.length_drop]; omega
  match hd : es.drop np, h1 with
  | [a], _ =>
    have : (es.drop np)[0]? = some s := by rw [List.getElem?_drop]; simpa using hs
    rw [hd] at this
    simp at this
    rw [this]

theorem split_mid {es : List Expr} {np : Nat} {s : Expr} (hl : np < es.length)
    (hs : es[np]? = some s) : es = es.take np ++ s :: es.drop (np + 1) := by
  conv => lhs; rw [← List.take_append_drop np es]
  congr 1
  rw [List.drop_eq_getElem_cons hl]
  congr 1
  rw [List.getElem?_eq_getElem hl] at hs
  exact Option.some.inj hs

theorem expandAt_spec {e m' F m : Expr} (h : expandAt e m' = some (F, m)) :
    ∃ b, F = .lam `y (.sort .zero) b .default ∧ b.instantiate1' m = e := by
  unfold expandAt at h
  dsimp only at h
  split at h
  · next he =>
    cases h
    exact ⟨_, rfl, exprEqB_eq he⟩
  · cases h

theorem mem_expansions {e F m : Expr} (h : (F, m) ∈ expansions e) :
    ∃ b, F = .lam `y (.sort .zero) b .default ∧ b.instantiate1' m = e := by
  unfold expansions at h
  obtain ⟨m', _, hm⟩ := List.mem_filterMap.1 h
  exact expandAt_spec hm

theorem dflt_mem {iv : InductiveVal} {k : Nat} {ctor : Name} (h : iv.ctors[k]? = some ctor) :
    k ∈ List.range iv.ctors.length := by
  rw [List.mem_range]
  exact (List.getElem?_eq_some_iff.1 h).1

set_option maxHeartbeats 1000000 in
/-- **Soundness of the checker.** -/
theorem check_sound (σ : EvalEnv) (X : Aux) : ∀ n : Nat,
    (∀ δ e c, checkImpl σ X n δ e c = true → Impl σ X δ e c) ∧
    (∀ δ F m cs, checkCasesCtx σ X n δ F m cs = true → Impl σ X δ (.app F m) (.cases cs)) ∧
    (∀ δ F e cs, checkCases σ X n δ F e cs = true → Impl σ X δ (wrapF F e) (.cases cs)) ∧
    (∀ δ F x recE iv minors rest cov alt, checkAlt σ X n δ F x recE iv minors rest cov alt = true →
      AltImpl σ X δ F x iv minors rest cov alt) ∧
    (∀ δ ps e c, checkOpen σ X n δ ps e c = true → OpenImpl σ X δ ps e c) ∧
    (∀ d e, checkKConv σ X n d e = true → KConv σ X d e)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp_all [checkImpl, checkCasesCtx, checkCases, checkAlt, checkOpen, checkKConv]
  | n + 1 => by
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := check_sound σ X n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    -- checkImpl
    · intro δ e c h
      cases c with
      | «let» d k => exact .let_ (ih1 _ _ _ (by simpa [checkImpl] using h))
      | «fun» d k hp => exact .fun_ (ih1 _ _ _ (by simpa [checkImpl] using h))
      | jp d k => exact .jp (ih1 _ _ _ (by simpa [checkImpl] using h))
      | «return» x =>
        simp only [checkImpl, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .ret (ih6 _ _ h)
        · split at h
          · next e' hs => exact .step hs (ih1 _ _ _ h)
          · cases h
      | jmp j args =>
        simp only [checkImpl, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .jmp (ih6 _ _ h)
        · split at h
          · next e' hs => exact .step hs (ih1 _ _ _ h)
          · cases h
      | cases cs =>
        simp only [checkImpl] at h
        have hpick : ∀ {o : Option (Expr × Expr)},
            (∀ F m, o = some (F, m) →
              ∃ b, F = .lam `y (.sort .zero) b .default ∧ b.instantiate1' m = e) →
            (match o with
              | some (F, m) => checkCasesCtx σ X n δ F m cs
              | none => false) = true → Impl σ X δ e (.cases cs) := by
          intro o ho h
          cases o with
          | none => cases h
          | some p =>
            obtain ⟨F, m⟩ := p
            obtain ⟨b, rfl, hb⟩ := ho F m rfl
            exact .expand hb.symm (ih2 _ _ _ _ h)
        have hfind : ∀ F m, ((pickCands σ e).findSome? fun m' =>
            match elimMajor? σ 4 m' with
            | some mj => if discrHint σ X (look δ cs.discr) mj = true then expandAt e m' else none
            | none => none) = some (F, m) →
            ∃ b, F = .lam `y (.sort .zero) b .default ∧ b.instantiate1' m = e := by
          intro F m hf
          obtain ⟨m', -, hm'⟩ := List.exists_of_findSome?_eq_some hf
          split at hm'
          · split at hm'
            · exact expandAt_spec hm'
            · cases hm'
          · cases hm'
        split_ifs at h with hi hm
        · exact ih3 δ none e cs h
        · exact hpick hfind h
        · split at h
          · next e' hs => exact .step hs (ih1 _ _ _ h)
          · exact hpick hfind h
      | unreach _ => simp [checkImpl] at h
      | oset _ _ _ _ hp => cases hp
      | uset _ _ _ _ hp => cases hp
      | sset _ _ _ _ _ _ hp => cases hp
      | setTag _ _ _ hp => cases hp
      | inc _ _ _ _ _ hp => cases hp
      | dec _ _ _ _ _ _ hp => cases hp
      | del _ _ hp => cases hp
    -- checkCasesCtx
    · intro δ F m cs h
      simp only [checkCasesCtx] at h
      split at h
      · exact ih3 δ (some F) m cs h
      · split at h
        · next m' hs => exact .stepArg hs (ih2 _ _ _ _ h)
        · cases h
    -- checkCases
    · intro δ F e cs h
      simp only [checkCases] at h
      split at h
      · next c us as hc =>
        split at h
        · next iv m minors rest hv =>
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          rw [constSpine_eq hc]
          exact .cases hv (ih6 _ _ h.1) fun alt hm => ih4 _ _ _ _ _ _ _ _ _ (h.2 alt hm)
        · cases h
      · cases h
    -- checkAlt
    · intro δ F x recE iv minors rest cov alt h
      cases alt with
      | alt ctor ps code hp =>
        simp only [checkAlt] at h
        split at h
        · next k hk =>
          split at h
          · next minor hm =>
            simp only [Bool.and_eq_true, List.all_eq_true] at h
            exact .alt _ hk hm h.1 (ih1 _ _ _ h.2)
          · cases h
        · cases h
      | default code =>
        simp only [checkAlt, List.all_eq_true] at h
        refine .dflt (dfltVars σ iv recE) fun k ctor minor hk hc hm => ?_
        have h1 := h k (dflt_mem hk)
        simp only [hk, hc, if_false, hm] at h1
        exact ih1 _ _ _ h1
      | ctorAlt _ _ hp => cases hp
    -- checkOpen
    · intro δ ps e c h
      cases ps with
      | nil => exact .nil (ih1 _ _ _ (by simpa [checkOpen] using h))
      | cons p ps =>
        cases e <;> simp only [checkOpen] at h
        all_goals first
          | exact .lam (ih5 _ _ _ _ h)
          | exact .eta (ih5 _ _ _ _ h)
    -- checkKConv
    · intro d e h
      simp only [checkKConv, Bool.or_eq_true] at h
      rcases h with h | h
      swap
      · simp only [Bool.and_eq_true] at h
        obtain ⟨-, h⟩ := h
        cases hs : headStep σ e with
        | none => simp [hs] at h
        | some e' => simp only [hs] at h; exact .step hs (ih6 _ _ h)
      cases d with
      | erased =>
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact .irr h
        · cases e <;> simp only [reduceCtorEq] at h
          exact .ersVar h
      | var x => rw [exprEqB_eq h]; exact .var
      | lit v =>
        cases v with
        | nat k => rw [exprEqB_eq h]; exact .natLit
        | str s => rw [exprEqB_eq h]; exact .strLit
        | _ => simp at h
      | const c ds =>
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · cases hc : constSpine? e with
          | none => simp [hc] at h
          | some t =>
            obtain ⟨c', us, es⟩ := t
            simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at h
            rw [constSpine_eq hc]
            exact .const h.1 (pairsAll_sound ih6 h.2)
        · cases ha : aliasOf σ c with
          | none => simp [ha] at h
          | some c' =>
            simp only [ha] at h
            exact .alias ha (ih6 _ _ h)
      | proj S i d =>
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · cases e <;> simp only [reduceCtorEq] at h
          rename_i S' i' e'
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨rfl, rfl⟩, h⟩ := h
          exact .proj (ih6 _ _ h)
        · cases hc : constSpine? e with
          | none => simp [hc] at h
          | some t =>
            obtain ⟨p, us, es⟩ := t
            simp only [hc] at h
            cases hp : projFnOf σ p with
            | none => simp [hp] at h
            | some t' =>
              obtain ⟨S', i', np⟩ := t'
              simp only [hp, Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨⟨rfl, rfl⟩, hl⟩, h⟩ := h
              cases hs : es[np]? with
              | none => simp [hs] at h
              | some s =>
                simp only [hs] at h
                rw [constSpine_eq hc, split_last hl hs]
                exact .projFn hp (by rw [List.length_take]; omega) (ih6 _ _ h)
      | app f ds =>
        simp only [Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · cases f with
          | proj S i d0 =>
            cases hc : constSpine? e with
            | none => simp [hc] at h
            | some t =>
              obtain ⟨p, us, es⟩ := t
              simp only [hc] at h
              cases hp : projFnOf σ p with
              | none => simp [hp] at h
              | some t' =>
                obtain ⟨S', i', np⟩ := t'
                simp only [hp, Bool.and_eq_true, beq_iff_eq] at h
                obtain ⟨⟨⟨⟨rfl, rfl⟩, hl⟩, h⟩, hr⟩ := h
                cases hs : es[np]? with
                | none => simp [hs] at h
                | some s =>
                  simp only [hs] at h
                  rw [constSpine_eq hc, split_mid (by omega) hs]
                  exact .projFnApp hp (by rw [List.length_take]; omega) (ih6 _ _ h)
                    (pairsAll_sound ih6 hr)
          | _ => simp at h
        · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            decide_eq_true_eq] at h
          obtain ⟨⟨⟨hne, hle⟩, hf⟩, hr⟩ := h
          have he : e = mkAppN (((spine e).2.take ((spine e).2.length - ds.length)).foldl .app
              (spine e).1) ((spine e).2.drop ((spine e).2.length - ds.length)).toArray := by
            rw [mkAppN_toArray, ← List.foldl_append, List.take_append_drop, spine_foldl]
          rw [he]
          refine .app ?_ (ih6 _ _ hf) (pairsAll_sound ih6 hr)
          intro hnil
          have := pairsAll_length hr
          rw [hnil] at this
          exact hne (List.eq_nil_of_length_eq_zero this)
        · cases f with
          | clo ps body δ' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact .beta h.1 (ih1 _ _ _ h.2)
          | _ => simp at h
      | clo ps body δ => exact .clo (ih5 _ _ _ _ h)
      | either d d' =>
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact .eitherL (ih6 _ _ h)
        · exact .eitherR (ih6 _ _ h)

/-- The checker's verdict on a declaration. -/
theorem checkOpen_sound {σ : EvalEnv} {X : Aux} {n : Nat} {ps : List FVarId} {e : Expr}
    {c : Code .pure} (h : checkOpen σ X n [] ps e c = true) : OpenImpl σ X [] ps e c :=
  (check_sound σ X n).2.2.2.2.1 _ _ _ _ h

end LcnfProof.Keq

/-! ## The obligation of the comparison -/

namespace LcnfProof.Keq

/-- Every declaration with code in `P` implements the kernel term `kt g` of its constant (its value,
or the compiled pre-definition), as `checkImpl` establishes per declaration (`checkOpen_sound`). -/
def ProgImpl (σ : EvalEnv) (X : Aux) (P : Prog) (kt : Name → Option Expr) : Prop :=
  ∀ g d, P.decl? g = some d → ∃ e, kt g = some e ∧ ImplDecl σ X e d

/-- **The comparison** (statement; not proved here): if every declaration of `P` implements its kernel
term, the kernel terms are those `SrcEval` unfolds, and the `@[csimp]` table is justified, then
the kernel value of a parameterless `f` is related by `VRel` to the LCNF value. -/
def Simulation (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (X : Aux)
    (kt : Name → Option Expr) : Prop :=
  ProgImpl σ X P kt → CsimpOK σ X →
    (∀ g ci e, σ.unfold? g = some (ci, e) → kt g = some e) →
    ∀ f v, SrcEval σ C (.const f []) v → FirstOrderValue σ v →
      ∃ fuel w, evalDecl P fuel f = .ok w ∧ VRel σ v w

/-- The comparison with the readback correspondence gives the target. -/
theorem kernelAgrees_of_simulation {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {X : Aux}
    {kt : Name → Option Expr} (hwf : CtorsWF σ) (hsim : Simulation σ C P X kt)
    (himpl : ProgImpl σ X P kt) (hcs : CsimpOK σ X)
    (hkt : ∀ g ci e, σ.unfold? g = some (ci, e) → kt g = some e) (f : Name) :
    KernelAgrees σ C P f :=
  target_of_sim hwf fun v hev hfo => hsim himpl hcs hkt f v hev hfo

end LcnfProof.Keq
