import Middle.Known.Wf
import Middle.Uncurry.Dead

/-!
# Preservation of the code generator's check by dead-let elimination (P4)

`chk_dead`: if `wrapC c` passes the check `chkB false R Pg sl Δ rt Γ` (the body check of
`declB`), then `wrapC (deadC dr c)` passes it in the program `Pg'` of the translated
declarations (`PgRel`), at a typing `Γ'` that agrees with `Γ` on the variables of the translated
code (`varsC`). Dropping `let x := v; k` keeps the check of `k`: every case of `chkB` on a `let`
checks its continuation, except the self tail call `let x := fap self ys; return x` and the
initialisation chains after a constructor, which read `x` and so are not dropped.

The typing of a declaration is computed from all its binders (`declCtx`), so dropping a binder
changes it; the agreement on the variables of the translated code is part of the condition
of the declaration-level statement (`deadOK`, `Middle/Uncurry/WfDead.lean`).

Counterpart: CertiRocq's shrink reducer removes dead bindings (its `LambdaANF/shrink_cps.v`, rules
`Constr_dead`, `Proj_dead`, `Fun_dead`) and preserves CertiRocq's `unique_bindings`; no counterpart of the
code generator's check.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (PgRel finRange_all_iff all_alts_map2 wrapC_return objSigB_rel_some
  fapB_rel getCode_wrapA ctorTag_wrapA tagsBelow_map tagsB_map wrapAs_eq_map)

namespace Middle.Dead.Wf

open Middle.Dead

/-! ## The variables of code -/

/-- The variables among the arguments. -/
def varsArgs (as : Array (Arg .impure)) : List FVarId :=
  as.toList.filterMap fun a => match a with
    | .fvar x => some x
    | _ => none

/-- The variables of a `let` value. -/
def varsLV : LetValue .impure → List FVarId
  | .ctor _ as _ => varsArgs as
  | .oproj _ y _ => [y]
  | .uproj _ y _ => [y]
  | .sproj _ _ y _ => [y]
  | .fap _ as _ => varsArgs as
  | .pap _ as _ => varsArgs as
  | .fvar y as => y :: varsArgs as
  | _ => []

mutual
/-- The variables of code (binders and uses). -/
def varsC : Code .impure → List FVarId
  | .let d k => d.fvarId :: (varsLV d.value ++ varsC k)
  | .jp (.mk x _ ps _ v) k => x :: (ps.toList.map (·.fvarId) ++ varsC v ++ varsC k)
  | .jmp j as => j :: varsArgs as
  | .cases (.mk _ _ d alts) => d :: varsAs alts
  | .return y => [y]
  | .uset y _ z k _ => y :: z :: varsC k
  | .sset y _ _ z _ k _ => y :: z :: varsC k
  | _ => []

def varsAs : Array (Alt .impure) → List FVarId
  | ⟨l⟩ => varsAl l

def varsAl : List (Alt .impure) → List FVarId
  | [] => []
  | a :: l => varsA a ++ varsAl l

def varsA : Alt .impure → List FVarId
  | .alt _ _ c _ => varsC c
  | .ctorAlt _ c _ => varsC c
  | .default c => varsC c
end

theorem varsA_eq (a : Alt .impure) : varsA a = varsC a.getCode := by
  cases a <;> rfl

theorem varsAl_get : ∀ (l : List (Alt .impure)) (j : Nat) (hj : j < l.length) (x : FVarId),
    x ∈ varsC l[j].getCode → x ∈ varsAl l
  | [], _, hj, _, _ => by cases hj
  | a :: l, 0, _, x, hx => by
    simp only [varsAl, List.mem_append]; left; rw [varsA_eq]; simpa using hx
  | a :: l, j + 1, hj, x, hx => by
    simp only [varsAl, List.mem_append]; right
    exact varsAl_get l j (by simp at hj; omega) x (by simpa using hx)

theorem varsAs_get {alts : Array (Alt .impure)} :
    ∀ j (hj : j < alts.size), ∀ x ∈ varsC alts[j].getCode, x ∈ varsAs alts := by
  rcases alts with ⟨l⟩
  intro j hj x hx
  exact varsAl_get l j (by simpa using hj) x (by simpa using hx)

theorem mem_varsArgs {as : Array (Arg .impure)} {x : FVarId} (h : Arg.fvar x ∈ as.toList) :
    x ∈ varsArgs as := by
  simp only [varsArgs, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

/-! ## The small checks depend on the typing of their variables only -/

theorem argObjB_congr {Γ Γ' : Ctx} {a : Arg .impure}
    (h : ∀ x, a = .fvar x → Γ' x = Γ x) : argObjB Γ' a = argObjB Γ a := by
  cases a with
  | fvar x => simp [argObjB, h x rfl]
  | _ => rfl

theorem argTyB_congr {Γ Γ' : Ctx} {a : Arg .impure} {t : RTy}
    (h : ∀ x, a = .fvar x → Γ' x = Γ x) : argTyB Γ' a t = argTyB Γ a t := by
  cases a with
  | fvar x => simp [argTyB, h x rfl]
  | _ => rfl

theorem argsObj_congr {Γ Γ' : Ctx} {as : Array (Arg .impure)}
    (h : ∀ x ∈ varsArgs as, Γ' x = Γ x) :
    as.toList.all (argObjB Γ') = as.toList.all (argObjB Γ) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have key : ∀ a ∈ as.toList, argObjB Γ' a = argObjB Γ a :=
    fun a ha => argObjB_congr fun x e => h x (mem_varsArgs (e ▸ ha))
  exact ⟨fun H a ha => by rw [← key a ha]; exact H a ha,
    fun H a ha => by rw [key a ha]; exact H a ha⟩

theorem argsTyB_congr {Γ Γ' : Ctx} {as : Array (Arg .impure)} {ps : List RTy}
    (h : ∀ x ∈ varsArgs as, Γ' x = Γ x) : argsTyB Γ' as ps = argsTyB Γ as ps := by
  simp only [argsTyB]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have key : ∀ p ∈ as.toList.zip ps, argTyB Γ' p.1 p.2 = argTyB Γ p.1 p.2 :=
    fun p hp => argTyB_congr fun x e => h x (mem_varsArgs (e ▸ (List.of_mem_zip hp).1))
  exact ⟨fun H p hp => by rw [← key p hp]; exact H p hp,
    fun H p hp => by rw [key p hp]; exact H p hp⟩

theorem objBinderB_congr {Γ Γ' : Ctx} {d : LetDecl .impure} (h : Γ' d.fvarId = Γ d.fvarId) :
    objBinderB Γ' d = objBinderB Γ d := by
  simp [objBinderB, h]

theorem fapB_congr {Pg : IProg} {Γ Γ' : Ctx} {d : LetDecl .impure} {f : Name}
    {as : Array (Arg .impure)} (hx : Γ' d.fvarId = Γ d.fvarId)
    (h : ∀ x ∈ varsArgs as, Γ' x = Γ x) : fapB Pg Γ' d f as = fapB Pg Γ d f as := by
  unfold fapB
  split
  · rw [argsTyB_congr h, hx]
  · rfl

/-! ## A `let` at another typing -/

theorem chk_let_gen {R : RtCtx} {Pg Pg' : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ Γ' : Ctx} (hPg : PgRel Pg Pg')
    (d : LetDecl .impure) (k k' : Code .impure)
    (hΓ : ∀ x ∈ d.fvarId :: varsLV d.value, Γ' x = Γ x)
    (hrec : chkB false R Pg sl Δ rt Γ k = true → chkB false R Pg' sl Δ rt Γ' k' = true)
    (hch : ∀ x i k1, chainB R Γ x i List.nil k = some k1 → chkB false R Pg sl Δ rt Γ k1 = true →
      ∃ k2, chainB R Γ' x i List.nil k' = some k2 ∧ chkB false R Pg' sl Δ rt Γ' k2 = true)
    (hret : ∀ y, k = .return y → k' = .return y)
    (h : chkB false R Pg sl Δ rt Γ (.let d k) = true) :
    chkB false R Pg' sl Δ rt Γ' (.let d k') = true := by
  have hx : Γ' d.fvarId = Γ d.fvarId := hΓ _ (List.mem_cons_self ..)
  have hv : ∀ y ∈ varsLV d.value, Γ' y = Γ y := fun y hy => hΓ y (List.mem_cons_of_mem _ hy)
  have hob := objBinderB_congr (d := d) hx
  unfold chkB at h ⊢
  split at h
  · rename_i f args hh heq
    rw [heq] at hv
    rcases sl with _ | ⟨s, ps⟩
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨by rw [fapB_rel hPg, fapB_congr hx hv]; exact h.1, hrec h.2⟩
    · simp only at h ⊢
      by_cases hfs : f = s
      · simp only [hfs, ↓reduceIte, Bool.and_eq_true] at h ⊢
        refine ⟨?_, by rw [argsTyB_congr hv]; exact h.2⟩
        have h1 := h.1
        split at h1
        · rename_i y
          rw [hret y rfl]
          exact h1
        · cases h1
      · simp only [hfs, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨by rw [fapB_rel hPg, fapB_congr hx hv]; exact h.1, hrec h.2⟩
  · rename_i i args hh heq
    rw [heq] at hv
    split
    · rename_i hc
      simp only [hc, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, by rw [hob]; exact h.1.1.2⟩, by rw [argsObj_congr hv]; exact h.1.2⟩,
        hrec h.2⟩
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ?_⟩
      · have h1 := h.1
        simp only [initB, Bool.and_eq_true] at h1 ⊢
        exact ⟨⟨h1.1.1, by rw [hob]; exact h1.1.2⟩, by rw [argsObj_congr hv]; exact h1.2⟩
      · have h2 := h.2
        split at h2
        · rename_i k1 hk1
          obtain ⟨k2, e2, c2⟩ := hch _ _ _ hk1 h2
          split
          · rename_i k3 hk3
            rw [hk3] at e2; cases e2; exact c2
          · rename_i hk3
            rw [hk3] at e2; cases e2
        · cases h2
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨h.1.1, by rw [hx]; exact h.1.2⟩, hrec h.2⟩
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨⟨h.1.1, by rw [hob]; exact h.1.2⟩, hrec h.2⟩
      · cases h
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hob]; exact h.1, hrec h.2⟩
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hob]; exact h.1, hrec h.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1, by rw [hx]; exact h.1.2⟩, hrec h.2⟩
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨h.1.1, by rw [hx]; exact h.1.2⟩, hrec h.2⟩
    · cases h
  · rename_i f args heq
    rw [heq] at hv
    have hf : Γ' f = Γ f := hv f (List.mem_cons_self ..)
    have ha : ∀ y ∈ varsArgs args, Γ' y = Γ y := fun y hy => hv y (List.mem_cons_of_mem _ hy)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨by rw [hob]; exact h.1.1.1, by rw [hf]; exact h.1.1.2⟩,
      by rw [argsObj_congr ha]; exact h.1.2⟩, hrec h.2⟩
  · rename_i f args hh heq
    rw [heq] at hv
    split at h
    · rename_i dd hdd
      obtain ⟨dd', e', hsz⟩ := objSigB_rel_some hPg hdd
      rw [e']; simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨by rw [hsz]; exact h.1.1.1, by rw [hob]; exact h.1.1.2⟩,
        by rw [argsObj_congr hv]; exact h.1.2⟩, hrec h.2⟩
    · cases h
  · cases h

/-! ## Alternatives and shapes -/

theorem deadAl_eq_map (dr : LetValue .impure → Bool) :
    ∀ l : List (Alt .impure), deadAl dr l = l.map (deadA dr)
  | [] => by simp [deadAl]
  | a :: l => by simp [deadAl, deadAl_eq_map dr l]

theorem deadAs_eq_map (dr : LetValue .impure → Bool) (alts : Array (Alt .impure)) :
    deadAs dr alts = alts.map (deadA dr) := by
  rcases alts with ⟨l⟩
  simp [deadAs, deadAl_eq_map]

theorem getCode_deadA (dr : LetValue .impure → Bool) (a : Alt .impure) :
    (deadA dr a).getCode = deadC dr a.getCode := by
  cases a <;> rfl

theorem ctorTag_deadA (dr : LetValue .impure → Bool) (a : Alt .impure) :
    ctorTag? (deadA dr a) = ctorTag? a := by
  cases a <;> rfl

theorem varsLV_wrapLV (v : LetValue .impure) : varsLV (wrapLV v) = varsLV v := by
  cases v <;> rfl

theorem paramsB_congr {Γ Γ' : Ctx} {params : Array (Param .impure)} {ps : List RTy}
    (h : ∀ x ∈ params.toList.map (·.fvarId), Γ' x = Γ x) :
    paramsB Γ' params ps = paramsB Γ params ps := by
  simp only [paramsB]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  have key : ∀ p ∈ params.toList.zip ps, Γ' p.1.fvarId = Γ p.1.fvarId :=
    fun p hp => h _ (List.mem_map_of_mem (List.of_mem_zip hp).1)
  exact ⟨fun H p hp => by rw [← key p hp]; exact H p hp,
    fun H p hp => by rw [key p hp]; exact H p hp⟩

/-! ## Dropping a `let` keeps the check of the continuation -/

theorem mentions_sset_head {x y : FVarId} {n off : Nat} {z : FVarId} {ty : Lean.Expr}
    {k : Code .impure} {hh : Purity.impure = Purity.impure} (hy : fvEq y x = true) :
    mentionsC x (.sset y n off z ty k hh) = true := by
  have := fvEq_eq hy; subst this; simp [mentionsC]

theorem mentions_uset_head {x y : FVarId} {j : Nat} {z : FVarId}
    {k : Code .impure} {hh : Purity.impure = Purity.impure} (hy : fvEq y x = true) :
    mentionsC x (.uset y j z k hh) = true := by
  have := fvEq_eq hy; subst this; simp [mentionsC]

/-- The chain after a constructor of a dropped binder is empty. -/
theorem chainB_dropped (dr : LetValue .impure → Bool) (R : RtCtx) (Γ : Ctx) (x : FVarId)
    (i : CtorInfo) {k : Code .impure} (hm : mentionsC x (deadC dr k) = false) :
    chainB R Γ x i List.nil (wrapC k) = some (wrapC k) := by
  cases k with
  | sset y n off z ty rest hh =>
    simp only [wrapC, chainB]
    split
    · rename_i hy
      have := mentions_sset_head (n := n) (off := off) (z := z) (ty := ty)
        (k := deadC dr rest) (hh := hh) hy
      simp [deadC, this] at hm
    · rfl
  | uset y j z rest hh =>
    simp only [wrapC, chainB]
    split
    · rename_i hy
      have := mentions_uset_head (j := j) (z := z) (k := deadC dr rest) (hh := hh) hy
      simp [deadC, this] at hm
    · rfl
  | jp d k => obtain ⟨⟩ := d; simp [wrapC, chainB]
  | cases cs => obtain ⟨⟩ := cs; simp [wrapC, chainB]
  | _ => simp [wrapC, chainB]

theorem chk_drop {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} (dr : LetValue .impure → Bool)
    (d : LetDecl .impure) (k : Code .impure) (hm : mentionsC d.fvarId (deadC dr k) = false)
    (h : chkB false R Pg sl Δ rt Γ (.let { d with value := wrapLV d.value } (wrapC k)) = true) :
    chkB false R Pg sl Δ rt Γ (wrapC k) = true := by
  unfold chkB at h
  split at h
  · rename_i f args hh heq
    rcases sl with _ | ⟨s, ps⟩
    · simp only [Bool.and_eq_true] at h; exact h.2
    · simp only at h
      by_cases hfs : f = s
      · simp only [hfs, ↓reduceIte, Bool.and_eq_true] at h
        have h1 := h.1
        split at h1
        · rename_i y hk
          have hk' := wrapC_return hk
          subst hk'
          have e := fvEq_eq h1
          simp only [deadC, mentionsC] at hm
          rw [e] at hm
          simp at hm
        · cases h1
      · simp only [hfs, ↓reduceIte, Bool.and_eq_true] at h; exact h.2
  · rename_i i args hh heq
    split at h
    · simp only [Bool.and_eq_true] at h; exact h.2
    · simp only [Bool.and_eq_true] at h
      have h2 := h.2
      rw [chainB_dropped dr R Γ _ i hm] at h2
      exact h2
  · split at h
    · simp only [Bool.and_eq_true] at h; exact h.2
    · split at h
      · simp only [Bool.and_eq_true] at h; exact h.2
      · cases h
  · simp only [Bool.and_eq_true] at h; exact h.2
  · simp only [Bool.and_eq_true] at h; exact h.2
  · simp only [Bool.and_eq_true] at h; exact h.2
  · split at h
    · simp only [Bool.and_eq_true] at h; exact h.2
    · cases h
  · simp only [Bool.and_eq_true] at h; exact h.2
  · split at h
    · simp only [Bool.and_eq_true] at h; exact h.2
    · cases h
  · cases h

/-! ## Initialisation chains -/

theorem chk_sset_false {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {y : FVarId} {n off : Nat}
    {z : FVarId} {ty : Lean.Expr} {k : Code .impure} {hh : Purity.impure = Purity.impure} :
    chkB false R Pg sl Δ rt Γ (.sset y n off z ty k hh) = false := by
  unfold chkB; rfl

theorem chk_uset_false {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {y : FVarId} {j : Nat}
    {z : FVarId} {k : Code .impure} {hh : Purity.impure = Purity.impure} :
    chkB false R Pg sl Δ rt Γ (.uset y j z k hh) = false := by
  unfold chkB; rfl

/-- On checked code, the translation does not start with a store. -/
theorem chainB_dead_self (dr : LetValue .impure → Bool) (R : RtCtx) (Γ' : Ctx) (x : FVarId)
    (i : CtorInfo) (keys : List Nat) {R0 : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → chkB false R0 Pg sl Δ rt Γ (wrapC c) = true →
      chainB R Γ' x i keys (wrapC (deadC dr c)) = some (wrapC (deadC dr c)) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [deadC]
    split
    · simp [wrapC, chainB]
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
      simp only [wrapC] at h
      have hm : mentionsC d.fvarId (deadC dr k) = false := by simpa using hc.1
      exact ih k hk (chk_drop dr d k hm h)
  | sset => simp only [wrapC] at h; rw [chk_sset_false] at h; cases h
  | uset => simp only [wrapC] at h; rw [chk_uset_false] at h; cases h
  | jp d k => obtain ⟨⟩ := d; simp [deadC, wrapC, chainB]
  | cases cs => obtain ⟨⟩ := cs; simp [deadC, wrapC, chainB]
  | _ => simp [deadC, wrapC, chainB]

theorem chainB_wrap_other (R : RtCtx) (Γ : Ctx) (x : FVarId) (i : CtorInfo) (keys : List Nat)
    {c : Code .impure} (hs : ∀ y n off z ty rest hh, c ≠ .sset y n off z ty rest hh)
    (hu : ∀ y j z rest hh, c ≠ .uset y j z rest hh) :
    chainB R Γ x i keys (wrapC c) = some (wrapC c) := by
  cases c with
  | sset => exact absurd rfl (hs _ _ _ _ _ _ _)
  | uset => exact absurd rfl (hu _ _ _ _ _)
  | jp d k => obtain ⟨⟩ := d; simp [wrapC, chainB]
  | cases cs => obtain ⟨⟩ := cs; simp [wrapC, chainB]
  | _ => simp [wrapC, chainB]

theorem chainB_dead (dr : LetValue .impure → Bool) (R : RtCtx) (Γ Γ' : Ctx) (x : FVarId)
    (i : CtorInfo) {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (keys : List Nat) (k1 : Code .impure),
      chainB R Γ x i keys (wrapC c) = some k1 → chkB false R Pg sl Δ rt Γ k1 = true →
      (∀ y ∈ varsC (wrapC (deadC dr c)), Γ' y = Γ y) →
      ∃ c', k1 = wrapC c' ∧ sizeOf c' ≤ sizeOf c ∧
        (∀ y ∈ varsC (wrapC (deadC dr c')), y ∈ varsC (wrapC (deadC dr c))) ∧
        chainB R Γ' x i keys (wrapC (deadC dr c)) = some (wrapC (deadC dr c')) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN keys k1 h hk1 hΓ
  cases c with
  | sset y n off z ty rest hh =>
    have hz : Γ' z = Γ z := hΓ z (by simp [deadC, wrapC, varsC])
    have hsub : ∀ v ∈ varsC (wrapC (deadC dr rest)),
        v ∈ varsC (wrapC (deadC dr (.sset y n off z ty rest hh))) := by
      intro v hv; simp [deadC, wrapC, varsC, hv]
    simp only [deadC, wrapC] at h ⊢
    simp only [chainB] at h ⊢
    split at h
    · rename_i hy
      simp only [hy, ↓reduceIte]
      split at h
      · rename_i w hw
        split at h
        · rename_i hcond
          rw [hz]
          simp only [hcond, ↓reduceIte]
          have hlt : sizeOf rest < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
          obtain ⟨c', h1, h2, h3, h4⟩ := ih rest hlt _ k1 h hk1 (fun v hv => hΓ v (hsub v hv))
          exact ⟨c', h1, by simp only [Code.sset.sizeOf_spec]; omega,
            fun v hv => hsub v (h3 v hv), h4⟩
        · cases h
      · cases h
    · rename_i hy
      simp only [hy]
      cases h
      exact ⟨.sset y n off z ty rest hh, rfl, Nat.le_refl _, fun v hv => hv, rfl⟩
  | uset y j z rest hh =>
    have hz : Γ' z = Γ z := hΓ z (by simp [deadC, wrapC, varsC])
    have hsub : ∀ v ∈ varsC (wrapC (deadC dr rest)),
        v ∈ varsC (wrapC (deadC dr (.uset y j z rest hh))) := by
      intro v hv; simp [deadC, wrapC, varsC, hv]
    simp only [deadC, wrapC] at h ⊢
    simp only [chainB] at h ⊢
    split at h
    · rename_i hy
      simp only [hy, ↓reduceIte]
      split at h
      · rename_i hcond
        rw [hz]
        simp only [hcond, ↓reduceIte]
        have hlt : sizeOf rest < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
        obtain ⟨c', h1, h2, h3, h4⟩ := ih rest hlt _ k1 h hk1 (fun v hv => hΓ v (hsub v hv))
        exact ⟨c', h1, by simp only [Code.uset.sizeOf_spec]; omega,
          fun v hv => hsub v (h3 v hv), h4⟩
      · cases h
    · rename_i hy
      simp only [hy]
      cases h
      exact ⟨.uset y j z rest hh, rfl, Nat.le_refl _, fun v hv => hv, rfl⟩
  | _ =>
    rw [chainB_wrap_other R Γ x i keys (fun _ _ _ _ _ _ _ e => by cases e)
      (fun _ _ _ _ _ e => by cases e)] at h
    cases h
    exact ⟨_, rfl, Nat.le_refl _, fun v hv => hv,
      chainB_dead_self dr R Γ' x i keys _ _ (Nat.lt_succ_self _) hk1⟩

/-! ## The code check -/

/-- **Dropping dead lets keeps the check `chkB`**, at a typing `Γ'` that agrees with `Γ` on
the variables of the translated code. -/
theorem chk_dead {R : RtCtx} {Pg Pg' : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ Γ' : Ctx} (dr : LetValue .impure → Bool)
    (hPg : PgRel Pg Pg') :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → chkB false R Pg sl Δ rt Γ (wrapC c) = true →
      (∀ y ∈ varsC (wrapC (deadC dr c)), Γ' y = Γ y) →
      chkB false R Pg' sl Δ rt Γ' (wrapC (deadC dr c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h hΓ
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    by_cases hc : (mentionsC d.fvarId (deadC dr k) || !dr d.value) = true
    · have e : deadC dr (.let d k) = .let d (deadC dr k) := by simp only [deadC, hc, ↓reduceIte]
      rw [e] at hΓ ⊢
      simp only [wrapC] at h hΓ ⊢
      have hΓk : ∀ y ∈ varsC (wrapC (deadC dr k)), Γ' y = Γ y :=
        fun y hy => hΓ y (by simp only [varsC, List.mem_cons, List.mem_append]; tauto)
      refine chk_let_gen hPg _ _ _ ?_ (fun hk' => ih k hk hk' hΓk) ?_ ?_ h
      · intro x hx
        exact hΓ x (by simp only [varsC, List.mem_cons, List.mem_append] at hx ⊢; tauto)
      · intro x i k1 hc1 hk1
        obtain ⟨c', rfl, hsz, hsub, hc2⟩ :=
          chainB_dead dr R Γ Γ' x i (sizeOf k + 1) k (Nat.lt_succ_self _) _ k1 hc1 hk1 hΓk
        exact ⟨_, hc2, ih c' (by omega) hk1 (fun y hy => hΓk y (hsub y hy))⟩
      · intro y hy
        rw [wrapC_return hy]; rfl
    · have e : deadC dr (.let d k) = deadC dr k := by
        simp only [deadC, Bool.not_eq_true] at hc ⊢
        simp [hc]
      rw [e] at hΓ ⊢
      have hm : mentionsC d.fvarId (deadC dr k) = false := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
        simpa using hc.1
      simp only [wrapC] at h
      exact ih k hk (chk_drop dr d k hm h) hΓ
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [deadC, wrapC] at h hΓ ⊢
    unfold chkB at h ⊢
    simp only [FunDecl.params, FunDecl.fvarId, FunDecl.value] at h ⊢
    simp only [varsC, List.mem_cons, List.mem_append] at hΓ
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨⟨h.1.1.1, ?_⟩, ih v hv h.1.2 (fun y hy => hΓ y (by tauto))⟩,
        ih k hk h.2 (fun y hy => hΓ y (by tauto))⟩
      rw [paramsB_congr (fun y hy => hΓ y (by tauto))]
      exact h.1.1.2
    · cases h
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [deadC, wrapC] at h hΓ ⊢
    rw [deadAs_eq_map, wrapAs_eq_map, Array.map_map] at hΓ ⊢
    rw [wrapAs_eq_map] at h
    have hd : Γ' dsc = Γ dsc := hΓ dsc (by simp [varsC])
    have hΓa : ∀ y ∈ varsAs (alts.map (wrapA ∘ deadA dr)), Γ' y = Γ y :=
      fun y hy => hΓ y (by simp only [varsC, List.mem_cons]; right; exact hy)
    unfold chkB at h ⊢
    simp only [Cases.discr, Cases.alts, Cases.typeName] at h ⊢
    rw [hd]
    have halts : ∀ j (hj : j < alts.size),
        chkB false R Pg sl Δ rt Γ (wrapA alts[j]).getCode = true →
        chkB false R Pg' sl Δ rt Γ' ((wrapA ∘ deadA dr) alts[j]).getCode = true := by
      intro j hj hc
      simp only [Function.comp, getCode_wrapA, getCode_deadA] at hc ⊢
      have hs := sizeOf_alt_lt ⟨tn, rty, dsc, alts⟩ ⟨j, hj⟩
      simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN
      refine ih _ (by simp [Cases.alts] at hs; omega) hc (fun y hy => hΓa y ?_)
      have := varsAs_get (alts := alts.map (wrapA ∘ deadA dr)) j (by simpa using hj) y
      apply this
      simpa [Function.comp, getCode_wrapA, getCode_deadA] using hy
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, all_alts_map2 alts halts h.2⟩
      rw [tagsBelow_map (fun a => by simp [ctorTag_wrapA, ctorTag_deadA])]
      rw [tagsBelow_map (fun a => by simp [ctorTag_wrapA])] at h
      exact h.1.2
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, all_alts_map2 alts halts h.2⟩
      rw [tagsB_map (fun a => by simp [ctorTag_wrapA, ctorTag_deadA])]
      rw [tagsB_map (fun a => by simp [ctorTag_wrapA])] at h
      exact h.1.2
    · cases h
  | «return» y =>
    simp only [deadC, wrapC] at h hΓ ⊢
    unfold chkB at h ⊢
    rw [hΓ y (by simp [varsC])]
    exact h
  | jmp j as =>
    simp only [deadC, wrapC] at h hΓ ⊢
    unfold chkB at h ⊢
    split at h
    · rename_i ps hps
      simp only [List.all_eq_true] at h ⊢
      intro p hp
      rw [argTyB_congr (fun x e => hΓ x ?_)]
      · exact h p hp
      · simp only [varsC, List.mem_cons]; right
        exact mem_varsArgs (e ▸ (List.of_mem_zip hp).1)
    · rfl
  | sset => simp only [wrapC] at h; rw [chk_sset_false] at h; cases h
  | uset => simp only [wrapC] at h; rw [chk_uset_false] at h; cases h
  | _ =>
    simp only [deadC, wrapC] at h ⊢
    unfold chkB at h ⊢
    exact h

end Middle.Dead.Wf
