import EraseProof.Partial.Scope6

/-!
# Instantiation and bounds on loose bound variables

Lemmas on `LBnd`: the bound can be raised (`lbnd_mono`); instantiation by closed terms lowers it
(`lbnd_inst`, `lbnd_instL`); a term that lifting at `s` leaves unchanged is bounded by `s`
(`lbnd_of_lift`).

Counterpart: the closedness lemmas behind MetaRocq's `eval_closed` (`MR P/PCUICWcbvEval.v`).
-/

open Lean Erasure

namespace EraseProof.Partial

theorem lbnd_mono (e : Lean.Expr) : ∀ {k k' : Nat}, LBnd k e → k ≤ k' → LBnd k' e := by
  induction e with
  | bvar i => intro k k' h hk; simp only [LBnd] at h ⊢; omega
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intros; trivial
  | app f g ihf ihg =>
    intro k k' h hk; simp only [LBnd] at h ⊢; exact ⟨ihf h.1 hk, ihg h.2 hk⟩
  | lam n t b bi iht ihb =>
    intro k k' h hk; simp only [LBnd] at h ⊢; exact ⟨iht h.1 hk, ihb h.2 (by omega)⟩
  | forallE n t b bi iht ihb =>
    intro k k' h hk; simp only [LBnd] at h ⊢; exact ⟨iht h.1 hk, ihb h.2 (by omega)⟩
  | letE n t v b nd iht ihv ihb =>
    intro k k' h hk; simp only [LBnd] at h ⊢
    exact ⟨iht h.1 hk, ihv h.2.1 hk, ihb h.2.2 (by omega)⟩
  | mdata m e ih => intro k k' h hk; simp only [LBnd] at h ⊢; exact ih h hk
  | proj s i e ih => intro k k' h hk; simp only [LBnd] at h ⊢; exact ih h hk

/-- **Instantiating a closed term lowers the bound.** -/
theorem lbnd_inst {a : Lean.Expr} (ha : LBnd 0 a) (b : Lean.Expr) :
    ∀ {k d : Nat}, LBnd (k + 1) b → d ≤ k → LBnd k (b.instantiate1' a d) := by
  induction b with
  | bvar i =>
    intro k d h hd
    simp only [LBnd] at h
    simp only [Lean.Expr.instantiate1']
    split
    · simp only [LBnd]; omega
    · split
      · rw [(lbnd_fix a 0 ha).2 0 d (Nat.le_refl _)]
        exact lbnd_mono a ha (Nat.zero_le _)
      · simp only [LBnd]; omega
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intros; trivial
  | app f g ihf ihg =>
    intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢
    exact ⟨ihf h.1 hd, ihg h.2 hd⟩
  | lam n t b bi iht ihb =>
    intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢
    exact ⟨iht h.1 hd, ihb (k := k + 1) h.2 (by omega)⟩
  | forallE n t b bi iht ihb =>
    intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢
    exact ⟨iht h.1 hd, ihb (k := k + 1) h.2 (by omega)⟩
  | letE n t v b nd iht ihv ihb =>
    intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢
    exact ⟨iht h.1 hd, ihv h.2.1 hd, ihb (k := k + 1) h.2.2 (by omega)⟩
  | mdata m e ih => intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢; exact ih h hd
  | proj s i e ih => intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢; exact ih h hd

theorem lbnd_foldl_iff {k : Nat} : ∀ (as : List Lean.Expr) (f : Lean.Expr),
    LBnd k (as.foldl .app f) ↔ LBnd k f ∧ ∀ a ∈ as, LBnd k a
  | [], f => by simp
  | a :: as, f => by
    rw [List.foldl_cons, lbnd_foldl_iff as (.app f a)]
    simp only [LBnd, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem lbnd_mkAppN {k : Nat} (f : Lean.Expr) (as : List Lean.Expr) :
    LBnd k (mkAppN f as.toArray) ↔ LBnd k f ∧ ∀ a ∈ as, LBnd k a := by
  rw [mkAppN_eq_foldl]; exact lbnd_foldl_iff as f

theorem lbnd_instLevels {ps : List Name} {us : List Level} (e : Lean.Expr) :
    ∀ {k : Nat}, LBnd k (Pure.instLevels ps us e) ↔ LBnd k e := by
  induction e with
  | bvar i => intro k; simp only [Pure.instLevels]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro k; simp [Pure.instLevels, LBnd]
  | app f g ihf ihg => intro k; simp only [Pure.instLevels, LBnd, ihf, ihg]
  | lam n t b bi iht ihb => intro k; simp only [Pure.instLevels, LBnd, iht, ihb]
  | forallE n t b bi iht ihb => intro k; simp only [Pure.instLevels, LBnd, iht, ihb]
  | letE n t v b nd iht ihv ihb => intro k; simp only [Pure.instLevels, LBnd, iht, ihv, ihb]
  | mdata m e ih => intro k; simp only [Pure.instLevels, LBnd, ih]
  | proj s i e ih => intro k; simp only [Pure.instLevels, LBnd, ih]

theorem lbnd_natLitCtor {e : Lean.Expr} (h : LBnd 0 e) : LBnd 0 (natLitCtor e) := by
  unfold natLitCtor
  split <;> simp_all [LBnd]

theorem mapM_some_mem {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {rs : List β}, l.mapM g = some rs → ∀ r ∈ rs, ∃ x ∈ l, g x = some r
  | [], rs, h, r, hr => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; cases hr
  | x :: l, rs, h, r, hr => by
    simp only [List.mapM_cons] at h
    cases hgx : g x with
    | none => simp [hgx] at h
    | some b =>
      cases hl : l.mapM g with
      | none => simp [hgx, hl] at h
      | some bs =>
        simp [hgx, hl] at h
        subst h
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨x, List.mem_cons_self, hgx⟩
        · obtain ⟨y, hy, hgy⟩ := mapM_some_mem hl r hr
          exact ⟨y, List.mem_cons_of_mem _ hy, hgy⟩

theorem mapM_some_length {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {rs : List β}, l.mapM g = some rs → rs.length = l.length
  | [], rs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | x :: l, rs, h => by
    simp only [List.mapM_cons] at h
    cases hgx : g x with
    | none => simp [hgx] at h
    | some b =>
      cases hl : l.mapM g with
      | none => simp [hgx, hl] at h
      | some bs =>
        simp [hgx, hl] at h
        subst h
        simp [mapM_some_length hl]

/-- **Instantiation does not lower the bound of the instantiated term by more than one.** -/
theorem lbnd_of_inst {x : Lean.Expr} (b : Lean.Expr) :
    ∀ {k d : Nat}, LBnd k (b.instantiate1' x d) → d ≤ k → LBnd (k + 1) b := by
  induction b with
  | bvar i =>
    intro k d h hd
    simp only [Lean.Expr.instantiate1'] at h
    simp only [LBnd]
    split at h
    · simp only [LBnd] at h; omega
    · split at h
      · omega
      · simp only [LBnd] at h; omega
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intros; trivial
  | app f g ihf ihg =>
    intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢
    exact ⟨ihf h.1 hd, ihg h.2 hd⟩
  | lam n t b bi iht ihb =>
    intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢
    exact ⟨iht h.1 hd, ihb (k := k + 1) h.2 (by omega)⟩
  | forallE n t b bi iht ihb =>
    intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢
    exact ⟨iht h.1 hd, ihb (k := k + 1) h.2 (by omega)⟩
  | letE n t v b nd iht ihv ihb =>
    intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢
    exact ⟨iht h.1 hd, ihv h.2.1 hd, ihb (k := k + 1) h.2.2 (by omega)⟩
  | mdata m e ih => intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢; exact ih h hd
  | proj s i e ih => intro k d h hd; simp only [LBnd, Lean.Expr.instantiate1'] at h ⊢; exact ih h hd

/-- **A closed instance bounds the term by the length of the substitution.** -/
theorem lbnd_of_instL : ∀ (γ : List Lean.Expr) (e : Lean.Expr), LBnd 0 (instL γ e) →
    LBnd γ.length e
  | [], _, h => h
  | x :: γ, e, h => by
    have := lbnd_of_instL γ (e.instantiate1' x) h
    simpa using lbnd_of_inst (x := x) e (k := γ.length) (d := 0) this (Nat.zero_le _)

/-- **Instantiation by closed terms as many as the bound closes a term.** -/
theorem lbnd_instL : ∀ (γ : List Lean.Expr) (e : Lean.Expr), (∀ x ∈ γ, LBnd 0 x) →
    LBnd γ.length e → LBnd 0 (instL γ e)
  | [], _, _, h => h
  | x :: γ, e, hγ, h =>
    lbnd_instL γ (e.instantiate1' x) (fun y hy => hγ y (List.mem_cons_of_mem _ hy))
      (lbnd_inst (hγ x List.mem_cons_self) e (k := γ.length) (d := 0) (by simpa using h)
        (Nat.zero_le _))

theorem lbnd_of_lift : ∀ (e : Lean.Expr) {s : Nat}, e.liftLooseBVars' s 1 = e → LBnd s e := by
  intro e
  induction e with
  | bvar i =>
    intro s h
    simp only [Lean.Expr.liftLooseBVars', Lean.Expr.bvar.injEq] at h
    simp only [LBnd]
    split at h <;> omega
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intros; trivial
  | app f g ihf ihg =>
    intro s h; simp only [Lean.Expr.liftLooseBVars', Lean.Expr.app.injEq] at h
    exact ⟨ihf h.1, ihg h.2⟩
  | lam n t b bi iht ihb =>
    intro s h; simp only [Lean.Expr.liftLooseBVars', Lean.Expr.lam.injEq] at h
    exact ⟨iht h.2.1, ihb h.2.2.1⟩
  | forallE n t b bi iht ihb =>
    intro s h; simp only [Lean.Expr.liftLooseBVars', Lean.Expr.forallE.injEq] at h
    exact ⟨iht h.2.1, ihb h.2.2.1⟩
  | letE n t v b nd iht ihv ihb =>
    intro s h; simp only [Lean.Expr.liftLooseBVars', Lean.Expr.letE.injEq] at h
    exact ⟨iht h.2.1, ihv h.2.2.1, ihb h.2.2.2.1⟩
  | mdata m e ih =>
    intro s h; simp only [Lean.Expr.liftLooseBVars', Lean.Expr.mdata.injEq] at h; exact ih h.2
  | proj t i e ih =>
    intro s h; simp only [Lean.Expr.liftLooseBVars', Lean.Expr.proj.injEq] at h; exact ih h.2.2

/-- **A closed term has no loose bound variable.** -/
theorem closed_lbnd {e : Lean.Expr} (h : ClosedE6 e) : LBnd 0 e := lbnd_of_lift e (h.2 0 1)

theorem lbnd_piInst : ∀ (as : List Lean.Expr) (ty ty' : Lean.Expr), piInst as ty = some ty' →
    LBnd 0 ty → (∀ a ∈ as, LBnd 0 a) → LBnd 0 ty'
  | [], ty, ty', h, hty, _ => by simp only [piInst, Option.some.injEq] at h; subst h; exact hty
  | a :: as, .forallE _ _ b _, ty', h, hty, has => by
    simp only [piInst] at h
    simp only [LBnd] at hty
    exact lbnd_piInst as _ ty' h (lbnd_inst (has a List.mem_cons_self) b (k := 0) hty.2
      (Nat.le_refl _)) (fun x hx => has x (List.mem_cons_of_mem _ hx))
  | _ :: _, .bvar _, _, h, _, _ | _ :: _, .fvar _, _, h, _, _ | _ :: _, .mvar _, _, h, _, _
  | _ :: _, .sort _, _, h, _, _ | _ :: _, .const _ _, _, h, _, _ | _ :: _, .app _ _, _, h, _, _
  | _ :: _, .lam _ _ _ _, _, h, _, _ | _ :: _, .letE _ _ _ _ _, _, h, _, _
  | _ :: _, .lit _, _, h, _, _ | _ :: _, .mdata _ _, _, h, _, _
  | _ :: _, .proj _ _ _, _, h, _, _ => by simp [piInst] at h

theorem lbnd_lamsOf : ∀ (k : Nat) (ty body e : Lean.Expr) {j : Nat}, lamsOf k ty body = some e →
    LBnd j ty → LBnd (j + k) body → LBnd j e
  | 0, _, body, e, j, h, _, hb => by
    simp only [lamsOf, Option.some.injEq] at h; subst h; simpa using hb
  | k + 1, .forallE n d b bi, body, e, j, h, hty, hb => by
    simp only [lamsOf, Option.map_eq_some_iff] at h
    obtain ⟨e', he', rfl⟩ := h
    simp only [LBnd] at hty ⊢
    have hb' : LBnd (j + 1 + k) body := by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hb
    exact ⟨hty.1, lbnd_lamsOf k b body e' (j := j + 1) he' hty.2 hb'⟩
  | _ + 1, .bvar _, _, _, _, h, _, _ | _ + 1, .fvar _, _, _, _, h, _, _
  | _ + 1, .mvar _, _, _, _, h, _, _ | _ + 1, .sort _, _, _, _, h, _, _
  | _ + 1, .const _ _, _, _, _, h, _, _ | _ + 1, .app _ _, _, _, _, h, _, _
  | _ + 1, .lam _ _ _ _, _, _, _, h, _, _ | _ + 1, .letE _ _ _ _ _, _, _, _, h, _, _
  | _ + 1, .lit _, _, _, _, h, _, _ | _ + 1, .mdata _ _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, h, _, _ => by simp [lamsOf] at h

/-- **The η-expansion of a closed spine is closed**, when the declarations' types are closed
(`heta` of `srcEvalD_lbnd`). -/
theorem etaSpine?_lbnd {σ : EvalEnv}
    (htype : ∀ c ci, findDecl σ.decls c = some ci → LBnd 0 ci.type)
    {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    (h : σ.etaSpine? c us as = some e') (has : ∀ a ∈ as, LBnd 0 a) : LBnd 0 e' := by
  unfold EvalEnv.etaSpine? at h
  cases hci : findDecl σ.decls c with
  | none => simp [hci] at h
  | some ci =>
    cases har : specialArity σ c with
    | none => simp [hci, har] at h
    | some ar =>
      simp only [hci, har] at h
      split at h
      · obtain ⟨ty, hty, he⟩ := Option.bind_eq_some_iff.1 h
        have hty0 := lbnd_piInst as _ ty hty ((lbnd_instLevels _).2 (htype c ci hci)) has
        refine lbnd_lamsOf _ ty _ e' (j := 0) he hty0 ?_
        refine (lbnd_mkAppN _ _).2 ⟨trivial, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          rw [(lbnd_fix y 0 (has y hy)).2 0 _ (Nat.le_refl _)]
          exact lbnd_mono y (has y hy) (Nat.zero_le _)
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
          simp only [List.mem_reverse, List.mem_range] at hi
          simp only [LBnd]; omega
      · cases h

/-- **The δ-bodies are closed** when the definitions' values are closed (`hunf` of
`srcEvalD_lbnd`). -/
theorem unfold?_lbnd {σ : EvalEnv}
    (hval : ∀ c v, findDecl σ.decls c = some (.defnInfo v) → LBnd 0 v.value)
    {c : Name} {ci : ConstantInfo} {body : Lean.Expr} (h : σ.unfold? c = some (ci, body)) :
    LBnd 0 body := by
  unfold EvalEnv.unfold? at h
  split at h
  · rename_i v hv
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hval c v hv
  · cases h

section
variable {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop}

theorem ctorValue_lbnd {T : Name} {m : Lean.Expr} {i : Nat} {fs : List Lean.Expr}
    (hcv : CtorValue σ T m i fs) (hm : LBnd 0 m) : ∀ f ∈ fs, LBnd 0 f := by
  obtain ⟨_, _, _, ps, -, -, -, -, -, rfl⟩ := hcv
  intro f hf
  exact (lbnd_mkAppN _ _).1 hm |>.2 f (List.mem_append_right _ hf)

theorem ruleValue_lbnd {rl : RecursorRule} {m : Lean.Expr} {fs : List Lean.Expr}
    (hrv : RuleValue σ rl m fs) (hm : LBnd 0 m) : ∀ f ∈ fs, LBnd 0 f := by
  obtain ⟨_, _, qs, -, -, -, -, rfl⟩ := hrv
  intro f hf
  exact (lbnd_mkAppN _ _).1 hm |>.2 f (List.mem_append_right _ hf)

/-- **Runs keep terms closed**, when the declarations the semantics unfolds are closed, the
η-expansions of closed spines are closed and the rule instances keep closedness. -/
theorem srcEvalD_lbnd
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {e v : Lean.Expr} (h : SrcEvalD Rule σ C e v) : LBnd 0 e → LBnd 0 v := by
  have spine : ∀ {c : Name} {us : List Level} {as : List Lean.Expr},
      LBnd 0 (mkAppN (.const c us) as.toArray) → ∀ a ∈ as, LBnd 0 a :=
    fun h => ((lbnd_mkAppN _ _).1 h).2
  have fam : ∀ {as vs : List Lean.Expr}, as.length = vs.length → (∀ a ∈ as, LBnd 0 a) →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → LBnd 0 a → LBnd 0 v) →
      ∀ v ∈ vs, LBnd 0 v := fun hlen has ih v hv => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ih i _ _ (List.getElem?_eq_getElem (hlen ▸ hi)) (List.getElem?_eq_getElem hi)
      (has _ (List.getElem_mem _))
  induction h with
  | beta _ _ _ _ ihf iha ihb =>
    intro he
    simp only [LBnd] at he
    have hf := ihf he.1
    simp only [LBnd] at hf
    exact ihb (lbnd_inst (iha he.2) _ (k := 0) hf.2 (Nat.le_refl _))
  | zeta _ _ ih1 ih2 =>
    intro he
    simp only [LBnd] at he
    exact ih2 (lbnd_inst (ih1 he.2.1) _ (k := 0) he.2.2 (Nat.le_refl _))
  | delta hu _ ih =>
    intro _
    exact ih ((lbnd_instLevels _).2 (hunf _ _ _ hu))
  | deltaRec hfd _ _ _ _ hpr _ _ hlen _ _ _ ihas ihr =>
    intro he
    apply ihr
    have hvs := fam hlen (spine he) ihas
    exact (lbnd_mkAppN _ _).2 ⟨(lbnd_instLevels _).2 (hpre _ _ _ hfd hpr), hvs⟩
  | constAtom _ => intro h; exact h
  | eta he' => intro he; exact heta _ _ _ _ he' (spine he)
  | ctor _ _ hlen _ ih =>
    intro he
    exact (lbnd_mkAppN _ _).2 ⟨trivial, fam hlen (spine he) ih⟩
  | casesIota _ _ hm _ hcv halt _ ihm ihb =>
    intro he
    have has := spine he
    have hmv := ihm (has _ (List.mem_of_getElem? hm))
    exact ihb ((lbnd_mkAppN _ _).2 ⟨has _ (List.mem_of_getElem? halt), ctorValue_lbnd hcv hmv⟩)
  | casesLitZero _ _ _ _ _ halt _ _ ihb =>
    intro he
    exact ihb (spine he _ (List.mem_of_getElem? halt))
  | casesLitSucc _ _ _ _ _ halt _ _ ihb =>
    intro he
    apply ihb
    simp only [LBnd]
    exact ⟨spine he _ (List.mem_of_getElem? halt), trivial⟩
  | casesProof _ _ _ _ _ _ _ _ _ _ _ _ _ halt _ _ ihb =>
    intro he
    exact ihb (spine he _ (List.mem_of_getElem? halt))
  | quotMk _ _ _ ih =>
    intro he
    have has := spine he
    refine (lbnd_mkAppN _ _).2 ⟨trivial, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact has _ (by simp)
    · exact has _ (by simp)
    · exact ih (has _ (by simp))
  | quotLift _ _ _ _ _ _ _ ihf ihq ihb =>
    intro he
    have has := spine he
    have hf := ihf (has _ (by simp))
    simp only [LBnd] at hf
    have hq := ihq (has _ (by simp))
    have ha := ((lbnd_mkAppN _ _).1 hq).2 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ihb (lbnd_inst ha _ (k := 0) hf.2 (Nat.le_refl _))
  | recIota _ _ _ _ _ _ _ _ _ _ hlm _ _ _ hcv _ hmk hmap hlr _ _ ihmins ihmaj ihihs ihfin =>
    intro he
    have has := spine he
    have hmvs := fam hlm (fun x hx => has x (by simp [hx])) ihmins
    have hmj := ihmaj (has _ (by simp))
    have hfs := ctorValue_lbnd hcv (lbnd_natLitCtor hmj)
    have hrfs : ∀ f ∈ _, LBnd 0 f := fun f hf => by
      obtain ⟨_, -, hg⟩ := mapM_some_mem hmap f hf
      exact hfs f (List.mem_of_getElem? hg)
    have hihvs := fam hlr hrfs fun i f w hf hw hfc => ihihs i f w hf hw
      ((lbnd_mkAppN _ _).2 ⟨trivial, fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with ((hx | hx) | hx) | rfl
        · exact has x (by simp [hx])
        · exact has x (by simp [hx])
        · exact hmvs x hx
        · exact hfc⟩)
    apply ihfin
    refine (lbnd_mkAppN _ _).2 ⟨hmvs _ (List.mem_of_getElem? hmk), fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hfs x hx
    · exact hihvs x hx
  | recIotaMut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlm _ _ hcv _ hmk hmap hlr _ _ ihmins ihmaj ihihs
      ihfin =>
    intro he
    have has := spine he
    have hmvs := fam hlm (fun x hx => has x (by simp [hx])) ihmins
    have hmj := ihmaj (has _ (by simp))
    have hfs := ctorValue_lbnd hcv (lbnd_natLitCtor hmj)
    have hrfs : ∀ f ∈ _, LBnd 0 f := fun f hf => by
      obtain ⟨_, -, hg⟩ := mapM_some_mem hmap f hf
      exact hfs f (List.mem_of_getElem? hg)
    have hlh := mapM_some_length hmap
    apply ihfin
    refine (lbnd_mkAppN _ _).2 ⟨hmvs _ (List.mem_of_getElem? hmk), fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hfs x hx
    · obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem hx
      rw [← hwi]
      have hi' := lt_of_lt_of_eq hi hlr.symm
      have hi'' := lt_of_lt_of_eq hi' hlh
      exact ihihs i _ _ _ (List.getElem?_eq_getElem hi'') (List.getElem?_eq_getElem hi')
        (List.getElem?_eq_getElem hi) ((lbnd_mkAppN _ _).2 ⟨trivial, fun y hy => by
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with ((hy | hy) | hy) | rfl
          · exact has y (by simp [hy])
          · exact has y (by simp [hy])
          · exact hmvs y hy
          · exact hrfs _ (List.getElem_mem _)⟩)
  | recIotaNested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlm _ _ _ hrv _ hmk hmap hlr _ _ ihmins ihmaj
      ihihs ihfin =>
    intro he
    have has := spine he
    have hmvs := fam hlm (fun x hx => has x (by simp [hx])) ihmins
    have hmj := ihmaj (has _ (by simp))
    have hfs := ruleValue_lbnd hrv hmj
    have hrfs : ∀ f ∈ _, LBnd 0 f := fun f hf => by
      obtain ⟨_, -, hg⟩ := mapM_some_mem hmap f hf
      exact hfs f (List.mem_of_getElem? hg)
    have hlh := mapM_some_length hmap
    apply ihfin
    refine (lbnd_mkAppN _ _).2 ⟨hmvs _ (List.mem_of_getElem? hmk), fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hfs x hx
    · obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem hx
      rw [← hwi]
      have hi' := lt_of_lt_of_eq hi hlr.symm
      have hi'' := lt_of_lt_of_eq hi' hlh
      exact ihihs i _ _ _ (List.getElem?_eq_getElem hi'') (List.getElem?_eq_getElem hi')
        (List.getElem?_eq_getElem hi) ((lbnd_mkAppN _ _).2 ⟨trivial, fun y hy => by
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with ((hy | hy) | hy) | rfl
          · exact has y (by simp [hy])
          · exact has y (by simp [hy])
          · exact hmvs y hy
          · exact hrfs _ (List.getElem_mem _)⟩)
  | proj _ hcv hfi ih =>
    intro he
    simp only [LBnd] at he
    exact ctorValue_lbnd hcv (ih he) _ (List.mem_of_getElem? hfi)
  | projProp _ _ _ ih =>
    intro he
    simp only [LBnd] at he ⊢
    exact ih he
  | lit => intro _; trivial
  | appCong _ _ _ _ ihf iha =>
    intro he
    simp only [LBnd] at he ⊢
    exact ⟨ihf he.1, iha he.2⟩
  | mdata _ ih => intro he; simp only [LBnd] at he; exact ih he
  | atom _ => exact id
  | head hr _ ih =>
    intro he
    obtain ⟨h1, h2⟩ := hrule _ _ _ hr he
    exact h2 fun p hp => ih p hp (h1 p hp)

end

end EraseProof.Partial
