import EraseProof.FixBlockFacts

/-!
# Lemmas for the `deltaRec` case of the simulation

A definition by structural recursion that the configuration erases through its compiled
pre-definition evaluates by the rule `SrcEvalM.deltaRec`, and λ□ unfolds the emitted fixpoint of its
block. This file has lemmas for the comparison of the two. The body of a member with the fixpoints of the block
substituted for the fix variables is an erasure of the member's pre-definition
(`SimRecPre.BlockErases.unfold`). A typed spine of a constant without saturating binding translates
argument by argument (`SimRecPre.spine_tr`), and a typed spine of an erasable term is erasable when it
has no saturating head (`SimRecPre.erasable_spine`).

Reference: the `eval_fix` case of MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v:579`).
-/

open Lean Erasure
open Metalean (Defeq EnvWF TypeEq WHRed)

namespace EraseProof

namespace SimRecPre

variable {ζ : Metalean.Sigs}

variable {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-! ## Spines of a definition -/

/-- A spine with one more argument. -/
theorem mkAppN_snoc' (f : Expr) (as : List Expr) (a : Expr) :
    mkAppN f (as ++ [a]).toArray = .app (mkAppN f as.toArray) a := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]; rfl

/-- A spine of a spine. -/
theorem mkAppN_mkAppN (f : Expr) (l₁ l₂ : List Expr) :
    mkAppN (mkAppN f l₁.toArray) l₂.toArray = mkAppN f (l₁ ++ l₂).toArray := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]

/-- The first argument of a spine. -/
theorem mkAppN_cons' (f a : Expr) (as : List Expr) :
    mkAppN f (a :: as).toArray = mkAppN (.app f a) as.toArray := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl]; rfl

/-- A spine of a definition has no saturating head. -/
theorem spine_not_special {c : Name} {us : List Level} (hns : ¬ SpecialHead B (.const c us))
    (l : List Expr) : ¬ SpecialHead B (mkAppN (.const c us) l.toArray) :=
  fun ⟨c', us', b, hfn, hb, hs⟩ => hns ⟨c', us', b, by
    rw [SrcDefeq.getAppFn_mkAppN_const] at hfn; simpa [Expr.getAppFn] using hfn, hb, hs⟩

/-- A typed translation of a spine of a constant without saturating binding translates the
constant and, typed, every argument. -/
theorem spine_tr (hE : EnvWF E) {c : Name} {us : List Level} (hns : ¬ SpecialHead B (.const c us)) :
    ∀ (as : List Expr) {t T : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil [] (mkAppN (.const c us) as.toArray) t → E[.nil] ⊢ t : T →
      (∃ t₀, TrM E B lps .nil [] (.const c us) t₀) ∧
        ∀ (i : Nat) a, as[i]? = some a → ∃ a₀ A, TrM E B lps .nil [] a a₀ ∧ E[.nil] ⊢ a₀ : A := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro t T he _; exact ⟨⟨t, he⟩, fun i a h => by simp at h⟩
  | append_singleton as a ih =>
    intro t T he ht
    rw [mkAppN_snoc'] at he
    obtain ⟨f', a', hf', ha', rfl, ⟨F, hF⟩, ⟨A, hA⟩⟩ :=
      TrM.wf_app hE SrcDefeq.nil_ok (spine_not_special hns as) he ht
    obtain ⟨hh, hargs⟩ := ih hf' hF
    refine ⟨hh, fun i x hx => ?_⟩
    rcases Nat.lt_or_ge i as.length with hi | hi
    · rw [List.getElem?_append_left hi] at hx
      exact hargs i x hx
    · rw [List.getElem?_append_right hi] at hx
      obtain ⟨h0, rfl⟩ : i - as.length = 0 ∧ a = x := by
        rcases h : i - as.length with _ | k
        · rw [h] at hx; simpa using hx
        · rw [h] at hx; simp at hx
      exact ⟨a', A, ha', hA⟩

/-- `ms` is the block of `c`, whose members have the level parameters `lvls`, at the levels `us`: `c` is its member `i`, and the
bodies are erasures of the pre-definitions (the premises of the rule `Erases.constFix`). -/
structure BlockErases (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv) (lvls : List Name) (us : List Level)
    (c : Name) (ms : List (FixMember ζ lps.length)) (i : Nat) : Prop where
  block : FixBlockC E B lps σ lvls us ms
  at_ : ∃ m, ms[i]? = some m ∧ m.name = c
  bodies : ∀ m ∈ ms, Erases E B lps σ .nil (fixCtx ms) (Pure.instLevels lvls us m.pre) m.b
  closed : closedn 0 (.fix (fixDefs ms) i) = true
  noFVar : ∀ y, hasFVar y (.fix (fixDefs ms) i) = false

/-- The block of a declaration of the λ□ environment, at the levels of a use of the constant. -/
theorem BlockErases.instL {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {c : Name} {d : DefinitionVal} {us : List Level} {ms : List (FixMember ζ d.levelParams.length)}
    {i : Nat} {m : FixMember ζ d.levelParams.length} {ls : Fin d.levelParams.length → Metalean.Level lps.length}
    (hls : TrLevels lps us d.levelParams.length = some ls)
    (hB : FixBlockC E B d.levelParams σ d.levelParams (d.levelParams.map .param) ms) (hi : ms[i]? = some m) (hm : m.name = c)
    (hb : ∀ m' ∈ ms, Erases E B d.levelParams σ .nil (fixCtx ms) m'.pre m'.b)
    (hcl : closedn 0 (.fix (fixDefs ms) i) = true) (hfv : ∀ y, hasFVar y (.fix (fixDefs ms) i) = false)
    (hnd : d.levelParams.Nodup) (hlu : us.length = d.levelParams.length) :
    BlockErases E B lps σ d.levelParams us c (ms.map (·.instL ls)) i where
  block := by
    have h := hB.instLC hls
    rwa [map_param_instLevel hnd hlu] at h
  at_ := ⟨m.instL ls, by rw [List.getElem?_map, hi]; rfl, hm⟩
  bodies m' hm' := by
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm'
    obtain ⟨p, hpT⟩ := hB.tr m₀ hm₀
    have h := RelLevels.Erases.instL_gen henv hE hsub hls (hb m₀ hm₀) (RelLevels.TrM.lvlOK henv hE hsub hpT)
    rwa [← fixCtx_instL] at h
  closed := by rw [fixDefs_instL]; exact hcl
  noFVar := by rw [fixDefs_instL]; exact hfv

/-- The body of a member with the fixpoints of the block substituted for the fix variables is an erasure of the member's
pre-definition: each step is `Erases.fixSubst`. Reference: `erases_subst0` (`MR E/ESubstitution.v:612`). -/
theorem BlockErases.unfold {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {lvls : List Name}
    {us : List Level} {c : Name} {ms : List (FixMember ζ lps.length)} {i : Nat} (h : BlockErases E B lps σ lvls us c ms i)
    (hok : ∀ m ∈ ms, FixMemberC σ m) {m : FixMember ζ lps.length} (hm : m ∈ ms) :
    Erases E B lps σ .nil [] (Pure.instLevels lvls us m.pre)
      (substl (fixSubst (fixDefs ms)) (absFix (ms.map (·.x)) m.b)) := by
  have hF : ∀ (k : Nat) (m' : FixMember ζ lps.length), ms[k]? = some m' → ∀ {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n)
      (Δ : MLCtx ζ lps.length n), Erases E B lps σ Γ Δ (.const m'.name us) (.fix (fixDefs ms) k) := by
    intro k m' hk n Γ Δ
    have hk' := hok m' (List.mem_of_getElem? hk)
    obtain ⟨d, h1, h5, h6, h7⟩ := h.block.defn (List.mem_of_getElem? hk) hk'
    subst h7
    exact .constFix h1 rfl hk'.2.1 hk'.2.2 h5 h6 h.block hk rfl h.bodies h.closed h.noFVar
  have hcl0 : closedn 0 m.b = true := by
    obtain ⟨p, hp⟩ := h.block.tr_inst henv hsub hm (hok m hm)
    have := Erases.closed (trM_fixCtx hp (h.block.pre_noFVar hm) ms) (h.bodies m hm)
    rwa [show (fixCtx ms).countP (·.1.isNone) = 0 by simp [fixCtx, List.countP_eq_zero]] at this
  have key := substFix_induct (F := fun k => .fix (fixDefs ms) k) (ms := ms)
    (Q := fun Δ r => Erases E B lps σ .nil Δ (Pure.instLevels lvls us m.pre) r ∧ closedn 0 r = true)
    (fun k m' r hk ⟨h1, h2⟩ => by
      have hm' := List.mem_of_getElem? hk
      obtain ⟨kind, nl, η, ls, ht, hinj⟩ := h.block.const_t henv hsub hm' (hok m' hm')
      refine ⟨Erases.fixSubst (show closedn 0 (.fix (fixDefs ms) k) = true from h.closed)
        (fun c ci h => (AbsFV.closed_types henv hsub c ci h).2) hinj (hF k m' hk)
        h1 (by rw [findFix_fixCtx_take h.block.vars hk, ht])
        (by rw [fixCtx_take_succ hk]; exact drop_last _ _ _) (h.block.pre_noFVar hm _)
        (h.block.constAt_inst henv hE hsub hm (hok m hm) hm') h2, ?_⟩
      exact TargetLift.closedn_csubst (show closedn 0 (.fix (fixDefs ms) k) = true from h.closed) _ 0 0
        (Steps.closedn_toBvar _ _ 0 h2) (Nat.le_refl _))
    ms.length (Nat.le_refl _) m.b (by rw [List.take_length]; exact ⟨h.bodies m hm, hcl0⟩)
  rw [substl_absFix _ _ _ (by simp [fixSubst, length_fixDefs])]
  · simpa [fixSubst, length_fixDefs] using key.1
  · intro F hF' y
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hF'
    exact h.noFVar y

/-- The block of the declaration of a definition in the λ□ environment, at the levels of a use of the constant that has a
translation; the λ□ fixpoint is the same. -/
theorem BlockErases.of_decl {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {c : Name} {d : DefinitionVal} {us : List Level} {ms : List (FixMember ζ d.levelParams.length)}
    {i : Nat} {m : FixMember ζ d.levelParams.length} {th : Metalean.Expr ζ lps.length 0}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hth : TrM E B lps .nil [] (.const c us) th)
    (hB : FixBlockC E B d.levelParams σ d.levelParams (d.levelParams.map .param) ms) (hi : ms[i]? = some m) (hm : m.name = d.name)
    (hb : ∀ m' ∈ ms, Erases E B d.levelParams σ .nil (fixCtx ms) m'.pre m'.b)
    (hcl : closedn 0 (.fix (fixDefs ms) i) = true) (hfv : ∀ y, hasFVar y (.fix (fixDefs ms) i) = false) :
    ∃ ms' : List (FixMember ζ lps.length), fixDefs ms' = fixDefs ms ∧ BlockErases E B lps σ d.levelParams us c ms' i := by
  obtain ⟨η, hη, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub hc)
  obtain ⟨ls, -, hls⟩ := SrcDefeq.trM_const_inv' hη hth
  exact ⟨_, fixDefs_instL ls ms, BlockErases.instL henv hE hsub hls hB hi (hm.trans (findDecl_eq_some hc).2) hb hcl hfv
    (henv.levelParams_nodup (findDecl_eq_some (SrcDefeq.findDecl_sub hsub hc)).1)
    (RelLevels.TrM.lvlOK henv hE hsub hth _ hc (.inr (.inl ⟨_, rfl⟩)))⟩

/-- The unfolding of the fixpoint of the block of a definition: an erasure of its pre-definition at the levels of the block, with
erased dependencies when the fixpoint has them. -/
theorem BlockErases.start {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {c : Name} {d : DefinitionVal} {us : List Level} {pre : Expr}
    {ms : List (FixMember ζ lps.length)} {i : Nat} (h : BlockErases E B lps σ d.levelParams us c ms i)
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    (hat : σ.isAtom c = false) (hax : σ.axiomatized (.defnInfo d) = false) (hrp : σ.recPre? (.defnInfo d) = some pre) :
    ∃ G, Erases E B lps σ .nil [] (Pure.instLevels d.levelParams us pre) G ∧ cunfoldFix (fixDefs ms) i = some (0, G) ∧
      (∀ {lenv : GlobalDeclarations}, ErasesDeps E B σ lenv (.fix (fixDefs ms) i) → ErasesDeps E B σ lenv G) ∧
      closedn 0 G = true := by
  obtain ⟨m, hi, hmc⟩ := h.at_
  have hmm := List.mem_of_getElem? hi
  obtain rfl : m.pre = pre := by
    obtain ⟨ci, h1, h6, -⟩ := h.block.decl m hmm
    rw [hmc, hc] at h1
    cases h1
    rw [hrp] at h6
    cases h6
    rfl
  have hok : FixMemberC σ m := by
    unfold FixMemberC
    rw [hmc]
    refine ⟨fun ci h1 => ?_, hco, hat⟩
    rw [hc] at h1
    cases h1
    exact ⟨rfl, hax⟩
  have hG := h.unfold henv hE hsub (h.block.okC hmm hok) hmm
  obtain ⟨p, hp⟩ := h.block.tr_inst henv hsub hmm hok
  refine ⟨_, hG, ?_, fun hdF => ?_, by simpa using Erases.closed hp hG⟩
  · simp only [cunfoldFix, getElem?_fixDefs hi, Option.map_some]
  · cases hdF with
    | fix h =>
      refine ErasesDeps.substl (fun F hF => ?_) (h _ (List.mem_of_getElem? (getElem?_fixDefs hi)))
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hF
      exact .fix h

/-- An erasure of a definition that is not a recognized `casesOn`, at the closed level: `□`, the λ□
constant, or the fixpoint of its block (`Erases.constFix`). -/
theorem head_inv {σ : EvalEnv} {c : Name} {us : List Level} {d : DefinitionVal} {pre : Expr}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    (hrp : σ.recPre? (.defnInfo d) = some pre) {hd : LBTerm}
    (h : Erases E B lps σ .nil [] (.const c us) hd) :
    (hd = .box ∧ ErasableS E B lps .nil [] (.const c us)) ∨ hd = .const (toKername c) ∨
    ∃ ms i, hd = .fix (fixDefs ms) i ∧ BlockErases E B lps σ d.levelParams us c ms i := by
  generalize hx : Expr.const c us = e at h
  cases h with
  | const => cases hx; exact .inr (.inl rfl)
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | fixVar _ _ hF => simp [MLCtx.findFix] at hF
  | constFix hci _ _ _ _ _ hB hi hn hb hcl hfv =>
    cases hx
    rw [hc] at hci; cases hci
    exact .inr (.inr ⟨_, _, rfl, hB, ⟨_, hi, hn⟩, hb, hcl, hfv⟩)
  | ctor hc' | quotMk hc' | quotLift hc' | recLet hc' | recFix hc' =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hc] at hc'; cases hc'
  | cases hc' | casesReduced hc' =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hco] at hc'; cases hc'
  | eta heta =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt heta
    rw [SimCases.specialArity_defn hc rfl hco] at har; cases har
  | bvar | fvar | lam | letE | app | proj | litZero | litSucc | mdata => cases hx

/-- An erasure of a spine of a definition that is not a recognized `casesOn`, at the closed level:
an erasure of the constant, other than `□`, applied to erasures of the arguments, or `□` applied
to erasures of the arguments after an erasable prefix. Reference: `erases_mkApps_inv`
(`MR E/ErasureProperties.v:105`). -/
theorem spine_inv {σ : EvalEnv} {c : Name} {us : List Level} {d : DefinitionVal} {pre : Expr}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    (hrp : σ.recPre? (.defnInfo d) = some pre) :
    ∀ (as : List Expr) {tb : LBTerm}, Erases E B lps σ .nil [] (mkAppN (.const c us) as.toArray) tb →
      (∃ hd as'', tb = mkApps hd as'' ∧ hd ≠ .box ∧ Erases E B lps σ .nil [] (.const c us) hd ∧
        List.Forall₂ (Erases E B lps σ .nil []) as as'') ∨
      (∃ k as'', k ≤ as.length ∧ tb = mkApps .box as'' ∧
        ErasableS E B lps .nil [] (mkAppN (.const c us) (as.take k).toArray) ∧
        List.Forall₂ (Erases E B lps σ .nil []) (as.drop k) as'') := by
  have hsa := SimCases.specialArity_defn hc rfl hco
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro tb h
    rcases head_inv hc hco hrp h with ⟨rfl, hb⟩ | rfl | ⟨ms, i, rfl, -⟩
    · exact .inr ⟨0, [], Nat.le_refl _, rfl, hb, .nil⟩
    · exact .inl ⟨_, [], rfl, (fun h => by cases h), h, .nil⟩
    · exact .inl ⟨_, [], rfl, (fun h => by cases h), h, .nil⟩
  | append_singleton as a ih =>
    intro tb h
    rw [mkAppN_snoc'] at h
    have hns : ¬ ShortSpine σ (.app (mkAppN (.const c us) as.toArray) a) := by
      rintro ⟨c', us', ar, hfn, har, -⟩
      rw [show (Expr.app (mkAppN (.const c us) as.toArray) a).getAppFn = .const c us from
        SrcDefeq.getAppFn_mkAppN_const c us as] at hfn
      cases hfn
      rw [hsa] at har; cases har
    have hnc : ∀ c' us' cv, (mkAppN (.const c us) as.toArray).getAppFn = .const c' us' →
        findDecl σ.decls c' ≠ some (.ctorInfo cv) := by
      intro c' us' cv hfn hcv
      rw [SrcDefeq.getAppFn_mkAppN_const] at hfn
      cases hfn
      rw [hc] at hcv; cases hcv
    rcases SimCases.app_inv hns hnc h with ⟨rfl, hb⟩ | ⟨tf, ta, rfl, hf, ha⟩
    · refine .inr ⟨as.length + 1, [], by simp, rfl, ?_, by simp⟩
      rw [List.take_of_length_le (by simp), mkAppN_snoc']
      exact hb
    rcases ih hf with ⟨hd, as'', rfl, hnb, hhd, hall⟩ | ⟨k, as'', hk, rfl, hpe, hall⟩
    · exact .inl ⟨hd, as'' ++ [ta], (SimCases.mkApps_snoc _ _ _).symm, hnb, hhd,
        List.rel_append hall (.cons ha .nil)⟩
    · refine .inr ⟨k, as'' ++ [ta], by simp; omega, (SimCases.mkApps_snoc _ _ _).symm, ?_, ?_⟩
      · rwa [List.take_append_of_le_length hk]
      · rw [List.drop_append_of_le_length hk]
        exact List.rel_append hall (.cons ha .nil)

/-- A typed spine of an erasable term, with no saturating head, is erasable. -/
theorem erasable_spine (hE : EnvWF E) {f : Expr}
    (hns : ∀ l : List Expr, ¬ SpecialHead B (mkAppN f l.toArray))
    (hf : ErasableS E B lps .nil [] f) :
    ∀ (l : List Expr) {t T : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil [] (mkAppN f l.toArray) t → E[.nil] ⊢ t : T →
      ErasableS E B lps .nil [] (mkAppN f l.toArray) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ _ _ _; exact hf
  | append_singleton l a ih =>
    intro t T he ht
    rw [mkAppN_snoc'] at he ⊢
    obtain ⟨f', a', hf', ha', rfl, ⟨F, hF⟩, -⟩ :=
      TrM.wf_app hE SrcDefeq.nil_ok (hns l) he ht
    obtain ⟨w, hw, W, hwW, hWA⟩ := ih hf' hF
    have hEf : IsErasable E .nil f' :=
      RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE hw hf' hwW hF) hWA
    exact ⟨_, he, IsErasable.app hE SrcDefeq.nil_ok hEf ht⟩

/-! ## λ□ -/

/-- `□` applied to evaluating arguments evaluates to `□`. -/
theorem eval_box_spine {lenv : GlobalDeclarations} :
    ∀ (l : List LBTerm), (∀ a ∈ l, ∃ r, LBEval defaultFlags lenv a r) →
      LBEval defaultFlags lenv (mkApps .box l) .box := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; exact .atom rfl
  | append_singleton l x ih =>
    intro h
    rw [SimCases.mkApps_snoc]
    obtain ⟨r, hr⟩ := h x (by simp)
    exact .box (ih fun a ha => h a (by simp [ha])) hr

/-- An erasure of a term headed by no constant, applied to erasures of arguments, erases the
application. -/
theorem erases_apps {σ : EvalEnv} {ws : List Expr} {avs : List LBTerm}
    (hall : List.Forall₂ (Erases E B lps σ .nil []) ws avs) :
    ∀ {f : Expr} {f' : LBTerm}, (∀ c us, f.getAppFn ≠ .const c us) →
      Erases E B lps σ .nil [] f f' →
      Erases E B lps σ .nil [] (mkAppN f ws.toArray) (mkApps f' avs) := by
  induction hall with
  | nil => intro _ _ _ h; exact h
  | @cons w a ws avs hw _ ih =>
    intro f f' hfn h
    rw [mkAppN_cons']
    exact ih (f := .app f w) (fun c us h' => hfn c us (by simpa [Expr.getAppFn] using h'))
      (.app (by rintro ⟨c, us, h', -⟩; exact hfn c us h') h hw)

/-- A term with leading λs is a λ. -/
theorem lam_of_lamArity {e : Expr} (h : 0 < lamArity e) : ∃ n A b bi, e = .lam n A b bi := by
  cases e with
  | lam n A b bi => exact ⟨n, A, b, bi, rfl⟩
  | _ => simp [lamArity] at h

/-! ## The unfolding -/

/-- The unfolding of the fixpoint of the block of a definition with a compiled pre-definition: given the bodies' erasures at the
constant's levels `us` (`BlockErases`) and a λ□ head that evaluates to the fixpoint, the head applied to erasures of the
arguments evaluates to an erasure of the value of the pre-definition applied to the arguments' values. `eval_fix` at the first
argument substitutes the fixpoints of the members for the fix variables (`BlockErases.unfold`), and the induction hypothesis of the
pre-definition's evaluation concludes. Reference: the `eval_fix` case of `erases_correct`
(`MR E/ErasureCorrectness.v:579`). -/
theorem unfold_sim {P : List ConstantInfo} {σ : EvalEnv} {lenv : GlobalDeclarations}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {d : DefinitionVal} {us : List Level} {pre v : Expr} {as vs : List Expr}
    {as'' : List LBTerm} {ms : List (FixMember ζ lps.length)} {i : Nat} {hd : LBTerm}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    (hat : σ.isAtom c = false) (hax : σ.axiomatized (.defnInfo d) = false)
    (hrp : σ.recPre? (.defnInfo d) = some pre) (hpos : 0 < lamArity pre)
    (hBk : BlockErases E B lps σ d.levelParams us c ms i)
    (hhd : LBEval defaultFlags lenv hd (.fix (fixDefs ms) i))
    (hdF : ErasesDeps E B σ lenv (.fix (fixDefs ms) i))
    (hne : as ≠ []) (hlen' : as.length = vs.length) (hlen'' : as.length = as''.length)
    (harg : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w → as''[i]? = some a' →
      ∃ z, Erases E B lps σ .nil [] w z ∧ LBEval defaultFlags lenv a' z)
    (hdas : ∀ a' ∈ as'', ErasesDeps E B σ lenv a')
    {t₃ T₃ : Metalean.Expr ζ lps.length 0}
    (ht₃ : TrM E B lps .nil [] (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) t₃)
    (hT₃ : E[.nil] ⊢ t₃ : T₃)
    (ihb : ErasesSim E B lps σ lenv (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) v) :
    ∃ vb, Erases E B lps σ .nil [] v vb ∧ LBEval defaultFlags lenv (mkApps hd as'') vb := by
  -- the body with the fixpoints of the block substituted for the fix variables
  obtain ⟨G, hsubst, hcu, hGd, -⟩ := hBk.start henv hE hsub hc hco hat hax hrp
  -- the arguments' values
  have hstep : ∀ i, i < as.length → ∃ z, ∀ a w a', as[i]? = some a → vs[i]? = some w →
      as''[i]? = some a' → Erases E B lps σ .nil [] w z ∧ LBEval defaultFlags lenv a' z := by
    intro i hi
    have ha : as[i]? = some as[i] := List.getElem?_eq_getElem hi
    have hw : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
    have ha' : as''[i]? = some as''[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨z, hz⟩ := harg i _ _ _ ha hw ha'
    refine ⟨z, fun a w a' h1 h2 h3 => ?_⟩
    rw [ha] at h1; rw [hw] at h2; rw [ha'] at h3
    cases h1; cases h2; cases h3
    exact hz
  obtain ⟨avs, havs, havsR⟩ := SimInd.choose_list hstep
  have hget : ∀ (i : Nat) z, avs[i]? = some z → ∃ w a', vs[i]? = some w ∧ as''[i]? = some a' ∧
      Erases E B lps σ .nil [] w z ∧ LBEval defaultFlags lenv a' z := by
    intro i z hz
    have hi : i < as.length := by rw [← havs]; exact (List.getElem?_eq_some_iff.mp hz).1
    exact ⟨vs[i], as''[i], List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega),
      havsR i z hz _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem (by omega))⟩
  have hvs : List.Forall₂ (Erases E B lps σ .nil []) vs avs :=
    CasesWhred.forall₂_of_getElem? (by omega) fun i w z hw hz => by
      obtain ⟨w', a', hw', -, he, -⟩ := hget i z hz
      rw [hw] at hw'; cases hw'; exact he
  have hev : List.Forall₂ (fun a' z => LBEval defaultFlags lenv a' z ∧ LBFixed z) as'' avs :=
    CasesWhred.forall₂_of_getElem? (by omega) fun i a' z ha' hz => by
      obtain ⟨-, a'', -, ha'', -, hev⟩ := hget i z hz
      rw [ha'] at ha''; cases ha''; exact ⟨hev, RecEval.LBEval.fixed hev⟩
  -- the erasure of the unfolded spine and its dependencies
  obtain ⟨nm, A, bd, bi, hlam⟩ := lam_of_lamArity hpos
  have hfn : ∀ c' us', (Pure.instLevels d.levelParams us pre).getAppFn ≠ .const c' us' := by
    intro c' us' h
    rw [hlam] at h
    cases h
  have herb := erases_apps hvs hfn hsubst
  have hdeps : ErasesDeps E B σ lenv (mkApps G avs) := by
    refine ErasesDeps.mkApps_iff.2 ⟨hGd hdF, fun z hz => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨-, a', -, ha', -, hev⟩ := hget i _ (List.getElem?_eq_getElem hi)
    exact ErasesDeps.eval (hdas a' (List.mem_of_getElem? ha')) hev
  obtain ⟨vb, hvb, hevb⟩ := ihb ht₃ ⟨T₃, hT₃⟩ herb hdeps
  refine ⟨vb, hvb, ?_⟩
  -- λ□: `eval_fix` at the first argument, then the arguments replaced by their values
  obtain ⟨av₁, rest, rfl⟩ : ∃ av₁ rest, avs = av₁ :: rest := by
    cases avs with
    | nil => cases as with
      | nil => exact absurd rfl hne
      | cons => simp at havs
    | cons av₁ rest => exact ⟨av₁, rest, rfl⟩
  obtain ⟨a₁, rest'', rfl, -⟩ : ∃ a₁ rest'', as'' = a₁ :: rest'' ∧ True := by
    cases as'' with
    | nil => cases hev
    | cons a₁ rest'' => exact ⟨a₁, rest'', rfl, trivial⟩
  obtain ⟨⟨hev₁, -⟩, -⟩ := List.forall₂_cons.1 hev
  have hfix : ∀ f', LBEval defaultFlags lenv (.app G av₁) f' →
      LBEval defaultFlags lenv (.app hd av₁) f' := fun f' h =>
    LBEval.fix (argsv := []) rfl hhd (RecEval.LBEval.self hev₁) hcu h
  have h1 := RecEval.eval_mkApps_head hfix rest vb hevb
  exact RecEval.eval_args_replace hev [] vb h1

end SimRecPre

open SimRecPre

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- The `deltaRec` case of `erases_correct`: a definition erased through its compiled
pre-definition, applied to as many arguments as the pre-definition has leading λs. The spine
erases to `□` after an erasable prefix (then the spine and its value are erasable), or to the
erasure of the constant applied to erasures of the arguments: the λ□ constant, whose declaration
is the fixpoint of `ErasesDecl`, instantiated at the constant's levels (`Erases.instL_gen`), or
the fixpoint itself (`Erases.constFix`); `SimRecPre.unfold_sim` unfolds it. The pre-definition's
application has a typed translation by the conversion premise. Reference: the `eval_fix` case of
`erases_correct` (`MR E/ErasureCorrectness.v:579`). -/
theorem erases_correct_deltaRec (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls) {c : Name} {ci : ConstantInfo}
    {us : List Level} {pre v : Expr} {as vs : List Expr}
    (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true)
    (hco : σ.casesOn? c = none) (hat : σ.isAtom c = false) (hax : σ.axiomatized ci = false)
    (hrp : σ.recPre? ci = some pre) (hpos : 0 < lamArity pre) (hlen : as.length = lamArity pre)
    (hlen' : as.length = vs.length)
    (hev : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ (SrcConv E B lps) a w)
    (hconv : SrcConv E B lps (mkAppN (.const c us) vs.toArray)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray))
    (hb : SrcEval σ (SrcConv E B lps)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v)
    (ih : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → ErasesSim E B lps σ lenv a w)
    (ihb : ErasesSim E B lps σ lenv (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v) :
    ErasesSim E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci <;> first | exact ⟨_, rfl⟩ | cases hdef
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub hc)
  have hns : ¬ SpecialHead B (.const c us) := fun ⟨_, _, _, hfn, hb', hs⟩ => by
    cases hfn; rw [hB] at hb'; cases hb'; cases hs
  have hsrc : SrcEval σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .deltaRec hc hdef hco hat hax hrp hpos hlen hlen' hev hconv hb
  have hne : as ≠ [] := fun h => by subst h; simp at hlen; omega
  obtain ⟨⟨th, hth⟩, hargs⟩ := spine_tr hE hns as he ht
  -- every erasure of an argument evaluates to an erasure of its value
  have harg : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w →
      Erases E B lps σ .nil [] a a' → ErasesDeps E B σ lenv a' →
      ∃ z, Erases E B lps σ .nil [] w z ∧ LBEval defaultFlags lenv a' z := by
    intro i a w a' ha hw hea hda
    obtain ⟨a₀, A, ha₀, hA⟩ := hargs i a ha
    exact ih i a w ha hw ha₀ ⟨A, hA⟩ hea hda
  rcases spine_inv hc hco hrp as her with ⟨hd, as'', rfl, hnb, hhd, hall⟩ |
    ⟨k, as'', hk, rfl, hpe, hall⟩
  · obtain ⟨hdh, hdas⟩ := ErasesDeps.mkApps_iff.1 hdeps
    -- the typed translation of the pre-definition's application
    have hS : List.Forall₂ (SrcDefeq.Sound E B lps) as vs :=
      CasesWhred.forall₂_of_getElem? hlen' fun i a w h1 h2 => by
        intro t T he ht
        exact SrcEval.defeq henv hE hsub he ht (hev i a w h1 h2)
    obtain ⟨t₂, ht₂, hd₂⟩ := SrcDefeq.apps_sound hE hS hns (fun he ht => ⟨_, he, ht⟩) he ht
    obtain ⟨t₃, ht₃, hd₃⟩ := hconv ht₂ hd₂.right
    have hlen'' : as.length = as''.length := hall.length_eq
    have harg' : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w → as''[i]? = some a' →
        ∃ z, Erases E B lps σ .nil [] w z ∧ LBEval defaultFlags lenv a' z :=
      fun i a w a' ha hw ha' => harg i a w a' ha hw (forall₂_getElem? hall i a a' ha ha')
        (hdas a' (List.mem_of_getElem? ha'))
    rcases head_inv hc hco hrp hhd with ⟨rfl, -⟩ | rfl | ⟨ms, i, rfl, hBk⟩
    · exact absurd rfl hnb
    · -- the λ□ constant: its declaration is the fixpoint, at the definition's level parameters
      generalize hk : toKername c = kn at hdh
      cases hdh with
      | @const c' ci' cb hfd₂ hl hdecl hbody =>
      cases hinj c c' (by rw [hc]; rfl) (by rw [hfd₂]; rfl) hk
      rw [hc] at hfd₂
      cases hfd₂
      simp only [ErasesDecl, ConstantInfo.value?] at hdecl
      rcases hdecl with ⟨hax', -⟩ | ⟨-, hrp', -⟩ |
        ⟨-, pre', ms, i, m, -, hcb, hFB, hi, hm, hb₀, hcl, hfv⟩
      · rw [hax] at hax'; cases hax'
      · rw [hrp] at hrp'; cases hrp'
      obtain ⟨ms', e, hBk⟩ := BlockErases.of_decl henv hE hsub hc hth hFB hi hm hb₀ hcl hfv
      have hcb := hcb.trans (congrArg (fun l => some (LBTerm.fix l i)) e.symm)
      exact unfold_sim henv hE hsub hc hco hat hax hrp hpos hBk (.delta hl hcb (.atom rfl)) (hbody _ hcb)
        hne hlen' hlen'' harg' hdas ht₃ hd₃.right ihb
    · exact unfold_sim henv hE hsub hc hco hat hax hrp hpos hBk (.atom rfl)
        hdh hne hlen' hlen'' harg' hdas ht₃ hd₃.right ihb
  · -- `□` after an erasable prefix: the spine is erasable, and so is its value
    have hwhole : ErasableS E B lps .nil [] (mkAppN (.const c us) as.toArray) := by
      have h := erasable_spine hE (f := mkAppN (.const c us) (as.take k).toArray)
        (fun l => by rw [mkAppN_mkAppN]; exact spine_not_special hns _) hpe (as.drop k)
        (t := t) (T := T) (by rw [mkAppN_mkAppN, List.take_append_drop]; exact he) ht
      rwa [mkAppN_mkAppN, List.take_append_drop] at h
    have hdas := (ErasesDeps.mkApps_iff.1 hdeps).2
    refine ⟨.box, .box (ErasableS.eval henv hE hsub he ht hsrc hwhole), eval_box_spine _ ?_⟩
    intro a' ha'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha'
    have hj' : j < (as.drop k).length := by rw [hall.length_eq]; exact hj
    have ha : as[k + j]? = some (as.drop k)[j] := by
      rw [← List.getElem?_drop]; exact List.getElem?_eq_getElem hj'
    have hkj : k + j < vs.length := by simp at hj'; omega
    have hw : vs[k + j]? = some vs[k + j] := List.getElem?_eq_getElem hkj
    obtain ⟨z, -, hz⟩ := harg (k + j) _ _ _ ha hw
      (forall₂_getElem? hall j _ _ (List.getElem?_eq_getElem hj') (List.getElem?_eq_getElem hj))
      (hdas _ ha')
    exact ⟨z, hz⟩

end

end EraseProof
