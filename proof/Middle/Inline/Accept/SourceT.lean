import Middle.Inline.Accept.Source

/-!
# The code of pass B is in scope: terms and programs

One lemma for each form of a term, with the statement for its parts as premises, then the induction `compileTerm_sc`, and **`scDs_passBOut`** for programs.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.LBEnv LcnfProof.PassB.N
open LcnfProof.PassB hiding pbVar pbVar_inj runM runM_freshVars runM_fixPrelude progOfDecls runM_bind_ok runM_pure_ok compileTerm compileAlts compileFix compileProgramM passBOut occD_of_mem liftEnv_length liftEnv_getElem?_of_mem
open LcnfProof
open LcnfProof.PassB.N.WfB
open LcnfProof.PassB.N.WfB.Typed (EnvAT EnvBT ParA envAT_lift mem_objs objs envAT_nil)
open PureVeir.Compiler (RTy rtyOf)
open PureVeir.Proof (ctorTag?)
open PureVeir.Proof.RcMain (tParams TEnv)
open PureVeir.Proof.RcMain.Gate (JAr bodyD allObj argTy)

namespace Middle.Inline.Accept

/-- A list of one element (the brackets clash with a notation of another library). -/
local notation "o1(" a ")" => List.cons a List.nil

variable {lenv : GlobalDeclarations}

/-- The statement for the term `t`. -/
def TermOK (lenv : GlobalDeclarations) (t : LBTerm) : Prop := ∀ Γ n, InvL lenv n (QL n (EnvAT Γ t)) (compileTerm Γ t)

theorem sv_lit {T : TEnv} {k : Nat} : scV false T .obj (.lit (.nat k)) = true := by simp [scV]

theorem env_mono {Γ : List FVarId} {t t' : LBTerm} (h : ∀ i, PassB.occ i t = true → PassB.occ i t' = true) : ∀ y, EnvAT Γ t y → EnvAT Γ t' y :=
  fun _ ⟨i, hi, h1, h2⟩ => ⟨i, h i hi, h1, h2⟩

/-- `TermOK` for a part of a term. -/
theorem TermOK.part {t t' : LBTerm} (h : TermOK lenv t) (ho : ∀ i, PassB.occ i t = true → PassB.occ i t' = true) (Γ : List FVarId) (n : Nat) :
    InvL lenv n (QL n (EnvAT Γ t')) (compileTerm Γ t) := InvL.monoA (h Γ n) (env_mono ho)

theorem ok_lambda {na : BinderName} {b : LBTerm} (ih : TermOK lenv b) : TermOK lenv (.lambda na b) := by
  intro Γ n
  simp only [compileTerm]
  split
  · exact InvL.bind (InvL.bindV _) fun n1 p _ hp => InvL.pure (hp _ fun T _ => sv_lit)
  · refine InvL.bind (InvL.lookupAll _ _) fun n1 us _ ⟨e1, hus⟩ => ?_
    refine InvL.bind (InvL.freshFun _) fun n2 f _ e2 => ?_
    refine InvL.bind (InvL.recordOrigin _ _) fun n3 _ _ e3 => ?_
    refine InvL.bind (InvL.freshVars _) fun n4 ps _ ⟨e4, hl, hps⟩ => ?_
    refine InvL.bind InvL.freshVar fun n5 x _ ⟨e5, hx⟩ => ?_
    refine InvL.bind (ih _ _) fun n6 q _ hq => InvL.bind (InvL.mat (m := n5) _ _) fun n7 r _ hr => ?_
    obtain ⟨cb, rv⟩ := r
    have hcb := hr _ hq
    have hd : scD false (PassB.mkDecl f (ps ++ [x]) (cb (.return rv))) = true := by
      refine scD_of_ctx (n0 := n5) (n1 := n7) (fun y hy => ?_) (hcb.mono fun y hy => envAT_lift hl hy)
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨k, h1, -, h2⟩ := hps.mem hy
        exact ⟨k, by omega, h2⟩
      · exact ⟨n4, by omega, (List.mem_singleton.1 hy).trans hx⟩
    refine InvL.bind (InvL.emitDecl hd) fun n8 _ _ e8 => ?_
    refine InvL.bind (InvL.bindV _) fun n9 p _ hp => InvL.pure ?_
    refine CtxL.wid (hp _ fun T hT => sv_pap fun y hy => hT (y, .obj) ?_) (by omega) (Nat.le_refl _)
    obtain ⟨i, hi, hiy⟩ := hus y hy
    refine ⟨i, ?_, hiy, rfl⟩
    simp only [freeAbove, List.mem_filter, List.mem_range] at hi
    simpa [PassB.occ] using hi.2

theorem ok_letIn {na : BinderName} {b0 b1 : LBTerm} (ih0 : TermOK lenv b0) (ih1 : TermOK lenv b1) : TermOK lenv (.letIn na b0 b1) := by
  intro Γ n
  simp only [compileTerm]
  refine InvL.bind (ih0.part (t' := .letIn na b0 b1) (fun i hi => by simp [PassB.occ, hi]) Γ n) fun n1 q _ hq => ?_
  refine InvL.bind (InvL.mat (m := n) _ _) fun n2 r _ hr => ?_
  obtain ⟨cx, x⟩ := r
  refine InvL.bind (ih1 (x :: Γ) n2) fun n3 p _ hp => InvL.pure ?_
  obtain ⟨c1, a1⟩ := p
  refine (CtxL.comp (hr _ hq) (CtxL.mono hp fun y ⟨i, hi, h, ht⟩ => ?_) : CtxL n n3 _ (cx ∘ c1) _)
  cases i with
  | zero =>
    rw [List.getElem?_cons_zero, Option.some.injEq] at h
    obtain ⟨a, τ⟩ := y
    dsimp only at h ht
    subst h ht
    exact .inr List.mem_cons_self
  | succ j =>
    rw [List.getElem?_cons_succ] at h
    exact .inl ⟨j, by simp [PassB.occ, hi], h, ht⟩

theorem ok_const (kn : Kername) : TermOK lenv (.const kn) := by
  intro Γ n
  simp only [compileTerm]
  refine InvL.bind InvL.read fun n1 l _ ⟨e1, _⟩ => ?_
  subst e1
  split
  · refine InvL.bind InvL.read fun n2 l' _ ⟨e2, _⟩ => ?_
    subst e2
    exact InvL.bind (InvL.bindV _) fun _ p _ hp => InvL.pure (hp _ fun T _ => sv_fap (xs := []) (by simp))
  · split
    · exact InvL.bind (InvL.bindV _) fun _ p _ hp => InvL.pure (hp _ fun T _ => sv_pap (xs := []) (by simp))
    · exact InvL.throw' _
  · exact InvL.throw' _

theorem ok_proj {p : ProjectionInfo} {d : LBTerm} (ih : TermOK lenv d) : TermOK lenv (.proj p d) := by
  intro Γ n
  simp only [compileTerm]
  refine InvL.bind (ih.part (t' := .proj p d) (fun i hi => by simp [PassB.occ, hi]) Γ n) fun n1 q _ hq => ?_
  refine InvL.bind (InvL.mat (m := n) _ _) fun n2 r _ hr => ?_
  obtain ⟨cd, x⟩ := r
  have hcd := hr _ hq
  refine InvL.bind InvL.read fun n3 l _ ⟨e3, _⟩ => ?_
  subst e3
  split
  · exact InvL.bind InvL.boxV fun n4 u _ hu => InvL.pure (show CtxL n n4 _ (cd ∘ u.1) o1((u.2, .obj)) from CtxL.comp hcd (hu _))
  · exact InvL.bind (InvL.bindV _) fun n4 u _ hu => InvL.pure
      (show CtxL n n4 _ (cd ∘ u.1) o1((u.2, .obj)) from CtxL.comp hcd (hu _ fun T hT => sv_proj (hT (x, .obj) (.inr List.mem_cons_self))))
  · exact InvL.throw' _

/-! ## `match` -/

/-- The statement for the branches `brs`, whose first constructor is `c`: the tags count up from `c`, and the alternatives are in scope where the variables of the branches
and the scrutinee are and `j` is a label of one argument. -/
def AltsOK (Γ : List FVarId) (x j : FVarId) (c n0 : Nat) (brs : List (List BinderName × LBTerm)) (alts : List (Alt .impure)) : Prop :=
  (∀ o ∈ alts.map ctorTag?, ∃ k, c ≤ k ∧ o = some k) ∧ (alts.map ctorTag?).Nodup ∧
    ∀ (A : FVarId × RTy → Prop) T J, (∀ y, EnvBT Γ brs y → A y) → A (x, .obj) → Has A T → Bd n0 T J → J j = some 1 → ∀ a ∈ alts, scC false T J a.getCode = true

/-- The statement for the branches. -/
def BrsOK (lenv : GlobalDeclarations) (brs : List (List BinderName × LBTerm)) : Prop :=
  ∀ Γ ind pars x j c n, InvL lenv n (fun _ alts => AltsOK Γ x j c n brs alts) (compileAlts Γ ind pars x j c brs)

theorem ok_brs_nil : BrsOK lenv List.nil := by
  intro Γ ind pars x j c n
  simp only [compileAlts]
  exact InvL.pure ⟨fun _ h => (by cases h), List.nodup_nil, fun _ _ _ _ _ _ _ _ a ha => (by cases ha)⟩

theorem ok_brs_cons {ns : List BinderName} {t : LBTerm} {brs : List (List BinderName × LBTerm)} (ih : TermOK lenv t) (ihs : BrsOK lenv brs) :
    BrsOK lenv ((ns, t) :: brs) := by
  intro Γ ind pars x j c n
  simp only [compileAlts]
  refine InvL.bind (InvL.freshVars _) fun n1 ys h1 ⟨e1, hys, hf⟩ => ?_
  refine InvL.bind (ih (ys.reverse ++ Γ) n1) fun n2 q h2 hq => ?_
  refine InvL.bind (InvL.mat (m := n1) _ _) fun n3 r h3 hr => ?_
  obtain ⟨ct, rv⟩ := r
  refine InvL.bind (ihs Γ ind pars x j (c + 1) n3) fun n4 rest h4 ⟨ht, hn, hrest⟩ => InvL.pure ⟨?_, ?_, ?_⟩
  · intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨c, Nat.le_refl _, rfl⟩
    · obtain ⟨k, hk, e⟩ := ht o ho
      exact ⟨k, by omega, e⟩
  · refine List.nodup_cons.2 ⟨fun ho => ?_, hn⟩
    obtain ⟨k, hk, e⟩ := ht _ ho
    have e : some c = some k := e
    cases e; omega
  · intro A T J hA hx hT hb hj a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · have hct : CtxL n1 n3 (fun y => A y ∨ y ∈ objs ys) ct o1((rv, .obj)) :=
        (hr _ hq).mono fun y ⟨i, hi, h, ht⟩ => by
          by_cases hil : i < ys.reverse.length
          · rw [List.getElem?_append_left hil] at h
            exact .inr (mem_objs.mpr ⟨List.mem_reverse.mp (List.mem_of_getElem? h), ht⟩)
          · rw [List.getElem?_append_right (by omega)] at h
            refine .inl (hA _ ⟨i - ys.reverse.length, ?_, h, ht⟩)
            simp only [PassB.occB, Bool.or_eq_true]
            refine .inl ?_
            rw [List.length_reverse, hys] at hil ⊢
            rw [show i - ns.length + ns.length = i by omega]
            exact hi
      have hzip : ((List.range ns.length).zip ys).map Prod.snd = ys := List.map_snd_zip (by simp [hys])
      have hlen : ((List.range ns.length).zip ys).length = ns.length := by simp [hys]
      have hpj := CtxL.projs (A := A) pars hx ((List.range ns.length).zip ys) n (by rw [hzip]; exact hf)
      rw [hzip, hlen, ← e1] at hpj
      refine CtxL.comp hpj hct T J hT hb (Code.jmp j #[Arg.fvar rv]) fun T' J' he hL _ => ?_
      rw [scC, Bool.and_eq_true]
      exact ⟨decide_eq_true (he.lb _ _ id hj), allObj_args (xs := [rv]) (by simpa using hL (rv, .obj) List.mem_cons_self)⟩
    · exact hrest A T J (fun y ⟨i, hi, h, ht⟩ => hA y ⟨i, by simp [PassB.occB, hi], h, ht⟩) hx hT (hb.mono (by omega)) hj a ha

theorem ok_case {ip : InductiveId × Nat} {d : LBTerm} {brs : List (List BinderName × LBTerm)} (ih : TermOK lenv d) (ihs : BrsOK lenv brs)
    (ih1 : ∀ ns f, brs = o1((ns, f)) → TermOK lenv f) : TermOK lenv (.case ip d brs) := by
  intro Γ n
  obtain ⟨ind, pars⟩ := ip
  simp only [compileTerm]
  refine InvL.bind (ih.part (t' := .case (ind, pars) d brs) (fun i hi => by simp [PassB.occ, hi]) Γ n) fun n1 q h1 hq => ?_
  refine InvL.bind (InvL.mat (m := n) _ _) fun n2 r h2 hr => ?_
  obtain ⟨cd, x⟩ := r
  have hcd := hr _ hq
  refine InvL.bind InvL.read fun n3 l _ ⟨e3, _⟩ => ?_
  subst e3
  split
  · split
    · exact InvL.throw' _
    · split
      · rename_i ns f
        refine InvL.bind (InvL.boxes _ _) fun n4 p h4 ⟨hl, hp⟩ => ?_
        obtain ⟨cb, ys⟩ := p
        dsimp only at hl
        refine InvL.bind (ih1 ns f rfl _ _) fun n5 q' h5 hq' => InvL.pure ?_
        obtain ⟨cf, a⟩ := q'
        refine (CtxL.comp hcd (CtxL.comp (hp _) (CtxL.mono hq' fun y ⟨i, hi, h, ht⟩ => ?_)) : CtxL n n5 _ (cd ∘ cb ∘ cf) _)
        by_cases hil : i < ys.length
        · rw [List.getElem?_append_left hil] at h
          exact .inr (mem_objs.mpr ⟨List.mem_of_getElem? h, ht⟩)
        · rw [List.getElem?_append_right (by omega)] at h
          refine .inl (.inl ⟨i - ys.length, ?_, h, ht⟩)
          simp only [PassB.occ, PassB.occB, Bool.or_eq_true]
          refine .inr (.inl ?_)
          rw [show i - ys.length + ns.length = i by omega]
          exact hi
      · exact InvL.pure (show CtxL n _ _ (cd ∘ fun _ => Code.unreach tobjTy) o1((deadVar, .obj)) from CtxL.comp hcd (CtxL.unreach (Nat.le_refl _)))
  · split
    · exact InvL.throw' _
    · refine InvL.bind InvL.freshVar fun n4 j _ ⟨e4, hj⟩ => InvL.bind InvL.freshVar fun n5 rv _ ⟨e5, hrv⟩ => ?_
      refine InvL.bind (ihs Γ ind pars x j 0 n5) fun n6 alts h6 ⟨_, hn, halts⟩ => InvL.pure ?_
      subst hj hrv
      refine (CtxL.comp hcd (CtxL.caseJp (nb := n5) (tn := `passB) (τ := .obj) (by omega) (by omega) (by omega) (by omega) (.inr List.mem_cons_self) (by rw [scX]; decide) hn
        fun T J hT hb hj => halts _ T J (fun y ⟨i, hi, h, ht⟩ => .inl ⟨i, by simp [PassB.occ, hi], h, ht⟩) (.inr List.mem_cons_self) hT hb hj) : CtxL n n6 _ (cd ∘ _) _)
  · exact InvL.throw' _

/-! ## `fix` -/

/-- A variable that the body of a definition reads is a parameter or a function of the block. -/
theorem env_fix {n : Nat} {fvs : List Nat} {k : Nat} {b : LBTerm} (h0 : ∀ j, j < n → PassB.occ (k + j) b = true → j ∈ fvs) {qs ys : List FVarId}
    (hql : qs.length = fvs.length) (hyl : ys.length = k) {m : Nat} {y : FVarId} (ho : PassB.occ m b = true) (h : (ys ++ liftEnv n fvs qs)[m]? = some y) : y ∈ qs ∨ y ∈ ys := by
  by_cases hm : m < ys.length
  · rw [List.getElem?_append_left hm] at h
    exact .inr (List.mem_of_getElem? h)
  · rw [List.getElem?_append_right (by omega)] at h
    have hjn : m - ys.length < n := by
      have := (List.getElem?_eq_some_iff.mp h).1
      rwa [liftEnv_length] at this
    have hmem : m - ys.length ∈ fvs := h0 _ hjn (by rw [← hyl, show ys.length + (m - ys.length) = m by omega]; exact ho)
    obtain ⟨_, -, z, hz, hz'⟩ := liftEnv_getElem?_of_mem hjn hmem hql
    rw [hz'] at h
    cases h
    exact .inl (List.mem_of_getElem? hz)

/-- The statement for the definitions of a block. -/
def DefsOK (lenv : GlobalDeclarations) (defs : List (@FixDef LBTerm)) : Prop :=
  ∀ n fvs (fs : List Name) i, (∀ d ∈ defs, ∀ j, j < n → PassB.occ (fs.length + j) d.body = true → j ∈ fvs) → ∀ n0, InvL lenv n0 (fun _ _ => True) (compileFix n fvs fs i defs)

theorem ok_defs_nil : DefsOK lenv List.nil := by
  intro n fvs fs i _ n0
  simp only [compileFix]
  exact InvL.pure trivial

/-- A definition whose body is a function. -/
theorem fix_lam {n : Nat} {fvs : List Nat} {fs : List Name} {f : Name} {nb : BinderName} {b : LBTerm} (h0 : ∀ j, j < n → PassB.occ (fs.length + j) (.lambda nb b) = true → j ∈ fvs)
    (ih : TermOK lenv b) {rest : M Unit} (hr : ∀ n0, InvL lenv n0 (fun _ _ => True) rest) (n0 : Nat) : InvL lenv n0 (fun _ _ => True) (do
      let (qs, x, cv, Γ') ← PassB.fixPrelude n fvs fs
      let (cb, r) ← PassB.mat (← compileTerm (x :: Γ') b)
      PassB.emitDecl (PassB.mkDecl f (qs ++ [x]) (cv (cb (.return r))))
      rest) := by
  refine InvL.bind (InvL.fixPrelude' n fvs fs) fun n1 p _ ⟨⟨hql, ys, m, hΓ, hps, hcv⟩, ys', hΓ', hyl⟩ => ?_
  obtain ⟨qs, x, cv, Γ'⟩ := p
  dsimp only at hql hΓ hps hcv hΓ' hyl ⊢
  have hys : ys = ys' := List.append_cancel_right (hΓ.symm.trans hΓ')
  subst hys
  refine InvL.bind (ih (x :: Γ') n1) fun n2 q _ hq => InvL.bind (InvL.mat (m := n1) _ _) fun n3 r _ hr' => ?_
  obtain ⟨cb, rv⟩ := r
  have hcb : CtxL n1 n3 (fun y => ParA (qs ++ [x]) y ∨ y ∈ objs ys) cb o1((rv, .obj)) :=
    (hr' _ hq).mono fun y ⟨m, hm, h, ht⟩ => by
      cases m with
      | zero =>
        rw [List.getElem?_cons_zero, Option.some.injEq] at h
        exact .inl ⟨by simp [← h], ht⟩
      | succ m =>
        rw [List.getElem?_cons_succ, hΓ] at h
        rcases env_fix h0 hql hyl (m := m) (by simpa [PassB.occ] using hm) h with h | h
        · exact .inl ⟨List.mem_append_left _ h, ht⟩
        · exact .inr (mem_objs.mpr ⟨h, ht⟩)
  have hc : CtxL m n3 (ParA (qs ++ [x])) (cv ∘ cb) o1((rv, .obj)) := CtxL.comp (hcv _ fun q hq => ⟨List.mem_append_left _ hq, rfl⟩) hcb
  exact InvL.bind (InvL.emitDecl (scD_of_ctx hps hc)) fun _ _ _ _ => hr _

/-- A definition whose body is not a function: the body is applied to the parameter. -/
theorem fix_app {n : Nat} {fvs : List Nat} {fs : List Name} {f : Name} {b : LBTerm} (h0 : ∀ j, j < n → PassB.occ (fs.length + j) b = true → j ∈ fvs)
    (ih : TermOK lenv b) {rest : M Unit} (hr : ∀ n0, InvL lenv n0 (fun _ _ => True) rest) (n0 : Nat) : InvL lenv n0 (fun _ _ => True) (do
      let (qs, x, cv, Γ') ← PassB.fixPrelude n fvs fs
      let (cb, v) ← PassB.mat (← compileTerm Γ' b)
      let (ca, r) ← PassB.bindV (.fvar v (args [x]))
      PassB.emitDecl (PassB.mkDecl f (qs ++ [x]) (cv (cb (ca (.return r)))))
      rest) := by
  refine InvL.bind (InvL.fixPrelude' n fvs fs) fun n1 p _ ⟨⟨hql, ys, m, hΓ, hps, hcv⟩, ys', hΓ', hyl⟩ => ?_
  obtain ⟨qs, x, cv, Γ'⟩ := p
  dsimp only at hql hΓ hps hcv hΓ' hyl ⊢
  have hys : ys = ys' := List.append_cancel_right (hΓ.symm.trans hΓ')
  subst hys
  refine InvL.bind (ih Γ' n1) fun n2 q _ hq => InvL.bind (InvL.mat (m := n1) _ _) fun n3 r _ hr' => ?_
  obtain ⟨cb, v⟩ := r
  have hcb : CtxL n1 n3 (fun y => ParA (qs ++ [x]) y ∨ y ∈ objs ys) cb o1((v, .obj)) :=
    (hr' _ hq).mono fun y ⟨m, hm, h, ht⟩ => by
      rw [hΓ] at h
      rcases env_fix h0 hql hyl hm h with h | h
      · exact .inl ⟨List.mem_append_left _ h, ht⟩
      · exact .inr (mem_objs.mpr ⟨h, ht⟩)
  refine InvL.bind (InvL.bindV _) fun n4 u _ hu => ?_
  obtain ⟨ca, rv⟩ := u
  have hca := hu (fun y => (ParA (qs ++ [x]) y ∨ y ∈ objs ys) ∨ y ∈ o1((v, RTy.obj)))
    fun T hT => sv_app (hT (v, .obj) (.inr List.mem_cons_self)) (hT (x, .obj) (.inl (.inl ⟨by simp, rfl⟩)))
  have hc : CtxL m n4 (ParA (qs ++ [x])) (cv ∘ cb ∘ ca) o1((rv, .obj)) :=
    CtxL.comp (hcv _ fun q hq => ⟨List.mem_append_left _ hq, rfl⟩) (CtxL.comp hcb hca)
  exact InvL.bind (InvL.emitDecl (scD_of_ctx hps hc)) fun _ _ _ _ => hr _

theorem ok_defs_cons {d : @FixDef LBTerm} {ds : List (@FixDef LBTerm)} (ih : TermOK lenv d.body) (ihl : ∀ na b, d.body = .lambda na b → TermOK lenv b)
    (ihs : DefsOK lenv ds) : DefsOK lenv (d :: ds) := by
  intro n fvs fs i hfv n0
  have hr := ihs n fvs fs (i + 1) fun d hd => hfv d (List.mem_cons_of_mem _ hd)
  have h0 := hfv _ List.mem_cons_self
  obtain ⟨na, b, ra⟩ := d
  dsimp only at h0 ih ihl
  cases b with
  | lambda nb bb => simp only [compileFix]; exact fix_lam h0 (ihl _ _ rfl) hr n0
  | box => simp only [compileFix]; exact fix_app h0 ih hr n0
  | bvar => simp only [compileFix]; exact fix_app h0 ih hr n0
  | fvar => simp only [compileFix]; exact fix_app h0 ih hr n0
  | letIn => simp only [compileFix]; exact fix_app h0 ih hr n0
  | app => simp only [compileFix]; exact fix_app h0 ih hr n0
  | const => simp only [compileFix]; exact fix_app h0 ih hr n0
  | construct => simp only [compileFix]; exact fix_app h0 ih hr n0
  | case => simp only [compileFix]; exact fix_app h0 ih hr n0
  | proj => simp only [compileFix]; exact fix_app h0 ih hr n0
  | fix => simp only [compileFix]; exact fix_app h0 ih hr n0
  | prim => simp only [compileFix]; exact fix_app h0 ih hr n0

theorem ok_fix {defs : List (@FixDef LBTerm)} {idx : Nat} (ihs : DefsOK lenv defs) : TermOK lenv (.fix defs idx) := by
  intro Γ n
  simp only [compileTerm]
  refine InvL.bind (InvL.lookupAll _ _) fun n1 us h1 ⟨_, hus⟩ => ?_
  refine InvL.bind (InvL.mapM_same (fun _ _ => InvL.freshFun _) _ _) fun n2 fs h2 ⟨_, hfs⟩ => ?_
  refine InvL.bind (InvL.forIn (I := fun _ _ => True) (fun _ _ _ _ => InvL.bind (InvL.recordOrigin _ _) fun _ _ _ _ => InvL.pure trivial) _ _ _ trivial) fun n3 _ h3 _ => ?_
  refine InvL.bind (ihs Γ.length (freeAboveD Γ.length defs.length defs) fs 0 (fun d hd j hj ho => ?_) _) fun n4 _ h4 _ => ?_
  · simp only [freeAboveD, List.mem_filter, List.mem_range]
    refine ⟨hj, ?_⟩
    rw [hfs, Nat.add_comm] at ho
    exact occD_of_mem hd ho
  split
  · refine InvL.bind (InvL.bindV _) fun n5 p _ hp => InvL.pure ?_
    refine CtxL.wid (hp _ fun T hT => sv_pap fun y hy => hT (y, .obj) ?_) (by omega) (Nat.le_refl _)
    obtain ⟨i, hi, hiy⟩ := hus y hy
    refine ⟨i, ?_, hiy, rfl⟩
    simp only [freeAboveD, List.mem_filter, List.mem_range] at hi
    simpa [PassB.occ] using hi.2
  · exact InvL.throw' _

/-! ## The induction -/

/-- The statement for the arguments of a spine. -/
def ArgsOK (lenv : GlobalDeclarations) (t : LBTerm) : Prop := ∀ Γ n, InvL lenv n (fun n1 p => CtxL n n1 (EnvAT Γ t) p.1 (objs p.2)) (compileArgs Γ t)

theorem ok_args_nil {t : LBTerm} (h : ∀ f a, t ≠ .app f a) : ArgsOK lenv t := by
  intro Γ n
  rw [compileArgs_nil Γ h]
  exact InvL.pure (CtxL.id_of (fun _ h => by cases h) (Nat.le_refl _))

theorem ok_args_app {f a : LBTerm} (ihf : ArgsOK lenv f) (iha : TermOK lenv a) : ArgsOK lenv (.app f a) := by
  intro Γ n
  rw [compileArgs_app]
  exact InvL.argSnoc (fun n => InvL.mono (ihf Γ n) fun _ p _ hp => CtxL.mono hp (env_mono fun i hi => by simp [PassB.occ, hi]))
    (fun n => iha.part (fun i hi => by simp [PassB.occ, hi]) Γ n) n

theorem ok_app {f a : LBTerm} (ihs : ArgsOK lenv f) (ihf : TermOK lenv f) (iha : TermOK lenv a) : TermOK lenv (.app f a) := by
  intro Γ n
  rw [compileTerm_app]
  exact InvL.appNat f (fun n => InvL.mono (ihs Γ n) fun _ p _ hp => CtxL.mono hp (env_mono fun i hi => by simp [PassB.occ, hi]))
    (fun n => iha.part (fun i hi => by simp [PassB.occ, hi]) Γ n) (fun n => ihf.part (fun i hi => by simp [PassB.occ, hi]) Γ n) n

theorem ok_box : TermOK lenv .box := fun Γ n => by
  simp only [compileTerm]
  exact InvL.bind InvL.boxV fun _ p _ hp => InvL.pure (hp _)

theorem ok_bvar (i : Nat) : TermOK lenv (.bvar i) := fun Γ n => by
  simp only [compileTerm]
  split
  · rename_i x hx
    refine InvL.pure (CtxL.id_of (L := o1((x, .obj))) (fun y hy => ?_) (Nat.le_refl _))
    have hy : y = (x, .obj) := List.mem_singleton.1 hy
    subst hy
    exact ⟨i, by simp [PassB.occ], hx, rfl⟩
  · exact InvL.throw' _

theorem ok_prim (p : PrimVal) : TermOK lenv (.prim p) := fun Γ n => by
  obtain ⟨⟨⟩, b⟩ := p
  simp only [compileTerm]
  exact InvL.bind (InvL.bindV _) fun _ p _ hp => InvL.pure (hp _ fun T _ => sv_lit)

theorem ok_construct (ind : InductiveId) (c : Nat) : ∀ l, TermOK lenv (.construct ind c l)
  | .nil => fun Γ n => by
    simp only [compileTerm]
    refine InvL.bind (InvL.ctorArity _ _) fun n1 _ h1 _ => InvL.pure ?_
    exact CtxL.id_of (L := objs (atomVars (.pctor ind c _ List.nil))) (fun y hy => by simp [atomVars] at hy) h1
  | .cons _ _ => fun Γ n => by simp only [compileTerm]; exact InvL.throw' _

mutual
/-- **A compiled term is in scope.** -/
theorem compileTerm_sc : ∀ t : LBTerm, TermOK lenv t
  | .box => ok_box
  | .bvar i => ok_bvar i
  | .fvar _ => fun Γ n => by simp only [compileTerm]; exact InvL.throw' _
  | .prim p => ok_prim p
  | .lambda _ b => ok_lambda (compileTerm_sc b)
  | .letIn _ b0 b1 => ok_letIn (compileTerm_sc b0) (compileTerm_sc b1)
  | .app f a => ok_app (compileArgs_sc f) (compileTerm_sc f) (compileTerm_sc a)
  | .const kn => ok_const kn
  | .construct ind c l => ok_construct ind c l
  | .proj _ d => ok_proj (compileTerm_sc d)
  | .case _ d brs => ok_case (compileTerm_sc d) (compileAlts_sc brs) fun ns f e => compileTerm_sc f
  | .fix defs _ => ok_fix (compileFix_sc defs)
termination_by t => sizeOf t
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega) | (subst_vars; simp_wf; done) | (subst_vars; simp_wf; omega)

theorem compileArgs_sc : ∀ t : LBTerm, ArgsOK lenv t
  | .app f a => ok_args_app (compileArgs_sc f) (compileTerm_sc a)
  | .box | .bvar _ | .fvar _ | .prim _ | .lambda _ _ | .letIn _ _ _ | .const _ | .construct _ _ _ | .case _ _ _ | .proj _ _ | .fix _ _ => ok_args_nil (by simp)
termination_by t => sizeOf t

theorem compileAlts_sc : ∀ brs : List (List BinderName × LBTerm), BrsOK lenv brs
  | .nil => ok_brs_nil
  | .cons (_, t) brs => ok_brs_cons (compileTerm_sc t) (compileAlts_sc brs)
termination_by brs => sizeOf brs

theorem compileFix_sc : ∀ defs : List (@FixDef LBTerm), DefsOK lenv defs
  | .nil => ok_defs_nil
  | .cons ⟨_, b, _⟩ ds => ok_defs_cons (compileTerm_sc b) (fun na bb e => compileTerm_sc bb) (compileFix_sc ds)
termination_by defs => sizeOf defs
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega) | (dsimp only at *; subst_vars; simp_wf; done) | (dsimp only at *; subst_vars; simp_wf; omega)
end

/-! ## Programs -/

theorem InvL.boxDecl {n0 : Nat} : InvL lenv n0 (fun _ d => scD false d = true) PassB.boxDecl := by
  unfold PassB.boxDecl
  refine InvL.bind InvL.freshVar fun n1 x _ ⟨e, hx⟩ => InvL.bind (InvL.bindV _) fun n2 u _ hu => ?_
  obtain ⟨c, y⟩ := u
  refine InvL.pure (scD_of_ctx (n0 := n1) (fun y hy => ⟨n0, by omega, (List.mem_singleton.1 hy).trans hx⟩) (hu _ fun T _ => sv_pap (xs := []) (by simp)))

theorem InvL.wrapDecl {n0 : Nat} (ind : InductiveId) (c : Nat) : InvL lenv n0 (fun _ d => scD false d = true) (PassB.wrapDecl ind c) := by
  unfold PassB.wrapDecl
  refine InvL.bind (InvL.ctorArity _ _) fun n1 ar _ _ => ?_
  refine InvL.bind (InvL.freshVars _) fun n2 ps _ ⟨e, hl, hps⟩ => ?_
  refine InvL.bind (InvL.bindV _) fun n3 u _ hu => ?_
  obtain ⟨cc, y⟩ := u
  refine InvL.bind InvL.read fun n4 l _ _ => InvL.pure ?_
  refine scD_of_ctx (n0 := n2) (fun y hy => ?_) (hu (ParA ps) fun T hT => sv_ctor (fun z hz => hT (z, .obj) ⟨hz, rfl⟩) (by simpa using hl))
  obtain ⟨k, h1, -, h2⟩ := hps.mem hy
  exact ⟨k, by omega, h2⟩

/-- The body of a constant, or of the main function. -/
theorem scD_body {f : Name} {t : LBTerm} {n0 n1 : Nat} {c : Ctx} {x : FVarId} (h : CtxL n0 n1 (EnvAT List.nil t) c o1((x, .obj))) :
    scD false (PassB.mkDecl f List.nil (c (.return x))) = true :=
  scD_of_ctx (n0 := n0) (n1 := n1) (fun _ h => by cases h) (h.mono fun y hy => absurd hy (envAT_nil t y))

theorem compileProgramM_sc (t : LBTerm) (n0 : Nat) : InvL lenv n0 (fun _ _ => True) (compileProgramM t) := by
  unfold compileProgramM
  refine InvL.bind InvL.read fun n1 l _ ⟨_, hl⟩ => ?_
  subst l
  refine InvL.bind (InvL.forIn (I := fun _ _ => True) (fun n kn _ _ => ?_) _ _ _ trivial) fun n2 _ _ _ => ?_
  · split
    · rename_i b _
      refine InvL.bind (compileTerm_sc b List.nil n) fun n3 q _ hq => InvL.bind (InvL.mat (m := n) _ _) fun n4 r _ hr => ?_
      obtain ⟨c, x⟩ := r
      exact InvL.bind (InvL.emitDecl (scD_body (hr _ hq))) fun _ _ _ _ => InvL.pure trivial
    · split
      · exact InvL.bind (InvL.throw' (Q := fun _ _ => True) _) fun _ _ _ _ => InvL.pure trivial
      · exact InvL.pure trivial
    · exact InvL.throw' _
  · refine InvL.bind (compileTerm_sc t List.nil n2) fun n3 q _ hq => InvL.bind (InvL.mat (m := n2) _ _) fun n4 r _ hr => ?_
    obtain ⟨c, x⟩ := r
    refine InvL.bind (InvL.emitDecl (scD_body (hr _ hq))) fun _ _ _ _ => ?_
    refine InvL.bind InvL.boxDecl fun _ d _ hd => InvL.bind (InvL.emitDecl hd) fun _ _ _ _ => ?_
    refine InvL.bind (InvL.forIn (I := fun _ _ => True) (fun _ p _ _ => ?_) _ _ _ trivial) fun _ _ _ _ => InvL.pure trivial
    obtain ⟨kn, d⟩ := p
    dsimp only
    split
    · refine InvL.bind (InvL.forIn (I := fun _ _ => True) (fun _ q _ _ => ?_) _ _ _ trivial) fun _ _ _ _ => InvL.pure trivial
      obtain ⟨oib, j⟩ := q
      dsimp only
      refine InvL.bind (InvL.forIn (I := fun _ _ => True) (fun _ c _ _ => ?_) _ _ _ trivial) fun _ _ _ _ => InvL.pure trivial
      refine InvL.bind (InvL.ctorArity _ _) fun _ _ _ _ => ?_
      split
      · exact InvL.bind (InvL.wrapDecl _ _) fun _ d _ hd => InvL.bind (InvL.emitDecl hd) fun _ _ _ _ => InvL.pure trivial
      · exact InvL.pure trivial
    · exact InvL.pure trivial

/-- **The code of pass B is in scope.** -/
theorem scDs_passBOut {t : LBTerm} {out : PassBOut} (h : PassB.N.passBOut lenv t = .ok out) : scDs false out.decls := by
  obtain ⟨s, h1, rfl⟩ := PassB.N.passBOut_inv h
  have h2 := (compileProgramM_sc (lenv := lenv) t 0).run {} () s rfl h1 fun d hd => by simp at hd
  exact h2.2.1

end Middle.Inline.Accept
