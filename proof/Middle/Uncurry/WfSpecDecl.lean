import Middle.Uncurry.WfSpecFrag

/-!
# The specialized declarations of P3 in the code generator's fragment

The specialized global `specName g₂` of a table entry `(g₂, i, h)` has the parameters of `g₂` and
the body `let p_i := pap h []; b`, where `b` is the body of `g₂`. The source checks `b` with the
self-loop name `g₂` when `b` has a self tail call (`declB`); in the specialized global those
calls of `g₂` are ordinary calls, and the self-loop name is `specName g₂`. Two lemmas about
the check `chkB` change the self-loop name:

* `chk_loop_call`: from the loop check (`sl = some (g, tys)`) to the call check (`sl = none`),
  when `g` has the signature `(tys, rt)` and every call of `g` binds a variable of the result
  representation `rt` (`loopOKC`, a decidable condition: the loop check reads only the
  arguments of a self tail call, the call check also its binder);
* `chk_call_fresh`: from the call check to the loop check with a name that has no signature
  (no call of it passes the call check, so the self-loop branch is never taken).

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (finRange_all_iff)

namespace Middle.Uncurry.WfC

open Middle.Uncurry Middle.M4.Uncurry

/-! ## The condition on the calls of the loop's name -/

/-- Every call `let x := fap self _` binds a variable of representation `rt` (its declared type
and its typing in `Γ`). -/
def loopOKC (self : Name) (rt : RTy) (Γ : Ctx) : Code .impure → Bool
  | .let d k =>
    (match d.value with
     | .fap f _ _ => !(f == self) || (rtyIs d.type rt && decide (Γ d.fvarId = some rt))
     | _ => true) && loopOKC self rt Γ k
  | .jp d k => loopOKC self rt Γ d.value && loopOKC self rt Γ k
  | .cases cs => (List.finRange cs.alts.size).all fun j => loopOKC self rt Γ cs.alts[j].getCode
  | .sset _ _ _ _ _ k _ => loopOKC self rt Γ k
  | .uset _ _ _ k _ => loopOKC self rt Γ k
  | _ => true
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (apply sizeOf_alt_lt)

theorem loopOKC_chain {self : Name} {rt : RTy} {Γ : Ctx} {R : RtCtx} {Γ' : Ctx} {x : FVarId}
    {i : CtorInfo} :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ keys k,
      chainB R Γ' x i keys c = some k → loopOKC self rt Γ c = true → loopOKC self rt Γ k = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN keys k h hl
  cases c with
  | sset y n off z ty rest hh =>
    have hr : sizeOf rest < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    unfold chainB at h
    unfold loopOKC at hl
    split at h
    · split at h
      · split at h
        · exact ih rest hr _ _ h hl
        · cases h
      · cases h
    · cases h; unfold loopOKC; exact hl
  | uset y j z rest hh =>
    have hr : sizeOf rest < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    unfold chainB at h
    unfold loopOKC at hl
    split at h
    · split at h
      · exact ih rest hr _ _ h hl
      · cases h
    · cases h; unfold loopOKC; exact hl
  | _ => simp only [chainB, Option.some.injEq] at h; subst h; exact hl

/-! ## Changing the self-loop name -/

/-- The check of `let d k` under `sl₂` from that under `sl₁`: the `fap` step by `hfap`, the
other values by the check of the rest (`hrec`, also for the rest after an initialisation
chain). -/
theorem chk_let_sl {R : RtCtx} {Pg : IProg} {sl₁ sl₂ : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} (d : LetDecl .impure) (k : Code .impure)
    (hrec : ∀ k1, (k1 = k ∨ ∃ x i, chainB R Γ x i List.nil k = some k1) →
      chkB false R Pg sl₁ Δ rt Γ k1 = true → chkB false R Pg sl₂ Δ rt Γ k1 = true)
    (hfap : ∀ f args hh, d.value = .fap f args hh →
      chkB false R Pg sl₁ Δ rt Γ (.let d k) = true → chkB false R Pg sl₂ Δ rt Γ (.let d k) = true)
    (h : chkB false R Pg sl₁ Δ rt Γ (.let d k) = true) :
    chkB false R Pg sl₂ Δ rt Γ (.let d k) = true := by
  cases hv : d.value with
  | fap f args hh => exact hfap f args hh hv h
  | _ =>
    have hr := fun h' => hrec k (.inl rfl) h'
    unfold chkB at h ⊢
    simp only [hv] at h ⊢
    revert h
    repeat' split
    all_goals intro h
    all_goals first
      | (simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, hr h.2⟩)
      | exact h
      | (rename_i heq
         simp only [Bool.and_eq_true] at h ⊢
         exact ⟨h.1, hrec _ (.inr ⟨_, _, heq⟩) h.2⟩)

/-- The check under `sl₂` from that under `sl₁`, on code satisfying an invariant `Q` closed under
the subterms the check visits, when the `fap` step transfers (`hstep`). -/
theorem chk_sl {R : RtCtx} {Pg : IProg} {sl₁ sl₂ : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} (Q : Code .impure → Bool)
    (hQl : ∀ d k, Q (.let d k) = true → Q k = true)
    (hQj : ∀ d k, Q (.jp d k) = true → Q d.value = true ∧ Q k = true)
    (hQc : ∀ cs, Q (.cases cs) = true → ∀ j : Fin cs.alts.size, Q cs.alts[j].getCode = true)
    (hQch : ∀ k x i k1, Q k = true → chainB R Γ x i List.nil k = some k1 → Q k1 = true)
    (hstep : ∀ d k f args hh, d.value = .fap f args hh → Q (.let d k) = true →
      (chkB false R Pg sl₁ Δ rt Γ k = true → chkB false R Pg sl₂ Δ rt Γ k = true) →
      chkB false R Pg sl₁ Δ rt Γ (.let d k) = true → chkB false R Pg sl₂ Δ rt Γ (.let d k) = true) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → Q c = true →
      chkB false R Pg sl₁ Δ rt Γ c = true → chkB false R Pg sl₂ Δ rt Γ c = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN hq h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    have hqk := hQl d k hq
    refine chk_let_sl d k ?_ (fun f args hh hv => hstep d k f args hh hv hq (ih k hk hqk)) h
    rintro k1 (rfl | ⟨x, i, hch⟩)
    · exact ih _ hk hqk
    · have := (chainB_sound _ k (Nat.lt_succ_self _) List.nil _ hch).2
      exact ih k1 (by omega) (hQch k x i k1 hqk hch)
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    have hq' := hQj _ k hq
    simp only [FunDecl.value] at hq'
    unfold chkB at h ⊢
    simp only [FunDecl.params, FunDecl.fvarId, FunDecl.value] at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ih v hv hq'.1 h.1.2⟩, ih k hk hq'.2 h.2⟩
    · cases h
  | cases cs =>
    have hall : (List.finRange cs.alts.size).all
        (fun j => chkB false R Pg sl₁ Δ rt Γ cs.alts[j].getCode) = true →
        (List.finRange cs.alts.size).all
          (fun j => chkB false R Pg sl₂ Δ rt Γ cs.alts[j].getCode) = true := by
      intro hh
      rw [finRange_all_iff] at hh ⊢
      intro j
      have hs := sizeOf_alt_lt cs j
      simp only [Code.cases.sizeOf_spec] at hcN
      exact ih _ (by simp only [Fin.getElem_fin] at hs ⊢; omega) (hQc cs hq j) (hh j)
    unfold chkB at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hall h.2⟩
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hall h.2⟩
    · cases h
  | _ =>
    unfold chkB at h ⊢
    exact h

/-- **From the loop check to the call check**: when `g` has the signature `(tys, rt)` and every
call of `g` binds a variable of representation `rt`, code that passes the check with the
self-loop name `g` passes it without a self-loop name (a self tail call `let x := fap g ys;
return x` is then checked as a call of `g`). -/
theorem chk_loop_call {R : RtCtx} {Pg : IProg} {Δ : FVarId → Option (List RTy)} {rt : RTy}
    {Γ : Ctx} {g : Name} {tys : List RTy} {dd : Decl .impure}
    (hsig : fsigB Pg g = some (dd, tys, rt)) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → loopOKC g rt Γ c = true →
      chkB false R Pg (some (g, tys)) Δ rt Γ c = true → chkB false R Pg none Δ rt Γ c = true := by
  refine chk_sl (loopOKC g rt Γ) ?_ ?_ ?_ ?_ ?_
  · intro d k h
    unfold loopOKC at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  · intro d k h
    unfold loopOKC at h
    simp only [Bool.and_eq_true] at h
    exact h
  · intro cs h j
    unfold loopOKC at h
    exact (finRange_all_iff.mp h) j
  · intro k x i k1 hq hch
    exact loopOKC_chain _ k (Nat.lt_succ_self _) _ _ hch hq
  · intro d k f args hh hv hq _ h
    unfold loopOKC at hq
    unfold chkB at h ⊢
    simp only [hv] at h ⊢ hq
    by_cases hfg : f = g
    · subst hfg
      simp only [↓reduceIte, Bool.and_eq_true, beq_self_eq_true, Bool.not_true,
        Bool.false_or, decide_eq_true_eq] at h hq
      obtain ⟨hk, hargs⟩ := h
      split at hk
      · rename_i x
        have hx := fvEq_eq hk
        subst hx
        simp only [fapB, hsig, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨hargs, hq.1.1⟩, hq.1.2⟩, ?_⟩
        simp only [chkB, decide_eq_true_eq]
        exact hq.1.2
      · cases hk
    · rename_i hrec
      simp only [hfg, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hrec h.2⟩

/-- **A self-loop name without a signature**: code that passes the call check passes the loop
check with a name `s` that has no signature (no call of `s` passes the call check). -/
theorem chk_call_fresh {R : RtCtx} {Pg : IProg} {Δ : FVarId → Option (List RTy)} {rt : RTy}
    {Γ : Ctx} {s : Name} (tys : List RTy) (hs : fsigB Pg s = none) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
      chkB false R Pg none Δ rt Γ c = true → chkB false R Pg (some (s, tys)) Δ rt Γ c = true := by
  intro N c hc
  refine chk_sl (fun _ => true) (fun _ _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) ?_ N c hc rfl
  intro d k f args hh hv _ hrec h
  unfold chkB at h ⊢
  simp only [hv, Bool.and_eq_true] at h ⊢
  by_cases hfs : f = s
  · subst hfs
    simp [fapB, hs] at h
  · simp only [hfs, ↓reduceIte, Bool.and_eq_true]
    exact ⟨h.1, hrec h.2⟩

/-! ## One specialized declaration -/

/-- The condition of a declaration with a self tail call: every call of the declaration in its
body binds a variable of its result representation (`loopOKC`, at the declaration's typing). -/
def loopOKD (d : Decl .impure) : Bool :=
  match d.value with
  | .code b =>
    match d.params.toList.mapM (fun p => rtyOf p.type), rtyOf d.type with
    | .ok tys, .ok rt => loopOKC d.name rt (declCtx d tys b) b
    | _, _ => true
  | .extern _ => true

theorem lookup_skip {α β : Type} [BEq α] [LawfulBEq α] (l₂ : List (α × β)) (a : α) (t : β)
    (x : α) (hx : x ≠ a) : ∀ l₁ : List (α × β),
    (l₁ ++ (a, t) :: l₂).lookup x = (l₁ ++ l₂).lookup x
  | [] => by
    have hb : (x == a) = false := by simpa using hx
    simp [List.lookup_cons, hb]
  | p :: l => by
    obtain ⟨p1, p2⟩ := p
    simp only [List.cons_append, List.lookup]
    rw [lookup_skip l₂ a t x hx l]

theorem lookup_mid {α β : Type} [BEq α] [LawfulBEq α] (l₁ l₂ : List (α × β)) (a : α) (t : β)
    (ha : a ∈ l₁.map Prod.fst) (x : α) :
    (l₁ ++ (a, t) :: l₂).lookup x = (l₁ ++ l₂).lookup x := by
  induction l₁ with
  | nil => cases ha
  | cons p l ih =>
    obtain ⟨p1, p2⟩ := p
    simp only [List.cons_append, List.lookup_cons]
    by_cases hx : x = p1
    · subst hx; simp
    · have hb : (x == p1) = false := by simpa using hx
      simp only [hb]
      simp only [List.map_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact lookup_skip l₂ a t x hx l
      · exact ih ha

/-- The check of `let x := pap f []; k`, for `f` with an object signature of positive arity. -/
theorem chk_let_pap0 {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} (pd : LetDecl .impure) (f : Name)
    (k : Code .impure) (hh : Purity.impure = Purity.impure) (hv : pd.value = .pap f #[] hh)
    (hsig : ∃ dd, objSigB Pg f = some dd ∧ 0 < dd.params.size) (hb : objBinderB Γ pd = true)
    (hk : chkB false R Pg sl Δ rt Γ k = true) : chkB false R Pg sl Δ rt Γ (.let pd k) = true := by
  obtain ⟨dd, hdd, hpos⟩ := hsig
  unfold chkB
  simp only [hv, hdd, Bool.and_eq_true, decide_eq_true_eq]
  simp [hpos, hb, hk]

/-- The signature of a declaration with code, and the representations of an object signature. -/
theorem sigB_of_decl {Pg : IProg} {f : Name} {dd : Decl .impure} {b : Code .impure}
    {tys : List RTy} {rt : RTy} (hd : Pg.decl? f = some dd) (hb : dd.value = .code b)
    (htys : dd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hrt : rtyOf dd.type = .ok rt) :
    sigB Pg f = some (dd, tys, rt) := by
  unfold sigB
  rw [hd]
  simp only [hb]
  rw [htys, hrt]

theorem objSigB_tys {Pg : IProg} {f : Name} {dd x : Decl .impure} {tys : List RTy} {rt : RTy}
    (hs : sigB Pg f = some (dd, tys, rt)) (ho : objSigB Pg f = some x) :
    (∀ t ∈ tys, t = .obj) ∧ rt = .obj := by
  unfold objSigB at ho
  rw [hs] at ho
  simp only at ho
  split at ho
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    exact hc
  · cases ho

/-- **`declB` of a specialized global.** The source checks the body `b` of `g₂` with the
self-loop name `g₂` when `b` has a self tail call; the specialized global `specName g₂` (body
`let p_i := pap h []; b`, translated) is checked with the self-loop name `specName g₂`. -/
theorem declB_specC {R : RtCtx} {Pg Pg' : IProg} (P : LcnfProof.Impure.IProg) (S : STab)
    (hPg : PgSub Pg Pg')
    (hrn : ∀ f n, (P.decl? f).isSome → P.arity? f = some n →
      rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n)
    (hW1 : ∀ g w, wrapOf P S g = some w → w.sp = none → ∃ dd, objSigB Pg (rn w.g₂) = some dd)
    (hW2 : ∀ (Γ : Ctx) g w (d : LetDecl .impure) act, wrapOf P S g = some w →
      fapB Pg Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true)
    (hS : ∀ e ∈ S, ∃ dd, objSigB Pg' (specName e.1) = some dd ∧
      ∀ n, P.arity? e.1 = some n → dd.params.size = n)
    (d : Decl .impure) (i : Nat) (h : Name)
    (hd : Pg.decl? d.name = some (wrapDecl d))
    (hobj : ∃ dd, objSigB Pg d.name = some dd)
    (hi : i < d.params.size)
    (hh : ∃ dd, objSigB Pg (rn h) = some dd ∧ 0 < dd.params.size)
    (hfresh : fsigB Pg (specName d.name) = none)
    (hloop : loopOKD (wrapDecl d) = true)
    (hn : selfOKS P S (specDecl0 d i h) = true)
    (hsrc : declB R Pg (wrapDecl d) = true) :
    declB R Pg' (wrapDecl (trDecl P S (specDecl0 d i h))) = true := by
  obtain ⟨b, hb⟩ : ∃ b, d.value = .code b := by
    cases hv : d.value with
    | code b => exact ⟨b, rfl⟩
    | extern e => simp [declB, wrapDecl, hv] at hsrc
  unfold declB at hsrc ⊢
  simp only [wrapDecl, trDecl, specDecl0, hb, specBody] at hsrc ⊢
  split at hsrc
  · rename_i tys rt htys hrt
    have hlen := Middle.Known.Wf.mapM_length _ _ _ htys
    generalize hpv : (Option.map (fun x => x.fvarId) d.params[i]?).getD (⟨Name.anonymous⟩ : FVarId) = pv
      at hsrc ⊢
    have hpv' : pv = d.params[i].fvarId := by rw [← hpv]; simp [hi]
    generalize hK1 : extendK P S List.nil pv (.pap h #[] rfl) = K1
    have htr : ∀ pd : LetDecl .impure, pd.value = LetValue.pap h #[] rfl → pd.fvarId = pv →
        trC P S List.nil (Code.let pd b) = Code.let pd (trC P S K1 b) := by
      intro pd hv hf
      rw [← hK1, ← hv, ← hf]
      simp only [trC]
      congr 1
      cases pd; simp only at hv ⊢; rw [hv]; rfl
    rw [htr _ rfl rfl]
    -- the condition on the self calls
    have hbad : badHitC P S (specName d.name) K1 b = false := by
      simp only [selfOKS, specDecl0, hb, specBody, Bool.not_eq_true'] at hn
      rw [hpv, badHitC, Bool.or_eq_false_iff, hK1] at hn; exact hn.2
    have hcl : ctxList (wrapC (trC P S K1 b)) = ctxList (wrapC b) :=
      ctxList_tr P S _ b (Nat.lt_succ_self _) K1
    have hjl : jpList (wrapC (trC P S K1 b)) = jpList (wrapC b) :=
      jpList_tr P S _ b (Nat.lt_succ_self _) K1
    have hst : hasSelfTail (specName d.name) (wrapC (trC P S K1 b)) =
        hasSelfTail (specName d.name) (wrapC b) :=
      hasSelfTail_tr P S _ _ b (Nat.lt_succ_self _) K1 hbad
    have hkey : ∀ pd : LetDecl .impure, pd.fvarId = pv → pd.type = LcnfProof.PassB.tobjTy →
        Middle.Known.Wf.declCtxP d.params tys (.let pd (wrapC (trC P S K1 b))) =
          Middle.Known.Wf.declCtxP d.params tys (wrapC b) := by
      intro pd hf ht
      funext x
      unfold Middle.Known.Wf.declCtxP
      rw [ctxList, hcl, hf, ht]
      have hro : rtyOf LcnfProof.PassB.tobjTy = .ok .obj := rfl
      rw [hro, List.singleton_append]
      apply lookup_mid
      rw [List.map_fst_zip (by simp [hlen])]
      rw [hpv']
      exact List.mem_map_of_mem (Array.getElem_mem_toList hi)
    have hst2 : ∀ (s : Name) (x : FVarId) (n : Name) (t : Lean.Expr) (f : Name)
        (zs : Array (Arg .impure)) (hh : Purity.impure = Purity.impure) (k : Code .impure),
        hasSelfTail s (wrapC (.let ⟨x, n, t, .pap f zs hh⟩ k)) = hasSelfTail s (wrapC k) := by
      intro s x n t f zs hh k
      simp only [wrapC, wrapLV]
      rw [hasSelfTail.eq_def]
      simp only [Bool.false_or]
    have hjl2 : ∀ (pd : LetDecl .impure) (k : Code .impure), jpList (.let pd k) = jpList k := by
      intro pd k; rw [jpList]
    simp only [Middle.Known.Wf.declCtx_eq, Middle.Known.Wf.jpCtx_eq] at hsrc
    simp only [Bool.and_eq_true] at hsrc
    obtain ⟨hp, hc⟩ := hsrc
    have hsig : sigB Pg d.name = some (wrapDecl d, tys, rt) :=
      sigB_of_decl (b := wrapC b) hd (by simp [wrapDecl, hb]) (by simpa [wrapDecl] using htys)
        (by simpa [wrapDecl] using hrt)
    obtain ⟨dd, hdd⟩ := hobj
    obtain ⟨hto, hrto⟩ := objSigB_tys hsig hdd
    have hfs : fsigB Pg d.name = some (wrapDecl d, tys, rt) := by unfold fsigB; rw [hsig]
    have hl : loopOKC d.name rt (Middle.Known.Wf.declCtxP d.params tys (wrapC b)) (wrapC b) = true := by
      unfold loopOKD at hloop
      simp only [wrapDecl, hb, htys, hrt] at hloop
      exact hloop
    have hcall : chk R Pg none (fun x => List.lookup x (jpList (wrapC b))) rt
        (Middle.Known.Wf.declCtxP d.params tys (wrapC b)) (wrapC b) = true := by
      split at hc
      · exact chk_loop_call hfs _ _ (Nat.lt_succ_self _) hl hc
      · exact hc
    have hΓ : Middle.Known.Wf.declCtxP d.params tys (wrapC b) pv = some .obj := by
      have := paramsB_sound hp i hi (by rw [hlen]; simpa using hi)
      rw [hpv']
      rw [this, hto _ (List.getElem_mem _)]
    have hU : UOKC P Pg Pg' (Middle.Known.Wf.declCtxP d.params tys (wrapC b)) K1 := by
      rw [← hK1]
      intro e he
      simp [extendK, entryOf, Middle.Known.argsMention, Uncurry.kill] at he
      subst he
      refine ⟨by simp, fun _ => ?_, fun hne => absurd rfl hne⟩
      obtain ⟨dd, hdd, -⟩ := hh
      exact ⟨dd, hdd⟩
    have hh' : ∃ dd, objSigB Pg' (rn h) = some dd ∧ 0 < dd.params.size := by
      obtain ⟨dd, hdd, hpos⟩ := hh
      obtain ⟨dd', hdd', hsz⟩ := hPg.obj _ _ hdd
      exact ⟨dd', hdd', by rw [hsz]; exact hpos⟩
    have hob : objBinderB (Middle.Known.Wf.declCtxP d.params tys (wrapC b))
        ⟨pv, `x, LcnfProof.PassB.tobjTy, LetValue.pap (rn h) #[] rfl⟩ = true := by
      simp only [objBinderB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨rfl, hΓ⟩
    split
    all_goals rename_i hT
    all_goals simp only [hst2, hst] at hT
    all_goals simp only [wrapC, wrapLV, Middle.Known.Wf.declCtx_eq, Middle.Known.Wf.jpCtx_eq, hjl2, hjl]
    all_goals rw [hkey _ rfl rfl]
    all_goals simp only [Bool.and_eq_true]
    all_goals refine ⟨hp, ?_⟩
    · apply chk_let_pap0 _ (rn h) _ rfl rfl hh' hob
      exact chk_trC (self := specName d.name) P S (fun s ps e => by cases e; rfl) hPg hrn hW1
        (hW2 _) hS _ b (Nat.lt_succ_self _) K1 hU hbad
        (chk_call_fresh tys hfresh _ _ (Nat.lt_succ_self _) hcall)
    · apply chk_let_pap0 _ (rn h) _ rfl rfl hh' hob
      exact chk_trC (self := specName d.name) P S (fun s ps e => by cases e) hPg hrn hW1
        (hW2 _) hS _ b (Nat.lt_succ_self _) K1 hU hbad hcall
  · cases hsrc

/-! ## A weaker condition on the specialized declarations -/

/-- The condition of a declaration with the table: `selfOKS`, or the translation creates no call
refused independently of the self-loop name (`badHitC` at a name `Name.anonymous` that no entry
calls) and the translated body has no self tail call (the declaration is then checked with the
call check, which admits calls of the declaration itself). -/
def selfOKS2 (P : LcnfProof.Impure.IProg) (S : STab) (d : Decl .impure) : Bool :=
  selfOKS P S d ||
    match d.value with
    | .code b => !badHitC P S Name.anonymous List.nil b &&
        !hasSelfTail d.name (wrapC (trC P S List.nil b))
    | .extern _ => true

theorem selfOKS2_of {P : LcnfProof.Impure.IProg} {S : STab} {d : Decl .impure}
    (h : selfOKS P S d = true) : selfOKS2 P S d = true := by simp [selfOKS2, h]

/-- **`declB` of a specialized global** under the weaker condition `selfOKS2`. -/
theorem declB_specC2 {R : RtCtx} {Pg Pg' : IProg} (P : LcnfProof.Impure.IProg) (S : STab)
    (hPg : PgSub Pg Pg')
    (hrn : ∀ f n, (P.decl? f).isSome → P.arity? f = some n →
      rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n)
    (hW1 : ∀ g w, wrapOf P S g = some w → w.sp = none → ∃ dd, objSigB Pg (rn w.g₂) = some dd)
    (hW2 : ∀ (Γ : Ctx) g w (d : LetDecl .impure) act, wrapOf P S g = some w →
      fapB Pg Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true)
    (hS : ∀ e ∈ S, ∃ dd, objSigB Pg' (specName e.1) = some dd ∧
      ∀ n, P.arity? e.1 = some n → dd.params.size = n)
    (d : Decl .impure) (i : Nat) (h : Name)
    (hd : Pg.decl? d.name = some (wrapDecl d))
    (hobj : ∃ dd, objSigB Pg d.name = some dd)
    (hi : i < d.params.size)
    (hh : ∃ dd, objSigB Pg (rn h) = some dd ∧ 0 < dd.params.size)
    (hfresh : fsigB Pg (specName d.name) = none)
    (hloop : loopOKD (wrapDecl d) = true)
    (hn : selfOKS2 P S (specDecl0 d i h) = true)
    (hsrc : declB R Pg (wrapDecl d) = true) :
    declB R Pg' (wrapDecl (trDecl P S (specDecl0 d i h))) = true := by
  by_cases hn1 : selfOKS P S (specDecl0 d i h) = true
  · exact declB_specC P S hPg hrn hW1 hW2 hS d i h hd hobj hi hh hfresh hloop hn1 hsrc
  simp only [selfOKS2, hn1, Bool.false_or] at hn
  obtain ⟨b, hb⟩ : ∃ b, d.value = .code b := by
    cases hv : d.value with
    | code b => exact ⟨b, rfl⟩
    | extern e => simp [declB, wrapDecl, hv] at hsrc
  unfold declB at hsrc ⊢
  simp only [wrapDecl, trDecl, specDecl0, hb, specBody] at hsrc ⊢
  split at hsrc
  · rename_i tys rt htys hrt
    have hlen := Middle.Known.Wf.mapM_length _ _ _ htys
    generalize hpv : (Option.map (fun x => x.fvarId) d.params[i]?).getD (⟨Name.anonymous⟩ : FVarId) = pv
      at hsrc ⊢
    have hpv' : pv = d.params[i].fvarId := by rw [← hpv]; simp [hi]
    generalize hK1 : extendK P S List.nil pv (.pap h #[] rfl) = K1
    have htr : ∀ pd : LetDecl .impure, pd.value = LetValue.pap h #[] rfl → pd.fvarId = pv →
        trC P S List.nil (Code.let pd b) = Code.let pd (trC P S K1 b) := by
      intro pd hv hf
      rw [← hK1, ← hv, ← hf]
      simp only [trC]
      congr 1
      cases pd; simp only at hv ⊢; rw [hv]; rfl
    rw [htr _ rfl rfl]
    -- the condition on the self calls
    simp only [specDecl0, hb, specBody, Bool.and_eq_true, Bool.not_eq_true'] at hn
    rw [hpv, htr _ rfl rfl] at hn
    have hbad : badHitC P S Name.anonymous K1 b = false := by
      have h1 := hn.1
      rw [badHitC, Bool.or_eq_false_iff, hK1] at h1; exact h1.2
    have hcl : ctxList (wrapC (trC P S K1 b)) = ctxList (wrapC b) :=
      ctxList_tr P S _ b (Nat.lt_succ_self _) K1
    have hjl : jpList (wrapC (trC P S K1 b)) = jpList (wrapC b) :=
      jpList_tr P S _ b (Nat.lt_succ_self _) K1
    have hkey : ∀ pd : LetDecl .impure, pd.fvarId = pv → pd.type = LcnfProof.PassB.tobjTy →
        Middle.Known.Wf.declCtxP d.params tys (.let pd (wrapC (trC P S K1 b))) =
          Middle.Known.Wf.declCtxP d.params tys (wrapC b) := by
      intro pd hf ht
      funext x
      unfold Middle.Known.Wf.declCtxP
      rw [ctxList, hcl, hf, ht]
      have hro : rtyOf LcnfProof.PassB.tobjTy = .ok .obj := rfl
      rw [hro, List.singleton_append]
      apply lookup_mid
      rw [List.map_fst_zip (by simp [hlen])]
      rw [hpv']
      exact List.mem_map_of_mem (Array.getElem_mem_toList hi)
    have hst2 : ∀ (s : Name) (x : FVarId) (n : Name) (t : Lean.Expr) (f : Name)
        (zs : Array (Arg .impure)) (hh : Purity.impure = Purity.impure) (k : Code .impure),
        hasSelfTail s (wrapC (.let ⟨x, n, t, .pap f zs hh⟩ k)) = hasSelfTail s (wrapC k) := by
      intro s x n t f zs hh k
      simp only [wrapC, wrapLV]
      rw [hasSelfTail.eq_def]
      simp only [Bool.false_or]
    have hjl2 : ∀ (pd : LetDecl .impure) (k : Code .impure), jpList (.let pd k) = jpList k := by
      intro pd k; rw [jpList]
    have hT0 : hasSelfTail (specName d.name) (wrapC (trC P S K1 b)) = false := by
      have h2 := hn.2
      simpa only [hst2] using h2
    simp only [Middle.Known.Wf.declCtx_eq, Middle.Known.Wf.jpCtx_eq] at hsrc
    simp only [Bool.and_eq_true] at hsrc
    obtain ⟨hp, hc⟩ := hsrc
    have hsig : sigB Pg d.name = some (wrapDecl d, tys, rt) :=
      sigB_of_decl (b := wrapC b) hd (by simp [wrapDecl, hb]) (by simpa [wrapDecl] using htys)
        (by simpa [wrapDecl] using hrt)
    obtain ⟨dd, hdd⟩ := hobj
    obtain ⟨hto, hrto⟩ := objSigB_tys hsig hdd
    have hfs : fsigB Pg d.name = some (wrapDecl d, tys, rt) := by unfold fsigB; rw [hsig]
    have hl : loopOKC d.name rt (Middle.Known.Wf.declCtxP d.params tys (wrapC b)) (wrapC b) = true := by
      unfold loopOKD at hloop
      simp only [wrapDecl, hb, htys, hrt] at hloop
      exact hloop
    have hcall : chk R Pg none (fun x => List.lookup x (jpList (wrapC b))) rt
        (Middle.Known.Wf.declCtxP d.params tys (wrapC b)) (wrapC b) = true := by
      split at hc
      · exact chk_loop_call hfs _ _ (Nat.lt_succ_self _) hl hc
      · exact hc
    have hΓ : Middle.Known.Wf.declCtxP d.params tys (wrapC b) pv = some .obj := by
      have := paramsB_sound hp i hi (by rw [hlen]; simpa using hi)
      rw [hpv']
      rw [this, hto _ (List.getElem_mem _)]
    have hU : UOKC P Pg Pg' (Middle.Known.Wf.declCtxP d.params tys (wrapC b)) K1 := by
      rw [← hK1]
      intro e he
      simp [extendK, entryOf, Middle.Known.argsMention, Uncurry.kill] at he
      subst he
      refine ⟨by simp, fun _ => ?_, fun hne => absurd rfl hne⟩
      obtain ⟨dd, hdd, -⟩ := hh
      exact ⟨dd, hdd⟩
    have hh' : ∃ dd, objSigB Pg' (rn h) = some dd ∧ 0 < dd.params.size := by
      obtain ⟨dd, hdd, hpos⟩ := hh
      obtain ⟨dd', hdd', hsz⟩ := hPg.obj _ _ hdd
      exact ⟨dd', hdd', by rw [hsz]; exact hpos⟩
    have hob : objBinderB (Middle.Known.Wf.declCtxP d.params tys (wrapC b))
        ⟨pv, `x, LcnfProof.PassB.tobjTy, LetValue.pap (rn h) #[] rfl⟩ = true := by
      simp only [objBinderB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨rfl, hΓ⟩
    split
    all_goals rename_i hT
    all_goals simp only [hst2] at hT
    · rw [hT0] at hT; cases hT
    simp only [wrapC, wrapLV, Middle.Known.Wf.declCtx_eq, Middle.Known.Wf.jpCtx_eq, hjl2, hjl]
    rw [hkey _ rfl rfl]
    simp only [Bool.and_eq_true]
    refine ⟨hp, ?_⟩
    apply chk_let_pap0 _ (rn h) _ rfl rfl hh' hob
    exact chk_trC (self := Name.anonymous) P S (fun s ps e => by cases e) hPg hrn hW1
      (hW2 _) hS _ b (Nat.lt_succ_self _) K1 hU hbad hcall
  · cases hsrc

end Middle.Uncurry.WfC
