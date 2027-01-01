import EraseProof.TypingLink.Stage

/-!
# Hole 1: a typed con-leche form of a readable term has a Lean form

`trMofTrX : TrMofTrX`. It is the converse of `CLAccept.trM_conv`, and needs no fragment: projections and `Quot` are included. The
induction is on the Lean term. `CLAccept.DRel` relates the locals of the two sides (`TrM` reads a `let`-bound variable as its value).
An application takes the Lean forms of the function and of the argument, and `EraseProof.TrM.apps` gives the Lean form of the
application by weak-head reduction; so saturation has to be treated at a constant without arguments only (`special_const`).
-/

set_option autoImplicit false

namespace TypingLink

open Metalean (Sigs Env Ctx Head Expr Defeq TypeEq EnvWF Level Subst WHRedS)
open Lean (ConstantInfo)
open EraseProof (TrM SatTr ProgEnv Binds MBinding findDecl PlainExpr ConstsIn LevelPlain TrLevel TrLevels)
open CLAccept (CBinds CHead TrX TrL TrLs leanLv DRel SubstConv)

variable {ζ : Sigs}

/-! ## Levels -/

/-- The two translations of a level without metavariables are equal. -/
theorem trLevel_eq {lps : List Lean.Name} : ∀ {u : Lean.Level}, LevelPlain u = true → TrL (leanLv lps) (CLB.convLevel u) = TrLevel lps u
  | .zero, _ => rfl
  | .succ u, h => by
    show (TrL (leanLv lps) (CLB.convLevel u)).map _ = (TrLevel lps u).map _
    rw [trLevel_eq (u := u) h]
  | .max a b, h => by
    simp only [LevelPlain, Bool.and_eq_true] at h
    show (do pure (Level.max (← TrL (leanLv lps) (CLB.convLevel a)) (← TrL (leanLv lps) (CLB.convLevel b)))) = _
    rw [trLevel_eq h.1, trLevel_eq h.2]; rfl
  | .imax a b, h => by
    simp only [LevelPlain, Bool.and_eq_true] at h
    show (do pure (Level.imax (← TrL (leanLv lps) (CLB.convLevel a)) (← TrL (leanLv lps) (CLB.convLevel b)))) = _
    rw [trLevel_eq h.1, trLevel_eq h.2]; rfl
  | .param n, _ => by
    cases hl : TrLevel lps (.param n) with
    | some l => exact CLAccept.trLevel_trL hl
    | none =>
      simp only [TrLevel, Option.map_eq_none_iff] at hl
      have hv := CLAccept.finIdxOf?_map_val CLAccept.ofLeanName_injective lps n
      rw [hl] at hv
      show ((leanLv lps).idx (ConLeche.Name.ofLeanName n)).map _ = none
      simp only [leanLv]
      rw [Option.map_eq_none_iff.mp hv]; rfl

theorem trLevels_eq {lps : List Lean.Name} {us : List Lean.Level} (h : ∀ u ∈ us, LevelPlain u = true) (k : Nat) :
    TrLs (leanLv lps) (us.map CLB.convLevel) k = TrLevels lps us k := by
  have hm : (us.map CLB.convLevel).mapM (TrL (leanLv lps)) = us.mapM (TrLevel lps) := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [List.map_cons, List.mapM_cons, List.mapM_cons, trLevel_eq (h u List.mem_cons_self),
        ih fun v hv => h v (List.mem_cons_of_mem _ hv)]
  unfold TrLs TrLevels
  rw [hm]

theorem trLevels_mapM {lps : List Lean.Name} {us : List Lean.Level} {k : Nat} {ls : Fin k → Level lps.length}
    (h : TrLevels lps us k = some ls) : us.mapM (TrLevel lps) = some (List.ofFn ls) := by
  unfold TrLevels at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨L, hL, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hk
  subst hk
  cases h
  rw [hL]
  exact congrArg some (List.ext_getElem (by simp) fun i h₁ h₂ => by simp)

/-- The levels of a recursor into every sort. -/
theorem trLevels_uncons {lps : List Lean.Name} {us : List Lean.Level} {k : Nat} {ls : Fin (k + 1) → Level lps.length}
    (h : TrLevels lps us (k + 1) = some ls) :
    ∃ u us', us = u :: us' ∧ TrLevel lps u = some (ls 0) ∧ TrLevels lps us' k = some fun i => ls i.succ := by
  have hm := trLevels_mapM h
  cases us with
  | nil => simp at hm
  | cons u us' =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨l, hl, L, hL, e⟩ := hm
    rw [List.ofFn_succ] at e
    injection e with e₁ e₂
    subst e₁ e₂
    refine ⟨u, us', rfl, hl, ?_⟩
    unfold TrLevels
    rw [hL]
    simp

/-! ## A constant without arguments -/

/-- The con-leche form of a saturating constant reduces to its Lean form. -/
theorem special_const {E : Env ζ} {B : Binds ζ} {B' : CBinds ζ} (hL : LinkB E B B') {lps : List Lean.Name} {c : Lean.Name}
    {us : List Lean.Level} {b : MBinding ζ} (hb : B c = some b) (hs : b.isSpecial = true) {h : CHead ζ}
    (hb' : B'.const (ConLeche.Name.ofLeanName c) = some h) {ls : Fin h.nl → Level lps.length}
    (hls : TrLevels lps us h.nl = some ls) (n : Nat) :
    ∃ t : Expr ζ lps.length n, SatTr E lps b us List.nil t ∧ WHRedS E (h.term ls).wkClosed t := by
  cases b with
  | const => cases hs
  | @ind ι η s =>
    obtain ⟨I, hI, h1⟩ := hL.ind hb
    subst hI
    cases hb'.symm.trans h1
    by_cases hk : 0 < ι.nparams + ι.nindices s
    · exact ⟨_, .indEta hls hk, .refl⟩
    · exact EraseProof.indEta_sat hls List.nil (Nat.le_of_not_lt hk)
  | @ctor ι η s k o =>
    obtain ⟨I, t₀, hok, hI, h1⟩ := hL.ctor hb
    subst hI
    cases hb'.symm.trans h1
    change Fin ι.nlevels → Level lps.length at ls
    have hct := CLAccept.ctorTerm_ok_all hok ls
    have e : (CLAccept.ctorHead (E.get η).block η s k o hok).term ls = t₀{ls} := CLAccept.ctorTermD_eq hok ls
    rw [e]
    by_cases hk : 0 < ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)
    · exact ⟨_, .ctorEta hls hk hct, .refl⟩
    · exact EraseProof.ctorEta_sat hls hct List.nil (Nat.le_of_not_lt hk)
  | @recr ι η s orders =>
    obtain ⟨I, mo, hI, hmo, h1, h0⟩ := hL.recr hb
    subst hI
    have hk : 0 < ι.recrEnd s := Nat.lt_of_le_of_lt (Nat.zero_le _) (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve.isLt
    by_cases hl : EraseProof.LeanLargeElim (E.get η).block
    · obtain ⟨t₁, hok, h1⟩ := h1 hl
      cases hb'.symm.trans h1
      change Fin (ι.nlevels + 1) → Level lps.length at ls
      obtain ⟨u, us', rfl, hu, hus⟩ := trLevels_uncons hls
      have e : (CLAccept.recrHeadL (E.get η).block η s mo hok).term ls = t₁{ls} := CLAccept.recrTermL_eq hok ls
      rw [e]
      exact ⟨_, .recrEta mo (.inl ⟨hl, u, rfl, hu⟩) hus hmo hk (EraseProof.recrTerm_instL _ η s _ _ mo ls hok), .refl⟩
    · obtain ⟨t₁, hok, h1⟩ := h0 hl
      cases hb'.symm.trans h1
      change Fin ι.nlevels → Level lps.length at ls
      have e : (CLAccept.recrHead0 (E.get η).block η s mo hok).term ls = t₁{ls} := CLAccept.recrTerm0_eq hok ls
      rw [e]
      have hr := EraseProof.recrTerm_instL _ η s _ _ mo ls hok
      rw [CLAccept.paramLs_instV] at hr
      exact ⟨_, .recrEta mo (.inr ⟨hl, rfl, rfl⟩) hls hmo hk hr, .refl⟩
  | quot η k =>
    obtain ⟨h₀, h1, h2⟩ := hL.quot hb
    cases hb'.symm.trans h1
    exact ⟨_, .quotEta (trLevels_mapM hls) (by cases k <;> exact Nat.succ_pos _) (h2 ls), .refl⟩

/-! ## Terms -/

/-- **The converse of `CLAccept.trM_conv`**, in a context: `σ` reads the variables of the con-leche form as `TrM` does, and `σ'` is
convertible to it. -/
theorem trM_of_trX {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {B' : CBinds ζ} (hE : EnvWF E) (hL : LinkB E B B')
    {lps : List Lean.Name} : ∀ (e : Lean.Expr), Readable P e → ∀ {m n : Nat} {Γ : Ctx ζ lps.length 0 n}
      {Δ : EraseProof.MLCtx ζ lps.length n} {σ σ' : Subst ζ lps.length m n} {x : Expr ζ (leanLv lps).ℓ m} {T : Expr ζ lps.length n},
      DRel Δ σ → SubstConv E Γ σ σ' → E[Γ] ⊢ ok → TrX B' (leanLv lps) 0 m (CLB.conv e) x → E[Γ] ⊢ x.subst σ' : T →
      ∃ t, TrM E B lps Γ Δ e t ∧ E[Γ] ⊢ t ≡ x.subst σ' : T
  | .bvar i, _, m, n, Γ, Δ, σ, σ', x, T, hΔ, hσ, hΓ, hx, hT => by
    change TrX B' (leanLv lps) 0 m (.bvar i) x at hx
    cases hx with
    | bvar hi =>
      refine ⟨_, .bvar (by rw [hΔ.findB, dite_eq_left (by omega)]), ?_⟩
      simp only [Expr.subst] at hT ⊢
      obtain ⟨A, hA⟩ := hσ ⟨m - 1 - i, by omega⟩
      exact (Defeq.uniqTy hE hΓ hA.right hT).conv hA
  | .fvar _, hr, _, _, _, _, _, _, _, _, _, _, _, _, _ => hr.1.elim
  | .mvar _, hr, _, _, _, _, _, _, _, _, _, _, _, _, _ => hr.1.elim
  | .sort u, hr, m, n, Γ, Δ, σ, σ', x, T, _, _, _, hx, hT => by
    change TrX B' (leanLv lps) 0 m (.sort (CLB.convLevel u)) x at hx
    cases hx with
    | sort _ hl => exact ⟨_, .sort ((trLevel_eq hr.1).symm.trans hl), hT⟩
  | .const c us, hr, m, n, Γ, Δ, σ, σ', x, T, _, _, hΓ, hx, hT => by
    change TrX B' (leanLv lps) 0 m (.const (ConLeche.Name.ofLeanName c) (us.map CLB.convLevel)) x at hx
    cases hx with
    | @const _ _ _ h ls _ hb' hls =>
      replace hls := (trLevels_eq hr.1.1 _).symm.trans hls
      rw [Expr.wkClosed_subst] at hT ⊢
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hL.dom hb')
      by_cases hs : b.isSpecial = true
      · obtain ⟨t, hsat, hred⟩ := special_const hL hb hs hb' hls n
        exact ⟨t, .special (as := List.nil) (as' := List.nil) hb hs rfl (fun _ _ _ h => by simp at h) hsat,
          (WHRedS.defeq hE hΓ hred hT).symm⟩
      · cases b with
        | const η =>
          cases hb'.symm.trans (hL.const hb)
          have e : ((CLAccept.constHead η).term ls).wkClosed (n := n) = Expr.const η ls := Expr.wkClosed_const ..
          rw [e] at hT ⊢
          exact ⟨_, .const hb hls, hT⟩
        | ind | ctor | recr | quot => exact absurd rfl hs
  | .app f a, hr, m, n, Γ, Δ, σ, σ', x, T, hΔ, hσ, hΓ, hx, hT => by
    change TrX B' (leanLv lps) 0 m (.app (CLB.conv f) (CLB.conv a)) x at hx
    cases hx with
    | app hf ha =>
      simp only [Expr.subst] at hT ⊢
      obtain ⟨A, B₀, hf₁, ha₁, hTB⟩ := hT.app_inv
      obtain ⟨tf, htf, hcf⟩ := trM_of_trX hE hL f ⟨hr.1.1, hr.2.1⟩ hΔ hσ hΓ hf hf₁
      obtain ⟨ta, hta, hca⟩ := trM_of_trX hE hL a ⟨hr.1.2, hr.2.2⟩ hΔ hσ hΓ ha ha₁
      obtain ⟨⟨_, hA⟩, ⟨_, hB₀⟩⟩ := hf₁.regular.choose_spec.forallE_inv
      have happ := Defeq.appDF hA hB₀ hcf hca (hB₀.inst_congr hca)
      have happ := (hTB.trans (TypeEq.ofDefEq (hB₀.inst_congr hca).symm)).symm.conv happ
      obtain ⟨t, ht, hred⟩ := htf.apps (.cons hta .nil)
      exact ⟨t, ht, (WHRedS.defeq hE hΓ hred happ.left).symm.trans happ⟩
  | .lam y A b bi, hr, m, n, Γ, Δ, σ, σ', x, T, hΔ, hσ, hΓ, hx, hT => by
    change TrX B' (leanLv lps) 0 m (.lam (CLB.conv A) (CLB.conv b)) x at hx
    cases hx with
    | lam hxA hxb =>
      simp only [Expr.subst] at hT ⊢
      obtain ⟨B₀, -, hb, hTB⟩ := hT.lam_inv
      obtain ⟨_, hpi'⟩ := hTB.right
      obtain ⟨⟨u, hxA'⟩, -⟩ := hpi'.forallE_inv
      obtain ⟨A', hA', hA⟩ := trM_of_trX hE hL A ⟨hr.1.1, hr.2.1⟩ hΔ hσ hΓ hxA hxA'
      have hΓA : E[Γ.snoc A'] ⊢ ok := hΓ.snoc ⟨u, hA.left⟩
      obtain ⟨b', hb', hb₁⟩ := trM_of_trX hE hL b ⟨hr.1.2, hr.2.2⟩ (.lam hΔ) (hσ.lift hΓA) hΓA hxb (Defeq.snocConv hA.symm hb)
      obtain ⟨v, hB₀⟩ := hb₁.regular
      have hlam := Defeq.lamDF hA hB₀ (Defeq.snocConv hA hB₀) hb₁ (Defeq.snocConv hA hb₁)
      have hpi : E[_] ⊢ Expr.forallE _ B₀ ≡ .forallE _ B₀ : _ := Defeq.forallEDF hA hB₀ (Defeq.snocConv hA hB₀)
      exact ⟨_, .lam hA' hb', (hTB.trans (TypeEq.ofDefEq hpi).symm).symm.conv hlam⟩
  | .forallE y A b bi, hr, m, n, Γ, Δ, σ, σ', x, T, hΔ, hσ, hΓ, hx, hT => by
    change TrX B' (leanLv lps) 0 m (.forallE (CLB.conv A) (CLB.conv b)) x at hx
    cases hx with
    | forallE hxA hxb =>
      simp only [Expr.subst] at hT ⊢
      obtain ⟨l₁, l₂, hxA', hxb', hTs⟩ := hT.forallE_ty_inv
      obtain ⟨A', hA', hA⟩ := trM_of_trX hE hL A ⟨hr.1.1, hr.2.1⟩ hΔ hσ hΓ hxA hxA'
      have hΓA : E[Γ.snoc A'] ⊢ ok := hΓ.snoc ⟨l₁, hA.left⟩
      obtain ⟨b', hb', hb₁⟩ := trM_of_trX hE hL b ⟨hr.1.2, hr.2.2⟩ (.lam hΔ) (hσ.lift hΓA) hΓA hxb (Defeq.snocConv hA.symm hxb')
      exact ⟨_, .forallE hA' hb', hTs.symm.conv (Defeq.forallEDF hA hb₁ (Defeq.snocConv hA hb₁))⟩
  | .letE y A v b nd, hr, m, n, Γ, Δ, σ, σ', x, T, hΔ, hσ, hΓ, hx, hT => by
    change TrX B' (leanLv lps) 0 m (.letE (CLB.conv A) (CLB.conv v) (CLB.conv b)) x at hx
    cases hx with
    | @letE _ _ _ _ xT xv xb hxT hxv hxb =>
      have hsub : (Expr.letE xT xv (xb.inst xv).wk).subst σ' =
          .letE (xT.subst σ') (xv.subst σ') (xb.subst (σ'.extend (xv.subst σ'))).wk := by
        simp only [Expr.subst]
        rw [Expr.wk_subst_lift, Expr.inst_subst, Expr.inst_subst_lift]
      rw [hsub] at hT ⊢
      obtain ⟨r, ⟨u, hxT'⟩, hxv', hb', hTr⟩ := hT.letE_inv
      rw [Expr.inst_wk] at hb'
      obtain ⟨tT, htT, hT₁⟩ := trM_of_trX hE hL A ⟨hr.1.1, hr.2.1⟩ hΔ hσ hΓ hxT hxT'
      obtain ⟨tv, htv, hv₀⟩ := trM_of_trX hE hL v ⟨hr.1.2.1, hr.2.2.1⟩ hΔ hσ hΓ hxv hxv'
      have hv₁ := (TypeEq.ofDefEq hT₁).symm.conv hv₀
      obtain ⟨tb, htb, hb₁⟩ := trM_of_trX hE hL b ⟨hr.1.2.2, hr.2.2.2⟩ (.letE tv hΔ) (hσ.extend hv₁) hΓ hxb hb'
      obtain ⟨w, hr'⟩ := hb'.regular
      have hzL := Defeq.zeta hT₁.left hv₁.left hr' (by rw [Expr.inst_wk]; exact hb₁.left)
      have hzR := Defeq.zeta hxT' hxv' hr' (by rw [Expr.inst_wk]; exact hb')
      rw [Expr.inst_wk] at hzL hzR
      exact ⟨_, .letE htT htv htb, hTr.symm.conv ((hzL.trans hb₁).trans hzR.symm)⟩
  | .lit (.natVal k), _, m, n, Γ, Δ, σ, σ', x, T, _, _, _, hx, hT => by
    change TrX B' (leanLv lps) 0 m (.lit (.natVal k)) x at hx
    cases hx with
    | lit _ hb' =>
      obtain ⟨η, o₀, o₁, h1, h2, h3⟩ := hL.litR hb'
      cases hb'.symm.trans (hL.lit k h1 h2 h3)
      refine ⟨_, .lit h1 h2 h3, ?_⟩
      rw [Expr.wkClosed_subst] at hT ⊢
      simp only [CLAccept.natLitHead, CLAccept.natLitM_wkClosed] at hT ⊢
      exact hT
  | .lit (.strVal _), hr, _, _, _, _, _, _, _, _, _, _, _, _, _ => hr.1.elim
  | .mdata _ e, hr, m, n, Γ, Δ, σ, σ', x, T, hΔ, hσ, hΓ, hx, hT => by
    obtain ⟨t, ht, hd⟩ := trM_of_trX hE hL e hr hΔ hσ hΓ hx hT
    exact ⟨t, .mdata ht, hd⟩
  | .proj S i e, hr, m, n, Γ, Δ, σ, σ', x, T, hΔ, hσ, hΓ, hx, hT => by
    change TrX B' (leanLv lps) 0 m (.proj (ConLeche.Name.ofLeanName S) i (CLB.conv e)) x at hx
    cases hx with
    | @proj _ _ _ _ h ls ps y hi hb' hy =>
      obtain ⟨ι, η, I, s, c, hst⟩ := h
      obtain ⟨h1, h2⟩ := hL.projR hb'
      dsimp only at h1 h2 hi hT ⊢
      subst h2
      rw [Metalean.Inductive.IsStructure.projTerm_subst] at hT ⊢
      obtain ⟨qs, hq, hy'⟩ := CLAccept.projTerm_inv hst hT
      obtain ⟨e', he', hd⟩ := trM_of_trX hE hL e ⟨hr.1, hr.2.2⟩ hΔ hσ hΓ hy hy'
      have hx : EraseProof.TypedExt E Γ e' (.ind η s ls qs hst.indices) :=
        ⟨n, Γ, Metalean.Ren.id, fun _ _ h => h, fun v => (Expr.rename_id _).symm, by rw [Expr.rename_id, Expr.rename_id]; exact hd.left⟩
      have X := hst.projTerm_congr (hE.entryWF η).block ⟨i, hi⟩ hq hd
      exact ⟨_, .projStruct hst hi h1 he' hx, (Defeq.retype hE hΓ X.symm hT).symm⟩

/-- **Hole 1.** -/
theorem trMofTrX : TrMofTrX := by
  intro P ζ E B B' _ hE hL lps e x T hr hx hT
  obtain ⟨t, ht, hd⟩ := trM_of_trX hE hL e hr (σ' := Subst.id) .nil (fun i => i.elim0) .nil hx (by rwa [Expr.subst_id])
  exact ⟨t, ht, by rwa [Expr.subst_id] at hd⟩

end TypingLink
