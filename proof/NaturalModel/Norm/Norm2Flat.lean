import MetaleanExt.Compat.Syntax.MotiveResult
import NaturalModel.Norm.Norm2Unary
import MetaleanExt.Compat.Typing.Inversion

/-!
# Applications at a telescope of Π-types

`TyB2.app_rel'`: a function related to itself at a Π-type, applied to related arguments, gives
related results at the codomain at the left argument, which has a relation. `TyB2.apps_rel`: the
same along a telescope (`Ctx.pi B T`), by induction on `T`: argument vectors whose entries are
related at the telescope's domains instantiated by the earlier arguments give related
applications at `B` instantiated by the arguments.
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation

variable {ζ ζ₀ : Sigs}

theorem wkN_subst_append {ℓ n k : Nat} (e : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) :
    (e.wkN k).subst (Fin.append Subst.id args) = e := by
  rw [Expr.wkN_eq_rename, Expr.rename_subst]
  have : Subst.precomp (Fin.append (Subst.id : Subst ζ ℓ n n) args) (Ren.wkN k) =
      (Subst.id : Subst ζ ℓ n n) := by
    funext v
    simp [Subst.precomp, Ren.wkN]
  rw [this, Expr.subst_id]

/-- The substitution of the first `k` arguments, followed by the instance at the last one. -/
theorem subst_append_lift_inst {ℓ n k : Nat} (B : Expr ζ ℓ (n + k + 1))
    (args : Fin (k + 1) → Expr ζ ℓ n) :
    (B.subst (Subst.lift (Fin.append (Subst.id : Subst ζ ℓ n n)
      fun i : Fin k => args i.castSucc))).inst (args (Fin.last k)) =
      B.subst (Fin.append Subst.id args) := by
  unfold Expr.inst
  rw [Expr.subst_subst]
  congr 1
  funext v
  induction v using Fin.lastCases with
  | last =>
    simp only [Subst.comp, Subst.lift_last]
    show (Subst.id.extend (args (Fin.last k))) (Fin.last n) = _
    rw [Subst.extend_last]
    simp [Fin.append, Fin.addCases]
    congr 1
    ext
    simp
  | cast w =>
    simp only [Subst.comp, Subst.lift_castSucc]
    rw [show ∀ e : Expr ζ ℓ n, e.wk.subst (Subst.id.extend (args (Fin.last k))) = e from
      fun e => Expr.inst_wk e _]
    by_cases hw : w.val < n
    · simp [Fin.append, Fin.addCases, hw]
      rfl
    · simp [Fin.append, Fin.addCases, hw]
      congr 1

section
variable {E : Env ζ} (hE : EnvWF E)
include hE
variable {m : Nat} {Δ : Ctx ζ 0 0 m}

/-- **Application at a Π-type**: the codomain at the left argument has a relation, at which the
applications are related. -/
theorem TyB2.app_rel' (hΔ : E[Δ] ⊢ ok) {K K' : Nat} {A f f' a a' : Expr ζ 0 m}
    {B : Expr ζ 0 (m + 1)} {P Q : Expr ζ 0 m → Expr ζ 0 m → Prop}
    (h : TyB2 E K Δ (.forallE A B) P) (hf : P f f') (hA : TyB2 E K' Δ A Q) (ha : Q a a') :
    ∃ R, TyB2 E K Δ (B.inst a) R ∧ R (.app f a) (.app f' a') := by
  have haa : E[Δ] ⊢ a ≡ a' : A := TyB2U.typed (by rw [TyB2_eq] at hA; exact hA) ha
  rw [TyB2_eq] at h
  cases h with
  | prop hT hP =>
    obtain ⟨l₁, l₂, hA1, hB2, _⟩ := Defeq.forallE_ty_inv hT
    have hs := sort_uniq hE hΔ (.forallEDF hA1 hB2 hB2) hT
    have h2 := level_imax_eq_zero hs
    subst h2
    have hBa : E[Δ] ⊢ B.inst a : .prop := hB2.substitution (SubstWF.inst hΔ haa.left)
    refine ⟨fun t t' => E[Δ] ⊢ t ≡ t' : B.inst a, ?_, app_congr ((hP f f').1 hf) haa⟩
    rw [TyB2_eq]; exact .prop hBa fun _ _ => Iff.rfl
  | ne _ _ hT he _ =>
    have := WhNfX.det (.forallE _ _) (.ne he) .refl hT
    subst this; cases he
  | univ l' hl' _ hT _ =>
    have := WhNfX.det (.forallE _ _) (.sort l') .refl hT
    cases this
  | ind PF _ _ _ hT _ _ _ =>
    have := WhNfX.det (.forallE _ _) (.ind _ _ _ _ _) .refl hT
    cases this
  | struct _ PF _ _ _ hT _ _ _ =>
    have := WhNfX.det (.forallE _ _) (.ind _ _ _ _ _) .refl hT
    cases this
  | pi PA PB hl hT hTp hA' hB' hdom hcod hresp hP =>
    have := WhNfX.det (.forallE _ _) (.forallE _ _) .refl hTp
    simp only [Expr.forallE.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    have hdA : TyB2 E K Δ A (PA Δ Ren.id) := by
      have := hdom Δ Ren.id (TRen.id hΔ); rw [ren_id_eq] at this; rw [TyB2_eq]; exact this
    have ha' : PA Δ Ren.id a a' := (TyB2.det hE hA hdA hΔ a a').1 ha
    have hc : TyB2 E K Δ (B.inst a) (PB Δ Ren.id a) := by
      have := hcod Δ Ren.id a a' (TRen.id hΔ) ha'; rw [cod_id] at this; rw [TyB2_eq]; exact this
    have r := ((hP f f').1 hf).2 Δ Ren.id a a' (TRen.id hΔ) ha'
    rw [ren_id_eq, ren_id_eq] at r
    exact ⟨_, hc, r⟩

/-- **Applications along a telescope.** -/
theorem TyB2.apps_rel (hΔ : E[Δ] ⊢ ok) {k : Nat} (T : Ctx ζ 0 m (m + k)) :
    ∀ {K : Nat} (B : Expr ζ 0 (m + k)) {P : Expr ζ 0 m → Expr ζ 0 m → Prop},
      TyB2 E K Δ (Ctx.pi B T) P → ∀ {f f' : Expr ζ 0 m}, P f f' →
      ∀ (args args' : Fin k → Expr ζ 0 m),
      (∀ j : Fin k, ∃ (K' : Nat) (Q : Expr ζ 0 m → Expr ζ 0 m → Prop),
        TyB2 E K' Δ ((T.entry (p := m + j.val) (by omega) (by omega)).subst
          (Fin.append Subst.id fun i : Fin j.val => args (i.castLE j.isLt.le))) Q ∧
          Q (args j) (args' j)) →
      ∃ R, TyB2 E K Δ (B.subst (Fin.append Subst.id args)) R ∧
        R (f.apps args) (f'.apps args') := by
  induction T using Tele.addInduction with
  | nil =>
    intro K B P hP f f' hf args args' _
    refine ⟨P, ?_, ?_⟩
    · have e : B.subst (Fin.append Subst.id args) = B := by
        have : (Fin.append (Subst.id : Subst ζ 0 m m) args) = Subst.id := by
          funext v; simp
        rw [this, Expr.subst_id]
      rw [e]; exact hP
    · rw [Expr.apps_eq_self_of_zero rfl, Expr.apps_eq_self_of_zero rfl]; exact hf
  | snoc k T A ih =>
    intro K B P hP f f' hf args args' hargs
    have hP' : TyB2 E K Δ (Ctx.pi (.forallE A B) T) P := hP
    obtain ⟨R₀, hR₀, hr₀⟩ := ih (.forallE A B) hP' hf (fun i => args i.castSucc)
      (fun i => args' i.castSucc) (fun j => by
        obtain ⟨K', Q, hQ, hq⟩ := hargs j.castSucc
        refine ⟨K', Q, ?_, hq⟩
        have hlt : m + j.val < m + k := by have := j.isLt; omega
        rw [Ctx.entry_snoc_of_lt _ _ _ _ hlt] at hQ
        exact hQ)
    obtain ⟨K', Q, hQ, hq⟩ := hargs (Fin.last k)
    rw [Ctx.entry_snoc_self] at hQ
    have hQ' : TyB2 E K' Δ (A.subst (Fin.append Subst.id fun i : Fin k => args i.castSucc)) Q := by
      convert hQ using 3
      all_goals rfl
    have hR₀' : TyB2 E K Δ (.forallE (A.subst (Fin.append Subst.id fun i : Fin k => args i.castSucc))
        (B.subst (Subst.lift (Fin.append Subst.id fun i : Fin k => args i.castSucc)))) R₀ := hR₀
    obtain ⟨R, hR, hr⟩ := TyB2.app_rel' hE hΔ hR₀' hr₀ hQ' hq
    refine ⟨R, ?_, ?_⟩
    · rw [← subst_append_lift_inst]; exact hR
    · rw [Expr.apps_last f args, Expr.apps_last f' args']; exact hr

end

/-! ## The case type at a constructor without recursive fields -/

theorem wk_subst_eq {ℓ n m : Nat} (e : Expr ζ ℓ n) (σ : Subst ζ ℓ (n + 1) m) :
    e.wk.subst σ = e.subst (fun v => σ v.castSucc) := by
  unfold Expr.wk Expr.wkFrom
  rw [Expr.rename_subst]
  congr 1
  funext v
  simp [Subst.precomp]

theorem append_id_castSucc {ℓ n j : Nat} (τ : Fin (j + 1) → Expr ζ ℓ n) :
    (fun v : Fin (n + j) => Fin.append (Subst.id : Subst ζ ℓ n n) τ v.castSucc) =
      Fin.append Subst.id fun i : Fin j => τ i.castSucc := by
  funext v
  obtain ⟨v, hv⟩ := v
  by_cases h : v < n
  · simp [Fin.append, Fin.addCases, h]
  · simp [Fin.append, Fin.addCases, h]

/-- `liftN σ j` followed by the substitution of `j` arguments is the appended substitution. -/
theorem liftN_comp_append {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (j : Nat) (τ : Fin j → Expr ζ ℓ n),
      (σ.liftN j).comp (Fin.append Subst.id τ) = Fin.append σ τ
  | 0, τ => by
    funext v
    obtain ⟨v, hv⟩ := v
    have hv' : v < m := hv
    have hid : (Fin.append (Subst.id : Subst ζ ℓ n n) τ) = Subst.id := by
      funext w
      obtain ⟨w, hw⟩ := w
      have hw' : w < n := hw
      simp [Fin.append, Fin.addCases, hw']
    simp only [Subst.liftN, Subst.comp, hid, Expr.subst_id]
    simp [Fin.append, Fin.addCases, hv']
  | j + 1, τ => by
    funext (v : Fin (m + j + 1))
    induction v using Fin.lastCases with
    | last =>
      simp only [Subst.comp]
      rw [Subst.liftN_last]
      show Fin.append (Subst.id : Subst ζ ℓ n n) τ (Fin.last (n + j)) = _
      simp [Fin.append, Fin.addCases]
      congr 1
      ext
      simp
    | cast w =>
      simp only [Subst.comp, Subst.liftN, Subst.lift_castSucc]
      rw [wk_subst_eq]
      refine (congrArg (fun σ' => Expr.subst σ' (σ.liftN j w)) (append_id_castSucc τ)).trans ?_
      have := congrFun (liftN_comp_append σ j fun i => τ i.castSucc) w
      simp only [Subst.comp] at this
      rw [this]
      obtain ⟨w, hw⟩ := w
      by_cases h : w < m
      · simp [Fin.append, Fin.addCases, h]
      · simp [Fin.append, Fin.addCases, h]

/-- **The case type at a constructor without recursive fields**: a Π over the ordinary fields'
telescope, with the type of the ι-reduct at the bound fields as codomain. -/
theorem caseFnType_flat {ℓ n : Nat} {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hr : (ι.ctors s c).nrecFields = 0) :
    I.caseFnType η ls ps ms s c =
      Ctx.pi (I.iotaType η ls (fun q => (ps q).wkN (ι.ctors s c).nfields)
          (fun s' => (ms s').wkN (ι.ctors s c).nfields) s c
          (Expr.boundVars n (ι.ctors s c).nfields 0) (fun f => (Fin.cast hr f).elim0))
        ((I.ctors s c).ordinaryFieldTele η ls ps) := by
  have hN : n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields =
      n + (ι.ctors s c).nfields := by omega
  have h1 : I.caseTele η ls ps ms s c ≍ (I.ctors s c).ordinaryFieldTele η ls ps := by
    unfold Inductive.caseTele Ctor.fieldTele
    exact (tele_append_heq_left _ _ (by omega)).trans (tele_append_heq_left _ _ (by omega))
  have hps : CtorSig.caseParams (ι.ctors s c) ps ≍
      (fun q => (ps q).wkN (ι.ctors s c).nfields : Fin ι.nparams →
        Expr ζ ℓ (n + (ι.ctors s c).nfields)) := heq_fun_of_eq hN fun i => by
    simp only [CtorSig.caseParams, CtorSig.fieldParams]
    exact (wkN_heq_zero hr _).trans (wkN_heq_zero hr _)
  have hfd : CtorSig.caseOrdinary (ζ₁ := ζ) (ℓ := ℓ) (n := n) (ι.ctors s c) ≍
      (Expr.boundVars n (ι.ctors s c).nfields 0 : Fin (ι.ctors s c).nfields →
        Expr ζ ℓ (n + (ι.ctors s c).nfields + 0)) :=
    heq_fun_of_eq hN fun f => by
      simp only [CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.boundVars]
      exact (wkN_heq_zero hr _).trans ((wkN_heq_zero hr _).trans (var_heq (by omega) (by simp)))
  have hrc := heq_fin0 hr hN (CtorSig.caseRecursive (ζ₁ := ζ) (ℓ := ℓ) (n := n) (ι.ctors s c))
    (fun f => (Fin.cast hr f).elim0 : Fin (ι.ctors s c).nrecFields →
      Expr ζ ℓ (n + (ι.ctors s c).nfields))
  have hB : I.caseType η ls ps ms s c ≍ I.iotaType η ls (fun q => (ps q).wkN (ι.ctors s c).nfields)
      (fun s' => (ms s').wkN (ι.ctors s c).nfields) s c (Expr.boundVars n (ι.ctors s c).nfields 0)
      (fun f => (Fin.cast hr f).elim0) := by
    unfold Inductive.caseType Inductive.iotaType
    exact motiveResult_heq hN ((wkN_heq_zero hr _).trans (wkN_heq_zero hr _))
      (heq_fun_of_eq hN fun i => targetIndex_heq hN _ _ hps hfd i) (ctor_heq hN hps hfd hrc)
  unfold Inductive.caseFnType
  exact (ctxPi_heq hN hB h1 : _)

/-- The codomain of `caseFnType_flat` at fields `fds`: the motive at the constructor. -/
theorem iotaType_flat_subst {ℓ n : Nat} {ι : IndSig} (I : Inductive ζ ι)
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hi : ι.nindices s = 0) (hr : (ι.ctors s c).nrecFields = 0)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) :
    (I.iotaType η ls (fun q => (ps q).wkN (ι.ctors s c).nfields)
        (fun s' => (ms s').wkN (ι.ctors s c).nfields) s c
        (Expr.boundVars n (ι.ctors s c).nfields 0) (fun f => (Fin.cast hr f).elim0)).subst
        (Fin.append Subst.id fds) =
      .app (ms s) (.ctor η s c ls ps fds (fun f => (Fin.cast hr f).elim0)) := by
  unfold Inductive.iotaType Inductive.motiveResult
  rw [Expr.apps_eq_self_of_zero hi]
  simp only [Expr.subst]
  congr 1
  · exact wkN_subst_append _ _
  · congr 1
    · funext q; exact wkN_subst_append _ _
    · funext f
      simp [Expr.boundVars, Expr.subst, Fin.append_right]
    · funext f; exact (Fin.cast hr f).elim0

/-- The domains of the ordinary fields' telescope, instantiated by the earlier fields, are the
field types. -/
theorem entry_fieldTele_subst {E : Env ζ} {ι : IndSig} (η : Head ζ (.inductive ι)) {n : Nat}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n)
    (j : Fin (ι.ctors s c).nfields) :
    ((((E.get η).block.ctors s c).ordinaryFieldTele η ls ps).entry (p := n + j.val) (by omega)
        (by omega)).subst (Fin.append Subst.id fun i : Fin j.val => fds (i.castLE j.isLt.le)) =
      fieldTy E η s c ls ps fds j := by
  have h := ((E.get η).block.ctors s c).ordinaryFieldTeleAux_entry η ls ps
    (ι.ctors s c).nfields le_rfl j
  unfold Ctor.ordinaryFieldTele
  rw [h, Expr.subst_subst, liftN_comp_append]
  rfl

/-- ι at a constructor without recursive fields: the minor applied to the fields. -/
theorem iota_flat {E : Env ζ} {ℓ n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls ls₂ : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} (hr : (ι.ctors s c).nrecFields = 0) :
    E ⊢ .recr η s ls l ps ms mins is (.ctor η s c ls₂ ps₂ fds recFds) ⤳ₓ (mins s c).apps fds := by
  have h : E ⊢ .recr η s ls l ps ms mins is (.ctor η s c ls₂ ps₂ fds recFds) ⤳ₓ
      (E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds := .iota
  rwa [Inductive.iotaRhs, Expr.apps_eq_self_of_zero hr, Expr.apps_eq_self_of_zero hr] at h

/-- A constructor without recursive fields at the type `ind η s ls ps is` (no indices) is `≡` to
the constructor with the parameters `ps` and the same fields. -/
theorem ctor_flat_defeq {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} (hi : ι.nindices s = 0)
    (hr : (ι.ctors s c).nrecFields = 0)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hX : E[Γ] ⊢ .ctor η s c ls ps' fds recFds : .ind η s ls ps is) :
    E[Γ] ⊢ .ctor η s c ls ps' fds recFds ≡
      .ctor η s c ls ps fds (fun f => (Fin.cast hr f).elim0) : .ind η s ls ps is := by
  have ⟨psc, fdsc, _, hpsc, hfdsc, _, _, htc⟩ := Defeq.ctor_inv hX
  have ⟨_, htc_typed⟩ := htc.sort_uniq hE hΓ
  have hindSelf := Defeq.indDF (E := E) (η := η) (s := s) (ls := ls) (is₁ := is) (is₂ := is) hps
    (fun i => (Fin.cast hi i).elim0)
  obtain ⟨-, hpsInj, -⟩ := (htc_typed.retype hE hΓ hindSelf).ind_inj hE hΓ
  have hpsc' p := (hpsInj p).retype hE hΓ (hps p)
  have hpp : ∀ p, E[Γ] ⊢ ps p ≡ ps' p : (E.get η).block.paramType ls ps p := fun p =>
    (hpsc' p).trans ((hpsc p).retype hE hΓ (hpsc' p).right)
  have hcp : ∀ p, E[Γ] ⊢ psc p ≡ ps p : (E.get η).block.paramType ls psc p := fun p =>
    (hpsc' p).symm.retype hE hΓ (hpsc p).left
  have hB := (hE.entryWF η).block
  have hfld : ∀ f, E[Γ] ⊢ fds f ≡ fds f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)) := by
    intro f
    have hc := (hB.ctors s c).ordinaryFieldExpr_congr (fds₁ := fdsc) (fds₂ := fds) hB.params f
      hcp (fun g _ => hfdsc g)
    exact Defeq.defeqDF hc (hfdsc f).right
  have hctor := Defeq.ctorDF (E := E) (Γ := Γ) (η := η) (s := s) (c := c) (ls := ls)
    (ps₁ := ps) (ps₂ := ps') (fds₁ := fds) (fds₂ := fds)
    (recFds₁ := fun f => (Fin.cast hr f).elim0) (recFds₂ := recFds)
    (fieldLevels := fun f => (((E.get η).block.ctors s c).ordinary f).level{ls})
    (recFieldLevels := fun f => (Fin.cast hr f).elim0)
    hpp hfld (fun f => (Fin.cast hr f).elim0)
    (fun f => (hB.ctors s c).ordinaryFieldExpr_congr (fds₁ := fds) (fds₂ := fds) hB.params f hpp
      (fun g _ => hfld g))
    (fun f => (Fin.cast hr f).elim0)
    (Defeq.indDF hpp (fun i => (Fin.cast hi i).elim0))
  have heq : ((E.get η).block.ctors s c).targetIndex ls ps fds = is :=
    funext fun i => (Fin.cast hi i).elim0
  rw [heq] at hctor
  exact hctor.symm

/-- **Recursors at a sort without indices whose constructors have no recursive field**, of a
block of level other than `0` without structure constructor (`Option α`, `Sum α β`, `Prod`-like
blocks with several constructors), are valid for a motive not into `Prop`. A major that reduces
to a constructor makes the recursor reduce (ι) to the minor applied to the constructor's fields;
the minor is related at its case type, a Π over the fields' telescope (`caseFnType_flat`), so its
applications to the two majors' related fields are related (`TyB2.apps_rel`) at the motive
applied to the constructor, which the motive, related to itself, relates to the motive's result.
Neutral majors by reflection. -/
theorem recr_flat_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n}
    (hi : ι.nindices s = 0)
    (hflat : ∀ c, (ι.ctors s c).nrecFields = 0)
    (hns : ∀ c, ¬ (E₀.get η).block.IsStructure s c)
    (hl : (E₀.get η).block.level{ls} ≠ .zero)
    (hal : (E₀.get η).block.RecAllowed l)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihms : ∀ s, ValidP E p Γ (ms₁ s) (ms₂ s) ((E₀.get η).block.motiveType η ls ps₁ l s))
    (ihmins : ∀ s c, ValidP E p Γ (mins₁ s c) (mins₂ s c)
      ((E₀.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i))
    (ihmaj : ValidP E p Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (ihres : ValidP E p Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    ValidP E p Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  intro m Δ σ σ' hs
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  have hlevm : (E.get (η.map p.sigs)).block.level = (E₀.get η).block.level := by
    rw [hblk]; rfl
  have e1 : ∀ q, E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ ≡ ((ps₂ q).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ) q :=
    fun q => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihps q Δ σ σ' hs).typed_left
  have e2 : ∀ s, E[Δ] ⊢ ((ms₁ s).map p.sigs).subst σ ≡ ((ms₂ s).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.motiveType (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) l s :=
    fun s => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihms s Δ σ σ' hs).typed_left
  have e3 : ∀ s c, E[Δ] ⊢ ((mins₁ s c).map p.sigs).subst σ ≡ ((mins₂ s c).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.caseFnType (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) (fun s => ((ms₁ s).map p.sigs).subst σ) s c :=
    fun s c => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihmins s c Δ σ σ' hs).typed_left
  have e4 : ∀ i, E[Δ] ⊢ ((is₁ i).map p.sigs).subst σ ≡ ((is₂ i).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.indexType ls s (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) i :=
    fun i => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihis i Δ σ σ' hs).typed_left
  have e5 : E[Δ] ⊢ (maj₁.map p.sigs).subst σ ≡ (maj₂.map p.sigs).subst σ' :
      .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) := by
    simpa using (ihmaj Δ σ σ' hs).typed_left
  have e6 : E[Δ] ⊢ Inductive.motiveResult (((ms₁ s).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) ≡
      Inductive.motiveResult (((ms₂ s).map p.sigs).subst σ')
        (fun i => ((is₂ i).map p.sigs).subst σ') ((maj₂.map p.sigs).subst σ') : .sort l := by
    simpa using (ihres Δ σ σ' hs).typed_left
  have e0 : (E.get (η.map p.sigs)).block.RecAllowed l := by
    rw [hblk]; exact (Inductive.recAllowed_map _ _ _).mpr hal
  have D := Defeq.recrDF e0 e1 e2 e3 e4 e5 e6
  have hL := VOut2.left_refl hE hs.1 (ihres Δ σ σ' hs) (ihres Δ σ' σ' (hs.refl' hE))
  obtain ⟨hTT, hU, _⟩ := VOut2.sort_inv hE hs.1 hL
  obtain ⟨R, hR, hR'⟩ := hU.at_id hs.1
  refine ⟨_, R, hR, hR', ?_⟩
  simp only [Expr.map, Expr.subst, Inductive.motiveResult_map, Inductive.motiveResult_subst]
    at hR ⊢
  have happs : ∀ (X : Expr ζ 0 m) (ys : Fin (ι.nindices s) → Expr ζ 0 m), X.apps ys = X :=
    fun X ys => Expr.apps_eq_self_of_zero hi X ys
  have hT₁ : ∀ (X M : Expr ζ 0 m) (ys : Fin (ι.nindices s) → Expr ζ 0 m),
      Inductive.motiveResult X ys M = .app X M := fun X M ys => by
    simp only [Inductive.motiveResult, happs]
  simp only [Expr.apps_eq_self_of_zero hi] at hR
  have DR := D
  simp only [hT₁, happs] at DR
  -- the relation of the majors' type
  obtain ⟨Kq, Q, hQ, -, hMM⟩ := ihmaj Δ σ σ' hs
  simp only [Expr.map, Expr.subst] at hQ hMM
  have hIS : (fun i => ((is₁ i).map p.sigs).subst σ) = (fun i => (Fin.cast hi i).elim0) :=
    funext fun i => (Fin.cast hi i).elim0
  rw [hIS] at hQ e5
  -- the motive, related to itself
  obtain ⟨Km, Pm, hPm, -, hMS⟩ := VOut2.refl_left hE hs.1 (ihms s Δ σ σ' hs)
  simp only [Inductive.motiveType_map, Inductive.motiveType_subst] at hPm
  rw [motiveType_noIdx _ _ _ _ _ _ hi] at hPm
  have hhind : E[Δ] ⊢ .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
      (fun i => (Fin.cast hi i).elim0) : .sort (E.get (η.map p.sigs)).block.level{ls} :=
    Defeq.indDF (fun q => (e1 q).left) (fun i => (Fin.cast hi i).elim0)
  have hQ0 := hQ
  rw [TyB2_eq] at hQ0
  cases hQ0 with
  | prop hTp hP =>
    have hl0 : (E.get (η.map p.sigs)).block.level{ls} = .zero := (sort_uniq hE hs.1 hTp hhind).symm
    exact absurd (by rw [← hlevm]; exact hl0) hl
  | ne _ _ hTe he _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ne he) .refl hTe
    subst this; cases he
  | univ l' hl' _ hTs _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.sort l') .refl hTs
    cases this
  | pi PA PB _ _ hTp _ _ _ _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) .refl hTp
    cases this
  | struct hst PF hps hl' hT hTi hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    rename_i c
    rw [hblk] at hst
    exact absurd ⟨hst.sort_unique, hst.ctor_unique, hst.no_indices, hst.no_recursive,
      (Inductive.largeElim_map _ _).mp hst.largeElim⟩ (hns c)
  | ind PF hns' hl' hT hTi hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    obtain ⟨-, hIE⟩ := (hP _ _).1 hMM
    have hstk : ∀ {k : Nat} (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 k),
        StuckMin E (η.map p.sigs) s ls mins := fun _ c h => (hns' s c h).elim
    cases hIE with
    | @ctor _ _ _ c qs₁ qs₂ fds fds' rfs rfs' h1 h2 hff hfr _ _ =>
      have hr0 := hflat c
      have hM₁c := WHRedXS.defeq hE hs.1 h1 e5.left
      have hXc := ctor_flat_defeq hE hs.1 hi hr0 (fun q => (e1 q).left) hM₁c.right
      have hq := (hP _ _).2 ⟨hM₁c.trans hXc, .ctor h1 .refl hff hff
        (fun f => (Fin.cast hr0 f).elim0) (fun f => (Fin.cast hr0 f).elim0)⟩
      -- the motive at the major and at the constructor
      have happ := TyB2.app_rel hE hs.1 hPm hMS hQ hq
        (tyB2_sort (K := lev l + 1) l (Nat.lt_succ_self _))
      obtain ⟨-, hUn, -⟩ := happ
      obtain ⟨P', hP1, hP2⟩ := hUn.at_id hs.1
      have eR : R = P' := TyB2.det_eq hE hR hP1 hs.1
      -- the minor at its case type, applied to the fields
      obtain ⟨Kc, Pc, hPc, -, hmins⟩ := ihmins s c Δ σ σ' hs
      simp only [Inductive.caseFnType_map, Inductive.caseFnType_subst] at hPc
      rw [caseFnType_flat _ _ _ _ _ _ _ hr0] at hPc
      obtain ⟨R', hR', hr'⟩ := TyB2.apps_rel hE hs.1 _ _ hPc hmins fds fds' (fun j => by
        have hA0 := hF Δ Ren.id (TRen.id hs.1) s c j fds (fun g _ => hff g)
        simp only [ren_id_eq] at hA0
        refine ⟨Kq, _, ?_, hfr j⟩
        rw [← hblk, entry_fieldTele_subst]
        rw [TyB2_eq]
        exact hA0)
      rw [iotaType_flat_subst _ _ _ _ _ _ _ hi hr0] at hR'
      have eR' : R' = P' := TyB2.det_eq hE hR' hP2 hs.1
      exact TyB2.head2 hE hR hs.1
        ((WHRedXS.recr ⟨hstk _, c.pos⟩ h1).tail (iota_flat hr0)) DR.left
        ((WHRedXS.recr ⟨hstk _, c.pos⟩ h2).tail (iota_flat hr0)) DR.right
        (by rw [eR, ← eR']; exact hr')
    | ne hn =>
      exact TyB2.reflect hE hR hs.1 DR (NeRX.recr hE hs.1 (hstk _) (hstk _)
        (fun q => ⟨_, e1 q⟩) (fun s => ⟨_, e2 s⟩) (fun s c => ⟨_, e3 s c⟩) (fun i => ⟨_, e4 i⟩)
        e5 hn)

end NaturalModel.Norm
