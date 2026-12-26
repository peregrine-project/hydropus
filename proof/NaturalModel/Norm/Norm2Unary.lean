import MetaleanExt.Compat.Syntax.MotiveResult
import NaturalModel.Norm.Norm2Nullary
import MetaleanExt.Compat.Typing.Inversion

/-!
# The case type at a constructor with one field

`caseFnType_unary`: at a constructor with one ordinary field and no recursive field, the case
type of the recursor is a Π over the field's type, whose codomain is the type of the ι-reduct at
the bound field.
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation

variable {ζ ζ₀ : Sigs}

theorem tele_append_heq_left {T : Nat → Type u} {a b c : Nat} (Γ : Tele T a b) (Δ : Tele T b c)
    (h : c = b) : Γ ++ Δ ≍ Γ := by
  subst h
  rw [eq_of_heq (Tele.heq_nil Δ le_rfl), Tele.append_nil]

theorem tele_one {T : Nat → Type u} {a b : Nat} (Δ : Tele T a b) (h : b = a + 1) :
    ∃ A : T a, Δ ≍ (Tele.snoc Tele.nil A : Tele T a (a + 1)) := by
  subst h
  cases Δ with
  | snoc Δ' A =>
    obtain rfl := eq_of_heq (Tele.heq_nil Δ' le_rfl)
    exact ⟨A, HEq.rfl⟩

theorem entry_of_heq_one {ℓ a b : Nat} (Δ : Ctx ζ ℓ a b) (A : Expr ζ ℓ a) (h : b = a + 1)
    (hΔ : Δ ≍ ((Tele.nil : Ctx ζ ℓ a a).snoc A)) (h1 : a ≤ a) (h2 : a < b) :
    Δ.entry h1 h2 = A := by
  subst h
  obtain rfl := eq_of_heq hΔ
  exact Ctx.entry_snoc_self _ _ _ _

theorem wkN_heq_of_eq {ℓ n k k' : Nat} (h : k = k') (e : Expr ζ ℓ n) : e.wkN k ≍ e.wkN k' := by
  subst h
  rfl

theorem var_heq {ℓ N N' : Nat} (h : N = N') {v : Fin N} {v' : Fin N'} (hv : v.val = v'.val) :
    (Expr.var v : Expr ζ ℓ N) ≍ (Expr.var v' : Expr ζ ℓ N') := by
  subst h
  obtain rfl := Fin.ext hv
  rfl

/-- **The case type at a constructor with one field and no recursive field**: a Π over the
field's type (at the parameters), with the type of the ι-reduct at the bound field as
codomain. -/
theorem caseFnType_unary {ℓ n : Nat} {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hf : (ι.ctors s c).nfields = 1) (hr : (ι.ctors s c).nrecFields = 0) :
    I.caseFnType η ls ps ms s c =
      .forallE (((I.ctors s c).ordinary ⟨0, by omega⟩).type{ls}.subst (Subst.liftN ps 0))
        (I.iotaType η ls (fun q => (ps q).wkN 1) (fun s => (ms s).wkN 1) s c
          (fun _ => .var (Fin.last n)) (fun f => (Fin.cast hr f).elim0)) := by
  have hN : n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields =
      n + 1 := by omega
  -- the telescope: the ordinary field's telescope, of length one
  have h1 : I.caseTele η ls ps ms s c ≍ (I.ctors s c).ordinaryFieldTele η ls ps := by
    unfold Inductive.caseTele Ctor.fieldTele
    exact (tele_append_heq_left _ _ (by omega)).trans (tele_append_heq_left _ _ (by omega))
  obtain ⟨A, hA⟩ := tele_one ((I.ctors s c).ordinaryFieldTele η ls ps) (by omega)
  have hentry := (I.ctors s c).ordinaryFieldTeleAux_entry η ls ps (ι.ctors s c).nfields le_rfl
    ⟨0, by omega⟩
  have hAe : A = ((I.ctors s c).ordinary ⟨0, by omega⟩).type{ls}.subst (Subst.liftN ps 0) :=
    (entry_of_heq_one _ A (by omega) hA (by omega) (by omega)).symm.trans hentry
  rw [hAe] at hA
  -- the codomain
  have hps : CtorSig.caseParams (ι.ctors s c) ps ≍ (fun q => (ps q).wkN 1 : Fin ι.nparams →
      Expr ζ ℓ (n + 1)) := heq_fun_of_eq hN fun i => by
    simp only [CtorSig.caseParams, CtorSig.fieldParams]
    exact (wkN_heq_zero hr _).trans ((wkN_heq_zero hr _).trans (wkN_heq_of_eq hf _))
  have hfd : CtorSig.caseOrdinary (ζ₁ := ζ) (ℓ := ℓ) (n := n) (ι.ctors s c) ≍
      (fun _ => .var (Fin.last n) : Fin (ι.ctors s c).nfields → Expr ζ ℓ (n + 1)) :=
    heq_fun_of_eq hN fun f => by
      simp only [CtorSig.caseOrdinary, CtorSig.fieldOrdinary]
      refine (wkN_heq_zero hr _).trans ((wkN_heq_zero hr _).trans (var_heq (by omega) ?_))
      have := f.isLt
      simp only [Fin.natAdd, Fin.val_last]
      omega
  have hrc := heq_fin0 hr hN (CtorSig.caseRecursive (ζ₁ := ζ) (ℓ := ℓ) (n := n) (ι.ctors s c))
    (fun f => (Fin.cast hr f).elim0 : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ (n + 1))
  have hB : I.caseType η ls ps ms s c ≍ I.iotaType η ls (fun q => (ps q).wkN 1)
      (fun s => (ms s).wkN 1) s c (fun _ => .var (Fin.last n)) (fun f => (Fin.cast hr f).elim0) := by
    unfold Inductive.caseType Inductive.iotaType
    exact motiveResult_heq hN
      ((wkN_heq_zero hr _).trans ((wkN_heq_zero hr _).trans (wkN_heq_of_eq hf _)))
      (heq_fun_of_eq hN fun i => targetIndex_heq hN _ _ hps hfd i) (ctor_heq hN hps hfd hrc)
  unfold Inductive.caseFnType
  exact (ctxPi_heq hN hB (h1.trans hA) : _)

theorem apps_eq_app_of_one {ℓ n k : Nat} (hk : k = 1) (X : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) :
    X.apps args = .app X (args ⟨0, by omega⟩) := by
  subst hk
  rfl

/-- ι at a constructor with one field and no recursive field: the minor applied to the field. -/
theorem iota_unary {E : Env ζ} {ℓ n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls ls₂ : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hf : (ι.ctors s c).nfields = 1) (hr : (ι.ctors s c).nrecFields = 0) :
    E ⊢ .recr η s ls l ps ms mins is (.ctor η s c ls₂ ps₂ fds recFds) ⤳ₓ
      .app (mins s c) (fds ⟨0, by omega⟩) := by
  have h : E ⊢ .recr η s ls l ps ms mins is (.ctor η s c ls₂ ps₂ fds recFds) ⤳ₓ
      (E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds := .iota
  rwa [Inductive.iotaRhs, apps_eq_app_of_one hf, Expr.apps_eq_self_of_zero hr,
    Expr.apps_eq_self_of_zero hr] at h

/-- The codomain of `caseFnType_unary` at a field `a`: the motive at the constructor. -/
theorem iotaType_unary_inst {ℓ n : Nat} {ι : IndSig} (I : Inductive ζ ι)
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hi : ι.nindices s = 0) (hr : (ι.ctors s c).nrecFields = 0) (a : Expr ζ ℓ n) :
    (I.iotaType η ls (fun q => (ps q).wkN 1) (fun s => (ms s).wkN 1) s c
        (fun _ => .var (Fin.last n)) (fun f => (Fin.cast hr f).elim0)).inst a =
      .app (ms s) (.ctor η s c ls ps (fun _ => a) (fun f => (Fin.cast hr f).elim0)) := by
  unfold Inductive.iotaType Inductive.motiveResult
  rw [Expr.apps_eq_self_of_zero hi]
  unfold Expr.inst
  simp only [Expr.subst]
  congr 1
  · exact Expr.inst_wk (ms s) a
  · congr 1
    · funext q; exact Expr.inst_wk (ps q) a
    · funext f; simp only [Subst.extend_last]
    · funext f; exact (Fin.cast hr f).elim0

theorem fieldTy_zero_eq {E : Env ζ} {ι : IndSig} (η : Head ζ (.inductive ι)) {n : Nat}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n)
    (h : 0 < (ι.ctors s c).nfields) :
    fieldTy E η s c ls ps fds ⟨0, h⟩ =
      (((E.get η).block.ctors s c).ordinary ⟨0, h⟩).type{ls}.subst (Subst.liftN ps 0) := by
  unfold fieldTy
  congr 1
  funext v
  obtain ⟨v, hv⟩ := v
  have hv' : v < ι.nparams := hv
  simp [Fin.append, Fin.addCases, Subst.liftN, hv']

/-- A constructor with at most one field and no recursive field at the type `ind η s ls ps is`
(no indices) is `≡` to the constructor with the parameters `ps` and the same fields. -/
theorem ctor_fields_defeq {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} (hi : ι.nindices s = 0)
    (hr : (ι.ctors s c).nrecFields = 0) (hf : (ι.ctors s c).nfields ≤ 1)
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
  have hnone : ∀ f g : Fin (ι.ctors s c).nfields, ¬ g < f := fun f g hg => by
    have := f.isLt; have := g.isLt; have := Fin.lt_def.mp hg; omega
  have hfld : ∀ f, E[Γ] ⊢ fds f ≡ fds f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)) := by
    intro f
    have hc := (hB.ctors s c).ordinaryFieldExpr_congr (fds₁ := fdsc) (fds₂ := fds) hB.params f
      hcp (fun g hg => absurd hg (hnone f g))
    exact Defeq.defeqDF hc (hfdsc f).right
  have hctor := Defeq.ctorDF (E := E) (Γ := Γ) (η := η) (s := s) (c := c) (ls := ls)
    (ps₁ := ps) (ps₂ := ps') (fds₁ := fds) (fds₂ := fds)
    (recFds₁ := fun f => (Fin.cast hr f).elim0) (recFds₂ := recFds)
    (fieldLevels := fun f => (((E.get η).block.ctors s c).ordinary f).level{ls})
    (recFieldLevels := fun f => (Fin.cast hr f).elim0)
    hpp hfld (fun f => (Fin.cast hr f).elim0)
    (fun f => (hB.ctors s c).ordinaryFieldExpr_congr (fds₁ := fds) (fds₂ := fds) hB.params f hpp
      (fun g hg => absurd hg (hnone f g)))
    (fun f => (Fin.cast hr f).elim0)
    (Defeq.indDF hpp (fun i => (Fin.cast hi i).elim0))
  have heq : ((E.get η).block.ctors s c).targetIndex ls ps fds = is :=
    funext fun i => (Fin.cast hi i).elim0
  rw [heq] at hctor
  exact hctor.symm

/-- **Recursors at a sort without indices whose constructors have at most one field and no
recursive field**, of a block of level other than `0` without structure constructor (`Option α`,
`Sum α β`, `OptNat`), are valid for a motive not into `Prop`. A major that reduces to a
constructor makes the recursor reduce (ι) to the minor applied to the constructor's field (or to
the minor); the minor is related at its case type, a Π over the field (`caseFnType_unary`), so
its applications to the two majors' related fields are related at the motive applied to the
constructor, which the motive, related to itself, relates to the motive's result. Neutral majors
by reflection. -/
theorem recr_unary_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n}
    (hi : ι.nindices s = 0)
    (hfew : ∀ c, (ι.ctors s c).nfields ≤ 1 ∧ (ι.ctors s c).nrecFields = 0)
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
      have hr0 := (hfew c).2
      have hM₁c := WHRedXS.defeq hE hs.1 h1 e5.left
      have hXc := ctor_fields_defeq hE hs.1 hi hr0 (hfew c).1 (fun q => (e1 q).left) hM₁c.right
      have hq := (hP _ _).2 ⟨hM₁c.trans hXc, .ctor h1 .refl hff hff
        (fun f => (Fin.cast hr0 f).elim0) (fun f => (Fin.cast hr0 f).elim0)⟩
      -- the motive at the major and at the constructor
      have happ := TyB2.app_rel hE hs.1 hPm hMS hQ hq
        (tyB2_sort (K := lev l + 1) l (Nat.lt_succ_self _))
      obtain ⟨-, hUn, -⟩ := happ
      obtain ⟨P', hP1, hP2⟩ := hUn.at_id hs.1
      have eR : R = P' := TyB2.det_eq hE hR hP1 hs.1
      obtain ⟨Kc, Pc, hPc, -, hmins⟩ := ihmins s c Δ σ σ' hs
      simp only [Inductive.caseFnType_map, Inductive.caseFnType_subst] at hPc
      by_cases hf0 : (ι.ctors s c).nfields = 0
      · rw [caseFnType_nullary _ _ _ _ _ _ _ hf0 hr0, Inductive.iotaType, hT₁] at hPc
        have hX0 : (fun f => (Fin.cast hf0 f).elim0 : Fin (ι.ctors s c).nfields → Expr ζ 0 m) =
            fds := funext fun f => (Fin.cast hf0 f).elim0
        rw [hX0] at hPc
        have ePc : Pc = P' := TyB2.det_eq hE hPc hP2 hs.1
        exact TyB2.head2 hE hR hs.1
          ((WHRedXS.recr ⟨hstk _, c.pos⟩ h1).tail (iota_nullary hf0 hr0)) DR.left
          ((WHRedXS.recr ⟨hstk _, c.pos⟩ h2).tail (iota_nullary hf0 hr0)) DR.right
          (by rw [eR, ← ePc]; exact hmins)
      · have hf1 : (ι.ctors s c).nfields = 1 := by have := (hfew c).1; omega
        rw [caseFnType_unary _ _ _ _ _ _ _ hf1 hr0] at hPc
        have hf0' : 0 < (ι.ctors s c).nfields := by omega
        -- the field relation at the field's type
        have hA0 := hF Δ Ren.id (TRen.id hs.1) s c ⟨0, hf0'⟩ fds
          (fun g hg => absurd hg (Nat.not_lt_zero _))
        rw [fieldTy_zero_eq] at hA0
        simp only [ren_id_eq] at hA0
        rw [hblk] at hA0
        have hA : TyB2 E Kq Δ ((((Inductive.map p.sigs (E₀.get η).block).ctors s c).ordinary
            ⟨0, hf0'⟩).type{ls}.subst
              (Subst.liftN (fun i => ((ps₁ i).map p.sigs).subst σ) 0))
            (PF Δ Ren.id s c fds ⟨0, hf0'⟩) := by
          rw [TyB2_eq]; exact hA0
        -- the codomain at the field: the motive at the constructor
        have hB : TyB2 E (lev l) Δ
            (((Inductive.map p.sigs (E₀.get η).block).iotaType (η.map p.sigs) ls
              (fun q => (((ps₁ q).map p.sigs).subst σ).wkN 1)
              (fun s => (((ms₁ s).map p.sigs).subst σ).wkN 1) s c
              (fun _ => .var (Fin.last m)) (fun f => (Fin.cast hr0 f).elim0)).inst
              (fds ⟨0, hf0'⟩)) P' := by
          rw [iotaType_unary_inst _ _ _ _ _ _ _ hi hr0]
          have hfds : (fun _ => fds ⟨0, hf0'⟩ : Fin (ι.ctors s c).nfields → Expr ζ 0 m) = fds :=
            funext fun f => congrArg fds (Fin.ext (by have := f.isLt; simp; omega))
          rw [hfds]
          exact hP2
        have hres := TyB2.app_rel hE hs.1 hPc hmins hA (hfr ⟨0, hf0'⟩) hB
        exact TyB2.head2 hE hR hs.1
          ((WHRedXS.recr ⟨hstk _, c.pos⟩ h1).tail (iota_unary hf1 hr0)) DR.left
          ((WHRedXS.recr ⟨hstk _, c.pos⟩ h2).tail (iota_unary hf1 hr0)) DR.right
          (by rw [eR]; exact hres)
    | ne hn =>
      exact TyB2.reflect hE hR hs.1 DR (NeRX.recr hE hs.1 (hstk _) (hstk _)
        (fun q => ⟨_, e1 q⟩) (fun s => ⟨_, e2 s⟩) (fun s c => ⟨_, e3 s c⟩) (fun i => ⟨_, e4 i⟩)
        e5 hn)

end NaturalModel.Norm
