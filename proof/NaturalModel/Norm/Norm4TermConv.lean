import NaturalModel.Norm.Norm4Term

/-!
# Termination on convertible pairs is false beyond the level fuel

Over the environment `[f : Sort (N + 2) → Type := λ _. Prop]` at closed levels, the two
applications `f (Π (_ : Sort N). Sort (N + 1))` and `f (Π (_ : Sort (N + 1)). Sort (N + 1))`
(`N` one beyond con-leche's level fuel) are convertible (both reduce to `Prop`), and the run of
`isDefEqCore` on them does not answer: con-leche's lazy δ compares the arguments of two
applications of one regular definition before unfolding it (`defeqSpine`), and that comparison
is the one of `not_conLecheTerm`, an exhausted level comparison.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-- The name `f`. -/
def nameF : ConLeche.Name := .str .anonymous "f"

/-- `f : Sort c → Type` (con-leche). -/
def cvF (c : Nat) : ConLeche.ConstantVal :=
  ⟨nameF, [], .forallE (.sort (numL c)) (.sort (.succ .zero))⟩

/-- `λ _. Prop` (con-leche). -/
def valF (c : Nat) : CExpr := .lam (.sort (numL c)) (.sort .zero)

/-- Con-leche's environment `[f : Sort c → Type := λ _. Prop]`, a regular definition. -/
def envF (c : Nat) : ConLeche.Env :=
  ⟨[.defnInfo (cvF c) (valF c) (.regular 1)], []⟩

/-- `Π (_ : Sort a). Sort b` (con-leche). -/
abbrev piC (a b : Nat) : CExpr := .forallE (.sort (numL a)) (.sort (numL b))

theorem find_envF (c : Nat) :
    (envF c).find? nameF = some (.defnInfo (cvF c) (valF c) (.regular 1)) := rfl

theorem whnfCore_constF (c : Nat) (cc : Bool) :
    (ConLeche.pureFns .verified false (envF c)).whnfCore cc 0 (.const nameF List.nil) =
      .ok (.const nameF List.nil) := by
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rfl

theorem whnfCore_fApp {a b c : Nat} (cc : Bool) :
    (ConLeche.pureFns .verified false (envF c)).whnfCore cc 0
      (.app (.const nameF List.nil) (piC a b)) = .ok (.app (.const nameF List.nil) (piC a b)) := by
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  simp [ConLeche.whnfCoreBody, whnfCore_constF, ConLeche.iotaRec, except_ok_bind,
    ConLeche.Expr.getAppFn, find_envF]
  rfl

theorem isDefEqCore_fApp_none {a b c : Nat} (hab : a ≠ b)
    (hnone : ConLeche.Level.isEquiv (numL a) (numL b) = none) (r : Bool) :
    ConLeche.isDefEqCore .verified false (envF c) 0 (.app (.const nameF List.nil) (piC a b))
      (.app (.const nameF List.nil) (piC b b)) ≠ .ok r := by
  obtain ⟨e, he⟩ := except_error_of_ne
    (isDefEqCore_pi_numL_none (env := envF c) (d := 0) hab hnone)
  have hne : numL a ≠ numL b := fun h => hab (numL_inj h)
  have hpi : piC a b ≠ piC b b := fun h =>
    hne (ConLeche.Expr.sort.inj (ConLeche.Expr.forallE.inj h).1)
  have hb : (ConLeche.Expr.app (.const nameF List.nil) (piC a b) ==
      ConLeche.Expr.app (.const nameF List.nil) (piC b b)) = false :=
    beq_eq_false_iff_ne.mpr fun h => hpi (ConLeche.Expr.app.inj h).2
  rw [ConLeche.isDefEqCore_unfold]
  have hfind := find_envF c
  simp only [ConLeche.defeqBody, hb]
  simp [ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.Expr.getAppFn, ConLeche.Expr.hasFvar,
    hfind, ConLeche.defeqLazy, ConLeche.quickDefEq, hb, ConLeche.propIrrel, ConLeche.notProofFast,
    ConLeche.proofPW, ConLeche.headProofPW, ConLeche.ConstantInfo.toConstantVal, cvF,
    ConLeche.typeSortPW, ConLeche.typeSortPWGo, ConLeche.Level.substPW, ConLeche.PropWhen.isProp,
    ConLeche.PropWhen.bindZ, whnfCore_fApp, except_ok_bind, hne]
  obtain ⟨k, hk⟩ := defeqLoopFuel_succ
  have hns : nameF ≠ ConLeche.natSuccName := by decide
  simp [hk, hns, ConLeche.lazyDeltaReduction, ConLeche.defeqOffset, ConLeche.Expr.isNatZero,
    ConLeche.Expr.isLit, ConLeche.Expr.natPred?, ConLeche.Expr.hasFvar, ConLeche.reduceNat,
    ConLeche.Expr.getAppFn, find_envF, ConLeche.lazyDeltaStep, ConLeche.unfoldableHead,
    ConLeche.headHint, ConLeche.ReducibilityHint.lt, ConLeche.ReducibilityHint.sameRegular,
    ConLeche.sameConstHeads, ConLeche.defeqSpine, ConLeche.Expr.getAppArgs, cvF,
    ConLeche.Level.isEquivList, ConLeche.defEqList, pureFns_defeq, he]
  exact fun h => nomatch h

/-! ## Metalean's side -/

/-- `Sort c → Type` (Metalean). -/
abbrev tF {ζ : Sigs} {ℓ n : Nat} (c : Nat) : Expr ζ ℓ n := .forallE (.sort (numM c)) (.sort (.succ .zero))

/-- `λ _. Prop` (Metalean). -/
abbrev eF {ζ : Sigs} {ℓ n : Nat} (c : Nat) : Expr ζ ℓ n := .lam (.sort (numM c)) (.sort .zero)

/-- Metalean's environment `[f : Sort c → Type := λ _. Prop]`. -/
abbrev envFM (c : Nat) : Env ((Sigs.nil).snoc (.const .def 0)) :=
  (Env.nil : Env .nil).snoc (.def (tF c) (eF c))

theorem tF_typed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (c : Nat) :
    E[Γ] ⊢ (tF c : Expr ζ ℓ n) : .sort (.imax (.succ (numM c)) (.succ (.succ .zero))) :=
  .forallEDF Defeq.sortDF Defeq.sortDF Defeq.sortDF

theorem eF_typed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (c : Nat) :
    E[Γ] ⊢ (eF c : Expr ζ ℓ n) : tF c :=
  .lamDF Defeq.sortDF Defeq.sortDF Defeq.sortDF Defeq.sortDF Defeq.sortDF

theorem envFM_wf (c : Nat) : EnvWF (envFM c) :=
  .snoc .nil (.def ⟨_, tF_typed c⟩ (eF_typed c))

/-- The bindings of `[f]`. -/
abbrev bindsF : CBinds ((Sigs.nil).snoc (.const .def 0)) := extendBinds (CBinds.empty .nil) nameF 0

theorem envCorr_F (c : Nat) (lps : LvCtx) : EnvCorr (envFM c) bindsF lps (envF c) :=
  envCorr_defn (E := (Env.nil : Env .nil)) (B := CBinds.empty .nil) (env := ConLeche.Env.empty)
    (fun lps => envCorr_empty lps) (cv := cvF c) (value := valF c) (hint := .regular 1) rfl
    (L₀ := .ofNames []) (LvCtx.ofNames_reads []) (t := tF c) (e := eF c) (t' := tF c) (e' := eF c)
    (.forallE (.sort le_rfl (trL_numL _ c)) (.sort (by omega) rfl))
    (.lam (.sort le_rfl (trL_numL _ c)) (.sort (by omega) rfl)) (tF_typed c) (eF_typed c) lps

theorem inst_numM : ∀ k, Level.inst (Fin.elim0 : Fin 0 → Level 0) (numM k : Level 0) = numM k
  | 0 => Level.inst_zero _
  | k + 1 => (Level.inst_succ (Fin.elim0) (numM k)).trans (congrArg Level.succ (inst_numM k))

theorem wkClosed_tF {ζ : Sigs} {ℓ : Nat} (c : Nat) :
    ∀ {n : Nat}, (tF c : Expr ζ ℓ 0).wkClosed (n := n) = (tF c : Expr ζ ℓ n)
  | 0 => rfl
  | n + 1 => by
    show (Expr.wkClosed (tF c) (n := n)).wk = _
    rw [wkClosed_tF c]
    simp [Expr.wk, Expr.wkFrom]

theorem wkClosed_eF {ζ : Sigs} {ℓ : Nat} (c : Nat) :
    ∀ {n : Nat}, (eF c : Expr ζ ℓ 0).wkClosed (n := n) = (eF c : Expr ζ ℓ n)
  | 0 => rfl
  | n + 1 => by
    show (Expr.wkClosed (eF c) (n := n)).wk = _
    rw [wkClosed_eF c]
    simp [Expr.wk, Expr.wkFrom]

theorem constType_F {n : Nat} (c : Nat) :
    (InstLevel.inst (Fin.elim0 : Fin 0 → Level 0) ((envFM c).get Head.here).constType).wkClosed =
      (tF c : Expr _ 0 n) := by
  simp [Env.get, InstLevel.inst, Entry.map, Entry.constType, Expr.instL, Expr.map, inst_numM]
  have h1 : Level.inst (Fin.elim0 : Fin 0 → Level 0) (Level.zero.succ : Level 0) = Level.zero.succ :=
    inst_numM 1
  rw [h1]
  exact wkClosed_tF c

theorem defValue_F {n : Nat} (c : Nat) :
    (InstLevel.inst (Fin.elim0 : Fin 0 → Level 0) ((envFM c).get Head.here).defValue).wkClosed =
      (eF c : Expr _ 0 n) := by
  simp [Env.get, InstLevel.inst, Entry.map, Entry.defValue, Expr.instL, Expr.map, inst_numM]
  have h1 : Level.inst (Fin.elim0 : Fin 0 → Level 0) (Level.zero : Level 0) = Level.zero :=
    inst_numM 0
  rw [h1]
  exact wkClosed_eF c

/-- The constant `f` (Metalean), at the empty level vector. -/
abbrev fM {n : Nat} : Expr ((Sigs.nil).snoc (.const .def 0)) 0 n :=
  (Expr.const Head.here (Fin.elim0 : Fin 0 → Level 0)).wkClosed

theorem fM_typed {n : Nat} {Γ : Ctx ((Sigs.nil).snoc (.const .def 0)) 0 0 n} (c : Nat) :
    (envFM c)[Γ] ⊢ (fM : Expr _ 0 n) : tF c := by
  have h := Defeq.constDF (E := envFM c) (Γ := Γ) (η := Head.here)
    (ls := (Fin.elim0 : Fin 0 → Level 0)) (by rw [constType_F]; exact tF_typed c)
  rw [constType_F] at h
  simpa [fM] using h

theorem fM_delta {n : Nat} {Γ : Ctx ((Sigs.nil).snoc (.const .def 0)) 0 0 n} (c : Nat) :
    (envFM c)[Γ] ⊢ (fM : Expr _ 0 n) ≡ eF c : tF c := by
  have h := Defeq.delta (E := envFM c) (Γ := Γ) (η := Head.here)
    (ls := (Fin.elim0 : Fin 0 → Level 0)) (by rw [constType_F]; exact tF_typed c)
    (by rw [constType_F, defValue_F]; exact eF_typed c)
  rw [constType_F, defValue_F] at h
  simpa [fM] using h

/-- `Π (_ : Sort a). Sort b` (Metalean). -/
abbrev piM {ζ : Sigs} {ℓ n : Nat} (a b : Nat) : Expr ζ ℓ n := .forallE (.sort (numM a)) (.sort (numM b))

theorem fApp_typed {a b : Nat} (hab : a ≤ b) {n : Nat}
    {Γ : Ctx ((Sigs.nil).snoc (.const .def 0)) 0 0 n} :
    (envFM (b + 1))[Γ] ⊢ (.app fM (piM a b) : Expr _ 0 n) : .sort (.succ .zero) := by
  have h := Defeq.appDF (E := envFM (b + 1)) (Γ := Γ) (t := .sort (numM (b + 1)))
    (t' := .sort (.succ .zero)) Defeq.sortDF Defeq.sortDF (fM_typed _) (piNum_typed hab)
    (by simp only [Expr.inst]; exact Defeq.sortDF)
  simpa [Expr.inst, Expr.subst] using h

theorem fApp_prop {a b : Nat} (hab : a ≤ b) {n : Nat}
    {Γ : Ctx ((Sigs.nil).snoc (.const .def 0)) 0 0 n} :
    (envFM (b + 1))[Γ] ⊢ (.app fM (piM a b) : Expr _ 0 n) ≡ .sort .zero : .sort (.succ .zero) := by
  have h1 : (envFM (b + 1))[Γ] ⊢ (.app fM (piM a b) : Expr _ 0 n) ≡ .app (eF (b + 1)) (piM a b) :
      .sort (.succ .zero) := by
    have h := Defeq.appDF (E := envFM (b + 1)) (Γ := Γ) (t := .sort (numM (b + 1)))
      (t' := .sort (.succ .zero)) Defeq.sortDF Defeq.sortDF (fM_delta _) (piNum_typed hab)
      (by simp only [Expr.inst]; exact Defeq.sortDF)
    simpa [Expr.inst, Expr.subst] using h
  have h2 : (envFM (b + 1))[Γ] ⊢ (.app (eF (b + 1)) (piM a b) : Expr _ 0 n) ≡ .sort .zero :
      .sort (.succ .zero) := by
    have h := Defeq.beta (E := envFM (b + 1)) (Γ := Γ) (t := .sort (numM (b + 1)))
      (t' := .sort (.succ .zero)) (e' := .sort .zero) Defeq.sortDF Defeq.sortDF Defeq.sortDF
      (piNum_typed hab) (by simp only [Expr.inst]; exact Defeq.sortDF)
      (by simp only [Expr.inst]; exact Defeq.sortDF)
    simpa [Expr.inst, Expr.subst] using h
  exact h1.trans h2

theorem trX_fApp {a b : Nat} :
    TrX bindsF (.ofNames []) 0 0 (.app (.const nameF List.nil) (piC a b)) (.app fM (piM a b)) := by
  have hB : bindsF.const nameF = some (newHead _ 0) := by simp [bindsF, extendBinds]
  have hL : TrLs (.ofNames []) List.nil (newHead ((Sigs.nil)) 0).nl =
      some (Fin.elim0 : Fin 0 → Level 0) := by
    simp only [TrLs, List.mapM_nil]
    show (if h : ([] : List (Level 0)).length = 0 then some fun i : Fin 0 => ([] : List (Level 0))[i.val]
      else none) = _
    split <;> [exact congrArg some (funext fun i => i.elim0); exact absurd rfl ‹_›]
  exact .app (.const le_rfl hB hL)
    (.forallE (.sort le_rfl (trL_numL _ a)) (.sort (by omega) (trL_numL _ b)))

/-- **`ConLecheTermConvNFAClosedStatement` is false**: over `[f : Sort (N + 2) → Type := λ _.
Prop]` (NF-A, well formed, related to con-leche's environment by `envCorr_defn`), at closed
levels, `f (Π (_ : Sort N). Sort (N + 1))` and `f (Π (_ : Sort (N + 1)). Sort (N + 1))` are
convertible (both are `Prop` by δ and β), and the run of `isDefEqCore` on them does not answer
(`isDefEqCore_fApp_none`: lazy δ compares the arguments of the two applications of `f` first). -/
theorem not_conLecheTermConvNFAClosedStatement : ¬ ConLecheTermConvNFAClosedStatement := by
  intro h
  let a := ConLeche.Level.defaultFuel + 1
  let b := ConLeche.Level.defaultFuel + 2
  have hp : BridgePair (envFM (b + 1)) bindsF (.ofNames [])
      (.nil : Ctx _ (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0)
      (.app (.const nameF List.nil) (piC a b)) (.app (.const nameF List.nil) (piC b b))
      (.app fM (piM a b)) (.app fM (piM b b)) (.sort (.succ .zero)) :=
    ⟨ctxOK_nil, trX_fApp.fvTys_zero _ 0, trX_fApp.fvTys_zero _ 0, trX_fApp, trX_fApp,
      fApp_typed (by omega), fApp_typed le_rfl⟩
  have hxy : (envFM (b + 1))[(.nil : Ctx _ 0 0 0)] ⊢ (.app fM (piM a b) : Expr _ 0 0) ≡
      .app fM (piM b b) : .sort (.succ .zero) :=
    (fApp_prop (by omega)).trans (fApp_prop le_rfl).symm
  obtain ⟨v, hv⟩ := h (envFM (b + 1)) bindsF (envF (b + 1)) (.def .nil) (envFM_wf _)
    (envCorr_F _ _) hp hxy
  exact isDefEqCore_fApp_none (by omega) (isEquiv_numL (by omega) (by simp [a]) (by omega)) v hv

end NaturalModel.Norm
