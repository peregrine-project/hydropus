import NaturalModel.Norm.Norm2Main

/-!
# `OptNat.rec`, an instance of `recr_unary_valid`

At `OptNat.rec (motive := fun _ => Nat) 0 (fun n => n) none` over `[Nat, OptNat]` the hypotheses
of the recursor rule with a motive not into `Prop` hold (`some` has the field `n : Nat`, so
`OptNat` is not a `NullarySort`), and so does the conclusion (`recrDF_optNat`, computed by hand).
`OptNat` is a `UnarySort` (`unarySort_opt`), so `recr_unary_valid` gives the conclusion from the
hypotheses (`validP_recO_unary`); the open field `recrDF` excludes `UnarySort`s.

* `natOptEnv_wf`: `[Nat, OptNat]` is well formed.
* `caseFnType_optNone`, `caseFnType_optSome`: the case types `(fun _ => Nat) none` and
  `(n : Nat) → (fun _ => Nat) (some n)`; `motiveType_opt`: the motive type `OptNat → Type`.
* `ty_recO`: the derivation of the recursor; `recO_red`: ι to `0`.
* `validP_motO`, `validP_minO`, `validP_noneO`, `validP_resO`: the hypotheses; the minor of
  `some` (`validP_someMin`) by `pi_pair2`, β at related elements of `Nat` and weak-head
  expansion of `(fun _ => Nat) (some a)` to `Nat`. `validP_recO`: the conclusion, by ι and
  weak-head expansion.
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation CaseTrees.Indexed.NatBlock

/-- The signatures of `[Nat, OptNat]`. -/
abbrev ζO : Sigs := (Sigs.nil.snoc (.inductive natSig)).snoc (.inductive optSig)

/-- The motive `fun _ : OptNat => Nat`. -/
def motO {n : Nat} : Expr ζO 0 n := .lam optT (natT ηNO)

/-- `none`. -/
def noneO {n : Nat} : Expr ζO 0 n :=
  .ctor ηOO 0 0 ls0 Fin.elim0 (fun f => f.elim0) (fun f => f.elim0)

/-- The minors: `0` for `none`, `fun n => n` for `some`. -/
def minsO {n : Nat} : (s : Fin 1) → Fin 2 → Expr ζO 0 n := fun _ c =>
  if c.val = 0 then zeroT ηNO else .lam (natT ηNO) (.var (Fin.last n))

/-- `OptNat.rec (motive := fun _ => Nat) 0 (fun n => n) maj`. -/
def recO {n : Nat} (maj : Expr ζO 0 n) : Expr ζO 0 n :=
  .recr ηOO 0 ls0 (.succ .zero) Fin.elim0 (fun _ => motO) minsO Fin.elim0 maj

/-- `some a`. -/
def someO {n : Nat} (a : Expr ζO 0 n) : Expr ζO 0 n :=
  .ctor ηOO 0 1 ls0 Fin.elim0 ![a] (fun f => f.elim0)

/-- The minor of `some`: `fun n : Nat => n`. -/
def idN {n : Nat} : Expr ζO 0 n := .lam (natT ηNO) (.var (Fin.last n))

/-- The case type of `some`, under its binder: `(fun _ => Nat) (some #0)`. -/
def motSome {n : Nat} : Expr ζO 0 (n + 1) := .app motO (someO (.var (Fin.last n)))

/-! ## `[Nat, OptNat]` is well formed -/

theorem natBlock_wf0 : InductiveWF Env.nil (natBlock : Inductive Sigs.nil natSig) :=
  ⟨.nil, fun _ => .nil, fun _ c => match c with
    | ⟨0, _⟩ => ⟨fun f => f.elim0, fun f => f.elim0, fun i => i.elim0⟩
    | ⟨1, _⟩ => ⟨fun f => f.elim0, fun _ => ⟨.nil, fun i => i.elim0⟩, fun i => i.elim0⟩⟩

theorem optBlock_wf : InductiveWF natEnv optBlock :=
  ⟨.nil, fun _ => .nil, fun _ c => match c with
    | ⟨0, _⟩ => ⟨fun f => f.elim0, fun f => f.elim0, fun i => i.elim0⟩
    | ⟨1, _⟩ => ⟨fun _ => ⟨natT_typed natEnv_block,
        Or.inr le_rfl⟩,
        fun f => f.elim0, fun i => i.elim0⟩⟩

theorem natOptEnv_wf : EnvWF natOptEnv :=
  .snoc (.snoc .nil (.inductive natBlock_wf0)) (.inductive optBlock_wf)

/-! ## Substitution -/

theorem motO_subst {n m : Nat} (σ : Subst ζO 0 n m) : (motO : Expr ζO 0 n).subst σ = motO := by
  unfold motO
  simp only [Expr.subst, optT_subst, natT_subst]

theorem noneO_subst {n m : Nat} (σ : Subst ζO 0 n m) : (noneO : Expr ζO 0 n).subst σ = noneO := by
  unfold noneO
  simp only [Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

theorem someO_subst {n m : Nat} (σ : Subst ζO 0 n m) (a : Expr ζO 0 n) :
    (someO a).subst σ = someO (a.subst σ) := by
  unfold someO
  simp only [Expr.subst]
  congr 1
  all_goals first
    | (funext i; exact i.elim0)
    | (funext f; match f with | ⟨0, _⟩ => rfl)

theorem idN_subst {n m : Nat} (σ : Subst ζO 0 n m) : (idN : Expr ζO 0 n).subst σ = idN := by
  unfold idN
  simp only [Expr.subst, natT_subst, Subst.lift_last]

theorem motSome_subst {n m : Nat} (σ : Subst ζO 0 n m) :
    (motSome : Expr ζO 0 (n + 1)).subst σ.lift = motSome := by
  unfold motSome
  simp only [Expr.subst, motO_subst, someO_subst, Subst.lift_last]

theorem motSome_inst {n : Nat} (a : Expr ζO 0 n) :
    (motSome : Expr ζO 0 (n + 1)).inst a = .app motO (someO a) := by
  unfold motSome Expr.inst
  simp only [Expr.subst, motO_subst, someO_subst, Subst.extend_last]

theorem natT_wkO {n : Nat} : (natT ηNO : Expr ζO 0 n).wk = natT ηNO := by
  unfold natT Expr.wk Expr.wkFrom
  simp only [Expr.rename]
  congr 1 <;> funext i <;> exact i.elim0

theorem natT_inst {n : Nat} (a : Expr ζO 0 n) :
    (natT ηNO : Expr ζO 0 (n + 1)).inst a = natT ηNO := natT_subst _

theorem var_inst {n : Nat} (a : Expr ζO 0 n) :
    (Expr.var (Fin.last n) : Expr ζO 0 (n + 1)).inst a = a := by
  unfold Expr.inst
  simp only [Expr.subst, Subst.extend_last]

theorem recO_subst {n m : Nat} (σ : Subst ζO 0 n m) :
    (recO noneO : Expr ζO 0 n).subst σ = recO noneO := by
  unfold recO
  simp only [Expr.subst, motO_subst, noneO_subst]
  congr 1
  all_goals first
    | (funext i; exact i.elim0)
    | (funext s c
       match c with
       | ⟨0, _⟩ => exact zeroT_subst σ
       | ⟨1, _⟩ => exact idN_subst σ)

/-! ## Case types and motive type -/

theorem caseFnType_optSome {n : Nat} :
    ((natOptEnv.get ηOO).block.caseFnType ηOO ls0 Fin.elim0 (fun _ => motO) 0 1 : Expr ζO 0 n) =
      .forallE (natT ηNO) (.app motO (.ctor ηOO 0 1 ls0 Fin.elim0 ![.var (Fin.last n)]
        (fun f => f.elim0))) := by
  simp! [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
    CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive, Ctor.targetIndex,
    Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
    Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams,
    Ctor.ordinaryTeleAux]
  have hft : ∀ f, (((natOptEnv.get ηOO).block.ctors 0 1).ordinary f).type = natT ηNO := by
    intro f
    show Expr.map _ (natT (Head.here : Head (Sigs.nil.snoc (.inductive natSig)) _)) = _
    simp only [natT, Expr.map]
    congr 1 <;> funext i <;> exact i.elim0
  simp [Ctor.ordinaryTeleAux, hft, Ctx.ofEntries, Ctx.substN, Ctx.pi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold natT
    simp only [Expr.subst, InstLevel.inst, Expr.instL]
    congr 1 <;> funext i <;> exact i.elim0
  · unfold motO optT natT
    simp only [Expr.wk, Expr.wkFrom, Expr.rename]
    congr 1 <;> congr 1 <;> funext i <;> exact i.elim0
  · funext i; exact i.elim0
  · funext f
    match f with
    | ⟨0, _⟩ => rfl
  · funext f; exact f.elim0

theorem caseFnType_optSome' {n : Nat} :
    ((natOptEnv.get ηOO).block.caseFnType ηOO ls0 Fin.elim0 (fun _ => motO) 0 1 : Expr ζO 0 n) =
      .forallE (natT ηNO) motSome := caseFnType_optSome

theorem caseFnType_optNone {n : Nat} :
    ((natOptEnv.get ηOO).block.caseFnType ηOO ls0 Fin.elim0 (fun _ => motO) 0 0 : Expr ζO 0 n) =
      .app motO noneO := by
  simp! [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
    CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive, Ctor.targetIndex,
    Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
    Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams]
  unfold noneO
  congr 1
  all_goals (funext f; exact f.elim0)

theorem motiveType_opt {n : Nat} :
    ((natOptEnv.get ηOO).block.motiveType ηOO ls0 Fin.elim0 (.succ .zero) 0 : Expr ζO 0 n) =
      .forallE optT (.sort (.succ .zero)) := by
  rw [motiveType_noIdx _ _ _ _ _ _ rfl]
  unfold optT
  congr 2

theorem motiveResult_opt {n : Nat} (x : Expr ζO 0 n) :
    Inductive.motiveResult motO (Fin.elim0 : Fin 0 → Expr ζO 0 n) x = .app motO x := by
  simp [Inductive.motiveResult, Expr.apps]

/-! ## Typing -/

section Typing

variable {n : Nat} {Γ : Ctx ζO 0 0 n}

theorem optT_typed1 : natOptEnv[Γ] ⊢ optT : .sort (.succ .zero) := optT_typed

theorem natT_typedO : natOptEnv[Γ] ⊢ natT ηNO : .sort (.succ .zero) := natT_typed natOpt_nat

theorem ty_noneO : natOptEnv[Γ] ⊢ noneO : optT := by
  have h := Defeq.ctorDF (E := natOptEnv) (Γ := Γ) (η := ηOO) (s := 0) (c := 0) (ls := ls0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := fun f => f.elim0) (fds₂ := fun f => f.elim0)
    (recFds₁ := fun f => f.elim0) (recFds₂ := fun f => f.elim0)
    (fieldLevels := fun f => f.elim0) (recFieldLevels := fun f => f.elim0)
    (fun p => p.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
    (fun f => f.elim0)
    (by
      rw [show ((natOptEnv.get ηOO).block.ctors 0 0).targetIndex ls0 Fin.elim0
          (fun f => f.elim0) = (Fin.elim0 : Fin 0 → Expr ζO 0 n) from funext fun i => i.elim0]
      exact optT_typed)
  rw [show ((natOptEnv.get ηOO).block.ctors 0 0).targetIndex ls0 Fin.elim0
      (fun f => f.elim0) = (Fin.elim0 : Fin 0 → Expr ζO 0 n) from funext fun i => i.elim0] at h
  exact h

theorem fieldTy_some {m : Nat} (ps : Fin 0 → Expr ζO 0 m)
    (fds : Fin (optSig.ctors 0 1).nfields → Expr ζO 0 m) (f : Fin (optSig.ctors 0 1).nfields) :
    fieldTy natOptEnv ηOO 0 1 ls0 ps fds f = natT ηNO :=
  natOpt_fieldTy ps 0 (by decide) fds f

theorem someO_cong {a a' : Expr ζO 0 n} (h : natOptEnv[Γ] ⊢ a ≡ a' : natT ηNO) :
    natOptEnv[Γ] ⊢ someO a ≡ someO a' : optT := by
  have h' := Defeq.ctorDF (E := natOptEnv) (Γ := Γ) (η := ηOO) (s := 0) (c := 1) (ls := ls0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := ![a]) (fds₂ := ![a'])
    (recFds₁ := fun f => f.elim0) (recFds₂ := fun f => f.elim0)
    (fieldLevels := fun _ => .succ .zero) (recFieldLevels := fun f => f.elim0)
    (fun p => p.elim0)
    (fun f => by
      show natOptEnv[Γ] ⊢ _ ≡ _ : fieldTy natOptEnv ηOO 0 1 ls0 Fin.elim0 ![a] f
      rw [fieldTy_some]
      match f with
      | ⟨0, _⟩ => exact h)
    (fun f => f.elim0)
    (fun f => by
      show natOptEnv[Γ] ⊢ fieldTy natOptEnv ηOO 0 1 ls0 Fin.elim0 ![a] f ≡
        fieldTy natOptEnv ηOO 0 1 ls0 Fin.elim0 ![a'] f : _
      rw [fieldTy_some, fieldTy_some]
      exact natT_typedO)
    (fun f => f.elim0)
    (by
      rw [show ((natOptEnv.get ηOO).block.ctors 0 1).targetIndex ls0 Fin.elim0 ![a] =
          (Fin.elim0 : Fin 0 → Expr ζO 0 n) from funext fun i => i.elim0,
        show ((natOptEnv.get ηOO).block.ctors 0 1).targetIndex ls0 Fin.elim0 ![a'] =
          (Fin.elim0 : Fin 0 → Expr ζO 0 n) from funext fun i => i.elim0]
      exact optT_typed)
  rw [show ((natOptEnv.get ηOO).block.ctors 0 1).targetIndex ls0 Fin.elim0 ![a] =
      (Fin.elim0 : Fin 0 → Expr ζO 0 n) from funext fun i => i.elim0] at h'
  exact h'

theorem ty_motO : natOptEnv[Γ] ⊢ motO : .forallE optT (.sort (.succ .zero)) :=
  .lamDF optT_typed1 .sortDF .sortDF natT_typedO natT_typedO

theorem appMotO_cong {x x' : Expr ζO 0 n} (h : natOptEnv[Γ] ⊢ x ≡ x' : optT) :
    natOptEnv[Γ] ⊢ .app motO x ≡ .app motO x' : .sort (.succ .zero) :=
  Defeq.appDF (t' := .sort (.succ .zero)) optT_typed1 .sortDF ty_motO h .sortDF

/-- `(fun _ : OptNat => Nat) x ≡ Nat`. -/
theorem beta_motO {x : Expr ζO 0 n} (hx : natOptEnv[Γ] ⊢ x : optT) :
    natOptEnv[Γ] ⊢ .app motO x ≡ natT ηNO : .sort (.succ .zero) := by
  have h := Defeq.beta (E := natOptEnv) (Γ := Γ) (t := optT) (e' := natT ηNO)
    (t' := .sort (.succ .zero)) (e := x) optT_typed1 .sortDF natT_typedO hx
    .sortDF (by rw [natT_inst]; exact natT_typedO)
  rw [natT_inst] at h
  exact h

theorem ty_varLast : natOptEnv[Γ.snoc (natT ηNO)] ⊢ .var (Fin.last n) : natT ηNO := by
  have h := Defeq.var (E := natOptEnv) (Γ := Γ.snoc (natT ηNO)) (v := Fin.last n)
    (l := .succ .zero) (by rw [Ctx.get_last, natT_wkO]; exact natT_typedO)
  rwa [Ctx.get_last, natT_wkO] at h

theorem ty_motSome : natOptEnv[Γ.snoc (natT ηNO)] ⊢ motSome : .sort (.succ .zero) :=
  appMotO_cong (someO_cong ty_varLast)

theorem ty_idN : natOptEnv[Γ] ⊢ idN : .forallE (natT ηNO) motSome := by
  have hl : natOptEnv[Γ] ⊢ idN : .forallE (natT ηNO) (natT ηNO) :=
    .lamDF natT_typedO natT_typedO natT_typedO ty_varLast ty_varLast
  have hB : natOptEnv[Γ.snoc (natT ηNO)] ⊢ natT ηNO ≡ motSome : .sort (.succ .zero) :=
    (beta_motO (someO_cong ty_varLast)).symm
  exact Defeq.defeqDF (.forallEDF natT_typedO hB hB) hl

theorem ty_app_idN {a : Expr ζO 0 n} (ha : natOptEnv[Γ] ⊢ a : natT ηNO) :
    natOptEnv[Γ] ⊢ .app idN a : .app motO (someO a) := by
  have h := Defeq.appDF (t := natT ηNO) (t' := motSome) natT_typedO ty_motSome ty_idN ha
    (by rw [motSome_inst]; exact appMotO_cong (someO_cong ha))
  rwa [motSome_inst] at h

theorem ty_minO (c : Fin 2) :
    natOptEnv[Γ] ⊢ minsO 0 c :
      (natOptEnv.get ηOO).block.caseFnType ηOO ls0 Fin.elim0 (fun _ => motO) 0 c := by
  match c with
  | ⟨0, _⟩ =>
    show natOptEnv[Γ] ⊢ zeroT ηNO :
      (natOptEnv.get ηOO).block.caseFnType ηOO ls0 Fin.elim0 (fun _ => motO) 0 0
    rw [caseFnType_optNone]
    exact Defeq.defeqDF (beta_motO ty_noneO).symm (zeroT_typed natOpt_nat)
  | ⟨1, _⟩ =>
    show natOptEnv[Γ] ⊢ idN :
      (natOptEnv.get ηOO).block.caseFnType ηOO ls0 Fin.elim0 (fun _ => motO) 0 1
    rw [caseFnType_optSome']
    exact ty_idN

theorem recAllowedO : (natOptEnv.get ηOO).block.RecAllowed (.succ .zero : Level 0) :=
  Or.inl (Or.inr le_rfl)

/-- The derivation of `OptNat.rec (motive := fun _ => Nat) 0 (fun n => n) none`. -/
theorem ty_recO : natOptEnv[Γ] ⊢ recO noneO : Inductive.motiveResult motO Fin.elim0 noneO :=
  Defeq.recrDF (E := natOptEnv) (Γ := Γ) (η := ηOO) (s := 0) (ls := ls0) (l := .succ .zero)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => motO) (ms₂ := fun _ => motO)
    (mins₁ := minsO) (mins₂ := minsO) (is₁ := Fin.elim0) (is₂ := Fin.elim0) (maj₁ := noneO)
    (maj₂ := noneO) recAllowedO (fun p => p.elim0)
    (fun s => by obtain rfl := Fin.eq_zero s; rw [motiveType_opt]; exact ty_motO)
    (fun s c => by obtain rfl := Fin.eq_zero s; exact ty_minO c)
    (fun i => i.elim0) ty_noneO (by rw [motiveResult_opt]; exact appMotO_cong ty_noneO)

end Typing

/-! ## Reductions -/

/-- `(fun _ : OptNat => Nat) x ⤳ₓ* Nat`. -/
theorem motO_red {n : Nat} (x : Expr ζO 0 n) : natOptEnv ⊢ .app motO x ⤳ₓ* natT ηNO := by
  have h := WHRedX.beta (E := natOptEnv) (t := optT) (e' := natT ηNO) (a := x)
  rw [natT_inst] at h
  exact .single h

/-- `(fun n : Nat => n) a ⤳ₓ* a`. -/
theorem idN_red {n : Nat} (a : Expr ζO 0 n) : natOptEnv ⊢ .app idN a ⤳ₓ* a := by
  have h := WHRedX.beta (E := natOptEnv) (t := natT ηNO) (e' := .var (Fin.last n)) (a := a)
  rw [var_inst] at h
  exact .single h

/-- ι: `OptNat.rec (motive := fun _ => Nat) 0 (fun n => n) none ⤳ₓ* 0`. -/
theorem recO_red {n : Nat} : natOptEnv ⊢ (recO noneO : Expr ζO 0 n) ⤳ₓ* zeroT ηNO :=
  .single (iota_nullary (c := 0) rfl rfl)

theorem ren_appMotO {n k : Nat} (ρ : Ren n k) (y : Expr ζO 0 n) :
    ren ρ (.app motO y) = .app motO (ren ρ y) := by
  simp only [ren, Expr.subst, motO_subst]

theorem cod_motSome {m k : Nat} (ρ : Ren m k) (a : Expr ζO 0 k) :
    cod motSome ρ a = .app motO (someO a) := by
  rw [cod, motSome_subst, motSome_inst]

/-! ## Relations -/

section Rel

variable {n : Nat} {Γ : Ctx ζO 0 0 n}

/-- Every relation of `Nat` is one of `(fun _ : OptNat => Nat) x`. -/
theorem tyB2_appMotO_of (hΓ : natOptEnv[Γ] ⊢ ok) {K : Nat} {P : Expr ζO 0 n → Expr ζO 0 n → Prop}
    (h : TyB2 natOptEnv K Γ (natT ηNO) P) {x : Expr ζO 0 n} (hx : natOptEnv[Γ] ⊢ x : optT) :
    TyB2 natOptEnv K Γ (.app motO x) P :=
  TyB2.headTy natOptEnv_wf hΓ h (appMotO_cong hx) (motO_red x)

theorem tyB2_appMotO (hΓ : natOptEnv[Γ] ⊢ ok) {x : Expr ζO 0 n} (hx : natOptEnv[Γ] ⊢ x : optT)
    (K : Nat) : TyB2 natOptEnv K Γ (.app motO x) (NatRel natOptEnv ηNO Γ) :=
  tyB2_appMotO_of hΓ (tyB2_nat natOpt_nat Γ K) hx

theorem univB2_optT : UnivB2 natOptEnv (.succ .zero) Γ optT optT := by
  intro k Θ ρ _
  rw [show ren ρ (optT : Expr ζO 0 n) = optT from optT_subst _]
  exact ⟨_, tyB2_optNat Θ _, tyB2_optNat Θ _⟩

theorem univB2_natO : UnivB2 natOptEnv (.succ .zero) Γ (natT ηNO) (natT ηNO) := by
  intro k Θ ρ _
  rw [show ren ρ (natT ηNO : Expr ζO 0 n) = natT ηNO from natT_subst _]
  exact ⟨_, tyB2_nat natOpt_nat Θ _, tyB2_nat natOpt_nat Θ _⟩

theorem univB2_appMotO {x x' : Expr ζO 0 n} (hx : natOptEnv[Γ] ⊢ x : optT)
    (hx' : natOptEnv[Γ] ⊢ x' : optT) :
    UnivB2 natOptEnv (.succ .zero) Γ (.app motO x) (.app motO x') := by
  intro k Θ ρ hρ
  have hy : ∀ y : Expr ζO 0 n, natOptEnv[Γ] ⊢ y : optT → natOptEnv[Θ] ⊢ ren ρ y : optT :=
    fun y h => by
      have := hρ.defeq h
      rwa [show ren ρ (optT : Expr ζO 0 n) = optT from optT_subst _] at this
  rw [ren_appMotO, ren_appMotO]
  exact ⟨_, tyB2_appMotO hρ.wf (hy x hx) _, tyB2_appMotO hρ.wf (hy x' hx') _⟩

/-- Related elements of `OptNat` give related types `(fun _ : OptNat => Nat) x` in `Type`. -/
theorem vout2_appMotO {x x' : Expr ζO 0 n} (hxx : natOptEnv[Γ] ⊢ x ≡ x' : optT) :
    VOut2 natOptEnv Γ (.sort (.succ .zero)) (.sort (.succ .zero)) (.app motO x)
      (.app motO x') := by
  have hK : lev (Level.succ Level.zero : Level 0) < lev (Level.succ Level.zero) + 1 :=
    Nat.lt_succ_self _
  refine ⟨_, _, tyB2_sort _ hK, tyB2_sort _ hK, appMotO_cong hxx,
    univB2_appMotO hxx.left hxx.symm.left,
    ⟨_, _, motO_red x, .ind _ _ _ _ _, motO_red x', .ind _ _ _ _ _,
      fun h => by rcases h with h | h <;> cases h⟩⟩

end Rel

/-! ## The hypotheses and the conclusion of `recrDF` -/

theorem hidO : (𝟙 natOptEnv.as : natOptEnv.as ⟶ natOptEnv.as).sigs = 𝟙 _ := rfl

/-- **The motive** `fun _ : OptNat => Nat` is valid at `OptNat → Type`. -/
theorem validP_motO :
    ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0) motO motO
      ((natOptEnv.get ηOO).block.motiveType ηOO ls0 Fin.elim0 (.succ .zero) 0) := by
  intro m Δ σ σ' _
  rw [motiveType_opt]
  simp only [hidO, expr_map_refl, Expr.subst, optT_subst, motO_subst]
  obtain ⟨P, h1, h2, hP⟩ := pi_pair2 natOptEnv_wf (Δ := Δ) (A := optT) (A₂ := optT)
    (B := .sort (.succ .zero)) (B₂ := .sort (.succ .zero)) (l₁ := .succ .zero)
    (l₂ := .succ (.succ .zero)) optT_typed1 univB2_optT .sortDF
    (fun _ _ _ _ _ _ => ⟨.sortDF, univB2_sort _⟩)
  refine ⟨_, P, h1, h2, (hP _ _).2 ⟨ty_motO, fun _ {k} Θ ρ a a' _ ha => ?_⟩⟩
  rw [show ren ρ (motO : Expr ζO 0 m) = motO from motO_subst _]
  rw [show ren ρ (optT : Expr ζO 0 m) = optT from optT_subst _] at ha
  exact vout2_appMotO ha.typed_left

/-- **The minor of `none`**, `0`, is valid at `(fun _ => Nat) none`. -/
theorem validP_noneMin :
    ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0) (zeroT ηNO) (zeroT ηNO)
      ((natOptEnv.get ηOO).block.caseFnType ηOO ls0 Fin.elim0 (fun _ => motO) 0 0) := by
  intro m Δ σ σ' hs
  rw [caseFnType_optNone]
  simp only [hidO, expr_map_refl, Expr.subst, motO_subst, noneO_subst, zeroT_subst]
  exact ⟨_, _, tyB2_appMotO hs.1 ty_noneO 0, tyB2_appMotO hs.1 ty_noneO 0,
    natRel_zero natOpt_nat Δ⟩

/-- **The minor of `some`**, `fun n => n`, is valid at `(n : Nat) → (fun _ => Nat) (some n)`: at
related elements `a`, `a'` of `Nat` it reduces to them, and `(fun _ => Nat) (some a)` reduces to
`Nat`. -/
theorem validP_someMin :
    ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0) idN idN
      ((natOptEnv.get ηOO).block.caseFnType ηOO ls0 Fin.elim0 (fun _ => motO) 0 1) := by
  intro m Δ σ σ' _
  rw [caseFnType_optSome']
  simp only [hidO, expr_map_refl, Expr.subst, natT_subst, motSome_subst, idN_subst]
  have hcod : ∀ {k : Nat} (Θ : Ctx ζO 0 0 k) (ρ : Ren m k) (a a' : Expr ζO 0 k),
      TRen natOptEnv Θ Δ ρ → VOut2 natOptEnv Θ (ren ρ (natT ηNO)) (ren ρ (natT ηNO)) a a' →
      natOptEnv[Θ] ⊢ cod motSome ρ a ≡ cod motSome ρ a' : .sort (.succ .zero) ∧
        UnivB2 natOptEnv (.succ .zero) Θ (cod motSome ρ a) (cod motSome ρ a') := by
    intro k Θ ρ a a' _ ha
    rw [show ren ρ (natT ηNO : Expr ζO 0 m) = natT ηNO from natT_subst _] at ha
    have haa := ha.typed_left
    rw [cod_motSome, cod_motSome]
    exact ⟨appMotO_cong (someO_cong haa),
      univB2_appMotO (someO_cong haa.left) (someO_cong haa.symm.left)⟩
  obtain ⟨P, h1, h2, hP⟩ := pi_pair2 natOptEnv_wf (Δ := Δ) (A := natT ηNO) (A₂ := natT ηNO)
    (B := motSome) (B₂ := motSome) (l₁ := .succ .zero) (l₂ := .succ .zero) natT_typedO
    univB2_natO ty_motSome hcod
  refine ⟨_, P, h1, h2, (hP _ _).2 ⟨ty_idN, fun _ {k} Θ ρ a a' hρ ha => ?_⟩⟩
  rw [cod_motSome, cod_motSome, show ren ρ (idN : Expr ζO 0 m) = idN from idN_subst _]
  rw [show ren ρ (natT ηNO : Expr ζO 0 m) = natT ηNO from natT_subst _] at ha
  have haa := ha.typed_left
  have hΘ := hρ.wf
  obtain ⟨K, Q, q1, q2, q3⟩ := ha
  have hv : VOut2 natOptEnv Θ (.app motO (someO a)) (.app motO (someO a')) a a' :=
    ⟨K, Q, tyB2_appMotO_of hΘ q1 (someO_cong haa.left),
      tyB2_appMotO_of hΘ q2 (someO_cong haa.symm.left), q3⟩
  exact VOut2.head2 natOptEnv_wf hΘ hv (idN_red a) (ty_app_idN haa.left) (idN_red a')
    (ty_app_idN haa.symm.left)

theorem validP_minO (c : Fin 2) :
    ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0) (minsO 0 c) (minsO 0 c)
      ((natOptEnv.get ηOO).block.caseFnType ηOO ls0 Fin.elim0 (fun _ => motO) 0 c) := by
  match c with
  | ⟨0, _⟩ => intro m Δ σ σ' hs; exact validP_noneMin Δ σ σ' hs
  | ⟨1, _⟩ => intro m Δ σ σ' hs; exact validP_someMin Δ σ σ' hs

/-- **The major premise** `none` is valid at `OptNat`. -/
theorem validP_noneO :
    ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0) noneO noneO optT := by
  intro m Δ σ σ' _
  simp only [hidO, expr_map_refl, noneO_subst, optT_subst]
  exact ⟨_, _, tyB2_optNat Δ 0, tyB2_optNat Δ 0, ty_noneO,
    .ctor (s := 0) (c := 0) .refl .refl (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
      (fun f => f.elim0)⟩

/-- **The motive's result** `(fun _ : OptNat => Nat) none` is valid at `Type`. -/
theorem validP_resO :
    ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0)
      (Inductive.motiveResult motO Fin.elim0 noneO) (Inductive.motiveResult motO Fin.elim0 noneO)
      (.sort (.succ .zero)) := by
  intro m Δ σ σ' _
  rw [motiveResult_opt]
  simp only [hidO, expr_map_refl, Expr.subst, motO_subst, noneO_subst]
  exact vout2_appMotO ty_noneO

/-- **The conclusion**: `OptNat.rec (motive := fun _ => Nat) 0 (fun n => n) none` is valid at the
motive's result, by ι (to `0`) and weak-head expansion. -/
theorem validP_recO :
    ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0) (recO noneO) (recO noneO)
      (Inductive.motiveResult motO Fin.elim0 noneO) := by
  intro m Δ σ σ' hs
  rw [motiveResult_opt]
  simp only [hidO, expr_map_refl, Expr.subst, motO_subst, noneO_subst, recO_subst]
  have hΔ := hs.1
  have ht : natOptEnv[Δ] ⊢ recO noneO : .app motO noneO := by
    have h := ty_recO (Γ := Δ)
    rwa [motiveResult_opt] at h
  exact VOut2.head2 natOptEnv_wf hΔ
    ⟨_, _, tyB2_appMotO hΔ ty_noneO 0, tyB2_appMotO hΔ ty_noneO 0, natRel_zero natOpt_nat Δ⟩
    recO_red ht recO_red ht

/-- `OptNat` is not a sort whose constructors have no fields: `some` has one. -/
theorem not_nullarySort_opt : ¬ NullarySort optSig 0 := fun h => absurd (h.2 1).1 (by decide)

/-- **The recursor rule at `OptNat.rec (motive := fun _ => Nat) 0 (fun n => n) none`**: over
`[Nat, OptNat]` the hypotheses of `recrDF` without its exclusion of `UnarySort`s hold (no
definitions; `RecAllowed`; the motive's level `1` and the block's level `1`; a constructor;
`OptNat` is not a `NullarySort`, as `some` has a field; the derivation; the motive, the minors,
the major and the motive's result valid; no parameters and no indices), and so does its
conclusion. -/
theorem recrDF_optNat :
    DefRelP2 natOptEnv (𝟙 natOptEnv.as) ∧
      (natOptEnv.get ηOO).block.RecAllowed (.succ .zero : Level 0) ∧
      (Level.succ Level.zero : Level 0) ≠ .zero ∧
      (natOptEnv.get ηOO).block.level{ls0} ≠ .zero ∧
      0 < optSig.nctors 0 ∧ ¬ NullarySort optSig 0 ∧
      natOptEnv[(.nil : Ctx ζO 0 0 0)] ⊢ recO noneO :
        Inductive.motiveResult motO Fin.elim0 noneO ∧
      (∀ s : Fin 1, ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0) motO motO
        ((natOptEnv.get ηOO).block.motiveType ηOO ls0 Fin.elim0 (.succ .zero) s)) ∧
      (∀ (s : Fin 1) (c : Fin 2), ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0)
        (minsO s c) (minsO s c)
        ((natOptEnv.get ηOO).block.caseFnType ηOO ls0 Fin.elim0 (fun _ => motO) s c)) ∧
      ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0) noneO noneO
        (.ind ηOO 0 ls0 Fin.elim0 Fin.elim0) ∧
      ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0)
        (Inductive.motiveResult motO Fin.elim0 noneO)
        (Inductive.motiveResult motO Fin.elim0 noneO) (.sort (.succ .zero)) ∧
      ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0) (recO noneO) (recO noneO)
        (Inductive.motiveResult motO Fin.elim0 noneO) :=
  ⟨defRelP2_natOptEnv, recAllowedO, Level.succ_ne_zero _,
    by rw [optBlock_level]; exact Level.succ_ne_zero _, by decide, not_nullarySort_opt, ty_recO,
    fun s => by obtain rfl := Fin.eq_zero s; exact validP_motO,
    fun s c => by obtain rfl := Fin.eq_zero s; exact validP_minO c,
    validP_noneO, validP_resO, validP_recO⟩

/-- `OptNat` is a `UnarySort`: no indices, `none` without fields, `some` with one, no recursive
field, not a structure. -/
theorem unarySort_opt : UnarySort (natOptEnv.get ηOO).block 0 :=
  ⟨rfl, fun c => match c with
    | ⟨0, _⟩ => ⟨Nat.zero_le _, rfl⟩
    | ⟨1, _⟩ => ⟨le_rfl, rfl⟩, fun c => opt_not_structure 0 c⟩

/-- **`recr_unary_valid` at `OptNat.rec`**: the conclusion of `recrDF_optNat` from its
hypotheses. -/
theorem validP_recO_unary :
    ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx ζO 0 0 0) (recO noneO) (recO noneO)
      (Inductive.motiveResult motO Fin.elim0 noneO) := by
  obtain ⟨_, hal, _, hlev, _, _, _, hms, hmins, hmaj, hres, _⟩ := recrDF_optNat
  exact recr_unary_valid natOptEnv_wf (𝟙 natOptEnv.as) unarySort_opt.1 unarySort_opt.2.1
    unarySort_opt.2.2 hlev hal (fun q => q.elim0) hms hmins (fun i => i.elim0) hmaj hres

end NaturalModel.Norm
