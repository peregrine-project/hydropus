import NaturalModel.Tower.Value
import NaturalModel.Tower.WfPrem

/-!
# The numerals differ in every set model

`lit_inj`: in every structural set model of a well-formed environment, the literals of the `Nat`
block have pairwise different values. The proof is internal: the predecessor and a test for zero,
both by the recursor. So the number of the value theorem is determined in each model alone
(`Certd.value_unique`), and no model makes the theorem trivial.
-/

set_option autoImplicit false

namespace NaturalModel.Tower.Cmp

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock mN mS mZ mN_typed mS_typed mZ_typed recAllowedN indN_typed)
open NaturalModel.Struct3 NaturalModel.Struct3.SK.NT NaturalModel.Struct3.NatK
open NaturalModel.Struct3.WfFix (app_den_lam ctxVal_mem eq_of_mem)

universe u

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive nSig)}

namespace LitInj

/-- A closed type of `Type`, the same expression in every context. -/
structure Cl (E : Env ζ) (T : ∀ {n : ℕ}, Expr ζ 0 n) : Prop where
  sub : ∀ {m n : ℕ} (σ : Subst ζ 0 m n), (T : Expr ζ 0 m).subst σ = T
  ty : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ (T : Expr ζ 0 n) : .sort (.succ .zero)

theorem clN (hn : (E.get η).block = nBlock) : Cl E (fun {_} => mN η) :=
  ⟨fun σ => natArr_subst η 0 σ, mN_typed hn⟩

theorem clP : Cl E (fun {_} => .sort .zero) := ⟨fun _ => rfl, .sortDF⟩

/-- The constant motive. -/
abbrev mot (η : Head ζ (.inductive nSig)) (T : ∀ {n : ℕ}, Expr ζ 0 n) {n : ℕ} : Expr ζ 0 n :=
  .lam (mN η) T

section

variable (hn : (E.get η).block = nBlock) {T : ∀ {n : ℕ}, Expr ζ 0 n} (hT : Cl E T)
include hn hT

theorem mot_wk {n : ℕ} : (mot η T : Expr ζ 0 n).wk = mot η T := by
  rw [← Expr.subst_wk, mot, Expr.subst, (clN hn).sub, hT.sub]

theorem mot_ty {n : ℕ} {Γ : Ctx ζ 0 0 n} :
    E[Γ] ⊢ (mot η T : Expr ζ 0 n) : .forallE (mN η) (.sort (.succ .zero)) :=
  .lamDF (mN_typed hn) .sortDF .sortDF hT.ty hT.ty

theorem conv {n : ℕ} {Γ : Ctx ζ 0 0 n} {a : Expr ζ 0 n} (ha : E[Γ] ⊢ a : mN η) :
    E[Γ] ⊢ .app (mot η T) a ≡ T : .sort (.succ .zero) := by
  have h := Defeq.beta (E := E) (Γ := Γ) (t' := .sort (.succ .zero)) (e' := T) (mN_typed hn) .sortDF
    hT.ty ha .sortDF (by rw [Expr.inst, hT.sub]; exact hT.ty)
  rw [Expr.inst, Expr.inst, hT.sub] at h
  exact h

variable {z : Expr ζ 0 0} (hz : E[.nil] ⊢ z : T) {b : Expr ζ 0 2}
  (hb : E[(Ctx.nil.snoc (mN η)).snoc (.app (mot η T) (.var (Fin.last 0)))] ⊢ b : T)

abbrev sm (η : Head ζ (.inductive nSig)) (T : ∀ {n : ℕ}, Expr ζ 0 n) (b : Expr ζ 0 2) : Expr ζ 0 0 :=
  .lam (mN η) (.lam (.app (mot η T) (.var (Fin.last 0))) b)

abbrev mins (η : Head ζ (.inductive nSig)) (T : ∀ {n : ℕ}, Expr ζ 0 n) (z : Expr ζ 0 0)
    (b : Expr ζ 0 2) : (s : Fin 1) → Fin (nSig.nctors s) → Expr ζ 0 0 :=
  fun _ c => if c.val = 0 then z else sm η T b

/-- `Nat.rec z (fun k ih => b) a` with a constant motive. -/
abbrev R (η : Head ζ (.inductive nSig)) (T : ∀ {n : ℕ}, Expr ζ 0 n) (z : Expr ζ 0 0) (b : Expr ζ 0 2)
    (a : Expr ζ 0 0) : Expr ζ 0 0 :=
  .recr η 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => mot η T) (mins η T z b) Fin.elim0 a

theorem ctx1 : E[(Ctx.nil.snoc (mN η) : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, mN_typed hn⟩

theorem v1 : E[(Ctx.nil.snoc (mN η) : Ctx ζ 0 0 1)] ⊢ .var (Fin.last 0) : mN η := by
  have h := (ctx1 (E := E) hn hT).var (Fin.last 0)
  rw [Ctx.get_last, ← Expr.subst_wk, (clN hn).sub] at h; exact h

include hz hb

theorem mins_ty (s : Fin 1) (c : Fin (nSig.nctors s)) : E[.nil] ⊢ mins η T z b s c :
    (E.get η).block.caseFnType η Fin.elim0 Fin.elim0 (fun _ => mot η T) s c := by
  obtain rfl : s = 0 := Subsingleton.elim _ _
  match c with
  | ⟨0, _⟩ =>
    have h := caseFnType_zeroG hn (fun _ : Fin 1 => (mot η T : Expr ζ 0 0))
    refine h.symm ▸ ?_
    exact .defeqDF (conv hn hT (mZ_typed hn)).symm hz
  | ⟨1, _⟩ =>
    have h := caseFnType_succG hn (fun _ : Fin 1 => (mot η T : Expr ζ 0 0))
    refine h.symm ▸ ?_
    simp only [mot_wk hn hT]
    have c1 := conv hn hT (v1 (E := E) hn hT)
    have c2 : E[(Ctx.nil.snoc (mN η)).snoc (.app (mot η T) (.var (Fin.last 0)))] ⊢
        .ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => .var (Fin.last 0).castSucc) : mN η := by
      have h2 := (v1 (E := E) hn hT).wk (.app (mot η T) (.var (Fin.last 0)))
      have e : (mN η : Expr ζ 0 1).wk = mN η := by rw [← Expr.subst_wk, (clN hn).sub]
      rw [e] at h2
      have h3 := mS_typed hn h2
      rw [mS] at h3
      convert h3 using 2 <;>
        (funext i; obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl)
    have c3 := conv hn hT c2
    exact .lamDF (indN_typed hn) (Defeq.forallEDF c1.left c3.left c3.left)
      (Defeq.forallEDF c1.left c3.left c3.left)
      (.lamDF c1.left c3.left c3.left (.defeqDF c3.symm hb) (.defeqDF c3.symm hb))
      (.lamDF c1.left c3.left c3.left (.defeqDF c3.symm hb) (.defeqDF c3.symm hb))

theorem R_ty {a : Expr ζ 0 0} (ha : E[.nil] ⊢ a : mN η) :
    E[.nil] ⊢ R η T z b a : .app (mot η T) a :=
  Defeq.recrDF (is₁ := Fin.elim0) (is₂ := Fin.elim0) (ms₁ := fun _ => mot η T) (ms₂ := fun _ => mot η T)
    (mins₁ := mins η T z b) (mins₂ := mins η T z b) (maj₁ := a) (maj₂ := a) (recAllowedN hn)
    (fun p => p.elim0)
    (fun s => by
      obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [motiveType_G hn]; exact mot_ty hn hT)
    (mins_ty hn hT hz hb) (fun i => i.elim0) ha (conv hn hT ha).left

variable {M : StructModel.{u}} {H : HeadSem ζ M} (hE : EnvWF E) (HS : HeadSound E M H ν0)
include hE HS

theorem den_R0 : den E M H ν0 .nil (R η T z b (mZ η)) Fin.elim0 = den E M H ν0 .nil z Fin.elim0 := by
  have hred := WHRed.iota (E := E) (η := η) (ls₁ := Fin.elim0) (ls₂ := Fin.elim0) (l := .succ .zero)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms := fun _ => mot η T) (mins := mins η T z b) (s := 0)
    (c := 0) (is := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0)
  have he : (E.get η).block.iotaRhs η Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => mot η T)
      (mins η T z b) 0 0 Fin.elim0 Fin.elim0 = z := by rw [hn]; rfl
  rw [he] at hred
  exact (snd hE HS .nil (WHRedS.defeq hE .nil (.single hred) (R_ty hn hT hz hb (mZ_typed hn))) trivial).1

theorem den_RS {a : Expr ζ 0 0} (ha : E[.nil] ⊢ a : mN η) {D : M.Obj}
    (hD : ∀ {n : ℕ} (Γ : Ctx ζ 0 0 n) γ, den E M H ν0 Γ T γ = D) :
    den E M H ν0 .nil (R η T z b (mS η a)) Fin.elim0 =
      den E M H ν0 ((Ctx.nil.snoc (mN η)).snoc (.app (mot η T) (.var (Fin.last 0)))) b
        (Fin.snoc (α := fun _ => M.Obj)
          (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (den E M H ν0 .nil a Fin.elim0))
          (den E M H ν0 .nil (R η T z b a) Fin.elim0)) := by
  have hred := WHRed.iota (E := E) (η := η) (ls₁ := Fin.elim0) (ls₂ := Fin.elim0) (l := .succ .zero)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms := fun _ => mot η T) (mins := mins η T z b) (s := 0)
    (c := 1) (is := Fin.elim0) (fds := Fin.elim0) (recFds := ![a])
  rw [iotaRhs_N1 hn] at hred
  refine (snd hE HS .nil (WHRedS.defeq hE .nil (.single hred)
    (R_ty hn hT hz hb (mS_typed hn ha))) trivial).1.trans ?_
  rw [den_app, den_app]
  have g0 : CtxVal E M H ν0 (Ctx.nil : Ctx ζ 0 0 0) Fin.elim0 := trivial
  have ma := (snd hE HS .nil ha g0).2
  have c1 := conv hn hT (v1 (E := E) hn hT)
  have h1 := app_den_lam hE HS .nil ⟨_, mN_typed hn⟩ (Defeq.lamDF c1.left hT.ty hT.ty hb hb) g0 ma
  have g1 := ctxVal_mem g0 ma
  have mr := (snd hE HS .nil (Defeq.defeqDF (conv hn hT ha) (R_ty hn hT hz hb ha)) g0).2
  have mr' : M.Mem (den E M H ν0 .nil (R η T z b a) Fin.elim0)
      (M.decode (den E M H ν0 (Ctx.nil.snoc (mN η)) (.app (mot η T) (.var (Fin.last 0)))
        (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (den E M H ν0 .nil a Fin.elim0)))) := by
    rw [(snd hE HS (ctx1 hn hT) c1 g1).1, hD]; rw [hD] at mr; exact mr
  have h2 := app_den_lam hE HS (ctx1 hn hT) ⟨_, c1.left⟩ hb g1 mr'
  exact (congrArg (fun f => M.app f _) h1).trans h2

end

end LitInj

open LitInj

/-- **The literals have pairwise different values in every set model of the environment.** -/
theorem lit_inj (hE : EnvWF E) (hn : (E.get η).block = nBlock) (N : SetModelOf.{u} E) :
    ∀ k k', N.val (natLitM η k) = N.val (natLitM η k') → k = k' := by
  have HS : HeadSound E N.M N.H ν0 := headSound_of_ok hE (N.models.ok hE) ν0
  -- the predecessor
  have hNn := clN (E := E) hn
  have hv := v1 (E := E) (T := fun {_} => mN η) hn hNn
  have hbp : E[(Ctx.nil.snoc (mN η)).snoc (.app (mot η (fun {_} => mN η)) (.var (Fin.last 0)))] ⊢
      (Expr.var (Fin.last 0)).wk : (mN η : Expr ζ 0 2) := by
    have h2 := hv.wk (.app (mot η (fun {_} => mN η)) (.var (Fin.last 0)))
    rwa [show (mN η : Expr ζ 0 1).wk = mN η by rw [← Expr.subst_wk, hNn.sub]] at h2
  have hDN : ∀ {n : ℕ} (Γ : Ctx ζ 0 0 n) γ, den E N.M N.H ν0 Γ (mN η) γ =
      den E N.M N.H ν0 .nil (mN η) Fin.elim0 := fun Γ γ => by
    rw [mN, mN, den_ind, den_ind]; congr 1 <;> (funext i; exact i.elim0)
  have pred : ∀ k k', N.val (natLitM η (k + 1)) = N.val (natLitM η (k' + 1)) →
      N.val (natLitM η k) = N.val (natLitM η k') := by
    intro k k' h
    have key : ∀ j, den E N.M N.H ν0 .nil (R η (fun {_} => mN η) (mZ η) (Expr.var (Fin.last 0)).wk
        (natLitM η (j + 1))) Fin.elim0 = N.val (natLitM η j) := fun j => by
      rw [natLitM_succ, den_RS hn hNn (mZ_typed hn) hbp hE HS (natLit_typed hn j) hDN]
      show den _ _ _ _ _ (.var (Fin.last 0).castSucc) _ = _
      rw [den_var]; rfl
    rw [← key k, ← key k', R, R, den_recr, den_recr]
    exact congrArg _ h
  -- the test for zero, with the values `True` and `False`
  let Tr : ∀ {n : ℕ}, Expr ζ 0 n :=
    .forallE (.sort .zero) (.forallE (.var (Fin.last _)) (.var (Fin.last _).castSucc))
  let Fa : ∀ {n : ℕ}, Expr ζ 0 n := .forallE (.sort .zero) (.var (Fin.last _))
  have hP := clP (E := E)
  have hFa : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ (Fa : Expr ζ 0 n) : .sort .zero := by
    intro n Γ
    have hl : E[Γ.snoc (.sort .zero)] ⊢ .var (Fin.last n) : .sort .zero := by
      have h := Defeq.var (E := E) (Γ := Γ.snoc (.sort .zero)) (v := Fin.last n) (l := .succ .zero)
        (by rw [Ctx.get_last]; exact .sortDF)
      rw [Ctx.get_last] at h; exact h
    refine .defeqDF (l := .succ .zero) ?_ (.forallEDF .sortDF hl hl)
    rw [Level.imax_zero]; exact .sortDF
  have hTr : E[.nil] ⊢ (Tr : Expr ζ 0 0) : .sort .zero := by
    refine .defeqDF (l := .succ .zero) ?_ (.forallEDF .sortDF
      (.forallEDF (.var .sortDF) (.var .sortDF) (.var .sortDF))
      (.forallEDF (.var .sortDF) (.var .sortDF) (.var .sortDF)))
    rw [Level.imax_zero, Level.imax_zero]; exact .sortDF
  have hid : E[.nil] ⊢ (.lam (.sort .zero) (.lam (.var (Fin.last _)) (.var (Fin.last _))) : Expr ζ 0 0) :
      Tr :=
    .lamDF .sortDF (.forallEDF (.var .sortDF) (.var .sortDF) (.var .sortDF))
      (.forallEDF (.var .sortDF) (.var .sortDF) (.var .sortDF))
      (.lamDF (.var .sortDF) (.var .sortDF) (.var .sortDF) (.var (.var .sortDF)) (.var (.var .sortDF)))
      (.lamDF (.var .sortDF) (.var .sortDF) (.var .sortDF) (.var (.var .sortDF)) (.var (.var .sortDF)))
  have g0 : CtxVal E N.M N.H ν0 (Ctx.nil : Ctx ζ 0 0 0) Fin.elim0 := trivial
  have zero : ∀ j, N.val (natLitM η 0) ≠ N.val (natLitM η (j + 1)) := by
    intro j h
    have a0 := den_R0 (T := fun {_} => .sort .zero) (z := Tr) (b := Fa) hn hP hTr hFa hE HS
    have a1 := den_RS (T := fun {_} => .sort .zero) (z := Tr) (b := Fa) hn hP hTr hFa hE HS
      (natLit_typed hn j) (D := sortVal N.M ν0 .zero) (fun Γ γ => den_sort _)
    have hm := (snd hE HS .nil hid g0).2
    have e : den E N.M N.H ν0 .nil (R η (fun {_} => .sort .zero) Tr Fa (mZ η)) Fin.elim0 =
        den E N.M N.H ν0 .nil (R η (fun {_} => .sort .zero) Tr Fa (mS η (natLitM η j))) Fin.elim0 := by
      rw [R, R, den_recr, den_recr, ← natLitM_zero, ← natLitM_succ]
      exact congrArg _ h
    rw [← a0, e, a1] at hm
    have g1 := ctxVal_mem g0 (snd hE HS .nil (natLit_typed hn j) g0).2
    let F : N.M.Ty := ⟨0, N.M.propEquiv.symm ⟨False⟩⟩
    have hF : N.M.Mem (N.M.tyVal F) (N.M.decode (sortVal N.M ν0 .zero)) := tyVal_mem_sortVal _ rfl
    have hcv := conv (T := fun {_} => .sort .zero) hn hP (v1 (E := E) hn hP)
    have hR := (snd hE HS .nil (Defeq.defeqDF (conv hn hP (natLit_typed hn j))
      (R_ty hn hP hTr hFa (natLit_typed hn j))) g0).2
    have g2 := ctxVal_mem (t := .app (mot η (fun {_} => .sort .zero)) (.var (Fin.last 0))) g1
      (x := den E N.M N.H ν0 .nil (R η (fun {_} => .sort .zero) Tr Fa (natLitM η j)) Fin.elim0) (by
        rw [(snd hE HS (ctx1 hn hP) hcv g1).1, den_sort]; rw [den_sort] at hR; exact hR)
    have hΓ2 := (ctx1 (E := E) hn hP).snoc ⟨_, hcv.left⟩
    have hap := mem_appM hE HS hΓ2 (t := .sort .zero) (t' := .var (Fin.last _)) .sortDF (.var .sortDF)
      g2 hm (a := N.M.tyVal F) (by rw [den_sort]; exact hF)
    rw [den_var] at hap
    change N.M.Mem _ (N.M.decode (N.M.tyVal F)) at hap
    rw [N.M.decode_tyVal] at hap
    obtain ⟨y, -⟩ := hap
    have := (N.M.prop_nonempty_iff _).1 ⟨y⟩
    change (N.M.propEquiv (N.M.propEquiv.symm ⟨False⟩)).down at this
    rw [Equiv.apply_symm_apply] at this
    exact this
  intro k
  induction k with
  | zero =>
    intro k' h
    cases k' with
    | zero => rfl
    | succ j => exact absurd h (zero j)
  | succ k ih =>
    intro k' h
    cases k' with
    | zero => exact absurd h.symm (zero k)
    | succ j => rw [ih j (pred k j h)]

/-- **An equation proved in the environment holds in every set model.** -/
theorem val_eq_of_proof (hE : EnvWF E) {ηeq : Head ζ (.inductive Eq.sig)}
    (heq : (E.get ηeq).block = Eq.block) {T a b p : Expr ζ 0 0} {l : Level 0} (hT : E[.nil] ⊢ T : .sort l)
    (ha : E[.nil] ⊢ a : T) (hb : E[.nil] ⊢ b : T) (hp : E[.nil] ⊢ p : Quot.eqApp ηeq l T a b)
    (N : SetModelOf.{u} E) : N.val a = N.val b := by
  have hOK := N.models.ok hE
  have HS : HeadSound E N.M N.H ν0 := headSound_of_ok hE hOK ν0
  have g0 : CtxVal E N.M N.H ν0 (Ctx.nil : Ctx ζ 0 0 0) Fin.elim0 := trivial
  have mT := (snd hE HS .nil hT g0).2
  rw [den_sort] at mT
  exact eq_of_mem (IndInterp.eqValid _ _ hE (hOK.ind _) heq) mT (snd hE HS .nil ha g0).2
    (snd hE HS .nil hb g0).2 (snd hE HS .nil hp g0).2

section value

open NaturalModel.SetModel.Real (RParams ErParams Ev)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi (QL)
open NaturalModel.Struct3.SK (TreeRelK)
open NaturalModel.Struct3.SK.GP
open AsmNat (enc)

variable {κ : ℕ → Cardinal.{u}} {hm : StrictMono κ} {hi : ∀ n, (κ n).IsInaccessible} {ρ : RParams}
  {W : TreeRelK (MR hm hi ρ) LBTerm} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} {C : HeadClass ζ}

/-- **The value theorem with a unique number**: one model alone determines `k`. -/
theorem _root_.NaturalModel.Struct3.Certd.value_unique
    (h : Certd (SR hm hi ρ) (QL hm hi ρ) (NaturalModel.Struct3.SK.structInterpK (SKX hm hi W)) E H Ep C)
    (hT : TowerModels hm hi E) (hN : NatAt hm hi W E H η)
    {A : Allow ζ} (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) (hL : InLang E pf A η) {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : mN η)
    (hu : Uses pf A .nil t) :
    ∃ k : ℕ, Ev ρ (erS Ep pf .nil t) (enc k) ∧
      ∀ (N : SetModelOf.{u} E) (j : ℕ), N.val t = N.val (natLitM η j) ↔ j = k := by
  obtain ⟨k, hk, hv⟩ := h.value hT hN hA hpf hL ht hu
  exact ⟨k, hk, fun N j => ⟨fun hj => lit_inj h.wf hN.1 N _ _ (hj.symm.trans (hv N)), fun hj => hj ▸ hv N⟩⟩

end value

end NaturalModel.Tower.Cmp
