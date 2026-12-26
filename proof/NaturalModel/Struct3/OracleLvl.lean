import NaturalModel.Struct3.MetaStruct
import MetaleanExt.Compat.Typing.Inversion
import NaturalModel.Struct3.FundThmX

/-!
# A proof oracle by level inference

`erS` needs a proof oracle: for a typed term, is the sort of its type `Prop`? `canonPf` reads the
level off a chosen typing (noncomputable). Here:

* `lvlE E cl e`: the level of the sort of the type of `e`, computed from the syntax alone, without
  reduction: at variables from the levels `cl` of the context, at `Sort u` (`u + 2`), `∀`, `λ`,
  the type formers, constructors and recursors of inductive types; `none` elsewhere (applications,
  constants, `let`, quotients). `ctxLevels E Γ`: the levels of the variables of `Γ`.
* `lvlE_sound`: when `lvlE` answers `k`, every type `T` of `e` in a well-formed context has sort
  `l` with `l.eval ν0 = k` (inversion, uniqueness of types and injectivity of sorts).
* `pfL E`: the oracle that answers by `lvlE` where it is defined and by `canonPf E` elsewhere;
  `pfL_ok`: `OracleOK E (pfL E)` for every well-formed `E`. It is computable on the terms where
  `lvlE` is defined.
* `InFrag e`: `e` has no `let` and no quotient node. `erS_agree`, `uses_agree`: two correct
  oracles give the same erasure and the same `Uses` on every typed term of the fragment.
  `vdecide_struct_oracle`: `vdecide_struct` with the run and `Uses` checked at any correct
  oracle and `OpenCases` at `canonPf`.
* `erSS`: `erS` by structural recursion (`let` sent to `□`), equal to `erS` on terms without
  `let` (`erSS_eq`); the kernel evaluates it.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev)

variable {ζ : Sigs}

/-! ## Level inference -/

section infer

variable (E : Env ζ)

/-- **The level of the sort of the type of `e`**, from the levels `cl` of the sorts of the types
of the variables. -/
def lvlE : {n : Nat} → (Fin n → Option Nat) → Expr ζ 0 n → Option Nat
  | _, cl, .var v => cl v
  | _, _, .sort u => some (u.eval ν0 + 2)
  | _, cl, .forallE A B =>
    match lvlE cl A with
    | some a =>
      match lvlE (Fin.snoc (α := fun _ => Option Nat) cl (some (a - 1))) B with
      | some b => some (Nat.imax (a - 1) (b - 1) + 1)
      | none => none
    | none => none
  | _, _, .ind η _ ls _ _ => some ((E.get η).block.level{ls}.eval ν0 + 1)
  | _, cl, .lam t b =>
    match lvlE cl t with
    | some a =>
      match lvlE (Fin.snoc (α := fun _ => Option Nat) cl (some (a - 1))) b with
      | some c => some (Nat.imax (a - 1) c)
      | none => none
    | none => none
  | _, _, .ctor η _ _ ls _ _ _ => some ((E.get η).block.level{ls}.eval ν0)
  | _, _, .recr _ _ _ l _ _ _ _ _ => some (l.eval ν0)
  | _, _, _ => none

/-- The levels of the sorts of the types of the variables of `Γ`. -/
def ctxLevels : {n : Nat} → Ctx ζ 0 0 n → Fin n → Option Nat
  | _, .nil => Fin.elim0
  | _, .snoc Γ t => Fin.snoc (α := fun _ => Option Nat) (ctxLevels Γ)
      ((lvlE E (ctxLevels Γ) t).map (· - 1))

open Classical in
/-- **The oracle by level inference**, `canonPf` where `lvlE` is undefined. -/
noncomputable def pfL : ProofOracle ζ :=
  fun Γ e => match lvlE E (ctxLevels E Γ) e with
    | some k => decide (k = 0)
    | none => canonPf E Γ e

/-- The computable oracle: `lvlE` where it is defined, `false` elsewhere. It agrees with `pfL E`
wherever `lvlE` is defined (`pfL_eq_pfC`); it is correct only there. -/
def pfC : ProofOracle ζ :=
  fun Γ e => match lvlE E (ctxLevels E Γ) e with
    | some k => decide (k = 0)
    | none => false

theorem pfL_eq_pfC {n : Nat} {Γ : Ctx ζ 0 0 n} {e : Expr ζ 0 n} {k : Nat}
    (h : lvlE E (ctxLevels E Γ) e = some k) : pfL E Γ e = pfC E Γ e := by
  simp only [pfL, pfC, h]

end infer

/-! ## Soundness -/

section sound

variable {E : Env ζ} (hE : EnvWF E)
include hE

/-- Two types related by conversion have the same sort. -/
theorem sort_eq_of_typeEq {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {T₁ T₂ : Expr ζ 0 n}
    (h : E[Γ] ⊢ T₁ ≡ T₂ typ) : ∀ {l₁ l₂ : Level 0}, E[Γ] ⊢ T₁ : .sort l₁ → E[Γ] ⊢ T₂ : .sort l₂ →
      l₁ = l₂ := by
  induction h with
  | single hs =>
    intro l₁ l₂ h1 h2
    obtain ⟨u, hu⟩ := hs
    have e1 := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hu.left h1)
    have e2 := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hu.right h2)
    exact e1.symm.trans e2
  | tail _ hs ih =>
    intro l₁ l₂ h1 h2
    obtain ⟨u, hu⟩ := hs
    have e1 := ih h1 hu.left
    have e2 := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hu.right h2)
    exact e1.trans e2

/-- The levels `cl` are those of the context. -/
def CLOK {n : Nat} (Γ : Ctx ζ 0 0 n) (cl : Fin n → Option Nat) : Prop :=
  ∀ v k, cl v = some k → ∃ l : Level 0, E[Γ] ⊢ Γ.get v : .sort l ∧ l.eval ν0 = k

omit hE in
theorem clok_snoc {n : Nat} {Γ : Ctx ζ 0 0 n} {cl : Fin n → Option Nat} (hcl : CLOK (E := E) Γ cl)
    {t : Expr ζ 0 n} {u : Level 0} (ht : E[Γ] ⊢ t : .sort u) {k : Nat} (hk : u.eval ν0 = k) :
    CLOK (E := E) (Γ.snoc t) (Fin.snoc (α := fun _ => Option Nat) cl (some k)) := by
  intro v k' hv
  by_cases h : v.val = n
  · have hv' : v = Fin.last n := Fin.ext h
    subst hv'
    simp only [Fin.snoc_last, Option.some.injEq] at hv
    subst hv
    refine ⟨u, ?_, hk⟩
    rw [show Ctx.get (Fin.last n) (Γ.snoc t) = t.wk by simp!]
    exact ht.wk t
  · have hlt : v.val < n := by have := v.isLt; omega
    have e : v = (v.castLT hlt).castSucc := Fin.ext rfl
    rw [e, Fin.snoc_castSucc] at hv
    obtain ⟨l, hl, hle⟩ := hcl _ _ hv
    refine ⟨l, ?_, hle⟩
    rw [e, Ctx.get_castSucc]
    exact hl.wk t

theorem typ_sort {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (u : Level 0) :
    E[Γ] ⊢ (.sort u : Expr ζ 0 n) : .sort (.succ u) := .sortDF

/-- **Soundness of level inference.** -/
theorem lvlE_sound : ∀ {n : Nat} (e : Expr ζ 0 n) {Γ : Ctx ζ 0 0 n} {cl : Fin n → Option Nat}
    {k : Nat}, CLOK (E := E) Γ cl → E[Γ] ⊢ ok → lvlE E cl e = some k →
    ∀ {T : Expr ζ 0 n} {l : Level 0}, E[Γ] ⊢ e : T → E[Γ] ⊢ T : .sort l → l.eval ν0 = k := by
  intro n e
  induction e with
  | var v =>
    intro Γ cl k hcl hΓ hk T l he hT
    obtain ⟨l', hl', hle⟩ := hcl v k hk
    rw [sort_eq_of_typeEq hE hΓ (Defeq.var_inv he) hT hl', hle]
  | sort u =>
    intro Γ cl k hcl hΓ hk T l he hT
    simp only [lvlE, Option.some.injEq] at hk
    rw [sort_eq_of_typeEq hE hΓ (Defeq.sort_inv he) hT (typ_sort hE hΓ _), ← hk]
    simp
  | forallE A B ihA ihB =>
    intro Γ cl k hcl hΓ hk T l he hT
    simp only [lvlE] at hk
    split at hk
    · rename_i a ha
      split at hk
      · rename_i b hb
        simp only [Option.some.injEq] at hk
        obtain ⟨l₁, l₂, hA, hB, hTe⟩ := Defeq.forallE_ty_inv he
        have ea := ihA hcl hΓ ha hA (typ_sort hE hΓ _)
        simp only [Level.eval_succ] at ea
        have hcl' := clok_snoc hcl hA (k := a - 1) (by omega)
        have hΓ' : E[Γ.snoc A] ⊢ ok := .snoc hΓ ⟨_, hA⟩
        have eb := ihB hcl' hΓ' hb hB (typ_sort hE hΓ' _)
        simp only [Level.eval_succ] at eb
        rw [sort_eq_of_typeEq hE hΓ hTe hT (typ_sort hE hΓ _), ← hk]
        simp only [Level.eval_succ, Level.eval_imax]
        congr 2 <;> omega
      · exact absurd hk (by simp)
    · exact absurd hk (by simp)
  | ind η s ls ps is =>
    intro Γ cl k hcl hΓ hk T l he hT
    simp only [lvlE, Option.some.injEq] at hk
    obtain ⟨_, _, _, _, hTe⟩ := Defeq.ind_inv he
    rw [sort_eq_of_typeEq hE hΓ hTe hT (typ_sort hE hΓ _), ← hk]
    simp
  | lam t b iht ihb =>
    intro Γ cl k hcl hΓ hk T l he hT
    simp only [lvlE] at hk
    split at hk
    · rename_i a ha
      split at hk
      · rename_i c hc
        simp only [Option.some.injEq] at hk
        obtain ⟨t', -, hb, hTe⟩ := Defeq.lam_inv he
        obtain ⟨u₀, hPi⟩ := hTe.right
        obtain ⟨l₁, l₂, ht, ht', hPe⟩ := Defeq.forallE_ty_inv hPi
        have ea := iht hcl hΓ ha ht (typ_sort hE hΓ _)
        simp only [Level.eval_succ] at ea
        have hcl' := clok_snoc hcl ht (k := a - 1) (by omega)
        have hΓ' : E[Γ.snoc t] ⊢ ok := .snoc hΓ ⟨_, ht⟩
        have ec := ihb hcl' hΓ' hc hb ht'
        have e0 : u₀ = .imax l₁ l₂ := TypeEq.sort_inj hE hΓ hPe
        rw [sort_eq_of_typeEq hE hΓ hTe hT hPi, e0, ← hk, Level.eval_imax]
        congr 1 <;> omega
      · exact absurd hk (by simp)
    · exact absurd hk (by simp)
  | ctor η s c ls ps fds recFds _ _ _ =>
    intro Γ cl k hcl hΓ hk T l he hT
    simp only [lvlE, Option.some.injEq] at hk
    obtain ⟨_, _, _, _, _, _, hI, hTe⟩ := Defeq.ctor_inv he
    rw [sort_eq_of_typeEq hE hΓ hTe hT hI.left, ← hk]
  | recr η s ls lr ps ms mins is maj _ _ _ _ _ =>
    intro Γ cl k hcl hΓ hk T l he hT
    simp only [lvlE, Option.some.injEq] at hk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hM, hTe⟩ := Defeq.recr_inv he
    rw [sort_eq_of_typeEq hE hΓ hTe hT hM.left, ← hk]
  | _ =>
    intro Γ cl k hcl hΓ hk
    simp [lvlE] at hk

theorem ctxLevels_ok : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ok → CLOK (E := E) Γ (ctxLevels E Γ) := by
  intro n Γ hΓ
  induction hΓ with
  | nil => intro v; exact v.elim0
  | @snoc n Γ t hΓ ht ih =>
    obtain ⟨u, hu⟩ := ht
    show CLOK (Γ.snoc t) (Fin.snoc (α := fun _ => Option Nat) (ctxLevels E Γ)
      ((lvlE E (ctxLevels E Γ) t).map (· - 1)))
    cases hk : lvlE E (ctxLevels E Γ) t with
    | some a =>
      have ea := lvlE_sound hE t ih hΓ hk hu (typ_sort hE hΓ _)
      simp only [Level.eval_succ] at ea
      have := clok_snoc ih hu (k := a - 1) (by omega)
      simpa using this
    | none =>
      intro v k hv
      by_cases h : v.val = n
      · have hv' : v = Fin.last n := Fin.ext h
        subst hv'
        rw [Fin.snoc_last] at hv
        exact absurd hv (by simp)
      · have hlt : v.val < n := by have := v.isLt; omega
        have e : v = (v.castLT hlt).castSucc := Fin.ext rfl
        rw [e, Fin.snoc_castSucc] at hv
        obtain ⟨l, hl, hle⟩ := ih _ _ hv
        refine ⟨l, ?_, hle⟩
        rw [e, Ctx.get_castSucc]
        exact hl.wk t

/-- **The oracle by level inference is correct** for every well-formed environment. -/
theorem pfL_ok : OracleOK E (pfL E) := by
  intro n Γ e t l hΓ he ht
  show (match lvlE E (ctxLevels E Γ) e with
    | some k => decide (k = 0)
    | none => canonPf E Γ e) = true ↔ _
  split
  · rename_i k hk
    have := lvlE_sound hE e (ctxLevels_ok hE hΓ) hΓ hk he ht
    rw [this]; simp
  · exact canonPf_ok hE _ _ _ _ hΓ he ht

end sound

/-! ## Agreement of correct oracles -/

/-- Terms without `let` and without the term formers of quotients. -/
def InFrag : {n : Nat} → Expr ζ 0 n → Prop
  | _, .ctor _ _ _ _ _ fds recFds => (∀ f, InFrag (fds f)) ∧ ∀ f, InFrag (recFds f)
  | _, .recr _ _ _ _ _ _ mins _ maj => (∀ s c, InFrag (mins s c)) ∧ InFrag maj
  | _, .app f a => InFrag f ∧ InFrag a
  | _, .lam _ b => InFrag b
  | _, .quotMk .. => False
  | _, .quotLift .. => False
  | _, .quotInd .. => False
  | _, .letE .. => False
  | _, _ => True

section agree

variable {E : Env ζ} (hE : EnvWF E) {pf pf' : ProofOracle ζ} (hpf : OracleOK E pf)
  (hpf' : OracleOK E pf')
include hE hpf hpf'

theorem pf_agree {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e T : Expr ζ 0 n}
    (he : E[Γ] ⊢ e : T) : pf Γ e = pf' Γ e := by
  obtain ⟨l, hl⟩ := he.regular
  exact Bool.eq_iff_iff.2 ((hpf _ _ _ _ hΓ he hl).trans (hpf' _ _ _ _ hΓ he hl).symm)

omit hpf hpf' in
theorem ctx_ok_of_lam {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    {b : Expr ζ 0 (n + 1)} {T : Expr ζ 0 n} (he : E[Γ] ⊢ .lam t b : T) :
    ∃ T', E[Γ.snoc t] ⊢ ok ∧ E[Γ.snoc t] ⊢ b : T' := by
  obtain ⟨t', -, hb, hTe⟩ := Defeq.lam_inv he
  obtain ⟨u₀, hPi⟩ := hTe.right
  obtain ⟨l₁, _, ht, _, _⟩ := Defeq.forallE_ty_inv hPi
  exact ⟨t', .snoc hΓ ⟨_, ht⟩, hb⟩

variable (Ep : ErParams ζ) (A : Allow ζ)

/-- **Two correct oracles give the same erasure** on every typed term of the fragment. -/
theorem erS_agree : ∀ {n : Nat} (e : Expr ζ 0 n) {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n},
    E[Γ] ⊢ ok → E[Γ] ⊢ e : T → InFrag e → erS Ep pf Γ e = erS Ep pf' Γ e := by
  intro n e
  induction e with
  | var v =>
    intro Γ T hΓ he _
    rw [erS_var, erS_var, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he]
  | const η ls =>
    intro Γ T hΓ he _
    rw [erS, erS, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he]
  | ctor η s c ls ps fds recFds _ ihf ihr =>
    intro Γ T hΓ he hfr
    obtain ⟨_, _, _, _, hf, hr, _⟩ := Defeq.ctor_inv he
    have h1 : ∀ f, erS Ep pf Γ (fds f) = erS Ep pf' Γ (fds f) :=
      fun f => ihf f hΓ (hf f).right (hfr.1 f)
    have h2 : ∀ f, erS Ep pf Γ (recFds f) = erS Ep pf' Γ (recFds f) :=
      fun f => ihr f hΓ (hr f).right (hfr.2 f)
    rw [erS, erS, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he]
    simp only [h1, h2]
  | recr η s ls l ps ms mins is maj _ _ ihm _ ihmaj =>
    intro Γ T hΓ he hfr
    obtain ⟨_, _, _, _, _, _, _, _, hmins, _, hmaj, _⟩ := Defeq.recr_inv he
    have h1 : ∀ s c, erS Ep pf Γ (mins s c) = erS Ep pf' Γ (mins s c) :=
      fun s c => ihm s c hΓ (hmins s c).right (hfr.1 s c)
    have h2 : erS Ep pf Γ maj = erS Ep pf' Γ maj := ihmaj hΓ hmaj.right hfr.2
    rw [erS, erS, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he]
    simp only [h1, h2]
  | app f a ihf iha =>
    intro Γ T hΓ he hfr
    obtain ⟨_, _, hf, ha, _⟩ := Defeq.app_inv he
    rw [erS_app, erS_app, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he, ihf hΓ hf hfr.1,
      iha hΓ ha hfr.2]
  | lam t b _ ihb =>
    intro Γ T hΓ he hfr
    obtain ⟨T', hΓ', hb⟩ := ctx_ok_of_lam hE hΓ he
    rw [erS_lam, erS_lam, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he, ihb hΓ' hb hfr]
  | quotMk => intro _ _ _ _ hfr; exact hfr.elim
  | quotLift => intro _ _ _ _ hfr; exact hfr.elim
  | quotInd => intro _ _ _ _ hfr; exact hfr.elim
  | letE => intro _ _ _ _ hfr; exact hfr.elim
  | _ => intro _ _ _ _ _; rw [erS, erS]

/-- **Two correct oracles give the same `Uses`** on every typed term of the fragment. -/
theorem uses_agree : ∀ {n : Nat} (e : Expr ζ 0 n) {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n},
    E[Γ] ⊢ ok → E[Γ] ⊢ e : T → InFrag e → (Uses pf A Γ e ↔ Uses pf' A Γ e) := by
  intro n e
  induction e with
  | const η ls =>
    intro Γ T hΓ he _
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he]
  | ctor η s c ls ps fds recFds _ ihf ihr =>
    intro Γ T hΓ he hfr
    obtain ⟨_, _, _, _, hf, hr, _⟩ := Defeq.ctor_inv he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he]
    refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
    · exact forall_congr' fun f => ihf f hΓ (hf f).right (hfr.1 f)
    · exact forall_congr' fun f => ihr f hΓ (hr f).right (hfr.2 f)
  | recr η s ls l ps ms mins is maj _ _ ihm _ ihmaj =>
    intro Γ T hΓ he hfr
    obtain ⟨_, _, _, _, _, _, _, _, hmins, _, hmaj, _⟩ := Defeq.recr_inv he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he]
    refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
    · exact forall_congr' fun s => forall_congr' fun c => ihm s c hΓ (hmins s c).right (hfr.1 s c)
    · exact ihmaj hΓ hmaj.right hfr.2
  | app f a ihf iha =>
    intro Γ T hΓ he hfr
    obtain ⟨_, _, hf, ha, _⟩ := Defeq.app_inv he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he]
    exact or_congr Iff.rfl (and_congr (ihf hΓ hf hfr.1) (iha hΓ ha hfr.2))
  | lam t b _ ihb =>
    intro Γ T hΓ he hfr
    obtain ⟨T', hΓ', hb⟩ := ctx_ok_of_lam hE hΓ he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he]
    exact or_congr Iff.rfl (ihb hΓ' hb hfr)
  | quotMk => intro _ _ _ _ hfr; exact hfr.elim
  | quotLift => intro _ _ _ _ hfr; exact hfr.elim
  | quotInd => intro _ _ _ _ hfr; exact hfr.elim
  | letE => intro _ _ _ _ hfr; exact hfr.elim
  | _ => intro _ _ _ _ _; rw [Uses, Uses]

end agree

/-! ## `vdecide_struct` at any correct oracle -/

universe u

/-- **`vdecide_struct` with the run and `Uses` at any correct oracle**: `OpenCases` at
`canonPf`, the main term in the fragment. -/
theorem vdecide_struct_oracle {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
    {S : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {A : Allow ζ} {pf : ProofOracle ζ}
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hc : Ep.Closed) (OC : OpenCases E H S Ep (canonPf E) A) {t tB ttrue : Expr ζ 0 0}
    (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t) (hu : Uses pf A Ctx.nil t) {vtrue : LBTerm}
    (hfo : ∀ o, S.RelO (M.decode (den E M H ν0 Ctx.nil tB Fin.elim0)) o vtrue →
      o = den E M H ν0 Ctx.nil ttrue Fin.elim0)
    (hev : Ev ρ (erS Ep pf Ctx.nil t) vtrue) :
    den E M H ν0 Ctx.nil t Fin.elim0 = den E M H ν0 Ctx.nil ttrue Fin.elim0 := by
  refine vdecide_struct hE HS (canonPf_ok hE) hc OC hty
    ((uses_agree hE hpf (canonPf_ok hE) A t .nil hty hfr).1 hu) hfo ?_
  rw [← erS_agree hE hpf (canonPf_ok hE) Ep t .nil hty hfr]
  exact hev

/-! ## A structural erasure for the kernel -/

/-- `erS` by structural recursion, `let` sent to `□`. -/
def erSS (Ep : ErParams ζ) (pf : ProofOracle ζ) : {n : Nat} → Ctx ζ 0 0 n → Expr ζ 0 n → LBTerm
  | n, Γ, e@(.var v) => boxIf pf Γ e (.bvar (n - 1 - v.val))
  | _, _, .sort _ => .box
  | _, Γ, e@(.const η _) => boxIf pf Γ e (Ep.cst η)
  | _, _, .ind .. => .box
  | _, Γ, e@(.ctor η s c _ _ fds recFds) =>
    boxIf pf Γ e (Ep.ctor η s.val c.val
      (List.ofFn (fun f => erSS Ep pf Γ (fds f)) ++ List.ofFn (fun f => erSS Ep pf Γ (recFds f))))
  | _, Γ, e@(.recr η s _ _ _ _ mins _ maj) =>
    boxIf pf Γ e (Ep.recr η s.val
      (List.flatten (List.ofFn fun s => List.ofFn fun c => erSS Ep pf Γ (mins s c))) (erSS Ep pf Γ maj))
  | _, _, .quot .. => .box
  | _, Γ, e@(.quotMk _ _ _ _ a) => boxIf pf Γ e (erSS Ep pf Γ a)
  | _, Γ, e@(.quotLift _ _ _ _ _ _ f _ a) => boxIf pf Γ e (.app (erSS Ep pf Γ f) (erSS Ep pf Γ a))
  | _, Γ, e@(.quotInd _ _ _ _ _ f a) => boxIf pf Γ e (.app (erSS Ep pf Γ f) (erSS Ep pf Γ a))
  | _, Γ, e@(.app f a) => boxIf pf Γ e (.app (erSS Ep pf Γ f) (erSS Ep pf Γ a))
  | _, Γ, e@(.lam t b) => boxIf pf Γ e (.lambda .anon (erSS Ep pf (Γ.snoc t) b))
  | _, _, .forallE .. => .box
  | _, _, .letE .. => .box

/-- `erSS` is `erS` on the fragment. -/
theorem erSS_eq (Ep : ErParams ζ) (pf : ProofOracle ζ) : ∀ {n : Nat} (e : Expr ζ 0 n)
    (Γ : Ctx ζ 0 0 n), InFrag e → erSS Ep pf Γ e = erS Ep pf Γ e := by
  intro n e
  induction e with
  | var v => intro Γ _; rw [erS_var, erSS]
  | ctor η s c ls ps fds recFds _ ihf ihr =>
    intro Γ hfr
    have h1 : ∀ f, erSS Ep pf Γ (fds f) = erS Ep pf Γ (fds f) := fun f => ihf f Γ (hfr.1 f)
    have h2 : ∀ f, erSS Ep pf Γ (recFds f) = erS Ep pf Γ (recFds f) := fun f => ihr f Γ (hfr.2 f)
    rw [erS, erSS]
    simp only [h1, h2]
  | recr η s ls l ps ms mins is maj _ _ ihm _ ihmaj =>
    intro Γ hfr
    have h1 : ∀ s c, erSS Ep pf Γ (mins s c) = erS Ep pf Γ (mins s c) :=
      fun s c => ihm s c Γ (hfr.1 s c)
    have h2 : erSS Ep pf Γ maj = erS Ep pf Γ maj := ihmaj Γ hfr.2
    rw [erS, erSS]
    simp only [h1, h2]
  | app f a ihf iha => intro Γ hfr; rw [erS_app, erSS, ihf Γ hfr.1, iha Γ hfr.2]
  | lam t b _ ihb => intro Γ hfr; rw [erS_lam, erSS, ihb _ hfr]
  | quotMk => intro _ hfr; exact hfr.elim
  | quotLift => intro _ hfr; exact hfr.elim
  | quotInd => intro _ hfr; exact hfr.elim
  | letE => intro _ hfr; exact hfr.elim
  | _ => intro _ _; rw [erS, erSS]

end NaturalModel.Struct3
