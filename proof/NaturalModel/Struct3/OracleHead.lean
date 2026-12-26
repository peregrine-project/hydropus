import NaturalModel.Struct3.OracleLvl
import MetaleanExt.Compat.Typing.TypeEq
import MetaleanExt.Compat.Typing.Inversion
import MetaleanExt.Compat.Metatheory.SubjectReduction
import MetaleanExt.Compat.Metatheory.Injectivity
import NaturalModel.Struct3.WhnfFuel

set_option autoImplicit false

/-!
# Level inference through head reduction

`lvlE` (`OracleLvl`) is `none` at applications and constants, so `pfL` falls back to the
noncomputable `canonPf` there and `erSS` does not reduce in the kernel. Here:

* `headStep E e`: one weak-head step at the head of `e`: β at a λ applied to an argument, δ at a
  definition, under application frames. `headStep_red`: it is a step of Metalean's `WHRed`.
* `tyHead E Γ e`: a type of a spine read off syntactically: the type of a variable in `Γ`, of
  a constant in `E` or of a recursor (the motive applied to the major premise), instantiated
  through the Π's of the head's type, where a head step, or else the β/ι normaliser
  `WhnfFuel.whnfF` (fuel 32), may expose the Π (β at a motive that is a λ, ι at a motive defined
  by a recursor). `tyHead_sound`: it is a type of `e` (`var_inv`, `const_inv`, `recr_inv`, `app_inv`,
  `headStep_red` with `WHRed.defeq`, `TypeEq.forallE_inj`, `TypeEq.inst_congr`).
* `lvlE2 E k Γ cl e`: `lvlE` with fuel `k`; at an application or a constant the level of the head
  reduct, and where there is none (the head is a variable, an axiom or an opaque constant) the
  level of the type `tyHead` reads off, minus one. `lvlE2_sound`: by subject reduction
  (`WHRed.defeq`) the reduct has the type of `e`; `lvl_of_tyHead` for the other case.
* `ctxLevels2`, `pfL2 E`: the context levels and the oracle by `lvlE2` (fuel `fuelL`), `canonPf`
  where `lvlE2` is undefined; `pfL2_ok : OracleOK E (pfL2 E)`. By `erS_agree`, STRUCT's erasure
  under `pfL2` is the one under `pfL` on every typed term of the fragment (`erS_eq_erSS2`), and
  `erSS` under `pfL2` reduces in the kernel at applications of λs, of definitions, of variables and
  of axioms whose types are Π's.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics

variable {ζ : Sigs}

section infer

variable (E : Env ζ)

/-- **One weak-head step** at the head of an application spine: β at a λ, δ at a definition. -/
def headStep : {n : Nat} → Expr ζ 0 n → Option (Expr ζ 0 n)
  | _, .app f a =>
    match f with
    | .lam _ b => some (b.inst a)
    | f => (headStep f).map (fun f' => .app f' a)
  | _, .const (kind := .def) η ls => some ((E.get η).defValue{ls}.wkClosed)
  | _, _ => none

/-- **The type of the head of an application spine**, read off syntactically: the type of a
variable in `Γ`, of a constant in `E`, of a recursor (its motive applied to the indices and the
major premise), and at `f a` the codomain of the type of `f` instantiated at `a` when that type is
a Π, or becomes one after one head step (β at a motive that is a λ) or after `WhnfFuel.whnfF`. -/
def tyHead : {n : Nat} → Ctx ζ 0 0 n → Expr ζ 0 n → Option (Expr ζ 0 n)
  | _, Γ, .var v => some (Γ.get v)
  | _, _, .const η ls => some ((E.get η).constType{ls}.wkClosed)
  | _, _, .recr _ s _ _ _ ms _ is maj => some (Inductive.motiveResult (ms s) is maj)
  | _, Γ, .app f a =>
    match tyHead Γ f with
    | some (.forallE _ B) => some (B.inst a)
    | some X =>
      match headStep E X with
      | some (.forallE _ B) => some (B.inst a)
      | _ =>
        match (WhnfFuel.whnfF E 32 X).1 with
        | .forallE _ B => some (B.inst a)
        | _ => none
    | none => none
  | _, _, _ => none

/-- **Level inference with head reduction**: `lvlE` with fuel; at an application or a constant
the level of its head reduct, and where there is none the level of the type `tyHead` reads off. -/
def lvlE2 : Nat → {n : Nat} → Ctx ζ 0 0 n → (Fin n → Option Nat) → Expr ζ 0 n → Option Nat
  | 0, _, _, _, _ => none
  | _ + 1, _, _, cl, .var v => cl v
  | _ + 1, _, _, _, .sort u => some (u.eval ν0 + 2)
  | k + 1, _, Γ, cl, .forallE A B =>
    match lvlE2 k Γ cl A with
    | some a =>
      match lvlE2 k (Γ.snoc A) (Fin.snoc (α := fun _ => Option Nat) cl (some (a - 1))) B with
      | some b => some (Nat.imax (a - 1) (b - 1) + 1)
      | none => none
    | none => none
  | _ + 1, _, _, _, .ind η _ ls _ _ => some ((E.get η).block.level{ls}.eval ν0 + 1)
  | k + 1, _, Γ, cl, .lam t b =>
    match lvlE2 k Γ cl t with
    | some a =>
      match lvlE2 k (Γ.snoc t) (Fin.snoc (α := fun _ => Option Nat) cl (some (a - 1))) b with
      | some c => some (Nat.imax (a - 1) c)
      | none => none
    | none => none
  | _ + 1, _, _, _, .ctor η _ _ ls _ _ _ => some ((E.get η).block.level{ls}.eval ν0)
  | _ + 1, _, _, _, .recr _ _ _ l _ _ _ _ _ => some (l.eval ν0)
  | k + 1, _, Γ, cl, .app f a =>
    match headStep E (.app f a) with
    | some e' => lvlE2 k Γ cl e'
    | none =>
      match tyHead E Γ (.app f a) with
      | some X => (lvlE2 k Γ cl X).map (· - 1)
      | none => none
  | k + 1, _, Γ, cl, .const η ls =>
    match headStep E (.const η ls) with
    | some e' => lvlE2 k Γ cl e'
    | none =>
      match tyHead E Γ (.const η ls) with
      | some X => (lvlE2 k Γ cl X).map (· - 1)
      | none => none
  | _ + 1, _, _, _, _ => none

/-- The fuel of `pfL2`. -/
def fuelL : Nat := 10000

/-- The levels of the variables of `Γ`, by `lvlE2`. -/
def ctxLevels2 : {n : Nat} → Ctx ζ 0 0 n → Fin n → Option Nat
  | _, .nil => Fin.elim0
  | _, .snoc Γ t => Fin.snoc (α := fun _ => Option Nat) (ctxLevels2 Γ)
      ((lvlE2 E fuelL Γ (ctxLevels2 Γ) t).map (· - 1))

open Classical in
/-- **The oracle by level inference with head reduction**, `canonPf` where `lvlE2` is undefined. -/
noncomputable def pfL2 : ProofOracle ζ :=
  fun Γ e => match lvlE2 E fuelL Γ (ctxLevels2 E Γ) e with
    | some k => decide (k = 0)
    | none => canonPf E Γ e

end infer

section sound

variable {E : Env ζ} (hE : EnvWF E)

omit hE in
/-- `headStep` is a weak-head step. -/
theorem headStep_red : ∀ {n : Nat} {e e' : Expr ζ 0 n}, headStep E e = some e' → E ⊢ e ⤳ e'
  | _, .app f a, e', h => by
    cases f with
    | lam t b =>
      simp only [headStep, Option.some.injEq] at h
      subst h
      exact .beta
    | _ =>
      simp only [headStep, Option.map_eq_some_iff] at h
      obtain ⟨f', hf, rfl⟩ := h
      exact .frame (K := .app a) (headStep_red hf)
  | _, .const (kind := k) η ls, e', h => by
    cases k with
    | «def» =>
      simp only [headStep, Option.some.injEq] at h
      subst h
      exact .delta
    | _ => simp [headStep] at h
  | _, .var _, _, h | _, .sort _, _, h | _, .ind .., _, h | _, .ctor .., _, h
  | _, .recr .., _, h | _, .lam .., _, h | _, .forallE .., _, h | _, .letE .., _, h
  | _, .quot .., _, h | _, .quotMk .., _, h | _, .quotLift .., _, h
  | _, .quotInd .., _, h => by simp [headStep] at h

include hE

/-- `tyHead` reads off a type of the term. -/
theorem tyHead_sound : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e X T : Expr ζ 0 n}, E[Γ] ⊢ ok →
    tyHead E Γ e = some X → E[Γ] ⊢ e : T → E[Γ] ⊢ T ≡ X typ
  | _, Γ, .var v, X, T, _, h, he => by
    simp only [tyHead, Option.some.injEq] at h
    subst h
    exact Defeq.var_inv he
  | _, Γ, .const η ls, X, T, _, h, he => by
    simp only [tyHead, Option.some.injEq] at h
    subst h
    exact he.const_inv
  | _, Γ, .recr η s ls l ps ms mins is maj, X, T, _, h, he => by
    simp only [tyHead, Option.some.injEq] at h
    subst h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h7, h8⟩ := Defeq.recr_inv he
    exact h8.trans (TypeEq.ofDefEq h7)
  | _, Γ, .app f a, X, T, hΓ, h, he => by
    simp only [tyHead] at h
    split at h
    · rename_i A B hf
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨t₁, t', hfT, ha, hT⟩ := Defeq.app_inv he
      have hπ := tyHead_sound hΓ hf hfT
      obtain ⟨_, h2, -⟩ := hπ.forallE_inj hE hΓ
      exact hT.trans (TypeEq.inst_congr h2 ha)
    · rename_i Y _ hf
      split at h
      · rename_i A B hY
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨t₁, t', hfT, ha, hT⟩ := Defeq.app_inv he
        have hπ := tyHead_sound hΓ hf hfT
        obtain ⟨u, hu⟩ := hπ.right
        have hred := TypeEq.ofDefEq (WHRed.defeq hE (headStep_red hY) hΓ hu)
        obtain ⟨_, h2, -⟩ := (hπ.trans hred).forallE_inj hE hΓ
        exact hT.trans (TypeEq.inst_congr h2 ha)
      · split at h
        · rename_i A B hW
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨t₁, t', hfT, ha, hT⟩ := Defeq.app_inv he
          have hπ := tyHead_sound hΓ hf hfT
          obtain ⟨u, hu⟩ := hπ.right
          have hred := TypeEq.ofDefEq (WHRedS.defeq hE hΓ (WhnfFuel.whnfF E 32 Y).2 hu)
          rw [hW] at hred
          obtain ⟨_, h2, -⟩ := (hπ.trans hred).forallE_inj hE hΓ
          exact hT.trans (TypeEq.inst_congr h2 ha)
        · exact absurd h (by simp)
    · exact absurd h (by simp)
  | _, _, .sort _, _, _, _, h, _ | _, _, .ind .., _, _, _, h, _ | _, _, .ctor .., _, _, _, h, _
  | _, _, .lam .., _, _, _, h, _
  | _, _, .forallE .., _, _, _, h, _ | _, _, .letE .., _, _, _, h, _
  | _, _, .quot .., _, _, _, h, _ | _, _, .quotMk .., _, _, _, h, _
  | _, _, .quotLift .., _, _, _, h, _ | _, _, .quotInd .., _, _, _, h, _ => by
    simp [tyHead] at h

/-- The level of a term from a type `tyHead` reads off. -/
theorem lvl_of_tyHead {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e X T : Expr ζ 0 n}
    {l : Level 0} (h : tyHead E Γ e = some X) (he : E[Γ] ⊢ e : T) (hT : E[Γ] ⊢ T : .sort l)
    {m' : Nat} (hX : ∀ {u : Level 0}, E[Γ] ⊢ X : .sort u → (Level.succ u).eval ν0 = m') :
    l.eval ν0 = m' - 1 := by
  have hTX := tyHead_sound hE hΓ h he
  obtain ⟨u, hu⟩ := hTX.right
  have e1 := hX hu
  rw [sort_eq_of_typeEq hE hΓ hTX hT hu]
  simp only [Level.eval_succ] at e1
  omega

/-- The head reduct has the type of the term. -/
theorem headStep_typed {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e e' T : Expr ζ 0 n}
    (h : headStep E e = some e') (he : E[Γ] ⊢ e : T) : E[Γ] ⊢ e' : T :=
  (WHRed.defeq hE (headStep_red h) hΓ he).right

/-- **Soundness of level inference with head reduction.** -/
theorem lvlE2_sound : ∀ (k : Nat) {n : Nat} (e : Expr ζ 0 n) {Γ : Ctx ζ 0 0 n}
    {cl : Fin n → Option Nat} {m : Nat}, CLOK (E := E) Γ cl → E[Γ] ⊢ ok →
    lvlE2 E k Γ cl e = some m →
    ∀ {T : Expr ζ 0 n} {l : Level 0}, E[Γ] ⊢ e : T → E[Γ] ⊢ T : .sort l → l.eval ν0 = m := by
  intro k
  induction k with
  | zero => intro n e Γ cl m _ _ hk; simp [lvlE2] at hk
  | succ k ih =>
    intro n e
    cases e with
    | var v =>
      intro Γ cl m hcl hΓ hk T l he hT
      obtain ⟨l', hl', hle⟩ := hcl v m hk
      rw [sort_eq_of_typeEq hE hΓ (Defeq.var_inv he) hT hl', hle]
    | sort u =>
      intro Γ cl m hcl hΓ hk T l he hT
      simp only [lvlE2, Option.some.injEq] at hk
      rw [sort_eq_of_typeEq hE hΓ (Defeq.sort_inv he) hT (typ_sort hE hΓ _), ← hk]
      simp
    | forallE A B =>
      intro Γ cl m hcl hΓ hk T l he hT
      simp only [lvlE2] at hk
      split at hk
      · rename_i a ha
        split at hk
        · rename_i b hb
          simp only [Option.some.injEq] at hk
          obtain ⟨l₁, l₂, hA, hB, hTe⟩ := Defeq.forallE_ty_inv he
          have ea := ih A hcl hΓ ha hA (typ_sort hE hΓ _)
          simp only [Level.eval_succ] at ea
          have hcl' := clok_snoc hcl hA (k := a - 1) (by omega)
          have hΓ' : E[Γ.snoc A] ⊢ ok := .snoc hΓ ⟨_, hA⟩
          have eb := ih B hcl' hΓ' hb hB (typ_sort hE hΓ' _)
          simp only [Level.eval_succ] at eb
          rw [sort_eq_of_typeEq hE hΓ hTe hT (typ_sort hE hΓ _), ← hk]
          simp only [Level.eval_succ, Level.eval_imax]
          congr 2 <;> omega
        · exact absurd hk (by simp)
      · exact absurd hk (by simp)
    | ind η s ls ps is =>
      intro Γ cl m hcl hΓ hk T l he hT
      simp only [lvlE2, Option.some.injEq] at hk
      obtain ⟨_, _, _, _, hTe⟩ := Defeq.ind_inv he
      rw [sort_eq_of_typeEq hE hΓ hTe hT (typ_sort hE hΓ _), ← hk]
      simp
    | lam t b =>
      intro Γ cl m hcl hΓ hk T l he hT
      simp only [lvlE2] at hk
      split at hk
      · rename_i a ha
        split at hk
        · rename_i c hc
          simp only [Option.some.injEq] at hk
          obtain ⟨t', -, hb, hTe⟩ := Defeq.lam_inv he
          obtain ⟨u₀, hPi⟩ := hTe.right
          obtain ⟨l₁, l₂, ht, ht', hPe⟩ := Defeq.forallE_ty_inv hPi
          have ea := ih t hcl hΓ ha ht (typ_sort hE hΓ _)
          simp only [Level.eval_succ] at ea
          have hcl' := clok_snoc hcl ht (k := a - 1) (by omega)
          have hΓ' : E[Γ.snoc t] ⊢ ok := .snoc hΓ ⟨_, ht⟩
          have ec := ih b hcl' hΓ' hc hb ht'
          have e0 : u₀ = .imax l₁ l₂ := TypeEq.sort_inj hE hΓ hPe
          rw [sort_eq_of_typeEq hE hΓ hTe hT hPi, e0, ← hk, Level.eval_imax]
          congr 1; omega
        · exact absurd hk (by simp)
      · exact absurd hk (by simp)
    | ctor η s c ls ps fds recFds =>
      intro Γ cl m hcl hΓ hk T l he hT
      simp only [lvlE2, Option.some.injEq] at hk
      obtain ⟨_, _, _, _, _, _, hI, hTe⟩ := Defeq.ctor_inv he
      rw [sort_eq_of_typeEq hE hΓ hTe hT hI.left, ← hk]
    | recr η s ls lr ps ms mins is maj =>
      intro Γ cl m hcl hΓ hk T l he hT
      simp only [lvlE2, Option.some.injEq] at hk
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hM, hTe⟩ := Defeq.recr_inv he
      rw [sort_eq_of_typeEq hE hΓ hTe hT hM.left, ← hk]
    | app f a =>
      intro Γ cl m hcl hΓ hk T l he hT
      simp only [lvlE2] at hk
      split at hk
      · rename_i e' hs
        exact ih e' hcl hΓ hk (headStep_typed hE hΓ hs he) hT
      · split at hk
        · rename_i X hX
          obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hk
          exact lvl_of_tyHead hE hΓ hX he hT (fun hu => ih X hcl hΓ hm' hu (typ_sort hE hΓ _))
        · exact absurd hk (by simp)
    | const η ls =>
      intro Γ cl m hcl hΓ hk T l he hT
      simp only [lvlE2] at hk
      split at hk
      · rename_i e' hs
        exact ih e' hcl hΓ hk (headStep_typed hE hΓ hs he) hT
      · split at hk
        · rename_i X hX
          obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hk
          exact lvl_of_tyHead hE hΓ hX he hT (fun hu => ih X hcl hΓ hm' hu (typ_sort hE hΓ _))
        · exact absurd hk (by simp)
    | _ =>
      intro Γ cl m hcl hΓ hk
      simp [lvlE2] at hk

theorem ctxLevels2_ok : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ok →
    CLOK (E := E) Γ (ctxLevels2 E Γ) := by
  intro n Γ hΓ
  induction hΓ with
  | nil => intro v; exact v.elim0
  | @snoc n Γ t hΓ ht ih =>
    obtain ⟨u, hu⟩ := ht
    show CLOK (Γ.snoc t) (Fin.snoc (α := fun _ => Option Nat) (ctxLevels2 E Γ)
      ((lvlE2 E fuelL Γ (ctxLevels2 E Γ) t).map (· - 1)))
    cases hk : lvlE2 E fuelL Γ (ctxLevels2 E Γ) t with
    | some a =>
      have ea := lvlE2_sound hE fuelL t ih hΓ hk hu (typ_sort hE hΓ _)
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

/-- **The oracle by level inference with head reduction is correct.** -/
theorem pfL2_ok : OracleOK E (pfL2 E) := by
  intro n Γ e t l hΓ he ht
  show (match lvlE2 E fuelL Γ (ctxLevels2 E Γ) e with
    | some k => decide (k = 0)
    | none => canonPf E Γ e) = true ↔ _
  split
  · rename_i k hk
    have := lvlE2_sound hE fuelL e (ctxLevels2_ok hE hΓ) hΓ hk he ht
    rw [this]; simp
  · exact canonPf_ok hE _ _ _ _ hΓ he ht

/-- **STRUCT's erasure by the computable oracle**: on a closed typed term of the fragment, the
erasure under `pfL` is `erSS` under `pfL2`, which the kernel evaluates at applications of λs and
definitions. -/
theorem erS_eq_erSS2 (Ep : NaturalModel.SetModel.Real.ErParams ζ) {t T : Expr ζ 0 0}
    (hty : E[.nil] ⊢ t : T) (hfr : InFrag t) :
    erS Ep (pfL E) Ctx.nil t = erSS Ep (pfL2 E) Ctx.nil t := by
  rw [erS_agree hE (pfL_ok hE) (pfL2_ok hE) Ep t .nil hty hfr, erSS_eq Ep (pfL2 E) t .nil hfr]

end sound

end NaturalModel.Struct3
