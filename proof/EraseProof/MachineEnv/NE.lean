import EraseProof.MachineEnv.FOTy
import EraseProof.MachineEnv.Binds

/-!
# `natNE` and `spineNE`

`NatNotErasable E B lps` (`natNE` of `MachineSrc`) and `spineNE` say that no term built from
literals and kernel-table constants, and no spine of a table constant, is erasable. Both are
terms headed by a literal or a table constant (`NatHead`). Their typed translations have
result types (`RTy`: an inductive type at no level `0`, as `Nat`, `Bool`, `Decidable p`, under
Π-binders over `Nat`; `natHead_ty`), which are not erasable types (`not_erasable_of_RTy`), given:

* `TableTyped E B ηN`: every table constant that `B` binds is a Metalean constant without
  universe parameters whose type is a result type (the typing of the table constants);
* `B` binds `Nat` to `ηN` (literals translate to its constructors) and `Nat` is not at level `0`.

`natNE_of`, `spineNE_of`: the two fields. Counterpart: MetaRocq's `EArities.v`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)

namespace EraseProof.MachineEnv

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name}

/-- Terms headed by a literal or a kernel-table constant, applied to any arguments. -/
inductive NatHead : Lean.Expr → Prop
  | lit (k : Nat) : NatHead (.lit (.natVal k))
  | const {c : Name} {op : NatOp} (us : List Level) : kernelOp? c = some op → NatHead (.const c us)
  | app {f : Lean.Expr} (a : Lean.Expr) : NatHead f → NatHead (.app f a)

theorem NatHead.of_natExpr {e : Lean.Expr} (h : NatExpr e) : NatHead e := by
  induction h with
  | lit k => exact .lit k
  | const us hk => exact .const us hk
  | app _ _ ih _ => exact .app _ ih

theorem NatHead.foldl {f : Lean.Expr} (hf : NatHead f) :
    ∀ as : List Lean.Expr, NatHead (as.foldl .app f) := by
  intro as
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih => exact ih (.app a hf)

theorem NatHead.spine {c : Name} {op : NatOp} (us : List Level) (hk : kernelOp? c = some op)
    (as : List Lean.Expr) : NatHead (mkAppN (.const c us) as.toArray) := by
  rw [mkAppN_eq_foldl]
  exact (NatHead.const us hk).foldl as

theorem NatHead.head {e : Lean.Expr} (h : NatHead e) :
    (∃ k, e.getAppFn = .lit (.natVal k)) ∨
      ∃ c us op, e.getAppFn = .const c us ∧ kernelOp? c = some op := by
  induction h with
  | lit k => exact .inl ⟨k, rfl⟩
  | const us hk => exact .inr ⟨_, us, _, rfl, hk⟩
  | app a _ ih => simpa [Lean.Expr.getAppFn] using ih

/-! ## Result types

The comparisons have the result type `Decidable p`, which is not first-order over `Nat` and `Bool`.
So the typing of the table uses the larger class `RTy` and not `FOTy`: an inductive type that is at no level `0`, under
Π-binders over `Nat`. -/

/-- **Result types**: an inductive type whose level is never `0`, under Π-binders over `ηN`. -/
inductive RTy (E : Env ζ) (ηN : Head ζ (.inductive Metalean.Nat.sig)) {ℓ : Nat} :
    {n : Nat} → Metalean.Expr ζ ℓ n → Prop
  | ind {n : Nat} {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Metalean.Level ℓ} {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} :
      (∀ ν, Metalean.Level.eval ν ((E.get η).block.level{ls}) ≠ 0) → RTy E ηN (.ind η s ls ps is)
  | arrow {n : Nat} {C : Metalean.Expr ζ ℓ (n + 1)} :
      RTy E ηN C → RTy E ηN (.forallE (Metalean.Expr.nat ηN) C)

section
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ℓ : Nat}

/-- No type equal to a result type is an arity. -/
theorem RTy.not_arity (hE : EnvWF E) {n : Nat} {F : Metalean.Expr ζ ℓ n} (hF : RTy E ηN F) :
    ∀ {Γ : Ctx ζ ℓ 0 n} {X : Metalean.Expr ζ ℓ n}, E[Γ] ⊢ ok → FO.Shape X → ¬ E[Γ] ⊢ F ≡ X typ := by
  induction hF with
  | ind _ =>
    intro Γ X hΓ hX h
    cases hX with
    | sort => exact TypeEq.sort_ne_ind hE hΓ h.symm
    | forallE => exact TypeEq.forallE_ne_ind hE hΓ h.symm
  | arrow _ ih =>
    intro Γ X hΓ hX h
    cases hX with
    | sort => exact TypeEq.sort_ne_forallE hE hΓ h.symm
    | forallE hY => exact ih (snoc_nat_ok hΓ) hY (TypeEq.forallE_inj hE hΓ h).2.1

/-- No result type is a proposition. -/
theorem RTy.not_prop (hE : EnvWF E) {n : Nat} {F : Metalean.Expr ζ ℓ n} (hF : RTy E ηN F) :
    ∀ {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ¬ E[Γ] ⊢ F : .prop := by
  induction hF with
  | ind hl =>
    intro Γ hΓ hI
    obtain ⟨_, _, -, -, hs⟩ := Defeq.ind_inv hI
    have h0 := TypeEq.sort_inj hE hΓ hs
    refine hl (fun _ => 0) ?_
    rw [← h0]; simp
  | arrow _ ih =>
    intro Γ hΓ hI
    exact ih (snoc_nat_ok hΓ) (FO.prop_cod hE hΓ hI)

/-- **A term whose type is equal to a result type is not erasable.** -/
theorem not_erasable_of_RTy (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {t T F : Metalean.Expr ζ ℓ n} (ht : E[Γ] ⊢ t : T) (hTF : E[Γ] ⊢ T ≡ F typ) (hF : RTy E ηN F) :
    ¬ IsErasable E Γ t := by
  rintro ⟨T', ht', hT'⟩
  have hT'F : E[Γ] ⊢ T' ≡ F typ := (Defeq.uniqTy hE hΓ ht' ht).trans hTF
  rcases hT' with hT' | hT'
  · obtain ⟨X, hX, hTX⟩ := FO.arity_shape hT'
    exact hF.not_arity hE hΓ hX (hT'F.symm.trans hTX)
  · exact hF.not_prop hE hΓ (FO.prop_of_typeEq hE hΓ hT' hT'F)

/-- Result types are closed under substitution. -/
theorem RTy.subst {m : Nat} {F : Metalean.Expr ζ ℓ m} (hF : RTy E ηN F) :
    ∀ {n : Nat} (σ : Metalean.Subst ζ ℓ m n), RTy E ηN (F.subst σ) := by
  induction hF with
  | ind hl => intro n σ; exact .ind hl
  | arrow _ ih =>
    intro n σ
    simpa [Fin.fun_vecEmpty] using RTy.arrow (ih _)

theorem RTy.inst {n : Nat} {F : Metalean.Expr ζ ℓ (n + 1)} (hF : RTy E ηN F)
    (v : Metalean.Expr ζ ℓ n) : RTy E ηN (F.inst v) :=
  hF.subst _

/-- Result types are closed under instantiation of universe levels. -/
theorem RTy.instL {ℓ' n : Nat} {F : Metalean.Expr ζ ℓ n} (hF : RTy E ηN F)
    (ls' : Fin ℓ → Metalean.Level ℓ') : RTy E ηN (F{ls'}) := by
  induction hF with
  | ind hl =>
    refine .ind fun ν h0 => hl (Metalean.Level.eval ν ∘ ls') ?_
    rw [Metalean.Level.eval_inst] at h0 ⊢
    rw [← h0]
    congr 1
    funext i
    exact (Metalean.Level.eval_inst ..).symm
  | arrow _ ih => simpa [Fin.fun_vecEmpty] using RTy.arrow ih

end

/-- **The typing of the table constants**: every table constant that `B` binds is a Metalean
constant without universe parameters whose type is a result type over `ηN`. -/
def TableTyped (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive Metalean.Nat.sig)) : Prop :=
  ∀ c op b, kernelOp? c = some op → B c = some b →
    ∃ (kind : ConstKind) (η : Head ζ (.const kind 0)) (F : Metalean.Expr ζ 0 0),
      b = .const η ∧ RTy E ηN F ∧ E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ .const η ![] : F

/-! ## Levels -/

theorem level0_zero_iff (u : Metalean.Level 0) {ℓ : Nat} (σ : Fin 0 → Metalean.Level ℓ) :
    u{σ} = .zero ↔ Metalean.Level.eval (fun p => p.elim0) u = 0 := by
  have hf : ∀ ν : Fin ℓ → Nat, (Metalean.Level.eval ν ∘ σ) = fun p => p.elim0 :=
    fun ν => funext fun p => p.elim0
  constructor
  · intro h
    have := congrArg (Metalean.Level.eval (fun _ => 0)) h
    rw [Metalean.Level.eval_inst, hf] at this
    simpa using this
  · intro h
    ext ν
    rw [Metalean.Level.eval_inst, hf]
    simpa using h

/-! ## The typing of the spines -/

theorem FOTy.instL {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηB : Head ζ (.inductive Metalean.Bool.sig)} {ℓ ℓ' n : Nat} {F : Metalean.Expr ζ ℓ n}
    (hF : FOTy ηN ηB F) (ls : Fin ℓ → Metalean.Level ℓ') : FOTy ηN ηB (F{ls}) := by
  induction hF with
  | nat => simpa [Fin.fun_vecEmpty] using (FOTy.nat (ηB := ηB) (ηN := ηN) (ℓ := ℓ'))
  | bool => simpa [Fin.fun_vecEmpty] using (FOTy.bool (ηB := ηB) (ηN := ηN) (ℓ := ℓ'))
  | arrow _ ih => simpa [Fin.fun_vecEmpty] using FOTy.arrow ih

/-- `Nat` is a result type when it is not at level `0`. -/
theorem RTy.nat {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ℓ n : Nat}
    (hN : Metalean.Level.eval (fun p => p.elim0) (E.get ηN).block.level ≠ 0) :
    RTy E ηN (Metalean.Expr.nat ηN : Metalean.Expr ζ ℓ n) := by
  refine .ind fun ν => ?_
  rw [Metalean.Level.eval_inst]
  have e : ∀ f : Fin 0 → Nat, f = fun p => p.elim0 := fun f => funext fun p => p.elim0
  exact fun h => hN ((congrArg (fun f => Metalean.Level.eval f (E.get ηN).block.level) (e _)).symm.trans h)

/-- **The types of the spines headed by a literal or a table constant are result types.** -/
theorem natHead_ty (hE : EnvWF E) {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    (hT : TableTyped E B ηN)
    (hNB : B ``Nat = some (.ind ηN 0))
    (hN : Metalean.Level.eval (fun p => p.elim0) (E.get ηN).block.level ≠ 0)
    {e : Lean.Expr} (he : NatHead e) :
    ∀ {t T : Metalean.Expr ζ lps.length 0}, TrM E B lps .nil List.nil e t →
      E[.nil] ⊢ t : T → ∃ F, RTy E ηN F ∧ E[.nil] ⊢ T ≡ F typ := by
  induction he with
  | lit k =>
    intro t T htr hty
    obtain ⟨η', hη', rfl⟩ := CasesWhred.trM_lit_inv htr
    rw [hNB] at hη'
    cases hη'
    have h0 := OracleInfer.natLitM_typed (E := E) (Γ := (.nil : Ctx ζ lps.length 0 0)) ηN k
    exact ⟨_, .nat hN, Defeq.uniqTy hE SrcDefeq.nil_ok hty h0⟩
  | @const c op us hk =>
    intro t T htr hty
    obtain ⟨b, hb⟩ := trM_head_some (as := List.nil) htr
    obtain ⟨kind, η, F, rfl, hF, hF0⟩ := hT c op b hk hb
    obtain ⟨ls, rfl, -⟩ := SrcDefeq.trM_const_inv' hb htr
    have hls : ls = ![] := funext fun i => i.elim0
    subst hls
    have h1 := hF0.instLevel (![] : Fin 0 → Metalean.Level lps.length)
    simp at h1
    exact ⟨_, hF.instL _, Defeq.uniqTy hE SrcDefeq.nil_ok hty h1⟩
  | @app f a hf ih =>
    intro t T htr hty
    generalize hx : Lean.Expr.app f a = e at htr
    cases htr with
    | app hns htf hta =>
      cases hx
      obtain ⟨A, B', hf', ha', hT'⟩ := Defeq.app_inv hty
      obtain ⟨F, hF, hFeq⟩ := ih htf hf'
      cases hF with
      | ind => exact absurd hFeq (TypeEq.forallE_ne_ind hE SrcDefeq.nil_ok)
      | arrow hC =>
        have hBC := (TypeEq.forallE_inj hE SrcDefeq.nil_ok hFeq).2.1
        exact ⟨_, hC.inst _, hT'.trans (TypeEq.instCongr SrcDefeq.nil_ok ha' hBC)⟩
    | @special c us _ _ _ as _ b _ hb hsp =>
      exfalso
      have hfn := congrArg Lean.Expr.getAppFn hx
      rw [mkAppN_eq_foldl, EraseProof.foldl_app_getAppFn] at hfn
      rcases (NatHead.app a hf).head with ⟨k, hk⟩ | ⟨c', us', op', hc', hk'⟩
      · rw [hk] at hfn
        cases hfn
      · rw [hc'] at hfn
        cases hfn
        obtain ⟨_, _, _, rfl, -⟩ := hT _ op' b hk' hb
        cases hsp
    | _ => cases hx

/-! ## The two fields -/

section
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)}

theorem not_erasableS_of_natHead (hE : EnvWF E) (hT : TableTyped E B ηN)
    (hNB : B ``Nat = some (.ind ηN 0))
    (hN : Metalean.Level.eval (fun p => p.elim0) (E.get ηN).block.level ≠ 0)
    {e : Lean.Expr} (he : NatHead e) : ¬ ErasableS E B lps .nil List.nil e := by
  rintro ⟨t, htr, hEr⟩
  obtain ⟨T, hty, -⟩ := id hEr
  obtain ⟨F, hF, hTF⟩ := natHead_ty hE hT hNB hN he htr hty
  exact not_erasable_of_RTy hE SrcDefeq.nil_ok hty hTF hF hEr

/-- **`natNE`**: no term built from literals and table constants is erasable. -/
theorem natNE_of (hE : EnvWF E) (hT : TableTyped E B ηN) (hNB : B ``Nat = some (.ind ηN 0))
    (hN : Metalean.Level.eval (fun p => p.elim0) (E.get ηN).block.level ≠ 0) :
    NatNotErasable E B lps :=
  fun _ he => not_erasableS_of_natHead hE hT hNB hN (NatHead.of_natExpr he)

/-- **`spineNE`**: no spine of a table constant is erasable (in particular no partial one). -/
theorem spineNE_of (hE : EnvWF E) (hT : TableTyped E B ηN) (hNB : B ``Nat = some (.ind ηN 0))
    (hN : Metalean.Level.eval (fun p => p.elim0) (E.get ηN).block.level ≠ 0) :
    ∀ (c : Name) (us : List Level) (as : List Lean.Expr) (op : NatOp),
      kernelOp? c = some op → as.length < op.ar →
      ¬ ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray) :=
  fun _ us as _ hk _ => not_erasableS_of_natHead hE hT hNB hN (NatHead.spine us hk as)

end

end EraseProof.MachineEnv
