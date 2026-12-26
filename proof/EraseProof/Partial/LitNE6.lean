import EraseProof.Partial.LogRelC6
import EraseProof.Oracle.Infer
import EraseProof.Erasable.Inv

/-!
# `Nat` literals are not erasable

`lit_not_erasable`: the translation of a `Nat` literal is a constructor chain of the inductive
bound to `Nat` (`CasesWhred.trM_lit_inv`, `natLitM`), typed at it (`OracleInfer.natLitM_typed`),
and a constructor application of an inductive whose level is not zero is not erasable
(`IsErasable.ctor_not`).

Counterpart: MetaRocq's `Is_proof` and `isErasable` of constructors of non-propositional inductives
(`MR E/EArities.v`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop}
  {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations}

/-- **A `Nat` literal is not erasable** when the level of the inductive bound to `Nat` is not
zero and the context is well formed. -/
theorem lit_not_erasable (hE : EnvWF E) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    (hlev : ∀ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero) (k : Nat) :
    ¬ ErasableS E B lps Γ Δ (.lit (.natVal k)) := by
  rintro ⟨t, ht, her⟩
  obtain ⟨ηNat, hB, rfl⟩ := CasesWhred.trM_lit_inv ht
  cases k with
  | zero =>
    exact IsErasable.ctor_not hE hΓ (hlev ηNat hB) (OracleInfer.natLitM_typed ηNat 0) her
  | succ k =>
    exact IsErasable.ctor_not hE hΓ (hlev ηNat hB) (OracleInfer.natLitM_typed ηNat (k + 1)) her

/-- **The literal cases with `hnb` discharged** (`fundC6_lit` with `lit_not_erasable`). -/
theorem fundC6_litN (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hlev : ∀ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid)
    (hL0 : lbAtom defaultFlags L (.construct iid 0 []) = true)
    {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody}
    (hL1 : lookupCtor L iid 1 = some (m, i, cd)) (hpos : 0 < m.npars + cd.nargs)
    {k : Nat} {t : LBTerm} (her : Erases E B lps σ Γ Δ (.lit (.natVal k)) t) :
    FundC6 E B lps Rule σ C L Γ Δ (.lit (.natVal k)) t :=
  fundC6_lit hhc hiid (lit_not_erasable hE hΓ hlev) hL0 hL1 hpos her

/-- **A closed erasable term has an erased type at every typed translation** (uniqueness of
translations up to definitional equality, `SimCases.trM_defeq`, and of types, `Defeq.uniqTy`). -/
theorem erasedTy_of_erasableS (hE : EnvWF E) {x : Lean.Expr} {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (her : ErasableS E B lps .nil [] x) (ht : TrM E B lps .nil [] x t₀)
    (hty : E[.nil] ⊢ t₀ : T₀) : ErasedTy E lps T₀ := by
  obtain ⟨t, htr, T, htT, hT⟩ := her
  have hd := SimCases.trM_defeq hE htr ht htT hty
  have hTT : E[.nil] ⊢ T ≡ T₀ typ := Metalean.Defeq.uniqTy hE .nil hd.right hty
  exact erasedTy_conv hE hTT hT

/-- **The `box` case relative to the erasability of the closed instance** (`fundC6_box` with
`hsubE` reduced to `hsubE'`: the static instance of an erasable term under typed static
substitutions is erasable, a consequence of the substitution lemma of `TrM`). -/
theorem fundC6_boxC (hE : EnvWF E)
    (hsubE' : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      (e : Lean.Expr) (γs : List Lean.Expr), ErasableS E B lps Γ Δ e →
      EnvTyped6 E B lps Γ Δ γs → ErasableS E B lps .nil [] (instL γs e))
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    (her : ErasableS E B lps Γ Δ e) : FundC6 E B lps Rule σ C L Γ Δ e .box :=
  fundC6_box (fun e γs _ _ her hT ht hty => erasedTy_of_erasableS hE (hsubE' e γs her hT) ht hty)
    her

end

end EraseProof.Partial
