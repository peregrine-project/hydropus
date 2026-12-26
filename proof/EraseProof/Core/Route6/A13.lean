import EraseProof.Bridge.Perm
import EraseProof.Bridge.Inst

/-!
# Inversion of a λ-telescope

`lam_tele_inv`: if the term `λ Δ, b` is typed in a well-formed context `Γ`, then `Γ, Δ` is
well-formed and `b` is typed in it.

The lemma is for the minor premises that Metalean's front end wraps (`Frontend.wrapCase`,
`ML Frontend/Translate.lean:84`). For a constructor whose induction hypotheses precede a field
(`RBNode.node`), the recursor node holds in place of the minor premise `m` a λ-telescope whose body
applies `m`, weakened, to variables. The lemma types that body in the longer context. The typing of
`m` in `Γ` itself is in `Card3M.lean`.

Counterpart: none in MetaRocq's erasure proof, which types each subterm in the context in which it
occurs; PCUIC keeps constructor arguments in declaration order, so no wrapper arises.
-/

open Metalean (EnvWF Defeq)

namespace Middle.Feat.BrecOn

/-- **Strengthening of Metalean's typing** at a term weakened past a telescope `Δ`: a term that
does not mention `Δ`'s variables and is typed in `Γ ++ Δ` is typed in `Γ`. The lemma A13's static
step needs (route 1). -/
def MLStrengthen : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {ℓ n k : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {Δ : Metalean.Ctx ζ ℓ n (n + k)} {e : Metalean.Expr ζ ℓ n} {T : Metalean.Expr ζ ℓ (n + k)},
    EnvWF E → E[Γ ++ Δ] ⊢ e.wkN k : T → ∃ T' : Metalean.Expr ζ ℓ n, E[Γ] ⊢ e : T'

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ}

/-- **Inversion of a λ-telescope**: a term `Ctx.lam b Δ` typed in a well-formed context `Γ` has
its body typed in `Γ ++ Δ`, which is well-formed. -/
theorem lam_tele_inv {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    ∀ {m : Nat} (Δ : Metalean.Ctx ζ ℓ n m) (b : Metalean.Expr ζ ℓ m) {A : Metalean.Expr ζ ℓ n},
      E[Γ] ⊢ Metalean.Ctx.lam b Δ : A → E[Γ ++ Δ] ⊢ ok ∧ ∃ B, E[Γ ++ Δ] ⊢ b : B
  | _, .nil, b, _, h => ⟨hΓ, _, h⟩
  | _, .snoc Δ t, b, _, h => by
    obtain ⟨hok, B, hB⟩ := lam_tele_inv hΓ Δ (.lam t b) h
    obtain ⟨t', -, hb, hte⟩ := Metalean.Defeq.lam_inv hB
    obtain ⟨u, hu⟩ := Metalean.TypeEq.right hte
    obtain ⟨ht, -⟩ := Metalean.Defeq.forallE_inv hu
    exact ⟨hok.snoc ht, t', hb⟩

/-- `MLStrengthen` past the last `k` binders of a telescope `Δ` that extends `Γ` beyond `b`. -/
theorem strengthen_split (hS : MLStrengthen) (hE : EnvWF E) {ℓ a b k : Nat}
    (Γ : Metalean.Ctx ζ ℓ 0 a) (hab : a ≤ b) (Δ : Metalean.Ctx ζ ℓ a (b + k))
    {x : Metalean.Expr ζ ℓ b} {T : Metalean.Expr ζ ℓ (b + k)}
    (h : E[Γ ++ Δ] ⊢ x.wkN k : T) :
    ∃ T' : Metalean.Expr ζ ℓ b, E[Γ ++ (Tele.split hab k Δ).1] ⊢ x : T' := by
  have hsplit : (Tele.split hab k Δ).1 ++ (Tele.split hab k Δ).2 = Δ :=
    Tele.append_split hab Δ
  rw [← hsplit, ← Tele.append_assoc] at h
  exact hS hE h

/-- **A13's typing obligation from `MLStrengthen`.** A minor premise that Metalean's front end wraps
for a constructor whose field order differs from Lean's (`Frontend.wrapCase`) is typed in `Γ` when
its wrapper is: the wrapper is the minor weakened past the case telescope and applied to the
telescope's variables, under λs over the telescope (`lam_tele_inv`, `InstPre.appList_inv`), and
`MLStrengthen` removes the three weakenings (fields, induction hypotheses' fields, induction
hypotheses). With the identity order the wrapper is the minor. -/
theorem wrapCase_minor_typed (hS : MLStrengthen) (hE : EnvWF E) {ι : Metalean.IndSig}
    (I : Metalean.Inductive ζ ι) (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n) (t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (metaOrder : List Nat) {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {minor w A : Metalean.Expr ζ ℓ n}
    (hw : Metalean.Frontend.wrapCase I η ls ps ms t c metaOrder minor = .ok w)
    (h : E[Γ] ⊢ w : A) : ∃ T : Metalean.Expr ζ ℓ n, E[Γ] ⊢ minor : T := by
  unfold Metalean.Frontend.wrapCase at hw
  dsimp only at hw
  split at hw
  · cases hw
    exact ⟨A, h⟩
  · split at hw
    · split at hw
      · cases hw
        obtain ⟨-, B, hB⟩ := lam_tele_inv hΓ _ _ h
        rw [← EraseProof.appList_ofFn] at hB
        obtain ⟨⟨F, hF⟩, -⟩ := EraseProof.InstPre.appList_inv hB
        obtain ⟨F₁, hF₁⟩ := strengthen_split hS hE Γ
          (b := n + (ι.ctors t c).nfields + (ι.ctors t c).nrecFields)
          (k := (ι.ctors t c).nrecFields) (by omega) _ hF
        obtain ⟨F₂, hF₂⟩ := strengthen_split hS hE Γ (b := n + (ι.ctors t c).nfields)
          (k := (ι.ctors t c).nrecFields) (by omega) _ hF₁
        exact hS hE hF₂
      · cases hw
    · cases hw

end Middle.Feat.BrecOn
