import Middle.ComposeK.Iface13.EnvRepl
import EraseProof.Spec

/-!
# The translation along environments that agree up to definitionally equal values

`TrM E B lps Γ Δ e t` reads the environment `E` only through the blocks and quotient heads (the
saturated translations, `SatTr`), the structure test and the proof projection at projections, and
the typing of a projection's major (`TypedExt`). An environment that agrees with `E` up to
definitionally equal values (`EnvRepl`) has the same blocks and quotient heads, and the typings
transfer (`defeq_envRepl`), so the translation transfers.

* `satTr_envRepl`: the saturated translations transfer.
* `projTerm_block_eq`, `projProofTerm_envRepl`: the projection terms depend on the block only.
* `trM_envRepl`: the translation transfers.

Counterpart: none.
-/

open Lean EraseProof

namespace Middle.ComposeK.Iface13

open Metalean (Env Head Sigs)

variable {ζ : Sigs} {E₁ E₂ : Env ζ}

/-- **The saturated translations transfer** along the agreement. Counterpart: none. -/
theorem satTr_envRepl (hR : EnvRepl E₁ E₂) {lps : List Name} {n : Nat} {b : MBinding ζ}
    {us : List Level} {as : List (Metalean.Expr ζ lps.length n)}
    {t : Metalean.Expr ζ lps.length n} (h : SatTr E₁ lps b us as t) : SatTr E₂ lps b us as t := by
  cases h with
  | indSat ps is rest hl => exact .indSat ps is rest hl
  | indEta hl hlt => rw [hR.block]; exact .indEta hl hlt
  | ctorSat ps fs rest fds recFds hl hfs ho hord => exact .ctorSat ps fs rest fds recFds hl hfs ho hord
  | ctorEta hl hlt hc => exact .ctorEta hl hlt (by rw [← hR.block]; exact hc)
  | recrSat mo A rest mins hRL hls hmo hw =>
    exact .recrSat mo A rest mins (by rw [← hR.block]; exact hRL) hls hmo
      (fun t c => by rw [← hR.block]; exact hw t c)
  | recrEta mo hRL hls hmo hlt hrt =>
    exact .recrEta mo (by rw [← hR.block]; exact hRL) hls hmo hlt (by rw [← hR.block]; exact hrt)
  | quotType hu => exact .quotType hu
  | quotMk hu => exact .quotMk hu
  | quotLift hu => exact .quotLift hu
  | quotInd hu => exact .quotInd hu
  | quotEta hu hlt hq => exact .quotEta hu hlt (by rw [← hR.eqHead]; exact hq)

/-- **A structure projection depends on the block only.** Counterpart: none. -/
theorem projTerm_block_eq {ℓ n : Nat} {ι : Metalean.IndSig} {I₁ I₂ : Metalean.Inductive ζ ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (e : I₁ = I₂) (h : I₁.IsStructure s c)
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Metalean.Level ℓ)
    (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n) (f : Fin (ι.ctors s c).nfields)
    (maj : Metalean.Expr ζ ℓ n) :
    (e ▸ h).projTerm η ls ps f maj = h.projTerm η ls ps f maj := by
  subst e
  rfl

/-- **A proof projection depends on the block only.** Counterpart: none. -/
theorem projProofTerm_envRepl (hR : EnvRepl E₁ E₂) {ι : Metalean.IndSig}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (hi : ι.nindices s = 0) (f : Nat) :
    ∀ {n : Nat} (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n) (maj : Metalean.Expr ζ ℓ n),
      projProofTerm E₁ η s c ls hi ps f maj = projProofTerm E₂ η s c ls hi ps f maj := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro n ps maj
    rw [projProofTerm, projProofTerm, hR.block η]
    simp (config := { contextual := true }) only [ih]

/-- `TypedExt` transfers along the agreement. -/
theorem typedExt_envRepl (hR : EnvRepl E₁ E₂) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {e T : Metalean.Expr ζ ℓ n} (h : TypedExt E₁ Γ e T) : TypedExt E₂ Γ e T :=
  let ⟨m, Γ', ρ, hρ, hget, hty⟩ := h
  ⟨m, Γ', ρ, hρ, hget, defeq_envRepl hR hty⟩

/-- **The translation transfers** along the agreement. Counterpart: none. -/
theorem trM_envRepl (hR : EnvRepl E₁ E₂) {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {t : Metalean.Expr ζ lps.length n} (h : TrM E₁ B lps Γ Δ e t) : TrM E₂ B lps Γ Δ e t := by
  induction h with
  | bvar h => exact .bvar h
  | fvar h => exact .fvar h
  | sort h => exact .sort h
  | const hb hl => exact .const hb hl
  | special hb hsp hlen _ hsat ih => exact .special hb hsp hlen ih (satTr_envRepl hR hsat)
  | app hsf _ _ ihf iha => exact .app hsf ihf iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | forallE _ _ ihA ihb => exact .forallE ihA ihb
  | letE _ _ _ ihT ihv ihb => exact .letE ihT ihv ihb
  | mdata _ ih => exact .mdata ih
  | lit h₁ h₂ h₃ => exact .lit h₁ h₂ h₃
  | projStruct hst hi hS _ hx ih =>
    rw [← projTerm_block_eq (hR.block _) hst]
    exact .projStruct (hR.block _ ▸ hst) hi hS ih (typedExt_envRepl hR hx)
  | projProof hi hS hall hone hnr hlt hns _ hx ih =>
    rw [projProofTerm_envRepl hR]
    exact .projProof hi hS hall hone hnr hlt (by rw [← hR.block]; exact hns) ih
      (typedExt_envRepl hR hx)

end Middle.ComposeK.Iface13

namespace Middle.ComposeK.Iface13

open Metalean (Env Head Sigs)

variable {ζ : Sigs}

/-- **The agreement is reflexive.** -/
theorem EnvRepl.refl (E : Env ζ) : EnvRepl E E :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => .inl rfl⟩

/-- **The agreement is transitive.** Counterpart: none. -/
theorem EnvRepl.trans {E₁ E₂ E₃ : Env ζ} (h₁ : EnvRepl E₁ E₂) (h₂ : EnvRepl E₂ E₃) :
    EnvRepl E₁ E₃ where
  block η := (h₁.block η).trans (h₂.block η)
  constType η := (h₁.constType η).trans (h₂.constType η)
  eqHead η := (h₁.eqHead η).trans (h₂.eqHead η)
  defValue η := by
    rcases h₁.defValue η with e₁ | d₁ <;> rcases h₂.defValue η with e₂ | d₂
    · exact .inl (e₁.trans e₂)
    · right; rw [e₁]; exact d₂
    · right; rw [← e₂, ← h₂.constType η]; exact defeq_envRepl h₂ d₁
    · right
      have d₁' := defeq_envRepl h₂ d₁
      rw [h₂.constType η] at d₁'
      exact d₁'.trans d₂

/-- `ConstTyped` transfers along the agreement. -/
theorem constTyped_envRepl {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {B : Binds ζ}
    {ci : ConstantInfo} (h : ConstTyped E₁ B ci) : ConstTyped E₂ B ci :=
  let ⟨T, t₀, hT, ht₀, hty⟩ := h
  ⟨T, t₀, trM_envRepl hR hT, trM_envRepl hR ht₀, defeq_envRepl hR hty⟩

/-- `IndBlock` transfers along the agreement (it reads the environment through the block).
Counterpart: none. -/
theorem indBlock_envRepl {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {B : Binds ζ}
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {lps : List Name}
    {Is : Fin ι.nsorts → InductiveVal}
    {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal}
    {Rs : Fin ι.nsorts → RecursorVal} {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (h : IndBlock E₁ B η lps Is Cs Rs orders) : IndBlock E₂ B η lps Is Cs Rs orders := by
  have hb := hR.block η
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8, h9, ?_⟩ <;> rw [← hb] <;> assumption

end Middle.ComposeK.Iface13
