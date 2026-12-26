import EraseProof.Partial.PrefixSat10

/-!
# `PrefixSat10` from the constructors' η-terms alone

The frontend's `quotTerm` (`ML Frontend/Translate.lean:197`) succeeds at the level lists that a
quotient spine's translation has (`[u]`, and `[u, v]` for `Quot.lift`): `quotTerm_ok10`. So
`PrefixSat10` needs only the constructors' η-terms (`CtorTermOk10`, the first half of
`EtaTermsOk10`): `prefixSat10_of_ctor`, `etaSatConv10_of_ctor10`.

Counterpart: none; MetaRocq's and CertiRocq's applications have no saturated nodes.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (lps : List Name)

/-- **The translator's η-terms of constructors exist** (`ctorTerm` succeeds). An open step (named
hypothesis). -/
def CtorTermOk10 : Prop :=
  ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Metalean.Level lps.length) (order : List Nat),
      ∃ t₀ : Metalean.Expr ζ lps.length 0,
        Metalean.Frontend.ctorTerm (E.get η).block η s c ls order = .ok t₀

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {lps : List Name}

/-- **`quotTerm` succeeds at one level** (`Quot`, `Quot.mk`, `Quot.ind`). -/
theorem quotTerm_ok10 (η : Head ζ .quot) (k : Metalean.Export.QuotKind) (hk : k ≠ .lift)
    (u : Metalean.Level lps.length) :
    ∃ t₀ : Metalean.Expr ζ lps.length 0,
      Metalean.Frontend.quotTerm η (E.get η).eqHead k [u] = .ok t₀ := by
  cases k
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact absurd rfl hk
  · exact ⟨_, rfl⟩

/-- **`quotTerm` succeeds at two levels** (`Quot.lift`). -/
theorem quotTerm_lift_ok10 (η : Head ζ .quot) (u v : Metalean.Level lps.length) :
    ∃ t₀ : Metalean.Expr ζ lps.length 0,
      Metalean.Frontend.quotTerm η (E.get η).eqHead .lift [u, v] = .ok t₀ :=
  ⟨_, rfl⟩

/-- **`PrefixSat10` from `CtorTermOk10`.** -/
theorem prefixSat10_of_ctor (hok : CtorTermOk10 E lps) : PrefixSat10 E lps := by
  intro b us as' a t _ hsat hr
  generalize hx : as' ++ [a] = xs at hsat
  cases hsat with
  | indSat ps is rest hl =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .indSat ps is r hl⟩
    · simp only [List.length_append, List.length_ofFn] at hlt
      exact ⟨_, .indEta hl hlt⟩
  | indEta hl hlt =>
    subst hx
    simp only [List.length_append, List.length_singleton] at hlt
    exact ⟨_, .indEta hl (by omega)⟩
  | ctorSat ps fs rest fds recFds hl hfs hord hperm =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .ctorSat ps fs r fds recFds hl hfs hord hperm⟩
    · simp only [List.length_append, List.length_ofFn] at hlt
      exact ⟨_, .ctorEta hl (by omega) (Classical.choose_spec (hok _ _ _ _ _))⟩
  | ctorEta hl hlt ht₀ =>
    subst hx
    simp only [List.length_append, List.length_singleton] at hlt
    exact ⟨_, .ctorEta hl (by omega) ht₀⟩
  | recrSat mo A rest mins hrl hl hmo hmins =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .recrSat mo A r mins hrl hl hmo hmins⟩
    · have hlen := congrArg List.length hx
      simp only [List.length_append, List.length_ofFn, List.length_singleton,
        List.length_nil] at hlen
      have := hr _ _ _ rfl (by omega)
      omega
  | recrEta mo hrl hl hmo hlt ht₀ =>
    subst hx
    simp only [List.length_append, List.length_singleton] at hlt
    exact ⟨_, .recrEta mo hrl hl hmo (by omega) ht₀⟩
  | @quotType _ _ _ _ _ u hu =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .quotType hu⟩
    · obtain ⟨t₀, ht₀⟩ := quotTerm_ok10 (E := E) _ .type (by decide) u
      exact ⟨_, .quotEta hu (by simpa [quotArity] using hlt) ht₀⟩
  | @quotMk _ _ _ _ _ _ u hu =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .quotMk hu⟩
    · obtain ⟨t₀, ht₀⟩ := quotTerm_ok10 (E := E) _ .ctor (by decide) u
      exact ⟨_, .quotEta hu (by simpa [quotArity] using hlt) ht₀⟩
  | @quotLift _ _ _ _ _ _ _ _ _ u v hu =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .quotLift hu⟩
    · obtain ⟨t₀, ht₀⟩ := quotTerm_lift_ok10 (E := E) _ u v
      exact ⟨_, .quotEta hu (by simpa [quotArity] using hlt) ht₀⟩
  | @quotInd _ _ _ _ _ _ _ _ u hu =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .quotInd hu⟩
    · obtain ⟨t₀, ht₀⟩ := quotTerm_ok10 (E := E) _ .ind (by decide) u
      exact ⟨_, .quotEta hu (by simpa [quotArity] using hlt) ht₀⟩
  | quotEta hu hlt ht₀ =>
    subst hx
    simp only [List.length_append, List.length_singleton] at hlt
    exact ⟨_, .quotEta hu (by omega) ht₀⟩

/-- **`EtaSatConv10` from `CtorTermOk10`, `CtorEtaTyped10` and `RecSatConv10`.** -/
theorem etaSatConv10_of_ctor10 {B : Binds ζ} (hE : EnvWF E) (hok : CtorTermOk10 E lps)
    (hη : CtorEtaTyped10 E lps) (hrec : RecSatConv10 E B lps) : EtaSatConv10 E B lps :=
  etaSatConv10_of10 hE (prefixSat10_of_ctor hok) hη hrec

end

/-- **Witnesses**: over the empty signature list (no inductive, no quotient head) `CtorTermOk10`,
`EtaTermsOk10` and `CtorEtaTyped10` hold. -/
theorem ctorTermOk10_nil (E : Metalean.Env .nil) (lps : List Name) : CtorTermOk10 E lps :=
  fun η => nomatch η

theorem etaTermsOk10_nil (E : Metalean.Env .nil) (lps : List Name) : EtaTermsOk10 E lps :=
  ⟨(fun η => nomatch η), (fun η => nomatch η)⟩

theorem ctorEtaTyped10_nil (E : Metalean.Env .nil) (lps : List Name) : CtorEtaTyped10 E lps :=
  fun _ _ η => nomatch η

end EraseProof.Partial
