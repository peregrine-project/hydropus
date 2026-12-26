import EraseProof.Partial.EtaSat10

/-!
# `PrefixSat10` from the η-terms

`prefixSat10_of`: the open step `PrefixSat10` (a prefix of a saturating spine's argument images has
an image, unless the last argument saturates a partial recursor spine) holds when the translator's
η-terms of constructors and quotient constants exist (`EtaTermsOk10`). Dropping the last argument of
a saturated spine either drops an argument of the rest (the saturated node again) or leaves fewer
arguments than the arity (the η-term applied to them, `SatTr.indEta`, `ctorEta`, `quotEta`); a
recursor spine of exactly its arity is the excluded case.

Counterpart: none; MetaRocq's and CertiRocq's applications have no saturated nodes.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (lps : List Name)

/-- **The translator's η-terms of constructors and quotient constants exist** (`ctorTerm`,
`quotTerm` succeed). An open step (named hypothesis). -/
def EtaTermsOk10 : Prop :=
  (∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Metalean.Level lps.length) (order : List Nat),
      ∃ t₀ : Metalean.Expr ζ lps.length 0,
        Metalean.Frontend.ctorTerm (E.get η).block η s c ls order = .ok t₀) ∧
  (∀ (η : Head ζ .quot) (kind : Metalean.Export.QuotKind) (ls' : List (Metalean.Level lps.length)),
      ∃ t₀ : Metalean.Expr ζ lps.length 0,
        Metalean.Frontend.quotTerm η (E.get η).eqHead kind ls' = .ok t₀)

end

/-- Dropping the last element of `xs ++ rest`. -/
theorem append_eq_snoc10 {α : Type} {xs rest as' : List α} {a : α}
    (h : xs ++ rest = as' ++ [a]) :
    (∃ rest', rest = rest' ++ [a] ∧ as' = xs ++ rest') ∨ (rest = [] ∧ as'.length < xs.length) := by
  rcases SimCases.eq_nil_or_snoc rest with rfl | ⟨r, x, rfl⟩
  · right
    refine ⟨rfl, ?_⟩
    have := congrArg List.length h
    simp at this
    omega
  · left
    rw [← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    cases h2
    exact ⟨r, rfl, h1.symm⟩

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {lps : List Name}

/-- **`PrefixSat10` from `EtaTermsOk10`.** -/
theorem prefixSat10_of (hok : EtaTermsOk10 E lps) : PrefixSat10 E lps := by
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
      exact ⟨_, .ctorEta hl (by omega) (Classical.choose_spec (hok.1 _ _ _ _ _))⟩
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
  | quotType hu =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .quotType hu⟩
    · obtain ⟨t₀, ht₀⟩ := hok.2 _ .type _
      exact ⟨_, .quotEta hu (by simpa [quotArity] using hlt) ht₀⟩
  | quotMk hu =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .quotMk hu⟩
    · obtain ⟨t₀, ht₀⟩ := hok.2 _ .ctor _
      exact ⟨_, .quotEta hu (by simpa [quotArity] using hlt) ht₀⟩
  | quotLift hu =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .quotLift hu⟩
    · obtain ⟨t₀, ht₀⟩ := hok.2 _ .lift _
      exact ⟨_, .quotEta hu (by simpa [quotArity] using hlt) ht₀⟩
  | quotInd hu =>
    rcases append_eq_snoc10 hx.symm with ⟨r, rfl, rfl⟩ | ⟨rfl, hlt⟩
    · exact ⟨_, .quotInd hu⟩
    · obtain ⟨t₀, ht₀⟩ := hok.2 _ .ind _
      exact ⟨_, .quotEta hu (by simpa [quotArity] using hlt) ht₀⟩
  | quotEta hu hlt ht₀ =>
    subst hx
    simp only [List.length_append, List.length_singleton] at hlt
    exact ⟨_, .quotEta hu (by omega) ht₀⟩

/-- **`EtaSatConv10` from `EtaTermsOk10`, `CtorEtaTyped10` and `RecSatConv10`.** -/
theorem etaSatConv10_of_ok10 {B : Binds ζ} (hE : EnvWF E) (hok : EtaTermsOk10 E lps)
    (hη : CtorEtaTyped10 E lps) (hrec : RecSatConv10 E B lps) : EtaSatConv10 E B lps :=
  etaSatConv10_of10 hE (prefixSat10_of hok) hη hrec

end

end EraseProof.Partial
