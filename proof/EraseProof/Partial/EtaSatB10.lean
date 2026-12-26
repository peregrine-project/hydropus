import EraseProof.Partial.PrefixSatC10

/-!
# `EtaSatConv10` from facts about the table's bindings

`CtorTermOk10`, `EtaTermsOk10` and `CtorEtaTyped10` quantify over every level list and every field
order, and are false as soon as the environment has a constructor head: `ctorTerm` fails at
the order `[]` of a constructor with a field (`orderMaps?` checks the length), and no `SatTr` image
exists at a level list of the wrong length (`TrLevels` fails). Their corrected statements are
relative to what the translation uses: the constructors' η-terms at the orders the table `B` binds
(`CtorTermOkB10`), and typed η-terms at the levels at which the constructor's spine has an image
(`CtorEtaTypedS10`). `PrefixSatB10` is `PrefixSat10` at the table's bindings, proved from
`CtorTermOkB10` (`prefixSatB10_of_ctor`), and `etaSatConv10_ofB10` derives `EtaSatConv10` from
`PrefixSatB10`, `CtorEtaTypedS10` and `RecSatConv10`.

Counterpart: none; MetaRocq's and CertiRocq's applications have no saturated nodes.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)

/-- **`PrefixSat10` at the table's bindings.** -/
def PrefixSatB10 : Prop :=
  ∀ (c : Name) (b : MBinding ζ) (us : List Level) (as' : List (Metalean.Expr ζ lps.length 0))
    (a t : Metalean.Expr ζ lps.length 0), B c = some b → b.isSpecial = true →
    SatTr E lps b us (as' ++ [a]) t →
    (∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (os : List (List (List Nat))), b = .recr η s os → as'.length < ι.recrEnd s →
        as'.length + 1 < ι.recrEnd s) →
    ∃ t₁, SatTr E lps b us as' t₁

/-- **The constructors' η-terms exist at the orders the table binds.** An open step (named
hypothesis). -/
def CtorTermOkB10 : Prop :=
  ∀ (c : Name) {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (k : Fin (ι.nctors s))
    (order : List Nat), B c = some (.ctor η s k order) →
    ∀ (ls : Fin ι.nlevels → Metalean.Level lps.length),
      ∃ t₀ : Metalean.Expr ζ lps.length 0,
        Metalean.Frontend.ctorTerm (E.get η).block η s k ls order = .ok t₀

/-- **The constructors' η-terms are typed at the levels where the spine has an image** (the
premise `hη` of `SatTr.app_defeq` at a spine's binding). An open step (named hypothesis). -/
def CtorEtaTypedS10 : Prop :=
  ∀ (us : List Level) {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (k : Fin (ι.nctors s)) (o : List Nat) (as : List (Metalean.Expr ζ lps.length 0))
    (t : Metalean.Expr ζ lps.length 0), SatTr E lps (.ctor η s k o) us as t →
    ∃ t₀ T₀ : Metalean.Expr ζ lps.length 0, SatTr E lps (.ctor η s k o) us [] t₀ ∧
      E[.nil] ⊢ t₀ : T₀

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- **`PrefixSatB10` from `CtorTermOkB10`.** -/
theorem prefixSatB10_of_ctor (hok : CtorTermOkB10 E B lps) : PrefixSatB10 E B lps := by
  intro c0 b us as' a t hb _ hsat hr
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
      exact ⟨_, .ctorEta hl (by omega) (Classical.choose_spec (hok c0 _ _ _ _ hb _))⟩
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

/-- **`EtaSatConv10` from `PrefixSatB10`, `CtorEtaTypedS10` and `RecSatConv10`.** -/
theorem etaSatConv10_ofB10 (hE : EnvWF E) (hpre : PrefixSatB10 E B lps)
    (hη : CtorEtaTypedS10 E lps) (hrec : RecSatConv10 E B lps) : EtaSatConv10 E B lps := by
  intro F A t₀ T₀ ht hty hnot
  have ht0 := ht
  generalize hx : Lean.Expr.app F A = x at ht
  cases ht with
  | app _ hf ha => cases hx; exact absurd ⟨_, _, rfl, hf, ha⟩ hnot
  | @special c us _ _ _ as as' b t hb hs hlen hargs hsat =>
    obtain ⟨bs, rfl, rfl⟩ := SrcDefeq.spine_app hx.symm
    rcases SimCases.eq_nil_or_snoc as' with rfl | ⟨bs', a', rfl⟩
    · simp at hlen
    have hlb : bs.length = bs'.length := by simp at hlen; omega
    by_cases hr : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
        (os : List (List (List Nat))), b = .recr η s os → bs'.length < ι.recrEnd s →
          bs'.length + 1 < ι.recrEnd s
    · obtain ⟨t₁, h₁⟩ := hpre c b us bs' a' t₀ hb hs hsat hr
      have hF : TrM E B lps .nil [] (mkAppN (.const c us) bs.toArray) t₁ :=
        .special hb hs hlb (fun i x x' h1 h2 =>
          hargs i x x' (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1 ▸ h1)
            (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1 ▸ h2)) h₁
      have hA : TrM E B lps .nil [] A a' :=
        hargs bs.length A a' (by simp) (by simp [hlb])
      obtain ⟨U, hd⟩ := SatTr.app_defeq hE SrcDefeq.nil_ok
        (fun η s k o hbk => by subst hbk; exact hη us η s k o _ _ hsat) hr h₁ hsat hty
      have hUT : E[.nil] ⊢ U ≡ T₀ typ := Metalean.Defeq.uniqTy hE .nil hd.right hty
      exact ⟨t₁, a', hF, hA, Metalean.TypeEq.conv hUT hd.left⟩
    · apply hrec _ _ t₀ T₀ ht0 hty
      simp only [not_forall] at hr
      obtain ⟨ι, η, s, os, hbr, hlt, hge⟩ := hr
      subst hbr
      exact ⟨c, us, bs, ι, η, s, os, rfl, hb, by omega⟩
  | _ => cases hx

/-- **`EtaSatConv10` from `CtorTermOkB10`, `CtorEtaTypedS10` and `RecSatConv10`.** -/
theorem etaSatConv10_of_ctorB10 (hE : EnvWF E) (hok : CtorTermOkB10 E B lps)
    (hη : CtorEtaTypedS10 E lps) (hrec : RecSatConv10 E B lps) : EtaSatConv10 E B lps :=
  etaSatConv10_ofB10 hE (prefixSatB10_of_ctor hok) hη hrec

end

/-- **Witnesses**: without bindings `CtorTermOkB10` holds; over the empty signature list
`CtorEtaTypedS10` holds. -/
theorem ctorTermOkB10_none {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (lps : List Name) :
    CtorTermOkB10 E (fun _ => none) lps := by
  intro _ _ _ _ _ _ hb
  cases hb

theorem ctorEtaTypedS10_nil (E : Metalean.Env .nil) (lps : List Name) : CtorEtaTypedS10 E lps :=
  fun _ _ η => nomatch η

end EraseProof.Partial
