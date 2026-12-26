import EraseProof.Partial.AppSpecial10
import EraseProof.Bridge.SatTyped

/-!
# `EtaSatConv10` at the non-recursor saturating heads

`EtaSatConv10` (the typed image of an application whose head saturates under the static
substitution is typed as the application of the images) reduces to the translator's own facts:
when `F A` is translated by `TrM.special` (a spine `c.{us} as` of a saturating binding `b`), the
prefix `F` has a translation when its arguments' images have a `SatTr` image (`PrefixSat10`), and
the prefix's image applied to the last argument's image is definitionally equal to the spine's
image (`SatTr.app_defeq`, which needs the constructors' η-terms typed, `CtorEtaTyped10`) except
when the last argument saturates a partial recursor spine; the application is then typed at the
spine's type (`Defeq.uniqTy`, `TypeEq.conv`). `etaSatConv10_of10`: `EtaSatConv10` from
`PrefixSat10`, `CtorEtaTyped10` and `RecSatConv10` (its instance at the recursor saturation, which
`SatTr.app_defeq` does not cover: a minor premise that `wrapCase` wraps is typed only under the case
telescope).

Counterpart: none; MetaRocq's and CertiRocq's applications have no saturated nodes.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)

/-- **A prefix of a saturating spine's argument images has an image**, unless the last argument
saturates a partial recursor spine. An open step (named hypothesis). -/
def PrefixSat10 : Prop :=
  ∀ (b : MBinding ζ) (us : List Level) (as' : List (Metalean.Expr ζ lps.length 0))
    (a t : Metalean.Expr ζ lps.length 0), b.isSpecial = true → SatTr E lps b us (as' ++ [a]) t →
    (∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (os : List (List (List Nat))), b = .recr η s os → as'.length < ι.recrEnd s →
        as'.length + 1 < ι.recrEnd s) →
    ∃ t₁, SatTr E lps b us as' t₁

/-- **The constructors' η-terms are typed** (the premise `hη` of `SatTr.app_defeq`). An open step
(named hypothesis). -/
def CtorEtaTyped10 : Prop :=
  ∀ (us : List Level) {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (k : Fin (ι.nctors s)) (o : List Nat),
    ∃ t₀ T₀ : Metalean.Expr ζ lps.length 0, SatTr E lps (.ctor η s k o) us [] t₀ ∧ E[.nil] ⊢ t₀ : T₀

/-- **`EtaSatConv10` at a last argument that saturates a partial recursor spine.** An open step
(named hypothesis). -/
def RecSatConv10 : Prop :=
  ∀ (F A : Lean.Expr) (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (.app F A) t₀ → E[.nil] ⊢ t₀ : T₀ →
    (∃ (c : Name) (us : List Level) (bs : List Lean.Expr) (ι : IndSig)
      (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (os : List (List (List Nat))),
      F = mkAppN (.const c us) bs.toArray ∧ B c = some (.recr η s os) ∧
      bs.length + 1 = ι.recrEnd s) →
    ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] F h' ∧
      TrM E B lps .nil [] A a₀' ∧ E[.nil] ⊢ Metalean.Expr.app h' a₀' : T₀

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- **`EtaSatConv10` from the translator's facts.** -/
theorem etaSatConv10_of10 (hE : EnvWF E) (hpre : PrefixSat10 E lps)
    (hη : CtorEtaTyped10 E lps) (hrec : RecSatConv10 E B lps) : EtaSatConv10 E B lps := by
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
    · obtain ⟨t₁, h₁⟩ := hpre b us bs' a' t₀ hs hsat hr
      have hF : TrM E B lps .nil [] (mkAppN (.const c us) bs.toArray) t₁ :=
        .special hb hs hlb (fun i x x' h1 h2 =>
          hargs i x x' (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1 ▸ h1)
            (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1 ▸ h2)) h₁
      have hA : TrM E B lps .nil [] A a' :=
        hargs bs.length A a' (by simp) (by simp [hlb])
      obtain ⟨U, hd⟩ := SatTr.app_defeq hE SrcDefeq.nil_ok
        (fun η s k o hbk => by subst hbk; exact hη us η s k o) hr h₁ hsat hty
      have hUT : E[.nil] ⊢ U ≡ T₀ typ := Metalean.Defeq.uniqTy hE .nil hd.right hty
      exact ⟨t₁, a', hF, hA, Metalean.TypeEq.conv hUT hd.left⟩
    · apply hrec _ _ t₀ T₀ ht0 hty
      simp only [not_forall] at hr
      obtain ⟨ι, η, s, os, hbr, hlt, hge⟩ := hr
      subst hbr
      exact ⟨c, us, bs, ι, η, s, os, rfl, hb, by omega⟩
  | _ => cases hx

/-- **Witnesses**: without saturating bindings `PrefixSat10` and `RecSatConv10` hold (no
`TrM.special`, no special binding). -/
theorem recSatConv10_none {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (lps : List Name) :
    RecSatConv10 E (fun _ => none) lps := by
  intro F A t₀ T₀ _ _ ⟨_, _, _, _, _, _, _, _, hb, _⟩
  cases hb

end

end EraseProof.Partial
