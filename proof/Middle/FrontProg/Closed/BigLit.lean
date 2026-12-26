import LcnfProof.ProgModel.SlowW
import Middle.FrontProg.Closed.SrcCheck
import LcnfProof.ProgModel.EraseLit
import EraseProof.Oracle.Infer

/-!
# Programs `c N` at every literal `N`

The Metalean translation of a literal `N` is the unary numeral `natLitM η N` (`TrM.lit`), `N`
constructors deep, so `frontGen` on `c N` builds and types a term of that size. Here the main term is checked once for the constant `c`, without the
literal:

* `natHeads? B`: the heads that the name table binds to `Nat`, `Nat.zero`, `Nat.succ`, at the
  literal signature (the premises of `TrM.lit`, which do not depend on the literal);
* `mainCheck`: `c` translates (`trAny`), is not a special head, and has a type `Π (x : A), T`
  with `A` the inductive `Nat` (`SlowF`); then for every `N`, `c N` translates to
  `app f (natLitM η N)` (`TrM.app`, `TrM.lit`) and is typed (`appDF`, `natLitM_typed`,
  `Defeq.inst_congr`), which is the statement `MainN`; no term of size `N` is built.

`frontHyp_lit`: the check of the front on `c 1` (`frontGen`) with `mainCheck` gives, for every `N`,
a `FrontProg` with main term `c N` and its `FrontHyp`. The other hypotheses of `FrontHyp` (the
model of the program, the view, the pre-definitions) do not read the main term.
-/

open Lean Erasure EraseProof Metalean
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF

namespace Middle.FrontProg.Closed

variable {ζ : Sigs}

/-- The premises of `TrM.lit`. -/
structure NatHeads (B : Binds ζ) where
  η : Head ζ (.inductive natSig)
  o₀ : List Nat
  o₁ : List Nat
  hN : B ``Nat = some (.ind η 0)
  hZ : B ``Nat.zero = some (.ctor η 0 0 o₀)
  hS : B ``Nat.succ = some (.ctor η 0 1 o₁)

/-- The heads of `Nat` and its constructors, as `trLit` finds them. -/
def natHeads? (B : Binds ζ) : Option (NatHeads B) :=
  match hN : B ``Nat with
  | some (.ind (ι := ι) η s) =>
    if hι : ι = natSig then by
      subst hι
      exact
        if hs : s = 0 then
          match hZ : B ``Nat.zero, hS : B ``Nat.succ with
          | some (.ctor (ι := ι₀) η₀ s₀ c₀ o₀), some (.ctor (ι := ι₁) η₁ s₁ c₁ o₁) =>
            if h0 : hidx η₀ = hidx η ∧ s₀.val = 0 ∧ c₀.val = 0 ∧ hidx η₁ = hidx η ∧ s₁.val = 0 ∧
                c₁.val = 1 then
              some ⟨η, o₀, o₁, by rw [hN, hs],
                (by
                  obtain ⟨hsig, hh⟩ := hidx_inj η₀ η h0.1
                  cases hsig
                  cases eq_of_heq hh
                  have e1 : s₀ = 0 := Fin.ext h0.2.1
                  subst e1
                  have e2 : c₀ = 0 := Fin.ext h0.2.2.1
                  subst e2
                  exact hZ),
                (by
                  obtain ⟨hsig, hh⟩ := hidx_inj η₁ η h0.2.2.2.1
                  cases hsig
                  cases eq_of_heq hh
                  have e1 : s₁ = 0 := Fin.ext h0.2.2.2.2.1
                  subst e1
                  have e2 : c₁ = 1 := Fin.ext h0.2.2.2.2.2
                  subst e2
                  exact hS)⟩
            else none
          | _, _ => none
        else none
    else none
  | _ => none

/-- `c` is not a special head. -/
def notSpecialB (B : Binds ζ) (c : Name) : Bool :=
  match B c with
  | some b => !b.isSpecial
  | none => true

theorem notSpecial_of_B {B : Binds ζ} {c : Name} (h : notSpecialB B c = true) :
    ∀ N, ¬ SpecialHead B (.app (.const c List.nil) (.lit (.natVal N))) := by
  rintro N ⟨c', us, b, hfn, hb, hs⟩
  simp only [Lean.Expr.getAppFn] at hfn
  cases hfn
  unfold notSpecialB at h
  rw [hb] at h
  simp [hs] at h

/-- An application of a function of type `Π (x : A), T` to a term of type `A` is typed. -/
theorem app_typed {E : Env ζ} {ℓ : Nat} {f a A : Metalean.Expr ζ ℓ 0}
    {T : Metalean.Expr ζ ℓ 1} (hE : EnvWF E) (hf : E[.nil] ⊢ f : .forallE A T)
    (ha : E[.nil] ⊢ a : A) : ∃ T', E[.nil] ⊢ .app f a : T' := by
  have ⟨_, hpi⟩ := hf.regular
  have ⟨⟨l₁, hA⟩, ⟨l₂, hT⟩⟩ := hpi.forallE_inv
  have hTi := Defeq.inst_congr hT ha
  exact ⟨_, .appDF hA hT hf ha hTi⟩

/-- The facts of the main term `c N`, for every `N`. -/
def MainN {E : Env ζ} (B : Binds ζ) (c : Name) : Prop :=
  ∀ N, ∃ t : Metalean.Expr ζ 0 0,
    TrM E B List.nil .nil List.nil (.app (.const c List.nil) (.lit (.natVal N))) t ∧
      ∃ T, E[.nil] ⊢ t : T

/-- **The main term `c N` for every `N`, checked once.** -/
def mainCheck (k tk : Nat) {E : Env ζ} (B : Binds ζ) (hE : EnvWF E) (c : Name) :
    Except String (PLift (MainN (E := E) B c)) :=
  if hs : notSpecialB B c = true then
    match natHeads? B with
    | none => .error "main term: no Nat heads"
    | some nh =>
      match trAny E B hE k tk List.nil (.const c List.nil) with
      | none => .error "main term: head not translated"
      | some ⟨f, hf⟩ =>
        match (EraseProof.ProgModel.SlowW.recSel k).infer hE ctxWF_nil f with
        | .error _ => .error "main term: head not typed"
        | .ok ⟨.forallE A T, htf⟩ =>
          match deq? A (.ind nh.η 0 ![] ![] ![]) with
          | .ok ⟨hA⟩ => .ok ⟨fun N =>
              ⟨_, TrM.app (notSpecial_of_B hs N) hf (TrM.lit nh.hN nh.hZ nh.hS),
                app_typed hE htf (hA ▸ OracleInfer.natLitM_typed (E := E) (lps := List.nil) nh.η N)⟩⟩
          | .error _ => .error "main term: the head's domain is not Nat"
        | .ok _ => .error "main term: the head's type is not a Π"
  else .error "main term: special head"

/-- The front source of `c 1`, the reference of `c N`. -/
def FrontSrc.atLit (s : FrontSrc) (e : Lean.Expr) : FrontSrc := { s with e := e }

/-- The check of the front at every literal: the front on the reference term and the main term
once. -/
def frontLitCheck (k tk : Nat) (s : FrontSrc) (c : Name) : Bool :=
  match frontGen k tk (s.atLit (.app (.const c List.nil) (.lit (.natVal 1)))) with
  | .ok r => (mainCheck k tk r.1.B r.2.2.2.2.2.2.hwf c).toBool
  | .error _ => false

/-- **`FrontHyp` of `c N` for every `N`** from the check at the reference `c 1`. -/
theorem frontHyp_lit {k tk : Nat} {s : FrontSrc} {c : Name} (h : frontLitCheck k tk s c = true) :
    ∀ N, ∃ p : Pipeline.FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧
      p.lps = List.nil ∧ p.e = .app (.const c List.nil) (.lit (.natVal N)) ∧
      Pipeline.FrontHyp p := by
  unfold frontLitCheck at h
  split at h
  · rename_i r hr
    obtain ⟨⟨P, ζ', E, B, view, cfg, lps, e, t⟩, hP, hv, hc, hl, he, hF⟩ := r
    simp only at hP hv hc hl he h
    subst hl
    have hm := holds_of_toBool h
    intro N
    obtain ⟨tN, htr, hty⟩ := hm N
    exact ⟨⟨P, ζ', E, B, view, cfg, List.nil, _, tN⟩, hP, hv, hc, rfl, rfl,
      ⟨hF.henv, hF.hwf, hF.hview, hF.hpre, htr, hty⟩⟩
  · cases h

end Middle.FrontProg.Closed
