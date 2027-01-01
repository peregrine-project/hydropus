import MetaleanExt.Compat.Level.Kernel
import EraseProof.Final
import EraseProof.FirstOrder
import NaturalModel.LitSmall.Facts

/-!
# `erase_correct` at a literal above `peanoMaxLiteral`

The eraser at `nat := .peano` rejects literals above `peanoMaxLiteral`, and it builds the unary
numeral of a literal by recursion, so the unary program of `c N` for large `N` is never computed.
`erase_correct_ref` is `erase_correct` (`EraseProof/Final.lean`) with the eraser's run replaced by
its three results (an erasure `tb` of the term, its erased dependencies in `lenv`, `lenv`
closed) and with the fragment test run on a *reference* term `e₁` that has the constants of `e` at
the same occurrences (`SameConsts e₁ e`): the facts of the fragment test that `erase_correct`
uses are about the closure `decls`, except two facts on the term's constants, which transfer.

`erases_cN` supplies the erasure of `c N` for every `N`, to be used with the reference `c 1`: it
is `app (const c) (natLB iid N)` (the application and constant rules of the erasure relation, and
`erases_lit`), with the dependencies of `c 1`'s erasure (the erased dependencies of a constructor do not
depend on its index).
-/

open Lean Erasure
open Metalean (Defeq)

namespace EraseProof.ProgModel.Gen

open NaturalModel.LitSmall

/-- Two terms with the constants and projections at the same places, for every predicate. -/
def SameConsts (e₁ e : Lean.Expr) : Prop := ∀ p : Name → Prop, ConstsIn p e₁ → ConstsIn p e

theorem sameConsts_lit (c : Name) (us : List Level) (k N : Nat) :
    SameConsts (.app (.const c us) (.lit (.natVal k))) (.app (.const c us) (.lit (.natVal N))) :=
  fun _ h => ⟨h.1, trivial⟩

variable {P decls : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
  {view : EnvView} {cfg : ErasureConfig} {lps : List Name}

/-- **`erase_correct` without the eraser's run on the term**: the closure from the fragment test
on a reference term with the same constants, the erasure and its dependencies given. -/
theorem erase_correct_ref {e₁ e v : Lean.Expr} {t₁ t : Metalean.Expr ζ lps.length 0}
    {lenv : GlobalDeclarations} {tb : LBTerm}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P) (he₁ : TrM E B lps .nil List.nil e₁ t₁)
    (hfrag : collectDeps view cfg e₁ = .ok decls) (hsame : SameConsts e₁ e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (her : Erases E B lps (evalEnvOf view cfg decls) .nil List.nil e tb)
    (hdeps : ErasesDeps E B (evalEnvOf view cfg decls) lenv tb) (hlc : LenvClosed lenv)
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B lps) e v) :
    ∃ vb, Erases E B lps (evalEnvOf view cfg P) .nil List.nil v vb ∧ LBEval defaultFlags lenv tb vb := by
  have hsub := collectDeps_sub henv hview hpre he₁ hfrag
  obtain ⟨hinj, -, -, hcl, -, -, -, -, hblk, harity, hprs⟩ :=
    collectDeps_spec henv hview hpre he₁ hfrag
  have hpcl := fun ci hci p hp hco => (hprs ci hci p hp hco).1
  obtain ⟨hcS₁, hscl, hpclS⟩ := collectDeps_sibs henv hview hpre he₁ hfrag
  have hcS := hsame _ hcS₁
  obtain ⟨hev', hcv⟩ :=
    SrcEval.restrictA hsub (fun _ _ => CollectSpec.compiled_false_of_none) hcl hpclS hscl (fun _ _ h => SimInd.ctor_listed henv h) hcS hev
  obtain ⟨vb, hv, hlb⟩ := erases_correct henv hwf hsub hinj hblk harity hlc he hty her hdeps hev'
  exact ⟨vb, Erases.extendA hsub hcl hpcl (Restrict.SibIn_isSome hcv) hv, hlb⟩

/-- `erase_correct_ref` at a first-order value: the main term evaluates to the value's structural
erasure. -/
theorem erase_correct_ref_fo {e₁ e v : Lean.Expr} {t₁ t : Metalean.Expr ζ lps.length 0}
    {lenv : GlobalDeclarations} {tb : LBTerm}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P) (he₁ : TrM E B lps .nil List.nil e₁ t₁)
    (hfrag : collectDeps view cfg e₁ = .ok decls) (hsame : SameConsts e₁ e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (her : Erases E B lps (evalEnvOf view cfg decls) .nil List.nil e tb)
    (hdeps : ErasesDeps E B (evalEnvOf view cfg decls) lenv tb) (hlc : LenvClosed lenv)
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B lps) e v)
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v) :
    LBEval defaultFlags lenv tb (foErase (evalEnvOf view cfg P) v List.nil) := by
  obtain ⟨vb, hv, hlb⟩ :=
    erase_correct_ref henv hwf hview hpre he₁ hfrag hsame he hty her hdeps hlc hev
  have hsub : SubEnv (evalEnvOf view cfg P).decls P := fun _ => CollectSub.findDecl_of_view hview
  rw [← Erases.firstOrder henv hwf hsub hfo hv hlb]
  exact hlb

/-! ## The erasure of `c N` -/

/-- The dependencies of a unary numeral from those of the numeral `1`. -/
theorem erasesDeps_natLB {σ : EvalEnv} {lenv : GlobalDeclarations} {iid : InductiveId}
    (h : ErasesDeps E B σ lenv (natLB iid 1)) : ∀ N, ErasesDeps E B σ lenv (natLB iid N) := by
  have h1 : ErasesDeps E B σ lenv (.construct iid 1 List.nil) := by
    cases h with
    | app hf _ => exact hf
  have h0 : ErasesDeps E B σ lenv (.construct iid 0 List.nil) := by
    cases h1 with
    | construct hT hI _ => exact .construct hT hI (fun _ h => nomatch h)
  intro N
  induction N with
  | zero => exact h0
  | succ k ih => exact .app h1 ih

/-- **The erasure of `c N`** at every `N`, with the dependencies of the erasure of `c 1`. -/
theorem erases_cN {σ : EvalEnv} {lenv : GlobalDeclarations} {iid : InductiveId} {c : Name}
    {us : List Level} (hat : σ.isAtom c = false) (hsp : specialArity σ c = none)
    (hrec : ∀ rv, findDecl σ.decls c ≠ some (.recInfo rv)) (hco : σ.casesOn? c = none)
    (hN : IndIdOf σ ``Nat = some iid)
    (hdeps₁ : ErasesDeps E B σ lenv (.app (.const (toKername c)) (natLB iid 1))) (N : Nat) :
    Erases E B lps σ .nil List.nil (.app (.const c us) (.lit (.natVal N)))
        (.app (.const (toKername c)) (natLB iid N)) ∧
      ErasesDeps E B σ lenv (.app (.const (toKername c)) (natLB iid N)) := by
  refine ⟨.app ?_ (.const hat hsp hrec) (erases_lit hN N), ?_⟩
  · rintro ⟨c', us', hfn, hs⟩
    cases hfn
    rcases hs with ⟨cv, hcv⟩ | hco' | ⟨qv, hqv, hq⟩ | ⟨rv, hrv⟩
    · unfold specialArity at hsp; rw [hcv] at hsp; cases hsp
    · rw [hco] at hco'; cases hco'
    · unfold specialArity at hsp; rw [hqv] at hsp; simp only at hsp; rw [hsp] at hq; cases hq
    · exact hrec rv hrv
  · cases hdeps₁ with
    | app hc hl => exact .app hc (erasesDeps_natLB hl N)

end EraseProof.ProgModel.Gen
