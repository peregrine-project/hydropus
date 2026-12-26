import EraseProof.Machine.CasesNat
import EraseProof.Partial.DepsLift11
import EraseProof.Simulation.Ind

/-!
# Erased dependencies under lifting, for machine naturals

`erasesDepsM_of_lbLift`: if the lifting of a λ□ term has erased dependencies (`ErasesDepsM`), so has
the term. Used for the alternatives of the `Nat.casesOn` erasure, which occur lifted under the
`let` of the discriminant (`casesNatT`). Counterpart: MetaRocq's `erases_deps_lift`
(`erasure/theories/EDeps.v`), the other direction; the reflection has none.

`simM_casesLitZero`: `Nat.casesOn` on `0` (`SrcEvalM.casesLitZero`), from
`ErasesM.casesNat_inv` and `evalS_casesNat_zero`; the arguments of the `casesOn` spine are typed
(`casesOn_arg`).
-/

open Lean Erasure EraseProof AsmNat
open EraseProof.Partial
open Pipeline.Spec

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {L : GlobalDeclarations}

/-- **Lifting reflects the dependencies** (`ErasesDepsM`). -/
theorem erasesDepsM_of_lbLift {n : Nat} {t : LBTerm} (h : ErasesDepsM E B σ L t) :
    ∀ {k : Nat} {a : LBTerm}, t = lbLift n k a → ErasesDepsM E B σ L a := by
  induction h with
  | box =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    exact .box
  | bvar =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> first | exact .bvar | cases he
  | fvar =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .fvar
  | lambda _ ih =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .lambda (ih rfl)
  | letIn _ _ ihv ihb =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .letIn (ihv rfl) (ihb rfl)
  | app _ _ ihf iha =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .app (ihf rfl) (iha rfl)
  | const hc hl hd hbody =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .const hc hl hd hbody
  | construct hi hind _ ih =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .construct hi hind fun y hy => ih _ (mem_lbLiftL11.2 ⟨y, hy, rfl⟩) rfl
  | case hi hind _ _ ihd ihb =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .case hi hind (ihd rfl) fun br hbr => ihb _ (mem_lbLiftB11.2 ⟨br, hbr, rfl⟩) rfl
  | proj hi hind _ ihd =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .proj hi hind (ihd rfl)
  | fix _ ih =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .fix fun d hd => ih _ (mem_lbLiftD11.2 ⟨d, hd, rfl⟩) rfl
  | prim =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .prim
  | natRec h1 h2 h3 h4 h5 =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .natRec h1 h2 h3 h4 h5

/-- The dependencies of the branches of the `Nat.casesOn` erasure. -/
theorem deps_casesNatT {nn : BinderName} {d z s : LBTerm}
    (h : ErasesDepsM E B σ L (casesNatT nn d (lbLift 1 0 z) (lbLift 1 0 s))) :
    ErasesDepsM E B σ L d ∧ ErasesDepsM E B σ L z ∧ ErasesDepsM E B σ L s := by
  unfold casesNatT at h
  cases h with
  | letIn hd hb =>
  cases hb with
  | case _ _ _ hbrs =>
  refine ⟨hd, erasesDepsM_of_lbLift (hbrs ([], lbLift 1 0 z) (by simp)) rfl, ?_⟩
  have h1 := hbrs ([], .app (lbLift 1 0 s) (app2K ``Nat.sub (.bvar 0) (primN 1))) (by simp)
  cases h1 with
  | app hs _ => exact erasesDepsM_of_lbLift hs rfl

variable {P : List ConstantInfo} {lps : List Name} {lenv : GlobalDeclarations}

/-- **`Nat.casesOn` on `0`** (`SrcEvalM.casesLitZero`). -/
theorem simM_casesLitZero (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {c : Name} {us : List Level}
    {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr}
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal 0)))
    (halt : as[casesMajor iv + 1]? = some alt) (hv : SrcEvalM σ (SrcConv E B lps) alt v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal 0))) (iha : SimM E B lps σ lenv alt v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesLitZero hcs hnat hlen hm hmv halt hv
  have hiv := H.natCases c iv hcs hnat
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  obtain ⟨z₀, Z, hz₀, hZ⟩ := SimInd.casesOn_arg henv hsub hcs halt he ht
  rcases ErasesM.casesNat_inv hcs hiv hlen (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, hz, -⟩
  · exact simM_box H sr hsrc hbx
  · have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
    rw [h1] at hm halt
    cases hm; cases halt
    obtain ⟨hdd, hdz, -⟩ := deps_casesNatT hdeps
    obtain ⟨mb, -, hevm, hnum⟩ := ihm hm₀ ⟨M, hM⟩ hd hdd
    rw [hnum 0 rfl] at hevm
    obtain ⟨vb, hvb, hevz, hnumv⟩ := iha hz₀ ⟨Z, hZ⟩ hz hdz
    exact ⟨vb, hvb, evalS_casesNat_zero H.cases hevm hevz, hnumv⟩

end EraseProof.Machine
