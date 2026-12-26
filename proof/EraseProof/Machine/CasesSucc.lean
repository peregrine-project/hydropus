import EraseProof.Machine.Deps
import EraseProof.Machine.DepsEval
import EraseProof.Source.Defeq
import Pipeline.Spec.RiskCasesNat

/-!
# The encoding of a number has no dependencies

`enc k` is the λ□ encoding of the number `k` at `nat := .machine`: a primitive integer, or a λ over
an application to primitive integers. It mentions no constant, so `ErasesDepsM` holds of it in every
λ□ environment (`deps_enc`).
-/

open Lean Erasure EraseProof AsmNat
open EraseProof.Partial
open Pipeline.Spec
open Metalean (EnvWF WHRedS)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
variable {P : List ConstantInfo} {lps : List Name} {lenv : GlobalDeclarations}

/-- The encoding of a number has no dependencies. -/
theorem deps_enc {L : GlobalDeclarations} (k : Nat) : ErasesDepsM E B σ L (enc k) := by
  unfold enc
  split
  · exact .prim
  · refine .lambda ?_
    rw [ErasesDepsM.mkApps_iff]
    refine ⟨.bvar, fun a ha => ?_⟩
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp ha
    exact .prim

/-- **`Nat.casesOn` on `k + 1`** (`SrcEvalM.casesLitSucc`), for a successor alternative that is
not a special spine. -/
theorem simM_casesLitSucc (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c : Name}
    {us : List Level} {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat}
    (hns : ¬ SpecialSpine σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalM σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesLitSucc hcs hnat hlen hm hmv halt hv
  have hiv := H.natCases c iv hcs hnat
  -- the typed translations of the major and of `alt k`
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt', t₃, halt', ht₃, hred⟩ := casesOnLit_whred henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt'
  subst halt'
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht₃
  have hd3 := WHRedS.defeq hE SrcDefeq.nil_ok hred hd2.right
  -- the erasure
  rcases ErasesM.casesNat_inv hcs hiv hlen (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, -, hs⟩
  · exact simM_box H sr hsrc hbx
  · have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
    rw [h1] at hm halt
    cases hm; cases halt
    obtain ⟨hdd, -, hds⟩ := deps_casesNatT hdeps
    obtain ⟨mb, -, hevm, hnum⟩ := ihm hm₀ ⟨M, hM⟩ hd hdd
    rw [hnum (k + 1) rfl] at hevm
    obtain ⟨vb, hvb, hevs, hnumv⟩ :=
      iha ht₃ ⟨T, hd3.right⟩ (.app hns hs .litVal) (.app hds (deps_enc k))
    exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm hevs, hnumv⟩

end EraseProof.Machine
