import EraseProof.Machine.Inst
import EraseProof.Machine.DepsEval
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst

/-!
# Dependencies under substitution and evaluation

`ErasesDepsMR lenv t` says that the λ□ environment `lenv` contains the erased dependencies of `t`.
It is preserved by substitution (`ErasesDepsMR.csubst`, `ErasesDepsMR.substl`), holds of an
application iff it holds of its parts (`ErasesDepsMR.mkApps_iff`), and is preserved by evaluation
with `LBEvalS RNatS defaultFlags` (`ErasesDepsMR.eval`). The evaluation rules of the realizer give
either the axiom applied to values (`axConst`, `axPartial`) or a result of the realizer
(`axFull`), whose dependencies are a hypothesis on the λ□ environment (`ResDeps`: the results of
the realised axioms of `lenv`, numbers, `Bool` and `Decidable` values, have their inductives in
`lenv`). Counterpart: MetaRocq's `erases_deps_subst` (`erasure/theories/EDeps.v:94`) and
`erases_deps_eval` (`EDeps.v:275`).
-/

open Lean Erasure EraseProof AsmNat
open EraseProof.Partial
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

/-- **Dependencies are preserved by substitution** (`ErasesDepsMR`). -/
theorem _root_.EraseProof.Machine.ErasesDepsMR.csubst {a b : LBTerm} {k : Nat} (ha : ErasesDepsMR E B σ lenv a)
    (hb : ErasesDepsMR E B σ lenv b) : ErasesDepsMR E B σ lenv (csubst a k b) := by
  induction hb generalizing k with
  | box => exact .box
  | bvar =>
    simp only [EraseProof.csubst]
    split
    · exact ha
    · split <;> exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => exact .lambda ih
  | letIn _ _ ihv ihb => exact .letIn ihv ihb
  | app _ _ ihf iha => exact .app ihf iha
  | const hc hl hd hbody hnr => exact .const hc hl hd hbody hnr
  | construct hi hind _ ih =>
    refine .construct hi hind fun a' ha' => ?_
    obtain ⟨a'', ha'', rfl⟩ := mem_csubstL11.1 ha'
    exact ih a'' ha''
  | case hi hind _ _ ihd ihb =>
    refine .case hi hind ihd fun br hbr => ?_
    obtain ⟨br', hbr', rfl⟩ := mem_csubstB11.1 hbr
    exact ihb br' hbr'
  | proj hi hind _ ihd => exact .proj hi hind ihd
  | fix _ ih =>
    refine .fix fun d hd => ?_
    obtain ⟨d', hd', rfl⟩ := mem_csubstD11.1 hd
    exact ih d' hd'
  | prim => exact .prim
  | natRec h1 h2 h3 h4 h5 => exact .natRec h1 h2 h3 h4 h5

/-- Substituting terms with erased dependencies. -/
theorem _root_.EraseProof.Machine.ErasesDepsMR.substl : ∀ {ts : List LBTerm} {b : LBTerm},
    (∀ t ∈ ts, ErasesDepsMR E B σ lenv t) → ErasesDepsMR E B σ lenv b →
      ErasesDepsMR E B σ lenv (EraseProof.substl ts b)
  | [], _, _, hb => hb
  | t :: _, _, hts, hb => by
    simp only [EraseProof.substl, List.foldl_cons]
    exact substl (fun u hu => hts u (List.mem_cons_of_mem _ hu))
      (ErasesDepsMR.csubst (hts t List.mem_cons_self) hb)

/-- An application spine has erased dependencies iff its head and arguments have. -/
theorem _root_.EraseProof.Machine.ErasesDepsMR.mkApps_iff : ∀ {f : LBTerm} {args : List LBTerm},
    ErasesDepsMR E B σ lenv (mkApps f args) ↔
      ErasesDepsMR E B σ lenv f ∧ ∀ a ∈ args, ErasesDepsMR E B σ lenv a
  | _, [] => by simp [mkApps]
  | _, a :: as => by
    rw [mkApps, mkApps_iff]
    constructor
    · rintro ⟨hfa, has⟩
      cases hfa with
      | app hf ha =>
        exact ⟨hf, fun b hb => (List.mem_cons.1 hb).elim (fun h => h ▸ ha) (has b)⟩
    · rintro ⟨hf, has⟩
      exact ⟨.app hf (has a List.mem_cons_self), fun b hb => has b (List.mem_cons_of_mem _ hb)⟩

/-- **Dependencies are preserved by `LBEvalS RNatS defaultFlags`**. -/
theorem _root_.EraseProof.Machine.ErasesDepsMR.eval (hR : ResDeps E B σ lenv) {tb vb : LBTerm}
    (h : ErasesDepsMR E B σ lenv tb) (hev : LBEvalS RNatS defaultFlags lenv tb vb) :
    ErasesDepsMR E B σ lenv vb := by
  induction hev with
  | box => exact .box
  | beta _ _ _ _ ih1 ih2 ih3 =>
    cases h with
    | app hf ha =>
      cases ih1 hf with
      | lambda hbody => exact ih3 (ErasesDepsMR.csubst (ih2 ha) hbody)
  | zeta _ _ ih1 ih2 =>
    cases h with
    | letIn hv hbody => exact ih2 (ErasesDepsMR.csubst (ih1 hv) hbody)
  | iota _ _ _ hbr _ _ _ ihd ihr =>
    cases h with
    | case _ _ hd hbrs =>
      obtain ⟨-, hargs⟩ := ErasesDepsMR.mkApps_iff.1 (ihd hd)
      refine ihr (ErasesDepsMR.substl (fun t ht => ?_) (hbrs _ (List.mem_of_getElem? hbr)))
      exact hargs t (List.mem_of_mem_drop (List.mem_reverse.1 ht))
  | iotaSing _ _ _ hbrs _ ihd ihr =>
    cases h with
    | case _ _ _ hb =>
      subst hbrs
      refine ihr (ErasesDepsMR.substl (fun t ht => ?_) (hb _ List.mem_cons_self))
      rw [List.eq_of_mem_replicate ht]
      exact .box
  | fix _ _ _ hunf _ ih1 ih2 ih3 =>
    cases h with
    | app hf ha =>
      obtain ⟨hfix, hargs⟩ := ErasesDepsMR.mkApps_iff.1 (ih1 hf)
      refine ih3 (.app (ErasesDepsMR.mkApps_iff.2 ⟨?_, hargs⟩) (ih2 ha))
      cases hfix with
      | fix hbodies =>
        unfold cunfoldFix at hunf
        obtain ⟨d, hd, he⟩ := Option.map_eq_some_iff.1 hunf
        have hfn := (Prod.mk.inj he).2
        subst hfn
        refine ErasesDepsMR.substl (fun t ht => ?_) (hbodies d (List.mem_of_getElem? hd))
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
        exact .fix hbodies
  | fixValue _ _ _ _ _ ih1 ih2 =>
    cases h with
    | app hf ha => exact .app (ih1 hf) (ih2 ha)
  | fix' hb => exact absurd hb (by decide)
  | delta hc hbody _ ih =>
    cases h with
    | const _ hl _ hdeps =>
      rw [hl] at hc
      cases hc
      exact ih (hdeps _ hbody)
    | natRec hl _ _ hbeq hsub =>
      rw [hl] at hc
      cases hc
      cases hbody
      exact ih (resDepsMR_natRec hR hl hbeq hsub)
  | proj _ _ _ _ hget _ ihd ihr =>
    cases h with
    | proj _ _ hd =>
      obtain ⟨-, hargs⟩ := ErasesDepsMR.mkApps_iff.1 (ihd hd)
      exact ihr (hargs _ (List.mem_of_getElem? hget))
  | projProp => exact .box
  | construct _ _ _ _ _ ih1 ih2 =>
    cases h with
    | app hf ha => exact .app (ih1 hf) (ih2 ha)
  | appCong _ _ _ ih1 ih2 =>
    cases h with
    | app hf ha => exact .app (ih1 hf) (ih2 ha)
  | prim => exact h
  | atom => exact h
  | axConst => exact h
  | axPartial _ _ _ _ _ ih1 ih2 =>
    cases h with
    | app hf ha =>
      obtain ⟨hc, hvs⟩ := ErasesDepsMR.mkApps_iff.1 (ih1 hf)
      refine ErasesDepsMR.mkApps_iff.2 ⟨hc, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hvs x hx
      · rw [List.mem_singleton.1 hx]; exact ih2 ha
  | axFull _ hl hRc _ _ hg => exact resDepsMR_res hR hl hRc hg

end EraseProof.MachineMR
