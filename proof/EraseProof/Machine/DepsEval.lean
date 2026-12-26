import EraseProof.Machine.Inst

/-!
# Erased dependencies of application spines at `nat := .machine`

`ErasesDepsM E B σ lenv t` says that the constants and inductives which the λ□ term `t` mentions are
declared in `lenv` as erasures of their source declarations. `ErasesDepsM.mkApps_iff`: it holds of an
application spine iff it holds of the head and of every argument.
-/

open Lean Erasure EraseProof AsmNat
open EraseProof.Partial
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

/-- **Dependencies are preserved by substitution** (`ErasesDepsM`). -/
theorem ErasesDepsM.csubst {a b : LBTerm} {k : Nat} (ha : ErasesDepsM E B σ lenv a)
    (hb : ErasesDepsM E B σ lenv b) : ErasesDepsM E B σ lenv (csubst a k b) := by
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
  | const hc hl hd hbody => exact .const hc hl hd hbody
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
theorem ErasesDepsM.substl : ∀ {ts : List LBTerm} {b : LBTerm},
    (∀ t ∈ ts, ErasesDepsM E B σ lenv t) → ErasesDepsM E B σ lenv b →
      ErasesDepsM E B σ lenv (EraseProof.substl ts b)
  | [], _, _, hb => hb
  | t :: _, _, hts, hb => by
    simp only [EraseProof.substl, List.foldl_cons]
    exact ErasesDepsM.substl (fun u hu => hts u (List.mem_cons_of_mem _ hu))
      (ErasesDepsM.csubst (hts t List.mem_cons_self) hb)

/-- An application spine has erased dependencies iff its head and arguments have. -/
theorem ErasesDepsM.mkApps_iff : ∀ {f : LBTerm} {args : List LBTerm},
    ErasesDepsM E B σ lenv (mkApps f args) ↔
      ErasesDepsM E B σ lenv f ∧ ∀ a ∈ args, ErasesDepsM E B σ lenv a
  | _, [] => by simp [mkApps]
  | _, a :: as => by
    rw [mkApps, ErasesDepsM.mkApps_iff]
    constructor
    · rintro ⟨hfa, has⟩
      cases hfa with
      | app hf ha =>
        exact ⟨hf, fun b hb => (List.mem_cons.1 hb).elim (fun h => h ▸ ha) (has b)⟩
    · rintro ⟨hf, has⟩
      exact ⟨.app hf (has a List.mem_cons_self), fun b hb => has b (List.mem_cons_of_mem _ hb)⟩

/-- **Dependencies are preserved by `LBEvalS RNatS defaultFlags`**. -/
theorem ErasesDepsM.eval (hR : ResDeps E B σ lenv) {tb vb : LBTerm}
    (h : ErasesDepsM E B σ lenv tb) (hev : LBEvalS RNatS defaultFlags lenv tb vb) :
    ErasesDepsM E B σ lenv vb := by
  induction hev with
  | box => exact .box
  | beta _ _ _ _ ih1 ih2 ih3 =>
    cases h with
    | app hf ha =>
      cases ih1 hf with
      | lambda hbody => exact ih3 (ErasesDepsM.csubst (ih2 ha) hbody)
  | zeta _ _ ih1 ih2 =>
    cases h with
    | letIn hv hbody => exact ih2 (ErasesDepsM.csubst (ih1 hv) hbody)
  | iota _ _ _ hbr _ _ _ ihd ihr =>
    cases h with
    | case _ _ hd hbrs =>
      obtain ⟨-, hargs⟩ := ErasesDepsM.mkApps_iff.1 (ihd hd)
      refine ihr (ErasesDepsM.substl (fun t ht => ?_) (hbrs _ (List.mem_of_getElem? hbr)))
      exact hargs t (List.mem_of_mem_drop (List.mem_reverse.1 ht))
  | iotaSing _ _ _ hbrs _ ihd ihr =>
    cases h with
    | case _ _ _ hb =>
      subst hbrs
      refine ihr (ErasesDepsM.substl (fun t ht => ?_) (hb _ List.mem_cons_self))
      rw [List.eq_of_mem_replicate ht]
      exact .box
  | fix _ _ _ hunf _ ih1 ih2 ih3 =>
    cases h with
    | app hf ha =>
      obtain ⟨hfix, hargs⟩ := ErasesDepsM.mkApps_iff.1 (ih1 hf)
      refine ih3 (.app (ErasesDepsM.mkApps_iff.2 ⟨?_, hargs⟩) (ih2 ha))
      cases hfix with
      | fix hbodies =>
        unfold cunfoldFix at hunf
        obtain ⟨d, hd, he⟩ := Option.map_eq_some_iff.1 hunf
        have hfn := (Prod.mk.inj he).2
        subst hfn
        refine ErasesDepsM.substl (fun t ht => ?_) (hbodies d (List.mem_of_getElem? hd))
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
    | natRec hl =>
      rw [hl] at hc
      cases hc
      cases hbody
      exact ih (hR.2 _ hl)
  | proj _ _ _ _ hget _ ihd ihr =>
    cases h with
    | proj _ _ hd =>
      obtain ⟨-, hargs⟩ := ErasesDepsM.mkApps_iff.1 (ihd hd)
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
      obtain ⟨hc, hvs⟩ := ErasesDepsM.mkApps_iff.1 (ih1 hf)
      refine ErasesDepsM.mkApps_iff.2 ⟨hc, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hvs x hx
      · rw [List.mem_singleton.1 hx]; exact ih2 ha
  | axFull _ hl hRc _ _ hg => exact hR.1 _ _ _ _ _ hl hRc hg

end EraseProof.Machine
