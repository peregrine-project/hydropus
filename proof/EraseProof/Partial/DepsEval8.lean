import EraseProof.Partial.FundC8

/-!
# λ□ evaluation keeps the dependencies (MetaRocq's `erases_deps_eval`)

`erasesDeps_eval8`: a λ□ run in an environment `L` of a term whose constants are erased in `L`
(the erasure relation on the dependencies) ends in a value whose constants are erased in `L`. With it the dependencies of the
λ□ values computed at run time (the arguments of an implementation, `ImplEnvC.argsDeps`) follow
from those of the program; `argsDeps` as stated, for every erasure of every typed term of the
closure, is false for the eraser's environment. Helpers: `erasesDeps_csubst8`,
`erasesDeps_substl8`, `erasesDeps_mkApps_intro8`.

Counterpart: MetaRocq's `erases_deps_eval` (`MR E/ErasureCorrectness.v`), with
`erases_deps_subst`, `erases_deps_mkApps`.
-/

open Lean Erasure

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {L : GlobalDeclarations}

theorem csubstL_eq_map8 (t : LBTerm) (k : Nat) :
    ∀ (args : List LBTerm), csubstL t k args = args.map (csubst t k)
  | [] => by simp [csubstL]
  | a :: as => by simp [csubstL, csubstL_eq_map8 t k as]

theorem csubstB_eq_map8 (t : LBTerm) (k : Nat) :
    ∀ (brs : List (List BinderName × LBTerm)),
      csubstB t k brs = brs.map fun br => (br.1, csubst t (k + br.1.length) br.2)
  | [] => by simp [csubstB]
  | (ns, b) :: bs => by simp [csubstB, csubstB_eq_map8 t k bs]

theorem csubstD_eq_map8 (t : LBTerm) (k : Nat) :
    ∀ (defs : List (@FixDef LBTerm)),
      csubstD t k defs = defs.map fun d => ⟨d.name, csubst t k d.body, d.principalArgIdx⟩
  | [] => by simp [csubstD]
  | ⟨nm, b, r⟩ :: ds => by simp [csubstD, csubstD_eq_map8 t k ds]

/-- **Substitution keeps the dependencies** (`erases_deps_subst`). -/
theorem erasesDeps_csubst8 {t : LBTerm} (ht : ErasesDeps E B σ L t) {b : LBTerm}
    (hb : ErasesDeps E B σ L b) : ∀ k, ErasesDeps E B σ L (csubst t k b) := by
  induction hb with
  | box => intro k; exact .box
  | bvar =>
    intro k
    rename_i n
    simp only [csubst]
    split
    · exact ht
    · split <;> exact .bvar
  | fvar => intro k; exact .fvar
  | lambda _ ih => intro k; exact .lambda (ih (k + 1))
  | letIn _ _ ih1 ih2 => intro k; exact .letIn (ih1 k) (ih2 (k + 1))
  | app _ _ ih1 ih2 => intro k; exact .app (ih1 k) (ih2 k)
  | const hfd hl hd hbody => intro k; exact .const hfd hl hd hbody
  | construct hid hind _ ih =>
    intro k
    simp only [csubst, csubstL_eq_map8]
    refine .construct hid hind fun a ha => ?_
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    exact ih a' ha' k
  | case hid hind _ _ ihd ihb =>
    intro k
    simp only [csubst, csubstB_eq_map8]
    refine .case hid hind (ihd k) fun br hbr => ?_
    obtain ⟨br', hbr', rfl⟩ := List.mem_map.1 hbr
    exact ihb br' hbr' _
  | proj hid hind _ ih => intro k; exact .proj hid hind (ih k)
  | fix _ ih =>
    intro k
    simp only [csubst, csubstD_eq_map8]
    refine .fix fun d hd => ?_
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact ih d' hd' _

/-- **Simultaneous substitution keeps the dependencies.** -/
theorem erasesDeps_substl8 : ∀ {ts : List LBTerm} {b : LBTerm},
    (∀ t ∈ ts, ErasesDeps E B σ L t) → ErasesDeps E B σ L b →
      ErasesDeps E B σ L (substl ts b)
  | [], _, _, hb => hb
  | t :: ts, b, hts, hb => by
    show ErasesDeps E B σ L (substl ts (csubst t 0 b))
    exact erasesDeps_substl8 (fun x hx => hts x (List.mem_cons_of_mem _ hx))
      (erasesDeps_csubst8 (hts t (List.mem_cons_self ..)) hb 0)

/-- **An application spine of terms with dependencies has dependencies.** -/
theorem erasesDeps_mkApps_intro8 : ∀ {args : List LBTerm} {f : LBTerm},
    ErasesDeps E B σ L f → (∀ a ∈ args, ErasesDeps E B σ L a) →
      ErasesDeps E B σ L (mkApps f args)
  | [], _, hf, _ => hf
  | a :: as, f, hf, has => by
    show ErasesDeps E B σ L (mkApps (.app f a) as)
    exact erasesDeps_mkApps_intro8 (.app hf (has a (List.mem_cons_self ..)))
      (fun x hx => has x (List.mem_cons_of_mem _ hx))

/-- The unfolding of a fixpoint with dependencies has dependencies. -/
theorem erasesDeps_cunfoldFix8 {defs : List (@FixDef LBTerm)} {i n : Nat} {fn : LBTerm}
    (hd : ∀ d ∈ defs, ErasesDeps E B σ L d.body) (h : cunfoldFix defs i = some (n, fn)) :
    ErasesDeps E B σ L fn := by
  unfold cunfoldFix at h
  obtain ⟨d, hdi, hfn⟩ := Option.map_eq_some_iff.1 h
  cases hfn
  refine erasesDeps_substl8 (fun x hx => ?_) (hd d (List.mem_of_getElem? hdi))
  simp only [fixSubst, List.mem_map, List.mem_reverse, List.mem_range] at hx
  obtain ⟨j, -, rfl⟩ := hx
  exact .fix hd

/-- **λ□ evaluation keeps the dependencies** (MetaRocq's `erases_deps_eval`). -/
theorem erasesDeps_eval8 {fl : WcbvFlags} {t v : LBTerm} (hev : LBEval fl L t v) :
    ErasesDeps E B σ L t → ErasesDeps E B σ L v := by
  induction hev using LBEval.ind with
  | box _ _ _ _ => intro _; exact .box
  | beta _ _ _ ihf iha ihb =>
    intro h
    cases h with
    | app hf ha =>
      have hl := ihf hf
      cases hl with
      | lambda hb => exact ihb (erasesDeps_csubst8 (iha ha) hb 0)
  | zeta _ _ ih1 ih2 =>
    intro h
    cases h with
    | letIn h1 h2 => exact ih2 (erasesDeps_csubst8 (ih1 h1) h2 0)
  | iota _ _ _ h₄ _ _ _ ihd ihr =>
    intro h
    cases h with
    | case _ _ hd hbrs =>
      have hargs := (erasesDeps_mkApps8 (ihd hd)).2
      refine ihr (erasesDeps_substl8 (fun x hx => ?_) (hbrs _ (List.mem_of_getElem? h₄)))
      exact hargs x (List.mem_of_mem_drop (List.mem_reverse.1 hx))
  | iotaBlock _ _ _ h₄ _ _ _ ihd ihr =>
    intro h
    cases h with
    | case _ _ hd hbrs =>
      have hc := ihd hd
      cases hc with
      | construct _ _ hargs =>
        refine ihr (erasesDeps_substl8 (fun x hx => ?_) (hbrs _ (List.mem_of_getElem? h₄)))
        exact hargs x (List.mem_of_mem_drop (List.mem_reverse.1 hx))
  | iotaSing _ _ _ h₄ _ _ ihr =>
    intro h
    cases h with
    | case _ _ _ hbrs =>
      subst h₄
      refine ihr (erasesDeps_substl8 (fun x hx => ?_) (hbrs _ (List.mem_singleton_self _)))
      obtain ⟨-, rfl⟩ := List.mem_replicate.1 hx
      exact .box
  | fix _ _ _ h₄ _ ihf iha ihr =>
    intro h
    cases h with
    | app hf ha =>
      have hv := (erasesDeps_mkApps8 (ihf hf))
      cases hv.1 with
      | fix hd =>
        exact ihr (.app (erasesDeps_mkApps_intro8 (erasesDeps_cunfoldFix8 hd h₄) hv.2) (iha ha))
  | fixValue _ _ _ _ _ ihf iha =>
    intro h
    cases h with
    | app hf ha => exact .app (ihf hf) (iha ha)
  | fix' _ _ h₃ _ _ ihf iha ihr =>
    intro h
    cases h with
    | app hf ha =>
      have hv := ihf hf
      cases hv with
      | fix hd => exact ihr (.app (erasesDeps_cunfoldFix8 hd h₃) (iha ha))
  | delta hl hb _ ih =>
    intro h
    cases h with
    | const _ hl' _ hbody =>
      rw [hl] at hl'
      cases hl'
      exact ih (hbody _ hb)
  | proj _ _ _ _ h₅ _ ihd ihr =>
    intro h
    cases h with
    | proj _ _ hd =>
      exact ihr ((erasesDeps_mkApps8 (ihd hd)).2 _ (List.mem_of_getElem? h₅))
  | projBlock _ _ _ _ h₅ _ ihd ihr =>
    intro h
    cases h with
    | proj _ _ hd =>
      have hc := ihd hd
      cases hc with
      | construct _ _ hargs => exact ihr (hargs _ (List.mem_of_getElem? h₅))
  | projProp _ _ _ _ => intro _; exact .box
  | construct _ _ _ _ _ ihf iha =>
    intro h
    cases h with
    | app hf ha => exact .app (ihf hf) (iha ha)
  | constructBlock _ _ _ _ ih =>
    intro h
    cases h with
    | construct hid hind hargs =>
      refine .construct hid hind fun a' ha' => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
      have hlen := ih.length_eq
      obtain ⟨hev, hm⟩ := (List.forall₂_iff_get.1 ih).2 i (by omega) hi
      exact hm (hargs _ (List.getElem_mem _))
  | appCong _ _ _ ihf iha =>
    intro h
    cases h with
    | app hf ha => exact .app (ihf hf) (iha ha)
  | prim => intro h; cases h
  | atom _ => exact id

end

end EraseProof.Partial
