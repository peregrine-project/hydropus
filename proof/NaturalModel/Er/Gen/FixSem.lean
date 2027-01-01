import NaturalModel.Er.Gen.Steps

/-!
# From full calls to the `Π`-type

`piRelL_of_full`: a value that halts on fewer than `k` values and computes the predicate on every
realised valuation of a telescope of length `k` realises the `Π` over the telescope. A fixpoint is
such a value (`ev_fixDefs_part`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK (RelTeleL PiRelL relTeleL_snoc relTeleL_closed)
open NaturalModel.Struct3.SK.GP (lams)
open NaturalModel.LBEvalFuel (substlAt)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)}

/-- **From full calls to the `Π` over the telescope.** -/
theorem piRelL_of_full {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {t : LBTerm} (ht : Val ρ t)
    {k : Nat} (Δ : Ctx ζ 0 n (n + k)) : ∀ {P : (Fin k → M.Obj) → LBTerm → Prop},
      (∀ j < k, ∀ ws : Fin j → LBTerm, (∀ a, Val ρ (ws a)) →
        ∃ r, Ev ρ (mkApps t (List.ofFn ws)) r ∧ Val ρ r) →
      (∀ tv ws, RelTeleL E M H ν0 ρ S Γ γ k Δ tv ws → CompR ρ (P tv) (mkApps t (List.ofFn ws))) →
      PiRelL E M H ν0 ρ S Γ γ k Δ P t := by
  induction Δ using Tele.addInduction with
  | nil =>
    intro P _ h
    exact .nil ((h Fin.elim0 Fin.elim0 (.nil _ _)).2 t (by simpa [mkApps] using ht.1.1)).2
  | snoc k Δ A ih =>
    intro P hh h
    refine .snoc (ih (fun j hj => hh j (by omega)) fun tv ws hR => ?_)
    obtain ⟨r, hr, hvr⟩ := hh k (by omega) ws (relTeleL_closed hR)
    refine ⟨⟨r, hr⟩, fun r' hr' => ?_⟩
    obtain rfl := Ev.det hr hr'
    refine ⟨hvr, hvr, fun x wx hvx hrx => ?_⟩
    have C := h _ _ (relTeleL_snoc hR hvx hrx)
    rw [ofFn_snoc', mkApps_concat] at C
    refine compR_fwd (fun q hq => ?_) C
    obtain ⟨wf, wa, h1, h2, h3⟩ := Ev.appSplit.1 hq
    obtain rfl := Ev.det hr h1
    exact Ev.appSplit.2 ⟨r, wa, hvr.1.1, h2, h3⟩

/-- **A fixpoint on fewer arguments than it has `λ`s** has a closed final value. -/
theorem ev_fix_part (hfl : ρ.fl = defaultFlags) {Ns : Nat} {k ra : Fin Ns → Nat}
    {tb : Fin Ns → LBTerm} (hcl : ∀ j, closedn (Ns + k j) (tb j) = true) (i : Fin Ns) {l : Nat}
    (hl : l < k i) {ws : Fin l → LBTerm} (hws : ∀ a, Val ρ (ws a)) :
    ∃ r, Ev ρ (mkApps (.fix (fixDefs k ra tb) i.val) (List.ofFn ws)) r ∧ Val ρ r := by
  have hfc : ∀ j : Fin Ns, closedn 0 (.fix (fixDefs k ra tb) j.val) = true := fun j => by
    simp only [closedn]
    refine closednD_iff.2 fun d hd => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    simp only [closedn_lams', fixDefs, List.length_ofFn, Nat.zero_add]
    exact hcl j
  have hvs : ∀ x ∈ List.ofFn ws, Val ρ x := fun x hx => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx; exact hws a
  have hcu : cunfoldFix (fixDefs k ra tb) i.val =
      some (ra i, substl (fixSubst (fixDefs k ra tb)) (lams (k i) (tb i))) := by
    simp [cunfoldFix, fixDefs]
  rcases Nat.lt_or_ge (ra i) l with hr | hr
  · -- the fixpoint unfolds; the body is still a `λ`
    obtain ⟨d, hd⟩ : ∃ d, k i = l + (d + 1) := ⟨k i - l - 1, by omega⟩
    have hF : ∀ t ∈ rl fun j : Fin Ns => LBTerm.fix (fixDefs k ra tb) j.val, closedn 0 t = true :=
      fun t ht => by obtain ⟨j, rfl⟩ := mem_rl.1 ht; exact hfc j
    have hW : ∀ t ∈ rl ws, closedn 0 t = true := rl_closed hws
    have e1 : ∀ b, lams (l + (d + 1)) b = lams l (lams (d + 1) b) := by
      intro b
      clear hd hcu hvs hws hr hl hW
      induction l with
      | zero => rw [Nat.zero_add]; rfl
      | succ l ih =>
        rw [Nat.succ_add]
        exact congrArg (LBTerm.lambda .anon) (ih (ws := fun a => ws a.castSucc))
    let b' := substlAt (l + (d + 1)) (rl fun j : Fin Ns => LBTerm.fix (fixDefs k ra tb) j.val) (tb i)
    have e2 : substl (fixSubst (fixDefs k ra tb)) (lams (k i) (tb i)) = lams l (lams (d + 1) b') := by
      rw [fixSubst_fixDefs, LBEvalFuel.substl_eq_substlAt, substlAt_lams, Nat.zero_add, hd, e1]
    have hcb : closedn 0 (lams l (lams (d + 1) b')) = true := by
      rw [← e2]
      refine TargetLift.closedn_substl _ _ 0 (by rw [fixSubst_fixDefs]; exact hF) ?_
      rw [fixSubst_fixDefs, length_rl, closedn_lams', Nat.zero_add]
      exact hcl i
    rw [closedn_lams', Nat.zero_add] at hcb
    have hcr : closedn 0 (substl (rl ws) (lams (d + 1) b')) = true :=
      TargetLift.closedn_substl _ _ 0 hW (by rw [length_rl, Nat.zero_add]; exact hcb)
    have hlam : ∃ q, substl (rl ws) (lams (d + 1) b') = .lambda .anon q :=
      ⟨_, NaturalModel.SetModel.Real.substl_lambda _ _ _⟩
    obtain ⟨q, hq⟩ := hlam
    have hvq : Val ρ (.lambda .anon q) :=
      ⟨NaturalModel.SetModel.Real.final_lambda ρ _ _, hq ▸ hcr⟩
    refine ⟨_, ?_, hvq⟩
    refine ev_fix_call hfl hcu hvs (by simpa using hr) ?_
    rw [e2]
    have := (ev_mkApps_lams (ρ := ρ) (List.ofFn ws) (lams (d + 1) b') hvs (.lambda .anon q)).2
    rw [List.length_ofFn] at this
    refine this ?_
    show Ev ρ (substl (rl ws) (lams (d + 1) b')) _
    rw [hq]
    exact hvq.1.1
  · have h1 := ev_fix_stuck hfl hcu (List.ofFn ws) hvs (by simpa using hr)
    exact ⟨_, h1, ⟨h1, fun w hw => Ev.det hw h1⟩,
      closedn_mkApps.2 ⟨hfc i, fun a ha => (hvs a ha).2⟩⟩

/-- The variables of a realised telescope are typed and realised. -/
theorem relTeleL_var (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {k : Nat}
    {Δ : Ctx ζ 0 n (n + k)} {tv : Fin k → M.Obj} {ws : Fin k → LBTerm}
    (hR : RelTeleL E M H ν0 ρ S Γ γ k Δ tv ws) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (a : Fin k) :
    ∃ T, (E[Γ ++ Δ] ⊢ .var (Fin.natAdd n a) : T) ∧
      S.RelO (M.decode (den E M H ν0 (Γ ++ Δ) T (Fin.append γ tv))) (tv a) (ws a) := by
  induction hR with
  | nil => exact a.elim0
  | @snoc k Δ A tv ws hR hv hr ih =>
    rw [Tele.append_snoc] at hΓΔ
    obtain ⟨hΓΔ', hA⟩ : E[Γ ++ Δ] ⊢ ok ∧ E[Γ ++ Δ] ⊢ A typ := by
      cases hΓΔ with
      | snoc h1 h2 => exact ⟨h1, h2⟩
    obtain ⟨u, hu⟩ := hA
    rw [fin_append_init_snoc]
    cases a using Fin.lastCases with
    | last =>
      have hvar := hΓΔ.var (Fin.last (n + k))
      rw [Ctx.get_last] at hvar
      refine ⟨A.wk, hvar, ?_⟩
      rw [Tele.append_snoc, (substFacts hE).wk hΓΔ' ⟨u, hu⟩ hu]
      exact hr
    | cast a =>
      obtain ⟨T, hT, hx⟩ := ih hΓΔ' a
      obtain ⟨l, hTl⟩ := hT.regular
      have hv' : E[(Γ ++ Δ).snoc A] ⊢ .var (Fin.natAdd n a.castSucc) : T.wk := by
        simpa [Expr.wk] using hT.wk A
      refine ⟨T.wk, hv', ?_⟩
      rw [Tele.append_snoc, (substFacts hE).wk hΓΔ' ⟨u, hu⟩ hTl]
      exact hx

end NaturalModel.E4.Gen
