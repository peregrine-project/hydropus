import EraseProof.Partial.FundD10
import EraseProof.Partial.SimApp10
import EraseProof.Partial.FixUnfold10
import EraseProof.Partial.DeltaRec10
import EraseProof.Partial.DepsMono9

/-!
# The `deltaRec` case at a `constFix` head

The `deltaRec` run of a δ-recursive constant `c` applied to exactly its pre-definition's arity of
arguments, at an erasure whose head is the `constFix` rule (the λ□ fixpoint `F` of an erasure of the
pre-definition), at step bound `K + 1`, from the fundamental lemma at bound `K` (`hfund`):
`deltaRec_fix10`. The arguments' runs and the run of the pre-definition applied to their values
cost less than the whole run; the arguments are simulated by the fundamental lemma at their
erasures; the pre-definition by the fundamental lemma at the unfolding of `F`, which erases it
(`constFix_unfold10`); the application of the pre-definition to the values against the static
application to the static arguments by application compatibility (`simS10_mkApps`); the λ□ run of
the unfolding is one of `F` (`lbEval_mkApps_fix0_10`). The static application of the
pre-definition is typed like that of the constant (`PreSpineTyped10`, a named hypothesis: the
pre-definition and the constant have one type).

Counterpart: MetaRocq's `erases_correct`, case `eval_fix` (with `erases_subst0` at the unfolding);
CertiRocq's `preord_exp` at a fixpoint application, by induction on the step index.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv)

/-- **The static application of a pre-definition is typed like that of its constant** (at the
pre-definition's arity). An open step (named hypothesis). -/
def PreSpineTyped10 : Prop :=
  ∀ (c : Name) (us : List Level) (ci : ConstantInfo) (pre : Lean.Expr) (as₀ : List Lean.Expr)
    (t₀ T₀ : Metalean.Expr ζ lps.length 0), findDecl σ.decls c = some ci →
    σ.recPre? ci = some pre → as₀.length = lamArity pre →
    TrM E B lps .nil [] (mkAppN (.const c us) as₀.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∃ t', TrM E B lps .nil [] (mkAppN (Pure.instLevels ci.levelParams us pre) as₀.toArray) t' ∧
      E[.nil] ⊢ t' : T₀

end

/-- **Witness**: `PreSpineTyped10` holds in the evaluation environment without declarations. -/
theorem preSpineTyped10_empty {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (lps : List Name) : PreSpineTyped10 E B lps emptyEvalEnv7 := by
  intro c _ _ _ _ _ _ hc
  simp [findDecl, emptyEvalEnv7] at hc

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations}

/-- The relation between environments is downward closed in the step index. -/
theorem envRelC7_mono10 {k j : Nat} (hjk : j ≤ k) {γs γ : List Lean.Expr} {γb : List LBTerm}
    (h : EnvRelC7 E B lps Rule σ C L k γs γ γb) : EnvRelC7 E B lps Rule σ C L j γs γ γb := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun i x₀ x xb hx₀ hx hxb => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, x₀', X, a6, a7, a8⟩ := h3 i x₀ x xb hx₀ hx hxb
  exact ⟨a1, a2, a3, a4, a5, x₀', X, a6, a7, valRelC7_mono hjk a8⟩

/-- `ArgsS10` from its facts per index. -/
theorem argsS10_of10 {k : Nat} :
    ∀ (as₀ as : List Lean.Expr) (abs : List LBTerm), as₀.length = as.length →
      as.length = abs.length →
      (∀ (i : Nat) (a₀ a : Lean.Expr) (ab : LBTerm), as₀[i]? = some a₀ → as[i]? = some a →
        abs[i]? = some ab →
        SimS10 E B lps Rule σ C L k a₀ a ab ∧
          (∀ a', SrcEvalD Rule σ C a a' → StaticOfC8 Rule σ C a₀ a') ∧
          (∀ v, SrcEvalD Rule σ C a v → ClosedE6 v) ∧
          (∀ vb, LBEval defaultFlags L ab vb → closedn 0 vb = true)) →
      ArgsS10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) (C := C) (L := L) k
        as₀ as abs
  | [], [], [], _, _, _ => trivial
  | a₀ :: as₀, a :: as, ab :: abs, h1, h2, h =>
    ⟨h 0 a₀ a ab rfl rfl rfl, argsS10_of10 as₀ as abs (by simpa using h1) (by simpa using h2)
      fun i a₀ a ab h₁ h₂ h₃ => h (i + 1) a₀ a ab h₁ h₂ h₃⟩
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _, [], _ :: _, _, h2, _ => by simp at h2
  | _, _ :: _, [], _, h2, _ => by simp at h2

/-- A term with leading λs has a λ head after level instantiation. -/
theorem instLevels_getAppFn_lam10 {ps : List Name} {us : List Level} {pre : Lean.Expr}
    (hpos : 0 < lamArity pre) : ∀ c us', (Pure.instLevels ps us pre).getAppFn ≠ .const c us' := by
  intro c us' h
  cases pre <;> simp_all [lamArity, Pure.instLevels, Lean.Expr.getAppFn]


/-- **The `deltaRec` case at a `constFix` head**: the run of the δ-recursive constant
applied to its arguments `xs` at exactly the pre-definition's arity, at bound `k ≤ K + 1`, is
simulated by the λ□ fixpoint applied to the arguments' erasures, from the fundamental lemma at
bound `K` (`hfund`) and `PreSpineTyped10`. Counterpart: MetaRocq's `erases_correct`, case
`eval_fix`; CertiRocq's `preord_exp` at a fixpoint application. -/
theorem deltaRec_fix10 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hval : ∀ x₀ x w, SrcEvalD Rule σ (SrcConv E B lps) x₀ x →
      SrcEvalD Rule σ (SrcConv E B lps) x w → w = x)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    (hL : LenvClosed L) (hpreT : PreSpineTyped10 E B lps σ) {K : Nat}
    (hfund : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {e : Lean.Expr} {tb : LBTerm}, Erases E B lps σ Γ Δ e tb →
      FundC8S E B lps Rule σ (SrcConv E B lps) L K Γ Δ e tb)
    {c' : Name} {d : DefinitionVal} {us : List Level} {pre : Lean.Expr} {x : FVarId} {b : LBTerm}
    {t₁ : Metalean.Expr ζ lps.length 0}
    (hc : findDecl σ.decls c' = some (.defnInfo d)) (hco : σ.casesOn? c' = none)
    (hat : σ.isAtom c' = false) (hax : σ.axiomatized (.defnInfo d) = false)
    (hrp : σ.recPre? (.defnInfo d) = some pre) (hpos : 0 < lamArity pre)
    (hca : ConstAt c' (d.levelParams.map .param) pre)
    (hp : ∃ p : Metalean.Expr ζ d.levelParams.length 0, TrM E B d.levelParams .nil [] pre p)
    (ht₁ : TrM E B lps .nil [] (.const c' us) t₁)
    (hbody : Erases E B lps σ .nil [(some x, .vfix t₁)] (Pure.instLevels d.levelParams us pre) b)
    (hclb : closedn 1 (toBvar x 0 b) = true) (hfv : ∀ y, hasFVar y (toBvar x 0 b) = false)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {xs : List Lean.Expr} {xbs : List LBTerm}
    (hxs : List.Forall₂ (Erases E B lps σ Γ Δ) xs xbs)
    (hcl : closedn Δ.length (mkApps (.fix [⟨fixDefName c', toBvar x 0 b, 0⟩] 0) xbs) = true)
    (hd : ErasesDeps E B σ L (mkApps (.fix [⟨fixDefName c', toBvar x 0 b, 0⟩] 0) xbs))
    (hΓ : E[Γ] ⊢ ok) {k : Nat} (hk : k ≤ K + 1) {γs γ : List Lean.Expr} {γb : List LBTerm}
    (hT : EnvTypedD6 E B lps Γ Δ γs) (hR : EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb)
    {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (mkAppN (.const c' us) (xs.map (instL γs)).toArray) t₀)
    (hty : E[.nil] ⊢ t₀ : T₀)
    {vs : List Lean.Expr} {cs1 : Nat → Nat} {c2 : Nat} {v : Lean.Expr}
    (hlen : xs.length = lamArity pre) (hlv : xs.length = vs.length)
    (hargs : ∀ (i : Nat) xa w, xs[i]? = some xa → vs[i]? = some w →
      SrcEvalDC Rule σ (SrcConv E B lps) (cs1 i) (instL γ xa) w)
    (hrun : SrcEvalDC Rule σ (SrcConv E B lps) c2
      (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) v)
    (hck : sumBelow cs1 xs.length + c2 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L
        (mkApps (.fix [⟨fixDefName c', toBvar x 0 b, 0⟩] 0) (xbs.map (substl γb))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - (sumBelow cs1 xs.length + c2 + 1)) T₀ v
        vb := by
  obtain ⟨hFcl, hU⟩ := constFix_unfold10 henv hE hsub hc hco hat hax hrp hca hp ht₁ hbody hclb hfv
  have hlxb := hxs.length_eq
  have hcl' := AbsFV.closedn_mkApps.1 hcl
  have hd' := erasesDeps_mkApps8 hd
  have hdF := hd'.1
  have hUd : ErasesDeps E B σ L
      (csubst (.fix [⟨fixDefName c', toBvar x 0 b, 0⟩] 0) 0 (toBvar x 0 b)) := by
    cases hdF with
    | fix hdefs => exact erasesDeps_csubst8 hd'.1 (hdefs _ (List.mem_singleton_self _)) 0
  have hUcl : closedn 0 (csubst (.fix [⟨fixDefName c', toBvar x 0 b, 0⟩] 0) 0 (toBvar x 0 b)) =
      true := TargetLift.closedn_csubst hFcl (toBvar x 0 b) 0 0 hclb le_rfl
  obtain ⟨hl1, hl2, hRe⟩ := hR
  have hγΔ : γb.length = Δ.length := by have := hT.1; omega
  -- the pre-definition, by the fundamental lemma at its closed erasure
  have hpreS : SimS10 E B lps Rule σ (SrcConv E B lps) L (k - 1 - sumBelow cs1 xs.length)
      (Pure.instLevels d.levelParams us pre) (Pure.instLevels d.levelParams us pre)
      (csubst (.fix [⟨fixDefName c', toBvar x 0 b, 0⟩] 0) 0 (toBvar x 0 b)) := by
    intro t T htt hTT w cw hcw hw
    have hT0 : EnvTypedD6 E B lps .nil ([] : MLCtx ζ lps.length 0) [] :=
      ⟨rfl, nofun, fun v => v.elim0, fun v => v.elim0, nofun⟩
    exact hfund hU hUcl hUd SrcDefeq.nil_ok _ (by omega) [] [] [] hT0 ⟨rfl, rfl, nofun⟩ t T htt hTT
      w cw hcw hw
  -- the arguments, by the fundamental lemma at their erasures
  have hLB : LBnd 0 (mkAppN (.const c' us) (xs.map (instL γs)).toArray) := by
    have := trM_lbnd ht
    simpa using this
  have hγc : ∀ y ∈ γ, LBnd 0 y := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact closed_lbnd (hRe j y₀ _ yb hy₀ (List.getElem?_eq_getElem hj) hyb).2.2.1
  have hγb : ∀ y ∈ γb, closedn 0 y = true := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y₀ y₁ _ hy₀ hy₁ (List.getElem?_eq_getElem hj)).2.2.2.1
  have hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOfC8 Rule σ (SrcConv E B lps) x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x := by
    intro i x₀ x hx₀ hx
    have hi := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨(hRe i x₀ x xb hx₀ hx hxb).1, (hRe i x₀ x xb hx₀ hx hxb).2.1,
      (hRe i x₀ x xb hx₀ hx hxb).2.2.1⟩
  have hArgs : ArgsS10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ)
      (C := SrcConv E B lps) (L := L) (k - 1 - sumBelow cs1 xs.length) (xs.map (instL γs)) vs
      (xbs.map (substl γb)) := by
    refine argsS10_of10 _ _ _ (by simp [hlv]) (by simp [← hlxb, hlv]) ?_
    intro i a₀ a ab ha₀ ha hab
    rw [List.getElem?_map] at ha₀ hab
    obtain ⟨xa, hxa, rfl⟩ := Option.map_eq_some_iff.1 ha₀
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.1 hab
    have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hxa).1
    have hrun_i := hargs i xa a hxa ha
    have hci := le_sumBelow (f := cs1) hi
    have hexa : Erases E B lps σ Γ Δ xa xb := by
      have h := List.forall₂_iff_get.1 hxs
      obtain ⟨hl, hall⟩ := h
      have h1 : xs[i] = xa := by simpa using (List.getElem?_eq_some_iff.mp hxa).2
      have h2 : xbs[i]? = some xb := hxb
      have h2' : xbs[i]'(by omega) = xb := by simpa using (List.getElem?_eq_some_iff.mp h2).2
      have := hall i (by omega) (by omega)
      simpa [h1, h2'] using this
    have hxbcl : closedn Δ.length xb = true := hcl'.2 xb (List.mem_of_getElem? hxb)
    have hxbd : ErasesDeps E B σ L xb := hd'.2 xb (List.mem_of_getElem? hxb)
    have hF := hfund hexa hxbcl hxbd hΓ
    have hxaL : LBnd 0 (instL γ xa) := by
      have h0 : LBnd 0 (instL γs xa) :=
        ((lbnd_mkAppN _ _).1 hLB).2 _ (List.mem_map.2 ⟨xa, List.mem_of_getElem? hxa, rfl⟩)
      have h1' := lbnd_of_instL γs xa h0
      rw [hl1] at h1'
      exact lbnd_instL γ xa hγc h1'
    have hacl : ClosedE6 a := lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hrun_i.toD hxaL)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t T htt hTT w cw hcw hw
      have hwa : w = a := hval _ _ _ hrun_i.toD hw.toD
      subst hwa
      obtain ⟨vb, hvb, hrel⟩ := hF (k - 1) (by omega) γs γ γb hT
        (envRelC7_mono10 (by omega) ⟨hl1, hl2, hRe⟩) t T htt hTT w (cs1 i) (by omega) hrun_i
      exact ⟨vb, hvb, valRelC7_mono (by omega) hrel⟩
    · intro a' ha'
      have : a' = a := hval _ _ _ hrun_i.toD ha'
      subst this
      exact StaticOfC8.mk' (e := xa) hrun_i.toD hl1 hlink
    · intro w hw
      have : w = a := hval _ _ _ hrun_i.toD hw
      subst this
      exact hacl
    · intro vb hev
      exact LBEval.closed0 hL hev (closedn_substl γb xb hγb (by rw [hγΔ]; exact hxbcl))
  -- the static application of the pre-definition
  obtain ⟨t', ht', hty'⟩ := hpreT c' us (.defnInfo d) pre (xs.map (instL γs)) t₀ T₀ hc hrp
    (by simpa using hlen) ht hty
  obtain ⟨wb, hwb, hrel⟩ := simS10_mkApps hE hhc (xs.map (instL γs)) vs (xbs.map (substl γb))
    (instLevels_getAppFn_lam10 hpos) (instLevels_getAppFn_lam10 hpos) hpreS hArgs t' T₀ ht' hty'
    v c2 (by omega) hrun
  -- the λ□ run of the fixpoint
  obtain ⟨xb₁, rest, hxbs⟩ : ∃ xb₁ rest, xbs = xb₁ :: rest := by
    cases xbs with
    | nil =>
      have h0 : xs.length = 0 := by simpa using hlxb
      omega
    | cons xb₁ rest => exact ⟨xb₁, rest, rfl⟩
  subst hxbs
  refine ⟨wb, ?_, ?_⟩
  · exact lbEval_mkApps_fix0_10 (cunfoldFix_constFix10 _ _) _ hwb
  · have hidx : k - 1 - sumBelow cs1 xs.length - c2 = k - (sumBelow cs1 xs.length + c2 + 1) := by
      omega
    rw [← hidx]
    exact hrel

end

end EraseProof.Partial
