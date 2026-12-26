import EraseProof.Partial.FixEval10
import EraseProof.Partial.Tail5

/-!
# The unfolding of the `constFix` fixpoint erases the pre-definition

The `constFix` rule of the erasure relation erases a δ-recursive constant `c` to `F = fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0`,
where `b` erases the pre-definition with the fix variable `x` for the recursive calls (a `vfix`
local). The unfolding of `F` (`cunfoldFix`, `cunfoldFix_constFix10`) is `b` with `F` for `x`, and
that is an erasure of the pre-definition in the empty context (`Erases.fixSubst`, MetaRocq's
`erases_subst0` for the unfolding of `tFix`): `constFix_unfold10`. So the simulation of the
pre-definition's run after a `deltaRec` step needs no fix-variable locals: it is the fundamental
lemma's motive at the closed erasure of the pre-definition. The proof is the first part of
`unfold_sim2` (`Tail5.lean`), stated on its own.

Counterpart: MetaRocq's `erases_subst0` (`MR E/ESubstitution.v:612`) at the unfolding of `tFix`.
-/

open Lean Erasure
open Metalean (Defeq EnvWF TypeEq WHRed)

namespace EraseProof.Partial

open SimRecPre TrApps

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name}

/-- **The unfolding of the `constFix` fixpoint is an erasure of the pre-definition** (in the
empty context, closed). -/
theorem constFix_unfold10 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {d : DefinitionVal} {us : List Level} {pre : Lean.Expr} {x : FVarId} {b : LBTerm}
    {t₁ : Metalean.Expr ζ lps.length 0}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    (hat : σ.isAtom c = false) (hax : σ.axiomatized (.defnInfo d) = false)
    (hrp : σ.recPre? (.defnInfo d) = some pre)
    (hca : ConstAt c (d.levelParams.map .param) pre)
    (hp : ∃ p : Metalean.Expr ζ d.levelParams.length 0, TrM E B d.levelParams .nil [] pre p)
    (ht₁ : TrM E B lps .nil [] (.const c us) t₁)
    (hbody : Erases E B lps σ .nil [(some x, .vfix t₁)] (Pure.instLevels d.levelParams us pre) b)
    (hcl : closedn 1 (toBvar x 0 b) = true) (hfv : ∀ y, hasFVar y (toBvar x 0 b) = false) :
    closedn 0 (.fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0) = true ∧
      Erases E B lps σ .nil [] (Pure.instLevels d.levelParams us pre)
        (csubst (.fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0) 0 (toBvar x 0 b)) := by
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub hc)
  obtain ⟨ls₁, rfl, hls⟩ := SrcDefeq.trM_const_inv' hB ht₁
  obtain ⟨p, hpT⟩ := hp
  have hmem := (findDecl_eq_some (SrcDefeq.findDecl_sub hsub hc)).1
  have hnd : d.levelParams.Nodup := henv.levelParams_nodup hmem
  have hlu : us.length = d.levelParams.length :=
    RelLevels.TrM.lvlOK henv hE hsub ht₁ _ hc (.inr (.inl ⟨_, rfl⟩))
  set F : LBTerm := .fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0 with hFdef
  have hcF : ∀ {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n),
      Erases E B lps σ Γ Δ (.const c us) F := fun _ _ =>
    .constFix hc rfl hco hat hax hrp hca ⟨p, hpT⟩ (.const hB hls) hbody hcl hfv
  have hfvpre : FVarsIn (fun _ => False) pre :=
    AbsFV.FVarsIn.mono (fun _ h => by simp [MLCtx.findF] at h) hpT.fvarsIn
  have he' : FVarsIn (· ≠ x) (Pure.instLevels d.levelParams us pre) :=
    AbsFV.FVarsIn_instLevels _ _ (AbsFV.FVarsIn.mono (fun _ h => h.elim) hfvpre)
  have htp : TrM E B lps .nil [(some x, .vfix (.const η ls₁))]
      (Pure.instLevels d.levelParams us pre) (p{ls₁}) := by
    have := TrM.instL hls hpT
    exact TrM.dropF (by simpa [MLCtx.instL] using this) (drop_nil x _) he'
  have hcl0 : closedn 0 b = true := by simpa using Erases.closed htp hbody
  have hFcl : closedn 0 F = true := by simp [hFdef, closedn, closednD, hcl]
  have hx : MLCtx.findFix ([(some x, .vfix (.const η ls₁))] : MLCtx ζ lps.length 0) x =
      some (.const η ls₁) := by
    simp [MLCtx.findFix, MLDecl.fixVal?, (fvarId_beq_iff x x).mpr rfl]
  exact ⟨hFcl, Erases.fixSubst hFcl (fun c ci h => (AbsFV.closed_types henv hsub c ci h).2)
    (fun Γ Δ c' us' h => TrM.const_head henv hB h) hcF hbody hx (drop_single x _)
    he' (ConstAt_instLevels hnd hlu hca) hcl0⟩

end

end EraseProof.Partial
