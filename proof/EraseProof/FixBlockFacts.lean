import EraseProof.FixBlockSubst
import EraseProof.Simulation.RecPreBase
import EraseProof.Relation.Levels
import EraseProof.Relation.Extend

/-!
# Blocks of functions under unfolding, and their pre-definitions

* `substFix_induct`: a property that is kept when the innermost fix variable is replaced is kept by the unfolding of a block.
* `FixBlockC.pre_noFVar`, `FixBlockC.const_t`, `FixBlockC.constAt_inst`: facts on the pre-definitions of a block.

Counterpart: MetaRocq's lemmas on `fix_subst` and `fix_context` (`MR P/PCUICTyping.v`).
-/

open Lean Erasure

namespace EraseProof

open EraseProof.SimRecPre

section
variable {ζ : Metalean.Sigs} {ℓ : Nat}

/-! ## Unfolding -/

/-- The last fix variable of the locals of a block may be dropped. -/
theorem drop_last (x : FVarId) (d : MLDecl ζ ℓ 0) : ∀ Δ : MLCtx ζ ℓ 0, MLCtx.Drop x (Δ ++ [(some x, d)]) Δ
  | [] => drop_single x d
  | (none, d') :: Δ => (drop_last x d Δ).cons d'
  | (some y, d') :: Δ => by
    obtain ⟨h1, h2, h3⟩ := drop_last x d Δ
    refine ⟨fun i t h => ?_, fun z t hz h => ?_, fun z t hz h => ?_⟩
    · simp only [List.cons_append, MLCtx.findB] at h ⊢
      exact h1 i t h
    · simp only [List.cons_append, MLCtx.findF] at h ⊢
      split at h
      · rename_i hy; rw [ite_eq_left hy]; exact h
      · rename_i hy; rw [ite_eq_right hy]; exact h2 z t hz h
    · simp only [List.cons_append, MLCtx.findFix] at h ⊢
      split at h
      · rename_i hy; rw [ite_eq_left hy]; exact h
      · rename_i hy; rw [ite_eq_right hy]; exact h3 z t hz h

/-- The locals of the first `k + 1` members of a block. -/
theorem fixCtx_take_succ {ms : List (FixMember ζ ℓ)} {k : Nat} {m : FixMember ζ ℓ} (h : ms[k]? = some m) :
    fixCtx (ms.take (k + 1)) = fixCtx (ms.take k) ++ [(some m.x, .vfix m.t)] := by
  simp [fixCtx, List.take_add_one, h]

theorem findFix_fixCtx_take {ms : List (FixMember ζ ℓ)} {k : Nat} {m : FixMember ζ ℓ} (hn : (ms.map (·.x)).Nodup)
    (h : ms[k]? = some m) : (fixCtx (ms.take (k + 1))).findFix m.x = some m.t := by
  refine findFix_fixCtx ?_ m ?_
  · rw [List.map_take]; exact hn.sublist (List.take_sublist _ _)
  · rw [List.take_add_one, h]; simp

/-- A property of the λ□ term under the locals of a block that is kept when the innermost fix variable is replaced is kept by the
replacement of all fix variables. -/
theorem substFix_induct {Q : MLCtx ζ ℓ 0 → LBTerm → Prop} {ms : List (FixMember ζ ℓ)} {F : Nat → LBTerm}
    (hstep : ∀ k m r, ms[k]? = some m → Q (fixCtx (ms.take (k + 1))) r →
      Q (fixCtx (ms.take k)) (csubst (F k) 0 (_root_.toBvar m.x 0 r))) :
    ∀ k ≤ ms.length, ∀ r, Q (fixCtx (ms.take k)) r →
      Q [] (substFix ((List.range k).reverse.map F) ((ms.take k).map (·.x)).reverse r)
  | 0, _, r, h => by simpa [fixCtx, substFix] using h
  | k + 1, hk, r, h => by
    have hm : ms[k]? = some ms[k] := List.getElem?_eq_getElem (by omega)
    have h1 := substFix_induct hstep k (by omega) _ (hstep k _ r hm h)
    have e1 : (List.range (k + 1)).reverse.map F = F k :: (List.range k).reverse.map F := by
      rw [List.range_succ, List.reverse_append]; rfl
    have e2 : ((ms.take (k + 1)).map (·.x)).reverse = ms[k].x :: ((ms.take k).map (·.x)).reverse := by
      rw [List.take_add_one, hm, List.map_append, List.reverse_append]; rfl
    rw [e1, e2]
    exact h1

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps lvls : List Name} {σ : EvalEnv} {us : List Level}
  {ms : List (FixMember ζ lps.length)}

/-- A pre-definition has no free variable. -/
theorem FixBlockC.pre_noFVar (h : FixBlockC E B lps σ lvls us ms) {m : FixMember ζ lps.length} (hm : m ∈ ms) (x : FVarId) :
    FVarsIn (· ≠ x) (Pure.instLevels lvls us m.pre) := by
  obtain ⟨p, hp⟩ := h.tr m hm
  exact AbsFV.FVarsIn_instLevels _ _ (AbsFV.FVarsIn.mono (fun _ h => by simp [MLCtx.findF] at h) hp.fvarsIn)

/-- A member that satisfies `FixMemberC` is a definition. -/
theorem FixBlockC.defn (h : FixBlockC E B lps σ lvls us ms) {m : FixMember ζ lps.length} (hm : m ∈ ms) (hok : FixMemberC σ m) :
    ∃ d : DefinitionVal, findDecl σ.decls m.name = some (.defnInfo d) ∧ σ.axiomatized (.defnInfo d) = false ∧
      σ.recPre? (.defnInfo d) = some m.pre ∧ d.levelParams = lvls := by
  obtain ⟨ci, h1, h2, h3⟩ := h.decl m hm
  obtain ⟨h4, h5⟩ := hok.1 ci h1
  cases ci <;> first
    | exact ⟨_, h1, h5, h2, h3⟩
    | cases h4

/-- The translation of a member is a constant that stands for the member only. -/
theorem FixBlockC.const_t {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (h : FixBlockC E B lps σ lvls us ms) {m : FixMember ζ lps.length} (hm : m ∈ ms) (hok : FixMemberC σ m) :
    ∃ (kind : Metalean.ConstKind) (nl : Nat) (η : Metalean.Head ζ (.const kind nl)) (ls : Fin nl → Metalean.Level lps.length),
      m.t = .const η ls ∧ ∀ {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n) (c : Name) (vs : List Level),
        TrM E B lps Γ Δ (.const c vs) (.const η ls) → c = m.name := by
  obtain ⟨d, h1, -⟩ := h.defn hm hok
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub h1)
  obtain ⟨ls, he, -⟩ := SrcDefeq.trM_const_inv' hB (h.trC m hm)
  exact ⟨_, _, η, ls, he, fun Γ Δ c vs h' => TrM.const_head henv hB h'⟩

/-- The levels of a block have distinct parameters, and there are as many as the parameters. -/
theorem FixBlockC.levels {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hE : Metalean.EnvWF E) (hsub : SubEnv σ.decls P)
    (h : FixBlockC E B lps σ lvls us ms) {m : FixMember ζ lps.length} (hm : m ∈ ms) (hok : FixMemberC σ m) :
    lvls.Nodup ∧ us.length = lvls.length := by
  obtain ⟨d, h1, -, -, rfl⟩ := h.defn hm hok
  exact ⟨henv.levelParams_nodup (findDecl_eq_some (SrcDefeq.findDecl_sub hsub h1)).1,
    RelLevels.TrM.lvlOK henv hE hsub (h.trC m hm) _ h1 (.inr (.inl ⟨_, rfl⟩))⟩

/-- The pre-definitions, at the levels of the block, mention the members at these levels only. -/
theorem FixBlockC.constAt_inst {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hE : Metalean.EnvWF E) (hsub : SubEnv σ.decls P)
    (h : FixBlockC E B lps σ lvls us ms) {m m' : FixMember ζ lps.length} (hm : m ∈ ms) (hok : FixMemberC σ m) (hm' : m' ∈ ms) :
    ConstAt m'.name us (Pure.instLevels lvls us m.pre) := by
  obtain ⟨h1, h2⟩ := h.levels henv hE hsub hm hok
  exact ConstAt_instLevels h1 h2 (h.at_ m hm m' hm')

/-- The pre-definitions, at the levels of the block, have translations. -/
theorem FixBlockC.tr_inst {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (h : FixBlockC E B lps σ lvls us ms) {m : FixMember ζ lps.length} (hm : m ∈ ms) (hok : FixMemberC σ m) :
    ∃ p, TrM E B lps .nil [] (Pure.instLevels lvls us m.pre) p := by
  obtain ⟨d, h1, -, -, rfl⟩ := h.defn hm hok
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub h1)
  obtain ⟨ls, -, hls⟩ := SrcDefeq.trM_const_inv' hB (h.trC m hm)
  obtain ⟨p, hp⟩ := h.tr m hm
  exact ⟨_, TrM.instLevels hls hp⟩

end

/-- A closed term keeps its translation under the locals of a block. -/
theorem trM_fixCtx {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {e : Lean.Expr}
    {t : Metalean.Expr ζ lps.length 0} (h : TrM E B lps .nil [] e t) (hf : ∀ x, FVarsIn (· ≠ x) e)
    (ms : List (FixMember ζ lps.length)) : TrM E B lps .nil (fixCtx ms) e t := by
  induction ms using List.reverseRecOn with
  | nil => exact h
  | append_singleton ms m ih =>
    have e1 : fixCtx (ms ++ [m]) = fixCtx ms ++ [(some m.x, .vfix m.t)] := by simp [fixCtx]
    rw [e1]
    refine TrM.dropF ih ⟨?_, ?_, ?_⟩ (hf m.x)
    all_goals generalize fixCtx ms = Δ
    · intro i t
      induction Δ generalizing i t with
      | nil => intro h; simp [MLCtx.findB] at h
      | cons p Δ ihΔ =>
        obtain ⟨_ | y, d⟩ := p
        · cases i with
          | zero => intro h; simpa [MLCtx.findB] using h
          | succ i => intro h; simp only [List.cons_append, MLCtx.findB] at h ⊢; exact ihΔ i t h
        · intro h; simp only [List.cons_append, MLCtx.findB] at h ⊢; exact ihΔ i t h
    · intro z t hz
      induction Δ with
      | nil => intro h; simp [MLCtx.findF] at h
      | cons p Δ ihΔ =>
        obtain ⟨_ | y, d⟩ := p
        · intro h; simp only [List.cons_append, MLCtx.findF] at h ⊢; exact ihΔ h
        · intro h
          simp only [List.cons_append, MLCtx.findF] at h ⊢
          split at h
          · rename_i hy; rw [ite_eq_left hy]; exact h
          · rename_i hy; rw [ite_eq_right hy]; exact ihΔ h
    · intro z t hz
      induction Δ with
      | nil => intro h; simp [MLCtx.findFix] at h
      | cons p Δ ihΔ =>
        obtain ⟨_ | y, d⟩ := p
        · intro h; simp only [List.cons_append, MLCtx.findFix] at h ⊢; exact ihΔ h
        · intro h
          simp only [List.cons_append, MLCtx.findFix] at h ⊢
          split at h
          · rename_i hy; rw [ite_eq_left hy]; exact h
          · rename_i hy; rw [ite_eq_right hy]; exact ihΔ h

end EraseProof
