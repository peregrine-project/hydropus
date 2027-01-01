import EraseProof.Simulation.Ind
import EraseProof.Simulation.RecEval
import EraseProof.Relation.FixSubst
import EraseProof.Oracle.Whnf

/-!
# Constants of a compiled pre-definition

Only the constant bound to a Metalean constant translates to that constant node (`SimRecPre.TrM.const_head`). When the occurrences
of a constant are at distinct level parameters, instantiating these parameters puts them at the given levels
(`SimRecPre.ConstAt_instLevels`). Used for the blocks of functions (`FixBlockFacts.lean`) and the `deltaRec` case of the simulation
(`RecPre.lean`).
-/

open Lean Erasure
open Metalean (Defeq EnvWF TypeEq WHRed)

namespace EraseProof

namespace SimRecPre

variable {ζ : Metalean.Sigs}

/-! ## Translations to a constant node -/

/-- `e` is no Metalean constant node. -/
def NotConst {ℓ n : Nat} (e : Metalean.Expr ζ ℓ n) : Prop :=
  ∀ (kind : Metalean.ConstKind) (nl : Nat) (η : Metalean.Head ζ (.const kind nl))
    (ls : Fin nl → Metalean.Level ℓ), e ≠ .const η ls

/-- A λ is no constant node. -/
theorem notConst_lam {ℓ n : Nat} (A : Metalean.Expr ζ ℓ n) (b : Metalean.Expr ζ ℓ (n + 1)) :
    NotConst (.lam A b) := fun _ _ _ _ h => by cases h

/-- λs over a body that is no constant node are no constant node. -/
theorem notConst_ctxLam {ℓ : Nat} : ∀ {a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b)
    (body : Metalean.Expr ζ ℓ b), NotConst body → NotConst (Θ.lam body)
  | _, _, .nil, _, h => h
  | _, _, .snoc Θ A, body, _ => notConst_ctxLam Θ (.lam A body) (notConst_lam A body)

/-- At least one λ is no constant node. -/
theorem notConst_ctxLam_pos {ℓ : Nat} : ∀ {a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b)
    (body : Metalean.Expr ζ ℓ b), a < b → NotConst (Θ.lam body)
  | _, _, .nil, _, h => absurd h (Nat.lt_irrefl _)
  | _, _, .snoc Θ A, body, _ => notConst_ctxLam Θ (.lam A body) (notConst_lam A body)

/-- Weakening keeps a term that is no constant node so. -/
theorem notConst_wk {ℓ n : Nat} {e : Metalean.Expr ζ ℓ n} (h : NotConst e) : NotConst e.wk := by
  intro kind nl η ls he
  cases e <;> simp [Metalean.Expr.wk, Metalean.Expr.wkFrom, Metalean.Expr.rename] at he
  exact h _ _ _ _ rfl

/-- Weakening a closed term keeps it no constant node. -/
theorem notConst_wkClosed {ℓ : Nat} {e : Metalean.Expr ζ ℓ 0} (h : NotConst e) :
    ∀ {n : Nat}, NotConst (e.wkClosed (n := n))
  | 0 => h
  | n + 1 => notConst_wk (notConst_wkClosed h (n := n))

/-- An application spine of a head that is no constant node is no constant node. -/
theorem notConst_appList {ℓ n : Nat} : ∀ {X : Metalean.Expr ζ ℓ n}
    (rest : List (Metalean.Expr ζ ℓ n)), NotConst X → NotConst (X.appList rest)
  | _, [], h => h
  | _, _ :: rest, _ => by
    rw [Metalean.Expr.appList_cons]
    exact notConst_appList rest fun _ _ _ _ h => by cases h

variable {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- The η-term of a quotient constant (`quotTerm`, `ML Frontend/Translate.lean:197`) is a λ. -/
theorem quotTerm_notConst {ℓ : Nat} {η : Metalean.Head ζ .quot}
    {eqHead : Metalean.Head ζ (.inductive Metalean.Eq.sig)} {kind : Metalean.Export.QuotKind}
    {ls : List (Metalean.Level ℓ)} {t₀ : Metalean.Expr ζ ℓ 0}
    (h : Metalean.Frontend.quotTerm η eqHead kind ls = .ok t₀) : NotConst t₀ := by
  match kind, ls, h with
  | .type, [_], h => cases h; exact notConst_ctxLam_pos _ _ (by omega)
  | .ctor, [_], h => cases h; exact notConst_ctxLam_pos _ _ (by omega)
  | .lift, [_, _], h => cases h; exact notConst_ctxLam_pos _ _ (by omega)
  | .ind, [_], h => cases h; exact notConst_ctxLam_pos _ _ (by omega)

/-- A saturating binding applied to no argument translates to no constant node: an inductive,
constructor or recursor node, or the η-term of one (`indTerm`, `ctorTerm`, `recrTerm`,
`quotTerm`, `ML Frontend/Translate.lean:103-197`), a λ-telescope over such a node. -/
theorem SatTr.nil_notConst {n : Nat} {b : MBinding ζ} {us : List Level}
    {t : Metalean.Expr ζ lps.length n} (h : SatTr E lps b us [] t) : NotConst t := by
  generalize hargs : ([] : List (Metalean.Expr ζ lps.length n)) = args at h
  cases h with
  | indSat ps is rest => exact notConst_appList rest fun _ _ _ _ h => by cases h
  | indEta =>
    rw [← hargs]
    exact notConst_wkClosed (notConst_ctxLam _ _ fun _ _ _ _ h => by cases h)
  | ctorSat ps fs rest => exact notConst_appList rest fun _ _ _ _ h => by cases h
  | ctorEta _ hlt hc =>
    subst hargs
    obtain ⟨Θ, body, rfl⟩ := OracleWhnf.ctorTerm_shape hc
    exact notConst_wkClosed (notConst_ctxLam_pos Θ body (by simpa using hlt))
  | recrSat mo A rest => exact notConst_appList rest fun _ _ _ _ h => by cases h
  | recrEta mo _ _ _ _ hr =>
    subst hargs
    unfold Metalean.Frontend.recrTerm at hr
    obtain ⟨cs, -, hr⟩ := OracleWhnf.ok_of_bind hr
    dsimp only at hr
    split at hr
    · cases hr
      exact notConst_wkClosed (notConst_ctxLam _ _ (notConst_lam _ _))
    · cases hr
  | quotType | quotMk | quotLift | quotInd => cases hargs
  | quotEta _ _ hq => subst hargs; exact notConst_wkClosed (quotTerm_notConst hq)

/-- Only the constant bound to a Metalean constant translates to it: a constant node is the
translation of a constant only through the constant's own binding (`TrM.const`), since the
η-terms of saturating bindings are no constant nodes, and bindings to constants are injective
(`ProgEnv.const_inj`). -/
theorem TrM.const_head {P : List ConstantInfo} (henv : ProgEnv P ζ E B) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {c₀ c : Name}
    {us : List Level} {kind : Metalean.ConstKind} {nl : Nat} {η : Metalean.Head ζ (.const kind nl)}
    {ls : Fin nl → Metalean.Level lps.length} (hB : B c₀ = some (.const η))
    (h : TrM E B lps Γ Δ (.const c us) (.const η ls)) : c = c₀ := by
  generalize hx : Expr.const c us = e at h
  generalize ht : Metalean.Expr.const η ls = t at h
  cases h with
  | const hB' _ =>
    cases hx
    cases ht
    exact henv.const_inj hB' hB
  | special _ _ hlen _ hsat =>
    obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx.symm
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact (SatTr.nil_notConst hsat _ _ _ _ ht.symm).elim
  | _ => cases hx

/-! ## Levels -/

/-- The instances of distinct level parameters at as many levels are the levels. -/
theorem map_param_instLevel {ps : List Name} {us : List Level} (hnd : ps.Nodup)
    (hl : us.length = ps.length) : (ps.map Level.param).map (Pure.instLevel ps us) = us := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  have hi : i < ps.length := by simpa using h1
  have hidx : ps.finIdxOf? ps[i] = some ⟨i, hi⟩ := by
    rw [List.finIdxOf?_eq_some_iff]
    refine ⟨rfl, fun j hj h => ?_⟩
    have := (List.Nodup.getElem_inj_iff hnd).1 h
    simp [Fin.lt_def] at hj
    omega
  simp only [List.getElem_map, Pure.instLevel, find_zip_of_finIdxOf hl hidx]

/-- A term whose occurrences of `c₀` are at distinct level parameters `ps`, instantiated at as many
levels `us`, has its occurrences of `c₀` at `us`. -/
theorem ConstAt_instLevels {c₀ : Name} {ps : List Name} {us : List Level} (hnd : ps.Nodup)
    (hl : us.length = ps.length) :
    ∀ {e : Expr}, ConstAt c₀ (ps.map .param) e → ConstAt c₀ us (Pure.instLevels ps us e)
  | .const _ _, h => fun hc => by rw [h hc]; exact map_param_instLevel hnd hl
  | .app f a, h => ⟨ConstAt_instLevels hnd hl (e := f) h.1, ConstAt_instLevels hnd hl (e := a) h.2⟩
  | .lam _ t b _, h | .forallE _ t b _, h =>
    ⟨ConstAt_instLevels hnd hl (e := t) h.1, ConstAt_instLevels hnd hl (e := b) h.2⟩
  | .letE _ t v b _, h => ⟨ConstAt_instLevels hnd hl (e := t) h.1,
    ConstAt_instLevels hnd hl (e := v) h.2.1, ConstAt_instLevels hnd hl (e := b) h.2.2⟩
  | .mdata _ e, h | .proj _ _ e, h => ConstAt_instLevels hnd hl (e := e) h
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .lit _, _ => trivial

/-! ## Locals with one fix variable -/

/-- The locals with one fix-variable local `x` are the empty locals with `x` added. -/
theorem drop_single {ℓ n : Nat} (x : FVarId) (d : MLDecl ζ ℓ n) :
    MLCtx.Drop x [(some x, d)] [] := by
  refine ⟨fun i t h => by simp [MLCtx.findB] at h, fun y t hy h => ?_, fun y t hy h => ?_⟩
  · have hb : (x == y) = false := by
      cases h' : x == y
      · rfl
      · exact absurd ((fvarId_beq_iff x y).mp h').symm hy
    simp [MLCtx.findF, hb] at h
  · have hb : (x == y) = false := by
      cases h' : x == y
      · rfl
      · exact absurd ((fvarId_beq_iff x y).mp h').symm hy
    simp [MLCtx.findFix, hb] at h

/-- The empty locals with the local `x` added. -/
theorem drop_nil {ℓ n : Nat} (x : FVarId) (d : MLDecl ζ ℓ n) :
    MLCtx.Drop x ([] : MLCtx ζ ℓ n) [(some x, d)] :=
  ⟨fun i t h => by simp [MLCtx.findB] at h, fun y t _ h => by simp [MLCtx.findF] at h,
    fun y t _ h => by simp [MLCtx.findFix] at h⟩

end SimRecPre

end EraseProof
