import CLAccept.Carve.Rules.DefEq
import CLAccept.Carve.Rules.Eta
import ConLeche.Verify.PropReadInst
import CLAccept.Carve.MathlibBase

/-!
# Con-leche's syntactic proof test (`DefEq.proofFast`)

`DefEq.proofFast` identifies two terms that con-leche's head reader `isProofFast` classifies as
proofs (the datum `proofPW`: through λ, `let` and application to the head symbol, whose stored or
declared type's residual sort is `Prop` at every valuation). The rule, a statement about pairs,
is reduced here to one statement per term
(`ProofFastML`: every typed translation of the term is a proof; the second disjunct of `ConvOK`
then gives the conversion, `defeq_proofFast_of`), and that statement is propagated along the
reader's recursion: λ (`proofFastML_lam`, the body opened with a fresh `fvar`, Metalean's
`lam_inv` and impredicativity `isProof_of_pi`), `let` (`proofFastML_letE`, `letE_inv`) and
application (`proofFastML_app`, `app_inv` and `pi_prop_cod`). The reader is stable under
instantiation (`proofPW_instantiate1`, `spineLen_instantiate1`), so the propagation is an
induction on the spine (`proofFastML_of_proofPW`). What remains (`ProofHeads`) is the soundness of
the type reader (`TypeSortML`: a type whose datum is `Prop` translates to a proposition), which
gives the `fvar` heads (`proofFastML_fvar`) and, with con-leche's environment invariant and its
lemma `typeSortPW_instantiateLevelParams`, the constant heads (`proofFastML_const`). Projection, sort, ∀ and literal heads never give the
`Prop` datum (`headProofPW`), and a `bvar` head gives none.

This is the per-term form of con-leche's own soundness lemma for the yes-arm
(`prf_of_isProofFast`, `ConLeche/Model/Rules/ProofFastSound.lean`), which con-leche proves in its
set model from the squash reading of `Prop`. MetaRocq has no fast path (its conversion has no
proof-irrelevance rule); Lean 4's `is_def_eq_proof_irrel` infers the types.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren Expr Defeq TypeEq IsType CtxWF SubstWF)
open ConLeche (proofPW headProofPW typeSortPW PropWhen)

variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {lps : LvCtx} {env : ConLeche.Env}

variable (E B lps) in
/-- Every typed translation of `a` is a proof. -/
def ProofFastML (d : Nat) (a : CExpr) : Prop :=
  ∀ (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr), CtxOK E B lps Γ tys → FvTys tys d a →
    ∀ (x A : Expr ζ lps.ℓ d), TrX B lps d d a x → E[Γ] ⊢ x : A → IsProof E lps Γ x

/-- **`DefEq.proofFast` from the per-term statements**: the proof disjunct of `ConvOK`. -/
theorem defeq_proofFast_of {d : Nat} {a b : CExpr} (ha : ProofFastML E B lps d a)
    (hb : ProofFastML E B lps d b) : DefEqML E B lps d a b := by
  intro Γ tys hΓ hfa hfb x y A A' hx hy hxA hyA'
  exact .inr ⟨ha Γ tys hΓ hfa x A hx hxA, hb Γ tys hΓ hfb y A' hy hyA'⟩

/-! ## The propagation along λ, `let` and application -/

theorem proofFastML_lam (hE : Metalean.EnvWF E) {d : Nat} {ty b : CExpr}
    (hb : ProofFastML E B lps (d + 1) (b.instantiate1 (.fvar d ty))) :
    ProofFastML E B lps d (.lam ty b) := by
  intro Γ tys hΓ hfv x A hx hxA
  cases hx with
  | @lam _ _ _ A' b' hA hb' =>
    obtain ⟨t', -, hb't', hAt⟩ := hxA.lam_inv
    obtain ⟨k, hk⟩ := hAt.right
    have hAty : E[Γ] ⊢ A' typ := (forallE_parts hk).1
    have hΓ' := hΓ.snoc hA hfv.1 hAty
    have hp := hb _ _ hΓ' hfv.2.open1 b' t' (hb'.open1 ty) hb't'
    exact isProof_of_pi (hAt.conv hxA) (hp.of_type hE hΓ'.wf hb't')

theorem proofFastML_letE (hE : Metalean.EnvWF E) {d : Nat} {T v b : CExpr}
    (hb : ProofFastML E B lps d (b.instantiate1 v)) :
    ProofFastML E B lps d (.letE T v b) := by
  intro Γ tys hΓ hfv x A hx hxA
  cases hx with
  | @letE _ _ _ _ T' v' b' hT hv' hb' =>
    obtain ⟨r, -, hvT, hr, hAr⟩ := hxA.letE_inv
    rw [Expr.inst_wk] at hr
    have hp := hb Γ tys hΓ (FvTys.instantiate1 hfv.2.1 hfv.2.2 0) _ r (hb'.inst hv') hr
    exact ⟨r, hAr.conv hxA, hp.of_type hE hΓ.wf hr⟩

theorem proofFastML_app (hE : Metalean.EnvWF E) {d : Nat} {f a : CExpr}
    (hf : ProofFastML E B lps d f) : ProofFastML E B lps d (.app f a) := by
  intro Γ tys hΓ hfv x A hx hxA
  cases hx with
  | @app _ _ _ F X hF hX =>
    obtain ⟨t₁, t', hFt, hXt, hAt⟩ := hxA.app_inv
    have hp := hf Γ tys hΓ hfv.1 F _ hF hFt
    have hc := pi_prop_cod hE hΓ.wf (hp.of_type hE hΓ.wf hFt)
    have hr : E[Γ] ⊢ t'.inst X : .prop := by
      have := hc.substitution (SubstWF.inst hΓ.wf hXt); simpa [Expr.inst] using this
    exact ⟨_, hAt.conv hxA, hr⟩

/-! ## The reader under instantiation -/

/-- The length of the reader's walk (λ, `let`, application) to the head. -/
def spineLen : CExpr → Nat
  | .lam _ b => spineLen b + 1
  | .letE _ _ b => spineLen b + 1
  | .app f _ => spineLen f + 1
  | _ => 0

theorem proofPW_instantiate1 (F : ConLeche.Name → Option ConLeche.ConstantInfo)
    (TF : ConLeche.Name → Option ConLeche.ProjTable) :
    ∀ (e v : CExpr) (k : Nat) {pw : PropWhen}, proofPW F TF e = some pw →
      proofPW F TF (e.instantiate1 v k) = some pw ∧ spineLen (e.instantiate1 v k) = spineLen e
  | .bvar i, v, k, pw, h => by simp [proofPW, headProofPW] at h
  | .fvar i ty, v, k, pw, h => by simpa [ConLeche.Expr.instantiate1] using h
  | .sort u, v, k, pw, h => by simpa [ConLeche.Expr.instantiate1] using h
  | .const c us, v, k, pw, h => by simpa [ConLeche.Expr.instantiate1] using h
  | .lit l, v, k, pw, h => by simpa [ConLeche.Expr.instantiate1] using h
  | .forallE A b, v, k, pw, h => by
    simp only [proofPW, headProofPW] at h
    simp [ConLeche.Expr.instantiate1, proofPW, headProofPW, spineLen, h]
  | .proj s i e, v, k, pw, h => by
    simp only [ConLeche.Expr.instantiate1, spineLen, and_true]
    simpa [proofPW, headProofPW] using h
  | .app f a, v, k, pw, h => by
    simp only [proofPW] at h
    obtain ⟨h1, h2⟩ := proofPW_instantiate1 F TF f v k h
    simp only [ConLeche.Expr.instantiate1, proofPW, spineLen]
    exact ⟨h1, by rw [h2]⟩
  | .lam A b, v, k, pw, h => by
    simp only [proofPW] at h
    obtain ⟨h1, h2⟩ := proofPW_instantiate1 F TF b v (k + 1) h
    simp only [ConLeche.Expr.instantiate1, proofPW, spineLen]
    exact ⟨h1, by rw [h2]⟩
  | .letE T w b, v, k, pw, h => by
    simp only [proofPW] at h
    obtain ⟨h1, h2⟩ := proofPW_instantiate1 F TF b v (k + 1) h
    simp only [ConLeche.Expr.instantiate1, proofPW, spineLen]
    exact ⟨h1, by rw [h2]⟩

/-! ## The heads -/

variable (E B lps) in
/-- The type reader `typeSortPW` is sound: a type whose datum is `Prop` at every valuation
translates to a proposition. -/
def TypeSortML (env : ConLeche.Env) : Prop :=
  ∀ {d : Nat} (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr), CtxOK E B lps Γ tys →
    ∀ {T : CExpr} {pw : PropWhen}, FvTys tys d T → typeSortPW env.find? T = some pw →
      pw.isProp = true → ∀ T' : Expr ζ lps.ℓ d, TrX B lps d d T T' → E[Γ] ⊢ T' typ →
        E[Γ] ⊢ T' : .prop

/-- An `fvar` head, from the type reader: its declared type is the context's entry. -/
theorem proofFastML_fvar (hT : TypeSortML E B lps env) {d i : Nat}
    {ty : CExpr} {pw : PropWhen} (h : typeSortPW env.find? ty = some pw) (hp : pw.isProp = true) :
    ProofFastML E B lps d (.fvar i ty) := by
  intro Γ tys hΓ hfv x A hx hxA
  cases hx with
  | fvar hi hn =>
    obtain ⟨-, rfl⟩ := hfv
    have hv := hΓ.wf.var (Γ := Γ) ⟨i, hi⟩
    obtain ⟨k, hk⟩ := hv.regular
    exact ⟨_, hv, hT Γ tys hΓ (hΓ.fv i hi) h hp _ (hΓ.ty i hi) ⟨k, hk⟩⟩

/-- A constant head, from the type reader at the constant's instantiated stored type
(con-leche's `typeSortPW_instantiateLevelParams`, under con-leche's environment invariant
`ConLeche.EnvWF`) and the environment correspondence (the head is typed at the translation of that
type, as in `infer_const`). -/
theorem proofFastML_const (hEC : EnvCorr E B lps env) (hcw : ConLeche.EnvWF env)
    (hT : TypeSortML E B lps env) {d : Nat} {c : ConLeche.Name} {us : List CLevel}
    {pw : PropWhen} (h : headProofPW env.find? env.findTable? (.const c us) = some pw)
    (hp : pw.isProp = true) : ProofFastML E B lps d (.const c us) := by
  intro Γ tys hΓ hfv x A hx hxA
  simp only [headProofPW] at h
  split at h
  · rename_i ci hfind
    split at h
    · rename_i hlen
      obtain ⟨pw₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
      have hi := ConLeche.typeSortPW_instantiateLevelParams hcw ci.toConstantVal.levelParams us h₀
      cases hx with
      | const _ hB hls =>
        obtain ⟨T, hTr, hty⟩ := hEC.const hfind hB hls hlen
        have hxT := Defeq.wkClosed (n := d) (Γ := Γ) hty
        obtain ⟨k, hk⟩ := hxT.regular
        exact ⟨_, hxT, hT Γ tys hΓ (hTr.fvTys_zero tys d) hi hp _ (hTr.closed d) ⟨k, hk⟩⟩
    · cases h
  · cases h

variable (E B lps) in
/-- **The open step of the fast path**: the type reader is sound (`TypeSortML`), and con-leche's
environment invariant holds (`ConLeche.EnvWF env`, which con-leche proves for the environments
its checker builds; it is asked here, not threaded through the fold). The `fvar` heads
(`proofFastML_fvar`) and the constant heads (`proofFastML_const`) follow. -/
structure ProofHeads (env : ConLeche.Env) : Prop where
  types : TypeSortML E B lps env
  cwf : ConLeche.EnvWF env

/-- **The fast path, by the reader's recursion**: a term whose datum is `Prop` translates to
proofs, given the heads. -/
theorem proofFastML_of_proofPW (hEC : EnvCorr E B lps env) (hH : ProofHeads E B lps env) :
    ∀ (k : Nat) {d : Nat} {a : CExpr} {pw : PropWhen}, spineLen a = k →
      proofPW env.find? env.findTable? a = some pw → pw.isProp = true →
      ProofFastML E B lps d a := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro d a pw hk h hp
  match a, h with
  | .lam ty b, h =>
    simp only [proofPW] at h
    obtain ⟨h1, h2⟩ := proofPW_instantiate1 env.find? env.findTable? b (.fvar d ty) 0 h
    exact proofFastML_lam hEC.wf
      (ih (spineLen b) (by simp [spineLen] at hk; omega) (by rw [h2]) h1 hp)
  | .letE T v b, h =>
    simp only [proofPW] at h
    obtain ⟨h1, h2⟩ := proofPW_instantiate1 env.find? env.findTable? b v 0 h
    exact proofFastML_letE hEC.wf
      (ih (spineLen b) (by simp [spineLen] at hk; omega) (by rw [h2]) h1 hp)
  | .app f a, h =>
    simp only [proofPW] at h
    exact proofFastML_app hEC.wf (ih (spineLen f) (by simp [spineLen] at hk; omega) rfl h hp)
  | .const c us, h =>
    exact proofFastML_const hEC hH.cwf hH.types (by simpa [proofPW] using h) hp
  | .fvar i ty, h =>
    exact proofFastML_fvar hH.types (by simpa [proofPW, headProofPW] using h) hp
  | .bvar i, h => simp [proofPW, headProofPW] at h
  | .sort u, h =>
    simp only [proofPW, headProofPW, Option.some.injEq] at h; subst h
    simp [PropWhen.isProp] at hp
  | .forallE A b, h =>
    simp only [proofPW, headProofPW, Option.some.injEq] at h; subst h
    simp [PropWhen.isProp] at hp
  | .lit l, h =>
    simp only [proofPW, headProofPW, Option.some.injEq] at h; subst h
    simp [PropWhen.isProp] at hp
  | .proj s i e, h =>
    simp only [proofPW, headProofPW] at h
    split at h
    · split at h
      · split at h
        · rename_i pw' _
          split at h
          · rename_i hn
            simp only [Option.some.injEq] at h; subst h
            cases pw' <;> simp_all [PropWhen.isNever, PropWhen.isProp]
          · cases h
        · cases h
      · cases h
    · cases h

/-- **`DefEq.proofFast` from the heads**: two terms that pass con-leche's syntactic proof test
satisfy the conclusion of the conversion rule, under `ProofHeads`. -/
theorem defeq_proofFast_ml (hEC : EnvCorr E B lps env) (hH : ProofHeads E B lps env) {d : Nat} {a b : CExpr}
    (ha : ConLeche.isProofFast env.find? env.findTable? a = true)
    (hb : ConLeche.isProofFast env.find? env.findTable? b = true) :
    DefEqML E B lps d a b := by
  unfold ConLeche.isProofFast at ha hb
  split at ha
  · rename_i pa hpa
    split at hb
    · rename_i pb hpb
      exact defeq_proofFast_of (proofFastML_of_proofPW hEC hH _ rfl hpa ha)
        (proofFastML_of_proofPW hEC hH _ rfl hpb hb)
    · cases hb
  · cases ha

end CLAccept
