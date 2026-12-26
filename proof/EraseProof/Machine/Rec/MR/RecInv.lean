import EraseProof.Machine.Rec.RecInv
import EraseProof.Machine.NatRecSat

/-!
# The erasures of a saturated recursor spine

`ErasesMR.rec_inv` is an inversion of the erasure `ErasesMR` (`NatRecSat.lean`). A recursor
applied to at least its parameters, motives, minors, indices and major premise erases to `□`, for
the recursor of `Nat` to the λ□ constant `Nat.rec` applied to erasures of the arguments, and
for every other recursor to its fixpoint under `let`s of the erased minors or with closed minors
substituted.

Counterpart: MetaRocq's `erases_mkApps_inv` (`ErasureProperties.v`); MetaRocq has no recursors.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.MachineMR.Rec
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lps : List Name}
  {lenv : GlobalDeclarations}

/-- **The erasures of a saturated recursor spine.** -/
theorem _root_.EraseProof.Machine.ErasesMR.rec_inv (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {rv : RecursorVal} {us : List Level} {as : List Lean.Expr}
    {tb : LBTerm} (hc : findDecl σ.decls c = some (.recInfo rv))
    (hge : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length)
    (h : ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
    (rv.all = [``Nat] ∧ ∃ as' : List LBTerm, as.length = as'.length ∧
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesMR E B lps σ Γ Δ a a') ∧
      (∀ m, as'[rv.numParams]? = some m → m = .box) ∧
      tb = mkApps (.const (toKername ``Nat.rec)) as') ∨
    (rv.all ≠ [``Nat] ∧ ∃ (minors : List RecMinor) (F : LBTerm) (ps ms mins is : List Lean.Expr)
      (maj : Lean.Expr) (extra : List Lean.Expr) (mins' is' : List LBTerm) (maj' : LBTerm)
      (extra' : List LBTerm),
      RecFixOf E B σ rv us minors F ∧
      as = ps ++ ms ++ mins ++ is ++ [maj] ++ extra ∧
      ps.length = rv.numParams ∧ ms.length = rv.numMotives ∧ mins.length = rv.numMinors ∧
      is.length = rv.numIndices ∧ mins.length = mins'.length ∧
      (∀ (i : Nat) x x', mins[i]? = some x → mins'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') ∧
      is.length = is'.length ∧
      (∀ (i : Nat) x x', is[i]? = some x → is'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') ∧
      ErasesMR E B lps σ Γ Δ maj maj' ∧ extra.length = extra'.length ∧
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') ∧
      tb = mkApps (recLets 0 (mins'.zip minors)
        (mkApps F ((is' ++ [maj']).map (lbLift rv.numMinors 0)))) extra') ∨
    (rv.all ≠ [``Nat] ∧ ∃ (minors : List RecMinor) (F : LBTerm) (ps ms mins is : List Lean.Expr)
      (maj : Lean.Expr) (extra : List Lean.Expr) (ws is' : List LBTerm) (maj' : LBTerm)
      (extra' : List LBTerm),
      RecFixOf E B σ rv us minors F ∧
      as = ps ++ ms ++ mins ++ is ++ [maj] ++ extra ∧
      ps.length = rv.numParams ∧ ms.length = rv.numMotives ∧ mins.length = rv.numMinors ∧
      is.length = rv.numIndices ∧ mins.length = ws.length ∧
      (∀ (i : Nat) x x', mins[i]? = some x → ws[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') ∧
      (∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w) ∧
      is.length = is'.length ∧
      (∀ (i : Nat) x x', is[i]? = some x → is'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') ∧
      ErasesMR E B lps σ Γ Δ maj maj' ∧ extra.length = extra'.length ∧
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → ErasesMR E B lps σ Γ Δ x x') ∧
      tb = mkApps (substl ws.reverse F) (is' ++ [maj'] ++ extra')) := by
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us as
  have hsa : specialArity σ c = some (rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1) := by simp [specialArity, hc]
  have hnd : ∀ d, findDecl σ.decls c = some d → d = .recInfo rv := fun d hd => by
    rw [hc] at hd; cases hd; rfl
  generalize hx : mkAppN (.const c us) as.toArray = x at h hfn
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | natRec hcr hall' _ hlen hargs hmot =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hcr; cases hcr
    exact .inr (.inl ⟨hall', _, hlen, hargs, hmot, rfl⟩)
  | recLet hc' hnn hF hps hms hmins his hlm hmin hli his' hmaj hle hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hc'; cases hc'
    exact .inr (.inr (.inl ⟨hnn, _, _, _, _, _, _, _, _, _, _, _, _, hF, rfl, hps, hms, hmins, his,
      hlm, hmin, hli, his', hmaj, hle, hext, rfl⟩))
  | recFix hc' hnn hF hps hms hmins his hlw hmin hws hli his' hmaj hle hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hc'; cases hc'
    exact .inr (.inr (.inr ⟨hnn, _, _, _, _, _, _, _, _, _, _, _, _, hF, rfl, hps, hms, hmins, his,
      hlw, hmin, hws, hli, his', hmaj, hle, hext, rfl⟩))
  | eta he h' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    unfold EvalEnv.etaSpine? at he
    rw [hsa] at he
    split at he
    · rename_i heq
      cases heq
      simp only [show ¬ as.length < rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1
        from by omega, ↓reduceIte] at he
      cases he
    · cases he
  | ctor hc' =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    cases hnd _ hc'
  | cases hco | casesReduced hco | casesNat hco =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    cases hnd _ hd
  | quotMk hcq | quotLift hcq =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    cases hnd _ hcq
  | app hns => exact absurd ⟨c, us, hfn, .inr (.inr (.inr ⟨rv, hc⟩))⟩ hns
  | const _ hsa' =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [hsa] at hsa'; cases hsa'
  | fixVar =>
    obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx
    simp at hge
  | constFix hci hdef =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    cases hnd _ hci
    simp [ConstantInfo.isDefinition] at hdef
  | natZero =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    obtain ⟨⟨cv, hcv, -⟩, -⟩ := H.natDecl
    cases hnd _ hcv
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    obtain ⟨-, ⟨cv, hcv, -⟩⟩ := H.natDecl
    cases hnd _ hcv
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn

end EraseProof.MachineMR.Rec
