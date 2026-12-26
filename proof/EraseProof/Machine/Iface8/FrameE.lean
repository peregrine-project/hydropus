import EraseProof.Machine.Iface8.OracleInd
import EraseProof.Machine.Iface7.KnFrame

/-!
# The dispatch of `visitExpr` with the oracle's answer

`visitExpr (fuel + 1) e` first asks the oracle whether `e` is erasable (`Backend.isErasable`). It
returns the box when the answer is `true`, and otherwise runs the arm for the form of `e`.
`InvIn.visitExpr_succE`: `visitExpr` keeps an invariant when its arms do, where the application and
constant arms may use that the oracle answered `false` on `e` (at the run's locals). This answer
excludes a head constant that is a theorem, or an inductive of a closure with `CoreEnvM`
(`noHeads_of_false`, by `isErasable_ind_of_core`). `InvIn.visitExpr_succI` is the dispatch whose
arms get both facts.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Iface7 EraseProof.Machine.Trav TravFrame

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

/-- A run of the oracle's test returns its answer and keeps the state. -/
theorem isErasable_of_runs {tc : TravCtx} {lctx : LocalContext} {ls : List Local} {e : Lean.Expr}
    {s s' : ErasureState} {b : Bool}
    (h : RunsP tc pc (_root_.liftM (Backend.isErasable (m := PureM) lctx ls e) :
      EraseT PureM Bool) s b s') :
    s' = s ∧ Pure.isErasable ⟨pc.decls⟩ oracleFuel ls e = .ok b := by
  obtain ⟨hs, ps, ps', h1⟩ := EraseProof.Machine.RunsP.liftM h
  rw [TravFrame.isErasable_run] at h1
  refine ⟨hs, ?_⟩
  rcases hx : Pure.isErasable ⟨pc.decls⟩ oracleFuel ls e with err | b' <;> rw [hx] at h1 <;>
    cases h1
  rfl

/-- `InvIn.bind` for a lifted pure computation whose continuation knows the result's run. -/
theorem InvIn.liftM_bind {α β : Type} {x : PureM α} {k : α → EraseT PureM β}
    (hk : ∀ tc a s, C tc → RunsP tc pc (_root_.liftM x : EraseT PureM α) s a s →
      InvIn pc C I (k a)) :
    InvIn pc C I ((_root_.liftM x : EraseT PureM α) >>= k) := by
  intro st tc ps r st' ps' hC hs h
  rw [runPure_bind] at h
  obtain ⟨⟨⟨a, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
  obtain ⟨rfl, -⟩ := EraseProof.Machine.RunsP.liftM (tc := tc) (pc := pc) ⟨ps, ps₁, h1⟩
  exact hk tc a _ hC ⟨ps, ps₁, h1⟩ _ _ _ _ _ _ hC hs h2

/-- **The dispatch of `visitExpr` with the oracle's answer**: a run at `fuel + 1` keeps `I` when
the arms do, and the application and constant arms may use that the oracle answered `false`
on `e` at some locals. -/
theorem InvIn.visitExpr_succE {fuel : Nat} {e : Lean.Expr}
    (happ : ∀ f a, e = .app f a → (∃ ls, Pure.isErasable ⟨pc.decls⟩ oracleFuel ls e = .ok false) →
      InvIn pc C I (Erasure.visitApp (m := PureM) fuel e))
    (hconst : ∀ c us, e = .const c us →
      (∃ ls, Pure.isErasable ⟨pc.decls⟩ oracleFuel ls e = .ok false) →
      InvIn pc C I (Erasure.visitApp (m := PureM) fuel e))
    (hproj : ∀ s i b, e = .proj s i b → InvIn pc C I (Erasure.visitProj (m := PureM) fuel s i b))
    (hmd : ∀ d b, e = .mdata d b → InvIn pc C I (visitExpr (m := PureM) fuel b))
    (hlam : ∀ x A b bi, e = .lam x A b bi → InvIn pc C I (Erasure.visitLambda (m := PureM) fuel e))
    (hlet : ∀ x A v b nd, e = .letE x A v b nd → InvIn pc C I (Erasure.visitLet (m := PureM) fuel e))
    (hlit : ∀ l, e = .lit l → InvIn pc C I (Erasure.visitLiteral (m := PureM) fuel l)) :
    InvIn pc C I (visitExpr (m := PureM) (fuel + 1) e) := by
  rw [Erasure.visitExpr.eq_def]
  dsimp only
  refine InvIn.read_bind fun _ _ => InvIn.read_bind fun tc₂ _ => InvIn.liftM_bind ?_
  intro tc b s _ hr
  have hb := (isErasable_of_runs hr).2
  refine InvIn.ite (fun _ => InvIn.pure _) (fun hn => ?_)
  have hf : ∃ ls, Pure.isErasable ⟨pc.decls⟩ oracleFuel ls e = .ok false := by
    cases b
    · exact ⟨_, hb⟩
    · exact absurd rfl hn
  cases e with
  | app f a => exact happ f a rfl hf
  | const c us => exact hconst c us rfl hf
  | proj s i b => exact hproj s i b rfl
  | mdata d b => exact hmd d b rfl
  | lam x A b bi => exact hlam x A b bi rfl
  | letE x A v b nd => exact hlet x A v b nd rfl
  | lit l => exact hlit l rfl
  | fvar _ => exact InvIn.pure _
  | forallE _ _ _ _ => exact InvIn.liftM
  | mvar _ => exact InvIn.liftM
  | bvar _ => exact InvIn.liftM
  | sort _ => exact InvIn.liftM

/-- The head of `e` is no inductive of `decls`. -/
def NoIndHead (decls : List ConstantInfo) (e : Lean.Expr) : Prop :=
  ∀ T us iv, e.getAppFn = .const T us → findConst decls T ≠ some (.inductInfo iv)

/-- **When the oracle answers `false` the head is neither a theorem nor an inductive** (of a closure
with `CoreEnvM`). Counterpart: MetaRocq's `is_erasableb` (`MR E/ErasureFunction.v:894`). -/
theorem noHeads_of_false {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (hG : EraseProof.Machine.Trav.M.CoreEnvM E B P pc.decls view cfg) {e : Lean.Expr}
    (hf : ∃ ls, Pure.isErasable ⟨pc.decls⟩ oracleFuel ls e = .ok false) :
    TravFrame.NoThmHead pc.decls e ∧ NoIndHead pc.decls e := by
  obtain ⟨ls, hf⟩ := hf
  refine ⟨fun c us v he hc => ?_, fun T us iv he hiv => isErasable_ind_of_core hG hf he hiv⟩
  rw [TravFrame.isErasable_thm he hc] at hf
  cases hf

/-- **The dispatch of `visitExpr` on a closure with `CoreEnvM`**: a run at `fuel + 1` keeps `I`
when the arms do, and the application and constant arms may use that the head is neither a
theorem nor an inductive of the closure (`noHeads_of_false`). -/
theorem InvIn.visitExpr_succI {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (hG : EraseProof.Machine.Trav.M.CoreEnvM E B P pc.decls view cfg) {fuel : Nat} {e : Lean.Expr}
    (happ : ∀ f a, e = .app f a → TravFrame.NoThmHead pc.decls e → NoIndHead pc.decls e →
      InvIn pc C I (Erasure.visitApp (m := PureM) fuel e))
    (hconst : ∀ c us, e = .const c us → TravFrame.NoThmHead pc.decls e → NoIndHead pc.decls e →
      InvIn pc C I (Erasure.visitApp (m := PureM) fuel e))
    (hproj : ∀ s i b, e = .proj s i b → InvIn pc C I (Erasure.visitProj (m := PureM) fuel s i b))
    (hmd : ∀ d b, e = .mdata d b → InvIn pc C I (visitExpr (m := PureM) fuel b))
    (hlam : ∀ x A b bi, e = .lam x A b bi → InvIn pc C I (Erasure.visitLambda (m := PureM) fuel e))
    (hlet : ∀ x A v b nd, e = .letE x A v b nd → InvIn pc C I (Erasure.visitLet (m := PureM) fuel e))
    (hlit : ∀ l, e = .lit l → InvIn pc C I (Erasure.visitLiteral (m := PureM) fuel l)) :
    InvIn pc C I (visitExpr (m := PureM) (fuel + 1) e) :=
  InvIn.visitExpr_succE
    (fun f a he hf => happ f a he (noHeads_of_false hG hf).1 (noHeads_of_false hG hf).2)
    (fun c us he hf => hconst c us he (noHeads_of_false hG hf).1 (noHeads_of_false hG hf).2)
    hproj hmd hlam hlet hlit

end

end EraseProof.Machine.Iface8
