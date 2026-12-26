import EraseProof.Machine.Iface4.NatRecRun
import EraseProof.Machine.Iface3.SuccOracle

/-!
# The specification of `visitExpr` on an argument, and the motive of `Nat.rec`

The rule `ErasesMR.natRec` erases a saturated spine of `Nat.rec` from erasures of its arguments, and
asks that the motive erases to `□`. This file states the two premises on the runs of `visitExpr`:

* `ArgSpecN`: `visitExpr` on an argument, from a context with `CtxOK` and a state with the invariant
  `StateOKMX` (`StateX.lean`), returns an `ErasesMR` erasure with erased dependencies and a state with
  `StateOKMX` that extends the λ□ environment freshly, without decreasing the fresh-variable counter.
* `MotiveBoxN`: every run of `visitExpr` on the motive returns `□`.
* `motiveBoxN_of_B`: `MotiveBoxN` for a closed motive from the decidable
  check `motiveErasableB` (the oracle's answer in the empty context, which the locals do not
  change); `motiveBoxN_zero`: `MotiveBoxN` at fuel `0`, where no run succeeds.
* `depsMR_mkApps_of`: the dependencies of a λ□ application spine are erased if those of its head and
  arguments are.

Counterpart: none (MetaRocq has no recursors; its `tCase` and `tFix` take their place).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv lenv' : GlobalDeclarations}

/-- The dependencies of an application spine are those of its head and arguments. -/
theorem depsMR_mkApps_of {as : List LBTerm} :
    ∀ {f : LBTerm}, ErasesDepsMR E B σ lenv f →
      (∀ a ∈ as, ErasesDepsMR E B σ lenv a) → ErasesDepsMR E B σ lenv (mkApps f as) := by
  induction as with
  | nil => intro f hf _; exact hf
  | cons a l ih =>
    intro f hf has
    exact ih (.app hf (has a (.head _))) fun b hb => has b (.tail _ hb)

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The specification of `visitExpr` on an argument over `StateOKMX`**: for an argument with a
typed translation, from a context with `CtxOK` and a state with `StateOKMX`, a run returns an `ErasesMR` erasure of the argument whose
dependencies are erased in the end state, which has `StateOKMX` and extends the λ□ environment
freshly, and the fresh-variable counter does not decrease. Counterpart:
MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`) with MetaRocq's `erases_deps`. -/
def ArgSpecN (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (lps : List Name) {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n)
    (Δ : MLCtx ζ lps.length n) (tc : TravCtx) (fuel : Nat) (a : Lean.Expr) : Prop :=
  ∀ ⦃t : Metalean.Expr ζ lps.length n⦄, TrM E B lps Γ Δ a t → (∃ T, E[Γ] ⊢ t : T) →
  ∀ ⦃st : ErasureState⦄ ⦃ps : PureState⦄ ⦃r : LBTerm⦄ ⦃st' : ErasureState⦄ ⦃ps' : PureState⦄,
    Steps.CtxOK E B lps Γ Δ cfg tc ps → StateOKMX E B (evalEnvOf view cfg decls) st →
    (visitExpr (m := PureM) fuel a).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ a r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next

/-- The argument loop of `visitAppArgs` (`LeanToLambdaBox/Erasure.lean`, `visitAppArgs`) under
`ArgSpecN`: the head applied to pointwise erasures of the arguments, with erased dependencies, in
a state with `StateOKMX` that extends the λ□ environment freshly. -/
theorem visitAppArgs_loopN {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {j : Nat} :
    ∀ (args : List Lean.Expr) {tf r : LBTerm} {st st' : ErasureState} {ps ps' : PureState},
    (∀ a ∈ args, ArgSpecN E B view cfg decls lps Γ Δ tc j a) →
    (∀ a ∈ args, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    Steps.CtxOK E B lps Γ Δ cfg tc ps →
    StateOKMX E B (evalEnvOf view cfg decls) st →
    ErasesDepsMR E B (evalEnvOf view cfg decls) st.gdecls tf →
    (args.foldlM (fun e arg => do return LBTerm.app e (← visitExpr (m := PureM) j arg)) tf).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ∃ args', List.Forall₂ (ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ) args args' ∧
      r = mkApps tf args' ∧ ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls := by
  intro args
  induction args with
  | nil =>
    intro tf r st st' ps ps' _ _ _ hok hdf hrun
    cases hrun
    exact ⟨[], .nil, rfl, hdf, hok, LenvExt.refl⟩
  | cons a l ihl =>
    intro tf r st st' ps ps' hargs htyp hctx hok hdf hrun
    rw [List.foldlM_cons, TravFrame.runPure_bind] at hrun
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [TravFrame.runPure_bind] at hx
    obtain ⟨⟨⟨ta, st₂⟩, ps₂⟩, ha, hx⟩ := OracleWhnf.ok_of_bind hx
    cases hx
    obtain ⟨a', hta, A, hA⟩ := htyp a (.head _)
    obtain ⟨hera, hdepsa, hok₂, hx₂, hn₂⟩ := hargs a (.head _) hta ⟨A, hA⟩ hctx hok ha
    obtain ⟨args', hF, rfl, hdeps, hok', hx'⟩ :=
      ihl (fun b hb => hargs b (.tail _ hb)) (fun b hb => htyp b (.tail _ hb)) (hctx.mono hn₂) hok₂
        (.app (ErasesDepsMR.ext hx₂ hdf) hdepsa) hrun
    exact ⟨ta :: args', .cons hera hF, rfl, hdeps, hok', LenvExt.trans hx₂ hx'⟩

/-- **`visitAppArgs` under `ArgSpecN`** (`visitAppArgs_loopN`). -/
theorem visitAppArgs_runN {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {j : Nat} (args : List Lean.Expr)
    {tf r : LBTerm} {st st' : ErasureState} {ps ps' : PureState}
    (hargs : ∀ a ∈ args, ArgSpecN E B view cfg decls lps Γ Δ tc j a)
    (htyp : ∀ a ∈ args, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hctx : Steps.CtxOK E B lps Γ Δ cfg tc ps)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hdf : ErasesDepsMR E B (evalEnvOf view cfg decls) st.gdecls tf)
    (hrun : (visitAppArgs (m := PureM) (j + 1) tf args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ args', List.Forall₂ (ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ) args args' ∧
      r = mkApps tf args' ∧ ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls := by
  rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
  exact visitAppArgs_loopN args hargs htyp hctx hok hdf hrun

/-- The motive's visit returns `□` (the oracle erases a type former): every run of `visitExpr` on
the motive from a state with `StateOKMX` returns `□`. -/
def MotiveBoxN (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (tc : TravCtx) (fuel : Nat) (m : Lean.Expr) : Prop :=
  ∀ ⦃st : ErasureState⦄ ⦃ps : PureState⦄ ⦃r : LBTerm⦄ ⦃st' : ErasureState⦄ ⦃ps' : PureState⦄,
    StateOKMX E B (evalEnvOf view cfg decls) st →
    (visitExpr (m := PureM) fuel m).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    r = .box

/-- **The argument loop with `□` at a position**: `visitAppArgs_loopN`, and under
`MotiveBoxN` for the argument at position `i`, the erasure there is `□`. -/
theorem visitAppArgs_loopNB {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {j : Nat} :
    ∀ (args : List Lean.Expr) (i : Nat) {tf r : LBTerm} {st st' : ErasureState}
      {ps ps' : PureState},
    (∀ a ∈ args, ArgSpecN E B view cfg decls lps Γ Δ tc j a) →
    (∀ m, args[i]? = some m → MotiveBoxN E B view cfg decls tc j m) →
    (∀ a ∈ args, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) →
    Steps.CtxOK E B lps Γ Δ cfg tc ps →
    StateOKMX E B (evalEnvOf view cfg decls) st →
    ErasesDepsMR E B (evalEnvOf view cfg decls) st.gdecls tf →
    (args.foldlM (fun e arg => do return LBTerm.app e (← visitExpr (m := PureM) j arg)) tf).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
    ∃ args', List.Forall₂ (ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ) args args' ∧
      r = mkApps tf args' ∧ ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ (∀ m, args'[i]? = some m → m = .box) := by
  intro args
  induction args with
  | nil =>
    intro i tf r st st' ps ps' _ _ _ _ hok hdf hrun
    cases hrun
    exact ⟨[], .nil, rfl, hdf, hok, fun m hm => by simp at hm⟩
  | cons a l ihl =>
    intro i tf r st st' ps ps' hargs hmot htyp hctx hok hdf hrun
    rw [List.foldlM_cons, TravFrame.runPure_bind] at hrun
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [TravFrame.runPure_bind] at hx
    obtain ⟨⟨⟨ta, st₂⟩, ps₂⟩, ha, hx⟩ := OracleWhnf.ok_of_bind hx
    cases hx
    obtain ⟨a', hta, A, hA⟩ := htyp a (.head _)
    obtain ⟨hera, hdepsa, hok₂, hx₂, hn₂⟩ := hargs a (.head _) hta ⟨A, hA⟩ hctx hok ha
    have hdf₂ : ErasesDepsMR E B (evalEnvOf view cfg decls) st₂.gdecls (.app tf ta) :=
      .app (ErasesDepsMR.ext hx₂ hdf) hdepsa
    cases i with
    | zero =>
      have hbox := hmot a rfl hok ha
      obtain ⟨args', hF, rfl, hdeps, hok', -⟩ :=
        visitAppArgs_loopN l (fun b hb => hargs b (.tail _ hb)) (fun b hb => htyp b (.tail _ hb))
          (hctx.mono hn₂) hok₂ hdf₂ hrun
      exact ⟨ta :: args', .cons hera hF, rfl, hdeps, hok', fun m hm => by
        simp at hm; rw [← hm, hbox]⟩
    | succ i =>
      obtain ⟨args', hF, rfl, hdeps, hok', hb⟩ := ihl i (fun b hb => hargs b (.tail _ hb))
        (fun m hm => hmot m (by simpa using hm)) (fun b hb => htyp b (.tail _ hb)) (hctx.mono hn₂)
        hok₂ hdf₂ hrun
      exact ⟨ta :: args', .cons hera hF, rfl, hdeps, hok', fun m hm => hb m (by simpa using hm)⟩

/-- The two copies of `spineArgs` agree. -/
theorem steps_spineArgs_eq : ∀ e : Lean.Expr, Steps.spineArgs e = Pipeline.Spec.spineArgs e
  | .app f a => by
    simp only [Steps.spineArgs, Pipeline.Spec.spineArgs, steps_spineArgs_eq f]
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .mvar _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lam _ _ _ _ => rfl
  | .forallE _ _ _ _ => rfl
  | .letE _ _ _ _ _ => rfl
  | .lit _ => rfl
  | .mdata _ _ => rfl
  | .proj _ _ _ => rfl

/-- **The recursor step at `Nat.rec` under `.machine`, modulo the arguments' specification**: from
a state with `StateOKMX`, a run of `visitRec` on a saturated `Nat.rec` spine whose arguments satisfy
`ArgSpecN` and whose motive's visit returns `□` (`MotiveBoxN`) erases the spine by
`ErasesMR.natRec`, with erased dependencies (the λ□ constant `Nat.rec` by the rule `natRec`), in a
state with `StateOKMX`. The other premises are those of `visitRec_natRec_runN`. Counterpart:
none. -/
theorem visitRec_natRec_stepN {P : List ConstantInfo} {j : Nat} {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal} {us : List Level} {as : List Lean.Expr}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv decls P) (hinj : KernameInj decls)
    (hirr : ∀ iv, (∃ ci ∈ decls, ci = .inductInfo iv) → cfg.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci)
    (hbn : BlockNamesInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hrc : findDecl decls ``Nat.rec = some (.recInfo rv))
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hcfg : tc.config = cfg) (hm : cfg.nat = .machine) (hr : rv.name = ``Nat.rec)
    (hall : rv.all = [``Nat])
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.rec]?) = none)
    (hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length)
    (hargs : ∀ a ∈ as, ArgSpecN E B view cfg decls lps Γ Δ tc j a)
    (hmot : ∀ m, as[rv.numParams]? = some m → MotiveBoxN E B view cfg decls tc j m)
    (htyp : ∀ a ∈ as, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hctx : Steps.CtxOK E B lps Γ Δ cfg tc ps)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hrun : (visitRec (m := PureM) (j + 2) rv (mkAppN (.const ``Nat.rec us) as.toArray)).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const ``Nat.rec us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' := by
  have hfn := Pipeline.Spec.getAppFn_mkAppN_const' ``Nat.rec us as
  obtain ⟨st₂, ok₂, hd₂, hva⟩ := visitRec_natRec_runN (fuel := j + 1) henv hE hsub hinj hirr
    hph hbn hax hrc hnb hcfg hm hr hblk hstay hfn hfx hok hrun
  have hA : ((mkAppN (.const ``Nat.rec us) as.toArray).withApp fun _ as => as) = as.toArray := by
    grind [withApp_toList, steps_spineArgs_eq, Pipeline.Spec.spineArgs_mkAppN]
  rw [stayArgs_sat (by rw [steps_spineArgs_eq, Pipeline.Spec.spineArgs_mkAppN]; exact hsat), hA,
    visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hva
  obtain ⟨args', hF, rfl, hdeps, hok', hbox⟩ :=
    visitAppArgs_loopNB as rv.numParams hargs hmot htyp hctx ok₂ hd₂ hva
  exact ⟨ErasesMR.natRec (show findDecl (evalEnvOf view cfg decls).decls ``Nat.rec = _ from hrc)
    hall hsat hF.length_eq (forall₂_getElem? hF) hbox, hdeps, hok'⟩

/-- `ArgSpecN` and `MotiveBoxN` at fuel `0` (no run of `visitExpr 0` succeeds): the hypotheses of
`visitRec_natRec_stepN` are satisfiable. -/
theorem argSpecN_zero {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} (a : Lean.Expr) :
    ArgSpecN E B view cfg decls lps Γ Δ tc 0 a := by
  intro t _ _ st ps r st' ps' _ _ h
  rw [visitExpr] at h
  cases h

theorem motiveBoxN_zero {tc : TravCtx} (m : Lean.Expr) :
    MotiveBoxN E B view cfg decls tc 0 m := by
  intro st ps r st' ps' _ h
  rw [visitExpr] at h
  cases h

/-! ## The motive from a decidable check -/

/-- `true` on `.ok true` (the oracle answered "erasable"). -/
def okTrue : Except EraseError Bool → Bool
  | .ok b => b
  | .error _ => false

/-- **The check on a closed motive**: no free variable, and the oracle answers `true` on it in the
empty context. Decidable per program. Reference: none (compare MetaRocq's `is_erasableb`,
`MR E/ErasureFunction.v:894`, on a type former). -/
def motiveErasableB (decls : List ConstantInfo) (m : Lean.Expr) : Bool :=
  Iface3.fvarFree m && okTrue (Pure.isErasable ⟨decls⟩ oracleFuel List.nil m)

/-- **`MotiveBoxN` from the check**: in declarations whose read expressions are closed, the
oracle's answer on a closed motive does not depend on the locals (`Pure.isErasable_agree`), so
every run of `visitExpr` on it returns `□` (`oracle_run`). Counterpart: none. -/
theorem motiveBoxN_of_B (hcl : ClosedDecls decls) {tc : TravCtx} {j : Nat} {m : Lean.Expr}
    (h : motiveErasableB decls m = true) : MotiveBoxN E B view cfg decls tc (j + 1) m := by
  unfold motiveErasableB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hf, ho⟩ := h
  have hS := Iface3.fvarsIn_of_fvarFree hf
  have hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals m = .ok true := by
    rw [← Pure.isErasable_agree (cx := ⟨decls⟩) hcl (Iface3.localsSupport_empty List.nil)
      (Iface3.localsAgree_empty List.nil tc.locals) hS]
    revert ho
    rcases Pure.isErasable ⟨decls⟩ oracleFuel List.nil m with e | b
    · simp [okTrue]
    · cases b <;> simp [okTrue]
  intro st ps r st' ps' _ hrun
  cases m <;>
  · rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨-, rfl, -, -⟩ | ⟨hfalse, -⟩
    · rfl
    · rw [hor] at hfalse
      cases hfalse

/-- **The recursor step at `Nat.rec` with a checked closed motive**: `visitRec_natRec_stepN` with
`MotiveBoxN` from `motiveErasableB`. Counterpart: none. -/
theorem visitRec_natRec_stepC {P : List ConstantInfo} {j : Nat} {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal} {us : List Level} {as : List Lean.Expr}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv decls P) (hinj : KernameInj decls)
    (hcl : ClosedDecls decls)
    (hirr : ∀ iv, (∃ ci ∈ decls, ci = .inductInfo iv) → cfg.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci)
    (hbn : BlockNamesInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hrc : findDecl decls ``Nat.rec = some (.recInfo rv))
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hcfg : tc.config = cfg) (hm : cfg.nat = .machine) (hr : rv.name = ``Nat.rec)
    (hall : rv.all = [``Nat])
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.rec]?) = none)
    (hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length)
    (hargs : ∀ a ∈ as, ArgSpecN E B view cfg decls lps Γ Δ tc (j + 1) a)
    (hmot : ∀ m, as[rv.numParams]? = some m → motiveErasableB decls m = true)
    (htyp : ∀ a ∈ as, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hctx : Steps.CtxOK E B lps Γ Δ cfg tc ps)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hrun : (visitRec (m := PureM) (j + 3) rv (mkAppN (.const ``Nat.rec us) as.toArray)).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const ``Nat.rec us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' :=
  visitRec_natRec_stepN henv hE hsub hinj hirr hph hbn hax hrc hnb hcfg hm hr hall hblk hstay hfx
    hsat hargs (fun m hm' => motiveBoxN_of_B hcl (hmot m hm')) htyp hctx hok hrun

/-- The check holds at the first-order motive `fun _ : Nat => Nat` in the declarations of K1-NV's
program `k1nvCases 3` (kernel). -/
theorem motiveErasableB_natNat :
    motiveErasableB NV.casesS.P (.lam `n (.const ``Nat List.nil) (.const ``Nat List.nil) .default) =
      true := by
  decide +kernel

/-- **`ArgSpecN` at a variable argument**, at every positive fuel, in an environment with
the facts `CoreEnvM`: the oracle's `□` is an erasure (`Pure.isErasable_sound`), and
otherwise the variable erases to itself with the state kept (`fvar` step for the
corrected relation and `StateOKMX`). Counterpart: the `tVar` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem argSpecN_fvar {P : List ConstantInfo} (hG : Trav.M.CoreEnvM E B P decls view cfg)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {tc : TravCtx} (j : Nat) (x : FVarId) :
    ArgSpecN E B view cfg decls lps Γ Δ tc (j + 1) (.fvar x) := by
  intro t he ht st ps r st' ps' hctx hok hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  cases hrun
  exact ⟨.fvar, .fvar, hok, LenvExt.refl, Nat.le_refl _⟩

/-- **`ArgSpecN` at a literal argument at most `machineMaxLiteral`**, at every fuel from `2`, under
`.machine` (the literal step for the corrected relation and `StateOKMX`). Counterpart:
none (the `.machine` encoding of literals). -/
theorem argSpecN_litSmall {P : List ConstantInfo} (hG : Trav.M.CoreEnvM E B P decls view cfg)
    (hm : cfg.nat = .machine) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} (j : Nat) {k : Nat}
    (hk : k ≤ machineMaxLiteral) :
    ArgSpecN E B view cfg decls lps Γ Δ tc (j + 2) (.lit (.natVal k)) := by
  intro t he ht st ps r st' ps' hctx hok hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  have hm' : tc.config.nat = .machine := by rw [hctx.config]; exact hm
  obtain ⟨rfl, rfl, rfl⟩ := Machine.Trav.visitLiteral_small_run hm' hk hrun
  exact ⟨.litSmall hk, .prim, hok, LenvExt.refl, Nat.le_refl _⟩

end

end EraseProof.Machine.Iface4
