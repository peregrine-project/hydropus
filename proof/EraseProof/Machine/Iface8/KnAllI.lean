import EraseProof.Machine.Iface8.FrameE
import EraseProof.Machine.Iface8.KnAllE
import EraseProof.Machine.Iface7.KnRec

/-!
# `KnI` at every run of `visitExpr` from `HMutE`

`KnI` is the invariant for distinct kernames (`Iface7/KnFrame.lean`), and `HMutE` says that
`visitMutual` keeps it at the emitted constants (`KnAllE.lean`). `InvIn.visitExpr_allKI` is the
induction on the fuel of `visitExpr`: on a closure with `CoreEnvM`, every run keeps `KnI` when the
constant-application arm does at the terms whose head is neither a theorem nor an
inductive of the closure (the oracle's facts at the dispatch, `InvIn.visitExpr_succI`).
`InvIn.visitConstE` is the constant step `visitConst` from
`HMutE` at an emitted constant that is no theorem and not `Nat.rec`. `InvIn.visitConstAppE`
is the dispatch of `visitConstApp` whose constant step knows that the head is no constructor and no
recursor; `InvIn.visitConst_ofHeads` and `InvIn.visitConstApp_ofE` give that step from `HMutE` at
the heads that the dispatch of `visitExpr` passes (no theorem, no inductive), on a closure without
quotient constants (`visitMutual_none` at a head outside the closure). The sub-arms reach
`visitConst` only at `Nat.add` (`InvIn.visitConstructorKA`, `InvIn.visitConst_natAdd`) and at a
recursor that stays a constant, which takes the axiom branch (`InvIn.visitRecKA`,
`InvIn.visitConst_rec`). `InvIn.visitExpr_allKE` assembles them: every run of `visitExpr` keeps
`KnI` from `HMutE`; `noShadow_of_mutE` gives `NoShadow` of the eraser's output. Both are for a
closure without quotient constants whose `Nat.rec` emits no λ□
constant, whose `Nat.add` emits one and whose recursors' kernames are no block names.

Counterpart: the induction of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`).
-/

open Lean Erasure EraseProof AsmNat

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Iface7 EraseProof.Machine.Trav TravFrame

section
variable {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}

/-- **The constant step from `HMutE`**: `visitConst` keeps `KnI` at an emitted constant of the
closure that is no theorem and not `Nat.rec`, when the runs of `visitExpr` below its fuel do.
Counterpart: the `tConst` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitConstE (hmut : HMutE decls view cfg) {j : Nat}
    (ih : ∀ k ≤ j, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) k x))
    {c : Name} {us : List Level} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true) (hth : IsThm ci = false) (hnr : c ≠ ``Nat.rec) :
    InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (Erasure.visitConst (m := PureM) j (.const c us)) :=
  InvIn.visitConstI fun i hi st tc ps st' ps' hC hs hn hv =>
    hmut i (fun k hk => ih k (by omega)) c ci hci hem hth hnr st tc ps st' ps' hC hs hn hv

end

section
variable {pc : PureCtx}

/-- **The fuel induction of `KnI` with the oracle's facts at the heads**: every run of `visitExpr`
keeps `KnI` when the constant-application arm does at the terms whose head is neither a theorem
nor an inductive of the closure (`hCA`), on a closure with `CoreEnvM`. The proof
uses the dispatch `InvIn.visitExpr_succI`. Counterpart: the induction of MetaRocq's
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitExpr_allKI {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {σ : EvalEnv}
    (hG : EraseProof.Machine.Trav.M.CoreEnvM E B P pc.decls view cfg) (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hCA : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) →
      ∀ e, TravFrame.NoThmHead pc.decls e → NoIndHead pc.decls e →
        InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.visitConstApp (m := PureM) m e)) :
    ∀ n x, InvIn pc (fun tc => tc.config = cfg) (KnI σ) (visitExpr (m := PureM) n x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact fun _ => InvIn.visitExpr_zero
    | succ n =>
      intro e
      have happ : TravFrame.NoThmHead pc.decls e → NoIndHead pc.decls e →
          InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.visitApp (m := PureM) n e) := by
        intro hth hind
        cases n with
        | zero => exact InvIn.visitApp_zero
        | succ m =>
          by_cases hc : ∃ c us, e.getAppFn = .const c us
          · obtain ⟨c, us, hc⟩ := hc
            exact InvIn.visitApp_constT hc (hCA m (fun j hj => ih j (by omega)) e hth hind)
          · refine InvIn.visitApp_headT (fun c us h => hc ⟨c, us, h⟩) (ih m (by omega) _) ?_
            intro t args
            cases m with
            | zero => exact InvIn.visitAppArgs_zero
            | succ k => exact InvIn.visitAppArgs fun a _ => ih k (by omega) a
      refine InvIn.visitExpr_succI hG (fun _ _ _ => happ) (fun _ _ _ => happ) ?_ ?_ ?_ ?_ ?_
      · intro s i b _
        cases n with
        | zero => exact InvIn.visitProj_zero
        | succ m => exact InvIn.visitProj hdecls hirr hext hbn hIB (ih m (by omega) b)
      · intro d b _
        exact ih n (by omega) b
      · rintro x A b bi rfl
        cases n with
        | zero => exact InvIn.visitLambda_zero
        | succ m => exact InvIn.visitLambda fun y => ih m (by omega) _
      · rintro x A v b nd rfl
        cases n with
        | zero => exact InvIn.visitLet_zero
        | succ m => exact InvIn.visitLet (ih m (by omega) v) fun y => ih m (by omega) _
      · intro l _
        cases n with
        | zero => exact InvIn.visitLiteral_zero
        | succ m => exact InvIn.visitLiteral hnat fun k => ih m (by omega) _

end

section
variable {pc : PureCtx}

/-- **The dispatch of an application whose head is a constant, with the lookup passed to the
constant step**: `visitConstApp` keeps `I` when its sub-arms do. The recursor sub-arm receives the
lookup, and the constant step `visitConst` may use that the head is no constructor, no recursor and,
if a quotient constant, the type `Quot` or `Quot.ind` (one arm per constructor of the lookup).
Counterpart: none. -/
theorem InvIn.visitConstAppE {cfg : ErasureConfig} {I : ErasureState → Prop} {m : Nat} {e : Lean.Expr}
    {c : Name} {us : List Level} (hhead : e.getAppFn = .const c us)
    (hcases : ∀ ci args,
      InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitCases (m := PureM) m ci args))
    (hctor : ∀ args,
      InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitConstructor (m := PureM) m c args))
    (hrec : ∀ r, findConst pc.decls c = some (.recInfo r) →
      InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitRec (m := PureM) m r e))
    (hconst : (∀ v, findConst pc.decls c ≠ some (.ctorInfo v)) →
      (∀ r, findConst pc.decls c ≠ some (.recInfo r)) →
      (∀ q, findConst pc.decls c = some (.quotInfo q) → q.kind = .type ∨ q.kind = .ind) →
      InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitConst (m := PureM) m (.const c us)))
    (hV : ∀ a, InvIn pc (fun tc => tc.config = cfg) I (visitExpr (m := PureM) m a))
    (hA : ∀ t args, InvIn pc (fun tc => tc.config = cfg) I
      (Erasure.visitAppArgs (m := PureM) m t args)) :
    InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitConstApp (m := PureM) (m + 1) e) := by
  rw [Erasure.visitConstApp, FrameM.withApp_eq, hhead]
  dsimp only
  refine InvIn.bind InvIn.liftM fun o₁ => ?_
  split
  · exact InvIn.withAppEtaToMinArity (k := fun _ args => _) fun args => hcases _ _
  · refine InvIn.bind_run InvIn.liftM fun o₂ ho₂ => ?_
    obtain ⟨st₂, tc₂, ps₂, st₂', ps₂', -, hg₂⟩ := ho₂
    obtain ⟨-, ps₃, ps₃', h₃⟩ := EraseProof.Machine.RunsP.liftM ⟨ps₂, ps₂', hg₂⟩
    cases h₃
    split
    · exact InvIn.withAppEtaToMinArity (k := fun _ args => _) fun args => hctor _
    · rename_i hno
      have hnc : ∀ v, findConst pc.decls c ≠ some (.ctorInfo v) := fun v h =>
        hno _ (by unfold Erasure.ctorArity?; rw [h])
      refine InvIn.bind_run InvIn.liftM fun o ho => ?_
      obtain ⟨st, tc, ps, st', ps', -, hg⟩ := ho
      obtain ⟨-, rfl⟩ := RunsP.findConst ⟨ps, ps', hg⟩
      have hk : (∀ r, findConst pc.decls c ≠ some (.recInfo r)) →
          (∀ q, findConst pc.decls c = some (.quotInfo q) → q.kind = .type ∨ q.kind = .ind) →
          InvIn pc (fun tc => tc.config = cfg) I (visitConst (m := PureM) m (.const c us) >>=
            fun t => Erasure.visitAppArgs (m := PureM) m t (e.withApp fun _ as => as)) :=
        fun h1 h2 => InvIn.bind (hconst hnc h1 h2) fun t => hA t _
      rcases hf : findConst pc.decls c with _ | ci
      · exact hk (fun r h => by rw [hf] at h; cases h) (fun q h => by rw [hf] at h; cases h)
      · cases ci with
        | axiomInfo v =>
          exact hk (fun r h => by rw [hf] at h; cases h) (fun q h => by rw [hf] at h; cases h)
        | defnInfo v =>
          exact hk (fun r h => by rw [hf] at h; cases h) (fun q h => by rw [hf] at h; cases h)
        | thmInfo v =>
          exact hk (fun r h => by rw [hf] at h; cases h) (fun q h => by rw [hf] at h; cases h)
        | opaqueInfo v =>
          exact hk (fun r h => by rw [hf] at h; cases h) (fun q h => by rw [hf] at h; cases h)
        | inductInfo v =>
          exact hk (fun r h => by rw [hf] at h; cases h) (fun q h => by rw [hf] at h; cases h)
        | ctorInfo v =>
          exact hk (fun r h => by rw [hf] at h; cases h) (fun q h => by rw [hf] at h; cases h)
        | recInfo r => exact hrec r hf
        | quotInfo q =>
          rcases q with ⟨⟨name, lps, type⟩, kind⟩
          cases kind with
          | type =>
            exact hk (fun r h => by rw [hf] at h; cases h)
              (fun q h => by rw [hf] at h; cases h; exact .inl rfl)
          | ind =>
            exact hk (fun r h => by rw [hf] at h; cases h)
              (fun q h => by rw [hf] at h; cases h; exact .inr rfl)
          | ctor =>
            exact InvIn.withAppEtaToMinArity (k := fun _ args => _) fun args =>
              InvIn.bind (InvIn.getOrFail _ _) fun a => InvIn.bind (hV a) fun t => hA t _
          | lift =>
            exact InvIn.withAppEtaToMinArity (k := fun _ args => _) fun args =>
              InvIn.bind (InvIn.getOrFail _ _) fun a => InvIn.bind (hV a) fun t => hA t _

end

section
variable {pc : PureCtx}

/-- `visitMutual` fails at a constant that is not in the closure. -/
theorem visitMutual_none {i : Nat} {c : Name} (hc : findConst pc.decls c = none)
    {st : ErasureState} {tc : TravCtx} {ps : PureState} {st' : ErasureState} {ps' : PureState}
    (h : (visitMutual (m := PureM) i c).runPure st tc pc ps = .ok (((), st'), ps')) : False := by
  cases i with
  | zero => rw [Erasure.visitMutual] at h; cases h
  | succ i =>
    rw [Erasure.visitMutual, runPure_read_bind, runPure_bind] at h
    obtain ⟨⟨⟨o, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨-, ps₀, ps₀', h1'⟩ := EraseProof.Machine.RunsP.liftM (tc := tc) (pc := pc) ⟨_, _, h1⟩
    have ho : o = none := by
      have h1'' : Except.ok ((findConst pc.decls c).map fun ci => match ci, preDef? pc.view tc.config ci with
          | .defnInfo d, some pre => .defnInfo { d with value := pre }
          | ci, _ => ci, ps₀) = Except.ok (o, ps₀') := h1'
      rw [hc] at h1''
      cases h1''
      rfl
    subst ho
    rw [runPure_bind] at h2
    obtain ⟨⟨⟨ci, st₂⟩, ps₂⟩, h3, -⟩ := OracleWhnf.ok_of_bind h2
    obtain ⟨-, h4⟩ := RegisterInd.HT.getOrFail (tc := tc) (pc := pc) (I := fun _ => True)
      (none : Option ConstantInfo) _ st₁ ps₁ ci st₂ ps₂ trivial h3
    cases h4

end

section
variable {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}

/-- **The constant step at a head of the dispatch, from `HMutE`**: at the head `c` of a term whose
head is neither a theorem nor an inductive of the closure (`InvIn.visitExpr_succI`), and that is
no constructor and no recursor (`InvIn.visitConstAppE`), `visitConst` keeps `KnI`, on a closure
without quotient constants whose `Nat.rec` emits no λ□ constant: the head is an axiom, a definition
or an opaque constant (`InvIn.visitConstE`), or no constant of the closure (`visitMutual_none`).
Counterpart: the `tConst` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitConst_ofHeads (hmut : HMutE decls view cfg) {j : Nat}
    (ih : ∀ k ≤ j, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) k x))
    (hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q))
    (hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false)
    {e : Lean.Expr} {c : Name} {us : List Level} (hhead : e.getAppFn = .const c us)
    (hth : TravFrame.NoThmHead decls e) (hind : NoIndHead decls e)
    (hnc : ∀ v, findConst decls c ≠ some (.ctorInfo v))
    (hnr : ∀ r, findConst decls c ≠ some (.recInfo r)) :
    InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (Erasure.visitConst (m := PureM) j (.const c us)) := by
  have hE : ∀ ci, findConst decls c = some ci → EmitsConst ci = true → IsThm ci = false →
      InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
        (Erasure.visitConst (m := PureM) j (.const c us)) := by
    intro ci hf hem hit
    have hci : findDecl decls c = some ci := hf
    refine InvIn.visitConstE hmut ih hci hem hit fun hc => ?_
    subst hc
    rw [hNr _ hci] at hem
    cases hem
  rcases hf : findConst decls c with _ | ci
  · exact InvIn.visitConstI fun i _ st tc ps st' ps' _ _ _ hv =>
      (visitMutual_none (pc := ⟨decls, view⟩) hf hv).elim
  · cases ci with
    | axiomInfo v => exact hE _ hf rfl rfl
    | defnInfo v => exact hE _ hf rfl rfl
    | opaqueInfo v => exact hE _ hf rfl rfl
    | thmInfo v => exact absurd hf (hth c us v hhead)
    | inductInfo v => exact absurd hf (hind c us v hhead)
    | ctorInfo v => exact absurd hf (hnc v)
    | recInfo r => exact absurd hf (hnr r)
    | quotInfo q => exact absurd hf (hnq c q)

/-- **The constant-application arm from `HMutE`**: `InvIn.visitConstAppE` with the constant step
`InvIn.visitConst_ofHeads`; the sub-arms `visitCases`, `visitConstructor` and `visitRec` and the
runs of `visitExpr` and `visitAppArgs` at the fuel below remain premises. Counterpart: none. -/
theorem InvIn.visitConstApp_ofE (hmut : HMutE decls view cfg) {j : Nat}
    (ih : ∀ k ≤ j, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) k x))
    (hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q))
    (hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false)
    {e : Lean.Expr} {c : Name} {us : List Level} (hhead : e.getAppFn = .const c us)
    (hth : TravFrame.NoThmHead decls e) (hind : NoIndHead decls e)
    (hcases : ∀ ci args, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (Erasure.visitCases (m := PureM) j ci args))
    (hctor : ∀ args, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (Erasure.visitConstructor (m := PureM) j c args))
    (hrec : ∀ r, findConst decls c = some (.recInfo r) → InvIn ⟨decls, view⟩
      (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (Erasure.visitRec (m := PureM) j r e))
    (hA : ∀ t args, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (Erasure.visitAppArgs (m := PureM) j t args)) :
    InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (Erasure.visitConstApp (m := PureM) (j + 1) e) :=
  InvIn.visitConstAppE hhead hcases hctor hrec
    (fun hnc hnr _ => InvIn.visitConst_ofHeads hmut ih hnq hNr hhead hth hind hnc hnr)
    (ih j (Nat.le_refl _)) hA

end

section
variable {pc : PureCtx}

open EraseProof.Machine.Iface4 EraseProof.Machine.Iface5 in
/-- **The constructor sub-arm keeps `KnI` with the constant step at `Nat.add` only**: `Nat.add` is the
one constant that `visitConstructor` passes to `visitConst` (the successor under `nat := .machine`).
The arguments' fold and the literal step are premises too. Counterpart: the
`tConstruct` case of MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitConstructorKA {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat} {c : Name}
    {args : Array Lean.Expr} (hdecls : pc.decls = σ.decls)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hA : ∀ t (args : Array Lean.Expr), InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitAppArgs (m := PureM) fuel t args))
    (hLit : ∀ l, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitLiteral (m := PureM) fuel l))
    (hconst : ∀ us, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitConst (m := PureM) fuel (.const ``Nat.add us))) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitConstructor (m := PureM) (fuel + 1) c args) := by
  rw [Erasure.visitConstructor]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact InvIn.panicK
    | exact hA _ _
    | exact InvIn.liftM
    | exact InvIn.getOrFail _ _
    | exact hconst _
    | exact hLit _
    | refine InvIn.bind_run InvIn.getConstK fun _ _ => ?_
    | refine InvIn.read_bind fun _ _ => ?_
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
    | split
  obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
    (Erasure.getConst (m := PureM) _).runPure st tc pc ps =
      Except.ok ((ConstantInfo.inductInfo _, st'), ps')›
  have hfc := (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2
  rw [hdecls] at hfc
  have key : ∀ {n : Name} {iv : InductiveVal}, findDecl σ.decls n = some (.inductInfo iv) →
      findDecl σ.decls iv.name = some (.inductInfo iv) := by
    intro n iv h
    have hn : iv.name = n := (findDecl_eq_some h).2
    rw [hn]
    exact h
  exact InvIn.register_inductiveB hdecls hirr hext hbn hIB (key hfc)

end

section
variable {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}

/-- **The constant step at `Nat.add` from `HMutE`**, on a closure whose `Nat.add`, if any, emits a
λ□ constant and is no theorem. Counterpart: the `tConst` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitConst_natAdd (hmut : HMutE decls view cfg) {j : Nat}
    (ih : ∀ k ≤ j, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) k x))
    (hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false)
    (us : List Level) :
    InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (Erasure.visitConst (m := PureM) j (.const ``Nat.add us)) := by
  rcases hf : findDecl decls ``Nat.add with _ | ci
  · exact InvIn.visitConstI fun i _ st tc ps st' ps' _ _ _ hv =>
      (visitMutual_none (pc := ⟨decls, view⟩) hf hv).elim
  · exact InvIn.visitConstE hmut ih hf (hadd ci hf).1 (hadd ci hf).2 (by decide)

end

section
variable {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}

/-- A recursor of the closure takes the axiom branch of `visitMutual` (`ConstantInfo.all` of a
recursor is its own name). Counterpart: none. -/
theorem axBranch_of_rec {c : Name} {r : RecursorVal} (hci : findDecl decls c = some (.recInfo r)) :
    Iface6.AxBranch ⟨decls, view⟩ cfg c := by
  intro ci' ps ps' h
  rw [Iface6.declInfo?_run] at h
  have h' : (findConst decls c).map (Iface6.declInfoOf view cfg) = some ci' := by
    injection h with h
    injection h with h
  rw [show findConst decls c = findDecl decls c from rfl, hci] at h'
  cases h'
  have hd : Iface6.declInfoOf view cfg (.recInfo r) = .recInfo r := by
    unfold Iface6.declInfoOf
    cases preDef? view cfg (.recInfo r) <;> rfl
  rw [hd]
  exact ⟨rfl, .inl rfl⟩

/-- **The constant step at a recursor that stays a constant**: `visitConst` at a recursor of the
closure whose kername is no block name keeps `KnI` (the axiom branch
`InvIn.visitMutual_axiomK`). Counterpart: the `tConst` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitConst_rec (hinj : KernameInj decls) {j : Nat} {c : Name} {us : List Level}
    {r : RecursorVal} (hci : findDecl decls c = some (.recInfo r))
    (hnb : KnNotBlock (evalEnvOf view cfg decls) c) :
    InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (Erasure.visitConst (m := PureM) j (.const c us)) := by
  refine InvIn.visitConstI fun i _ st tc ps st' ps' hC hs _ hv => ?_
  cases i with
  | zero => rw [Erasure.visitMutual] at hv; cases hv
  | succ i =>
    exact InvIn.visitMutual_axiomK (σ := evalEnvOf view cfg decls) hinj (axBranch_of_rec hci)
      (by show (findDecl decls c).isSome = true; rw [hci]; rfl) hnb
      (regAlone_of_axBranch (pc := ⟨decls, view⟩) (cfg := cfg) rfl (axBranch_of_rec hci)) st tc ps () st' ps' hC hs hv

end

section
variable {pc : PureCtx}

-- The proof follows `visitRec`'s body step by step, which needs a larger heartbeat bound.
open EraseProof.Machine.Iface4 EraseProof.Machine.Iface5 Middle.LBoxNat in
set_option maxHeartbeats 4000000 in
/-- **The recursor sub-arm keeps `KnI` with the constant step at the head only**: the head of
the application is the one term that `visitRec` passes to `visitConst` (a recursor that stays a
constant). The runs of `visitExpr` and the arguments' fold are premises too. Counterpart: none. -/
theorem InvIn.visitRecKA {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat} {r : RecursorVal}
    {e : Lean.Expr}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls) (hinj : KernameInj σ.decls)
    (hbeq : (findDecl σ.decls ``Nat.beq).isSome) (hbeqB : KnNotBlock σ ``Nat.beq)
    (hsub : (findDecl σ.decls ``Nat.sub).isSome) (hsubB : KnNotBlock σ ``Nat.sub)
    (hr : (findDecl σ.decls r.name).isSome)
    (hV : ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ) (visitExpr (m := PureM) fuel x))
    (hA : ∀ t (args : Array Lean.Expr), InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitAppArgs (m := PureM) fuel t args))
    (hconst : InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitConst (m := PureM) fuel e.getAppFn)) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.visitRec (m := PureM) (fuel + 1) r e) := by
  rw [Erasure.visitRec]
  refine ResIn.toInvIn (P := fun _ : LBTerm => True) ?_
  refine ResIn.bind (Pa := fun ivs : List InductiveVal =>
    ∀ iv ∈ ivs, findDecl σ.decls iv.name = some (.inductInfo iv)) ?_ fun ivs hivs => ?_
  · refine ResIn.mapM_all fun t _ => ?_
    intro st tc ps a st' ps' _ hs hrun
    obtain ⟨hf, rfl⟩ := findDecl_ind_of_getConstRun hdecls ⟨ps, ps', hrun⟩
    exact ⟨hf, hs⟩
  refine ResIn.of_invIn ?_ fun _ => trivial
  repeat' with_reducible_and_instances first
    | exact hV _
    | exact hA _ _
    | exact hconst
    | exact InvIn.ensureNatRecMachineK hdecls hirr hext hbn hIB hinj hbeq hbeqB hsub hsubB hr
    | exact InvIn.register_inductiveB hdecls hirr hext hbn hIB (hivs _ ‹_›)
    | exact InvIn.getConstK
    | exact InvIn.getOrFail _ _
    | exact InvIn.liftM
    | exact InvIn.pure _
    | refine InvIn.withAppEtaToMinArity (k := fun _ args => _) fun args => ?_
    | refine InvIn.forIn_list (fun _ _ _ => ?_) _
    | refine InvIn.mapM_list (fun _ => ?_) _
    | refine InvIn.read_bind fun _ _ => ?_
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
    | split
    | rw [FrameM.withApp_eq]
    | dsimp only

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
  {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}

open EraseProof.Machine.Iface4 EraseProof.Machine.Iface5 in
/-- **Every run of `visitExpr` keeps `KnI`, from `HMutE`**, on a
closure with `CoreEnvM` and without quotient constants, whose `Nat.rec` emits no λ□ constant,
whose `Nat.add` (if any) emits one and is no theorem, and whose recursors' kernames are no block
names. The proof uses the fuel induction `InvIn.visitExpr_allKI`, the constant-application arm
`InvIn.visitConstApp_ofE`, the constructor sub-arm `InvIn.visitConstructorKA` with
`InvIn.visitConst_natAdd`, the recursor sub-arm `InvIn.visitRecKA` with `InvIn.visitConst_rec`,
and the cases sub-arm `InvIn.visitCasesAllK`. Counterpart: the induction of MetaRocq's
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitExpr_allKE (hG : EraseProof.Machine.Trav.M.CoreEnvM E B P decls view cfg)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hbn : BlockNamesInj decls) (hIB : IndBlocksOK decls) (hinj : KernameInj decls)
    (hB : ∀ ci, findDecl decls ``Bool = some ci → ∃ iv, ci = .inductInfo iv)
    (hbeq : (findDecl decls ``Nat.beq).isSome)
    (hbeqB : KnNotBlock (evalEnvOf view cfg decls) ``Nat.beq)
    (hsub : (findDecl decls ``Nat.sub).isSome)
    (hsubB : KnNotBlock (evalEnvOf view cfg decls) ``Nat.sub)
    (hmut : HMutE decls view cfg)
    (hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q))
    (hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false)
    (hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false)
    (hrnb : ∀ c r, findDecl decls c = some (.recInfo r) → KnNotBlock (evalEnvOf view cfg decls) c) :
    ∀ n x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (visitExpr (m := PureM) n x) := by
  have hA : ∀ m, (∀ j ≤ m, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) → ∀ t (args : Array Lean.Expr),
        InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
          (Erasure.visitAppArgs (m := PureM) m t args) := by
    intro m ih t args
    cases m with
    | zero => exact InvIn.visitAppArgs_zero
    | succ i => exact InvIn.visitAppArgs fun a _ => ih i (by omega) a
  have hctor : ∀ m, (∀ j ≤ m, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) → ∀ c args,
        InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
          (Erasure.visitConstructor (m := PureM) m c args) := by
    intro m ih c args
    cases m with
    | zero => exact InvIn.visitConstructor_zero
    | succ k =>
      refine InvIn.visitConstructorKA (σ := evalEnvOf view cfg decls) rfl hirr hext hbn hIB
        (hA k fun j hj => ih j (by omega)) (fun l => ?_)
        (InvIn.visitConst_natAdd hmut (fun j hj => ih j (by omega)) hadd)
      cases k with
      | zero => exact InvIn.visitLiteral_zero
      | succ i => exact InvIn.visitLiteral hnat fun n => ih i (by omega) _
  have hcases := InvIn.visitCasesAllK (pc := ⟨decls, view⟩) (cfg := cfg)
    (σ := evalEnvOf view cfg decls) rfl hirr hext hbn hIB hB
  refine InvIn.visitExpr_allKI (pc := ⟨decls, view⟩) hG hnat rfl hirr hext hbn hIB
    fun m ih e hth hind => ?_
  cases m with
  | zero => exact InvIn.visitConstApp_zero
  | succ j =>
    by_cases hc : ∃ c us, e.getAppFn = .const c us
    · obtain ⟨c, us, hc⟩ := hc
      have ih' : ∀ i ≤ j, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
          (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) i x) := fun i hi => ih i (by omega)
      refine InvIn.visitConstApp_ofE hmut ih' hnq hNr hc hth hind (hcases j ih') (hctor j ih' c)
        (fun r hr => ?_) (hA j ih')
      cases j with
      | zero => rw [Erasure.visitRec]; exact InvIn.liftM
      | succ k =>
        have ihk : ∀ i ≤ k, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
            (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) i x) :=
          fun i hi => ih i (by omega)
        have hr' : findDecl decls c = some (.recInfo r) := hr
        have hn : r.name = c := (findDecl_eq_some hr').2
        refine InvIn.visitRecKA (σ := evalEnvOf view cfg decls) rfl hirr hext hbn hIB hinj hbeq
          hbeqB hsub hsubB (by show (findDecl decls r.name).isSome = true; rw [hn, hr']; rfl)
          (ih k (by omega)) (hA k ihk) ?_
        rw [hc]
        exact InvIn.visitConst_rec hinj hr' (hrnb c r hr')
    · rw [Erasure.visitConstApp, FrameM.withApp_eq]
      split
      · rename_i heq
        exact absurd ⟨_, _, heq⟩ hc
      · intro st tc ps r st' ps' _ hs hr
        unfold panicWithPosWithDecl _root_.panic _root_.panicCore at hr
        cases hr
        exact hs

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
  {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}

open EraseProof.Machine.Iface4 EraseProof.Machine.Iface5 EraseProof.Machine.Trav.M in
/-- **`NoShadow` of the eraser's output from `HMutE`**, by `InvIn.visitExpr_allKE`.
Counterpart: MetaRocq's `fresh_global` (`MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_of_mutE {e : Lean.Expr} (hG : CoreEnvM E B P decls view cfg)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hm : cfg.nat = .machine) (hpa : cfg.extern = .preferAxiom)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    (hbeq : (findDecl decls ``Nat.beq).isSome)
    (hbeqB : KnNotBlock (evalEnvOf view cfg decls) ``Nat.beq)
    (hsub : (findDecl decls ``Nat.sub).isSome)
    (hsubB : KnNotBlock (evalEnvOf view cfg decls) ``Nat.sub)
    (hmut : HMutE decls view cfg)
    (hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q))
    (hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false)
    (hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false)
    (hrnb : ∀ c r, findDecl decls c = some (.recInfo r) → KnNotBlock (evalEnvOf view cfg decls) c) :
    ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
      ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv := by
  have hext : ∀ cn cv, findDecl (evalEnvOf view cfg decls).decls cn = some (.ctorInfo cv) →
      cfg.1 = .preferAxiom → view.isExtern cn = false := by
    intro cn cv hc hcfg
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  exact noShadow_of_invIn hG hinj hax hm hpa hirr
    (InvIn.visitExpr_allKE hG hm hirr hext hG.bn (indBlocksOK_of hG.prog hG.sub) hinj
      (boolInd_of_boolDecl hbd) hbeq hbeqB hsub hsubB hmut hnq hNr hadd hrnb travFuel e)

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
  {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}

open EraseProof.Machine.Trav.M Steps EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 in
/-- **`NoShadow` of the eraser's output from the facts of the bundles** (the premise `hns`):
`noShadow_of_mutE` with `HMutE` from `hMutE_of`, on a closure without quotient constants whose
`Nat.rec` emits no λ□ constant, whose `Nat.add` emits one and is no theorem, and whose recursors'
kernames are no block names. Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_of_factsE {e : Lean.Expr} (hG : CoreEnvM E B P decls view cfg)
    {Q : Lean.Expr → Prop} (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hm : cfg.nat = .machine) (hpa : cfg.extern = .preferAxiom)
    (hirr : cfg.remove_irrel_constr_args = false) (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    (hbeq : (findDecl decls ``Nat.beq).isSome)
    (hbeqB : KnNotBlock (evalEnvOf view cfg decls) ``Nat.beq)
    (hsub : (findDecl decls ``Nat.sub).isSome)
    (hsubB : KnNotBlock (evalEnvOf view cfg decls) ``Nat.sub)
    (hnq : ∀ n q, findConst decls n ≠ some (.quotInfo q))
    (hNr : ∀ ci, findDecl decls ``Nat.rec = some ci → EmitsConst ci = false)
    (hadd : ∀ ci, findDecl decls ``Nat.add = some ci → EmitsConst ci = true ∧ IsThm ci = false)
    (hrnb : ∀ c r, findDecl decls c = some (.recInfo r) → KnNotBlock (evalEnvOf view cfg decls) c) :
    ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
      ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv :=
  noShadow_of_mutE hG hinj hax hm hpa hirr hbd hbeq hbeqB hsub hsubB
    (hMutE_of hG hM hinj hm hirr hrax hall hint hdum0) hnq hNr hadd hrnb

end

end EraseProof.Machine.Iface8
