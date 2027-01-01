import EraseProof.Machine.Iface6.ArmsG

/-!
# The arms of `visitExpr` at fuel `0` and the closure conditions

`RegIn.visitExpr_stepB` combines the registration frames of the arms of `visitExpr`
(`RegIn.visitExpr_succ`, `visitLambda`, `visitLet`, `visitProj`, `visitLiteral`, the fuel-generic
`RegIn.visitAppG`, `visitConstAppG`, `visitConstructorG`, `visitRecG`, `visitCasesG`,
`visitCasesOnG`) into one step: for a term predicate `B` with the closure conditions
of the traversal (`TermClosed`: the subterms the arms visit, the openings, the terms the arms
build), if every run of `visitExpr` at the fuels up to `n` on a term of `B` registers only
constants of `S`, and so does the constant step (`visitConst`) on a constant of `B`, then so does
every run at `n + 1`.

Counterpart: the induction step of `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`), one case per term constructor.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps TravFrame EraseProof.Machine.Iface5

section
variable {pc : PureCtx} {C : TravCtx → Prop} {S : Name → Prop}

/-! ### The arms at fuel `0` -/

theorem RegIn.visitApp_zero {e : Lean.Expr} :
    RegIn pc C S (Erasure.visitApp (m := PureM) 0 e) := by
  rw [Erasure.visitApp]
  exact RegIn.liftM

theorem RegIn.visitConstApp_zero {e : Lean.Expr} :
    RegIn pc C S (Erasure.visitConstApp (m := PureM) 0 e) := by
  rw [Erasure.visitConstApp]
  exact RegIn.liftM

theorem RegIn.visitProj_zero {s : Name} {i : Nat} {e : Lean.Expr} :
    RegIn pc C S (Erasure.visitProj (m := PureM) 0 s i e) := by
  rw [Erasure.visitProj]
  exact RegIn.liftM

theorem RegIn.visitLambda_zero {e : Lean.Expr} :
    RegIn pc C S (Erasure.visitLambda (m := PureM) 0 e) := by
  rw [Erasure.visitLambda]
  exact RegIn.liftM

theorem RegIn.visitLet_zero {e : Lean.Expr} :
    RegIn pc C S (Erasure.visitLet (m := PureM) 0 e) := by
  rw [Erasure.visitLet]
  exact RegIn.liftM

theorem RegIn.visitLiteral_zero {l : Literal} :
    RegIn pc C S (Erasure.visitLiteral (m := PureM) 0 l) := by
  rw [Erasure.visitLiteral]
  exact RegIn.liftM

theorem RegIn.visitConstructor_zero {c : Name} {args : Array Lean.Expr} :
    RegIn pc C S (Erasure.visitConstructor (m := PureM) 0 c args) := by
  rw [Erasure.visitConstructor]
  exact RegIn.liftM

theorem RegIn.visitRec_zero {r : RecursorVal} {e : Lean.Expr} :
    RegIn pc C S (Erasure.visitRec (m := PureM) 0 r e) := by
  rw [Erasure.visitRec]
  exact RegIn.liftM

/-- The head of an application spine satisfies every predicate closed under taking the function
of an application. -/
theorem getAppFn_of {B : Lean.Expr → Prop} (happ : ∀ f a, B (.app f a) → B f ∧ B a) :
    ∀ e, B e → B e.getAppFn
  | .app f a, h => getAppFn_of happ f (happ f a h).1
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const _ _, h | .lam _ _ _ _, h
  | .forallE _ _ _ _, h | .letE _ _ _ _ _, h | .lit _, h | .mdata _ _, h | .proj _ _ _, h => h

/-- **The application arm at every positive fuel** (`visitApp`,
`LeanToLambdaBox/Erasure.lean:1111`): a constant head goes to `visitConstApp` at the fuel below,
another head is visited and applied to the spine's arguments (`visitAppArgs`). -/
theorem RegIn.visitAppG {k : Nat} {e : Lean.Expr} {Q : Lean.Expr → Prop}
    (hQ0 : Q (mkSort .zero)) (hsp : FrameM.SpineArgs Q e)
    (hca : ∀ c us, e.getAppFn = .const c us → RegIn pc C S (Erasure.visitConstApp (m := PureM) k e))
    (hf : RegIn pc C S (visitExpr (m := PureM) k e.getAppFn))
    (hAA : ∀ f (xs : Array Lean.Expr), (∀ a ∈ xs, Q a) →
      RegIn pc C S (Erasure.visitAppArgs (m := PureM) k f xs)) :
    RegIn pc C S (Erasure.visitApp (m := PureM) (k + 1) e) := by
  rw [Erasure.visitApp]
  split
  · rename_i c us h
    exact hca c us h
  · rw [FrameM.withApp_eq]
    exact RegIn.bind hf fun _ => hAA _ _ (FrameM.withApp_args hQ0 hsp)

end

/-! ### The closure conditions and the step -/

/-- **The closure conditions of a term predicate for the frame of the traversal**: the subterms
that the arms of `visitExpr` visit (the function and argument of an application, the structure of
a projection, the body of metadata, the value of a `let`, the bodies opened at a free variable),
the free variables, the sort `Prop` (the default of `withApp`'s arguments), `default`, and the
terms the arms build: the literal `1`, the limb split, `Nat.add` (`Nat.succ` at `.machine`), and the
successor and zero tests of the `Nat` encoding of `visitCasesOn`. A case on `Int` is a case on its
constructors (`ErasureConfig.intCtors`, a premise of the step) and builds no constant. No closure under `Expr.replace` is asked: `replace` is `replaceImpl`, an `opaque`
without equations, and the two sites that call it (the catch-all with a let-bound discriminant,
the index values of `visitAlt`) are excluded by the premises of `RegInD.visitCasesG`. -/
structure TermClosed (B : Lean.Expr → Prop) : Prop where
  app : ∀ f a, B (.app f a) → B f ∧ B a
  proj : ∀ s i b, B (.proj s i b) → B b
  mdata : ∀ d b, B (.mdata d b) → B b
  opn : OpenClosed B
  letv : ∀ x A v b nd, B (.letE x A v b nd) → B v
  letb : ∀ x A v b nd (y : FVarId), B (.letE x A v b nd) →
    B (Backend.instantiate1 (m := PureM) b (.fvar y))
  fvar : ∀ y, B (.fvar y)
  sort0 : B (mkSort .zero)
  dflt : B default
  one : B (.lit (.natVal 1))
  limb : ∀ n, B (natLimbSplit n)
  add : B (.const ``Nat.add List.nil)
  succ : ∀ a y, B a →
    B (.app a (mkAppN (.const ``Nat.sub List.nil) #[.fvar y, .lit (.natVal 1)]))
  beq : ∀ y, B (mkAppN (.const ``Nat.beq List.nil) #[.fvar y, .lit (.natVal 0)])

section
variable {pc : PureCtx} {S : Name → Prop}

/-- **The constant step can reach the constant `c`**: `visitExpr` answers `□` at every spine whose head
is a theorem (`RegIn.visitExpr_thm`), so that a constant to which `visitConst` comes is no theorem of
the declarations, or it is `Nat.add`, which `visitConstructor` builds itself for `Nat.succ`. -/
def ConstVisited (decls : List ConstantInfo) (c : Name) : Prop :=
  c = ``Nat.add ∨ ∀ v, findConst decls c ≠ some (.thmInfo v)

/-- **A run of `visitExpr` on a spine whose head is a theorem registers nothing**: the oracle answers
`true` there (`TravFrame.isErasable_thm`), whatever the context and the state. Counterpart: MetaRocq's
`is_erasableb` at a proof (`MR E/ErasureFunction.v:894`). -/
theorem RegIn.visitExpr_thm {C : TravCtx → Prop} {fuel : Nat} {e : Lean.Expr} {c : Name}
    {us : List Level} {v : TheoremVal} (he : e.getAppFn = .const c us)
    (hc : findConst pc.decls c = some (.thmInfo v)) :
    RegIn pc C S (visitExpr (m := PureM) fuel e) := by
  cases fuel with
  | zero => exact RegIn.visitExpr_zero
  | succ fuel =>
    rw [Erasure.visitExpr.eq_def]
    dsimp only
    refine RegIn.read_bind fun _ _ => RegIn.read_bind fun tc₂ _ => ?_
    refine RegIn.bind_run RegIn.liftM fun b hb => ?_
    have hb' : b = true := by
      obtain ⟨st, tc, ps, st', ps', -, h⟩ := hb
      obtain ⟨-, ps₁, ps₁', h1⟩ := EraseProof.Machine.RunsP.liftM (tc := tc) (pc := pc) ⟨ps, ps', h⟩
      rw [TravFrame.isErasable_run', TravFrame.isErasable_thm he hc] at h1
      cases h1
      rfl
    subst hb'
    exact RegIn.pure _

theorem TermClosed.spine {B : Lean.Expr → Prop} (hB : TermClosed B) {e : Lean.Expr} (he : B e) :
    FrameM.SpineArgs B e :=
  FrameM.spineArgs_of (fun h => hB.app _ _ h) he


/-- **An alternative without index values registers what the run on its opened body registers**
(`RegIn.visitAlt` at `vals = []`, where `visitAlt` does not call `Expr.replace`). -/
theorem RegIn.visitAlt_nil {cfg : ErasureConfig} {k numFields : Nat} {argmask : ConstructorArgMask}
    {e : Lean.Expr} {B : Lean.Expr → Prop} (hB : OpenClosed B) (he : B e)
    (hV : ∀ x, B x → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) k x)) :
    RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitAlt (m := PureM) (k + 1) numFields argmask List.nil e) := by
  rw [Erasure.visitAlt]
  repeat' with_reducible_and_instances first
    | exact RegIn.liftM
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
  refine RegIn.lambdaOrIntroToArity hB numFields e _ _ (fun x ys hx => ?_) he
  dsimp only
  exact RegIn.bind (hV _ hx) fun _ => RegIn.mkAlt

/-- **The step of the fuel induction: every arm of `visitExpr`** (`LeanToLambdaBox/Erasure.lean:1035`).
For a term predicate `B` with the closure conditions of the traversal (`TermClosed`), in the
contexts of a configuration with `nat := .machine`, under the premises of
`RegIn.register_inductive`: if every run of `visitExpr` at a fuel `j ≤ n` on a term of `B`, every
constant step `visitConst j` on a constant of `B` that it can reach (`ConstVisited`: no theorem), and the
`Nat.rec` step `ensureNatRecMachine`
register only constants of `S`, then so does every run of `visitExpr (n + 1)` on a term of `B`.
Counterpart: the induction step of `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitExpr_stepB {cfg : ErasureConfig} {σ : EvalEnv} {B : Lean.Expr → Prop}
    (hB : TermClosed B) (hnat : cfg.nat = .machine) (hint : cfg.intCtors = true)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? pc.decls n = some ci → ∀ iv,
      findConst pc.decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst pc.decls c = some (.ctorInfo cv) →
          (substFields iv.type iv.numParams cv.type).all Option.isNone = true)
    (hnr : ∀ r, RegIn pc (fun tc => tc.config = cfg) S (Erasure.ensureNatRecMachine (m := PureM) r))
    {n : Nat}
    (hV : ∀ j ≤ n, ∀ x, B x → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) j x))
    (hC : ∀ j ≤ n, ∀ c us, B (.const c us) → ConstVisited pc.decls c →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitConst (m := PureM) j (.const c us))) :
    ∀ e, B e → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) (n + 1) e) := by
  -- The runs at every fuel `j ≤ n` of the functions the arms call.
  have hAA : ∀ j ≤ n, ∀ f (xs : Array Lean.Expr), (∀ a ∈ xs, B a) →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitAppArgs (m := PureM) j f xs) := by
    intro j hj f xs hxs
    cases j with
    | zero => exact RegIn.visitAppArgs_zero
    | succ m => exact RegIn.visitAppArgs fun a ha => hV m (by omega) a (hxs a ha)
  have hAlt : ∀ j ≤ n, ∀ k am a, B a →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitAlt (m := PureM) j k am List.nil a) := by
    intro j hj k am a ha
    cases j with
    | zero => exact RegIn.visitAlt_zero
    | succ m => exact RegIn.visitAlt_nil hB.opn ha (hV m (by omega))
  have hLit : ∀ j ≤ n, ∀ l, RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitLiteral (m := PureM) j l) := by
    intro j hj l
    cases j with
    | zero => exact RegIn.visitLiteral_zero
    | succ m => exact RegIn.visitLiteral hnat fun k => hV m (by omega) _ (hB.limb k)
  have hCO : ∀ j ≤ n, ∀ iv ctorAlts dnt, iv.all.Nodup →
      (∀ (c : Name) (k : Nat) (a : Lean.Expr), ctorAlts[c]? = some (k, a) → B a) →
      RegIn pc (fun tc => tc.config = cfg) S
        (Erasure.visitCasesOn (m := PureM) j iv ctorAlts ∅ none dnt) := by
    intro j hj iv ctorAlts dnt hndi hA
    cases j with
    | zero => exact RegIn.visitCasesOn_zero
    | succ m =>
      exact RegIn.visitCasesOnG hdecls hirr hext hndi hbool hA (fun _ _ h => by cases h) hB.succ
        hB.beq hint (fun _ k am a ha => hAlt m (by omega) k am a ha) (hV m (by omega))
  have hCases : ∀ j ≤ n, ∀ d ci (args : Array Lean.Expr), Erasure.casesInfo? pc.decls d = some ci →
      (∀ a ∈ args, B a) →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitCases (m := PureM) j ci args) := by
    intro j hj d ci args hci hargs
    cases j with
    | zero => exact RegIn.visitCases_zero
    | succ m =>
      exact RegIn.visitCasesG hnd (FrameM.casesInfo?_spec hci).2 (hnoidx d ci hci) hargs
        (hV m (by omega)) (hCO m (by omega))
        fun f => hAA m (by omega) _ _ fun a ha => hargs a (FrameM.mem_extract' ha)
  have hCtor : ∀ j ≤ n, ∀ c (args : Array Lean.Expr), (∀ a ∈ args, B a) →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitConstructor (m := PureM) j c args) := by
    intro j hj c args hargs
    cases j with
    | zero => exact RegIn.visitConstructor_zero
    | succ m =>
      exact RegIn.visitConstructorG hdecls hirr hext hnd hargs hB.dflt hB.one
        (hC m (by omega) _ _ hB.add (.inl rfl)) (hLit m (by omega) _) (hAA m (by omega))
  have hRec : ∀ j ≤ n, ∀ r e c us, B e → e.getAppFn = .const c us → ConstVisited pc.decls c →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitRec (m := PureM) j r e) := by
    intro j hj r e c us he hh hvis
    cases j with
    | zero => exact RegIn.visitRec_zero
    | succ m =>
      have hhd : B (.const c us) := hh ▸ getAppFn_of hB.app e he
      refine RegIn.visitRecG hdecls hirr hext hnd hB.sort0 hB.fvar (hB.spine he) (hnr r) ?_
        (hV m (by omega)) (hAA m (by omega))
      rw [hh]
      exact hC m (by omega) c us hhd hvis
  have hApp : ∀ e, B e → TravFrame.NoThmHead pc.decls e →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitApp (m := PureM) n e) := by
    intro e he hnt
    cases n with
    | zero => exact RegIn.visitApp_zero
    | succ k =>
      refine RegIn.visitAppG hB.sort0 (hB.spine he) (fun c us hh => ?_)
        (hV k (by omega) _ (getAppFn_of hB.app e he)) (hAA k (by omega))
      cases k with
      | zero => exact RegIn.visitConstApp_zero
      | succ k =>
        have hhd : B (.const c us) := hh ▸ getAppFn_of hB.app e he
        have hvis : ConstVisited pc.decls c := .inr fun v => hnt c us v hh
        exact RegIn.visitConstAppG hh hB.sort0 hB.fvar (hB.spine he)
          (fun ci args hci => hCases k (by omega) c ci args hci) (hCtor k (by omega) c)
          (fun r => hRec k (by omega) r e c us he hh hvis)
          (hC k (by omega) c us hhd hvis) (hV k (by omega)) (hAA k (by omega))
  intro e he
  by_cases hnt : TravFrame.NoThmHead pc.decls e
  swap
  · simp only [TravFrame.NoThmHead, not_forall, not_not] at hnt
    obtain ⟨c, us, v, hh, hc⟩ := hnt
    exact RegIn.visitExpr_thm hh hc
  refine RegIn.visitExpr_succ (fun f a h => hApp e he hnt) (fun c us h => hApp e he hnt)
    (fun s i b h => ?_) (fun d b h => ?_) (fun x A b bi h => ?_) (fun x A v b nd h => ?_)
    (fun l h => hLit n le_rfl l)
  · subst h
    cases n with
    | zero => exact RegIn.visitProj_zero
    | succ m => exact RegIn.visitProj hdecls hirr hext hnd (hV m (by omega) _ (hB.proj _ _ _ he))
  · subst h
    exact hV n le_rfl _ (hB.mdata _ _ he)
  · subst h
    cases n with
    | zero => exact RegIn.visitLambda_zero
    | succ m => exact RegIn.visitLambda fun y => hV m (by omega) _ (hB.opn.1 _ _ _ _ y he)
  · subst h
    cases n with
    | zero => exact RegIn.visitLet_zero
    | succ m =>
      exact RegIn.visitLet (hV m (by omega) _ (hB.letv _ _ _ _ _ he))
        fun y => hV m (by omega) _ (hB.letb _ _ _ _ _ y he)


/-- `RegInD.visitExpr_allB` at the contexts of a configuration, without a predicate of the fix
variables. -/
theorem RegIn.visitExpr_allB {cfg : ErasureConfig} {σ : EvalEnv} {B : Lean.Expr → Prop}
    (hB : TermClosed B) (hnat : cfg.nat = .machine) (hint : cfg.intCtors = true)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? pc.decls n = some ci → ∀ iv,
      findConst pc.decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst pc.decls c = some (.ctorInfo cv) →
          (substFields iv.type iv.numParams cv.type).all Option.isNone = true)
    (hnr : ∀ r, RegIn pc (fun tc => tc.config = cfg) S (Erasure.ensureNatRecMachine (m := PureM) r))
    (hCstep : ∀ n, (∀ j < n, ∀ x, B x →
        RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) j x)) →
      ∀ c us, B (.const c us) → ConstVisited pc.decls c →
        RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitConst (m := PureM) n (.const c us))) :
    ∀ n x, B x → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) n x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact fun _ _ => RegIn.visitExpr_zero
    | succ n =>
      exact RegIn.visitExpr_stepB hB hnat hint hdecls hirr hext hnd hbool hnoidx hnr
        (fun j hj => ih j (by omega))
        (fun j hj => hCstep j fun i hi => ih i (by omega))

end

end EraseProof.Machine.Iface6
