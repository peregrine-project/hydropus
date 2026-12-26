import EraseProof.Machine.Iface6.Reach

/-!
# The registration frame of `visitExpr`, by induction on the fuel

The arms of `visitExpr` and the fuel induction, at the contexts `tc.config = cfg ∧ D tc.fixvars`
for a configuration and a predicate `D` of the fix variables. The pre-definition runs of
`visitMutual` happen in contexts that bind the constant as a fix variable, and the
pre-definition mentions the constant, which is why `D` is there; `RegIn.visitExpr_allB` is the
instance without `D`. Every `withReader` of the arms updates only `lctx` and `locals`, which keeps
the predicate definitionally.

The run of the function that an arm calls at the fuel below is a hypothesis of the arm's lemma, so
that each lemma holds at every positive fuel: at fuel `1` the hypotheses follow from the failing
runs at fuel `0`.

* `RegInD.visitExpr_stepB`: if the runs at the fuels up to `n` on a term of `B` register only
  constants of `S`, then so do the runs at `n + 1`;
* `RegInD.visitExpr_allB`, `RegIn.visitExpr_allB`: the runs at every fuel.

Counterpart: MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`), one case per
term constructor.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps TravFrame EraseProof.Machine.Iface5

section
variable {pc : PureCtx} {S : Name → Prop}

/-- **`RegIn` at fewer contexts.** -/
theorem RegIn.anti {C C' : TravCtx → Prop} {α : Type} {x : EraseT PureM α} (h : RegIn pc C S x)
    (hC : ∀ tc, C' tc → C tc) : RegIn pc C' S x :=
  fun st tc ps r st' ps' hC' hr => h st tc ps r st' ps' (hC tc hC') hr

/-- `RegIn.register_inductive` at the contexts of `D`. -/
theorem RegInD.register_inductive {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop}
    {σ : EvalEnv} {iv : InductiveVal}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false) (hnd : iv.all.Nodup) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (register_inductive (m := PureM) iv) :=
  RegIn.anti (RegIn.register_inductive hdecls hirr hext hnd) fun _ h => h.1

/-- `forallMonocular` registers what its continuation registers. -/
theorem RegInD.forallMonocular {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {α : Type} {t : Lean.Expr}
    {k : FVarId → Lean.Expr → EraseT PureM α}
    (hk : ∀ y b, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (k y b)) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.forallMonocular (m := PureM) t k) := by
  unfold Erasure.forallMonocular Erasure.withLocalDecl
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | exact hk _ _
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
    | refine RegIn.withReader (C' := fun tc => tc.config = cfg ∧ D tc.fixvars) (fun tc h => h) ?_
    | split

theorem RegInD.withAppEtaToMinArity_go {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {arity : Nat} {f : Lean.Expr}
    {k : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm} {P : Array Lean.Expr → Prop}
    (hP : ∀ args y, P args → P (args.push (.fvar y)))
    (hk : ∀ args, P args → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (k f args)) :
    ∀ (fuel : Nat) (T : Lean.Expr) (args : Array Lean.Expr), P args →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
        (Erasure.withAppEtaToMinArity.go (m := PureM) arity k fuel T f args)
  | 0, _, _, _ => by rw [Erasure.withAppEtaToMinArity.go]; exact RegIn.liftM
  | fuel + 1, T, args, h => by
    rw [Erasure.withAppEtaToMinArity.go]
    refine RegIn.ite (fun _ => hk args h) fun _ => RegInD.forallMonocular fun y b => ?_
    refine RegIn.bind (RegInD.withAppEtaToMinArity_go hP hk fuel b _ (hP args y h)) fun _ => ?_
    unfold Erasure.mkLambda
    exact RegIn.bind RegIn.fvar_to_name fun _ => RegIn.pure _

/-- **`withAppEtaToMinArity` registers what its continuation registers** at the term's head and
arguments: those of the spine (`FrameM.withApp_args`) and the fresh variables of the
η-expansion. -/
theorem RegInD.withAppEtaToMinArity {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {fuel arity : Nat} {e : Lean.Expr}
    {k : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm} {Q : Lean.Expr → Prop}
    (hQ0 : Q (mkSort .zero)) (hQv : ∀ y, Q (.fvar y)) (hsp : FrameM.SpineArgs Q e)
    (hk : ∀ args, (∀ a ∈ args, Q a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (k e.getAppFn args)) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.withAppEtaToMinArity (m := PureM) fuel e arity k) := by
  rw [Erasure.withAppEtaToMinArity]
  repeat' with_reducible_and_instances first
    | exact RegIn.liftM
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
  rw [FrameM.withApp_eq]
  refine RegInD.withAppEtaToMinArity_go (P := fun args => ∀ a ∈ args, Q a) ?_ hk fuel _ _
    (FrameM.withApp_args hQ0 hsp)
  intro args y h a ha
  rcases Array.mem_push.1 ha with ha | rfl
  · exact h a ha
  · exact hQv y

/-- **The λ step registers what the run on the opened body registers** (`visitLambda`,
`LeanToLambdaBox/Erasure.lean:1080`). Counterpart: the `tLambda` case of MetaRocq's
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegInD.visitLambda {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {fuel : Nat} {x : Name} {A b : Lean.Expr}
    {bi : BinderInfo}
    (hV : ∀ y : FVarId, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (visitExpr (m := PureM) fuel (Backend.instantiate1 (m := PureM) b (.fvar y)))) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitLambda (m := PureM) (fuel + 1) (.lam x A b bi)) := by
  rw [Erasure.visitLambda]
  unfold Erasure.lambdaMonocular Erasure.withLocalDecl Erasure.mkLambda
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | exact hV _
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.withReader (C' := fun tc => tc.config = cfg ∧ D tc.fixvars) (fun tc h => h) ?_
    | exact RegIn.fvar_to_name

/-- **The let step registers what the runs on the value and the opened body register**
(`visitLet`, `LeanToLambdaBox/Erasure.lean:1085`). Counterpart: the `tLetIn` case of MetaRocq's
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegInD.visitLet {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {fuel : Nat} {x : Name} {A v b : Lean.Expr}
    {nd : Bool} (hv : RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) fuel v))
    (hV : ∀ y : FVarId, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (visitExpr (m := PureM) fuel (Backend.instantiate1 (m := PureM) b (.fvar y)))) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitLet (m := PureM) (fuel + 1) (.letE x A v b nd)) := by
  rw [Erasure.visitLet]
  unfold Erasure.letMonocular Erasure.withLocalDef Erasure.mkLetIn
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | exact hV _
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.withReader (C' := fun tc => tc.config = cfg ∧ D tc.fixvars) (fun tc h => h) ?_
    | exact hv
    | exact RegIn.fvar_to_name

/-- **The projection step registers what the run on the structure registers** (`visitProj`,
`LeanToLambdaBox/Erasure.lean:1095`; `register_inductive` registers no constant under the
premises of `RegIn.register_inductive`). Counterpart: the `tProj` case of MetaRocq's
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegInD.visitProj {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {σ : EvalEnv} {fuel : Nat} {s : Name} {i : Nat}
    {e : Lean.Expr} (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hV : RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) fuel e)) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitProj (m := PureM) (fuel + 1) s i e) := by
  rw [Erasure.visitProj]
  refine RegIn.bind_run ?_ fun ci hci => ?_
  · intro st tc ps r st' ps' _ h
    obtain ⟨rfl, -⟩ := EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩
    exact NewIn.refl
  · obtain ⟨st, tc, ps, st', ps', -, h⟩ := hci
    have hfc := (EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩).2
    split
    · rename_i iv
      refine RegIn.bind (RegInD.register_inductive hdecls hirr hext (hnd _ _ hfc)) fun _ => ?_
      dsimp only
      repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegIn.getOrFail _ _
        | exact hV
        | refine RegIn.bind ?_ fun _ => ?_
    · exact RegIn.liftM

/-- **The literal step at `nat := .machine` registers what the run on the limb split registers**
(`visitLiteral`, `LeanToLambdaBox/Erasure.lean:1051`). Counterpart: none (the machine
encoding of literals). -/
theorem RegInD.visitLiteral {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} (hnat : cfg.nat = .machine) {fuel : Nat}
    {l : Literal}
    (hV : ∀ n, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) fuel (natLimbSplit n))) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitLiteral (m := PureM) (fuel + 1) l) := by
  rw [Erasure.visitLiteral]
  refine RegIn.read_bind fun tc hC => ?_
  rw [hC.1, hnat]
  cases l with
  | natVal n =>
    dsimp only
    split
    · exact RegIn.pure _
    · exact hV n
  | strVal _ => exact RegIn.pure _

/-- `lambdaMonocularOrIntro` registers what its continuation registers, at an opened term. -/
theorem RegInD.lambdaMonocularOrIntro {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {α : Type} [Inhabited α]
    {e type : Lean.Expr} {k : Lean.Expr → Lean.Expr → FVarId → EraseT PureM α}
    {B : Lean.Expr → Prop} (hB : OpenClosed B) (he : B e)
    (hk : ∀ x t y, B x → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (k x t y)) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.lambdaMonocularOrIntro (m := PureM) e type k) := by
  unfold Erasure.lambdaMonocularOrIntro
  refine RegInD.forallMonocular fun y t => ?_
  split
  · exact hk _ _ _ (hB.1 _ _ _ _ _ he)
  · exact hk _ _ _ (hB.2 _ _ he)

/-- `lambdaOrIntroToArity` registers what its continuation registers, at an opened term. -/
theorem RegInD.lambdaOrIntroToArity {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {α : Type} [Inhabited α]
    {B : Lean.Expr → Prop} (hB : OpenClosed B) :
    ∀ (n : Nat) (e type : Lean.Expr) (k : Lean.Expr → List FVarId → EraseT PureM α),
      (∀ x ys, B x → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (k x ys)) → B e →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
        (Erasure.lambdaOrIntroToArity (m := PureM) e type n k)
  | 0, e, _, k, hk, he => by
    rw [Erasure.lambdaOrIntroToArity]
    exact hk e List.nil he
  | n + 1, e, type, k, hk, he => by
    rw [Erasure.lambdaOrIntroToArity]
    exact RegInD.lambdaMonocularOrIntro hB he fun x t y hx =>
      RegInD.lambdaOrIntroToArity hB n x t _ (fun x' ys hx' => hk x' (y :: ys) hx') hx

/-- **The constructor step registers what the runs it calls register**, at every positive
fuel (`visitConstructor`). -/
theorem RegInD.visitConstructorG {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {σ : EvalEnv} {k : Nat} {c : Name}
    {args : Array Lean.Expr} {Q : Lean.Expr → Prop}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hargs : ∀ a ∈ args, Q a) (hQd : Q default) (hQ1 : Q (.lit (.natVal 1)))
    (hadd : RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitConst (m := PureM) k (.const ``Nat.add List.nil)))
    (hlit : RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitLiteral (m := PureM) k (.natVal 0)))
    (hAA : ∀ f (xs : Array Lean.Expr), (∀ a ∈ xs, Q a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitAppArgs (m := PureM) k f xs)) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitConstructor (m := PureM) (k + 1) c args) := by
  have h0 : Q args[0]! := by
    by_cases hs : 0 < args.size
    · rw [getElem!_pos args 0 hs]
      exact hargs _ (Array.getElem_mem hs)
    · rw [getElem!_neg args 0 hs]
      exact hQd
  rw [Erasure.visitConstructor]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.panic
    | exact hAA _ _ fun a ha => by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact h0
        · exact hQ1
    | exact hAA _ _ fun a ha => by
        simp only [Array.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · exact hargs a (FrameM.mem_extract' ha)
        · exact hargs a (FrameM.mem_extract' (FrameM.mem_filter ha))
        · exact hargs a (FrameM.mem_extract' ha)
    | exact RegIn.liftM
    | exact RegIn.getOrFail _ _
    | exact hadd
    | exact hlit
    | exact hAA _ _ fun a ha => hargs a ha
    | refine RegIn.bind_run RegIn.getConst fun _ _ => ?_
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
    | split
  obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
    (Erasure.getConst (m := PureM) _).runPure st tc pc ps =
      Except.ok ((ConstantInfo.inductInfo _, st'), ps')›
  exact RegInD.register_inductive hdecls hirr hext
    (hnd _ _ (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2)

/-- **The step at a constant head registers what the runs it calls register**, at every positive
fuel (`visitConstApp`), with the `CasesInfo` passed to `visitCases`
the one `casesInfo?` recognizes. -/
theorem RegInD.visitConstAppG {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {k : Nat} {e : Lean.Expr}
    {Q : Lean.Expr → Prop} {c : Name} {us : List Level} (hhead : e.getAppFn = .const c us)
    (hQ0 : Q (mkSort .zero)) (hQv : ∀ y, Q (.fvar y)) (hsp : FrameM.SpineArgs Q e)
    (hcases : ∀ ci args, Erasure.casesInfo? pc.decls c = some ci → (∀ a ∈ args, Q a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitCases (m := PureM) k ci args))
    (hctor : ∀ args, (∀ a ∈ args, Q a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitConstructor (m := PureM) k c args))
    (hrec : ∀ r, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitRec (m := PureM) k r e))
    (hconst : RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitConst (m := PureM) k (.const c us)))
    (hV1 : ∀ a, Q a → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) k a))
    (hAA : ∀ f (xs : Array Lean.Expr), (∀ a ∈ xs, Q a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitAppArgs (m := PureM) k f xs)) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitConstApp (m := PureM) (k + 1) e) := by
  rw [Erasure.visitConstApp, FrameM.withApp_eq, hhead]
  have hargs := FrameM.withApp_args hQ0 hsp
  dsimp only
  refine RegIn.bind_run RegIn.liftM fun x hx => ?_
  have hcx := casesInfo?_of_run hx
  clear hx
  repeat' with_reducible_and_instances first
    | exact RegIn.liftM
    | exact hrec _
    | exact hcases _ _ (by subst_vars; exact hcx) ‹_›
    | exact hctor _ ‹_›
    | exact hconst
    | exact hAA _ _ fun a ha' => hargs a ha'
    | exact hAA _ _ fun a ha' => ha a (FrameM.mem_extract' ha')
    | refine RegInD.withAppEtaToMinArity (k := fun _ args => _) hQ0 hQv hsp fun args ha => ?_
    | refine RegIn.bind_run (RegIn.getOrFail _ _) fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | split
  all_goals
    refine hV1 _ ?_
    obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
      (Erasure.getOrFail (m := PureM) (α := Lean.Expr) _ _).runPure st tc pc ps = _›
    obtain ⟨-, hs⟩ := RegisterInd.HT.getOrFail (I := fun _ => True) _ _ _ _ _ _ _ trivial hg
    exact ha _ (Array.mem_of_getElem? hs)

/-- **The recursor step registers what the runs it calls register**, at every positive fuel
(`visitRec`). -/
theorem RegInD.visitRecG {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {σ : EvalEnv} {j : Nat} {r : RecursorVal}
    {e : Lean.Expr} {Q : Lean.Expr → Prop}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hQ0 : Q (mkSort .zero)) (hQv : ∀ y, Q (.fvar y)) (hsp : FrameM.SpineArgs Q e)
    (hnr : RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.ensureNatRecMachine (m := PureM) r))
    (hconst : RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitConst (m := PureM) j e.getAppFn))
    (hV1 : ∀ a, Q a → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) j a))
    (hAA : ∀ f (xs : Array Lean.Expr), (∀ a ∈ xs, Q a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitAppArgs (m := PureM) j f xs)) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitRec (m := PureM) (j + 1) r e) := by
  rw [Erasure.visitRec]
  refine RegIn.bind_run (RegIn.mapM fun t _ => ?_) fun ivs hivs => ?_
  · refine RegIn.bind RegIn.getConst fun ci => ?_
    split
    · exact RegIn.pure _
    · exact RegIn.liftM
  have hnd' : ∀ iv ∈ ivs, iv.all.Nodup := by
    obtain ⟨st, tc, ps, st', ps', -, h⟩ := hivs
    have := RegisterInd.HT.mapM (tc := tc) (pc := pc) (I := fun _ _ => True)
      (P := fun t iv => findConst pc.decls t = some (.inductInfo iv)) (L := r.all)
      (fun pre a rest _ => by
        intro s ps0 b s' ps0' _ hr
        refine ⟨trivial, ?_⟩
        have hr' : EraseProof.Machine.RunsP tc pc _ s b s' := ⟨ps0, ps0', hr⟩
        obtain ⟨ci, s1, h1, k1⟩ := hr'.bind
        obtain ⟨rfl, hci⟩ := h1.getConst
        split at k1
        · obtain ⟨rfl, -⟩ := k1.pure
          exact hci
        · obtain ⟨-, _, _, h⟩ := k1.liftM
          cases h) r.all List.nil rfl st ps ivs st' ps' trivial h
    intro iv hiv
    obtain ⟨t, -, ht⟩ := forall₂_mem_right this.2 hiv
    exact hnd t iv ht
  clear hivs
  have hargs := FrameM.withApp_args hQ0 hsp
  dsimp only
  repeat' with_reducible_and_instances first
    | exact RegIn.pure _
    | exact RegIn.liftM
    | exact RegIn.getOrFail _ _
    | exact hnr
    | refine RegIn.mapM fun _ _ => ?_
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
    | refine RegIn.forIn_list (fun _ _ _ => ?_) _
    | split
  all_goals first
    | exact RegIn.getConst
    | (rw [FrameM.withApp_eq]
       exact RegIn.bind hconst fun _ => RegIn.ite
         (fun _ => RegInD.withAppEtaToMinArity hQ0 hQv hsp fun _ ha => hAA _ _ ha)
         (fun _ => hAA _ _ fun a ha => hargs a ha))
    | exact RegInD.register_inductive hdecls hirr hext (hnd' _ (by assumption))
    | (refine RegInD.withAppEtaToMinArity (k := fun _ args => _) hQ0 hQv hsp fun args ha => ?_
       repeat' first
         | exact RegIn.mapM fun a ha' =>
             hV1 a (ha a (FrameM.mem_extract' (Array.mem_toList_iff.1 ha')))
         | exact hAA _ _ fun a ha' => ha a (FrameM.mem_extract' ha')
         | with_reducible_and_instances first
           | exact RegIn.liftM
           | exact RegIn.getOrFail _ _
           | refine RegIn.read_bind fun _ _ => ?_
           | refine RegIn.bind ?_ fun _ => ?_)

-- `visitCasesOn` has three branches (`Nat`, `Int`, the others); the combinator loop walks each
-- after the join points are extracted (`extract_lets`), which needs more than the default
-- heartbeats.
set_option maxHeartbeats 4000000 in
/-- **`visitCasesOn` registers what the runs it calls register**, at
every positive fuel. The runs of `visitAlt` at the fuel below, on the stored index values, are a
hypothesis (`hAlt`). They are not derived from the runs of `visitExpr` two fuels below, so that the
fuel `1` is covered (`visitAlt 0` fails, `RegIn.visitAlt_zero`) and no closure under `Expr.replace`
is asked (`replace` is `replaceImpl`, an `opaque` without equations). Counterpart: the `tCase` case
of MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegInD.visitCasesOnG {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {σ : EvalEnv} {k : Nat} {iv : InductiveVal}
    {ctorAlts : Erasure.AssocMap Name (Nat × Lean.Expr)}
    {idxVals : Erasure.AssocMap Name (List (Option Lean.Expr))}
    {catchAll : Option (Nat × Lean.Expr)} {dnt : LBTerm} {B : Lean.Expr → Prop}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (halts : ∀ (c : Name) (n : Nat) (a : Lean.Expr), ctorAlts[c]? = some (n, a) → B a)
    (hcatch : ∀ n a, catchAll = some (n, a) → B a)
    (hsucc : ∀ a y, B a →
      B (.app a (mkAppN (.const ``Nat.sub List.nil) #[.fvar y, .lit (.natVal 1)])))
    (hbeq : ∀ y, B (mkAppN (.const ``Nat.beq List.nil) #[.fvar y, .lit (.natVal 0)]))
    (hint : B (.const ``Int.neg List.nil) ∧ B (.const ``Nat.succ List.nil) ∧
      ∀ y, B (mkAppN (.const ``Nat.ble List.nil) #[.lit (.natVal 0), .fvar y]))
    (hAlt : ∀ c n am a, B a → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitAlt (m := PureM) k n am (idxVals.getD c List.nil) a))
    (hV1 : ∀ x, B x → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (visitExpr (m := PureM) k x)) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitCasesOn (m := PureM) (k + 1) iv ctorAlts idxVals catchAll dnt) := by
  rw [Erasure.visitCasesOn.eq_def]
  dsimp -zeta only
  extract_lets alts jp
  have hjp : ∀ x, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (jp x) := by
    intro x
    simp only [jp]
    refine RegIn.read_bind fun tc hC => ?_
    split
    · repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegIn.liftM
        | exact RegIn.mkAlt
        | refine RegIn.bind_run RegIn.getConst fun _ _ => ?_
        | refine RegIn.bind ?_ fun _ => ?_
        | refine RegIn.withReader (C' := fun tc => tc.config = cfg ∧ D tc.fixvars) (fun tc h => h) ?_
        | exact RegIn.mkLetIn
        | (unfold Erasure.withLocalDecl; dsimp only)
        | split
      all_goals first
        | (with_reducible refine hV1 _ ?_
           first
             | exact halts _ _ _ ‹_›
             | exact hsucc _ _ (halts _ _ _ ‹_›)
             | exact hbeq _)
        | (with_reducible refine RegInD.register_inductive hdecls hirr hext ?_
           obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
             (Erasure.getConst (m := PureM) ``Bool).runPure st tc pc ps = _›
           exact hbool _ (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2)
    · repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegIn.liftM
        | exact RegIn.mkAlt
        | exact RegInD.register_inductive hdecls hirr hext hnd
        | refine RegIn.read_bind fun _ _ => ?_
        | refine RegIn.bind_run RegIn.getConst fun _ _ => ?_
        | refine RegIn.bind ?_ fun _ => ?_
        | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
        | refine RegIn.withReader (C' := fun tc => tc.config = cfg ∧ D tc.fixvars) (fun tc h => h) ?_
        | refine RegIn.forIn_list (fun _ _ _ => ?_) _
        | exact RegIn.mkLetIn
        | (unfold Erasure.withLocalDecl; dsimp only)
        | split
      all_goals first
        | (with_reducible refine hV1 _ ?_
           first
             | exact halts _ _ _ ‹_›
             | exact hint.1
             | exact hint.2.1
             | exact hint.2.2 _)
        | (with_reducible refine hAlt _ _ _ _ ?_
           exact halts _ _ _ ‹_›)
        | (with_reducible refine RegInD.register_inductive hdecls hirr hext ?_
           obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
             (Erasure.getConst (m := PureM) ``Bool).runPure st tc pc ps = _›
           exact hbool _ (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2)
    · repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegInD.register_inductive hdecls hirr hext hnd
        | refine RegIn.bind ?_ fun _ => ?_
        | refine RegIn.forIn_list (fun _ _ _ => ?_) _
        | split
      with_reducible refine hAlt _ _ _ _ ?_
      exact halts _ _ _ ‹_›
  split
  · exact RegIn.bind (hV1 _ (hcatch _ _ rfl)) fun _ => RegIn.bind (RegIn.pure _) fun _ => hjp _
  · exact hjp _

/-- **`visitCases` registers what the runs on its arguments and its `case` register**
(`LeanToLambdaBox/Erasure.lean:1278`), for a term predicate `B` that holds of the arguments: the
discriminant and the alternatives are arguments (`AltsIn`: the invariant of the first loop). The
`CasesInfo` has constructor alternatives only (`hctor`; every `CasesInfo` that `casesInfo?`
recognizes has, `FrameM.casesInfo?_spec`), so there is no catch-all, and no constructor of the
inductive has an index field (`hnoidx`; `collectDepsMachine` rejects a recognized `casesOn` on such a
constructor), so the second loop stores no index value (its invariant: the map stays empty). The
two `Expr.replace` sites of `visitCases` and `visitAlt` are then not reached. The runs at the
fuel below are hypotheses (`hV`, `hCO`, `hAA`), so that the lemma covers every fuel. Counterpart:
the `tCase` case of MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegInD.visitCasesG {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {k : Nat} {ci : CasesInfo}
    {args : Array Lean.Expr} {B : Lean.Expr → Prop}
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hctor : ∀ a ∈ ci.altNumParams, ∃ c k, a = .ctor c k)
    (hnoidx : ∀ iv, findConst pc.decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors,
      ∀ cv, findConst pc.decls c = some (.ctorInfo cv) →
        (indexFields iv.numParams cv.type).all Option.isNone = true)
    (hargs : ∀ a ∈ args, B a)
    (hV : ∀ x, B x → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) k x))
    (hCO : ∀ iv ctorAlts dnt, iv.all.Nodup →
      (∀ (c : Name) (n : Nat) (a : Lean.Expr), ctorAlts[c]? = some (n, a) → B a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
        (Erasure.visitCasesOn (m := PureM) k iv ctorAlts ∅ none dnt))
    (hAA : ∀ f, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitAppArgs (m := PureM) k f (args.extract ci.arity args.size))) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitCases (m := PureM) (k + 1) ci args) := by
  rw [Erasure.visitCases.eq_def]
  dsimp -zeta only
  extract_lets ctorAlts0 catchAll0 s0 idxVals0 jpA jpE
  have hjpA : ∀ b, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (jpA b) := fun b => hAA b
  have hjpE : ∀ r, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (jpE r) := by
    intro r
    simp only [jpE]
    refine RegIn.bind (RegIn.forIn_array (fun a ha b => ?_) _) fun _ => RegIn.pure _
    exact RegIn.bind (hV a (hargs a (FrameM.mem_extract' ha))) fun _ => RegIn.pure _
  refine RegIn.bind_run (RegIn.getOrFail _ _) fun discr hdiscr => ?_
  have hdB : B discr := by
    obtain ⟨_, _, _, _, _, _, hg⟩ := hdiscr
    obtain ⟨-, hs⟩ := RegisterInd.HT.getOrFail (I := fun _ => True) _ _ _ _ _ _ _ trivial hg
    exact hargs _ (Array.mem_of_getElem? hs)
  clear hdiscr
  refine RegIn.bind_run RegIn.getConst fun c1 hc1 => ?_
  split
  · rename_i indVal
    have hfI : findConst pc.decls ci.indName = some (.inductInfo indVal) := by
      obtain ⟨_, _, _, _, _, _, hg⟩ := hc1
      exact (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2
    have hndI : indVal.all.Nodup := hnd _ _ hfI
    clear hc1
    refine RegIn.bind RegIn.getConst fun c2 => ?_
    split
    · refine RegIn.ite (fun _ => RegIn.pure _) fun _ => ?_
      refine RegIn.read_bind fun _ _ => RegIn.read_bind fun _ _ => ?_
      refine RegIn.bind RegIn.liftM fun lvl => ?_
      extract_lets mayBeProp
      refine RegIn.bind_run (RegIn.forIn_list (fun i _ b => ?_) _) fun a ha => ?_
      · dsimp only
        repeat' with_reducible_and_instances first
          | exact RegIn.pure _
          | exact RegIn.getOrFail _ _
          | refine RegIn.bind ?_ fun _ => ?_
          | split
      have hA : AltsIn B a.1 a.2.1 ∧ a.2.1 = none := by
        obtain ⟨st, tc, ps, st', ps', -, hr⟩ := ha
        have := HT_forIn_list (I := fun b _ => (AltsIn B b.1 b.2.1 ∧ b.2.1 = none) ∧
            ∀ x ∈ b.2.2, ∃ c k, x = .ctor c k) (fun i _ b => ?_) _ st ps a st' ps' ?_ hr
        · exact this.1
        · dsimp only
          split
          · exact RegisterInd.HT.pure fun _ h => h
          · rename_i altInfo s' hnx
            have hl := list_next?_some hnx
            split
            · exact RegisterInd.HT.bind (RegisterInd.HT.getOrFail _ _) fun x =>
                RegisterInd.HT.pure fun _ h => ⟨⟨h.1.1.1.insert (hargs _ (Array.mem_of_getElem? h.2)),
                  h.1.1.2⟩, fun y hy => h.1.2 y (by rw [hl]; exact List.mem_cons_of_mem _ hy)⟩
            · rename_i numHyps
              intro st0 ps0 r st1 ps1 hI _
              obtain ⟨c, k, hck⟩ := hI.2 _ (by rw [hl]; exact List.mem_cons_self)
              cases hck
        · exact ⟨⟨altsIn_empty, rfl⟩, fun x hx => hctor x (Array.mem_toList_iff.1 hx)⟩
      clear ha
      extract_lets ctorAlts1 s1 catchAll1 jp2
      have hjp2 : RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (jp2 () ∅) := by
        dsimp -zeta only [jp2]
        refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
        · refine RegIn.bind (RegIn.getOrFail _ _) fun ctorName => ?_
          split
          · rename_i n alt halt
            extract_lets jp4
            have hjp4 : ∀ t, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (jp4 t) :=
              fun t => RegIn.bind (RegIn.pure _) fun _ => hjpA _
            have hB' : B alt := hA.1.1 _ _ _ halt
            split
            · rename_i vals hvals
              simp at hvals
            · exact RegIn.bind (hV _ hB') fun _ => hjp4 _
          · rename_i n alt _ hc
            exact RegIn.bind (hV _ (hA.1.2 _ _ hc)) fun _ =>
              RegIn.bind (RegIn.pure _) fun _ => hjpA _
          · exact RegIn.bind (RegIn.pure _) fun _ => hjpA _
        · refine RegIn.bind (hV _ hdB) fun dnt => ?_
          extract_lets jp3
          have hjp3 : ∀ ca, ca = none → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (jp3 () ca) := by
            intro ca hca
            subst hca
            exact RegIn.bind (hCO _ _ _ hndI hA.1.1) fun _ => hjpE _
          refine RegIn.ite (fun _ => hjp3 _ rfl) (fun _ => hjp3 _ hA.2)
      refine RegIn.ite (fun _ => ?_) (fun _ => hjp2)
      refine RegIn.bind_run (RegIn.forIn_list (fun c _ b => ?_) _) fun a ha => ?_
      · dsimp only
        repeat' with_reducible_and_instances first
          | exact RegIn.pure _
          | exact RegIn.liftM
          | exact RegIn.getConst
          | refine RegIn.mapM fun _ _ => ?_
          | refine RegIn.bind ?_ fun _ => ?_
          | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
          | split
        unfold Option.mapM
        split <;> first
          | exact RegIn.pure _
          | exact RegIn.bind (RegIn.getOrFail _ _) fun _ => RegIn.pure _
      · have ha0 : a = ∅ := by
          obtain ⟨st, tc, ps, st', ps', -, hr⟩ := ha
          refine HT_forIn_list (I := fun b _ => b = ∅) (fun c hc b => ?_) _ st ps a st' ps'
            rfl hr
          dsimp only
          refine RegisterInd.HT.bind (RegisterInd.HT.getConst _) fun c' => ?_
          split
          · rename_i cv
            split
            · exact RegisterInd.HT.pure fun _ h => h.1
            · rename_i hall
              intro st0 ps0 r st1 ps1 hI _
              exact absurd (hnoidx _ hfI c hc cv hI.2) hall
          · exact RegisterInd.HT.bind (RegisterInd.HT.liftM _) fun _ =>
              RegisterInd.HT.pure fun _ h => h.1.1
        subst ha0
        exact hjp2
    · exact RegIn.liftM
  · exact RegIn.liftM

/-- **An alternative without index values registers what the run on its opened body registers**
(`visitAlt` at an empty list of index values, where it does not call `Expr.replace`). -/
theorem RegInD.visitAlt_nil {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {k numFields : Nat} {argmask : ConstructorArgMask}
    {e : Lean.Expr} {B : Lean.Expr → Prop} (hB : OpenClosed B) (he : B e)
    (hV : ∀ x, B x → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) k x)) :
    RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitAlt (m := PureM) (k + 1) numFields argmask List.nil e) := by
  rw [Erasure.visitAlt]
  repeat' with_reducible_and_instances first
    | exact RegIn.liftM
    | refine RegIn.read_bind fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
  refine RegInD.lambdaOrIntroToArity hB numFields e _ _ (fun x ys hx => ?_) he
  dsimp only
  exact RegIn.bind (hV _ hx) fun _ => RegIn.mkAlt

/-- **The step of the fuel induction: every arm of `visitExpr`** (`LeanToLambdaBox/Erasure.lean:1035`).
For a term predicate `B` with the closure conditions of the traversal (`TermClosed`), in the
contexts of a configuration with `nat := .machine`, under the premises of
`RegIn.register_inductive`: if every run of `visitExpr` at a fuel `j ≤ n` on a term of `B`, every
constant step `visitConst j` on a constant of `B` that it can reach (`ConstVisited`: no theorem), and the
`Nat.rec` step `ensureNatRecMachine` register only constants of `S`, then so does every run of `visitExpr (n + 1)` on a term of `B`.
Counterpart: the induction step of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegInD.visitExpr_stepB {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {σ : EvalEnv} {B : Lean.Expr → Prop}
    (hB : TermClosed B) (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? pc.decls n = some ci → ∀ iv,
      findConst pc.decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst pc.decls c = some (.ctorInfo cv) →
          (indexFields iv.numParams cv.type).all Option.isNone = true)
    (hnr : ∀ r, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.ensureNatRecMachine (m := PureM) r))
    {n : Nat}
    (hV : ∀ j ≤ n, ∀ x, B x → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) j x))
    (hC : ∀ j ≤ n, ∀ c us, B (.const c us) → ConstVisited pc.decls c →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitConst (m := PureM) j (.const c us))) :
    ∀ e, B e → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) (n + 1) e) := by
  -- The runs at every fuel `j ≤ n` of the functions the arms call.
  have hAA : ∀ j ≤ n, ∀ f (xs : Array Lean.Expr), (∀ a ∈ xs, B a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitAppArgs (m := PureM) j f xs) := by
    intro j hj f xs hxs
    cases j with
    | zero => exact RegIn.visitAppArgs_zero
    | succ m => exact RegIn.visitAppArgs fun a ha => hV m (by omega) a (hxs a ha)
  have hAlt : ∀ j ≤ n, ∀ k am a, B a →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitAlt (m := PureM) j k am List.nil a) := by
    intro j hj k am a ha
    cases j with
    | zero => exact RegIn.visitAlt_zero
    | succ m => exact RegInD.visitAlt_nil hB.opn ha (hV m (by omega))
  have hLit : ∀ j ≤ n, ∀ l, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
      (Erasure.visitLiteral (m := PureM) j l) := by
    intro j hj l
    cases j with
    | zero => exact RegIn.visitLiteral_zero
    | succ m => exact RegInD.visitLiteral hnat fun k => hV m (by omega) _ (hB.limb k)
  have hCO : ∀ j ≤ n, ∀ iv ctorAlts dnt, iv.all.Nodup →
      (∀ (c : Name) (k : Nat) (a : Lean.Expr), ctorAlts[c]? = some (k, a) → B a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S
        (Erasure.visitCasesOn (m := PureM) j iv ctorAlts ∅ none dnt) := by
    intro j hj iv ctorAlts dnt hndi hA
    cases j with
    | zero => exact RegIn.visitCasesOn_zero
    | succ m =>
      exact RegInD.visitCasesOnG hdecls hirr hext hndi hbool hA (fun _ _ h => by cases h) hB.succ
        hB.beq hB.int (fun _ k am a ha => hAlt m (by omega) k am a ha) (hV m (by omega))
  have hCases : ∀ j ≤ n, ∀ d ci (args : Array Lean.Expr), Erasure.casesInfo? pc.decls d = some ci →
      (∀ a ∈ args, B a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitCases (m := PureM) j ci args) := by
    intro j hj d ci args hci hargs
    cases j with
    | zero => exact RegIn.visitCases_zero
    | succ m =>
      exact RegInD.visitCasesG hnd (FrameM.casesInfo?_spec hci).2 (hnoidx d ci hci) hargs
        (hV m (by omega)) (hCO m (by omega))
        fun f => hAA m (by omega) _ _ fun a ha => hargs a (FrameM.mem_extract' ha)
  have hCtor : ∀ j ≤ n, ∀ c (args : Array Lean.Expr), (∀ a ∈ args, B a) →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitConstructor (m := PureM) j c args) := by
    intro j hj c args hargs
    cases j with
    | zero => exact RegIn.visitConstructor_zero
    | succ m =>
      exact RegInD.visitConstructorG hdecls hirr hext hnd hargs hB.dflt hB.one
        (hC m (by omega) _ _ hB.add (.inl rfl)) (hLit m (by omega) _) (hAA m (by omega))
  have hRec : ∀ j ≤ n, ∀ r e c us, B e → e.getAppFn = .const c us → ConstVisited pc.decls c →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitRec (m := PureM) j r e) := by
    intro j hj r e c us he hh hvis
    cases j with
    | zero => exact RegIn.visitRec_zero
    | succ m =>
      have hhd : B (.const c us) := hh ▸ getAppFn_of hB.app e he
      refine RegInD.visitRecG hdecls hirr hext hnd hB.sort0 hB.fvar (hB.spine he) (hnr r) ?_
        (hV m (by omega)) (hAA m (by omega))
      rw [hh]
      exact hC m (by omega) c us hhd hvis
  have hApp : ∀ e, B e → TravFrame.NoThmHead pc.decls e →
      RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitApp (m := PureM) n e) := by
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
        exact RegInD.visitConstAppG hh hB.sort0 hB.fvar (hB.spine he)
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
    | succ m => exact RegInD.visitProj hdecls hirr hext hnd (hV m (by omega) _ (hB.proj _ _ _ he))
  · subst h
    exact hV n le_rfl _ (hB.mdata _ _ he)
  · subst h
    cases n with
    | zero => exact RegIn.visitLambda_zero
    | succ m => exact RegInD.visitLambda fun y => hV m (by omega) _ (hB.opn.1 _ _ _ _ y he)
  · subst h
    cases n with
    | zero => exact RegIn.visitLet_zero
    | succ m =>
      exact RegInD.visitLet (hV m (by omega) _ (hB.letv _ _ _ _ _ he))
        fun y => hV m (by omega) _ (hB.letb _ _ _ _ _ y he)

/-- **The fuel induction for a term predicate**: under the closure conditions `TermClosed` and the
premises of `RegInD.visitExpr_stepB`, if the constant step at a fuel registers only constants of
`S` whenever the runs of `visitExpr` below that fuel do (`hCstep`: the constant step runs
`visitMutual` two fuels below, which runs `visitExpr` on the values), then every run of
`visitExpr` at every fuel on a term of `B` registers only constants of `S`. Counterpart: MetaRocq's
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegInD.visitExpr_allB {cfg : ErasureConfig} {D : Option (Erasure.AssocMap Name FVarId) → Prop} {σ : EvalEnv} {B : Lean.Expr → Prop}
    (hB : TermClosed B) (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? pc.decls n = some ci → ∀ iv,
      findConst pc.decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst pc.decls c = some (.ctorInfo cv) →
          (indexFields iv.numParams cv.type).all Option.isNone = true)
    (hnr : ∀ r, RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.ensureNatRecMachine (m := PureM) r))
    (hCstep : ∀ n, (∀ j < n, ∀ x, B x →
        RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) j x)) →
      ∀ c us, B (.const c us) → ConstVisited pc.decls c →
        RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (Erasure.visitConst (m := PureM) n (.const c us))) :
    ∀ n x, B x → RegIn pc (fun tc => tc.config = cfg ∧ D tc.fixvars) S (visitExpr (m := PureM) n x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact fun _ _ => RegIn.visitExpr_zero
    | succ n =>
      exact RegInD.visitExpr_stepB hB hnat hdecls hirr hext hnd hbool hnoidx hnr
        (fun j hj => ih j (by omega))
        (fun j hj => hCstep j fun i hi => ih i (by omega))

end

end EraseProof.Machine.Iface6
