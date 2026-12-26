import EraseProof.Machine.Iface6.VisitCases

/-!
# The arms of `visitExpr` at every fuel

The arm lemmas for constant applications, constructors and recursors at the fuel `k + 2` use the
runs of `visitExpr` at `k + 1` and `k`; the runs at `k` enter through `visitAppArgs (k + 1)`. The
fuel induction needs every fuel. Here the run of `visitAppArgs` at the fuel below is a hypothesis
(`hAA`), so that `RegIn.visitConstAppG`, `RegIn.visitConstructorG` and `RegIn.visitRecG` hold at
`k + 1`: at `k = 0` the hypotheses follow from the failing runs at fuel `0`
(`RegIn.visitAppArgs_zero`, `RegIn.visitExpr_zero`), at `k + 1` from `RegIn.visitAppArgs`.

Counterpart: the `tApp`, `tCase`, `tConstruct` cases of `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps TravFrame EraseProof.Machine.Iface5

section
variable {pc : PureCtx} {S : Name → Prop}

/-- **The constructor arm at every positive fuel.** -/
theorem RegIn.visitConstructorG {cfg : ErasureConfig} {σ : EvalEnv} {k : Nat} {c : Name}
    {args : Array Lean.Expr} {Q : Lean.Expr → Prop}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hargs : ∀ a ∈ args, Q a) (hQd : Q default) (hQ1 : Q (.lit (.natVal 1)))
    (hadd : RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitConst (m := PureM) k (.const ``Nat.add List.nil)))
    (hlit : RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitLiteral (m := PureM) k (.natVal 0)))
    (hAA : ∀ f (xs : Array Lean.Expr), (∀ a ∈ xs, Q a) →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitAppArgs (m := PureM) k f xs)) :
    RegIn pc (fun tc => tc.config = cfg) S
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
  exact RegIn.register_inductive hdecls hirr hext
    (hnd _ _ (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2)

/-- A run of the pure backend's `casesInfo?` returns `Erasure.casesInfo?` of the declarations. -/
theorem casesInfo?_of_run {C : TravCtx → Prop} {c : Name} {x : Option CasesInfo}
    (hx : ∃ st tc ps st' ps', C tc ∧
      (_root_.liftM (Backend.casesInfo? (m := PureM) c) : EraseT PureM (Option CasesInfo)).runPure
        st tc pc ps = .ok ((x, st'), ps')) :
    Erasure.casesInfo? pc.decls c = x := by
  obtain ⟨st, tc, ps, st', ps', -, h⟩ := hx
  obtain ⟨-, ps₁, ps₁', h1⟩ := EraseProof.Machine.RunsP.liftM (tc := tc) (pc := pc) ⟨ps, ps', h⟩
  cases h1
  rfl

/-- **The constant-application arm at every positive fuel**, with the `CasesInfo` passed to `visitCases`
the one `casesInfo?` recognizes. -/
theorem RegIn.visitConstAppG {cfg : ErasureConfig} {k : Nat} {e : Lean.Expr}
    {Q : Lean.Expr → Prop} {c : Name} {us : List Level} (hhead : e.getAppFn = .const c us)
    (hQ0 : Q (mkSort .zero)) (hQv : ∀ y, Q (.fvar y)) (hsp : FrameM.SpineArgs Q e)
    (hcases : ∀ ci args, Erasure.casesInfo? pc.decls c = some ci → (∀ a ∈ args, Q a) →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitCases (m := PureM) k ci args))
    (hctor : ∀ args, (∀ a ∈ args, Q a) →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitConstructor (m := PureM) k c args))
    (hrec : ∀ r, RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitRec (m := PureM) k r e))
    (hconst : RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitConst (m := PureM) k (.const c us)))
    (hV1 : ∀ a, Q a → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) k a))
    (hAA : ∀ f (xs : Array Lean.Expr), (∀ a ∈ xs, Q a) →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitAppArgs (m := PureM) k f xs)) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitConstApp (m := PureM) (k + 1) e) := by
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
    | refine RegIn.withAppEtaToMinArity (k := fun _ args => _) hQ0 hQv hsp fun args ha => ?_
    | refine RegIn.bind_run (RegIn.getOrFail _ _) fun _ _ => ?_
    | refine RegIn.bind ?_ fun _ => ?_
    | split
  all_goals
    refine hV1 _ ?_
    obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
      (Erasure.getOrFail (m := PureM) (α := Lean.Expr) _ _).runPure st tc pc ps = _›
    obtain ⟨-, hs⟩ := RegisterInd.HT.getOrFail (I := fun _ => True) _ _ _ _ _ _ _ trivial hg
    exact ha _ (Array.mem_of_getElem? hs)

/-- **The recursor arm at every positive fuel.** -/
theorem RegIn.visitRecG {cfg : ErasureConfig} {σ : EvalEnv} {j : Nat} {r : RecursorVal}
    {e : Lean.Expr} {Q : Lean.Expr → Prop}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hQ0 : Q (mkSort .zero)) (hQv : ∀ y, Q (.fvar y)) (hsp : FrameM.SpineArgs Q e)
    (hnr : RegIn pc (fun tc => tc.config = cfg) S (Erasure.ensureNatRecMachine (m := PureM) r))
    (hconst : RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitConst (m := PureM) j e.getAppFn))
    (hV1 : ∀ a, Q a → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) j a))
    (hAA : ∀ f (xs : Array Lean.Expr), (∀ a ∈ xs, Q a) →
      RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitAppArgs (m := PureM) j f xs)) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitRec (m := PureM) (j + 1) r e) := by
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
         (fun _ => RegIn.withAppEtaToMinArity hQ0 hQv hsp fun _ ha => hAA _ _ ha)
         (fun _ => hAA _ _ fun a ha => hargs a ha))
    | exact RegIn.register_inductive hdecls hirr hext (hnd' _ (by assumption))
    | (refine RegIn.withAppEtaToMinArity (k := fun _ args => _) hQ0 hQv hsp fun args ha => ?_
       repeat' first
         | exact RegIn.mapM fun a ha' =>
             hV1 a (ha a (FrameM.mem_extract' (Array.mem_toList_iff.1 ha')))
         | exact hAA _ _ fun a ha' => ha a (FrameM.mem_extract' ha')
         | with_reducible_and_instances first
           | exact RegIn.liftM
           | exact RegIn.getOrFail _ _
           | refine RegIn.read_bind fun _ _ => ?_
           | refine RegIn.bind ?_ fun _ => ?_)

end

end EraseProof.Machine.Iface6
