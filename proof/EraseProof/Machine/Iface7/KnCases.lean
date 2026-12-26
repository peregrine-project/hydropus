import EraseProof.Machine.Iface7.KnCtor
import EraseProof.Machine.Iface7.ResCases

/-!
# The `casesOn` sub-arm keeps `KnI`

`visitCases` registers the inductive it eliminates (found by `getConst`, so in the closure) and, at
machine `Nat`s and `Int`s, `Bool`; it adds no other declaration. So it keeps `KnI` when the runs of
`visitExpr` at the fuels up to its own do and `Bool`'s declaration in the closure is an
inductive:

* `InvIn.mapM_list`, `InvIn.optionMapM`, `InvIn.forIn_array`, `InvIn.withLocalDeclK`,
  `InvIn.withLocalDefK`, `InvIn.mkAltK`, `InvIn.mkLetInK`, `InvIn.lambdaMonocularOrIntroK`,
  `InvIn.lambdaOrIntroToArityK`, `InvIn.visitAltK`: the glue and the alternatives;
* `findDecl_inductiveVal!`, `findDecl_ind_of_run`: the inductive registered is in the closure;
* `InvIn.visitCasesOnK`, `InvIn.visitCasesK`, `InvIn.visitCasesAllK`: the sub-arm, the last one at
  every fuel;
* `boolInd_of_boolDecl`: `Bool`'s declaration is an inductive under `BoolDecl`.

Counterpart: the `tCase` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v`).
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

theorem InvIn.mapM_list {α β : Type} {f : α → EraseT PureM β} (hf : ∀ a, InvIn pc C I (f a))
    (L : List α) : InvIn pc C I (L.mapM f) :=
  (ResIn.mapM_all (Q := fun _ => True) fun a _ => ResIn.of_invIn (hf a) fun _ => trivial).toInvIn

theorem InvIn.optionMapM {α β : Type} {f : α → EraseT PureM β} (hf : ∀ a, InvIn pc C I (f a)) :
    ∀ o : Option α, InvIn pc C I (Option.mapM f o)
  | none => by rw [Option.mapM_none]; exact InvIn.pure _
  | some a => by
    rw [Option.mapM_some, map_eq_pure_bind]
    exact InvIn.bind (hf a) fun _ => InvIn.pure _

theorem InvIn.forIn_array {α β : Type} {f : α → β → EraseT PureM (ForInStep β)}
    (hf : ∀ a b, InvIn pc C I (f a b)) (A : Array α) (b : β) : InvIn pc C I (forIn A b f) := by
  rw [← Array.forIn_toList]
  exact InvIn.forIn_list (fun a _ b => hf a b) b

theorem InvIn.withLocalDeclK {cfg : ErasureConfig} {α : Type} {n : Name} {t : Lean.Expr}
    {bi : BinderInfo} {k : FVarId → EraseT PureM α}
    (hk : ∀ y, InvIn pc (fun tc => tc.config = cfg) I (k y)) :
    InvIn pc (fun tc => tc.config = cfg) I (Erasure.withLocalDecl (m := PureM) n t bi k) := by
  unfold Erasure.withLocalDecl
  exact InvIn.bind InvIn.liftM fun _ =>
    InvIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) (hk _)

theorem InvIn.withLocalDefK {cfg : ErasureConfig} {α : Type} {n : Name} {t v : Lean.Expr}
    {nd : Bool} {k : FVarId → EraseT PureM α}
    (hk : ∀ y, InvIn pc (fun tc => tc.config = cfg) I (k y)) :
    InvIn pc (fun tc => tc.config = cfg) I (Erasure.withLocalDef (m := PureM) n t v nd k) := by
  unfold Erasure.withLocalDef
  exact InvIn.bind InvIn.liftM fun _ =>
    InvIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) (hk _)

theorem InvIn.mkAltK {xs : List FVarId} {body : LBTerm} :
    InvIn pc C I (Erasure.mkAlt (m := PureM) xs body) := by
  unfold Erasure.mkAlt
  dsimp only
  exact InvIn.bind (InvIn.mapM_list (fun _ => InvIn.fvar_to_name) _) fun _ =>
    InvIn.bind (InvIn.forIn_list (fun _ _ _ => InvIn.pure _) _) fun _ => InvIn.pure _

theorem InvIn.mkLetInK {x : FVarId} {v b : LBTerm} :
    InvIn pc C I (Erasure.mkLetIn (m := PureM) x v b) := by
  unfold Erasure.mkLetIn
  exact InvIn.bind InvIn.fvar_to_name fun _ => InvIn.pure _

theorem InvIn.lambdaMonocularOrIntroK {cfg : ErasureConfig} {α : Type} [Inhabited α]
    {e t : Lean.Expr} {k : Lean.Expr → Lean.Expr → FVarId → EraseT PureM α}
    (hk : ∀ b bt y, InvIn pc (fun tc => tc.config = cfg) I (k b bt y)) :
    InvIn pc (fun tc => tc.config = cfg) I (Erasure.lambdaMonocularOrIntro (m := PureM) e t k) := by
  unfold Erasure.lambdaMonocularOrIntro
  refine InvIn.forallMonocular fun y b => ?_
  split <;> exact hk _ _ _

theorem InvIn.lambdaOrIntroToArityK {cfg : ErasureConfig} {α : Type} [Inhabited α] :
    ∀ (n : Nat) (e t : Lean.Expr) (k : Lean.Expr → List FVarId → EraseT PureM α),
      (∀ b ys, InvIn pc (fun tc => tc.config = cfg) I (k b ys)) →
      InvIn pc (fun tc => tc.config = cfg) I (Erasure.lambdaOrIntroToArity (m := PureM) e t n k)
  | 0, e, t, k, hk => by rw [Erasure.lambdaOrIntroToArity]; exact hk _ _
  | n + 1, e, t, k, hk => by
    rw [Erasure.lambdaOrIntroToArity]
    exact InvIn.lambdaMonocularOrIntroK fun b bt y =>
      InvIn.lambdaOrIntroToArityK n b bt _ fun _ _ => hk _ _

/-- **`visitAlt` keeps what the runs of `visitExpr` at the fuel below keep.** -/
theorem InvIn.visitAltK {cfg : ErasureConfig} {fuel nf : Nat} {am : ConstructorArgMask}
    {vals : List (Option Lean.Expr)} {e : Lean.Expr}
    (hV : ∀ j < fuel, ∀ x, InvIn pc (fun tc => tc.config = cfg) I (visitExpr (m := PureM) j x)) :
    InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitAlt (m := PureM) fuel nf am vals e) := by
  cases fuel with
  | zero =>
    rw [Erasure.visitAlt]
    exact (ResIn.throwM (P := fun _ : List BinderName × LBTerm => True) _).toInvIn
  | succ f =>
    rw [Erasure.visitAlt]
    refine InvIn.read_bind fun _ _ => ?_
    refine InvIn.read_bind fun _ _ => ?_
    refine InvIn.bind InvIn.liftM fun _ => ?_
    refine InvIn.lambdaOrIntroToArityK _ _ _ _ fun b ys => ?_
    exact InvIn.bind (hV f (by omega) _) fun _ => InvIn.mkAltK

theorem findDecl_inductiveVal! {σ : EvalEnv} {n : Name} {ci : ConstantInfo}
    (hdecls : pc.decls = σ.decls)
    (hB : ∀ ci, findDecl σ.decls n = some ci → ∃ iv, ci = .inductInfo iv)
    (h : ∃ st tc ps st' ps', C tc ∧
      (Erasure.getConst (m := PureM) n).runPure st tc pc ps = .ok ((ci, st'), ps')) :
    findDecl σ.decls ci.inductiveVal!.name = some (.inductInfo ci.inductiveVal!) := by
  obtain ⟨_, _, _, _, _, _, hg⟩ := h
  have hfc := (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2
  rw [hdecls] at hfc
  obtain ⟨iv, rfl⟩ := hB _ hfc
  have hn : iv.name = n := (findDecl_eq_some hfc).2
  show findDecl σ.decls iv.name = some (.inductInfo iv)
  rw [hn]; exact hfc

theorem findDecl_ind_of_run {σ : EvalEnv} {n : Name} {iv : InductiveVal}
    (hdecls : pc.decls = σ.decls)
    (h : ∃ st tc ps st' ps', C tc ∧
      (Erasure.getConst (m := PureM) n).runPure st tc pc ps = .ok ((.inductInfo iv, st'), ps')) :
    findDecl σ.decls iv.name = some (.inductInfo iv) := by
  obtain ⟨_, _, _, _, _, _, hg⟩ := h
  have hfc := (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2
  rw [hdecls] at hfc
  have hn : iv.name = n := (findDecl_eq_some hfc).2
  rw [hn]; exact hfc

end

section
variable {pc : PureCtx}

-- `visitCasesOn`'s body: the catch-all, the `Nat`, `Int` and general branches, each duplicated by
-- the `match`es on the alternatives, walked step by step.
set_option maxHeartbeats 2000000 in
/-- **`visitCasesOn` keeps `KnI`** on an inductive of the closure when the runs of `visitExpr` at
the fuels up to its own do and `Bool`'s declaration is an inductive. Counterpart: none. -/
theorem InvIn.visitCasesOnK {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hB : ∀ ci, findDecl σ.decls ``Bool = some ci → ∃ iv, ci = .inductInfo iv)
    {iv : InductiveVal} (hiv : findDecl σ.decls iv.name = some (.inductInfo iv))
    {ctorAlts : AssocMap Name (Nat × Lean.Expr)}
    {idxVals : AssocMap Name (List (Option Lean.Expr))} {catchAll : Option (Nat × Lean.Expr)}
    {d : LBTerm}
    (hV : ∀ j ≤ fuel, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (visitExpr (m := PureM) j x)) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitCasesOn (m := PureM) (fuel + 1) iv ctorAlts idxVals catchAll d) := by
  rw [Erasure.visitCasesOn.eq_def]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact hV fuel le_rfl _
    | exact InvIn.visitAltK fun j hj => hV j (by omega)
    | exact InvIn.mkAltK
    | exact InvIn.mkLetInK
    | exact InvIn.register_inductiveB hdecls hirr hext hbn hIB hiv
    | exact InvIn.register_inductiveB hdecls hirr hext hbn hIB (findDecl_inductiveVal! hdecls hB ‹_›)
    | exact InvIn.pure _
    | refine InvIn.withLocalDeclK fun _ => ?_
    | refine InvIn.forIn_list (fun _ _ _ => ?_) _
    | refine InvIn.bind_run InvIn.getConstK fun _ _ => ?_
    | refine InvIn.read_bind fun _ _ => ?_
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
    | split


/-- `visitCasesOn` at every fuel. -/
theorem InvIn.visitCasesOnK' {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hB : ∀ ci, findDecl σ.decls ``Bool = some ci → ∃ iv, ci = .inductInfo iv)
    {iv : InductiveVal} (hiv : findDecl σ.decls iv.name = some (.inductInfo iv))
    {ctorAlts : AssocMap Name (Nat × Lean.Expr)}
    {idxVals : AssocMap Name (List (Option Lean.Expr))} {catchAll : Option (Nat × Lean.Expr)}
    {d : LBTerm}
    (hV : ∀ j < fuel, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (visitExpr (m := PureM) j x)) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitCasesOn (m := PureM) fuel iv ctorAlts idxVals catchAll d) := by
  cases fuel with
  | zero =>
    rw [Erasure.visitCasesOn.eq_def]
    exact (ResIn.throwM (P := fun _ : LBTerm => True) _).toInvIn
  | succ f => exact InvIn.visitCasesOnK hdecls hirr hext hbn hIB hB hiv fun j hj => hV j (by omega)

-- `visitCases`' body: the alternative loop, the index values, the single-constructor branch, the
-- catch-all with its `let` and the extra arguments, walked step by step.
set_option maxHeartbeats 4000000 in
/-- **The `casesOn` sub-arm keeps `KnI`** when the runs of `visitExpr` at the fuels up to its own
and the arguments' fold do and `Bool`'s declaration is an inductive. Counterpart: none. -/
theorem InvIn.visitCasesK {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat} {ci : CasesInfo}
    {args : Array Lean.Expr}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hB : ∀ ci, findDecl σ.decls ``Bool = some ci → ∃ iv, ci = .inductInfo iv)
    (hV : ∀ j ≤ fuel, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (visitExpr (m := PureM) j x))
    (hA : ∀ t (args : Array Lean.Expr), InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitAppArgs (m := PureM) fuel t args)) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitCases (m := PureM) (fuel + 1) ci args) := by
  rw [Erasure.visitCases]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact hV fuel le_rfl _
    | exact hA _ _
    | exact InvIn.visitAltK fun j hj => hV j (by omega)
    | exact InvIn.visitCasesOnK' hdecls hirr hext hbn hIB hB (findDecl_ind_of_run hdecls ‹_›)
        fun j hj => hV j (by omega)
    | exact InvIn.mkLetInK
    | exact InvIn.getOrFail _ _
    | exact InvIn.liftM
    | exact InvIn.pure _
    | refine InvIn.withLocalDefK fun _ => ?_
    | refine InvIn.forIn_list (fun _ _ _ => ?_) _
    | refine InvIn.forIn_array (fun _ _ => ?_) _ _
    | refine InvIn.mapM_list (fun _ => ?_) _
    | refine InvIn.optionMapM (fun _ => ?_) _
    | refine InvIn.bind_run InvIn.getConstK fun _ _ => ?_
    | refine InvIn.read_bind fun _ _ => ?_
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
    | split

/-- **The `casesOn` sub-arm at every fuel**: a run of `visitCases` keeps `KnI` when the runs of
`visitExpr` at the fuels up to its own do. Counterpart: none. -/
theorem InvIn.visitCasesAllK {cfg : ErasureConfig} {σ : EvalEnv}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hB : ∀ ci, findDecl σ.decls ``Bool = some ci → ∃ iv, ci = .inductInfo iv) :
    ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ ci args, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (Erasure.visitCases (m := PureM) m ci args) := by
  intro m ih ci args
  cases m with
  | zero =>
    rw [Erasure.visitCases]
    exact (ResIn.throwM (P := fun _ : LBTerm => True) _).toInvIn
  | succ k =>
    refine InvIn.visitCasesK hdecls hirr hext hbn hIB hB (fun j hj => ih j (by omega))
      fun t args => ?_
    cases k with
    | zero => exact InvIn.visitAppArgs_zero
    | succ i => exact InvIn.visitAppArgs fun a _ => ih i (by omega) a

/-- **The fuel induction of `KnI` with two sub-arms left**: `visitRec` and `visitMutual`.
Counterpart: `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitExpr_allK2 {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hB : ∀ ci, findDecl σ.decls ``Bool = some ci → ∃ iv, ci = .inductInfo iv)
    (hrec : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ r e, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (Erasure.visitRec (m := PureM) m r e))
    (hmut : ∀ i, (∀ j ≤ i, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ c st tc ps st' ps', tc.config = cfg → KnI σ st →
      st.constants[c]? = none →
      (visitMutual (m := PureM) i c).runPure st tc pc ps = .ok (((), st'), ps') → KnI σ st') :
    ∀ n x, InvIn pc (fun tc => tc.config = cfg) (KnI σ) (visitExpr (m := PureM) n x) :=
  InvIn.visitExpr_allK3 hnat hdecls hirr hext hbn hIB
    (InvIn.visitCasesAllK hdecls hirr hext hbn hIB hB) hrec hmut

end

/-- `Bool`'s declaration is an inductive under `BoolDecl` (its `IndIdOf` is some). -/
theorem boolInd_of_boolDecl {σ : EvalEnv} (h : BoolDecl σ) :
    ∀ ci, findDecl σ.decls ``Bool = some ci → ∃ iv, ci = .inductInfo iv := by
  intro ci hci
  have h1 := h.1
  unfold IndIdOf at h1
  rw [hci] at h1
  cases ci with
  | inductInfo iv => exact ⟨iv, rfl⟩
  | _ => cases h1

/-- **`NoShadow` of the eraser's output with two sub-arms left** (the premise `hns` of the
bundles): `noShadow_of_invIn` with `InvIn.visitExpr_allK2`, at a closure with `CoreEnvM`,
`KernameInj`, `AxDeclOKM` and `BoolDecl`, when `visitRec` and `visitMutual` keep `KnI`.
Counterpart: `fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_of_recMut {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    {e : Lean.Expr} (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls))
    (hrec : ∀ m, (∀ j ≤ m, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
        (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) → ∀ r e,
      InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
        (Erasure.visitRec (m := PureM) m r e))
    (hmut : ∀ i, (∀ j ≤ i, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
        (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) →
      ∀ c st tc ps st' ps', tc.config = cfg → KnI (evalEnvOf view cfg decls) st →
      st.constants[c]? = none →
      (visitMutual (m := PureM) i c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
      KnI (evalEnvOf view cfg decls) st') :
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
    (InvIn.visitExpr_allK2 hm rfl hirr hext hG.bn (indBlocksOK_of hG.prog hG.sub)
      (boolInd_of_boolDecl hbd) hrec hmut travFuel e)

end EraseProof.Machine.Iface7
