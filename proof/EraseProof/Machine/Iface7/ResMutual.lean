import EraseProof.Machine.Iface7.ConstArm

/-!
# `visitMutual` keeps the stored bodies without a λ named `limbs`

`visitMutual` stores the erasure `t` of a value (value branch), or the fixpoint `.fix defs i` of
the members' erasures, each η-expanded by `etaFixBody` (anonymous λs) and abstracted over the
fix variables by `mkDef` (`toBvar`, which keeps the binders), or an axiom (no body). So it keeps
`NoLimbsI` when the runs of `visitExpr` at the fuel return terms without a λ named `limbs`:

* `ResIn.etaFixBodyNL`, `ResIn.mkDefNL`, `ResIn.mapM_all`, `ResIn.forIn_listT`,
  `ResIn.modifyNL`, `noLimbsD_iff`: the glue;
* `ResIn.visitMutualNL`: the step;
* `ResIn.visitConstNLM`: the constant step from the runs of `visitExpr` at the fuels below
  (`ResIn.visitConstNL` with `ResIn.visitMutualNL`).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

/-- `noLimbsD` holds when every body has no λ named `limbs`. -/
theorem noLimbsD_iff : ∀ {ds : List (@FixDef LBTerm)},
    noLimbsD ds = true ↔ ∀ d ∈ ds, noLimbs d.body = true
  | [] => by simp [noLimbsD]
  | ⟨_, b, _⟩ :: ds => by
    simp only [noLimbsD, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, noLimbsD_iff (ds := ds)]

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

/-- **A state update that keeps `NoLimbsI`.** -/
theorem ResIn.modifyNL {f : ErasureState → ErasureState} (hf : ∀ s, NoLimbsI s → NoLimbsI (f s)) :
    ResIn pc C NoLimbsI (fun _ => True) (_root_.modify f : EraseT PureM PUnit) := by
  intro st tc ps r st' ps' _ hs hr
  cases hr
  exact ⟨trivial, hf st hs⟩

/-- **`List.mapM` whose steps satisfy a predicate returns a list of such results.** -/
theorem ResIn.mapM_all {α β : Type} {Q : β → Prop} {f : α → EraseT PureM β} :
    ∀ {L : List α}, (∀ a ∈ L, ResIn pc C I Q (f a)) →
      ResIn pc C I (fun bs => ∀ b ∈ bs, Q b) (L.mapM f)
  | [], _ => by
    simp only [List.mapM_nil]
    exact ResIn.pure fun b hb => absurd hb List.not_mem_nil
  | a :: L, hf => by
    rw [List.mapM_cons]
    refine ResIn.bind (hf a List.mem_cons_self) fun b hb => ?_
    refine ResIn.bind (ResIn.mapM_all fun a' ha' => hf a' (List.mem_cons_of_mem _ ha'))
      fun bs hbs => ?_
    exact ResIn.pure fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact hbs x hx

/-- **A loop (`forIn`) whose steps keep the invariant.** -/
theorem ResIn.forIn_listT {α β : Type} {L : List α} {f : α → β → EraseT PureM (ForInStep β)}
    (hf : ∀ a b, ResIn pc C I (fun _ => True) (f a b)) (b : β) :
    ResIn pc C I (fun _ => True) (forIn L b f) :=
  ResIn.of_invIn (InvIn.forIn_list (fun a _ b => (hf a b).toInvIn) b) fun _ => trivial

/-- **`etaFixBody` keeps `noLimbs`**: it returns the term or its η-expansion by anonymous λs. -/
theorem ResIn.etaFixBodyNL {n : Name} {ty e : Lean.Expr} {t : LBTerm} (ht : noLimbs t = true) :
    ResIn pc C I (fun r => noLimbs r = true) (Erasure.etaFixBody (m := PureM) n ty e t) := by
  unfold Erasure.etaFixBody
  dsimp only
  repeat' with_reducible_and_instances first
    | exact ResIn.pure ht
    | exact ResIn.pure (by rw [noLimbs_etaExpandClosed]; exact ht)
    | exact ResIn.liftM fun _ => trivial
    | exact ResIn.pure trivial
    | refine ResIn.bind (Pa := fun _ => True) ?_ fun _ _ => ?_
    | refine ResIn.ite (fun _ => ?_) (fun _ => ?_)

/-- **A loop (`forIn`) whose steps keep a predicate of the loop state.** -/
theorem ResIn.forIn_listP {α β : Type} {P : β → Prop} {f : α → β → EraseT PureM (ForInStep β)}
    (hf : ∀ a b, P b → ResIn pc C I (fun s : ForInStep β => P s.value) (f a b)) :
    ∀ (L : List α) (b : β), P b → ResIn pc C I P (forIn L b f)
  | [], b, hb => by simp only [List.forIn_nil]; exact ResIn.pure hb
  | a :: L, b, hb => by
    rw [List.forIn_cons]
    refine ResIn.bind (hf a b hb) fun s hs => ?_
    cases s with
    | done r => exact ResIn.pure hs
    | yield r => exact ResIn.forIn_listP hf L r hs

/-- **`mkDef` keeps `noLimbs`** of the body (`toBvar` keeps the binders). -/
theorem ResIn.mkDefNL {n : Name} {fx : List Name} {b : LBTerm} (hb : noLimbs b = true) :
    ResIn pc C I (fun d : @FixDef LBTerm => noLimbs d.body = true)
      (Erasure.mkDef (m := PureM) n fx b) := by
  unfold Erasure.mkDef
  dsimp only
  refine ResIn.bind (Pa := fun r : LBTerm => noLimbs r = true)
    (ResIn.forIn_listP (P := fun r : LBTerm => noLimbs r = true) (fun p r hr => ?_) _ b hb)
    fun r hr => ResIn.pure hr
  obtain ⟨x, i⟩ := p
  dsimp only
  refine ResIn.read_bind fun _ _ => ResIn.pure ?_
  show noLimbs (toBvar _ _ r) = true
  rw [noLimbs_toBvar]
  exact hr

end

section
variable {pc : PureCtx}

theorem ResIn.readT {I : ErasureState → Prop} {C : TravCtx → Prop} :
    ResIn pc C I (fun _ => True) (read : EraseT PureM TravCtx) := by
  intro st tc ps r st' ps' _ hs hr
  cases hr
  exact ⟨trivial, hs⟩

theorem ResIn.getT {I : ErasureState → Prop} {C : TravCtx → Prop} :
    ResIn pc C I (fun _ => True) (MonadState.get : EraseT PureM ErasureState) := by
  intro st tc ps r st' ps' _ hs hr
  cases hr
  exact ⟨trivial, hs⟩

/-- `getDeclInfo` keeps every invariant. -/
theorem ResIn.getDeclInfoT {I : ErasureState → Prop} {C : TravCtx → Prop} {n : Name} :
    ResIn pc C I (fun _ => True) (Erasure.getDeclInfo (m := PureM) n) := by
  unfold Erasure.getDeclInfo
  repeat' with_reducible_and_instances first
    | exact ResIn.pure trivial
    | exact ResIn.liftM fun _ => trivial
    | refine ResIn.read_bind fun _ _ => ?_
    | refine ResIn.bind (Pa := fun _ => True) ?_ fun _ _ => ?_
    | split

-- `visitMutual`'s body is a long chain of binds, matches and join points, which needs a larger
-- heartbeat bound.
set_option maxHeartbeats 4000000 in
/-- **`visitMutual` keeps `NoLimbsI`** when the runs of `visitExpr` at the fuel return terms
without a λ named `limbs`: it stores such a term, a fixpoint of `etaFixBody`/`mkDef` images of
such terms, or an axiom. Counterpart: none. -/
theorem ResIn.visitMutualNL {cfg : ErasureConfig} {fuel : Nat} {name : Name}
    (hV : ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (visitExpr (m := PureM) fuel x)) :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun _ => True)
      (Erasure.visitMutual (m := PureM) (fuel + 1) name) := by
  rw [Erasure.visitMutual]
  repeat' with_reducible_and_instances first
    | exact hV _
    | exact ResIn.etaFixBodyNL ‹_›
    | exact ResIn.mkDefNL ‹_›
    | exact ResIn.getDeclInfoT
    | exact ResIn.readT
    | exact ResIn.getT
    | exact ResIn.of_invIn InvIn.addAxiomNL fun _ => trivial
    | exact ResIn.of_invIn (InvIn.getOrFail _ _) fun _ => trivial
    | exact ResIn.modifyNL fun s hs => by
        unfold NoLimbsI at hs ⊢
        simp_all [envNoLimbsB_cons_some, noLimbs, noLimbsD_iff]
    | refine ResIn.mapM_all fun _ _ => ?_
    | refine (ResIn.mapM_all (Q := fun _ => True) fun _ _ => ?_).mono fun _ _ => trivial
    | refine ResIn.forIn_listT (fun _ _ => ?_) _
    | exact ResIn.liftM fun _ => trivial
    | exact ResIn.pure trivial
    | refine ResIn.bind (Pa := fun r : LBTerm => noLimbs r = true) ?_ fun _ _ => ?_
    | refine ResIn.bind (Pa := fun ds : List (@FixDef LBTerm) => ∀ d ∈ ds, noLimbs d.body = true)
        ?_ fun _ _ => ?_
    | refine ResIn.bind (Pa := fun _ => True) ?_ fun _ _ => ?_
    | refine ResIn.ite (fun _ => ?_) (fun _ => ?_)
    | refine ResIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
    | split

end

section
variable {pc : PureCtx}

/-- **The constant step in the result frame for `noLimbs`**, from the runs of `visitExpr` at the
fuels below (`ResIn.visitConstNL` with `ResIn.visitMutualNL`). Counterpart: none. -/
theorem ResIn.visitConstNLM {cfg : ErasureConfig} {j : Nat} {c : Name} {us : List Level}
    (hV : ∀ k, k + 3 ≤ j → ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
      (fun r => noLimbs r = true) (visitExpr (m := PureM) k x)) :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitConst (m := PureM) j (.const c us)) := by
  refine ResIn.visitConstNL fun i hi st tc ps st' ps' hC hs _ hv => ?_
  cases i with
  | zero =>
    rw [Erasure.visitMutual] at hv
    cases hv
  | succ k =>
    exact (ResIn.visitMutualNL (hV k (by omega)) st tc ps () st' ps' hC hs hv).2

/-- **The fuel induction of the result frame for `noLimbs` with three sub-arms left**:
`visitCases`, `visitConstructor`, `visitRec` (the constant step is `ResIn.visitConstNLM`).
Counterpart: none. -/
theorem ResIn.visitExpr_allN3 {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hcases : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ ci args,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitCases (m := PureM) m ci args))
    (hctor : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ c args,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitConstructor (m := PureM) m c args))
    (hrec : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ r e,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitRec (m := PureM) m r e)) :
    ∀ n x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (visitExpr (m := PureM) n x) :=
  ResIn.visitExpr_allN4 hnat hdecls hirr hext hnd hcases hctor hrec
    fun m ih _ _ => ResIn.visitConstNLM fun k hk => ih k (by omega)

end

end EraseProof.Machine.Iface7
