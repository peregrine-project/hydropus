import EraseProof.Machine.Iface7.ResCtor

/-!
# The recursor sub-arm in the result frame for `noLimbs`

`visitRec` either keeps `Nat.rec` as a constant (`ensureNatRecMachine`: the axioms `Nat.beq`,
`Nat.sub`, `Bool`'s block and the body `natRecMachineBody`, whose binders are fixed names), or
builds `let ms := minors' in recFix … applied` (`recFix`'s binders are anonymous or named by
`binderNameOf`, the `let`s by `binderNameOf`). So it returns a term without a λ named `limbs`
and keeps `NoLimbsI` when the runs of `visitExpr`, the arguments' fold and the constant step do:

* `ResIn.addNatRecMachineNL`, `ResIn.ensureNatRecMachineNL`: the registration of `Nat.rec`;
* `ResIn.visitConst_anyNL`: the constant step at any term (a non-constant is unreachable);
* `ResIn.visitRecNL`: the sub-arm, by a step-by-step decomposition of `visitRec`'s body (the two
  `mapM`s over the block, the `Nat.rec` branch, the loop over the block and its motives, the
  η-expanded application).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

/-- A right fold of `let`s over terms without a λ named `limbs`. -/
theorem noLimbs_foldr_letIn {α : Type} (nm : α → BinderName) :
    ∀ (L : List (LBTerm × α)) (b : LBTerm), (∀ p ∈ L, noLimbs p.1 = true) → noLimbs b = true →
      noLimbs (L.foldr (fun p acc => .letIn (nm p.2) p.1 acc) b) = true
  | [], _, _, hb => hb
  | p :: L, b, hL, hb => by
    simp only [List.foldr_cons, noLimbs, Bool.and_eq_true]
    exact ⟨hL p List.mem_cons_self,
      noLimbs_foldr_letIn nm L b (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hb⟩

section
variable {pc : PureCtx}

/-- **`addNatRecMachine` keeps `NoLimbsI`**: the body `natRecMachineBody` has fixed binder
names. -/
theorem ResIn.addNatRecMachineNL {cfg : ErasureConfig} :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun _ => True)
      (Erasure.addNatRecMachine (m := PureM)) := by
  unfold Erasure.addNatRecMachine
  repeat' with_reducible_and_instances first
    | exact ResIn.of_invIn InvIn.ensureAxiomNL fun _ => trivial
    | exact ResIn.getConstT
    | exact ResIn.register_inductiveT
    | exact ResIn.modifyNL fun s hs => by
        unfold NoLimbsI at hs ⊢
        simp_all [envNoLimbsB_cons_some, noLimbs_natRecMachineBody]
    | exact ResIn.liftM fun _ => trivial
    | refine ResIn.bind (Pa := fun _ => True) ?_ fun _ _ => ?_
    | split

/-- **`ensureNatRecMachine` keeps `NoLimbsI`.** -/
theorem ResIn.ensureNatRecMachineNL {cfg : ErasureConfig} {r : RecursorVal} :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun _ => True)
      (Erasure.ensureNatRecMachine (m := PureM) r) := by
  unfold Erasure.ensureNatRecMachine
  repeat' with_reducible_and_instances first
    | exact ResIn.addNatRecMachineNL
    | exact ResIn.readT
    | exact ResIn.getT
    | exact ResIn.pure trivial
    | refine ResIn.bind (Pa := fun _ => True) ?_ fun _ _ => ?_
    | refine ResIn.ite (fun _ => ?_) (fun _ => ?_)

/-- **The constant step at any term**: a non-constant is unreachable (`panic`, the state kept,
the default term `□`). Counterpart: none. -/
theorem ResIn.visitConst_anyNL {cfg : ErasureConfig} {fuel : Nat} {x : Lean.Expr}
    (hconst : ∀ c us, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitConst (m := PureM) fuel (.const c us))) :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitConst (m := PureM) fuel x) := by
  cases x with
  | const c us => exact hconst c us
  | _ =>
    cases fuel with
    | zero => rw [Erasure.visitConst]; exact ResIn.throwM _
    | succ k =>
      rw [Erasure.visitConst]
      all_goals first
        | (intro st tc ps r st' ps' _ hs hr
           unfold panicWithPosWithDecl _root_.panic _root_.panicCore at hr
           cases hr
           exact ⟨rfl, hs⟩)
        | (intro _ _ h; cases h)

end

section
variable {pc : PureCtx}

/-- **The recursor sub-arm returns a term without a λ named `limbs`** and keeps `NoLimbsI` when
the runs of `visitExpr`, the arguments' fold and the constant step do. Counterpart: none. -/
theorem ResIn.visitRecNL {cfg : ErasureConfig} {fuel : Nat} {r : RecursorVal} {e : Lean.Expr}
    (hV : ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (visitExpr (m := PureM) fuel x))
    (hA : ∀ t (args : Array Lean.Expr), noLimbs t = true →
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitAppArgs (m := PureM) fuel t args))
    (hconst : ∀ c us, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitConst (m := PureM) fuel (.const c us))) :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitRec (m := PureM) (fuel + 1) r e) := by
  have hcx : ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitConst (m := PureM) fuel x) := fun x => ResIn.visitConst_anyNL hconst
  rw [Erasure.visitRec]
  refine ResIn.bind (Pa := fun _ => True) ?_ fun ivs _ => ?_
  · refine (ResIn.mapM_all (Q := fun _ => True) fun _ _ => ?_).mono fun _ _ => trivial
    refine ResIn.bind (Pa := fun _ => True) ResIn.getConstT fun ci _ => ?_
    split
    · exact ResIn.pure trivial
    · exact ResIn.liftM fun _ => trivial
  refine ResIn.bind (Pa := fun _ => True) ?_ fun cvs _ => ?_
  · refine (ResIn.mapM_all (Q := fun _ => True) fun _ _ => ?_).mono fun _ _ => trivial
    refine ResIn.bind (Pa := fun _ => True) ResIn.getConstT fun ci _ => ?_
    split
    · exact ResIn.pure trivial
    · exact ResIn.liftM fun _ => trivial
  refine ResIn.read_bind fun tc _ => ?_
  refine ResIn.ite (fun _ => ?_) (fun _ => ?_)
  · refine ResIn.bind (Pa := fun _ => True) ResIn.ensureNatRecMachineNL fun _ _ => ?_
    rw [FrameM.withApp_eq]
    exact ResIn.bind (hcx _) fun t ht => ResIn.ite
      (fun _ => ResIn.withAppEtaToMinArity fun _ => hA t _ ht) (fun _ => hA t _ ht)
  · split
    · rename_i motives minors heq
      dsimp only
      refine ResIn.bind (Pa := fun _ => True) (ResIn.forIn_listT (fun _ _ => ?_) _) fun s _ => ?_
      · split
        · exact ResIn.pure trivial
        · refine ResIn.bind (Pa := fun _ => True) ResIn.register_inductiveT fun _ _ => ?_
          exact ResIn.pure trivial
      · refine ResIn.bind (Pa := fun _ => True)
          (ResIn.of_invIn (InvIn.getOrFail _ _) fun _ => trivial) fun j _ => ?_
        refine ResIn.withAppEtaToMinArity fun args => ?_
        refine ResIn.bind (Pa := fun _ => True)
          (ResIn.of_invIn (InvIn.getOrFail _ _) fun _ => trivial) fun maj _ => ?_
        refine ResIn.read_bind fun _ _ => ?_
        refine ResIn.read_bind fun _ _ => ?_
        refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun lv _ => ?_
        refine ResIn.bind (Pa := fun ms : List LBTerm => ∀ b ∈ ms, noLimbs b = true)
          (ResIn.mapM_all fun _ _ => hV _) fun ms hms => ?_
        refine ResIn.bind (Pa := fun r : LBTerm => noLimbs r = true)
          (hA _ _ (noLimbs_recFix _ _ _ _ _)) fun applied ha => ?_
        refine hA _ _ ?_
        have hz : ∀ (L : List (LBTerm × RecMinor)), (∀ p ∈ L, noLimbs p.1 = true) →
            noLimbs (L.foldr (fun x b => match x with
              | (m, mi) => LBTerm.letIn (binderNameOf mi.name) m b) applied) = true := by
          intro L hL
          induction L with
          | nil => exact ha
          | cons p L ih =>
            obtain ⟨m, mi⟩ := p
            simp only [List.foldr_cons, noLimbs, Bool.and_eq_true]
            exact ⟨hL _ List.mem_cons_self, ih fun q hq => hL q (List.mem_cons_of_mem _ hq)⟩
        exact hz _ fun p hp => hms _ (List.of_mem_zip hp).1
    · exact ResIn.throwM _

end

end EraseProof.Machine.Iface7
