import EraseProof.Machine.Iface7.ResMutual

/-!
# The constructor sub-arm in the result frame for `noLimbs`

`visitConstructor` registers the constructor's block (`register_inductive`: inductive declarations
and, for `@[extern]` constructors, axioms; no body), and returns the application of the
constructor (or its axiom) to the erased arguments, the literal `0` for `Nat.zero`, or
`Nat.add a 1` for `Nat.succ a` at `nat := .machine`. So it returns a term without a λ named
`limbs` and keeps `NoLimbsI` when the arguments' fold, the literal step and the constant step do:

* `envNoLimbsB_cons_ind`, `ResIn.getConstT`, `ResIn.panicT`, `ResIn.register_inductiveT`: the glue;
* `ResIn.visitConstructorNL`: the sub-arm.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

/-- An inductive declaration's entry is not read by `envNoLimbsB`. -/
theorem envNoLimbsB_cons_ind (kn : Kername) (m : MutualInductiveBody) (L : GlobalDeclarations) :
    envNoLimbsB ((kn, .inductiveDecl m) :: L) = envNoLimbsB L := by
  simp [envNoLimbsB]

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

theorem ResIn.getConstT {n : Name} :
    ResIn pc C I (fun _ => True) (Erasure.getConst (m := PureM) n) := by
  intro st tc ps r st' ps' _ hs h
  obtain ⟨rfl, -⟩ := EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩
  exact ⟨trivial, hs⟩

theorem ResIn.panicT {msg : String} :
    ResIn pc C I (fun _ => True) (_root_.panic msg : EraseT PureM PUnit) := by
  intro st tc ps r st' ps' _ hs h
  unfold _root_.panic _root_.panicCore at h
  cases h
  exact ⟨trivial, hs⟩

end

section
variable {pc : PureCtx}

-- `register_inductive`'s body: nested loops over the block and its constructors.
set_option maxHeartbeats 1000000 in
/-- **`register_inductive` keeps `NoLimbsI`**, for every inductive: it pushes an inductive
declaration and possibly axioms. Counterpart: none. -/
theorem ResIn.register_inductiveT {cfg : ErasureConfig} {iv : InductiveVal} :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun _ => True)
      (Erasure.register_inductive (m := PureM) iv) := by
  unfold Erasure.register_inductive
  repeat' with_reducible_and_instances first
    | exact ResIn.getConstT
    | exact ResIn.readT
    | exact ResIn.getT
    | exact ResIn.of_invIn InvIn.addAxiomNL fun _ => trivial
    | exact ResIn.of_invIn (InvIn.getOrFail _ _) fun _ => trivial
    | exact ResIn.modifyNL fun s hs => by
        unfold NoLimbsI at hs ⊢
        simp_all [envNoLimbsB_cons_ind]
    | refine (ResIn.mapM_all (Q := fun _ => True) fun _ _ => ?_).mono fun _ _ => trivial
    | exact ResIn.liftM fun _ => trivial
    | exact ResIn.pure trivial
    | refine ResIn.bind (Pa := fun _ => True) ?_ fun _ _ => ?_
    | refine ResIn.ite (fun _ => ?_) (fun _ => ?_)
    | split

end

section
variable {pc : PureCtx}

-- `visitConstructor`'s body: the `@[extern]` test, the `Nat.zero`/`Nat.succ` cases and the
-- argument filter, walked step by step.
set_option maxHeartbeats 1000000 in
/-- **The constructor sub-arm returns a term without a λ named `limbs`** when the arguments'
fold, the literal step and the constant step do. Counterpart: none. -/
theorem ResIn.visitConstructorNL {cfg : ErasureConfig} {fuel : Nat} {c : Name}
    {args : Array Lean.Expr}
    (hA : ∀ t (args : Array Lean.Expr), noLimbs t = true →
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitAppArgs (m := PureM) fuel t args))
    (hLit : ∀ l, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitLiteral (m := PureM) fuel l))
    (hconst : ∀ c us, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitConst (m := PureM) fuel (.const c us))) :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitConstructor (m := PureM) (fuel + 1) c args) := by
  rw [Erasure.visitConstructor]
  repeat' with_reducible_and_instances first
    | exact hA _ _ (by simp [noLimbs, noLimbsL])
    | exact hA _ _ ‹_›
    | exact hLit _
    | exact hconst _ _
    | exact ResIn.getConstT
    | exact ResIn.register_inductiveT
    | exact ResIn.readT
    | exact ResIn.panicT
    | exact ResIn.of_invIn (InvIn.getOrFail _ _) fun _ => trivial
    | exact ResIn.liftM fun _ => trivial
    | exact ResIn.throwM _
    | refine ResIn.bind (Pa := fun r : LBTerm => noLimbs r = true) ?_ fun _ _ => ?_
    | refine ResIn.bind (Pa := fun _ => True) ?_ fun _ _ => ?_
    | refine ResIn.ite (fun _ => ?_) (fun _ => ?_)
    | split

end

end EraseProof.Machine.Iface7
