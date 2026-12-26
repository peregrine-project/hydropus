import EraseProof.Machine.Iface7.ResAll

/-!
# The declare phase leaves no λ named `limbs` in the stored bodies

`NoLimbsI` says that no stored body of the λ□ environment has a λ named `limbs`.
`noLimbsI_declare`: `declareNatMachineDeps` keeps `NoLimbsI`. It pushes the four axioms, entries
without a body, and the blocks of `Bool` and `Decidable`, inductive declarations.
`noLimbsI_declare_empty`: from the empty state it leaves a state with `NoLimbsI`.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

section
variable {pc : PureCtx} {C : TravCtx → Prop}

/-- An invariant frame applied to one run. -/
theorem InvIn.runs {I : ErasureState → Prop} {α : Type} {x : EraseT PureM α} (h : InvIn pc C I x)
    {tc : TravCtx} (hC : C tc) {s : ErasureState} {a : α} {s' : ErasureState} (hs : I s)
    (hr : EraseProof.Machine.RunsP tc pc x s a s') : I s' := by
  obtain ⟨ps, ps', hr⟩ := hr
  exact h _ _ _ _ _ _ hC hs hr

/-- **`addAxiom` keeps `NoLimbsI`**: its entry has no body (it fails on a registered constant). -/
theorem InvIn.addAxiomNL {n : Name} : InvIn pc C NoLimbsI (Erasure.addAxiom (m := PureM) n) := by
  intro st tc ps r st' ps' _ hs hr
  cases hnew : st.constants[n]? with
  | none =>
    unfold NoLimbsI at hs ⊢
    rw [envNoLimbsB_addAxiom hnew hr]
    exact hs
  | some kn =>
    exfalso
    have h : EraseProof.Machine.RunsP tc pc (Erasure.addAxiom (m := PureM) n) st r st' :=
      ⟨ps, ps', hr⟩
    unfold Erasure.addAxiom at h
    obtain ⟨st2, s2, h2, k2⟩ := h.bind
    obtain ⟨rfl, rfl⟩ := h2.get
    have hcn : s2.constants.contains n = true := by
      rw [Erasure.AssocMap.contains_iff_mem, Erasure.AssocMap.mem_iff_isSome_getElem?, hnew]
      rfl
    simp only [hcn, ↓reduceIte] at k2
    obtain ⟨u, s3, h3, -⟩ := k2.bind
    obtain ⟨-, ps₁, ps₁', h'⟩ := h3.liftM
    cases h'

/-- **`ensureAxiom` keeps `NoLimbsI`.** -/
theorem InvIn.ensureAxiomNL {n : Name} :
    InvIn pc C NoLimbsI (Erasure.ensureAxiom (m := PureM) n) := by
  unfold Erasure.ensureAxiom
  repeat' with_reducible_and_instances first
    | exact InvIn.pure _
    | exact InvIn.addAxiomNL
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
    | exact InvIn.of_keepsCG noLimbsI_reads (KeepsCG.get)

/-- **The declare phase keeps `NoLimbsI`**, under the premises of `register_inductive_run`.
Counterpart: none. -/
theorem noLimbsI_declare {cfg : ErasureConfig} {σ : EvalEnv}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup) :
    InvIn pc (fun tc => tc.config = cfg) NoLimbsI (Erasure.declareNatMachineDeps (m := PureM)) := by
  have hReg : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      InvIn pc (fun tc => tc.config = cfg) NoLimbsI (Erasure.register_inductive (m := PureM) iv) :=
    fun n iv h => (ResIn.register_inductive hdecls hirr hext (hnd n iv h)).toInvIn
  have hEA : ∀ n, InvIn pc (fun tc => tc.config = cfg) NoLimbsI
      (Erasure.ensureAxiom (m := PureM) n) := fun _ => InvIn.ensureAxiomNL
  intro st tc ps r st' ps' hC hs hr
  have h : EraseProof.Machine.RunsP tc pc (Erasure.declareNatMachineDeps (m := PureM)) st r st' :=
    ⟨ps, ps', hr⟩
  unfold Erasure.declareNatMachineDeps at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  split at k1
  · obtain ⟨ctx2, s2, h2, k2⟩ := k1.bind
    obtain ⟨rfl, rfl⟩ := h2.read
    have tail : ∀ {tc' : TravCtx} {s a s'}, tc'.config = cfg → NoLimbsI s →
        EraseProof.Machine.RunsP tc' pc (do
          Erasure.ensureAxiom (m := PureM) ``Nat.beq
          Erasure.ensureAxiom (m := PureM) ``Nat.sub
          let .inductInfo bool ← Erasure.getConst (m := PureM) ``Bool
            | Backend.fail (m := PureM) "declareNatMachineDeps: Bool is not an inductive type"
          discard <| Erasure.register_inductive (m := PureM) bool
          if let some (.inductInfo dec) ← Backend.findConst? (m := PureM) ``Decidable then
            discard <| Erasure.register_inductive (m := PureM) dec) s a s' → NoLimbsI s' := by
      intro tc' s a s' hC' hs' k
      obtain ⟨u1, s3, h3, k3⟩ := k.bind
      have n3 := (hEA _).runs hC' hs' h3
      obtain ⟨u2, s4, h4, k4⟩ := k3.bind
      have n4 := (hEA _).runs hC' n3 h4
      obtain ⟨ci, s5, h5, k5⟩ := k4.bind
      obtain ⟨rfl, hci⟩ := h5.getConst
      split at k5
      · rename_i bool
        obtain ⟨u5, s8, h8, k8⟩ := k5.bind
        obtain ⟨r1, h8'⟩ := h8.discard
        have n8 := (hReg _ _ hci).runs hC' n4 h8'
        obtain ⟨d, s9, h9, k9⟩ := k8.bind
        obtain ⟨rfl, rfl⟩ := h9.findConst
        split at k9
        · rename_i dec hdec
          obtain ⟨r2, k9'⟩ := k9.discard
          exact (hReg _ _ hdec).runs hC' n8 k9'
        · obtain ⟨-, rfl⟩ := k9.pure
          exact n8
      · obtain ⟨-, ps, ps', h⟩ := k5.liftM
        cases h
    split at k2
    · obtain ⟨u1, s3, h3, k3⟩ := k2.bind
      have n3 := (hEA _).runs hC hs h3
      obtain ⟨u2, s4, h4, k4⟩ := k3.bind
      have n4 := (hEA _).runs hC n3 h4
      exact tail hC n4 k4
    · exact tail hC hs k2
  · obtain ⟨-, rfl⟩ := k1.pure
    exact hs

/-- **The declare phase from the empty state leaves `NoLimbsI`**.
Counterpart: none. -/
theorem noLimbsI_declare_empty {cfg : ErasureConfig} {decls : List ConstantInfo} {view : EnvView}
    (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup) :
    ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → NoLimbsI s := by
  intro u s ps' h
  exact noLimbsI_declare (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) rfl hirr hext hnd
    {} _ {} u s ps' rfl (by unfold NoLimbsI; rfl) h

end

/-- **`noLimbsProg` of the eraser's output from the constant-application arm alone**
(`noLimbsProg_of_constApp` with `noLimbsI_declare_empty`). Counterpart: none. -/
theorem noLimbsProg_of_constAppD {decls : List ConstantInfo} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} (hm : cfg.nat = .machine)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hCA : ∀ m, (∀ j ≤ m, ∀ x, ResIn ⟨decls, view⟩ (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) →
      ∀ e, ResIn ⟨decls, view⟩ (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitConstApp (m := PureM) m e)) :
    ∀ (lenv : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
      erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl) →
      noLimbsProg (lenv, tb) = true :=
  noLimbsProg_of_constApp hm hirr hext hnd hCA (noLimbsI_declare_empty hirr hext hnd)

end EraseProof.Machine.Iface7
