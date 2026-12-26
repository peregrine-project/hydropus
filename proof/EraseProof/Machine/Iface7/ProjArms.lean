import EraseProof.Machine.Iface7.KnReg
import EraseProof.Machine.Iface7.ResFrame

/-!
# The projection arm in the two frames

`visitProj` registers the structure's block (`register_inductive`) and then visits the major.

* `IndBlocksOK decls`: every inductive of the closure lists itself in its block, its block has
  no repetition, and the members of its block are declared with the same block (from `ProgEnv`
  and `SubEnv`: `indBlocksOK_of`, through `RegisterInd.ProgEnv.ind_all`);
* `InvIn.register_inductiveB`, `InvIn.visitProj`: the projection step keeps `KnI` when
  the run on the major does;
* `NoLimbsI`-preservation of `register_inductive` (`ResIn.register_inductive`: the pushed entry is
  an inductive declaration, which `envNoLimbsB` does not read) and `ResIn.visitProj`:
  the projection of a term without a λ named `limbs` has none.

Counterpart: the `tProj` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`).
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

/-- **The block facts of the closure's inductives**: an inductive lists itself in its block, the
block has no repetition, and its members are declared with the same block. Counterpart: the
well-formedness of mutual inductive declarations (`on_inductive`, MetaRocq
`MR common/theories/EnvironmentTyping.v`). -/
def IndBlocksOK (decls : List ConstantInfo) : Prop :=
  ∀ n iv, findDecl decls n = some (.inductInfo iv) → iv.all.Nodup ∧ n ∈ iv.all ∧
    ∀ m ∈ iv.all, ∀ ivm, findDecl decls m = some (.inductInfo ivm) → ivm.all = iv.all

/-- **`IndBlocksOK` of a sub-environment of a program** (`RegisterInd.ProgEnv.ind_all`).
Counterpart: none. -/
theorem indBlocksOK_of {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} (henv : ProgEnv P ζ E B) (hsub : SubEnv decls P) :
    IndBlocksOK decls := by
  intro n iv hn
  obtain ⟨hnd, hmem, hall⟩ := RegisterInd.ProgEnv.ind_all henv (Extend.findDecl_sub hsub hn)
  refine ⟨hnd, hmem, fun m hm ivm hfm => ?_⟩
  obtain ⟨iv', hf', hall'⟩ := hall m hm
  rw [Extend.findDecl_sub hsub hfm] at hf'
  cases hf'
  exact hall'.1

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

/-- **Sequencing with the producing run**: as `InvIn.bind`, with the continuation asked only at
results that a run of `x` produces. -/
theorem InvIn.bind_run {α β : Type} {x : EraseT PureM α} {k : α → EraseT PureM β}
    (hx : InvIn pc C I x)
    (hk : ∀ a, (∃ st tc ps st' ps', C tc ∧ x.runPure st tc pc ps = .ok ((a, st'), ps')) →
      InvIn pc C I (k a)) : InvIn pc C I (x >>= k) := by
  intro st tc ps r st' ps' hC hs h
  rw [runPure_bind] at h
  obtain ⟨⟨⟨a, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
  exact hk a ⟨_, _, _, _, _, hC, h1⟩ _ _ _ _ _ _ hC (hx _ _ _ _ _ _ hC hs h1) h2

/-- **`register_inductive` keeps `KnI`** on an inductive of a closure with `IndBlocksOK`.
Counterpart: `fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem InvIn.register_inductiveB {cfg : ErasureConfig} {σ : EvalEnv} {iv : InductiveVal}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hiv : findDecl σ.decls iv.name = some (.inductInfo iv)) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.register_inductive (m := PureM) iv) := by
  obtain ⟨hnd, hmem, hall⟩ := hIB iv.name iv hiv
  exact InvIn.register_inductive hdecls hirr hext hnd hbn hiv hmem hall

/-- **The projection step keeps `KnI`** when the run on the major does (`visitProj`).
Counterpart: the `tProj` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitProj {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat} {s : Name} {i : Nat}
    {e : Lean.Expr} (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hV : InvIn pc (fun tc => tc.config = cfg) (KnI σ) (visitExpr (m := PureM) fuel e)) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitProj (m := PureM) (fuel + 1) s i e) := by
  rw [Erasure.visitProj]
  refine InvIn.bind_run ?_ fun ci hci => ?_
  · intro st tc ps r st' ps' _ hs h
    obtain ⟨rfl, -⟩ := EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩
    exact hs
  · obtain ⟨st, tc, ps, st', ps', -, h⟩ := hci
    have hfc := (EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩).2
    split
    · rename_i iv
      have hfd : findDecl σ.decls s = some (.inductInfo iv) := by rw [← hdecls]; exact hfc
      have hiv : findDecl σ.decls iv.name = some (.inductInfo iv) := by
        have hn : iv.name = s := (findDecl_eq_some hfd).2
        rw [hn]
        exact hfd
      refine InvIn.bind (InvIn.register_inductiveB hdecls hirr hext hbn hIB hiv) fun _ => ?_
      dsimp only
      repeat' with_reducible_and_instances first
        | exact InvIn.pure _
        | exact InvIn.getOrFail _ _
        | exact hV
        | refine InvIn.bind ?_ fun _ => ?_
    · exact InvIn.liftM

/-- **`register_inductive` keeps `NoLimbsI`**: it leaves the λ□ environment or pushes an
inductive declaration. Counterpart: none. -/
theorem ResIn.register_inductive {cfg : ErasureConfig} {σ : EvalEnv} {iv : InductiveVal}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false) (hnd : iv.all.Nodup) :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun _ => True)
      (Erasure.register_inductive (m := PureM) iv) := by
  intro st tc ps r st' ps' hC hs hr
  subst hC
  rcases RegisterInd.register_inductive_run (tc := tc) (pc := pc) hdecls hirr hext hnd st
      st ps r st' ps' rfl hr with ⟨-, rfl⟩ | ⟨-, s₁, bodies, hreg, -, -, rfl⟩
  · exact ⟨trivial, hs⟩
  · refine ⟨trivial, ?_⟩
    unfold NoLimbsI at hs ⊢
    show envNoLimbsB ((mutualBlockKername iv.all, _) :: s₁.gdecls) = true
    rw [hreg.2.1]
    simpa [envNoLimbsB] using hs

/-- **The projection step returns a term without a λ named `limbs`** when the run on the major
does (`visitProj`), and keeps `NoLimbsI`. Counterpart: none. -/
theorem ResIn.visitProj {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat} {s : Name} {i : Nat}
    {e : Lean.Expr} (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hV : ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (visitExpr (m := PureM) fuel e)) :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitProj (m := PureM) (fuel + 1) s i e) := by
  rw [Erasure.visitProj]
  intro st tc ps r st' ps' hC hs h
  rw [runPure_bind] at h
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
  obtain ⟨rfl, hfc⟩ := EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps₁, h1⟩
  clear h1
  revert h2
  split
  · rename_i iv heq
    have hci : ci = .inductInfo iv := heq
    subst hci
    intro h2
    refine ResIn.bind (P := fun r => noLimbs r = true)
      (ResIn.register_inductive hdecls hirr hext (hnd _ _ hfc)) (fun _ _ => ?_)
      _ tc ps₁ r st' ps' hC hs h2
    dsimp only
    refine ResIn.bind (Pa := fun _ => True) ?_ fun _ _ => ?_
    · exact ResIn.of_invIn (InvIn.getOrFail _ _) fun _ => trivial
    · exact ResIn.bind hV fun t ht => ResIn.pure (by simpa [noLimbs] using ht)
  · intro h2
    exact ResIn.throwM (C := fun tc => tc.config = cfg) (I := NoLimbsI)
      (P := fun r => noLimbs r = true) _ _ tc ps₁ r st' ps' hC hs h2

end

end EraseProof.Machine.Iface7
