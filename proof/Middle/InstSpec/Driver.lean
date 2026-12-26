import Middle.InstSpec.IotaChain

/-!
# The driver: Peregrine's `specialize_instances_program_pres`

Peregrine proves (`specialize_instances_program_gstages`, `EInstanceSpecialize.v:1551`) that the
output of the driver is reached from its input by a chain of stages (`drive_env_gstages`, with the
well-formedness invariants `spec_inv`, `chain_inv`), and derives `specialize_instances_program_pres`
(`:1566`) from `gstages_eval`. Here:

* `SpecHyp p`: the chain of stages for one program (Peregrine's `specialize_instances_program_gstages`
  at `p`), proved for inputs with a well-formed environment in `Chain.lean`
  (`specHyp_of_wf`, `specializeInstancesProgram_pres_wf`);
* `specializeInstancesProgram_pres`: Peregrine's theorem from it, with `spec_rel` (`specRel`)
  as the relation of the values; `specializeInstancesProgram_fo`: first-order results;
* `specHyp_of_noSpec`: `SpecHyp p` holds when the driver generates no specialisation
  (`noSpec p`, Boolean): the output is then the local reducer on every body and on the main term
  (`driveEnv_noSpec`), one stage (`reduceProgram_gstage`).
-/

open Lean EraseProof

namespace Middle.InstSpec

/-! ## Redirection with an empty memo table is the identity -/

mutual
theorem redirect_nil (L : GlobalDeclarations) : ∀ (t : LBTerm) (sp : List LBTerm),
    redirect L [] sp t = mkApps t sp
  | .app hd arg, sp => by
    simp only [redirect]
    rw [redirect_nil L arg [], redirect_nil L hd]
    rfl
  | .const nm, sp => by
    simp only [redirect]
    split
    · simp [lookupSpec]
    · rfl
  | .lambda na b, sp => by simp only [redirect]; rw [redirect_nil L b []]; rfl
  | .letIn na v b, sp => by simp only [redirect]; rw [redirect_nil L v [], redirect_nil L b []]; rfl
  | .case ip d brs, sp => by simp only [redirect]; rw [redirect_nil L d [], redirectB_nil L brs]; rfl
  | .proj p c, sp => by simp only [redirect]; rw [redirect_nil L c []]; rfl
  | .fix ds i, sp => by simp only [redirect]; rw [redirectD_nil L ds]
  | .construct i c as, sp => by simp only [redirect]; rw [redirectL_nil L as]
  | .box, sp => by simp only [redirect]
  | .bvar _, sp => by simp only [redirect]
  | .fvar _, sp => by simp only [redirect]
  | .prim _, sp => by simp only [redirect]
theorem redirectL_nil (L : GlobalDeclarations) : ∀ as : List LBTerm, redirectL L [] as = as
  | [] => rfl
  | a :: as => by simp only [redirectL]; rw [redirect_nil L a [], redirectL_nil L as]; rfl
theorem redirectB_nil (L : GlobalDeclarations) :
    ∀ bs : List (List BinderName × LBTerm), redirectB L [] bs = bs
  | [] => rfl
  | (_, b) :: bs => by simp only [redirectB]; rw [redirect_nil L b [], redirectB_nil L bs]; rfl
theorem redirectD_nil (L : GlobalDeclarations) :
    ∀ ds : List (@FixDef LBTerm), redirectD L [] ds = ds
  | [] => rfl
  | ⟨_, b, _⟩ :: ds => by simp only [redirectD]; rw [redirect_nil L b [], redirectD_nil L ds]; rfl
end

/-! ## The memo table and the output environment grow together -/

/-- `st'` extends `st`: entries added on top of the memo table and of the output environment, none
added to the environment when none is added to the table. -/
def Grows (st st' : SpecState) : Prop :=
  ∃ (added : List (DKey × Kername)) (addedEnv : GlobalDeclarations),
    st'.1.1 = added ++ st.1.1 ∧ st'.1.2 = addedEnv ++ st.1.2 ∧ (added = [] → addedEnv = [])

theorem Grows.refl (st : SpecState) : Grows st st := ⟨[], [], by simp, by simp, fun _ => rfl⟩

theorem Grows.trans {a b c : SpecState} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c := by
  obtain ⟨x₁, y₁, e₁, f₁, g₁⟩ := h₁
  obtain ⟨x₂, y₂, e₂, f₂, g₂⟩ := h₂
  refine ⟨x₂ ++ x₁, y₂ ++ y₁, by rw [e₂, e₁, List.append_assoc], by rw [f₂, f₁, List.append_assoc], ?_⟩
  intro h
  rw [List.append_eq_nil_iff] at h
  rw [g₂ h.1, g₁ h.2]; rfl

theorem specKey_grows (L : GlobalDeclarations) : ∀ (fuel : Nat) (stack : List DKey) (st : SpecState)
    (k : DKey), Grows st (specKey L fuel stack st k)
  | 0, _, st, _ => Grows.refl st
  | fuel + 1, stack, ((seen, env), 0), k => by simp only [specKey]; exact Grows.refl _
  | fuel + 1, stack, ((seen, env), budget' + 1), k => by
    have hf : ∀ (keys : List DKey) (st₀ : SpecState), Grows st₀
        (keys.foldl (specKey L fuel (k :: stack)) st₀) := by
      intro keys
      induction keys with
      | nil => intro st₀; exact Grows.refl _
      | cons k' ks ih => intro st₀; exact (specKey_grows L fuel _ st₀ k').trans (ih _)
    simp only [specKey]
    split
    · exact Grows.refl _
    · split
      · exact Grows.refl _
      · rename_i b _
        have h₁ := hf (collectKeys L [] (specBody L b k.2)) ((seen, env), budget')
        split
        · exact h₁
        · exact h₁.trans ⟨[_], [_], rfl, rfl, fun h => by cases h⟩

theorem specKeys_grows (L : GlobalDeclarations) (keys : List DKey) (seen : List (DKey × Kername))
    (env : GlobalDeclarations) :
    ∃ (added : List (DKey × Kername)) (addedEnv : GlobalDeclarations),
      (specKeys L keys seen env).1 = added ++ seen ∧ (specKeys L keys seen env).2 = addedEnv ++ env ∧
      (added = [] → addedEnv = []) := by
  have hf : ∀ (keys : List DKey) (st₀ : SpecState), Grows st₀
      (keys.foldl (specKey L specializeFuel []) st₀) := by
    intro keys
    induction keys with
    | nil => intro st₀; exact Grows.refl _
    | cons k' ks ih => intro st₀; exact (specKey_grows L _ _ st₀ k').trans (ih _)
  exact hf keys ((seen, env), specializeFuel)

/-- The memo table of the driver at the end (every specialisation it generates). -/
def specSeen (p : Prog) : List (DKey × Kername) :=
  let acc := p.1.foldr (driveDecl p.1) ([], [])
  (specKeys p.1 (collectKeys p.1 [] p.2) acc.1 acc.2).1

/-- The driver generates no specialisation (Boolean). -/
def noSpec (p : Prog) : Bool := (specSeen p).isEmpty

theorem driveFold_noSpec (L : GlobalDeclarations) : ∀ ds : GlobalDeclarations,
    (ds.foldr (driveDecl L) ([], [])).1 = [] →
      (ds.foldr (driveDecl L) ([], [])).2 = ds.map fun e => (e.1, redDecl L [] e.2)
  | [], _ => rfl
  | kd :: ds, h => by
    simp only [List.foldr_cons, driveDecl] at h ⊢
    obtain ⟨added, addedEnv, e₁, e₂, e₃⟩ := specKeys_grows L (bodyKeys L kd.2)
      (ds.foldr (driveDecl L) ([], [])).1 (ds.foldr (driveDecl L) ([], [])).2
    rw [e₁] at h ⊢
    rw [List.append_eq_nil_iff] at h
    rw [e₂, e₃ h.1, h.1, h.2, List.nil_append, List.nil_append, driveFold_noSpec L ds h.2]
    rfl

theorem redDecl_nil (L : GlobalDeclarations) (d : GlobalDecl) :
    redDecl L [] d = match d with
      | .constantDecl cb => .constantDecl ⟨cb.cst_body.map (specializeInstances L)⟩
      | d => d := by
  cases d with
  | constantDecl cb =>
    simp only [redDecl]
    congr 2
    cases cb.cst_body with
    | none => rfl
    | some b => simp [redirect_nil, mkApps]
  | inductiveDecl _ => rfl

/-- **Without specialisations the driver is the local reducer.** -/
theorem driveEnv_noSpec {p : Prog} (h : noSpec p = true) :
    specializeInstancesProgram p = reduceProgram p := by
  simp only [noSpec, List.isEmpty_iff] at h
  simp only [specSeen] at h
  simp only [specializeInstancesProgram, driveEnv, reduceProgram]
  obtain ⟨added, addedEnv, e₁, e₂, e₃⟩ := specKeys_grows p.1 (collectKeys p.1 [] p.2)
    (p.1.foldr (driveDecl p.1) ([], [])).1 (p.1.foldr (driveDecl p.1) ([], [])).2
  rw [e₁] at h
  rw [List.append_eq_nil_iff] at h
  rw [e₁, e₂, e₃ h.1, h.1, h.2, List.nil_append, List.nil_append,
    driveFold_noSpec p.1 p.1 h.2, redirect_nil]
  simp only [mkApps]
  congr 1
  apply List.map_congr_left
  intro e _
  obtain ⟨kn, d⟩ := e
  cases d with
  | constantDecl cb =>
    obtain ⟨ob⟩ := cb
    cases ob <;> simp [redDecl, redirect_nil, mkApps]
  | inductiveDecl _ => rfl

/-! ## The hypothesis `SpecHyp` and the theorem -/

/-- The output of instance specialisation is reached from its input by a chain of stages.
Reference: `specialize_instances_program_gstages` (`EInstanceSpecialize.v:1551`), proved there
from `wf_eprogram` through `drive_env_gstages`; here in `Chain.lean` from `wfEnvB` (`specHyp_of_wf`)
and below without specialisations (`specHyp_of_noSpec`). -/
structure SpecHyp (p : Prog) : Prop where
  chain : gstages p (specializeInstancesProgram p)

/-- `SpecHyp p` holds when the driver generates no specialisation. -/
theorem specHyp_of_noSpec {p : Prog} (hcl : BodiesClosed p.1) (hc : closedn 0 p.2 = true)
    (h : noSpec p = true) : SpecHyp p :=
  ⟨by rw [driveEnv_noSpec h]; exact .one (reduceProgram_gstage hcl hc)⟩

/-- Reference: `spec_rel`. -/
def specRel (p p' : Prog) (v v' : LBTerm) : Prop := gchain p p' v v'

/-- **Instance specialisation preserves evaluation.** Reference:
`specialize_instances_program_pres` (`EInstanceSpecialize.v:1566`): for `wf_eprogram` and
`eval_eprogram extra_wcbv_flags p v`, the specialised program evaluates to `v'` with
`spec_rel p (specialize_instances_program p) v v'`; here for `LBEval defaultFlags`, from the
hypothesis `SpecHyp p`. -/
theorem specializeInstancesProgram_pres (p : Prog) (v : LBTerm) (hs : SpecHyp p)
    (hev : LBEval defaultFlags p.1 p.2 v) :
    ∃ v', LBEval defaultFlags (specializeInstancesProgram p).1 (specializeInstancesProgram p).2 v' ∧
      specRel p (specializeInstancesProgram p) v v' :=
  gstages_eval hs.chain v hev

/-- **With first-order results**: the same value. -/
theorem specializeInstancesProgram_fo {p : Prog} {v : LBTerm} (hs : SpecHyp p)
    (hev : LBEval defaultFlags p.1 p.2 v) (hfo : EraseProof.Boundary.FoSat p.1 v) :
    LBEval defaultFlags (specializeInstancesProgram p).1 (specializeInstancesProgram p).2 v ∧
      EraseProof.Boundary.FoSat (specializeInstancesProgram p).1 v :=
  gstages_fo hs.chain hev hfo

theorem gstages.closed_main {p q : Prog} (h : gstages p q) : closedn 0 p.2 = true →
    closedn 0 q.2 = true := by
  induction h with
  | refl => exact id
  | step hs _ ih => exact fun _ => ih (G.closedn hs.rel 0 hs.closed)

/-- The route's stage `specProgram n` (the driver, then `n` rounds of the local reducer) is a chain
of stages under the open step. -/
theorem specProgram_gstages (n : Nat) {p : Prog} (hs : SpecHyp p) (hcl : BodiesClosed p.1)
    (hc : closedn 0 p.2 = true) : gstages p (specProgram n p) := by
  have h₁ := hs.chain
  refine h₁.trans (reduceRounds_gstages n (h₁.closed_env hcl) ?_)
  exact gstages.closed_main h₁ hc

end Middle.InstSpec
