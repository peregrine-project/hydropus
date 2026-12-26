import Middle.InstSpec.Static

/-!
# Whole-program stages and chains (Peregrine's `gstage`, `gstages`, `gchain`)

`gstage p p'` (`ESpecRel.v:670`): closed environments with agreeing inductives and `G`-related
constant bodies, a closed main term of `p` related by `G` to the main term of `p'`. `gstages`: a
chain of stages; `gchain`: the relation of the values at the two ends, one `Gv` link per stage;
`gstages_eval` (`ESpecRel.v:694`): the end of a chain of stages evaluates to a value related by
`gchain` to the value of its start. On first-order values `Gv` and `gchain` are equality
(`Gv.eq_of_foSat`, `gchain.eq_of_foSat`).

The local reducer on every body and on the main term is one stage (`reduceProgram_gstage`); its
rounds are a chain (`reduceRounds_gstages`).
-/

open Lean EraseProof

namespace Middle.InstSpec

/-- A λ□ program. -/
abbrev Prog := GlobalDeclarations × LBTerm

/-- Reference: `gstage`. -/
structure gstage (p p' : Prog) : Prop where
  cl : BodiesClosed p.1
  cl' : BodiesClosed p'.1
  env : GEnv p.1 p'.1
  closed : closedn 0 p.2 = true
  rel : G p.1 p'.1 p.2 p'.2

/-- Reference: `gstages`. -/
inductive gstages : Prog → Prog → Prop
  | refl (p : Prog) : gstages p p
  | step {p p' p'' : Prog} : gstage p p' → gstages p' p'' → gstages p p''

theorem gstages.trans {p p' p'' : Prog} (h : gstages p p') (h' : gstages p' p'') : gstages p p'' := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact .step hs (ih h')

theorem gstages.one {p p' : Prog} (h : gstage p p') : gstages p p' := .step h (.refl _)

/-- The values at the two ends of a chain of stages. Reference: `gchain`. -/
inductive gchain : Prog → Prog → LBTerm → LBTerm → Prop
  | refl (p : Prog) (v : LBTerm) : gchain p p v v
  | step {p p' p'' : Prog} {v v' v'' : LBTerm} : gstage p p' → Gv p.1 p'.1 v v' →
      gchain p' p'' v' v'' → gchain p p'' v v''

theorem gstages.closed_env {p p' : Prog} (h : gstages p p') (hc : BodiesClosed p.1) :
    BodiesClosed p'.1 := by
  induction h with
  | refl => exact hc
  | step hs _ ih => exact ih hs.cl'

/-- Reference: `gstages_eval`. -/
theorem gstages_eval {p p' : Prog} (h : gstages p p') :
    ∀ v, LBEval defaultFlags p.1 p.2 v →
      ∃ v', LBEval defaultFlags p'.1 p'.2 v' ∧ gchain p p' v v' := by
  induction h with
  | refl p => intro v ev; exact ⟨v, ev, .refl _ _⟩
  | step hs _ ih =>
    intro v ev
    obtain ⟨v', ev', hv⟩ := G_simulation hs.cl hs.cl' hs.env hs.closed hs.rel ev
    obtain ⟨v'', ev'', hch⟩ := ih v' ev'
    exact ⟨v'', ev'', .step hs hv hch⟩

/-! ## First-order values -/

theorem GvL.eq_of_forall {lenv lenv' : GlobalDeclarations} :
    ∀ {args as' : List LBTerm}, (∀ a ∈ args, ∀ x, Gv lenv lenv' a x → x = a) →
      GvL lenv lenv' args as' → as' = args
  | [], [], _, .nil => rfl
  | a :: args, _ :: _, ih, .cons ha has => by
    rw [ih a List.mem_cons_self _ ha,
      GvL.eq_of_forall (fun b hb x hx => ih b (List.mem_cons_of_mem _ hb) x hx) has]

/-- On a first-order value `Gv` is equality. -/
theorem Gv.eq_of_foSat {lenv lenv' lenv₀ : GlobalDeclarations} {w x : LBTerm}
    (hw : EraseProof.Boundary.FoSat lenv₀ w) (h : Gv lenv lenv' w x) : x = w := by
  induction hw generalizing x with
  | box => exact Gv.box_inv h
  | prim => cases h; rfl
  | construct _ _ ih =>
    obtain ⟨as', rfl, gas⟩ := Gv.ctorApps_inv h
    rw [GvL.eq_of_forall (fun a ha x hx => ih a ha hx) gas]

/-- On a first-order value `gchain` is equality: Peregrine's `spec_rel` with first-order results. -/
theorem gchain.eq_of_foSat {lenv₀ : GlobalDeclarations} {p p' : Prog} {v v' : LBTerm}
    (h : gchain p p' v v') (hv : EraseProof.Boundary.FoSat lenv₀ v) : v' = v := by
  induction h with
  | refl => rfl
  | step _ hgv _ ih =>
    obtain rfl := Gv.eq_of_foSat hv hgv
    exact ih hv

/-! ## The local reducer on every body is one stage -/

/-- `f` on every constant body. -/
def mapBodies (f : LBTerm → LBTerm) (lenv : GlobalDeclarations) : GlobalDeclarations :=
  lenv.map fun (kn, d) => (kn, match d with
    | .constantDecl cb => .constantDecl ⟨cb.cst_body.map f⟩
    | d => d)

theorem find?_mapBodies (f : LBTerm → LBTerm) (lenv : GlobalDeclarations) (q : Kername → Bool) :
    (mapBodies f lenv).find? (fun e => q e.1) = (lenv.find? (fun e => q e.1)).map
      (fun e => (e.1, match e.2 with
        | .constantDecl cb => .constantDecl ⟨cb.cst_body.map f⟩
        | d => d)) := by
  unfold mapBodies
  rw [List.find?_map]
  rfl

theorem lookupConst_mapBodies (f : LBTerm → LBTerm) (lenv : GlobalDeclarations) (c : Kername) :
    lookupConst (mapBodies f lenv) c = (lookupConst lenv c).map (fun cb => ⟨cb.cst_body.map f⟩) := by
  unfold lookupConst
  rw [find?_mapBodies f lenv (· == c)]
  cases lenv.find? (fun e => e.1 == c) with
  | none => rfl
  | some e =>
    obtain ⟨kn, d⟩ := e
    cases d <;> rfl

theorem lookupInd_mapBodies (f : LBTerm → LBTerm) (lenv : GlobalDeclarations) (i : InductiveId) :
    lookupInd (mapBodies f lenv) i = lookupInd lenv i := by
  unfold lookupInd
  rw [find?_mapBodies f lenv (· == i.mutualBlockName)]
  cases lenv.find? (fun e => e.1 == i.mutualBlockName) with
  | none => rfl
  | some e =>
    obtain ⟨kn, d⟩ := e
    cases d <;> rfl

/-- A map of the bodies and the main term by a function related by `G` in every pair of
environments (the local reducer, `G_specialize`) is one stage. -/
theorem mapBodies_gstage (f : LBTerm → LBTerm)
    (hf : ∀ (L L' : GlobalDeclarations) (t : LBTerm), G L L' t (f t)) {p : Prog}
    (hcl : BodiesClosed p.1) (hc : closedn 0 p.2 = true) :
    gstage p (mapBodies f p.1, f p.2) where
  cl := hcl
  cl' := by
    intro kn cb b hl hb
    rw [lookupConst_mapBodies, Option.map_eq_some_iff] at hl
    obtain ⟨cb₀, hl₀, rfl⟩ := hl
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨b₀, hb₀, rfl⟩ := hb
    exact G.closedn (hf p.1 p.1 b₀) 0 (hcl _ _ _ hl₀ hb₀)
  env := {
    const := by
      intro c cb b hl hb
      refine ⟨⟨cb.cst_body.map f⟩, f b, by rw [lookupConst_mapBodies, hl]; rfl, by simp [hb], hf _ _ b⟩
    ind := fun i => lookupInd_mapBodies f p.1 i }
  closed := hc
  rel := hf _ _ p.2

theorem reduceProgram_eq (p : Prog) :
    reduceProgram p = (mapBodies (specializeInstances p.1) p.1, specializeInstances p.1 p.2) := rfl

/-- One round of the local reducer is a stage. -/
theorem reduceProgram_gstage {p : Prog} (hcl : BodiesClosed p.1) (hc : closedn 0 p.2 = true) :
    gstage p (reduceProgram p) := by
  rw [reduceProgram_eq]
  exact mapBodies_gstage _ (fun _ _ t => G_specialize p.1 t) hcl hc

/-- The rounds of the local reducer are a chain of stages. -/
theorem reduceRounds_gstages : ∀ (n : Nat) {p : Prog}, BodiesClosed p.1 → closedn 0 p.2 = true →
    gstages p (reduceRounds n p)
  | 0, _, _, _ => .refl _
  | n + 1, p, hcl, hc => by
    have hs := reduceProgram_gstage hcl hc
    exact .step hs (reduceRounds_gstages n hs.cl' (G.closedn hs.rel 0 hc))

end Middle.InstSpec
