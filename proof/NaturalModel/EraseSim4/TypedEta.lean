import NaturalModel.EraseSim4.TypedCtor
import NaturalModel.EraseSim4.TypedCases

/-!
# η-expanded constructor spines at the λ□ level

An unsaturated constructor spine erases on the left as its η-expansion: `r` λs around the
constructor applied to the erased arguments (terms, not evaluated) and to the bound variables.
On the right, the erasure of Metalean's frontend constructor term applied to the arguments
reduces to the λs around the constructor applied to the arguments' *values* and the bound
variables. In the typed relation no transfer between the term form and the value form on the
right is needed: the left terms are related to the right values directly (`crt_of_eval_right`),
and the left steps are not counted.

`crt_ctorEta`: the two λ-telescopes are related at `piN Ds (ind I ps)` when the arguments are.
-/

namespace NaturalModel.EraseSim4

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- The bound variables `#(r-1) … #0`. -/
def boundVarsR (r : Nat) : List LBTerm := (List.range r).map fun q => .bvar (r - 1 - q)

theorem csubst_boundVarsR (w : LBTerm) (r : Nat) :
    (boundVarsR (r + 1)).map (csubst w r) = w :: boundVarsR r := by
  simp only [boundVarsR, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [csubst]
  · apply List.map_congr_left
    intro q hq
    have := List.mem_range.mp hq
    simp only [Function.comp_apply, csubst]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1; omega

theorem csubst_mkApps' (t : LBTerm) (k : Nat) :
    ∀ (f : LBTerm) (as : List LBTerm), csubst t k (mkApps f as) = mkApps (csubst t k f) (as.map (csubst t k))
  | _, [] => rfl
  | f, a :: as => by
    show csubst t k (mkApps (.app f a) as) = _
    rw [csubst_mkApps' t k (.app f a) as]; rfl

/-- **η-expanded constructor spines** (typed, λ□ level): the left λs around the constructor
applied to argument terms, against the right λs around it applied to the arguments' values, are
related at the skeleton of the remaining fields (the realizability predicate assumed total). -/
theorem crt_ctorEta (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {I : InductiveId} {ps : List TyC} {c : Nat}
    {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv I c = some (mdecl, idecl, cdecl)) {fts : List TyC}
    (hsig : T.sig I ps c = some fts) (hfts : fts.length = cdecl.nargs) :
    ∀ (r k : Nat) (ls rs : List LBTerm), ls.length = rs.length →
      ls.length + r = mdecl.npars + cdecl.nargs → mdecl.npars ≤ ls.length →
      (∀ q, q < mdecl.npars → ls[q]? = some .box ∧ rs[q]? = some .box) →
      (∀ q a b A, mdecl.npars ≤ q → ls[q]? = some a → rs[q]? = some b →
        fts[q - mdecl.npars]? = some A → closedn 0 a = true ∧ closedn 0 b = true ∧ CRT fl lenv T k A a b) →
      CRT fl lenv T k (piN (fts.drop (ls.length - mdecl.npars)) (.ind I ps))
        (lams r (mkApps (.construct I c List.nil) (ls ++ boundVarsR r)))
        (lams r (mkApps (.construct I c List.nil) (rs ++ boundVarsR r))) := by
  intro r
  induction r with
  | zero =>
    intro k ls rs hl hlen hnp hpar hfld
    have hd : fts.drop (ls.length - mdecl.npars) = List.nil := List.drop_of_length_le (by omega)
    rw [hd]
    have h := crt_ctorSpine hcl hfl hlk hsig hfts ls rs (by omega) (by omega) hpar hfld
      (fun _ _ _ _ => hrz (.ind I ps) _)
    simpa [piN, lams, boundVarsR] using h
  | succ r ih =>
    intro k ls rs hl hlen hnp hpar hfld
    have hdl : ls.length - mdecl.npars < fts.length := by omega
    have hdrop : fts.drop (ls.length - mdecl.npars) =
        fts[ls.length - mdecl.npars] :: fts.drop (ls.length - mdecl.npars + 1) :=
      List.drop_eq_getElem_cons hdl
    rw [hdrop]
    have hcls : ∀ x ∈ ls, closedn 0 x = true := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
      by_cases hq' : q < mdecl.npars
      · have := (hpar q hq').1; rw [List.getElem?_eq_getElem hq] at this
        rw [Option.some.inj this]; rfl
      · exact (hfld q ls[q] rs[q] _ (by omega) (List.getElem?_eq_getElem hq)
          (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))).1
    have hcrs : ∀ x ∈ rs, closedn 0 x = true := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
      by_cases hq' : q < mdecl.npars
      · have := (hpar q hq').2; rw [List.getElem?_eq_getElem hq] at this
        rw [Option.some.inj this]; rfl
      · exact (hfld q ls[q] rs[q] _ (by omega) (List.getElem?_eq_getElem (by omega))
          (List.getElem?_eq_getElem hq) (List.getElem?_eq_getElem (by omega))).2.1
    have hsub : ∀ (xs : List LBTerm) (w : LBTerm), (∀ x ∈ xs, closedn 0 x = true) →
        csubst w 0 (lams r (mkApps (.construct I c List.nil) (xs ++ boundVarsR (r + 1)))) =
          lams r (mkApps (.construct I c List.nil) ((xs ++ [w]) ++ boundVarsR r)) := by
      intro xs w hxs
      rw [csubst_lams, Nat.zero_add, csubst_mkApps', List.map_append, csubst_boundVarsR]
      have : xs.map (csubst w r) = xs := by
        conv => rhs; rw [← List.map_id xs]
        exact List.map_congr_left fun x hx => TargetSubst.csubst_closedn w x 0 r (hxs x hx) (Nat.zero_le _)
      rw [this]
      simp [csubst, csubstL]
    have hclam : ∀ xs : List LBTerm, (∀ x ∈ xs, closedn 0 x = true) → xs.length + (r + 1) = mdecl.npars + cdecl.nargs →
        closedn 0 (lams (r + 1) (mkApps (.construct I c List.nil) (xs ++ boundVarsR (r + 1)))) = true := by
      intro xs hxs _
      rw [closedn_lams]
      refine cl_mkApps.mpr ⟨rfl, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact TargetLift.closedn_mono _ 0 _ (hxs x hx) (Nat.zero_le _)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        have := List.mem_range.mp hq
        simp [closedn]; try omega
    refine crt_of_vrt (.atom rfl) (.atom rfl) (vrt_pi_intro ⟨hclam ls hcls hlen, hclam rs hcrs (by omega),
      .atom rfl, .atom rfl⟩ (hrz _ _) fun j hj va wa hcv hr i hi r' hk => ?_)
    have hk' := appK_lambda hk
    change LBEvalN fl lenv (csubst wa 0 (lams r (mkApps (.construct I c List.nil)
      (rs ++ boundVarsR (r + 1))))) r' i at hk'
    rw [hsub rs wa hcrs] at hk'
    have hIH := ih j (ls ++ [va]) (rs ++ [wa]) (by simp [hl]) (by simp; omega) (by simp; omega)
      (fun q hq => by
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        exact hpar q hq)
      (fun q a b A hq ha hb hA => by
        by_cases hql : q < ls.length
        · rw [List.getElem?_append_left hql] at ha
          rw [List.getElem?_append_left (by omega)] at hb
          obtain ⟨x₁, x₂, x₃⟩ := hfld q a b A hq ha hb hA
          exact ⟨x₁, x₂, crt_mono x₃ (by omega)⟩
        · have hq1 : q = ls.length := by
            have := (List.getElem?_eq_some_iff.mp ha).1; simp at this; omega
          subst hq1
          simp at ha; rw [hl] at hb; simp at hb
          subst ha hb
          rw [List.getElem?_eq_getElem hdl] at hA
          cases hA
          exact ⟨hcv.1, hcv.2.1, crt_of_vrt hcv.2.2.1 hcv.2.2.2 hr⟩)
    have e : (ls ++ [va]).length - mdecl.npars = ls.length - mdecl.npars + 1 := by simp; omega
    rw [e] at hIH
    obtain ⟨u, hu, hru⟩ := hIH i hi r' hk'
    refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
    change LBEval fl lenv (csubst va 0 (lams r (mkApps (.construct I c List.nil)
      (ls ++ boundVarsR (r + 1))))) u
    rw [hsub ls va hcls]; exact hu

end NaturalModel.EraseSim4
