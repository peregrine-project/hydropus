import Middle.LcnfCert.Ty

/-!
# The steps of the λ□ term are sound

* **`kstep_sound`**: every value of `t` is a value of `t'` when `KStep T L Γ t t'`.
* **`evals_sound`**: `s` has a value when `t` has one and `Evals T L Γ t s`.
* `noEval_sound`: a term with `NoEval` has no value.
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. Substitutions -/

theorem tfind_zip_map (f : LBTerm → LBTerm) : ∀ {ps : List FVarId} {as : List LBTerm} (x : FVarId),
    tfind (ps.zip (as.map f)) x = (tfind (ps.zip as) x).map f
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, a :: as, x => by
    simp only [List.map_cons, List.zip_cons_cons, tfind_cons]
    split
    · rfl
    · exact tfind_zip_map f x

theorem tfind_append (θ θ' : List (FVarId × LBTerm)) (x : FVarId) :
    tfind (θ ++ θ') x = (tfind θ x).or (tfind θ' x) := by
  unfold tfind
  rw [List.find?_append]
  cases List.find? (·.1 == x) θ <;> rfl

theorem tfind_zip_some {ps : List FVarId} {as : List LBTerm} (hl : ps.length = as.length) {x : FVarId} (hx : x ∈ ps) :
    ∃ a ∈ as, tfind (ps.zip as) x = some a := by
  induction ps generalizing as with
  | nil => cases hx
  | cons p ps ih =>
    cases as with
    | nil => simp at hl
    | cons a as =>
      rw [List.zip_cons_cons, tfind_cons]
      by_cases e : (p == x) = true
      · exact ⟨a, .head _, by simp [e]⟩
      · have hne : x ≠ p := fun h => e ((fv_beq_iff p x).mpr h.symm)
        obtain ⟨b, hb, h⟩ := ih (by simpa using hl) ((List.mem_cons.mp hx).resolve_left hne)
        exact ⟨b, .tail _ hb, by simp [e, h]⟩

theorem tfind_zip_none {ps : List FVarId} {as : List LBTerm} {x : FVarId} (hx : x ∉ ps) : tfind (ps.zip as) x = none := by
  induction ps generalizing as with
  | nil => rfl
  | cons p ps ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      rw [List.zip_cons_cons, tfind_cons]
      have : ¬ (p == x) = true := fun e => hx (by rw [(fv_beq_iff p x).mp e]; exact .head _)
      simp only [this]
      exact ih fun h => hx (.tail _ h)

theorem mem_of_tfind_zip {ps : List FVarId} {as : List LBTerm} {x : FVarId} {a : LBTerm}
    (h : tfind (ps.zip as) x = some a) : a ∈ as := by
  unfold tfind at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2

/-- **Parameters first, then the context.** -/
theorem fsub_zip (θ : List (FVarId × LBTerm)) (ps : List FVarId) (as : List LBTerm) (t : LBTerm) :
    fsub θ (fsub (ps.zip as) t) = fsub (ps.zip (as.map (fsub θ)) ++ θ) t := by
  rw [fsub_eq, fsub_eq, fsub_eq, fmap_fmap]
  congr 1
  funext x
  unfold fsubF
  rw [tfind_append, tfind_zip_map]
  cases tfind (ps.zip as) x with
  | none => simp [fmap]
  | some a => simp

/-- Two substitutions that agree on the free variables. -/
theorem fsub_congr {θ θ' : List (FVarId × LBTerm)} {t : LBTerm}
    (h : ∀ x, hasFVar x t = true → tfind θ x = tfind θ' x) : fsub θ t = fsub θ' t := by
  rw [fsub_eq, fsub_eq]
  exact fmap_congr t fun x hx => by unfold fsubF; rw [h x hx]

/-- A term scoped in the parameters does not read the context. -/
theorem fsub_zip_scoped {ps : List FVarId} {vs : List LBTerm} (hl : ps.length = vs.length) {t : LBTerm}
    (ht : ∀ x, hasFVar x t = true → x ∈ ps) (θ : List (FVarId × LBTerm)) : fsub (ps.zip vs ++ θ) t = fsub (ps.zip vs) t :=
  fsub_congr fun x hx => by
    obtain ⟨a, -, e⟩ := tfind_zip_some hl (ht x hx)
    rw [tfind_append, e]; rfl

mutual
/-- Opening at a new variable and replacing the variable by any term is the substitution for the index. -/
theorem open_fsub {z : FVarId} (v : LBTerm) : ∀ (b : LBTerm) (k : Nat), hasFVar z b = false →
    fsub ((z, v) :: []) (csubst (.fvar z) k b) = csubst v k b
  | .box, _, _ | .const _, _, _ | .prim _, _, _ => rfl
  | .bvar n, k, _ => by
    by_cases h1 : k = n
    · subst h1; simp only [csubst, ite_true]; exact fsub_here z v []
    · by_cases h2 : k < n <;> simp [csubst, h1, h2, fsub, fmap]
  | .fvar x, k, h => by
    have : (z == x) = false := by simpa [hasFVar, Bool.beq_comm] using h
    simp only [csubst]
    rw [fsub_eq]
    simp [fmap, fsubF_cons, this, fsubF_nil]
  | .lambda _ b, k, h => by
    simp only [csubst]; rw [fsub_lambda, open_fsub v b (k + 1) (by simpa [hasFVar] using h)]
  | .letIn _ b b', k, h => by
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    simp only [csubst]; rw [fsub_letIn, open_fsub v b k h.1, open_fsub v b' (k + 1) h.2]
  | .app f a, k, h => by
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    simp only [csubst]; rw [fsub_app, open_fsub v f k h.1, open_fsub v a k h.2]
  | .construct i n as, k, h => by
    simp only [csubst]
    show LBTerm.construct i n (fmapL (fsubF ((z, v) :: [])) (csubstL _ k as)) = _
    rw [open_fsubL v as k (by simpa [hasFVar] using h)]
  | .case ip c brs, k, h => by
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    simp only [csubst]; rw [fsub_case, open_fsub v c k h.1, open_fsubB v brs k h.2]
  | .proj p c, k, h => by
    simp only [csubst]; rw [fsub_proj, open_fsub v c k (by simpa [hasFVar] using h)]
  | .fix defs i, k, h => by
    simp only [csubst]
    show LBTerm.fix (fmapD (fsubF ((z, v) :: [])) (csubstD _ (k + defs.length) defs)) i = _
    rw [open_fsubD v defs _ (by simpa [hasFVar] using h)]
theorem open_fsubL {z : FVarId} (v : LBTerm) : ∀ (as : List LBTerm) (k : Nat), hasFVarL z as = false →
    fmapL (fsubF ((z, v) :: [])) (csubstL (.fvar z) k as) = csubstL v k as
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [hasFVarL, Bool.or_eq_false_iff] at h
    simp only [csubstL, fmapL]; rw [← fsub_eq, open_fsub v a k h.1, open_fsubL v as k h.2]
theorem open_fsubB {z : FVarId} (v : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), hasFVarB z bs = false →
    fmapB (fsubF ((z, v) :: [])) (csubstB (.fvar z) k bs) = csubstB v k bs
  | [], _, _ => rfl
  | (ns, b) :: bs, k, h => by
    simp only [hasFVarB, Bool.or_eq_false_iff] at h
    simp only [csubstB, fmapB]; rw [← fsub_eq, open_fsub v b _ h.1, open_fsubB v bs k h.2]
theorem open_fsubD {z : FVarId} (v : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), hasFVarD z ds = false →
    fmapD (fsubF ((z, v) :: [])) (csubstD (.fvar z) k ds) = csubstD v k ds
  | [], _, _ => rfl
  | ⟨n, b, r⟩ :: ds, k, h => by
    simp only [hasFVarD, Bool.or_eq_false_iff] at h
    simp only [csubstD, fmapD]; rw [← fsub_eq, open_fsub v b _ h.1, open_fsubD v ds k h.2]
end

section Steps
variable {T : Tab} {L : List Lem} {Γ : Ctx} {θ : List (FVarId × LBTerm)}

/-- `fsub_open` without a condition on the value. -/
theorem fsub_open' (hθ : KInvG T Γ θ) {z : FVarId} {b : LBTerm} (hz : hasFVar z b = false) (v : LBTerm) :
    fsub ((z, v) :: θ) (csubst (.fvar z) 0 b) = csubst v 0 (fsub θ b) := by
  have hcl : ClosedS ((z, .fvar z) :: θ) := closedS_cons hθ.closedS z rfl
  have hnf : ∀ x u, tfind θ x = some u → ∀ y, hasFVar y u = false := fun x u h => (hθ.vals x u h).2.1
  have e1 : fsub ((z, v) :: θ) (csubst (.fvar z) 0 b) =
      fsub ((z, v) :: []) (fsub ((z, .fvar z) :: θ) (csubst (.fvar z) 0 b)) := by
    rw [fsub_eq, fsub_eq, fsub_eq, fmap_fmap]
    congr 1
    funext x
    rw [fsubF_cons, fsubF_cons]
    by_cases e : (z == x) = true
    · simp only [e, ite_true, fmap, fsubF_cons, (fv_beq_iff z z).mpr rfl]
    · simp only [e]
      have hne : ¬ z = x := fun h => e ((fv_beq_iff z x).mpr h)
      unfold fsubF
      cases hx : tfind θ x with
      | none => simp [fmap, tfind, hne]
      | some u =>
        show u = fmap _ u
        have := fsub_noFV (hnf x u hx) ((z, v) :: [])
        rw [fsub_eq] at this; exact this.symm
  rw [e1, fsub_eq ((z, .fvar z) :: θ), fmap_csubst (closedS_fsubF hcl), ← fsub_eq]
  have e2 : fsub ((z, .fvar z) :: θ) (.fvar z) = .fvar z := fsub_here z _ θ
  rw [e2, fsub_cons_not hz]
  refine open_fsub v _ 0 ?_
  rw [fsub_eq]
  refine hasFVar_fmap b fun x hx => ?_
  unfold fsubF
  cases hx' : tfind θ x with
  | none =>
    simp only [Option.getD_none, hasFVar]
    cases h : (x == z)
    · rw [Bool.beq_comm]; exact h
    · rw [(fv_beq_iff x z).mp h, hz] at hx; cases hx
  | some u => exact hnf x u hx' z

/-! ## 2. Values by their form -/

theorem vform_val (hT : TabOK T) (hθ : KInvG T Γ θ) {s : LBTerm} (h : VForm T Γ s) : KVal T (fsub θ s) := by
  induction h with
  | @fvar x hx =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hθ.dom x hx)
    rw [fsub_fvar_of hv]; exact hθ.vals x v hv
  | box => exact kval_box
  | lambda hs => exact ⟨(scoped_closed hθ hs).1, (scoped_closed hθ hs).2, .atom rfl⟩
  | fix hs => exact ⟨(scoped_closed hθ hs).1, (scoped_closed hθ hs).2, .atom rfl⟩
  | ctor hl hn _ ih =>
    rw [fsub_mkApps]
    refine kval_ctor hl (by simpa using hn) fun a ha => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ih b hb

theorem vform_args (hT : TabOK T) (hθ : KInvG T Γ θ) {as : List LBTerm} (h : ∀ a ∈ as, VForm T Γ a) :
    ValArgs T (as.map (fsub θ)) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have := vform_val hT hθ (h b hb)
  exact ⟨this.1, fun a' h' => this.eq h'⟩

/-- The image of a variable with an equation whose term is a value. -/
theorem eq_val (hT : TabOK T) (hθ : KInvG T Γ θ) {x : FVarId} {s : LBTerm} (hK : (x, s) ∈ Γ.K) (hs : VForm T Γ s) :
    fsub θ (.fvar x) = fsub θ s := by
  obtain ⟨v, hv, he⟩ := hθ.eqs x s hK
  rw [fsub_fvar_of hv]; exact (vform_val hT hθ hs).eq he

theorem box_eval {r : LBTerm} (h : LBEval defaultFlags T.lenv .box r) : r = .box := kval_box.eq h

theorem mkApps_construct_ne_box {i : InductiveId} {c : Nat} {as : List LBTerm} : mkApps (.construct i c []) as ≠ .box := by
  intro h
  have := congrArg headOf h
  simp [headOf_mkApps, headOf] at this

theorem fsub_iotaRed (hθ : ClosedS θ) (pars : Nat) (as : List LBTerm) (br : List BinderName × LBTerm) :
    fsub θ (iotaRed pars as br) = iotaRed pars (as.map (fsub θ)) (br.1, fsub θ br.2) := by
  rw [iotaRed, iotaRed, fsub_eq, fmap_substl (closedS_fsubF hθ), List.map_reverse, List.map_drop]

theorem fmapB_get {brs : List (List BinderName × LBTerm)} {c : Nat} {br : List BinderName × LBTerm}
    (h : brs[c]? = some br) : (fmapB (fsubF θ) brs)[c]? = some (br.1, fsub θ br.2) := by
  rw [fmapB_eq, List.getElem?_map, h]; rfl

theorem numArg_num (hθ : KInvG T Γ θ) {as : List LBTerm} (h : ∀ a ∈ as, NumArg T Γ a) :
    ∃ ns : List Nat, as.map (fsub θ) = ns.map (LM.Init.numL T.iid) := by
  induction as with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    obtain ⟨ns, e⟩ := ih fun b hb => h b (.tail _ hb)
    cases h a (.head _) with
    | @lit n => exact ⟨n :: ns, by simp [e, fsub_numL]⟩
    | fvar hx =>
      obtain ⟨n, hn⟩ := hθ.nats _ hx
      exact ⟨n :: ns, by simp [e, fsub_fvar_of hn]⟩

/-! ## 3. Steps -/

/-- The rule `float`: a `case` moves out of a strict context. -/
theorem float_case (hθ : ClosedS θ) {z : FVarId} {E s : LBTerm} {ip : InductiveId × Nat}
    {brs : List (List BinderName × LBTerm)} (hs : StrictAt z E) (hcl : closedn 0 E = true) {r : LBTerm}
    (hr : LBEval defaultFlags T.lenv (fsub θ (fsub ((z, .case ip s brs) :: []) E)) r) :
    LBEval defaultFlags T.lenv (fsub θ (.case ip s (brs.map fun br => (br.1, fsub ((z, br.2) :: []) E)))) r := by
  rw [fsub_fsub1, fsub_case] at hr
  obtain ⟨sv, h1, h2⟩ := strict_eval hs θ hr
  rw [fsub_case]
  have key : ∀ (σ : List LBTerm) (B : LBTerm), LBEval defaultFlags T.lenv (substl σ B) sv →
      LBEval defaultFlags T.lenv (substl σ (fsub ((z, B) :: θ) E)) r := by
    intro σ B hB
    rw [substl_fsub_strict hθ hs hcl]
    refine strict_congr hs θ (fun v hv => ?_) r h2
    rw [Test.LBEval.deterministic hv (LBEval.idem h1)]; exact hB
  cases h1 with
  | @iota _ ind c args pars cdecl _ br _ e1 g1 g2 g3 g4 g5 g6 =>
    rw [fmapB_eq, List.getElem?_map, Option.map_eq_some_iff] at g3
    obtain ⟨b0, g3, rfl⟩ := g3
    refine .iota (br := (b0.1, fsub ((z, fsub θ b0.2) :: θ) E)) e1 g1 g2 ?_ g4 g5 (key _ _ g6)
    rw [fmapB_eq, List.getElem?_map, List.getElem?_map, g3]
    simp only [Option.map_some]
    rw [← fsub_eq, fsub_fsub1]
  | iotaBlock h => cases h
  | @iotaSing _ ind pars _ n f _ e1 g1 g2 g3 g4 =>
    rw [fmapB_eq] at g3
    match brs, g3 with
    | (ns, b) :: .nil, g3 =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at g3
      obtain ⟨rfl, rfl⟩ := g3
      refine .iotaSing (n := ns) (f := fsub ((z, fsub θ b) :: θ) E) e1 g1 g2 ?_ (key _ _ g4)
      simp only [fmapB_eq, List.map_cons, List.map_nil]
      rw [← fsub_eq, fsub_fsub1]
  | atom h => simp [lbAtom] at h

/-- **A step keeps every value.** `t` need not be scoped. -/
theorem kstep_sound (hT : TabOK T) (hL : ∀ l ∈ L, LemOK T l) {t t' : LBTerm}
    (h : KStep T L Γ t t') (hθ : KInvG T Γ θ) {r : LBTerm}
    (hr : LBEval defaultFlags T.lenv (fsub θ t) r) : LBEval defaultFlags T.lenv (fsub θ t') r := by
  induction h generalizing θ r with
  | refl => exact hr
  | trans _ _ ih1 ih2 => exact ih2 hθ (ih1 hθ hr)
  | strict hz _ ih =>
    rw [fsub_fsub1] at hr ⊢
    exact strict_congr hz θ (fun v hv => ih hθ hv) r hr
  | beta ha =>
    rw [fsub_app, fsub_lambda] at hr
    rw [fsub_eq, fmap_csubst (closedS_fsubF hθ.closedS), ← fsub_eq]
    exact beta_inv' (fun a' h' => (vform_val hT hθ ha).eq h') hr
  | betaLet =>
    rw [fsub_app, fsub_lambda] at hr
    obtain ⟨-, a', ha⟩ := app_inv hr
    rw [fsub_letIn]
    exact .zeta ha (beta_inv' (fun x hx => Test.LBEval.deterministic hx ha) hr)
  | zeta ha =>
    rw [fsub_letIn] at hr
    rw [fsub_eq, fmap_csubst (closedS_fsubF hθ.closedS), ← fsub_eq]
    exact zeta_inv' (fun a' h' => (vform_val hT hθ ha).eq h') hr
  | name hz _ hb hE =>
    rw [fsub_fsub1] at hr
    obtain ⟨sv, h1, h2⟩ := strict_eval hz θ hr
    rw [fsub_letIn]
    refine .zeta h1 ?_
    rw [← hE, fsub_open' hθ hb] at h2
    exact h2
  | letBody ha hy hK hb hb' _ _ ih => exact letBody_case hT hθ ha hy hK hb hb' (fun θ' h' r hr => ih h' hr) hr
  | letDrop hb =>
    rw [fsub_letIn] at hr
    obtain ⟨v, hv⟩ := letIn_inv hr
    have := zeta_inv' (fun x hx => Test.LBEval.deterministic hx hv) hr
    rwa [TargetSubst.csubst_closedn _ _ 0 0 (closedn_fsub hθ.closedS hb) (Nat.le_refl _)] at this
  | letId =>
    rw [fsub_letIn] at hr
    obtain ⟨v, hv⟩ := letIn_inv hr
    have h2 := zeta_inv' (fun x hx => Test.LBEval.deterministic hx hv) hr
    have e : csubst v 0 (fsub θ (.bvar 0)) = v := by simp [fsub, fmap, csubst]
    rw [e] at h2
    rw [Test.LBEval.deterministic h2 (LBEval.idem hv)]; exact hv
  | delta h1 h2 =>
    rw [fsub_noFV (hT.closed _ _ _ h1 h2).2]
    exact const_inv h1 h2 hr
  | @fix _ defs i narg fn as h1 h2 h3 =>
    rw [fsub_mkApps] at hr ⊢
    refine fix_apps_inv (m := fmapD (fsubF θ) defs) (i := i) (p := narg) ?_ _ (by simp; omega) (vform_args hT hθ h3) r hr
    rw [cunfold_fmapD (closedS_fsubF hθ.closedS), h1]; rfl
  | @iota _ ind pars c args brs br hd hb =>
    rw [fsub_case] at hr
    rw [fsub_iotaRed hθ.closedS]
    have hv := vform_val hT hθ hd
    rw [fsub_mkApps] at hr hv
    cases hr with
    | iota _ g1 g2 g3 g4 g5 g6 =>
      obtain ⟨-, rfl, rfl⟩ := mkApps_construct_inj (hv.eq g1)
      rw [fmapB_get hb] at g3
      cases g3; exact g6
    | iotaBlock h => cases h
    | iotaSing _ g1 _ _ _ => exact absurd (hv.eq g1).symm mkApps_construct_ne_box
    | atom h => simp [lbAtom] at h
  | @iotaBox _ ip ns b =>
    rw [fsub_case] at hr
    cases hr with
    | iota _ g1 _ _ _ _ _ => exact absurd (box_eval g1) mkApps_construct_ne_box
    | iotaBlock h => cases h
    | iotaSing _ _ _ g3 g4 =>
      simp only [fmapB, List.cons.injEq, Prod.mk.injEq, and_true] at g3
      obtain ⟨rfl, rfl⟩ := g3
      rw [fsub_eq, fmap_substl (closedS_fsubF hθ.closedS), List.map_replicate]; exact g4
    | atom h => simp [lbAtom] at h
  | @proj _ p args a hd ha =>
    rw [fsub_proj] at hr
    have hv := vform_val hT hθ hd
    rw [fsub_mkApps] at hr hv
    cases hr with
    | proj _ g1 _ _ g4 g5 =>
      obtain ⟨-, -, rfl⟩ := mkApps_construct_inj (hv.eq g1)
      rw [List.getElem?_map, ha] at g4
      cases g4; exact g5
    | projBlock h => cases h
    | projProp _ g1 _ => exact absurd (hv.eq g1).symm mkApps_construct_ne_box
    | atom h => simp [lbAtom] at h
  | projBox =>
    rw [fsub_proj] at hr
    cases hr with
    | proj _ g1 _ _ _ _ => exact absurd (box_eval g1) mkApps_construct_ne_box
    | projBlock h => cases h
    | projProp => exact .atom rfl
    | atom h => simp [lbAtom] at h
  | appBox =>
    rw [fsub_app] at hr
    cases hr with
    | box => exact .atom rfl
    | beta g1 _ _ => cases box_eval g1
    | fix _ g1 _ _ _ => have := congrArg headOf (box_eval g1); simp [headOf_mkApps, headOf] at this
    | fixValue _ g1 _ _ _ => have := congrArg headOf (box_eval g1); simp [headOf_mkApps, headOf] at this
    | fix' h => cases h
    | construct _ _ g1 _ _ => exact absurd (box_eval g1) mkApps_construct_ne_box
    | appCong g1 g2 _ => rw [box_eval g1] at g2; simp [isBoxT] at g2
    | atom h => simp [lbAtom] at h
  | float hz hcl => exact float_case hθ.closedS hz hcl hr
  | eqL hK =>
    obtain ⟨v, hv, he⟩ := hθ.eqs _ _ hK
    rw [fsub_fvar_of hv] at hr
    rw [(hθ.vals _ _ hv).eq hr]; exact he
  | eqR hK =>
    obtain ⟨v, hv, he⟩ := hθ.eqs _ _ hK
    rw [fsub_fvar_of hv, Test.LBEval.deterministic hr he]
    exact (hθ.vals _ _ hv).2.2
  | @eqAny _ x y z s E hK _ ih =>
    obtain ⟨v, hv, he⟩ := hθ.eqs _ _ hK
    have hy := ih hθ he
    have e : fsub θ (.fvar y) = fsub θ (.fvar x) := by
      rw [fsub_fvar_of hv]
      cases hu : tfind θ y with
      | none =>
        have : fsub θ (.fvar y) = .fvar y := by simp [fsub, fmap, hu]
        rw [this] at hy
        exact absurd rfl (headOf_ne_fvar hy y)
      | some u => rw [fsub_fvar_of hu] at hy ⊢; exact ((hθ.vals _ _ hu).eq hy).symm
    rw [fsub_fsub1] at hr ⊢
    rw [e]; exact hr
  | eqValL hK hs => rw [fsub_fsub1] at hr ⊢; rw [← eq_val hT hθ hK hs]; exact hr
  | eqValR hK hs => rw [fsub_fsub1] at hr ⊢; rw [eq_val hT hθ hK hs]; exact hr
  | run hc hf he =>
    rw [fsub_noFV hf] at hr
    rw [fsub_noFV fun y => eval_noFV hT.closed y he (hf y), Test.LBEval.deterministic hr he]
    exact LBEval.idem he
  | back hc hf he =>
    rw [fsub_noFV fun y => eval_noFV hT.closed y he (hf y)] at hr
    rw [fsub_noFV hf, Test.LBEval.deterministic hr (LBEval.idem he)]
    exact he
  | @«lemma» _ l as hl hn ha =>
    obtain ⟨-, h1, h2, h3⟩ := hL l hl
    obtain ⟨ns, e⟩ := numArg_num hθ ha
    have hlen : ns.length = l.ps.length := by
      have := congrArg List.length e
      simp only [List.length_map] at this; omega
    rw [fsub_zip, e, fsub_zip_scoped (by simp [hlen]) h1.2] at hr
    rw [fsub_zip, e, fsub_zip_scoped (by simp [hlen]) h2.2]
    exact h3 ns hlen r hr

/-- **`Evals`**: `s` has a value when `t` has one. -/
theorem evals_sound (hT : TabOK T) (hL : ∀ l ∈ L, LemOK T l) {t s : LBTerm} (h : Evals T L Γ t s) (hθ : KInvG T Γ θ)
    {r : LBTerm} (hr : LBEval defaultFlags T.lenv (fsub θ t) r) : ∃ v, LBEval defaultFlags T.lenv (fsub θ s) v := by
  induction h with
  | strict hz e =>
    subst e
    rw [fsub_fsub1] at hr
    exact strict_exists hz θ r hr
  | vform hs => exact ⟨_, (vform_val hT hθ hs).2.2⟩
  | known hK => obtain ⟨v, -, he⟩ := hθ.eqs _ _ hK; exact ⟨v, he⟩
  | run hc hf he => exact ⟨_, by rw [fsub_noFV hf]; exact he⟩
  | step _ _ hk ih => obtain ⟨v, hv⟩ := ih; exact ⟨v, kstep_sound hT hL hk hθ hv⟩
  | sub _ hz e ih =>
    obtain ⟨v, hv⟩ := ih
    subst e
    rw [fsub_fsub1] at hv
    exact strict_exists hz θ v hv

/-- A term with `NoEval` has no value. -/
theorem noEval_sound {t : LBTerm} (h : NoEval t) (θ : List (FVarId × LBTerm)) (r : LBTerm) :
    ¬ LBEval defaultFlags T.lenv (fsub θ t) r := by
  induction h generalizing r with
  | @boxCase ip brs hl =>
    intro h
    rw [fsub_case] at h
    cases h with
    | iota _ h1 _ _ _ _ _ => exact mkApps_construct_ne_box (box_eval h1)
    | iotaBlock h _ _ _ _ _ _ => cases h
    | iotaSing _ _ _ e _ => exact hl (by simpa [fmapB_eq] using congrArg List.length e)
    | atom h => simp [lbAtom] at h
  | strict hs _ ih =>
    intro h
    rw [fsub_fsub1] at h
    obtain ⟨v, hv⟩ := strict_exists hs θ r h
    exact ih v hv

end Steps

end LcnfGen
