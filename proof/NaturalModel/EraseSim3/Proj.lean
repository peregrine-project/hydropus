import NaturalModel.EraseSim3.RecLet
import NaturalModel.EraseSim3.RecFixShape
import NaturalModel.AsmRecrLB

/-!
# Projections against the recursor encoding (λ□ level)

Metalean projects a structure by its recursor (`IsStructure.projTerm`: `recr` with the minor
`fun fs => f`). Under `recEnc` the erasure of a projection on the right side is the encoding's β-form over the
structure's fixpoint applied to the minor `λ^nf. f` (`lams`); the left side is λ□'s `proj`.
`cr_projRec`: the two are related at closed values `VRel`-related whose left one is not `□`, for
the fixpoint of a one-constructor block without recursive fields whose fields are all kept (the
branch applies the minor to the fields in order).
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

/-- `n` λs. -/
def lams (n : Nat) (b : LBTerm) : LBTerm :=
  (List.replicate n BinderName.anon).foldr (fun na b => .lambda na b) b

theorem lams_succ (n : Nat) (b : LBTerm) : lams (n + 1) b = .lambda .anon (lams n b) := rfl

theorem csubst_lams (y : LBTerm) : ∀ (n k : Nat) (b : LBTerm),
    csubst y k (lams n b) = lams n (csubst y (k + n) b)
  | 0, k, b => rfl
  | n + 1, k, b => by
    rw [lams_succ, lams_succ]
    show LBTerm.lambda _ (csubst y (k + 1) (lams n b)) = _
    rw [csubst_lams y n (k + 1) b, Nat.add_assoc, Nat.add_comm 1 n]

theorem mkApps_snoc_ : ∀ (t : LBTerm) (l : List LBTerm) (z : LBTerm),
    mkApps t (l ++ [z]) = .app (mkApps t l) z
  | _, [], _ => rfl
  | t, a :: l, z => mkApps_snoc_ (.app t a) l z

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem lbeval_mkApps_head {f fv : LBTerm} (hf : LBEval fl lenv f fv) (hfv : LBEval fl lenv fv fv) :
    ∀ (ys : List LBTerm) (r : LBTerm), LBEval fl lenv (mkApps fv ys) r → LBEval fl lenv (mkApps f ys) r := by
  let ρ : RParams := ⟨fl, lenv, fun _ _ => .box, fun _ _ => .box⟩
  refine es_rev_ind ?_ ?_
  · intro r h
    obtain rfl := Test.LBEval.deterministic h hfv
    exact hf
  · intro ys z ih r h
    rw [mkApps_snoc_] at h ⊢
    obtain ⟨vf, va, h₁, h₂, h₃⟩ := (ev_app_iff ρ _ _ _).mp h
    exact (ev_app_iff ρ _ _ _).mpr ⟨vf, va, ih vf h₁, h₂, h₃⟩

/-- A λ-telescope applied to as many closed values evaluates as the substituted body. -/
theorem lbeval_mkApps_lams : ∀ (ys : List LBTerm) (b r : LBTerm),
    (∀ y ∈ ys, closedn 0 y = true ∧ LBEval fl lenv y y) →
    LBEval fl lenv (substl ys.reverse b) r → LBEval fl lenv (mkApps (lams ys.length b) ys) r
  | [], b, r, _, h => by simpa [substl, lams, mkApps] using h
  | y :: ys, b, r, hys, h => by
    have hy := hys y List.mem_cons_self
    have hys' : ∀ x ∈ ys, closedn 0 x = true ∧ LBEval fl lenv x x :=
      fun x hx => hys x (List.mem_cons_of_mem _ hx)
    have e : substl (y :: ys).reverse b = substl ys.reverse (csubst y ys.length b) := by
      rw [List.reverse_cons, ← substl_substlK ys.reverse ([y]) b ys.length (by simp)
        (fun t ht => (hys' t (List.mem_reverse.mp ht)).1) (by simpa using hy.1)]
      rfl
    rw [e] at h
    have ih := lbeval_mkApps_lams ys (csubst y ys.length b) r hys' h
    simp only [List.length_cons, lams_succ, mkApps]
    cases ys with
    | nil =>
      simp only [mkApps, lams] at ih ⊢
      exact .beta (lbeval_lambda_self _ _) hy.2 ih
    | cons y' ys'' =>
      refine lbeval_mkApps_head (fv := lams (ys''.length + 1) (csubst y (ys''.length + 1) b)) ?_ ?_ _ _ ih
      · refine .beta (lbeval_lambda_self _ _) hy.2 ?_
        rw [csubst_lams, Nat.zero_add]
        exact lbeval_lambda_self _ _
      · exact lbeval_lambda_self _ _

theorem closedn_lams : ∀ (n k : Nat) (b : LBTerm), closedn k (lams n b) = closedn (k + n) b
  | 0, k, b => rfl
  | n + 1, k, b => by
    rw [lams_succ]; show closedn (k + 1) (lams n b) = _
    rw [closedn_lams n (k + 1) b, Nat.add_assoc, Nat.add_comm 1 n]

theorem lbevalN_beta_inv {na : BinderName} {b w r : LBTerm} {n : Nat}
    (hw : LBEval fl lenv w w) (h : LBEvalN fl lenv (.app (.lambda na b) w) r n) :
    ∃ n', n' < n ∧ LBEvalN fl lenv (csubst w 0 b) r n' := by
  have nlam : ∀ {n₁ : Nat} {w₁ : LBTerm}, LBEvalN fl lenv (.lambda na b) w₁ n₁ →
      w₁ = .lambda na b := fun h => (lbevalN_lambda h).1
  cases h with
  | beta h₁ h₂ h₃ =>
    obtain ⟨he, rfl⟩ := lbevalN_lambda h₁
    cases he
    obtain rfl := Test.LBEval.deterministic h₂.toEval hw
    exact ⟨_, by omega, h₃⟩
  | box h₁ _ => cases nlam h₁
  | fix _ h₁ _ _ _ => exact absurd (nlam h₁) (mkApps_fix_ne_lam _)
  | fixValue _ h₁ _ _ _ => exact absurd (nlam h₁) (mkApps_fix_ne_lam _)
  | fix' _ h₁ _ _ _ => cases nlam h₁
  | construct _ _ h₁ _ _ =>
    have := congrArg headOf (nlam h₁)
    simp [headOf_mkApps, headOf] at this
  | appCong h₁ hnot _ => rw [nlam h₁] at hnot; simp [isLambdaT] at hnot
  | atom h => simp [lbAtom] at h

/-- The fixpoint of a fixpoint application to a value unfolds (principal argument `0`). -/
theorem lbevalN_fixApp_inv {m : List (@FixDef LBTerm)} {fn w r : LBTerm} {n : Nat}
    (hu : cunfoldFix m 0 = some (0, fn)) (hw : LBEval fl lenv w w)
    (h : LBEvalN fl lenv (.app (.fix m 0) w) r n) :
    ∃ n', n' < n ∧ LBEvalN fl lenv (.app fn w) r n' := by
  cases h with
  | fix hg h₁ h₂ h₃ h₄ =>
    obtain ⟨he, rfl⟩ := lbevalN_fix h₁
    obtain ⟨rfl, he⟩ := mkApps_eq_fix he
    cases he
    rw [hu] at h₃
    cases h₃
    obtain rfl := Test.LBEval.deterministic h₂.toEval hw
    exact ⟨_, by omega, h₄⟩
  | fix' hg h₁ h₃ h₂ h₄ =>
    obtain ⟨he, rfl⟩ := lbevalN_fix h₁
    cases he
    rw [hu] at h₃
    cases h₃
    obtain rfl := Test.LBEval.deterministic h₂.toEval hw
    exact ⟨_, by omega, h₄⟩
  | fixValue _ h₁ _ h₃ h₄ =>
    obtain ⟨he, rfl⟩ := lbevalN_fix h₁
    obtain ⟨rfl, he⟩ := mkApps_eq_fix he
    cases he
    rw [hu] at h₃
    cases h₃
    simp at h₄
  | box h₁ _ => cases (lbevalN_fix h₁).1
  | beta h₁ _ _ => cases (lbevalN_fix h₁).1
  | construct _ _ h₁ _ _ =>
    have := congrArg headOf (lbevalN_fix h₁).1
    simp [headOf_mkApps, headOf] at this
  | appCong h₁ hnot _ =>
    rw [(lbevalN_fix h₁).1] at hnot
    cases hg : fl.with_guarded_fix <;> simp [hg, isFixApp, isFixT, isLambdaT, isBoxT, headOf] at hnot
  | atom h => simp [lbAtom] at h

/-- The fixpoint of a fixpoint application unfolds after the argument is evaluated. -/
theorem lbevalN_fixApp_inv' {m : List (@FixDef LBTerm)} {fn M r : LBTerm} {n : Nat}
    (hu : cunfoldFix m 0 = some (0, fn)) (h : LBEvalN fl lenv (.app (.fix m 0) M) r n) :
    ∃ w n₂ n₃, LBEvalN fl lenv M w n₂ ∧ LBEvalN fl lenv (.app fn w) r n₃ ∧ n₂ + n₃ < n := by
  cases h with
  | fix hg h₁ h₂ h₃ h₄ =>
    obtain ⟨he, rfl⟩ := lbevalN_fix h₁
    obtain ⟨rfl, he⟩ := mkApps_eq_fix he
    cases he
    rw [hu] at h₃
    cases h₃
    exact ⟨_, _, _, h₂, h₄, by omega⟩
  | fix' hg h₁ h₃ h₂ h₄ =>
    obtain ⟨he, rfl⟩ := lbevalN_fix h₁
    cases he
    rw [hu] at h₃
    cases h₃
    exact ⟨_, _, _, h₂, h₄, by omega⟩
  | fixValue _ h₁ _ h₃ h₄ =>
    obtain ⟨he, rfl⟩ := lbevalN_fix h₁
    obtain ⟨rfl, he⟩ := mkApps_eq_fix he
    cases he
    rw [hu] at h₃
    cases h₃
    simp at h₄
  | box h₁ _ => cases (lbevalN_fix h₁).1
  | beta h₁ _ _ => cases (lbevalN_fix h₁).1
  | construct _ _ h₁ _ _ =>
    have := congrArg headOf (lbevalN_fix h₁).1
    simp [headOf_mkApps, headOf] at this
  | appCong h₁ hnot _ =>
    rw [(lbevalN_fix h₁).1] at hnot
    cases hg : fl.with_guarded_fix <;> simp [hg, isFixApp, isFixT, isLambdaT, isBoxT, headOf] at hnot
  | atom h => simp [lbAtom] at h

/-- The fixpoint of a one-constructor block without recursive fields, all fields kept: one branch
applying the minor to the fields in order. -/
def structFix (nm na : BinderName) (ind : InductiveId) (pars : Nat) (ns : List BinderName) : LBTerm :=
  caseFix nm na ind pars ([(ns, mkApps (.bvar (ns.length + 2))
    ((List.range ns.length).map fun q => .bvar (ns.length - 1 - q)))])

/-- The erased minor `fun fs => f_i` of Metalean's projection. -/
def projMinor (nf i : Nat) : LBTerm := lams nf (.bvar (nf - 1 - i))

theorem projBranch_val {ys σ₀ : List LBTerm} {B fi : Nat} {r : LBTerm} {m : Nat}
    (hyl : ys.length = B) (hfi : fi < B)
    (cy : ∀ t ∈ ys, closedn 0 t = true ∧ LBEval fl lenv t t) (cσ₀ : ∀ t ∈ σ₀, closedn 0 t = true)
    (h2 : σ₀[2]? = some (projMinor B fi))
    (g : LBEvalN fl lenv (substl (ys.reverse ++ σ₀)
      (mkApps (.bvar (B + 2)) ((List.range B).map fun q => .bvar (B - 1 - q)))) r m) :
    ys[fi]? = some r := by
  have cσ : ∀ t ∈ ys.reverse ++ σ₀, closedn 0 t = true := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    exacts [(cy t (List.mem_reverse.mp h)).1, cσ₀ t h]
  rw [EraseSim2.substl_mkApps, substl_bvar_of cσ (by rw [idx_minor (by simp [hyl]) 2]; exact h2)] at g
  have hL : ((List.range B).map fun q => LBTerm.bvar (B - 1 - q)).map (substl (ys.reverse ++ σ₀)) = ys := by
    apply List.ext_getElem (by simp [hyl])
    intro q h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h1
    exact substl_bvar_of cσ (by rw [idx_field hyl h1]; exact List.getElem?_eq_getElem h2)
  rw [hL] at g
  obtain ⟨y, hy⟩ : ∃ y, ys[fi]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hev : LBEval fl lenv (mkApps (projMinor B fi) ys) y := by
    unfold projMinor
    rw [← hyl]
    refine lbeval_mkApps_lams _ _ _ cy ?_
    rw [substl_bvar_of (fun t ht => (cy t (List.mem_reverse.mp ht)).1)
      (by rw [List.getElem?_reverse' (i := ys.length - 1 - fi) (j := fi) (by omega)]; exact hy)]
    exact (cy y (List.mem_of_getElem? hy)).2
  rw [Test.LBEval.deterministic g.toEval hev]
  exact hy

/-- **Projection against the recursor encoding** (λ□ level). -/
theorem cr_projRec (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {j : Nat}
    {p : ProjectionInfo} {nm na : BinderName} {ns : List BinderName} {d M : LBTerm}
    (hi : p.fieldIdx < ns.length)
    (hcF : closedn 1 (structFix nm na p.indType p.paramCount ns) = true)
    (hcM : closedn 0 M = true) (hdM : CR fl lenv j d M)
    (hnb : ∀ v, LBEval fl lenv d v → v ≠ .box) :
    CR fl lenv j (.proj p d)
      (.app (substl ([projMinor ns.length p.fieldIdx]) (structFix nm na p.indType p.paramCount ns)) M) := by
  intro i hi' r hr
  have hcP : closedn 0 (projMinor ns.length p.fieldIdx) = true := by
    unfold projMinor; rw [closedn_lams]; simp [closedn]; omega
  have hcm := inst_closed (σ := [projMinor ns.length p.fieldIdx]) (by simpa using hcP) rfl hcF
  unfold structFix caseFix at hr hcm
  rw [substl_fix1] at hr hcm
  simp only [substlK_lambda] at hr hcm
  obtain ⟨w, n₀, n₁, h₀, h₁, hn⟩ := lbevalN_fixApp_inv' (by simp [cunfoldFix]; rfl) hr
  obtain ⟨v, hd, hvw⟩ := hdM n₀ (by omega) w h₀
  have hw : LBEval fl lenv w w := h₀.toEval.idem
  have hcw : closedn 0 w = true := LBEval.closed hcl hfl h₀.toEval hcM
  have hv : LBEval fl lenv v v := hd.idem
  have hnb' := hnb v hd
  simp only [fixSubst, List.length_singleton, List.range_one, List.reverse_singleton,
    List.map_singleton, substl_lambda] at h₁
  obtain ⟨n₂, hn₂, h₂⟩ := lbevalN_beta_inv hw h₁
  rw [csubst_substl1 hcw _ _ (by simpa using hcm),
    substl_substlK _ _ _ 2 rfl (by simp [hcw, hcm]) (by simpa using hcP),
    substl_case, substl_bvar_of (by simp [hcw, hcm, hcP]) rfl] at h₂
  cases h₂ with
  | @iota _ _ c args m₁ _ cdecl _ br _ m₂ _ g₁ hpp hbr' hlen1 hlen2 g₂ =>
    have e := Test.LBEval.deterministic g₁.toEval hw
    subst e
    rcases vrel_inv_ctorApp hvw with rfl | ⟨argsl, rfl, hargs, hpos⟩
    · exact absurd rfl hnb'
    · rw [substlB_eq, List.getElem?_map] at hbr'
      obtain ⟨⟨ns', b⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp hbr'
      obtain ⟨rfl, -⟩ : c = 0 ∧ True := by
        rcases c with _ | c
        · exact ⟨rfl, trivial⟩
        · simp at hb
      simp at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hxy := forall₂_fields hargs hpos (ctor_npars hpp) (Nat.le_refl (j - n₀))
      have hyl : (args.drop p.paramCount).length = ns.length := by simpa using hlen2
      have cy : ∀ t ∈ args.drop p.paramCount, closedn 0 t = true ∧ LBEval fl lenv t t :=
        fun t ht => ⟨(forall₂_mem_left hxy.flip t ht).choose_spec.2.1,
          (forall₂_mem_left hxy.flip t ht).choose_spec.2.2.2.1⟩
      simp only [iotaRed] at g₂
      rw [substl_substlK _ _ _ ns.length (by simp [hyl])
        (fun t ht => (cy t (List.mem_reverse.mp ht)).1) (by simp [hcw, hcm, hcP])] at g₂
      have hy := projBranch_val hyl hi cy (by simp [hcw, hcm, hcP]) rfl g₂
      obtain ⟨x, hx, hR⟩ := f2_get hxy.flip hy
      refine ⟨x, .proj hfl hd hpp (by rw [hargs.length_eq]; exact hlen1)
        (by rw [← List.getElem?_drop]; exact hx) hR.2.2.1, vrel_mono hR.2.2.2.2 (by omega)⟩
  | iotaSing _ g₁ _ _ _ =>
    have e := Test.LBEval.deterministic g₁.toEval hw
    subst e
    exfalso
    rcases vrel_cases hvw with h | ⟨_, _, _, _, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact hnb' h
    · cases h
    · simp [isConstructApp, headOf] at h
    · simp [isFixApp, headOf, isFixT] at h
  | atom h => simp [lbAtom] at h

theorem substlK_app : ∀ (K : Nat) (σ : List LBTerm) (f a : LBTerm),
    substlK K σ (.app f a) = .app (substlK K σ f) (substlK K σ a)
  | _, [], _, _ => rfl
  | K, _ :: σ, _, _ => substlK_app K σ _ _

theorem substlK_closed : ∀ (K : Nat) (σ : List LBTerm) (t : LBTerm), closedn K t = true →
    substlK K σ t = t
  | _, [], _, _ => rfl
  | K, s :: σ, t, h => by
    show substlK K σ (csubst s K t) = t
    rw [TargetSubst.csubst_closedn s t K K h (Nat.le_refl _)]
    exact substlK_closed K σ t h

theorem substlK1_lift : ∀ (σ : List LBTerm) (t : LBTerm), (∀ u ∈ σ, closedn 0 u = true) →
    substlK 1 σ (lbLift 1 0 t) = lbLift 1 0 (substl σ t)
  | [], _, _ => rfl
  | u :: σ, t, hσ => by
    show substlK 1 σ (csubst u 1 (lbLift 1 0 t)) = lbLift 1 0 (substl σ (csubst u 0 t))
    have := TargetLift.csubst_lbLift (hσ u List.mem_cons_self) 1 t 0 0 (Nat.le_refl _)
    rw [Nat.zero_add] at this
    rw [this]
    exact substlK1_lift σ _ (fun x hx => hσ x (List.mem_cons_of_mem _ hx))

/-- **Projection against the recursor encoding**, under substitutions: λ□'s `proj` of the left
discriminant against the encoding's β-form over the structure's fixpoint applied to the minor
`λ^nf. f_i` and the right major. -/
theorem or_projRec (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat} (hS : SubOK fl lenv S nl nr)
    {p : ProjectionInfo} {nm na : BinderName} {ns : List BinderName} {e m : LBTerm}
    (hi : p.fieldIdx < ns.length)
    (hcF : closedn 1 (structFix nm na p.indType p.paramCount ns) = true)
    (hcm : closedn nr m = true) (hem : OR fl lenv S e m)
    (hP : ∀ k σl σr, S k σl σr → ∀ v, LBEval fl lenv (substl σl e) v → v ≠ .box) :
    OR fl lenv S (.proj p e)
      (recApps 0 ([projMinor ns.length p.fieldIdx])
        (.app (structFix nm na p.indType p.paramCount ns) (lbLift 1 0 m))) := by
  intro k σl σr hσ i hi' r hr
  have hcP : closedn 0 (projMinor ns.length p.fieldIdx) = true := by
    unfold projMinor; rw [closedn_lams]; simp [closedn]; omega
  have cr := hS.closedR hσ
  have hcM : closedn 0 (substl σr m) = true := inst_closed cr (hS.right hσ).1 hcm
  simp only [recApps, lbLift_zero, substl_app, substl_lambda, substl_closed _ _ hcP] at hr
  rw [show substl1 σr (.app (structFix nm na p.indType p.paramCount ns) (lbLift 1 0 m)) =
      .app (structFix nm na p.indType p.paramCount ns) (lbLift 1 0 (substl σr m)) from by
    show substlK 1 σr (.app _ _) = _
    rw [substlK_app, substlK_closed 1 σr _ hcF, substlK1_lift σr m cr]] at hr
  have hPe : LBEval fl lenv (projMinor ns.length p.fieldIdx) (projMinor ns.length p.fieldIdx) := by
    obtain ⟨n', hn'⟩ : ∃ n', ns.length = n' + 1 := ⟨ns.length - 1, by omega⟩
    unfold projMinor; rw [hn', lams_succ]; exact lbeval_lambda_self _ _
  obtain ⟨n, hn, h⟩ := lbevalN_beta_inv hPe hr
  simp only [csubst, csubst_lift1] at h
  obtain ⟨x, hx, hrel⟩ := cr_projRec hcl hfl hi hcF hcM (hem k σl σr hσ) (hP k σl σr hσ) n (by omega) r h
  rw [substl_proj]
  exact ⟨x, hx, vrel_mono hrel (by omega)⟩

theorem idxOf?_range {n f : Nat} (hf : f < n) : (List.range n).idxOf? f = some f := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨by simpa using hf, by simp, fun j hj => by simp; omega⟩

/-- **The pipeline's fixpoint for a structure** (one member, one constructor whose fields are all
kept and which has no induction hypotheses) is `structFix`. -/
theorem recFix_struct (npars : Nat) (M : Erasure.RecMember) (x : Lean.Name) (hx : M.binders = [x])
    (mi : Erasure.RecMinor) (mask : Erasure.ConstructorArgMask) (hM : M.minors = [(0, mi, mask)])
    (hih : mi.ihs = []) (hmask : ∀ f, f < mi.fields.length → mask[f]? = some .keep) :
    Erasure.recFix 1 npars false ([M]) 0 =
      structFix (Erasure.fixDefName (Lean.mkRecName M.name)) (Erasure.binderNameOf x) M.indid npars
        ((keptOf mi mask).map fun f => Erasure.binderNameOf (mi.fields.getD f .anonymous)) := by
  have hk : keptOf mi mask = List.range mi.fields.length := by
    unfold keptOf
    apply List.filter_eq_self.mpr
    intro f hf
    simp only [hmask f (List.mem_range.mp hf)]; rfl
  rw [recFix_one 1 npars M x hx, hM]
  unfold structFix
  congr 1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  have h1 : (recAlt 1 1 0 ([M]) (0, mi, mask)).1 =
      (keptOf mi mask).map fun f => Erasure.binderNameOf (mi.fields.getD f .anonymous) := rfl
  have h2 := recAlt_snd 1 M x hx 0 mi mask (by simp [hih])
  rw [Prod.ext_iff]
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [List.length_map, hih, List.map_nil, List.append_nil, hk, List.length_range]
  congr 1
  apply List.map_congr_left
  intro f hf
  have hf' := List.mem_range.mp hf
  simp [fieldT, idxOf?_range hf']

end NaturalModel.EraseSim3
