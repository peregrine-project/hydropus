import NaturalModel.Struct3.NatRecEnc
import NaturalModel.EraseSim4.TypedCases

set_option autoImplicit false

/-!
# The shipped eraser's recursor fixpoint against `recGPI`, for one-sort blocks

For a block with one sort, no parameters, no indices, `N` constructors, the constructor `c` with
`k c` ordinary and `j c` recursive fields of arity `0` (the recursive fields last), `recFix`
erases the recursor to a λ□ fixpoint over a `case` whose branch `c` applies the minor premise `c`
to the fields and to the recursive calls at the recursive fields (`Test/NVLRun.lean`'s `fixL` for
`Nat`). With the minor premises evaluated to closed values `vs` (they are let-bound around the
fixpoint), it is `FFG vs`:

* `FFG_tv`: for every constructor tree value `m` (`TV`), every value of `FFG vs` applied to `m` is
  a value of `recGPI iid N k j 0` applied to `m` and `vs` (by induction on the tree, with
  the inversions of `fix`, `β` and `case` and the congruence of evaluation in arguments).

`NatRecEnc.FF_numX` is the case of `Nat`.
-/

namespace NaturalModel.Struct3.RecEncGen

open EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev fix_app_inv substl_closed)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.NatRecEnc (ev_app_arg ev_app_fun lambda_inv case_ctor_inv)
open NaturalModel.EraseSim4 (fieldVars substl_fieldVars)
open NaturalModel.EraseSim3 (substl_bvar_of idx_field)

variable {ρ : RParams}

/-! ## Congruence of evaluation in the arguments of an application spine -/

/-- Evaluation in the arguments of a spine: each argument enters only through its values. -/
theorem ev_mkApps_congr : ∀ {as bs : List LBTerm},
    List.Forall₂ (fun a b => ∀ w, Ev ρ a w → Ev ρ b w) as bs →
    ∀ {f g : LBTerm}, (∀ w, Ev ρ f w → Ev ρ g w) → ∀ {r : LBTerm},
      Ev ρ (mkApps f as) r → Ev ρ (mkApps g bs) r
  | _, _, .nil, _, _, hfg, _, h => hfg _ h
  | _, _, .cons hab rest, _, _, hfg, _, h =>
    ev_mkApps_congr rest (fun w hw => ev_app_arg hab (ev_app_fun hfg hw)) h

theorem csubstL_eq_map (t : LBTerm) (k : Nat) : ∀ l : List LBTerm, csubstL t k l = l.map (csubst t k)
  | [] => rfl
  | a :: as => by simp [csubstL, csubstL_eq_map t k as]

/-! ## The fixpoint -/

variable (iid : InductiveId) {N : Nat} (k j : Fin N → Nat)

/-- The branch of constructor `c` below its field binders, with the fixpoint at `self`. -/
def brF (vs : Fin N → LBTerm) (self : LBTerm) (c : Fin N) : LBTerm :=
  mkApps (vs c) (fieldVars (k c + j c) ++
    List.ofFn (fun i : Fin (j c) => .app self (.bvar (j c - 1 - i))))

/-- The fixpoint `recFix` builds, with the minor premises `vs` substituted. -/
def FFG (nm tn : BinderName) (names : Fin N → List BinderName) (vs : Fin N → LBTerm) : LBTerm :=
  .fix (⟨nm, .lambda tn (.case (iid, 0) (.bvar 0) (List.ofFn fun c =>
    (names c, brF k j vs (.bvar (k c + j c + 1)) c))), 0⟩ :: List.nil) 0

variable {iid k j}

theorem fieldVars_csubst (t : LBTerm) {F m : Nat} (hm : F ≤ m) :
    (fieldVars F).map (csubst t m) = fieldVars F := by
  simp only [fieldVars, List.map_map]
  apply List.map_congr_left
  intro q hq
  simp only [List.mem_range] at hq
  simp only [Function.comp, csubst]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The fixpoint substituted into its branch. -/
theorem csubst_brF {vs : Fin N → LBTerm} (hvs : ∀ c, closedn 0 (vs c) = true) (self : LBTerm)
    (c : Fin N) :
    csubst self (k c + j c + 1) (brF k j vs (.bvar (k c + j c + 1)) c) = brF k j vs self c := by
  unfold brF
  rw [ParBox.csubst_mkApps, csubstL_eq_map, List.map_append,
    TargetSubst.csubst_closedn _ _ 0 _ (hvs c) (Nat.zero_le _),
    fieldVars_csubst _ (by omega)]
  congr 2
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp, csubst, ite_true]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem closedn_fieldVars (F : Nat) : ∀ t ∈ fieldVars F, closedn F t = true := by
  intro t ht
  simp only [fieldVars, List.mem_map, List.mem_range] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  simp [closedn]; omega

theorem closedn_brF {vs : Fin N → LBTerm} (hvs : ∀ c, closedn 0 (vs c) = true) {self : LBTerm}
    (hself : closedn 0 self = true) (c : Fin N) : closedn (k c + j c) (brF k j vs self c) = true := by
  unfold brF
  refine NaturalModel.Struct3.NatI.closedn_mkApps' (TargetLift.closedn_mono _ 0 _ (hvs c) (Nat.zero_le _)) ?_
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact closedn_fieldVars _ a h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    simp only [closedn, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨TargetLift.closedn_mono _ 0 _ hself (Nat.zero_le _), by omega⟩

theorem csubstB_eq_map (t : LBTerm) (m : Nat) : ∀ bs : List (List BinderName × LBTerm),
    csubstB t m bs = bs.map (fun x => (x.1, csubst t (m + x.1.length) x.2))
  | [] => rfl
  | (ns, b) :: bs => by simp [csubstB, csubstB_eq_map t m bs]

theorem closednB_iff (m : Nat) : ∀ bs : List (List BinderName × LBTerm),
    closednB m bs = true ↔ ∀ x ∈ bs, closedn (m + x.1.length) x.2 = true
  | [] => by simp [closednB]
  | (ns, b) :: bs => by simp [closednB, closednB_iff m bs]

section unfold

variable {nm tn : BinderName} {names : Fin N → List BinderName} {vs : Fin N → LBTerm}
  (hnames : ∀ c, (names c).length = k c + j c) (hvs : ∀ c, closedn 0 (vs c) = true)
include hnames hvs

theorem FFG_closed : closedn 0 (FFG iid k j nm tn names vs) = true := by
  simp only [FFG, closedn, closednD, List.length_cons, List.length_nil, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, trivial⟩
  rw [closednB_iff]
  intro x hx
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx
  simp only [hnames]
  unfold brF
  refine NaturalModel.Struct3.NatI.closedn_mkApps'
    (TargetLift.closedn_mono _ 0 _ (hvs c) (Nat.zero_le _)) ?_
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact TargetLift.closedn_mono _ _ _ (closedn_fieldVars _ a h) (by omega)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    simp only [closedn, Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem FFG_unfold : cunfoldFix (⟨nm, .lambda tn (.case (iid, 0) (.bvar 0) (List.ofFn fun c =>
      (names c, brF k j vs (.bvar (k c + j c + 1)) c))), 0⟩ :: List.nil) 0 =
    some (0, .lambda tn (.case (iid, 0) (.bvar 0) (List.ofFn fun c =>
      (names c, brF k j vs (FFG iid k j nm tn names vs) c)))) := by
  have e : cunfoldFix (⟨nm, .lambda tn (.case (iid, 0) (.bvar 0) (List.ofFn fun c =>
      (names c, brF k j vs (.bvar (k c + j c + 1)) c))), 0⟩ :: List.nil) 0 =
      some (0, csubst (FFG iid k j nm tn names vs) 0 (.lambda tn (.case (iid, 0) (.bvar 0)
        (List.ofFn fun c => (names c, brF k j vs (.bvar (k c + j c + 1)) c))))) := rfl
  rw [e]
  simp only [csubst, ite_true, csubstB_eq_map, List.map_ofFn]
  congr 4
  congr 1
  funext c
  simp only [Function.comp, hnames]
  rw [show 0 + 1 + (k c + j c) = k c + j c + 1 by omega, csubst_brF hvs]

end unfold

/-! ## Constructor trees -/

variable (ρ iid k j) in
/-- The λ□ values of the trees of the block: a constructor applied to closed final ordinary
fields and to trees. -/
inductive TV : LBTerm → Prop
  | mk (c : Fin N) (ws : Fin (k c) → LBTerm) (rs : Fin (j c) → LBTerm)
      (hws : ∀ i, closedn 0 (ws i) = true ∧ Final ρ (ws i)) (hrs : ∀ i, TV (rs i)) :
      TV (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs))

theorem TV.closed_final [GEnvC ρ iid N (fun c => k c + j c)] {m : LBTerm} (h : TV ρ iid k j m) :
    closedn 0 m = true ∧ Final ρ m := by
  induction h with
  | mk c ws rs hws _ ih =>
    have hc : ∀ a ∈ List.ofFn ws ++ List.ofFn rs, closedn 0 a = true := by
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact (hws i).1
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact (ih i).1
    have hf : ∀ a ∈ List.ofFn ws ++ List.ofFn rs, Final ρ a := by
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact (hws i).2
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact (ih i).2
    exact ⟨closedn_mkApps_ctorX (iid := iid) c hc,
      final_mkApps_ctorX (k := fun c => k c + j c) c hf (by simp)⟩

theorem getElem_reverse_rs {k' j' : Nat} (ws : Fin k' → LBTerm) (rs : Fin j' → LBTerm) (i : Fin j') :
    ((List.ofFn ws ++ List.ofFn rs).reverse ++ List.nil)[j' - 1 - i]? = some (rs i) := by
  rw [show j' - 1 - i.val = (k' + j') - 1 - (k' + i.val) by omega,
    idx_field (by simp) (by omega), List.getElem?_append_right (by simp)]
  simp

theorem forall₂_ofFn {α β : Type} {R : α → β → Prop} : ∀ {n : Nat} (f : Fin n → α) (g : Fin n → β),
    (∀ i, R (f i) (g i)) → List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by simp
  | n + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (forall₂_ofFn _ _ fun i => h i.succ)

theorem forall₂_refl' {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) : ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | a :: l => .cons (hR a) (forall₂_refl' hR l)

theorem forall₂_append' {α β : Type} {R : α → β → Prop} : ∀ {l₁ l₂ : List α} {l₃ l₄ : List β},
    List.Forall₂ R l₁ l₃ → List.Forall₂ R l₂ l₄ → List.Forall₂ R (l₁ ++ l₂) (l₃ ++ l₄)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab h, h' => .cons hab (forall₂_append' h h')

/-! ## The two encodings on trees -/

section trees

variable [hρ : GEnvC ρ iid N (fun c => k c + j c)]
variable {nm tn : BinderName} {names : Fin N → List BinderName} {vs : Fin N → LBTerm}
  (hnames : ∀ c, (names c).length = k c + j c) (hvs : ∀ c, closedn 0 (vs c) = true)
  (hvf : ∀ c, Ev ρ (vs c) (vs c)) (hg : ρ.fl.with_guarded_fix = true)
include hnames hvs hvf hg

/-- **The eraser's recursor fixpoint and `recGPI` agree on trees**: every value of `FFG vs`
applied to a tree value `m` is a value of `recGPI iid N k j 0` applied to `m` and `vs`. -/
theorem FFG_tv {m : LBTerm} (hm : TV ρ iid k j m) : ∀ r, Ev ρ (.app (FFG iid k j nm tn names vs) m) r →
    Ev ρ (mkApps (.app (recGPI iid N k j (fun _ _ => 0)) m) (List.ofFn vs)) r := by
  have hfl : ρ.fl.with_constructor_as_block = false := by rw [hρ.h.fl]; rfl
  have hFc := FFG_closed (iid := iid) (nm := nm) (tn := tn) (names := names) (vs := vs) hnames hvs
  induction hm with
  | mk c ws rs hws hrs ih =>
    intro r h
    have hmcf := (TV.mk (ρ := ρ) c ws rs hws hrs).closed_final
    obtain ⟨av, hav, hr⟩ := fix_app_inv ρ hg (FFG_unfold hnames hvs) h
    obtain rfl := hmcf.2.2 _ hav
    obtain ⟨v, hv, hr⟩ := lambda_inv hr
    obtain rfl := hmcf.2.2 _ hv
    simp only [csubst, ite_true, csubstB_eq_map, List.map_ofFn] at hr
    have hbrc : ∀ (t : LBTerm) (c' : Fin N), csubst t (0 + (names c').length)
        (brF k j vs (FFG iid k j nm tn names vs) c') =
        brF k j vs (FFG iid k j nm tn names vs) c' := fun t c' => by
      rw [hnames]
      exact TargetSubst.csubst_closedn _ _ _ _ (closedn_brF hvs hFc c') (by omega)
    simp only [Function.comp_def, hbrc] at hr
    obtain ⟨br, hbr', hr⟩ := case_ctor_inv hfl hmcf.2 hr
    rw [List.getElem?_ofFn, dite_eq_left c.isLt] at hbr'
    simp only [Fin.eta, Option.some.injEq] at hbr'
    subst hbr'
    have hbrc' : csubst (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs))
        (names c).length (brF k j vs (FFG iid k j nm tn names vs) c) =
        brF k j vs (FFG iid k j nm tn names vs) c := by
      have := hbrc (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs)) c
      simpa using this

    have hcl : ∀ t ∈ (List.ofFn ws ++ List.ofFn rs).reverse ++ List.nil, closedn 0 t = true := by
      intro t ht
      simp only [List.append_nil, List.mem_reverse] at ht
      exact (TV.mk (ρ := ρ) c ws rs hws hrs).closed_final.1 |> fun _ => by
        rcases List.mem_append.mp ht with h | h
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact (hws i).1
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact (hrs i).closed_final.1
    have hfv : (fieldVars (k c + j c)).map (substl (List.ofFn ws ++ List.ofFn rs).reverse) =
        List.ofFn ws ++ List.ofFn rs := by
      have := substl_fieldVars (ys := List.ofFn ws ++ List.ofFn rs) (σ₀ := List.nil)
        (B := k c + j c) (by simp) hcl
      simpa using this
    have hih : (List.ofFn (fun i : Fin (j c) => LBTerm.app (FFG iid k j nm tn names vs)
        (.bvar (j c - 1 - i)))).map (substl (List.ofFn ws ++ List.ofFn rs).reverse) =
        List.ofFn (fun i => LBTerm.app (FFG iid k j nm tn names vs) (rs i)) := by
      rw [List.map_ofFn]
      congr 1
      funext i
      simp only [Function.comp_def, NaturalModel.SetModel.Real.substl_app, substl_closed _ _ hFc]
      have h1 := substl_bvar_of hcl (getElem_reverse_rs ws rs i)
      simp only [List.append_nil] at h1
      rw [h1]
    unfold iotaRed brF at hr
    rw [List.drop_zero, NaturalModel.EraseSim2.substl_mkApps, substl_closed _ _ (hvs c),
      List.map_append, hfv, hih] at hr
    have hr2 := ev_mkApps_congr (ρ := ρ)
      (forall₂_append' (forall₂_refl' (fun a w h => h) (List.ofFn ws ++ List.ofFn rs))
        (forall₂_ofFn _ (fun i => mkApps (.app (recGPI iid N k j (fun _ _ => 0)) (rs i)) (List.ofFn vs))
          (fun i => ih i))) (f := vs c) (g := vs c) (fun w h => h) hr
    refine ev_recGP (k := k) (j := j) (ar := fun _ _ => 0) c (fun i => (hws i).1)
      (fun i => (hrs i).closed_final.1) hmcf.2.1 hmcf.2.1 vs vs hvf hvs hvf ?_
    have hihv : List.ofFn (ihValPI iid N k j (fun _ _ => 0) c rs vs) =
        List.ofFn (fun i => mkApps (.app (recGPI iid N k j (fun _ _ => 0)) (rs i)) (List.ofFn vs)) := by
      first | rfl | (congr 1; funext i; simp [ihValPI, lams, mkApps])
    rw [hihv, List.append_assoc]
    simpa [List.append_assoc] using hr2

end trees

/-! ## `recFix` at a one-sort block -/

section shape

open Erasure (RecMember RecMinor RecIH recFix binderNameOf fixDefName)

/-- The member of `recFix` for a one-sort block without parameters and indices: constructor `c`
with the field names `fnames c` (`k c` ordinary, then `j c` recursive), every field kept, the
induction hypotheses about the recursive fields, without binders. -/
def memG (nm t : Lean.Name) (iid : InductiveId) {N : Nat} (k j : Fin N → Nat) (cn : Fin N → Lean.Name)
    (fnames : Fin N → List Lean.Name) : RecMember :=
  ⟨nm, t :: List.nil, iid, List.ofFn fun c => (c.val, ⟨cn c, fnames c,
    List.ofFn fun i : Fin (j c) => ⟨0, k c + i.val, List.nil⟩⟩, Array.replicate (k c + j c) .keep)⟩

theorem foldl_app_eq_mkApps : ∀ (as : List LBTerm) (h : LBTerm), as.foldl .app h = mkApps h as
  | [], _ => rfl
  | a :: as, h => foldl_app_eq_mkApps as (.app h a)

theorem filter_keep (F : Nat) :
    (List.range F).filter (fun f => ((Array.replicate F Erasure.ConstructorArgRelevance.keep)[f]? ==
      some .keep)) = List.range F := by
  apply List.filter_eq_self.2
  intro f hf
  simp only [List.mem_range] at hf
  simp [hf]
  rfl

theorem idxOf_range {F f : Nat} (hf : f < F) : (List.range F).idxOf? f = some f := by
  rw [List.idxOf?_eq_some_iff]
  simp [hf]
  intro j hj; omega

/-- The fixpoint `recFix` builds for `memG`, open in the let-bound minor premises. -/
def fixGG (iid : InductiveId) {N : Nat} (k j : Fin N → Nat) (nm tn : BinderName)
    (names : Fin N → List BinderName) : LBTerm :=
  .fix (⟨nm, .lambda tn (.case (iid, 0) (.bvar 0) (List.ofFn fun c =>
    (names c, mkApps (.bvar (k c + j c + 2 + (N - 1 - c.val))) (fieldVars (k c + j c) ++
      List.ofFn (fun i : Fin (j c) => .app (.bvar (k c + j c + 1)) (.bvar (j c - 1 - i))))))), 0⟩ ::
    List.nil) 0

theorem recFix_memG (nm t : Lean.Name) (iid : InductiveId) {N : Nat} (k j : Fin N → Nat)
    (cn : Fin N → Lean.Name) (fnames : Fin N → List Lean.Name)
    (hfn : ∀ c, (fnames c).length = k c + j c) :
    recFix N 0 false (memG nm t iid k j cn fnames :: List.nil) 0 =
      fixGG iid k j (fixDefName (Lean.mkRecName nm)) (binderNameOf t)
        (fun c => (fnames c).map binderNameOf) := by
  simp only [recFix, memG, fixGG, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.foldr_cons, List.foldr_nil]
  congr 5
  rw [List.map_ofFn]
  congr 1
  funext c
  simp only [Function.comp_def, hfn, filter_keep, List.length_range]
  have hf : ∀ f ∈ List.range (k c + j c), (match (List.range (k c + j c)).idxOf? f with
      | some p => LBTerm.bvar (0 + (k c + j c) - 1 - p)
      | none => LBTerm.box) = LBTerm.bvar (k c + j c - 1 - f) := by
    intro f hf
    rw [idxOf_range (List.mem_range.mp hf)]
    simp
  refine Prod.ext ?_ ?_
  · show List.map (fun f => binderNameOf ((fnames c).getD f Lean.Name.anonymous))
      (List.range (k c + j c)) = List.map binderNameOf (fnames c)
    rw [← hfn c]
    apply List.ext_getElem (by simp)
    intro q h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2)]
    rfl
  · show List.foldl LBTerm.app _ _ = _
    rw [foldl_app_eq_mkApps]
    congr 1
    · congr 1
      · unfold fieldVars
        exact List.map_congr_left hf
      · rw [List.map_ofFn]
        congr 1
        funext i
        simp only [Function.comp_def, List.length_nil, List.foldr_nil, List.range_zero,
          List.foldl_nil, Nat.zero_add]
        rw [idxOf_range (by omega)]
        simp only [List.getElem?_cons_zero, Option.map_some, List.length_cons, List.length_nil,
          Option.getD_some, Nat.sub_self, List.replicate_zero, List.foldl_nil]
        congr 1
        all_goals (try congr 1)
        all_goals (have := i.isLt; omega)

end shape

/-! ## The let-bound minor premises -/

section lets

/-- The fixpoint with the head `P c` in the branch of `c`. -/
def fixGP (iid : InductiveId) {N : Nat} (k j : Fin N → Nat) (nm tn : BinderName)
    (names : Fin N → List BinderName) (P : Fin N → LBTerm) : LBTerm :=
  .fix (⟨nm, .lambda tn (.case (iid, 0) (.bvar 0) (List.ofFn fun c =>
    (names c, mkApps (P c) (fieldVars (k c + j c) ++
      List.ofFn (fun i : Fin (j c) => .app (.bvar (k c + j c + 1)) (.bvar (j c - 1 - i))))))), 0⟩ ::
    List.nil) 0

variable {iid : InductiveId} {N : Nat} {k j : Fin N → Nat} {nm tn : BinderName}
  {names : Fin N → List BinderName}

theorem fixGG_eq : fixGG iid k j nm tn names =
    fixGP iid k j nm tn names (fun c => .bvar (k c + j c + 2 + (N - 1 - c.val))) := rfl

theorem FFG_eq (vs : Fin N → LBTerm) : FFG iid k j nm tn names vs = fixGP iid k j nm tn names vs := rfl

theorem csubst_fixGP (hnames : ∀ c, (names c).length = k c + j c) (t : LBTerm) (m : Nat)
    (P : Fin N → LBTerm) :
    csubst t m (fixGP iid k j nm tn names P) =
      fixGP iid k j nm tn names (fun c => csubst t (m + 1 + 1 + (k c + j c)) (P c)) := by
  simp only [fixGP, csubst, csubstD, csubstB_eq_map, List.map_ofFn, List.length_cons,
    List.length_nil]
  congr 5
  congr 1
  funext c
  simp only [Function.comp_def, hnames, ParBox.csubst_mkApps, csubstL_eq_map, List.map_append,
    fieldVars_csubst _ (show k c + j c ≤ m + 1 + 1 + (k c + j c) by omega), List.map_ofFn]
  rw [show m + (0 + 1) + 1 + (k c + j c) = m + 1 + 1 + (k c + j c) by omega]
  congr 3
  congr 1
  funext i
  simp only [csubst]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- The substitution of the values `vl` of let-bound terms, the first outermost, at depth `d`. -/
def substLetsAt : List LBTerm → Nat → LBTerm → LBTerm
  | [], _, t => t
  | v :: vs, d, t => substLetsAt vs d (csubst v (vs.length + d) t)

theorem substLetsAt_closed : ∀ (vl : List LBTerm) (d : Nat) {t : LBTerm}, closedn 0 t = true →
    substLetsAt vl d t = t
  | [], _, _, _ => rfl
  | v :: vs, d, t, ht => by
    simp only [substLetsAt, TargetSubst.csubst_closedn v t 0 _ ht (Nat.zero_le _)]
    exact substLetsAt_closed vs d ht

theorem substLetsAt_bvar : ∀ (vl : List LBTerm) (d c : Nat) (hc : c < vl.length),
    (∀ v ∈ vl, closedn 0 v = true) →
    substLetsAt vl d (.bvar (d + (vl.length - 1 - c))) = vl[c]
  | [], _, _, hc, _ => absurd hc (by simp)
  | v :: vs, d, c, hc, hcl => by
    simp only [substLetsAt, List.length_cons]
    rcases c with _ | c
    · rw [show d + (vs.length + 1 - 1 - 0) = vs.length + d by omega]
      simp only [csubst, ite_true, List.getElem_cons_zero]
      exact substLetsAt_closed vs d (hcl v (by simp))
    · simp only [List.length_cons] at hc
      simp only [csubst]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [show d + (vs.length + 1 - 1 - (c + 1)) = d + (vs.length - 1 - c) by omega]
      exact substLetsAt_bvar vs d c (by omega) (fun w hw => hcl w (by simp [hw]))

theorem substLetsAt_fixGP (hnames : ∀ c, (names c).length = k c + j c) :
    ∀ (vl : List LBTerm) (P : Fin N → LBTerm),
    substLetsAt vl 0 (fixGP iid k j nm tn names P) =
      fixGP iid k j nm tn names (fun c => substLetsAt vl (k c + j c + 2) (P c))
  | [], _ => rfl
  | v :: vs, P => by
    simp only [substLetsAt]
    rw [csubst_fixGP hnames, substLetsAt_fixGP hnames vs]
    congr 1
    funext c
    rw [show vs.length + 0 + 1 + 1 + (k c + j c) = vs.length + (k c + j c + 2) by omega]

/-- **The let-bound minor premises substituted into `recFix`'s fixpoint give `FFG`.** -/
theorem substLets_fixGG (hnames : ∀ c, (names c).length = k c + j c) (vs : Fin N → LBTerm)
    (hvs : ∀ c, closedn 0 (vs c) = true) :
    substLetsAt (List.ofFn vs) 0 (fixGG iid k j nm tn names) = FFG iid k j nm tn names vs := by
  rw [fixGG_eq, substLetsAt_fixGP hnames, FFG_eq]
  congr 1
  funext c
  have h := substLetsAt_bvar (List.ofFn vs) (k c + j c + 2) c.val (by simp)
    (fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; exact hvs i)
  simp only [List.length_ofFn, List.getElem_ofFn] at h
  exact h

end lets

/-! ## The emitted recursor application -/

section emitted

/-- The minor premises let-bound around a term, the first outermost (the eraser's form). -/
def letsN : List (BinderName × LBTerm) → LBTerm → LBTerm
  | [], b => b
  | (n, m) :: ms, b => .letIn n m (letsN ms b)

theorem csubst_letsN (v : LBTerm) : ∀ (ms : List (BinderName × LBTerm)) (m : Nat) (b : LBTerm),
    (∀ x ∈ ms, closedn 0 x.2 = true) → csubst v m (letsN ms b) = letsN ms (csubst v (m + ms.length) b)
  | [], _, _, _ => rfl
  | (n, t) :: ms, m, b, hcl => by
    simp only [letsN, csubst, List.length_cons]
    rw [TargetSubst.csubst_closedn v t 0 _ (hcl (n, t) (by simp)) (Nat.zero_le _),
      csubst_letsN v ms (m + 1) b (fun x hx => hcl x (by simp [hx]))]
    rw [show m + 1 + ms.length = m + (ms.length + 1) by omega]

theorem ev_letsN : ∀ {ms : List (BinderName × LBTerm)} {vl : List LBTerm},
    List.Forall₂ (fun m v => Ev ρ m.2 v) ms vl → (∀ x ∈ ms, closedn 0 x.2 = true) →
    ∀ {b r : LBTerm}, Ev ρ (letsN ms b) r → Ev ρ (substLetsAt vl 0 b) r
  | _, _, .nil, _, _, _, h => h
  | (n, t) :: ms, v :: vl, .cons hv rest, hcl, b, r, h => by
    obtain ⟨v', hv', h⟩ := NaturalModel.Struct3.NatRecEnc.letIn_inv h
    obtain rfl := Test.LBEval.deterministic hv' hv
    rw [csubst_letsN v' ms 0 b (fun x hx => hcl x (by simp [hx]))] at h
    have := ev_letsN rest (fun x hx => hcl x (by simp [hx])) h
    simp only [substLetsAt]
    rw [rest.length_eq.symm, Nat.add_zero] at *
    simpa using this

theorem substLetsAt_app : ∀ (vl : List LBTerm) (d : Nat) (a b : LBTerm),
    substLetsAt vl d (.app a b) = .app (substLetsAt vl d a) (substLetsAt vl d b)
  | [], _, _, _ => rfl
  | v :: vs, d, a, b => by simp only [substLetsAt, csubst]; exact substLetsAt_app vs d _ _

open Erasure (recFix binderNameOf fixDefName)

variable [hρ : GEnvC ρ iid N (fun c => k c + j c)]

/-- **The eraser's recursor application against `recGPI`, for a one-sort block**: every value
of `let m₀ := ms 0; …; let m_{N-1} := ms (N-1); recFix … maj` (the term the eraser emits for the
recursor applied to closed minor premises and a closed major premise whose value is a tree) is a
value of `recGPI iid N k j 0 maj (ms 0) … (ms (N-1))`. -/
theorem recFix_emitted (nm t : Lean.Name) (cn : Fin N → Lean.Name) (fnames : Fin N → List Lean.Name)
    (hfn : ∀ c, (fnames c).length = k c + j c) (mnames : Fin N → BinderName)
    {ms vs : Fin N → LBTerm} (hmsc : ∀ c, closedn 0 (ms c) = true) (hms : ∀ c, Ev ρ (ms c) (vs c))
    (hvs : ∀ c, closedn 0 (vs c) = true) (hvf : ∀ c, Ev ρ (vs c) (vs c))
    (hg : ρ.fl.with_guarded_fix = true) {maj m : LBTerm} (hmaj : Ev ρ maj m)
    (hmajc : closedn 0 maj = true) (hm : TV ρ iid k j m) {r : LBTerm}
    (h : Ev ρ (letsN (List.ofFn fun c => (mnames c, ms c))
      (.app (recFix N 0 false (memG nm t iid k j cn fnames :: List.nil) 0) maj)) r) :
    Ev ρ (mkApps (.app (recGPI iid N k j (fun _ _ => 0)) maj) (List.ofFn ms)) r := by
  have hnames : ∀ c, ((fnames c).map binderNameOf).length = k c + j c := fun c => by simp [hfn]
  have h1 := ev_letsN (ρ := ρ) (vl := List.ofFn vs)
    (forall₂_ofFn _ _ (fun c => hms c)) (fun x hx => by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx; exact hmsc c) h
  rw [substLetsAt_app, substLetsAt_closed _ _ hmajc, recFix_memG nm t iid k j cn fnames hfn,
    substLets_fixGG hnames vs hvs] at h1
  -- the major premise enters through its value
  have h2 : Ev ρ (.app (FFG iid k j (fixDefName (Lean.mkRecName nm)) (binderNameOf t)
      (fun c => (fnames c).map binderNameOf) vs) m) r := by
    unfold Ev at h1 ⊢
    exact NaturalModel.Struct3.NatRecEnc.ev_app_arg (fun w hw => by
      obtain rfl := Test.LBEval.deterministic hw hmaj; exact (hm.closed_final).2.1) h1
  have h3 := FFG_tv hnames hvs hvf hg hm r h2
  refine ev_mkApps_congr (forall₂_ofFn _ _ (fun c w hw => by
      obtain rfl := Test.LBEval.deterministic hw (hvf c); exact hms c))
    (fun w hw => NaturalModel.Struct3.NatRecEnc.ev_app_arg (fun w' hw' => by
      obtain rfl := Test.LBEval.deterministic hw' (hm.closed_final).2.1; exact hmaj) hw) h3

end emitted

end NaturalModel.Struct3.RecEncGen
