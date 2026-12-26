import NaturalModel.Struct3.RecEncGen

set_option autoImplicit false

/-!
# The shipped eraser's recursor encoding and `recGPI` have the same values on trees

`RecEncGen.FFG_tv` and `recFix_emitted` give one direction (every value of the eraser's
recursor application is a value of `recGPI`'s). This file gives the other one, so that the two
terms have the same values (`FFG_iff`, `recFix_iff`):

* `ev_betaChain_inv`: the inversion of a chain of β-steps (`ev_betaChain` read backwards);
* `recGP_inv`: the inversion of `ev_recGP` at recursive fields of arity `0`: a value of `recGPI`
  applied to a constructor value and minor premises is a value of the minor premise applied to the
  fields and the recursive calls;
* `FFG_of_recGP`: every value of `recGPI` applied to a tree value `m` and to `vs` is a value of
  `FFG vs` applied to `m`;
* `ev_letsN_fwd`, `recFix_iff`: the same for the let-bound form the eraser emits.
-/

namespace NaturalModel.Struct3.RecEncCert

open EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev fix_app_inv substl_closed)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.NatRecEnc (ev_app_arg ev_app_fun lambda_inv case_ctor_inv)
open NaturalModel.Struct3.RecEncGen
open NaturalModel.EraseSim4 (fieldVars substl_fieldVars)
open NaturalModel.EraseSim3 (substl_bvar_of idx_field)

variable {ρ : RParams}

/-! ## Inversion of a chain of β-steps -/

/-- **A chain of β-steps read backwards**: a value of `f` applied to `xs`, where `f` evaluates to
`n + 1` λ-abstractions and `xs` to `vs`, is a value of the body with `vs` substituted. -/
theorem ev_betaChain_inv : ∀ (n : Nat) (xs vs : Fin (n + 1) → LBTerm) (B : LBTerm) {r f : LBTerm},
    (∀ i, Ev ρ (xs i) (vs i)) → Ev ρ f (lams (n + 1) B) →
    Ev ρ (mkApps f (List.ofFn xs)) r → Ev ρ (substAll (n + 1) vs B) r
  | 0, xs, vs, B, r, f, hxs, hf, h => by
    simp only [List.ofFn_succ, List.ofFn_zero, mkApps] at h
    have h1 := ev_app_fun (g := lams 1 B) (fun w hw => by
      obtain rfl := Test.LBEval.deterministic hw hf; exact .atom rfl) h
    obtain ⟨v, hv, hr⟩ := lambda_inv h1
    obtain rfl := Test.LBEval.deterministic hv (hxs 0)
    exact hr
  | n + 1, xs, vs, B, r, f, hxs, hf, h => by
    rw [List.ofFn_succ, mkApps] at h
    have hf' : Ev ρ (.app f (xs 0)) (lams (n + 1) (csubst (vs 0) (n + 1) B)) := by
      refine LBEval.beta hf (hxs 0) ?_
      show Ev ρ (csubst (vs 0) 0 (lams (n + 1) B)) _
      rw [csubst_lams, Nat.zero_add]
      exact .atom rfl
    exact ev_betaChain_inv n (fun i => xs i.succ) (fun i => vs i.succ) (csubst (vs 0) (n + 1) B)
      (fun i => hxs _) hf' h

/-! ## Inversion of the run of `recGPI` -/

section recgp

variable {N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]

/-- **`ev_recGP` read backwards**: a value of `recGPI` applied to a major premise evaluating to
the constructor `c` applied to closed `ws`, `rs`, and to minor premises evaluating to closed
values `vs`, is a value of `vs c` applied to `ws`, `rs` and the recursive calls. -/
theorem recGP_inv (c : Fin N) {m : LBTerm} {ws : Fin (k c) → LBTerm} {rs : Fin (j c) → LBTerm}
    (hws : ∀ i, closedn 0 (ws i) = true) (hrs : ∀ i, closedn 0 (rs i) = true)
    (hm : Ev ρ m (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs)))
    (hmv : Ev ρ (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs))
      (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs)))
    (xs vs : Fin N → LBTerm) (hxs : ∀ i, Ev ρ (xs i) (vs i))
    (hvs : ∀ i, closedn 0 (vs i) = true) (hvf : ∀ i, Ev ρ (vs i) (vs i)) {r : LBTerm}
    (h : Ev ρ (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) r) :
    Ev ρ (mkApps (vs c) (List.ofFn ws ++ List.ofFn rs ++
      List.ofFn (ihValPI iid N k j ar c rs vs))) r := by
  have hmvc : closedn 0 (mkApps (.construct iid c.val List.nil)
      (List.ofFn ws ++ List.ofFn rs)) = true := by
    refine NatI.closedn_mkApps' rfl fun a ha => ?_
    simp only [List.mem_append, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hws i
    · exact hrs i
  have hbr : (brsP N k j ar)[c.val]? = some (List.replicate (k c + j c) .anon, bodyP N k j ar c) := by
    simp [brsP]
  obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := c.isLt; omega⟩
  subst hN'
  have hhead := ev_recGP_head (k := k) (j := j) (ar := ar) hm hmv (Nat.succ_pos _)
  have h1 := ev_betaChain_inv N' xs vs _ hxs hhead h
  rw [substAll_B1P hmvc vs hvs] at h1
  have hcase : Ev ρ (.case (iid, 0)
      (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs)) (brsP (N' + 1) k j ar))
      (lams (N' + 1 + 1) (mkApps (.bvar (N' + 1 - 1 - c))
        (List.ofFn ws ++ List.ofFn rs ++ List.ofFn (ihMidP (N' + 1) (ar c) rs)))) := by
    obtain ⟨_, hcp⟩ := ctorIsProp_GX (ρ := ρ) (iid := iid) (k := fun c => k c + j c) c
    refine LBEval.iota (by rw [hρ.h.fl]; rfl) hmv hcp hbr (by simp) (by simp) ?_
    rw [iotaRed, List.drop_zero, substl_bodyP c ws rs hws hrs]
    exact .atom rfl
  have hl : (recGPI iid (N' + 1) k j ar :: List.ofFn vs) =
      List.ofFn (Fin.cons (recGPI iid (N' + 1) k j ar) vs : Fin (N' + 1 + 1) → LBTerm) := by
    simp [List.ofFn_succ]
  rw [hl] at h1
  have h2 := ev_betaChain_inv (N' + 1) _ (Fin.cons (recGPI iid (N' + 1) k j ar) vs) _ (fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; exact .atom rfl
      · simp only [Fin.cons_succ]; exact hvf i) hcase h1
  rw [substAll_BcP c ws rs hws hrs vs hvs] at h2
  exact h2

end recgp

/-! ## The reverse simulation on trees -/

section trees

variable {iid : InductiveId} {N : Nat} {k j : Fin N → Nat}
variable [hρ : GEnvC ρ iid N (fun c => k c + j c)]
variable {nm tn : BinderName} {names : Fin N → List BinderName} {vs : Fin N → LBTerm}
  (hnames : ∀ c, (names c).length = k c + j c) (hvs : ∀ c, closedn 0 (vs c) = true)
  (hvf : ∀ c, Ev ρ (vs c) (vs c)) (hg : ρ.fl.with_guarded_fix = true)
include hnames hvs hvf hg

/-- **`recGPI` against the eraser's fixpoint, the other direction**: every value of `recGPI`
applied to a tree value `m` and to `vs` is a value of `FFG vs` applied to `m`. -/
theorem FFG_of_recGP {m : LBTerm} (hm : TV ρ iid k j m) : ∀ r,
    Ev ρ (mkApps (.app (recGPI iid N k j (fun _ _ => 0)) m) (List.ofFn vs)) r →
    Ev ρ (.app (FFG iid k j nm tn names vs) m) r := by
  have hFc := FFG_closed (iid := iid) (nm := nm) (tn := tn) (names := names) (vs := vs) hnames hvs
  induction hm with
  | mk c ws rs hws hrs ih =>
    intro r h
    have hmcf := (TV.mk (ρ := ρ) c ws rs hws hrs).closed_final
    have h1 := recGP_inv (ar := fun _ _ => 0) c (fun i => (hws i).1) (fun i => (hrs i).closed_final.1)
      hmcf.2.1 hmcf.2.1 vs vs hvf hvs hvf h
    have hihv : List.ofFn (ihValPI iid N k j (fun _ _ => 0) c rs vs) =
        List.ofFn (fun i => mkApps (.app (recGPI iid N k j (fun _ _ => 0)) (rs i)) (List.ofFn vs)) := by
      rfl
    rw [hihv] at h1
    -- the recursive calls of `FFG`
    have h2 := ev_mkApps_congr (ρ := ρ)
      (forall₂_append' (forall₂_refl' (fun a w h => h) (List.ofFn ws ++ List.ofFn rs))
        (forall₂_ofFn (fun i => mkApps (.app (recGPI iid N k j (fun _ _ => 0)) (rs i)) (List.ofFn vs))
          (fun i => LBTerm.app (FFG iid k j nm tn names vs) (rs i))
          (fun i => ih i))) (f := vs c) (g := vs c) (fun w h => h) h1
    -- the run of `FFG` on the constructor value
    have hbrc : ∀ (t : LBTerm) (c' : Fin N), csubst t (0 + (names c').length)
        (brF k j vs (FFG iid k j nm tn names vs) c') =
        brF k j vs (FFG iid k j nm tn names vs) c' := fun t c' => by
      rw [hnames]
      exact TargetSubst.csubst_closedn _ _ _ _ (closedn_brF hvs hFc c') (by omega)
    have hcl : ∀ t ∈ (List.ofFn ws ++ List.ofFn rs).reverse ++ List.nil, closedn 0 t = true := by
      intro t ht
      simp only [List.append_nil, List.mem_reverse] at ht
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
    have hiota : Ev ρ (iotaRed 0 (List.ofFn ws ++ List.ofFn rs)
        (names c, brF k j vs (FFG iid k j nm tn names vs) c)) r := by
      unfold iotaRed brF
      rw [List.drop_zero, NaturalModel.EraseSim2.substl_mkApps, substl_closed _ _ (hvs c),
        List.map_append, hfv, hih]
      simpa [List.append_assoc] using h2
    have hcase : Ev ρ (.case (iid, 0) (mkApps (.construct iid c.val List.nil)
        (List.ofFn ws ++ List.ofFn rs)) (List.ofFn fun c =>
          (names c, brF k j vs (FFG iid k j nm tn names vs) c))) r := by
      obtain ⟨_, hcp⟩ := ctorIsProp_GX (ρ := ρ) (iid := iid) (k := fun c => k c + j c) c
      refine LBEval.iota (by rw [hρ.h.fl]; rfl) hmcf.2.1 hcp (by simp) (by simp) (by simp [hnames])
        hiota
    have hbody : csubst (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs)) 0
        (.case (iid, 0) (.bvar 0) (List.ofFn fun c =>
          (names c, brF k j vs (FFG iid k j nm tn names vs) c))) =
        .case (iid, 0) (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs))
          (List.ofFn fun c => (names c, brF k j vs (FFG iid k j nm tn names vs) c)) := by
      simp only [csubst, ite_true, csubstB_eq_map, List.map_ofFn]
      simp only [Function.comp_def, hbrc]
    refine LBEval.fix (argsv := List.nil) hg (.atom (by rw [hρ.h.fl]; rfl)) hmcf.2.1
      (FFG_unfold hnames hvs) ?_
    refine LBEval.beta (.atom (by rw [hρ.h.fl]; rfl)) hmcf.2.1 ?_
    rw [hbody]
    exact hcase

/-- **The eraser's fixpoint and `recGPI` have the same values on trees.** -/
theorem FFG_iff {m : LBTerm} (hm : TV ρ iid k j m) (r : LBTerm) :
    Ev ρ (.app (FFG iid k j nm tn names vs) m) r ↔
      Ev ρ (mkApps (.app (recGPI iid N k j (fun _ _ => 0)) m) (List.ofFn vs)) r :=
  ⟨FFG_tv hnames hvs hvf hg hm r, FFG_of_recGP hnames hvs hvf hg hm r⟩

end trees

/-! ## The let-bound form -/

/-- **`let`-bound closed terms with final values, forwards** (`ev_letsN` read backwards). -/
theorem ev_letsN_fwd : ∀ {ms : List (BinderName × LBTerm)} {vl : List LBTerm},
    List.Forall₂ (fun m v => Ev ρ m.2 v) ms vl → (∀ x ∈ ms, closedn 0 x.2 = true) →
    ∀ {b r : LBTerm}, Ev ρ (substLetsAt vl 0 b) r → Ev ρ (letsN ms b) r
  | _, _, .nil, _, _, _, h => h
  | (n, t) :: ms, v :: vl, .cons hv rest, hcl, b, r, h => by
    refine LBEval.zeta hv ?_
    show Ev ρ (csubst v 0 (letsN ms b)) r
    rw [csubst_letsN v ms 0 b (fun x hx => hcl x (by simp [hx]))]
    refine ev_letsN_fwd rest (fun x hx => hcl x (by simp [hx])) ?_
    simp only [substLetsAt] at h
    rw [rest.length_eq.symm, Nat.add_zero] at h
    simpa using h

section emitted

open Erasure (recFix binderNameOf fixDefName)

variable {iid : InductiveId} {N : Nat} {k j : Fin N → Nat}
variable [hρ : GEnvC ρ iid N (fun c => k c + j c)]

/-- **The eraser's recursor application and `recGPI`'s have the same values**, at closed minor
premises with closed final values and a closed major premise whose value is a tree. -/
theorem recFix_iff (nm t : Lean.Name) (cn : Fin N → Lean.Name) (fnames : Fin N → List Lean.Name)
    (hfn : ∀ c, (fnames c).length = k c + j c) (mnames : Fin N → BinderName)
    {ms vs : Fin N → LBTerm} (hmsc : ∀ c, closedn 0 (ms c) = true) (hms : ∀ c, Ev ρ (ms c) (vs c))
    (hvs : ∀ c, closedn 0 (vs c) = true) (hvf : ∀ c, Ev ρ (vs c) (vs c))
    (hg : ρ.fl.with_guarded_fix = true) {maj m : LBTerm} (hmaj : Ev ρ maj m)
    (hmajc : closedn 0 maj = true) (hm : TV ρ iid k j m) (r : LBTerm) :
    Ev ρ (letsN (List.ofFn fun c => (mnames c, ms c))
      (.app (recFix N 0 false (memG nm t iid k j cn fnames :: List.nil) 0) maj)) r ↔
    Ev ρ (mkApps (.app (recGPI iid N k j (fun _ _ => 0)) maj) (List.ofFn ms)) r := by
  refine ⟨recFix_emitted nm t cn fnames hfn mnames hmsc hms hvs hvf hg hmaj hmajc hm, fun h => ?_⟩
  have hnames : ∀ c, ((fnames c).map binderNameOf).length = k c + j c := fun c => by simp [hfn]
  have hmf := hm.closed_final
  -- arguments to their values
  have h1 : Ev ρ (mkApps (.app (recGPI iid N k j (fun _ _ => 0)) m) (List.ofFn vs)) r :=
    ev_mkApps_congr (forall₂_ofFn _ _ (fun c w hw => by
        obtain rfl := Test.LBEval.deterministic hw (hms c); exact hvf c))
      (fun w hw => ev_app_arg (fun w' hw' => by
        obtain rfl := Test.LBEval.deterministic hw' hmaj; exact hmf.2.1) hw) h
  have h2 := FFG_of_recGP (nm := fixDefName (Lean.mkRecName nm)) (tn := binderNameOf t) hnames hvs
    hvf hg hm r h1
  refine ev_letsN_fwd (forall₂_ofFn _ _ (fun c => hms c)) (fun x hx => by
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx; exact hmsc c) ?_
  rw [substLetsAt_app, substLetsAt_closed _ _ hmajc, recFix_memG nm t iid k j cn fnames hfn,
    substLets_fixGG hnames vs hvs]
  exact ev_app_arg (fun w hw => by
    obtain rfl := Test.LBEval.deterministic hw hmf.2.1; exact hmaj) h2

end emitted

end NaturalModel.Struct3.RecEncCert
