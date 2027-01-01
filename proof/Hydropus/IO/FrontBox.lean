import Hydropus.IO.BoxDat

/-!
# From Lean to λpure, for observations: from λ□ to λpure

**`passB_dat`**: pass B keeps the elements of observations, if the types of data are declared as in Lean and have no parameters any more (`DEnv True`).
`passB_num`: at numbers this needs no condition. An application of values in λ□env is one in λpure for every pair of related values (`sim_applyV'`), so
nothing is compiled again: the program is that of `main` alone.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open LcnfProof LcnfProof.PassB.N
open LcnfProof.LBEnv (EVal)
open LcnfProof.PassB (PassBOut)
open Middle.PG (nparsOf_ctor)
open Pipeline Pipeline.Spec

namespace Hydropus.IO

/-! ## The syntactic conditions of an observation -/

theorem satT_enc (n : Nat) : satT (enc n) = true := by
  have h := satV_encV n
  unfold encV at h
  unfold enc
  split at h
  · rename_i hn; simp only [hn, ite_true]; rfl
  · rename_i hn
    simp only [hn, ite_false]
    cases h with | clos _ h => exact h

theorem wfix_mkApps_prims (ds : List Nat) : ∀ h : LBTerm, LBEnv.G0.wfix h = true → LBEnv.G0.wfix (mkApps h (ds.map primN)) = true := by
  induction ds with
  | nil => intro h hh; simpa [mkApps] using hh
  | cons d ds ih => intro h hh; simp only [List.map_cons, mkApps]; exact ih _ (by simp [LBEnv.G0.wfix, primN, hh])

theorem wfix_enc (n : Nat) : LBEnv.G0.wfix (enc n) = true := by
  unfold enc
  split
  · rfl
  · simp only [limbVal, LBEnv.G0.wfix]; exact wfix_mkApps_prims _ _ rfl

theorem mkApps_ind {P : LBTerm → Prop} (ha : ∀ f x, P f → P x → P (.app f x)) : ∀ (as : List LBTerm) (h : LBTerm), P h → (∀ a ∈ as, P a) → P (mkApps h as)
  | .nil, _, hh, _ => hh
  | .cons a as, h, hh, H => mkApps_ind ha as (.app h a) (ha _ _ hh (H a List.mem_cons_self)) fun b hb => H b (List.mem_cons_of_mem _ hb)

/-- A property of observations, from the one of the main term. -/
theorem box_ind {P : LBTerm → Prop} (ha : ∀ f x, P f → P x → P (.app f x)) (hn : ∀ n, P (enc n)) (hb : P .box) (hc : ∀ i c, P (.construct i c .nil))
    {np : Name → Nat} {t : LBTerm} (h : P t) (a : DObs) : P (a.box np t) :=
  box_rel (Q := fun t _ => P t) (np' := np) (t' := t) (fun _ _ _ _ => ha _ _) h a (a.all_of fun d =>
    Ty.rep_rel (G := boxA np) (G' := boxA np) (R := fun t _ => P t) hn (fun T c xs ys _ h => mkApps_ind ha _ _ (hc _ _) fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]; exact hb
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact (List.forall₂_iff_get.1 h).2 k hk (h.length_eq ▸ hk)) d.ty d.el)

theorem wfix_box {np : Name → Nat} {t : LBTerm} (h : LBEnv.G0.wfix t = true) (a : DObs) : LBEnv.G0.wfix (a.box np t) = true :=
  box_ind (P := fun t => LBEnv.G0.wfix t = true) (fun _ _ h1 h2 => by simp only [LBEnv.G0.wfix, h1, h2, Bool.and_self]) wfix_enc rfl (fun _ _ => rfl) h a

theorem satT_box {np : Name → Nat} {t : LBTerm} (h : satT t = true) (a : DObs) : satT (a.box np t) = true :=
  box_ind (P := fun t => satT t = true) (fun _ _ h1 h2 => by simp only [satT,satS_of_satT h1, h2, Bool.and_self]) satT_enc rfl (fun _ _ => rfl) h a

/-! ## Pass B -/

/-- An operation with the arguments `xs`, where `k` more may follow, takes at most `xs.length + k`. -/
theorem natArgs_satS {lenv : GlobalDeclarations} {ρ : List EVal} : ∀ {f : LBTerm} {op : NatOp} {xs : List Nat} {k : Nat},
    NatArgs lenv ρ f op xs → satS k f = true → op.ar ≤ xs.length + k
  | _, _, _, _, .head _ hop, h => by simpa [satS, axAr, hop] using h
  | _, _, _, _, .arg hs _ _, h => by
    simp only [satS, Bool.and_eq_true] at h
    have := natArgs_satS hs h.1
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- **An operation in a saturated term has all its arguments**, so the term does not wait for one more. -/
theorem natArgs_satT {lenv : GlobalDeclarations} {ρ : List EVal} {f : LBTerm} {op : NatOp} {xs : List Nat} (h : NatArgs lenv ρ f op xs)
    (hs : satT f = true) : op.ar ≤ xs.length := by
  cases h with
  | head _ hop => simp [satT, hop] at hs
  | arg h1 _ _ =>
    simp only [satT, Bool.and_eq_true] at hs
    simpa using natArgs_satS h1 hs.1

theorem app_inv {lenv : GlobalDeclarations} {ρ : List EVal} {f x : LBTerm} {v : EVal} (hf : satT f = true)
    (h : EvalEnv lenv ρ (.app f x) v) : ∃ vf vx, EvalEnv lenv ρ f vf ∧ EvalEnv lenv ρ x vx ∧ ApplyV lenv vf vx v := by
  cases h with
  | app h1 h2 h3 => exact ⟨_, _, h1, h2, h3⟩
  | natOp hs _ _ har _ => have := natArgs_satT hs hf; omega

theorem enc_inv {lenv : GlobalDeclarations} {n : Nat} {v : EVal} (h : EvalEnv lenv List.nil (enc n) v) : v = encV n := by
  unfold enc at h
  unfold encV
  split at h
  · rename_i hn; simp only [hn, ite_true]; cases h; rfl
  · rename_i hn; simp only [hn, ite_false]; cases h; rfl

/-! ## Data in λ□env -/

/-- The value of a constructor spine. -/
theorem spine_inv {L : GlobalDeclarations} {i : InductiveId} {c : Nat} (xs : List LBTerm) (hs : ∀ x ∈ xs, satT x = true) {v : EVal}
    (h : EvalEnv L List.nil (mkApps (.construct i c .nil) xs) v) :
    ∃ vs, v = .con i c vs ∧ List.Forall₂ (EvalEnv L List.nil) xs vs ∧ ∃ m o cd, lookupCtor L i c = some (m, o, cd) := by
  induction xs using List.reverseRecOn generalizing v with
  | nil =>
    cases h with
    | construct h => obtain ⟨⟨m, o, cd⟩, h⟩ := Option.isSome_iff_exists.1 h; exact ⟨_, rfl, .nil, m, o, cd, h⟩
  | append_singleton xs x ih =>
    rw [Middle.mkApps_snoc'] at h
    have hs' := fun y hy => hs y (List.mem_append_left _ hy)
    obtain ⟨vf, vx, h1, h2, h3⟩ := app_inv (mkApps_ind (P := fun t => satT t = true)
      (fun _ _ h1 h2 => by simp only [satT, satS_of_satT h1, h2, Bool.and_self]) xs _ rfl hs') h
    obtain ⟨vs, rfl, h4, h5⟩ := ih hs' h1
    cases h3 with
    | con _ _ => exact ⟨_, rfl, List.rel_append h4 (.cons h2 .nil), h5⟩

/-- The declaration of a constructor of data has as many arguments as the constructor has fields. -/
theorem DEnv.args {L : GlobalDeclarations} (H : DEnv True L) {T : Name} {c k : Nat} (hT : (T, c, k) ∈ arity) {m : MutualInductiveBody}
    {o : OneInductiveBody} {cd : ConstructorBody} (h : lookupCtor L (dataId T) c = some (m, o, cd)) : m.npars + cd.nargs = k := by
  have h1 : npOf L T = 0 := H.par _ hT (.inl trivial)
  have h2 : cd.nargs = k := H.nargs _ hT m o cd h
  rw [npOf, nparsOf_ctor h] at h1
  omega

/-- **The value of the term of an element is represented by its value in λpure.** -/
theorem W_dat {L : GlobalDeclarations} {O}(H : DEnv True L) (d : Dat) {v : EVal}
    (h : EvalEnv L List.nil (d.rep (boxA (npOf L))) v) : W L O v (d.rep valF) := by
  refine (Ty.rep_rel (G := boxA (npOf L)) (G' := valF) (R := fun t w => satT t = true ∧ ∀ v, EvalEnv L List.nil t v → W L O v w)
    (fun n => ⟨satT_enc n, fun v h => enc_inv h ▸ .num (decV_encV n)⟩) (fun T c xs ys hT hx => ?_) d.ty d.el).2 v h
  have e : (boxA (npOf L)).con T c xs = spineD T c xs := by simp only [boxA, H.par _ hT (.inl trivial), List.replicate_zero, List.nil_append]
  have hs : ∀ x ∈ xs, satT x = true := fun x hx' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx'
    exact ((List.forall₂_iff_get.1 hx).2 k hk (hx.length_eq ▸ hk)).1
  rw [e]
  refine ⟨mkApps_ind (P := fun t => satT t = true) (fun _ _ h1 h2 => by simp only [satT, satS_of_satT h1, h2, Bool.and_self]) xs _ rfl hs, fun v h => ?_⟩
  obtain ⟨vs, rfl, h1, m, o, cd, h2⟩ := spine_inv xs hs h
  have hl : vs.length = ys.length := h1.length_eq.symm.trans hx.length_eq
  have := W.con (O := O) (ws := ys) h2 (h1.length_eq.symm.trans (H.args hT h2).symm) (List.forall₂_iff_get.2 ⟨hl, fun k h3 h4 =>
    ((List.forall₂_iff_get.1 hx).2 k (hx.length_eq ▸ h4) h4).2 _ ((List.forall₂_iff_get.1 h1).2 k _ h3)⟩)
  rwa [hl] at this

/-- **What represents a value of an element in λpure is a value of it.** -/
theorem dat_W {L : GlobalDeclarations} {O}(H : DEnv True L) (d : Dat) {t : LBTerm} {rv : EVal} {w : LcnfProof.Impure.IVal}
    (h : d.rep (boxP (npOf L)) t) (hr : LBEnv.G0.ReprG rv t) (hs : SatV rv) (hw : W L O rv w) : d.rep looseA w := by
  refine Ty.rep_rel (G := boxP (npOf L)) (G' := looseA) (R := fun X Y => ∀ t w, X t → (∃ rv, LBEnv.G0.ReprG rv t ∧ SatV rv ∧ W L O rv w) → Y w)
    (fun n t w e ⟨rv, h1, h2, h3⟩ => ?_) (fun T c Xs Ys hT hX t w ht ⟨rv, h1, h2, h3⟩ => ?_) d.ty d.el t w h ⟨rv, hr, hs, hw⟩
  · cases (show t = enc n from e); exact W_decV h3 (LBEnv.G0.N.decV_of_decS h1 h2 (decS_enc n))
  · obtain ⟨as, rfl, hl, hf⟩ := ht
    rw [H.par _ hT (.inl trivial)] at hl hf
    obtain ⟨vs, rfl, h4⟩ : ∃ vs, rv = .con (dataId T) c vs ∧ List.Forall₂ LBEnv.G0.ReprG vs as := by
      generalize e : spineD T c as = t at h1
      have hh := congrArg headOf e
      rw [headOf_mkApps] at hh
      cases h1 with
      | con h1 => obtain ⟨e1, e2, rfl⟩ := Middle.PG.mkApps_ctor_inj e; cases e1; cases e2; exact ⟨_, rfl, h1⟩
      | fixApp => rw [headOf_mkApps] at hh; cases hh
      | _ => cases hh
    cases h3 with
    | num h => simp [PassB.N.decV] at h
    | conPart h5 h6 _ => have := H.args hT h5; have := h4.length_eq; omega
    | con h5 h6 h7 =>
      refine ⟨_, _, _, rfl, rfl, Fits.trans (R' := fun Y X => ∀ t w, X t → (∃ rv, LBEnv.G0.ReprG rv t ∧ SatV rv ∧ W L O rv w) → Y w) hX hf
        (S := fun t w => ∃ rv, LBEnv.G0.ReprG rv t ∧ SatV rv ∧ W L O rv w) (.of_forall ?_) fun _ _ _ _ g1 g2 g3 => g1 _ _ g2 g3⟩
      exact List.forall₂_iff_get.2 ⟨h4.length_eq.symm.trans h7.length_eq, fun k k1 k2 => ⟨vs[k]'(h4.length_eq ▸ k1),
        (List.forall₂_iff_get.1 h4).2 k _ k1, LBEnv.G0.N.satV_con_inv h2 _ (List.getElem_mem _), (List.forall₂_iff_get.1 h7).2 k _ k2⟩⟩

/-! ## The observations -/

/-- **Every value of an observation in λ□env has a value in λpure**, if this is so for the data in it. -/
theorem passB_obs {p : LProg} {out : PassBOut} (hw : WfLB p) (hout : passBOut p.1 p.2 = .ok out) {np : Name → Nat} :
    ∀ (a : DObs), a.All (fun d => ∀ v, EvalEnv p.1 List.nil (d.rep (boxA np)) v → W p.1 (originOf out) v (d.rep valF)) → ∀ {v : EVal},
      EvalEnv p.1 List.nil (a.box np p.2) v → ∃ w, PureObsD (progOfDecls out.decls) a w ∧ W p.1 (originOf out) v w
  | .main, _, v, h => by
    obtain ⟨n, w, h1, h2⟩ := passB_correct3 h hout hw.input
    exact ⟨w, .main h1, h2⟩
  | .dat d, hd, v, h => ⟨_, .dat, hd v h⟩
  | .app f x, hd, v, h => by
    obtain ⟨vf, vx, h1, h2, h3⟩ := app_inv (satT_box hw.sat f) h
    obtain ⟨wf, g1, r1⟩ := passB_obs hw hout f hd.1 h1
    obtain ⟨wx, g2, r2⟩ := passB_obs hw hout x hd.2 h2
    have HP := progHyp_of_passB hout hw.input
    obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
    obtain ⟨-, H, HK, -⟩ := progCheck_codeHyp hs HP.check HP.wrap
    obtain ⟨k, w, g3, r3⟩ := sim_applyV' H HK HP.lamCode HP.fixCode h3 _ _ r1 r2
    exact ⟨w, .app g1 g2 g3, r3⟩

/-- **Pass B keeps the elements of observations.** -/
theorem passB_dat {p : LProg} {out : PassBOut} (hw : WfLB p) (hout : passBOut p.1 p.2 = .ok out) (H : DEnv True p.1) {a : DObs} {d : Dat}
    (h : BoxDat p a d) : PureDat out.decls a d := by
  obtain ⟨w, h1, h2⟩ := h
  obtain ⟨rv, e, r, s⟩ := lbox_env_correct_natS hw.bodies hw.lenvWfix hw.satL hw.axNoBody hw.axRes h1 (closed_box hw.closed a)
    (wfix_box hw.wfix a) (satT_box hw.sat a)
  obtain ⟨u, h3, h4⟩ := passB_obs hw hout a (a.all_of fun d _ => W_dat H d) e
  exact ⟨u, h3, dat_W H d h2 r s h4⟩

/-- **Pass B keeps the numbers of observations** (`lbox_to_pure_nat_num` is the case `main`). -/
theorem passB_num {p : LProg} {out : PassBOut} (hw : WfLB p) (hout : passBOut p.1 p.2 = .ok out) {a : Obs} {n : Nat} (h : BoxNum p a n) :
    PureNum out.decls a n := by
  obtain ⟨w, h1, rfl⟩ := boxDat_num.2 h
  obtain ⟨rv, e, r, s⟩ := lbox_env_correct_natS hw.bodies hw.lenvWfix hw.satL hw.axNoBody hw.axRes h1 (closed_box hw.closed a.toD)
    (wfix_box hw.wfix a.toD) (satT_box hw.sat a.toD)
  obtain ⟨u, h3, h4⟩ := passB_obs hw hout a.toD (a.all_num fun n v h => enc_inv h ▸ .num (decV_encV n)) e
  exact pureDat_num.1 ⟨u, h3, W_decV h4 (LBEnv.G0.N.decV_of_decS r s (decS_enc n))⟩

end Hydropus.IO
