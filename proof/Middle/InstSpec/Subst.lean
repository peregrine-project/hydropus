import Middle.InstSpec.Rel

/-!
# `G` and closedness, `G` and closed substitution

`G.closedn` (Peregrine's `G_closed`, `ESpecRel.v:170`): the target of a closed term is closed.
`G.csubst` (Peregrine's `G_subst`, `ESpecRel.v:232`, for one closed substitution): `G` is closed
under the substitution of related closed terms. With `closedn_substArgs` and `csubst_substArgs`
for the substitution of the arguments of ι.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2

namespace Middle.InstSpec

variable {lenv lenv' : GlobalDeclarations}

/-! ## `substArgs` -/

theorem closedn_substArgs : ∀ (as : List LBTerm) (b : LBTerm) (k : Nat),
    (∀ a ∈ as, closedn k a = true) → closedn (k + as.length) b = true →
      closedn k (substArgs as b) = true
  | [], _, _, _, h => by simpa [substArgs] using h
  | a :: as, b, k, ha, hb => by
    simp only [substArgs]
    apply closedn_substArgs as _ k (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    apply Middle.closedn_subst b as.length (k + as.length)
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hb
    · omega
    · simpa using ha a (List.mem_cons_self ..)

theorem csubst_substArgs {s : LBTerm} (hs : closedn 0 s = true) : ∀ (as : List LBTerm) (b : LBTerm)
    (k : Nat), csubst s k (substArgs as b) =
      substArgs (as.map (csubst s k)) (csubst s (k + as.length) b)
  | [], _, _ => by simp [substArgs]
  | a :: as, b, k => by
    simp only [substArgs, List.map_cons, List.length_map]
    rw [csubst_substArgs hs as _ k, Middle.csubst_subst hs a b as.length (k + as.length) (by omega)]
    simp only [Nat.add_sub_cancel, List.length_cons, Nat.add_assoc]

theorem map_drop_eq' (f : LBTerm → LBTerm) : ∀ (n : Nat) (l : List LBTerm),
    (l.drop n).map f = (l.map f).drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: l => by simpa using map_drop_eq' f n l

/-! ## The rewrites of generalised iota -/

theorem closedn_bindLets {k : Nat} : ∀ (args : List LBTerm) (n : Nat) (nas : List BinderName)
    (b : LBTerm), (∀ a ∈ args, closedn k a = true) → closedn (k + n + args.length) b = true →
      closedn (k + n) (bindLets n nas args b) = true
  | [], _, _, _, _, h => by simpa [bindLets] using h
  | a :: args, n, nas, b, ha, hb => by
    simp only [bindLets, EraseProof.closedn, Bool.and_eq_true]
    refine ⟨closedn_lbLift n a k 0 (ha a (List.mem_cons_self ..)) (Nat.zero_le _), ?_⟩
    have := closedn_bindLets args (n + 1) nas.tail b (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)
    simpa [Nat.add_assoc] using this

theorem closednB_liftBrs (m : Nat) : ∀ (brs : List (List BinderName × LBTerm)) (k : Nat),
    closednB k brs = true → closednB (k + m) (liftBrs m brs) = true
  | [], _, _ => rfl
  | (ns, b) :: bs, k, h => by
    simp only [closednB, Bool.and_eq_true, liftBrs, List.map_cons] at h ⊢
    refine ⟨?_, by simpa [liftBrs] using closednB_liftBrs m bs k h.2⟩
    have := closedn_lbLift m b (k + ns.length) ns.length h.1 (Nat.le_add_left _ _)
    simpa [Nat.add_assoc, Nat.add_comm m] using this

theorem closednB_pushCase (ip : InductiveId × Nat) (brs : List (List BinderName × LBTerm)) (k : Nat)
    (hb : closednB k brs = true) : ∀ (brs1 : List (List BinderName × LBTerm)),
    closednB k brs1 = true → closednB k (pushCase ip brs brs1) = true
  | [], _ => rfl
  | (ns, e) :: bs1, h => by
    simp only [closednB, Bool.and_eq_true, pushCase, EraseProof.closedn] at h ⊢
    exact ⟨⟨h.1, closednB_liftBrs ns.length brs k hb⟩, closednB_pushCase ip brs k hb bs1 h.2⟩

theorem closednB_pushProj (p : ProjectionInfo) (k : Nat) : ∀ (brs1 : List (List BinderName × LBTerm)),
    closednB k brs1 = true → closednB k (pushProj p brs1) = true
  | [], _ => rfl
  | (ns, e) :: bs1, h => by
    simp only [closednB, Bool.and_eq_true, pushProj, EraseProof.closedn] at h ⊢
    exact ⟨h.1, closednB_pushProj p k bs1 h.2⟩

theorem CRW.closedn {t u : LBTerm} (h : CRW t u) (k : Nat) (hc : closedn k t = true) :
    closedn k u = true := by
  cases h with
  | @iotaApp ip ind c args brs br hb hl =>
    simp only [EraseProof.closedn, Bool.and_eq_true] at hc
    have ha := (cl_mkApps.mp hc.1).2
    have h1 := closedn_bindLets (k := k) (args.drop ip.2) 0 br.1.reverse br.2
      (fun a hx => ha a (List.mem_of_mem_drop hx)) (by
        rw [List.length_drop, hl, Nat.add_sub_cancel_left]; simpa using cl_getB hc.2 hb)
    simpa using h1
  | caseLet =>
    simp only [EraseProof.closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨hc.1.1, hc.1.2, closednB_liftBrs 1 _ k hc.2⟩
  | caseCase =>
    simp only [EraseProof.closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨hc.1.1, closednB_pushCase _ _ k hc.2 _ hc.1.2⟩
  | @projApp p ind args hlt =>
    simp only [EraseProof.closedn] at hc
    have ha := (cl_mkApps.mp hc).2
    have h1 := closedn_bindLets (k := k) (args.drop p.paramCount) 0
      (fieldNames (args.drop p.paramCount).length)
      (.bvar ((args.drop p.paramCount).length - 1 - p.fieldIdx))
      (fun a hx => ha a (List.mem_of_mem_drop hx)) (by
        simp only [EraseProof.closedn, decide_eq_true_eq]; omega)
    simpa using h1
  | projLet =>
    simp only [EraseProof.closedn, Bool.and_eq_true] at hc ⊢
    exact hc
  | projCase =>
    simp only [EraseProof.closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨hc.1, closednB_pushProj _ k _ hc.2⟩

theorem csubst_bindLets {s : LBTerm} (hs : closedn 0 s = true) (k : Nat) : ∀ (args : List LBTerm)
    (n : Nat) (nas : List BinderName) (b : LBTerm),
    csubst s (k + n) (bindLets n nas args b) =
      bindLets n nas (args.map (csubst s k)) (csubst s (k + n + args.length) b)
  | [], _, _, _ => by simp [bindLets]
  | a :: args, n, nas, b => by
    simp only [bindLets, EraseProof.csubst, List.map_cons, List.length_cons]
    rw [EraseProof.TargetLift.csubst_lbLift hs n a k 0 (Nat.zero_le _)]
    have := csubst_bindLets hs k args (n + 1) nas.tail b
    rw [show k + n + 1 = k + (n + 1) by omega, this,
      show k + (n + 1) + args.length = k + n + (args.length + 1) by omega]

theorem csubstB_liftBrs {s : LBTerm} (hs : closedn 0 s = true) (m : Nat) :
    ∀ (brs : List (List BinderName × LBTerm)) (k : Nat),
    csubstB s (k + m) (liftBrs m brs) = liftBrs m (csubstB s k brs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [liftBrs, List.map_cons, csubstB] at *
    have := csubstB_liftBrs hs m bs k
    simp only [liftBrs] at this
    rw [this]
    congr 2
    have e := EraseProof.TargetLift.csubst_lbLift hs m b (k + ns.length) ns.length
      (Nat.le_add_left _ _)
    rw [← e]; congr 1; omega

theorem csubstB_pushCase {s : LBTerm} (hs : closedn 0 s = true) (ip : InductiveId × Nat)
    (brs : List (List BinderName × LBTerm)) (k : Nat) : ∀ (brs1 : List (List BinderName × LBTerm)),
    csubstB s k (pushCase ip brs brs1) = pushCase ip (csubstB s k brs) (csubstB s k brs1)
  | [] => rfl
  | (ns, e) :: bs1 => by
    simp only [pushCase, csubstB, EraseProof.csubst]
    rw [csubstB_pushCase hs ip brs k bs1, csubstB_liftBrs hs ns.length brs k]

theorem csubstB_pushProj (s : LBTerm) (p : ProjectionInfo) (k : Nat) :
    ∀ (brs1 : List (List BinderName × LBTerm)),
    csubstB s k (pushProj p brs1) = pushProj p (csubstB s k brs1)
  | [] => rfl
  | (ns, e) :: bs1 => by
    simp only [pushProj, csubstB, EraseProof.csubst]
    rw [csubstB_pushProj s p k bs1]

theorem CRW.csubst {s : LBTerm} (hs : EraseProof.closedn 0 s = true) {t u : LBTerm} (h : CRW t u)
    (k : Nat) :
    CRW (csubst s k t) (csubst s k u) := by
  cases h with
  | @iotaApp ip ind c args brs br hb hl =>
    have h1 := csubst_bindLets hs k (args.drop ip.2) 0 br.1.reverse br.2
    simp only [Nat.add_zero] at h1
    have hlen : (args.drop ip.2).length = br.1.length := by
      rw [List.length_drop, hl, Nat.add_sub_cancel_left]
    simp only [EraseProof.csubst]
    rw [Middle.PG.csubst_mkApps, h1, hlen, map_drop_eq',
      show EraseProof.csubst s k (LBTerm.construct ind c []) = .construct ind c [] from rfl]
    exact .iotaApp (Middle.csubstB_get hb) (by simpa using hl)
  | caseLet =>
    simp only [EraseProof.csubst]
    rw [show k + 1 = k + 1 from rfl, csubstB_liftBrs hs 1]
    exact .caseLet
  | caseCase =>
    simp only [EraseProof.csubst]
    rw [csubstB_pushCase hs]
    exact .caseCase
  | @projApp p ind args hlt =>
    have h1 := csubst_bindLets hs k (args.drop p.paramCount) 0
      (fieldNames (args.drop p.paramCount).length)
      (.bvar ((args.drop p.paramCount).length - 1 - p.fieldIdx))
    simp only [Nat.add_zero] at h1
    simp only [EraseProof.csubst]
    rw [Middle.PG.csubst_mkApps, h1, csubst_bvar_lt s (by omega),
      show EraseProof.csubst s k (LBTerm.construct ind 0 []) = .construct ind 0 [] from rfl]
    have := CRW.projApp (p := p) (ind := ind) (args := args.map (EraseProof.csubst s k))
      (by rw [← map_drop_eq', List.length_map]; exact hlt)
    rw [← map_drop_eq', List.length_map] at this
    exact this
  | projLet => simp only [EraseProof.csubst]; exact .projLet
  | projCase =>
    simp only [EraseProof.csubst]
    rw [csubstB_pushProj]
    exact .projCase

/-! ## Closedness -/

mutual
/-- Reference: `G_closed`. -/
theorem Gs.closedn : ∀ {t u : LBTerm}, Gs lenv lenv' t u → ∀ k, closedn k t = true →
    closedn k u = true
  | _, _, .box, _, _ => rfl
  | _, _, .bvar _, _, h => h
  | _, _, .fvar _, _, _ => rfl
  | _, _, .const _, _, _ => rfl
  | _, _, .lambda hb, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact G.closedn hb _ h
  | _, _, .letIn hv hb, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨G.closedn hv _ h.1, G.closedn hb _ h.2⟩
  | _, _, .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨G.closedn hf _ h.1, G.closedn ha _ h.2⟩
  | _, _, .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨G.closedn hd _ h.1, GB.closedn hbs _ h.2⟩
  | _, _, .proj hu, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact G.closedn hu _ h
  | _, _, .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢
    rw [← GD.length hds]; exact GD.closedn hds _ h
  | _, _, .construct has, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact GL.closedn has _ h
  | _, _, .prim _, _, _ => rfl
  | _, _, .unfold _ _ hu _, k, _ => closedn_mono _ 0 k hu (Nat.zero_le _)
  | _, _, .beta hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    have h1 := G.closedn hf _ h.1
    simp only [EraseProof.closedn] at h1
    exact Middle.closedn_subst _ 0 k h1 (Nat.zero_le _) (by simpa using G.closedn ha _ h.2)
  | _, _, .zeta hv hb, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    exact Middle.closedn_subst _ 0 k (G.closedn hb _ h.2) (Nat.zero_le _)
      (by simpa using G.closedn hv _ h.1)
  | _, _, .fixUnfold _ hcl hu ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_mono _ 0 k (cl_cunfoldFix hcl hu) (Nat.zero_le _), G.closedn ha _ h.2⟩
  | _, _, .iota (npar := npar) (cargs' := cargs') (br' := br') hd hbs hb hl, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    have h1 := cl_mkApps.mp (G.closedn hd _ h.1)
    apply closedn_substArgs
    · intro a ha; exact h1.2 a (List.mem_of_mem_drop ha)
    · rw [hl]; exact cl_getB (GB.closedn hbs _ h.2) hb
  | _, _, .projIota hd ha, k, h => by
    simp only [EraseProof.closedn] at h
    exact (cl_mkApps.mp (G.closedn hd _ h)).2 _ (List.mem_of_getElem? ha)
  | _, _, .crw hd hbs hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    exact hc.closedn k (by simp only [EraseProof.closedn, Bool.and_eq_true]
                           exact ⟨G.closedn hd _ h.1, GB.closedn hbs _ h.2⟩)
  | _, _, .crwP hd hc, k, h => by
    simp only [EraseProof.closedn] at h
    exact hc.closedn k (by simp only [EraseProof.closedn]; exact G.closedn hd _ h)
theorem G.closedn : ∀ {t u : LBTerm}, G lenv lenv' t u → ∀ k, closedn k t = true →
    closedn k u = true
  | _, _, .s h, k, hc => Gs.closedn h k hc
  | _, _, .fold .., _, _ => rfl
  | _, _, .val _ ha _ _ _, k, _ => closedn_mono _ 0 k ha (Nat.zero_le _)
theorem GL.closedn : ∀ {as as' : List LBTerm}, GL lenv lenv' as as' → ∀ k,
    closednL k as = true → closednL k as' = true
  | _, _, .nil, _, _ => rfl
  | _, _, .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢
    exact ⟨G.closedn ha _ h.1, GL.closedn has _ h.2⟩
theorem GB.closedn : ∀ {bs bs' : List (List BinderName × LBTerm)}, GB lenv lenv' bs bs' → ∀ k,
    closednB k bs = true → closednB k bs' = true
  | _, _, .nil, _, _ => rfl
  | _, _, .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨G.closedn hb _ h.1, GB.closedn hbs _ h.2⟩
theorem GD.closedn : ∀ {ds ds' : List (@FixDef LBTerm)}, GD lenv lenv' ds ds' → ∀ k,
    closednD k ds = true → closednD k ds' = true
  | _, _, .nil, _, _ => rfl
  | _, _, .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨G.closedn hb _ h.1, GD.closedn hds _ h.2⟩
end

/-! ## Closed substitution -/

theorem csubstL_eq_map (s : LBTerm) (k : Nat) : ∀ as : List LBTerm, csubstL s k as = as.map (csubst s k)
  | [] => rfl
  | a :: as => by simp [csubstL, csubstL_eq_map s k as]

theorem csubst_ctorApps (s : LBTerm) (k : Nat) (i : InductiveId) (c : Nat) (as : List LBTerm) :
    csubst s k (mkApps (.construct i c []) as) = mkApps (.construct i c []) (as.map (csubst s k)) := by
  rw [Middle.PG.csubst_mkApps]; rfl

theorem map_drop_eq (f : LBTerm → LBTerm) : ∀ (n : Nat) (l : List LBTerm),
    (l.drop n).map f = (l.map f).drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: l => by simpa using map_drop_eq f n l

mutual
/-- Reference: `G_subst` (one closed substitution). -/
theorem G.csubst {s s' : LBTerm} (hs : closedn 0 s = true) (hs' : closedn 0 s' = true)
    (hss : G lenv lenv' s s') : ∀ {t u : LBTerm}, G lenv lenv' t u → ∀ k,
      G lenv lenv' (EraseProof.csubst s k t) (EraseProof.csubst s' k u)
  | _, _, .s h, k => Gs.csubst hs hs' hss h k
  | _, _, .fold (t := t) hl hb hc h, k => by
    rw [csubst_closedn s t 0 k hc (Nat.zero_le _)]
    exact .fold hl hb hc h
  | _, _, .val (va := va) (a' := a') hc hc' ev ev' hv, k => by
    rw [csubst_closedn s va 0 k hc (Nat.zero_le _), csubst_closedn s' a' 0 k hc' (Nat.zero_le _)]
    exact .val hc hc' ev ev' hv
theorem Gs.csubst {s s' : LBTerm} (hs : closedn 0 s = true) (hs' : closedn 0 s' = true)
    (hss : G lenv lenv' s s') : ∀ {t u : LBTerm}, Gs lenv lenv' t u → ∀ k,
      G lenv lenv' (EraseProof.csubst s k t) (EraseProof.csubst s' k u)
  | _, _, .box, _ => .s .box
  | _, _, .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact hss
    · split
      · exact .s (.bvar _)
      · exact .s (.bvar _)
  | _, _, .fvar x, _ => .s (.fvar x)
  | _, _, .const kn, _ => .s (.const kn)
  | _, _, .lambda hb, k => .s (.lambda (G.csubst hs hs' hss hb (k + 1)))
  | _, _, .letIn hv hb, k => .s (.letIn (G.csubst hs hs' hss hv k) (G.csubst hs hs' hss hb (k + 1)))
  | _, _, .app hf ha, k => .s (.app (G.csubst hs hs' hss hf k) (G.csubst hs hs' hss ha k))
  | _, _, .case hd hbs, k => .s (.case (G.csubst hs hs' hss hd k) (GB.csubst hs hs' hss hbs k))
  | _, _, .proj hu, k => .s (.proj (G.csubst hs hs' hss hu k))
  | _, _, .fix hds, k => by
    simp only [EraseProof.csubst]
    rw [← GD.length hds]
    exact .s (.fix (GD.csubst hs hs' hss hds _))
  | _, _, .construct has, k => .s (.construct (GL.csubst hs hs' hss has k))
  | _, _, .prim p, _ => .s (.prim p)
  | _, _, .unfold (u := u) hl hb hu h, k => by
    simp only [EraseProof.csubst]
    rw [csubst_closedn s' u 0 k hu (Nat.zero_le _)]
    exact .s (.unfold hl hb hu h)
  | _, _, .beta (b' := b') (a' := a') hf ha, k => by
    simp only [EraseProof.csubst]
    rw [Middle.csubst_subst hs' a' b' 0 k (Nat.zero_le _), Nat.sub_zero]
    have h1 := G.csubst hs hs' hss hf k
    simp only [EraseProof.csubst] at h1
    exact .s (.beta h1 (G.csubst hs hs' hss ha k))
  | _, _, .zeta (v' := v') (b' := b') hv hb, k => by
    simp only [EraseProof.csubst]
    rw [Middle.csubst_subst hs' v' b' 0 k (Nat.zero_le _), Nat.sub_zero]
    exact .s (.zeta (G.csubst hs hs' hss hv k) (G.csubst hs hs' hss hb (k + 1)))
  | _, _, .fixUnfold (mfix' := mfix') (idx := idx) (fn' := fn') hf hcl hu ha, k => by
    simp only [EraseProof.csubst]
    rw [csubst_closedn s' fn' 0 k (cl_cunfoldFix hcl hu) (Nat.zero_le _)]
    have h1 := G.csubst hs hs' hss hf k
    rw [csubst_closedn s' (.fix mfix' idx) 0 k hcl (Nat.zero_le _)] at h1
    exact .s (.fixUnfold h1 hcl hu (G.csubst hs hs' hss ha k))
  | _, _, .iota (npar := npar) (cargs' := cargs') (br' := br') hd hbs hb hl, k => by
    simp only [EraseProof.csubst]
    rw [csubst_substArgs hs', hl, map_drop_eq]
    have h1 := G.csubst hs hs' hss hd k
    rw [csubst_ctorApps] at h1
    refine .s (.iota h1 (GB.csubst hs hs' hss hbs k) (Middle.csubstB_get hb) ?_)
    simpa using hl
  | _, _, .projIota (cargs' := cargs') (a' := a') hd ha, k => by
    simp only [EraseProof.csubst]
    have h1 := G.csubst hs hs' hss hd k
    rw [csubst_ctorApps] at h1
    exact .s (.projIota h1 (by simp [ha]))
  | _, _, .crw hd hbs hc, k => by
    have h1 := hc.csubst hs' k
    simp only [EraseProof.csubst] at h1 ⊢
    exact .s (.crw (G.csubst hs hs' hss hd k) (GB.csubst hs hs' hss hbs k) h1)
  | _, _, .crwP hd hc, k => by
    have h1 := hc.csubst hs' k
    simp only [EraseProof.csubst] at h1 ⊢
    exact .s (.crwP (G.csubst hs hs' hss hd k) h1)
theorem GL.csubst {s s' : LBTerm} (hs : closedn 0 s = true) (hs' : closedn 0 s' = true)
    (hss : G lenv lenv' s s') : ∀ {as as' : List LBTerm}, GL lenv lenv' as as' → ∀ k,
      GL lenv lenv' (csubstL s k as) (csubstL s' k as')
  | _, _, .nil, _ => .nil
  | _, _, .cons ha has, k => .cons (G.csubst hs hs' hss ha k) (GL.csubst hs hs' hss has k)
theorem GB.csubst {s s' : LBTerm} (hs : closedn 0 s = true) (hs' : closedn 0 s' = true)
    (hss : G lenv lenv' s s') : ∀ {bs bs' : List (List BinderName × LBTerm)}, GB lenv lenv' bs bs' →
      ∀ k, GB lenv lenv' (csubstB s k bs) (csubstB s' k bs')
  | _, _, .nil, _ => .nil
  | _, _, .cons hb hbs, k => .cons (G.csubst hs hs' hss hb _) (GB.csubst hs hs' hss hbs k)
theorem GD.csubst {s s' : LBTerm} (hs : closedn 0 s = true) (hs' : closedn 0 s' = true)
    (hss : G lenv lenv' s s') : ∀ {ds ds' : List (@FixDef LBTerm)}, GD lenv lenv' ds ds' → ∀ k,
      GD lenv lenv' (csubstD s k ds) (csubstD s' k ds')
  | _, _, .nil, _ => .nil
  | _, _, .cons hb hds, k => .cons (G.csubst hs hs' hss hb k) (GD.csubst hs hs' hss hds k)
end

/-- `G` is closed under `substl` of related closed terms. Reference: `G_substl`. -/
theorem G.substl : ∀ {us us' : List LBTerm}, GL lenv lenv' us us' →
    (∀ u ∈ us, EraseProof.closedn 0 u = true) → (∀ u ∈ us', EraseProof.closedn 0 u = true) →
    ∀ {t t' : LBTerm}, G lenv lenv' t t' → G lenv lenv' (EraseProof.substl us t) (EraseProof.substl us' t')
  | [], [], _, _, _, _, _, h => h
  | u :: us, u' :: us', .cons hu hus, hc, hc', t, t', h => by
    simp only [EraseProof.substl, List.foldl_cons]
    exact G.substl hus (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      (fun x hx => hc' x (List.mem_cons_of_mem _ hx))
      (G.csubst (hc u (List.mem_cons_self ..)) (hc' u' (List.mem_cons_self ..)) hu h 0)

end Middle.InstSpec
