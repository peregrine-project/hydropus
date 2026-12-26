import Middle.InstSpec.Redirect

/-!
# Scoping is preserved by the local reducer and by the specialised bodies

`constsIn L` (every constant declared in `L`) is preserved by lifting, both substitutions, the
substitution of the arguments of ι, `specBeta`, the local reducer, `specHead` and `specBody`
(Peregrine's `wf_spec_beta`, `wf_spec_aux`, `wf_spec_body`, for the constant part of
`wellformed`), and is monotone in the declarations.
-/

open Lean EraseProof

namespace Middle.InstSpec

variable {L : GlobalDeclarations}

mutual
theorem constsIn_lbLift (n : Nat) : ∀ (t : LBTerm) (k : Nat), constsIn L (lbLift n k t) = constsIn L t
  | .box, _ | .fvar _, _ | .const _, _ | .prim _, _ => rfl
  | .bvar i, k => by simp only [lbLift]; split <;> rfl
  | .lambda _ b, k => by simp only [lbLift, constsIn]; exact constsIn_lbLift n b _
  | .letIn _ b c, k => by simp only [lbLift, constsIn]; rw [constsIn_lbLift n b, constsIn_lbLift n c]
  | .app f a, k => by simp only [lbLift, constsIn]; rw [constsIn_lbLift n f, constsIn_lbLift n a]
  | .construct _ _ as, k => by simp only [lbLift, constsIn]; exact constsInL_lbLift n as k
  | .case _ d bs, k => by simp only [lbLift, constsIn]; rw [constsIn_lbLift n d, constsInB_lbLift n bs]
  | .proj _ d, k => by simp only [lbLift, constsIn]; exact constsIn_lbLift n d k
  | .fix ds _, k => by simp only [lbLift, constsIn]; exact constsInD_lbLift n ds _
theorem constsInL_lbLift (n : Nat) : ∀ (as : List LBTerm) (k : Nat),
    constsInL L (lbLiftL n k as) = constsInL L as
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, constsInL]; rw [constsIn_lbLift n a, constsInL_lbLift n as]
theorem constsInB_lbLift (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    constsInB L (lbLiftB n k bs) = constsInB L bs
  | [], _ => rfl
  | (_, b) :: bs, k => by simp only [lbLiftB, constsInB]; rw [constsIn_lbLift n b, constsInB_lbLift n bs]
theorem constsInD_lbLift (n : Nat) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    constsInD L (lbLiftD n k ds) = constsInD L ds
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, k => by simp only [lbLiftD, constsInD]; rw [constsIn_lbLift n b, constsInD_lbLift n ds]
end

mutual
theorem constsIn_subst {v : LBTerm} (hv : constsIn L v = true) : ∀ (t : LBTerm) (j : Nat),
    constsIn L t = true → constsIn L (Middle.subst v j t) = true
  | .box, _, h | .fvar _, _, h | .const _, _, h | .prim _, _, h => h
  | .bvar m, j, _ => by
    simp only [Middle.subst]
    split
    · rw [constsIn_lbLift]; exact hv
    · split <;> rfl
  | .lambda _ b, j, h => by simp only [Middle.subst, constsIn] at h ⊢; exact constsIn_subst hv b _ h
  | .letIn _ b c, j, h => by
    simp only [Middle.subst, constsIn, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_subst hv b _ h.1, constsIn_subst hv c _ h.2⟩
  | .app f a, j, h => by
    simp only [Middle.subst, constsIn, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_subst hv f _ h.1, constsIn_subst hv a _ h.2⟩
  | .construct _ _ as, j, h => by
    simp only [Middle.subst, constsIn] at h ⊢; exact constsInL_subst hv as j h
  | .case _ d bs, j, h => by
    simp only [Middle.subst, constsIn, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_subst hv d _ h.1, constsInB_subst hv bs j h.2⟩
  | .proj _ d, j, h => by simp only [Middle.subst, constsIn] at h ⊢; exact constsIn_subst hv d _ h
  | .fix ds _, j, h => by simp only [Middle.subst, constsIn] at h ⊢; exact constsInD_subst hv ds _ h
theorem constsInL_subst {v : LBTerm} (hv : constsIn L v = true) : ∀ (as : List LBTerm) (j : Nat),
    constsInL L as = true → constsInL L (Middle.substL v j as) = true
  | [], _, _ => rfl
  | a :: as, j, h => by
    simp only [Middle.substL, constsInL, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_subst hv a j h.1, constsInL_subst hv as j h.2⟩
theorem constsInB_subst {v : LBTerm} (hv : constsIn L v = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (j : Nat),
    constsInB L bs = true → constsInB L (Middle.substB v j bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, j, h => by
    simp only [Middle.substB, constsInB, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_subst hv b _ h.1, constsInB_subst hv bs j h.2⟩
theorem constsInD_subst {v : LBTerm} (hv : constsIn L v = true) :
    ∀ (ds : List (@FixDef LBTerm)) (j : Nat),
    constsInD L ds = true → constsInD L (Middle.substD v j ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, j, h => by
    simp only [Middle.substD, constsInD, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_subst hv b j h.1, constsInD_subst hv ds j h.2⟩
end

mutual
theorem constsIn_csubst {v : LBTerm} (hv : constsIn L v = true) : ∀ (t : LBTerm) (j : Nat),
    constsIn L t = true → constsIn L (EraseProof.csubst v j t) = true
  | .box, _, h | .fvar _, _, h | .const _, _, h | .prim _, _, h => h
  | .bvar m, j, _ => by
    simp only [EraseProof.csubst]
    split
    · exact hv
    · split <;> rfl
  | .lambda _ b, j, h => by simp only [EraseProof.csubst, constsIn] at h ⊢; exact constsIn_csubst hv b _ h
  | .letIn _ b c, j, h => by
    simp only [EraseProof.csubst, constsIn, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_csubst hv b _ h.1, constsIn_csubst hv c _ h.2⟩
  | .app f a, j, h => by
    simp only [EraseProof.csubst, constsIn, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_csubst hv f _ h.1, constsIn_csubst hv a _ h.2⟩
  | .construct _ _ as, j, h => by
    simp only [EraseProof.csubst, constsIn] at h ⊢; exact constsInL_csubst hv as j h
  | .case _ d bs, j, h => by
    simp only [EraseProof.csubst, constsIn, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_csubst hv d _ h.1, constsInB_csubst hv bs j h.2⟩
  | .proj _ d, j, h => by simp only [EraseProof.csubst, constsIn] at h ⊢; exact constsIn_csubst hv d _ h
  | .fix ds _, j, h => by
    simp only [EraseProof.csubst, constsIn] at h ⊢; exact constsInD_csubst hv ds _ h
theorem constsInL_csubst {v : LBTerm} (hv : constsIn L v = true) : ∀ (as : List LBTerm) (j : Nat),
    constsInL L as = true → constsInL L (csubstL v j as) = true
  | [], _, _ => rfl
  | a :: as, j, h => by
    simp only [csubstL, constsInL, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_csubst hv a j h.1, constsInL_csubst hv as j h.2⟩
theorem constsInB_csubst {v : LBTerm} (hv : constsIn L v = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (j : Nat),
    constsInB L bs = true → constsInB L (csubstB v j bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, j, h => by
    simp only [csubstB, constsInB, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_csubst hv b _ h.1, constsInB_csubst hv bs j h.2⟩
theorem constsInD_csubst {v : LBTerm} (hv : constsIn L v = true) :
    ∀ (ds : List (@FixDef LBTerm)) (j : Nat),
    constsInD L ds = true → constsInD L (csubstD v j ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, j, h => by
    simp only [csubstD, constsInD, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_csubst hv b j h.1, constsInD_csubst hv ds j h.2⟩
end

theorem constsIn_substl : ∀ (us : List LBTerm) (t : LBTerm), (∀ u ∈ us, constsIn L u = true) →
    constsIn L t = true → constsIn L (substl us t) = true
  | [], _, _, h => h
  | u :: us, t, hu, h => by
    simp only [substl, List.foldl_cons]
    exact constsIn_substl us _ (fun x hx => hu x (List.mem_cons_of_mem _ hx))
      (constsIn_csubst (hu u (List.mem_cons_self ..)) t 0 h)

theorem constsIn_substArgs : ∀ (as : List LBTerm) (b : LBTerm), (∀ a ∈ as, constsIn L a = true) →
    constsIn L b = true → constsIn L (substArgs as b) = true
  | [], _, _, h => h
  | a :: as, b, ha, hb => by
    simp only [substArgs]
    exact constsIn_substArgs as _ (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (constsIn_subst (ha a (List.mem_cons_self ..)) b _ hb)

theorem constsIn_mkApps' {f : LBTerm} {as : List LBTerm} (hf : constsIn L f = true)
    (ha : ∀ a ∈ as, constsIn L a = true) : constsIn L (mkApps f as) = true :=
  constsIn_mkApps.mpr ⟨hf, ha⟩

theorem constsIn_specBeta (L' : GlobalDeclarations) : ∀ (b : LBTerm) (args : List LBTerm),
    constsIn L b = true →
    (∀ a ∈ args, constsIn L a = true) → constsIn L (specBeta L' b args) = true
  | b, [], h, _ => by simpa [specBeta] using h
  | .lambda na b, a :: args, h, ha => by
    simp only [specBeta]
    split
    · exact constsIn_specBeta L' _ args (constsIn_subst (ha a (List.mem_cons_self ..)) b 0
        (by simpa [constsIn] using h)) (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    · exact constsIn_mkApps' h ha
  | .box, a :: args, h, ha | .bvar _, a :: args, h, ha | .fvar _, a :: args, h, ha
  | .letIn .., a :: args, h, ha | .app .., a :: args, h, ha | .const _, a :: args, h, ha
  | .construct .., a :: args, h, ha | .case .., a :: args, h, ha | .proj .., a :: args, h, ha
  | .fix .., a :: args, h, ha | .prim _, a :: args, h, ha => by
    simp only [specBeta]; exact constsIn_mkApps' h ha

theorem constsIn_specBetaN (L' : GlobalDeclarations) : ∀ (n : Nat) (b : LBTerm) (args : List LBTerm),
    constsIn L b = true →
    (∀ a ∈ args, constsIn L a = true) → constsIn L (specBetaN L' n b args) = true
  | n, b, [], h, _ => by cases n <;> simpa [specBetaN] using h
  | 0, b, a :: args, h, ha => by simp only [specBetaN]; exact constsIn_mkApps' h ha
  | n + 1, .lambda na b, a :: args, h, ha => by
    simp only [specBetaN]
    split
    · exact constsIn_specBetaN L' n _ args (constsIn_subst (ha a (List.mem_cons_self ..)) b 0
        (by simpa [constsIn] using h)) (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    · exact constsIn_mkApps' h ha
  | _ + 1, .box, a :: args, h, ha | _ + 1, .bvar _, a :: args, h, ha
  | _ + 1, .fvar _, a :: args, h, ha | _ + 1, .letIn .., a :: args, h, ha
  | _ + 1, .app .., a :: args, h, ha | _ + 1, .const _, a :: args, h, ha
  | _ + 1, .construct .., a :: args, h, ha | _ + 1, .case .., a :: args, h, ha
  | _ + 1, .proj .., a :: args, h, ha | _ + 1, .fix .., a :: args, h, ha
  | _ + 1, .prim _, a :: args, h, ha => by
    simp only [specBetaN]; exact constsIn_mkApps' h ha

theorem constsIn_ctorSpine {t : LBTerm} {i : InductiveId} {c : Nat} {as : List LBTerm}
    (hs : ctorSpine t = some (i, c, as)) (h : constsIn L t = true) : ∀ a ∈ as, constsIn L a = true := by
  rw [ctorSpine_sound hs] at h
  exact (constsIn_mkApps.mp h).2

theorem constsIn_iotaStep {ind : InductiveId} {npar : Nat} {d : LBTerm}
    {brs : List (List BinderName × LBTerm)} (hd : constsIn L d = true) (hb : constsInB L brs = true)
    (L' : GlobalDeclarations) : constsIn L (iotaStep L' ind npar d brs) = true := by
  have hcase : constsIn L (.case (ind, npar) d brs) = true := by simp [constsIn, hd, hb]
  unfold iotaStep
  split
  · rename_i i c cargs hs
    split
    · rename_i br hbr
      split
      · apply constsIn_substArgs
        · intro a ha; exact constsIn_ctorSpine hs hd a (List.mem_of_mem_drop ha)
        · have : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat) (br : List BinderName × LBTerm),
              constsInB L bs = true → bs[k]? = some br → constsIn L br.2 = true := by
            intro bs
            induction bs with
            | nil => intro k br _ h; simp at h
            | cons x xs ih =>
              intro k br hx h
              obtain ⟨ns, e⟩ := x
              simp only [constsInB, Bool.and_eq_true] at hx
              cases k with
              | zero => simp at h; subst h; exact hx.1
              | succ k => simp at h; exact ih k br hx.2 h
          exact this brs c br hb hbr
      · exact hcase
    · exact hcase
  · exact hcase

theorem constsIn_projStep (L' : GlobalDeclarations) {p : ProjectionInfo} {d : LBTerm}
    (hd : constsIn L d = true) : constsIn L (projStep L' p d) = true := by
  unfold projStep
  split
  · rename_i i cargs hs
    split
    · rename_i a ha
      split
      · exact constsIn_ctorSpine hs hd a (List.mem_of_getElem? ha)
      · simpa [constsIn] using hd
    · simpa [constsIn] using hd
  · simpa [constsIn] using hd

theorem constsIn_zetaStep (L' : GlobalDeclarations) {na : BinderName} {v b : LBTerm}
    (hv : constsIn L v = true) (hb : constsIn L b = true) :
    constsIn L (zetaStep L' na v b) = true := by
  unfold zetaStep
  split
  · exact constsIn_subst hv b 0 hb
  · simp [constsIn, hv, hb]

mutual
/-- Reference: `wf_spec_aux` (constants). -/
theorem constsIn_specAux (L' : GlobalDeclarations) : ∀ (t : LBTerm) (args : List LBTerm),
    constsIn L t = true → (∀ a ∈ args, constsIn L a = true) → constsIn L (specAux L' args t) = true
  | .app hd arg, args, h, ha => by
    simp only [constsIn, Bool.and_eq_true] at h
    simp only [specAux]
    refine constsIn_specAux L' hd _ h.1 ?_
    intro a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact constsIn_specAux L' arg [] h.2 (by simp)
    · exact ha a hm
  | .lambda na body, args, h, ha => by
    simp only [constsIn] at h
    simp only [specAux]
    exact constsIn_specBetaN L' _ _ args
      (by simpa [constsIn] using constsIn_specAux L' body [] h (by simp)) ha
  | .case (ind, npar) disc brs, args, h, ha => by
    simp only [constsIn, Bool.and_eq_true] at h
    simp only [specAux]
    exact constsIn_mkApps' (constsIn_iotaStep (constsIn_specAux L' disc [] h.1 (by simp))
      (constsInB_specAux L' brs h.2) L') ha
  | .proj p disc, args, h, ha => by
    simp only [constsIn] at h
    simp only [specAux]
    exact constsIn_mkApps' (constsIn_projStep L' (constsIn_specAux L' disc [] h (by simp))) ha
  | .letIn na v b, args, h, ha => by
    simp only [constsIn, Bool.and_eq_true] at h
    simp only [specAux]
    exact constsIn_mkApps' (constsIn_zetaStep L' (constsIn_specAux L' v [] h.1 (by simp))
      (constsIn_specAux L' b [] h.2 (by simp))) ha
  | .construct i c as, args, h, ha => by
    simp only [constsIn] at h
    simp only [specAux]
    exact constsIn_mkApps' (by simpa [constsIn] using constsInL_specAux L' as h) ha
  | .fix ds i, args, h, ha => by
    simp only [constsIn] at h
    simp only [specAux]
    exact constsIn_mkApps' (by simpa [constsIn] using constsInD_specAux L' ds h) ha
  | .box, args, h, ha | .bvar _, args, h, ha | .fvar _, args, h, ha | .const _, args, h, ha
  | .prim _, args, h, ha => by simp only [specAux]; exact constsIn_mkApps' h ha
theorem constsInL_specAux (L' : GlobalDeclarations) : ∀ as : List LBTerm,
    constsInL L as = true → constsInL L (specAuxL L' as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [constsInL, specAuxL, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_specAux L' a [] h.1 (by simp), constsInL_specAux L' as h.2⟩
theorem constsInB_specAux (L' : GlobalDeclarations) : ∀ bs : List (List BinderName × LBTerm),
    constsInB L bs = true → constsInB L (specAuxB L' bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [constsInB, specAuxB, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_specAux L' b [] h.1 (by simp), constsInB_specAux L' bs h.2⟩
theorem constsInD_specAux (L' : GlobalDeclarations) : ∀ ds : List (@FixDef LBTerm),
    constsInD L ds = true → constsInD L (specAuxD L' ds) = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [constsInD, specAuxD, Bool.and_eq_true] at h ⊢
    exact ⟨constsIn_specAux L' b [] h.1 (by simp), constsInD_specAux L' ds h.2⟩
end

theorem constsIn_specHead {b : LBTerm} (h : constsIn L b = true) : constsIn L (specHead b) = true := by
  unfold specHead
  split
  · rename_i mfix idx
    split
    · rename_i f hf
      simp only [cunfoldFix, Option.map_eq_some_iff] at hf
      obtain ⟨d, hdi, he⟩ := hf
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      apply constsIn_substl
      · intro u hu
        simp only [fixSubst, List.mem_map] at hu
        obtain ⟨i, -, rfl⟩ := hu
        simpa [constsIn] using h
      · simp only [constsIn] at h
        have : ∀ (ds : List (@FixDef LBTerm)) (k : Nat) (d : @FixDef LBTerm),
            constsInD L ds = true → ds[k]? = some d → constsIn L d.body = true := by
          intro ds
          induction ds with
          | nil => intro k d _ h; simp at h
          | cons x xs ih =>
            intro k d hx h
            obtain ⟨nm, bd, r⟩ := x
            simp only [constsInD, Bool.and_eq_true] at hx
            cases k with
            | zero => simp at h; subst h; exact hx.1
            | succ k => simp at h; exact ih k d hx.2 h
        exact this mfix idx d h hdi
    · exact h
  · exact h

/-- Reference: `wf_spec_body` (constants). -/
theorem constsIn_specBody (L' : GlobalDeclarations) {b : LBTerm} {ds : List LBTerm}
    (hb : constsIn L b = true) (hd : ∀ a ∈ ds, constsIn L a = true) :
    constsIn L (specBody L' b ds) = true := by
  rw [specBody_head]
  exact constsIn_specAux L' _ [] (constsIn_specBeta L' _ ds (constsIn_specHead hb) hd) (by simp)

/-! ## Monotonicity -/

mutual
theorem constsIn_mono {L₁ L₂ : GlobalDeclarations}
    (hm : ∀ c, declared L₁ c = true → declared L₂ c = true) :
    ∀ t : LBTerm, constsIn L₁ t = true → constsIn L₂ t = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h => h
  | .const c, h => by simp only [constsIn] at h ⊢; exact hm c h
  | .lambda _ b, h => by simp only [constsIn] at h ⊢; exact constsIn_mono hm b h
  | .letIn _ v b, h => by
    simp only [constsIn, Bool.and_eq_true] at h ⊢; exact ⟨constsIn_mono hm v h.1, constsIn_mono hm b h.2⟩
  | .app f a, h => by
    simp only [constsIn, Bool.and_eq_true] at h ⊢; exact ⟨constsIn_mono hm f h.1, constsIn_mono hm a h.2⟩
  | .construct _ _ as, h => by simp only [constsIn] at h ⊢; exact constsInL_mono hm as h
  | .case _ d bs, h => by
    simp only [constsIn, Bool.and_eq_true] at h ⊢; exact ⟨constsIn_mono hm d h.1, constsInB_mono hm bs h.2⟩
  | .proj _ d, h => by simp only [constsIn] at h ⊢; exact constsIn_mono hm d h
  | .fix ds _, h => by simp only [constsIn] at h ⊢; exact constsInD_mono hm ds h
theorem constsInL_mono {L₁ L₂ : GlobalDeclarations}
    (hm : ∀ c, declared L₁ c = true → declared L₂ c = true) :
    ∀ as : List LBTerm, constsInL L₁ as = true → constsInL L₂ as = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [constsInL, Bool.and_eq_true] at h ⊢; exact ⟨constsIn_mono hm a h.1, constsInL_mono hm as h.2⟩
theorem constsInB_mono {L₁ L₂ : GlobalDeclarations}
    (hm : ∀ c, declared L₁ c = true → declared L₂ c = true) :
    ∀ bs : List (List BinderName × LBTerm), constsInB L₁ bs = true → constsInB L₂ bs = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [constsInB, Bool.and_eq_true] at h ⊢; exact ⟨constsIn_mono hm b h.1, constsInB_mono hm bs h.2⟩
theorem constsInD_mono {L₁ L₂ : GlobalDeclarations}
    (hm : ∀ c, declared L₁ c = true → declared L₂ c = true) :
    ∀ ds : List (@FixDef LBTerm), constsInD L₁ ds = true → constsInD L₂ ds = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [constsInD, Bool.and_eq_true] at h ⊢; exact ⟨constsIn_mono hm b h.1, constsInD_mono hm ds h.2⟩
end

end Middle.InstSpec
