import Middle.Shrink.Red.Fun
import Middle.Shrink.Red.Sim

/-!
# The local reducer preserves the values and does not grow the program

* `red_rr`: the reducer is related by `RR` to its input;
* `redProg_stageV`, `redIter_stageV`: a pass, and at most `n` passes, preserve the strict evaluation to an argument
  value, in particular to a number;
* `size_red`, `redProg_size`, `redIter_size`: they do not grow the program.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS)

namespace Middle.Red

open Middle (IsSynVal BodiesClosed size sizeL sizeB sizeD mkApps_snoc')
open Middle.InstSpec (specVal specValSpine lamCount ctorSpine ctorSpine_sound substArgs zetaOK)
open Middle.LBoxNat

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-! ## A `specVal` is an `SVal` -/

theorem ctorArgs_snoc {f a : LBTerm} (h : ∃ i c xs, f = mkApps (.construct i c .nil) xs ∧ ∀ x ∈ xs, SVal R lenv' x)
    (ha : SVal R lenv' a) :
    ∃ i c xs, .app f a = mkApps (.construct i c .nil) xs ∧ ∀ x ∈ xs, SVal R lenv' x := by
  obtain ⟨i, c, xs, rfl, hx⟩ := h
  refine ⟨i, c, xs ++ (a :: .nil), (mkApps_snoc' _ _ _).symm, fun x hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact hx x hm
  · simp only [List.mem_singleton] at hm; subst hm; exact ha

mutual
theorem specVal_sval (hA : AxSame lenv lenv') : ∀ t : LBTerm, specVal lenv t = true → SVal R lenv' t
  | .box, _ | .lambda .., _ | .fix .., _ | .prim _, _ | .construct _ _ .nil, _ => .v (.inl rfl)
  | .bvar i, _ => .v (.inr (.inl ⟨i, rfl⟩))
  | .const kn, h => by
    simp only [specVal] at h
    split at h
    · rename_i hl
      exact .v (.inr (.inr ⟨rfl, Middle.Div.fixedS_axConst (hA.none hl)⟩))
    · cases h
  | .app f a, h => by
    simp only [specVal, Bool.and_eq_true] at h
    obtain ⟨i, c, xs, e, hx⟩ := ctorArgs_snoc (specValSpine_sval hA f h.1) (specVal_sval hA a h.2)
    rw [e]; exact .ctor hx
  | .fvar _, h | .letIn .., h | .construct _ _ (_ :: _), h | .case .., h | .proj .., h => by
    simp [specVal] at h
theorem specValSpine_sval (hA : AxSame lenv lenv') : ∀ t : LBTerm, specValSpine lenv t = true →
    ∃ i c xs, t = mkApps (.construct i c .nil) xs ∧ ∀ x ∈ xs, SVal R lenv' x
  | .construct i c .nil, _ => ⟨i, c, .nil, rfl, by simp⟩
  | .app f a, h => by
    simp only [specValSpine, Bool.and_eq_true] at h
    exact ctorArgs_snoc (specValSpine_sval hA f h.1) (specVal_sval hA a h.2)
  | .box, h | .lambda .., h | .fix .., h | .prim _, h | .bvar _, h | .const _, h | .fvar _, h | .letIn .., h
  | .construct _ _ (_ :: _), h | .case .., h | .proj .., h => by simp [specValSpine] at h
end

/-! ## The function is related to its input -/

theorem betaR_rr (hA : AxSame lenv lenv') : ∀ (n : Nat) {f f' : LBTerm} {as as' : List LBTerm},
    RR R lenv lenv' f f' → RRL R lenv lenv' as as' →
      RR R lenv lenv' (mkApps f as) (betaR lenv n f' as')
  | 0, _, _, _, _, hf, .nil => by simpa only [betaR, mkApps] using hf
  | _ + 1, _, _, _, _, hf, .nil => by simpa only [betaR, mkApps] using hf
  | 0, _, _, _, _, hf, .cons ha h => by simpa only [betaR] using RR.mkApps (.cons ha h) hf
  | n + 1, _, f', _, _, hf, .cons ha h => by
    cases f' with
    | lambda na b =>
      simp only [betaR]
      split
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        rw [mkApps]
        exact betaR_rr hA n (.betaSubst hf ha (specVal_sval hA _ hc.1)) h
      · exact RR.mkApps (.cons ha h) hf
    | _ => simpa only [betaR] using RR.mkApps (.cons ha h) hf

theorem iotaR_rr (hA : AxSame lenv lenv') {ip : InductiveId × Nat} {d d' : LBTerm}
    {bs bs' : List (List BinderName × LBTerm)} (hd : RR R lenv lenv' d d') (hb : RRB R lenv lenv' bs bs') :
    RR R lenv lenv' (.case ip d bs) (iotaR lenv ip d' bs') := by
  unfold iotaR
  split
  · rename_i hs
    split
    · rename_i br hbr
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
        exact .iota (ctorSpine_sound hs ▸ hd) (fun x hx => specVal_sval hA x (hc.1.2 x hx)) hb hbr hc.1.1
      · exact .case hd hb
    · exact .case hd hb
  · exact .case hd hb

theorem projR_rr (hA : AxSame lenv lenv') {p : ProjectionInfo} {d d' : LBTerm} (hd : RR R lenv lenv' d d') :
    RR R lenv lenv' (.proj p d) (projR lenv p d') := by
  unfold projR
  split
  · rename_i hs
    split
    · rename_i a ha
      split
      · rename_i hc
        exact .projIota (ctorSpine_sound hs ▸ hd)
          (fun x hx => specVal_sval hA x (List.all_eq_true.mp hc x hx)) ha
      · exact .proj hd
    · exact .proj hd
  · exact .proj hd

theorem zetaR_rr (hA : AxSame lenv lenv') {na : BinderName} {v v' b b' : LBTerm} (hv : RR R lenv lenv' v v')
    (hb : RR R lenv lenv' b b') : RR R lenv lenv' (.letIn na v b) (zetaR lenv na v' b') := by
  unfold zetaR
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact .letSubst (specVal_sval hA _ hc.1.2) hv hb
  · exact .letIn hv hb

mutual
/-- **The reducer is related to its input.** -/
theorem red_rr (hA : AxSame lenv lenv') : ∀ (t : LBTerm) {as as' : List LBTerm}, noLimbs t = true →
    RRL R lenv lenv' as as' → RR R lenv lenv' (mkApps t as) (red lenv as' t)
  | .box, _, _, _, hs => by simp only [red]; exact RR.mkApps hs .box
  | .bvar n, _, _, _, hs => by simp only [red]; exact RR.mkApps hs (.bvar n)
  | .fvar x, _, _, _, hs => by simp only [red]; exact RR.mkApps hs (.fvar x)
  | .const kn, _, _, _, hs => by simp only [red]; exact RR.mkApps hs (.const kn)
  | .prim p, _, _, _, hs => by simp only [red]; exact RR.mkApps hs (.prim p)
  | .lambda _ b, _, _, h, hs => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp only [red]
    exact betaR_rr hA _ (.lambda (red_rr hA b h.2 .nil) h.1) hs
  | .letIn _ b c, _, _, h, hs => by
    simp only [noLimbs, Bool.and_eq_true] at h
    simp only [red]
    exact RR.mkApps hs (zetaR_rr hA (red_rr hA b h.1 .nil) (red_rr hA c h.2 .nil))
  | .app f a, as, _, h, hs => by
    simp only [noLimbs, Bool.and_eq_true] at h
    simp only [red]
    exact red_rr hA f (as := a :: as) h.1 (.cons (red_rr hA a h.2 .nil) hs)
  | .construct _ _ as, _, _, h, hs => by
    simp only [red]
    exact RR.mkApps hs (.construct (redL_rr hA as (by simpa [noLimbs] using h)))
  | .case _ d bs, _, _, h, hs => by
    simp only [noLimbs, Bool.and_eq_true] at h
    simp only [red]
    exact RR.mkApps hs (iotaR_rr hA (red_rr hA d h.1 .nil) (redB_rr hA bs h.2))
  | .proj _ d, _, _, h, hs => by
    simp only [red]
    exact RR.mkApps hs (projR_rr hA (red_rr hA d (by simpa [noLimbs] using h) .nil))
  | .fix ds _, _, _, h, hs => by
    simp only [red]
    exact RR.mkApps hs (.fix (redD_rr hA ds (by simpa [noLimbs] using h)))
theorem redL_rr (hA : AxSame lenv lenv') : ∀ as : List LBTerm, noLimbsL as = true →
    RRL R lenv lenv' as (redL lenv as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (red_rr hA a h.1 .nil) (redL_rr hA as h.2)
theorem redB_rr (hA : AxSame lenv lenv') : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    RRB R lenv lenv' bs (redB lenv bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (red_rr hA b h.1 .nil) (redB_rr hA bs h.2)
theorem redD_rr (hA : AxSame lenv lenv') : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    RRD R lenv lenv' ds (redD lenv ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (red_rr hA b h.1 .nil) (redD_rr hA ds h.2)
end

/-! ## The environment of a pass -/

theorem redDecl_fst (d : Kername × GlobalDecl) : (redDecl lenv d).1 = d.1 := by
  obtain ⟨kn, d⟩ := d
  cases d with
  | inductiveDecl _ => rfl
  | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

theorem find?_redEnv (kn : Kername) :
    (lenv.map (redDecl lenv)).find? (·.1 == kn) = (lenv.find? (·.1 == kn)).map (redDecl lenv) := by
  rw [List.find?_map]
  have e : ((fun x : Kername × GlobalDecl => x.1 == kn) ∘ redDecl lenv) = (fun x => x.1 == kn) := by
    funext d
    simp only [Function.comp_apply, redDecl_fst]
  rw [e]

theorem lookupConst_redEnv (c : Kername) :
    lookupConst (lenv.map (redDecl lenv)) c =
      (lookupConst lenv c).map fun cb => ⟨cb.cst_body.map (red lenv .nil)⟩ := by
  unfold lookupConst
  rw [find?_redEnv]
  cases lenv.find? (·.1 == c) with
  | none => rfl
  | some d =>
    obtain ⟨kn, d⟩ := d
    cases d with
    | inductiveDecl _ => rfl
    | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

theorem lookupInd_redEnv (i : InductiveId) :
    lookupInd (lenv.map (redDecl lenv)) i = lookupInd lenv i := by
  unfold lookupInd
  rw [find?_redEnv]
  cases h : lenv.find? (·.1 == i.mutualBlockName) with
  | none => rfl
  | some d =>
    obtain ⟨k, d⟩ := d
    cases d with
    | inductiveDecl mib => rfl
    | constantDecl cb => obtain ⟨body⟩ := cb; cases body <;> rfl

theorem redEnv_axSame : AxSame lenv (lenv.map (redDecl lenv)) := by
  intro c
  rw [lookupConst_redEnv]
  cases lookupConst lenv c with
  | none => rfl
  | some cb => obtain ⟨b⟩ := cb; cases b <;> rfl

theorem redEnv_rr (hL : EnvNoLimbs lenv) : EnvRR R lenv (lenv.map (redDecl lenv)) where
  const c cb b hl hb := by
    refine ⟨⟨cb.cst_body.map (red lenv .nil)⟩, red lenv .nil b, ?_, by rw [hb]; rfl,
      red_rr redEnv_axSame b (hL _ _ _ hl hb) .nil⟩
    rw [lookupConst_redEnv, hl]; rfl
  ind := lookupInd_redEnv
  ax := redEnv_axSame

/-! ## Values -/

/-- **A pass preserves the strict evaluation to an argument value**, for a closed program without the binder
`limbs` (`inv0`, a check). -/
theorem redProg_stageV [RealizerWF R] {I : InductiveId → Bool} {p : GlobalDeclarations × LBTerm}
    (h : inv0 p = true) : StageV R I redProg p := by
  intro w hw hv
  have h1 := inv0_spec h
  simp only [Middle.shrinkCheck, noLimbsProg, Bool.and_eq_true] at h1
  obtain ⟨v', ev, sv, -⟩ := rr_eval (inv0_bodiesClosed h) (redEnv_rr (inv0_envNoLimbs h)) hv h1.1.1
    (red_rr redEnv_axSame p.2 h1.2.1 .nil)
  rw [rarg_rr_eq hw sv] at ev
  exact ev

/-- **At most `n` passes preserve it.** -/
theorem redIter_stageV [RealizerWF R] {I : InductiveId → Bool} : ∀ (n : Nat) {p : GlobalDeclarations × LBTerm},
    inv0 p = true → StageV R I (redIter n) p
  | 0, _, _ => fun _ _ hv => hv
  | n + 1, p, h => fun w hw hv => by
    simp only [redIter]
    split
    · rename_i h'
      exact redIter_stageV n h' w hw (redProg_stageV h w hw hv)
    · exact hv

/-! ## Size -/

/-- The nodes that the arguments add to a spine. -/
def argSize (as : List LBTerm) : Nat := (as.map (size · + 1)).sum

theorem size_mkApps : ∀ (as : List LBTerm) (f : LBTerm), size (mkApps f as) = size f + argSize as
  | [], _ => rfl
  | a :: as, f => by
    simp only [mkApps, size_mkApps as, size, argSize, List.map_cons, List.sum_cons]; omega

theorem betaR_size : ∀ (n : Nat) (f : LBTerm) (as : List LBTerm),
    size (betaR lenv n f as) ≤ size f + argSize as
  | 0, _, [] => by simp [betaR, argSize]
  | _ + 1, _, [] => by simp [betaR, argSize]
  | 0, f, a :: as => by simp only [betaR, size_mkApps]; omega
  | n + 1, f, a :: as => by
    cases f with
    | lambda na b =>
      simp only [betaR]
      split
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have h1 := of_decide_eq_true hc.2
        have := betaR_size n (Middle.subst a 0 b) as
        simp only [argSize, List.map_cons, List.sum_cons, size] at this h1 ⊢
        omega
      · simp only [size_mkApps]; exact Nat.le_refl _
    | _ => simp only [betaR, size_mkApps]; exact Nat.le_refl _

theorem iotaR_size (ip : InductiveId × Nat) (d : LBTerm) (bs : List (List BinderName × LBTerm)) :
    size (iotaR lenv ip d bs) ≤ size (.case ip d bs) := by
  unfold iotaR
  split
  · split
    · split
      · rename_i hc
        simp only [Bool.and_eq_true, small, decide_eq_true_eq] at hc
        exact hc.2
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem argSize_mem : ∀ {as : List LBTerm} {a : LBTerm}, a ∈ as → size a ≤ argSize as
  | b :: bs, a, h => by
    simp only [argSize, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := argSize_mem h
      simp only [argSize] at this
      omega

theorem projR_size (p : ProjectionInfo) (d : LBTerm) : size (projR lenv p d) ≤ size (.proj p d) := by
  unfold projR
  split
  · rename_i hs
    split
    · rename_i a ha
      split
      · have := argSize_mem (List.mem_of_getElem? ha)
        rw [ctorSpine_sound hs]
        simp only [size, size_mkApps]
        omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem zetaR_size (na : BinderName) (v b : LBTerm) : size (zetaR lenv na v b) ≤ size (.letIn na v b) := by
  unfold zetaR
  split
  · rename_i hc
    simp only [Bool.and_eq_true, small, decide_eq_true_eq] at hc
    exact hc.2
  · exact Nat.le_refl _

mutual
/-- **A pass does not grow a term.** -/
theorem size_red : ∀ (t : LBTerm) (as : List LBTerm), size (red lenv as t) ≤ size t + argSize as
  | .box, as | .bvar _, as | .fvar _, as | .const _, as | .prim _, as => by simp only [red, size_mkApps]; omega
  | .lambda na b, as => by
    have h1 := size_red b .nil
    have h2 := betaR_size (lenv := lenv) (lamCount b + 1) (.lambda na (red lenv .nil b)) as
    simp only [red, size, argSize, List.map_nil, List.sum_nil] at h1 h2 ⊢
    omega
  | .letIn na b c, as => by
    have h1 := size_red b .nil
    have h2 := size_red c .nil
    have h3 := zetaR_size (lenv := lenv) na (red lenv .nil b) (red lenv .nil c)
    simp only [red, size_mkApps, size, argSize, List.map_nil, List.sum_nil] at h1 h2 h3 ⊢
    omega
  | .app f a, as => by
    have h1 := size_red f (red lenv .nil a :: as)
    have h2 := size_red a .nil
    simp only [red, size, argSize, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at h1 h2 ⊢
    omega
  | .construct _ _ xs, as => by
    have := sizeL_redL xs
    simp only [red, size_mkApps, size]; omega
  | .case ip d bs, as => by
    have h1 := size_red d .nil
    have h2 := sizeB_redB bs
    have h3 := iotaR_size (lenv := lenv) ip (red lenv .nil d) (redB lenv bs)
    simp only [red, size_mkApps, size, argSize, List.map_nil, List.sum_nil] at h1 h2 h3 ⊢
    omega
  | .proj p d, as => by
    have h1 := size_red d .nil
    have h3 := projR_size (lenv := lenv) p (red lenv .nil d)
    simp only [red, size_mkApps, size, argSize, List.map_nil, List.sum_nil] at h1 h3 ⊢
    omega
  | .fix ds _, as => by
    have := sizeD_redD ds
    simp only [red, size_mkApps, size]; omega
theorem sizeL_redL : ∀ as : List LBTerm, sizeL (redL lenv as) ≤ sizeL as
  | [] => Nat.le_refl _
  | a :: as => by
    have h1 := size_red a .nil
    have h2 := sizeL_redL as
    simp only [redL, sizeL, argSize, List.map_nil, List.sum_nil] at h1 ⊢; omega
theorem sizeB_redB : ∀ bs : List (List BinderName × LBTerm), sizeB (redB lenv bs) ≤ sizeB bs
  | [] => Nat.le_refl _
  | (_, b) :: bs => by
    have h1 := size_red b .nil
    have h2 := sizeB_redB bs
    simp only [redB, sizeB, argSize, List.map_nil, List.sum_nil] at h1 ⊢; omega
theorem sizeD_redD : ∀ ds : List (@FixDef LBTerm), sizeD (redD lenv ds) ≤ sizeD ds
  | [] => Nat.le_refl _
  | ⟨_, b, _⟩ :: ds => by
    have h1 := size_red b .nil
    have h2 := sizeD_redD ds
    simp only [redD, sizeD, argSize, List.map_nil, List.sum_nil] at h1 ⊢; omega
end

theorem redDecl_size (d : Kername × GlobalDecl) : declSize (redDecl lenv d) ≤ declSize d := by
  obtain ⟨kn, d⟩ := d
  cases d with
  | inductiveDecl _ => exact Nat.le_refl _
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => exact Nat.le_refl _
    | some b => simpa [redDecl, declSize, argSize] using size_red (lenv := lenv) b .nil

/-- **A pass does not grow a program.** -/
theorem redProg_size (p : GlobalDeclarations × LBTerm) : progSize (redProg p) ≤ progSize p := by
  have h : ∀ L : GlobalDeclarations,
      ((L.map (redDecl p.1)).map declSize).sum ≤ (L.map declSize).sum := by
    intro L
    induction L with
    | nil => exact Nat.le_refl _
    | cons d L ih =>
      have := redDecl_size (lenv := p.1) d
      simp only [List.map_cons, List.sum_cons]; omega
  have h1 := size_red (lenv := p.1) p.2 .nil
  have h2 := h p.1
  simp only [progSize, redProg, argSize, List.map_nil, List.sum_nil] at h1 ⊢
  omega

theorem redIter_size : ∀ (n : Nat) (p : GlobalDeclarations × LBTerm), progSize (redIter n p) ≤ progSize p
  | 0, _ => Nat.le_refl _
  | n + 1, p => by
    simp only [redIter]
    split
    · exact Nat.le_trans (redIter_size n _) (redProg_size p)
    · exact Nat.le_refl _

end Middle.Red
