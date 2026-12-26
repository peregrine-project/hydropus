import Middle.LBoxWf.M1
import Middle.Shrink.Wfix0

/-!
# M2, shrinking (`shrIter {} n`): `WfLB` and the simulation

A round `shrRound cfg (L, t) = (shrEnv cfg L, shr cfg L t)` rewrites every body and the main term
by `shr cfg L`, related to its input by the shrinking relations `Sim` (`shr_sim`) and `SS`
(`shr_ss`). Guardedness is kept by `Sim` (`Sim.wfix`, `Middle/Shrink/Wfix.lean`); saturation
is `Sim.satU` below (`satU` is kept by lifting and substitution, `satU_subst`); closedness and
`noLimbs` are kept by `Sim.closedn` and `SS.noLimbs`. `wfLB_shrIter` iterates the
round; `shrIter_sim` is `ss_evalR` round by round.

Counterpart: Peregrine's shrinking reducer and CertiRocq's `shrink_cps`
(CertiRocq's `shrink_corresp`), with well-formedness as pre- and postcondition.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

/-! ## `satU` under lifting and substitution -/

theorem lbLift_const_iff {n k : Nat} {f : LBTerm} : (∀ c, lbLift n k f ≠ .const c) ↔ ∀ c, f ≠ .const c := by
  constructor
  · intro h c e; subst e; exact h c rfl
  · intro h c e
    cases f with
    | const c' => exact h c' rfl
    | bvar m => simp only [lbLift] at e; split at e <;> cases e
    | _ => simp [lbLift] at e

mutual
theorem satU_lbLift (n : Nat) : ∀ (t : LBTerm) (k : Nat), satU (lbLift n k t) = satU t
  | .box, _ | .fvar _, _ | .prim _, _ | .const _, _ => rfl
  | .bvar m, k => by simp only [lbLift]; split <;> rfl
  | .lambda _ b, k => by simp only [lbLift, satU]; exact satU_lbLift n b _
  | .letIn _ b c, k => by simp only [lbLift, satU, satU_lbLift n b, satU_lbLift n c]
  | .app f a, k => by simp only [lbLift, satU, satHU_lbLift n f, satU_lbLift n a]
  | .construct _ _ as, k => by simp only [lbLift, satU]; exact satUL_lbLift n as k
  | .case _ d bs, k => by simp only [lbLift, satU, satU_lbLift n d, satUB_lbLift n bs]
  | .proj _ d, k => by simp only [lbLift, satU]; exact satU_lbLift n d k
  | .fix ds _, k => by simp only [lbLift, satU]; exact satUD_lbLift n ds _
theorem satHU_lbLift (n : Nat) : ∀ (t : LBTerm) (k : Nat), satHU (lbLift n k t) = satHU t
  | .box, _ | .fvar _, _ | .prim _, _ | .const _, _ => rfl
  | .bvar m, k => by simp only [lbLift]; split <;> rfl
  | .lambda _ b, k => by simp only [lbLift, satHU]; exact satU_lbLift n b _
  | .letIn _ b c, k => by simp only [lbLift, satHU, satU_lbLift n b, satU_lbLift n c]
  | .app f a, k => by
    by_cases hf : ∃ c, f = .const c
    · obtain ⟨c, rfl⟩ := hf
      simp only [lbLift, satHU, satU_lbLift n a]
    · have hf' : ∀ c, f ≠ .const c := fun c e => hf ⟨c, e⟩
      simp only [lbLift]
      rw [satHU_app_ne hf', satHU_app_ne (lbLift_const_iff.mpr hf'), satHU_lbLift n f,
        satU_lbLift n a]
  | .construct _ _ as, k => by simp only [lbLift, satHU]; exact satUL_lbLift n as k
  | .case _ d bs, k => by simp only [lbLift, satHU, satU_lbLift n d, satUB_lbLift n bs]
  | .proj _ d, k => by simp only [lbLift, satHU]; exact satU_lbLift n d k
  | .fix ds _, k => by simp only [lbLift, satHU]; exact satUD_lbLift n ds _
theorem satUL_lbLift (n : Nat) : ∀ (as : List LBTerm) (k : Nat), satUL (lbLiftL n k as) = satUL as
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, satUL, satU_lbLift n a, satUL_lbLift n as]
theorem satUB_lbLift (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    satUB (lbLiftB n k bs) = satUB bs
  | [], _ => rfl
  | (_, b) :: bs, k => by simp only [lbLiftB, satUB, satU_lbLift n b, satUB_lbLift n bs]
theorem satUD_lbLift (n : Nat) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    satUD (lbLiftD n k ds) = satUD ds
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, k => by simp only [lbLiftD, satUD, satU_lbLift n b, satUD_lbLift n ds]
end

mutual
theorem satU_subst {v : LBTerm} (hv : satU v = true) : ∀ (t : LBTerm) (j : Nat), satU t = true → satU (subst v j t) = true
  | .box, _, h | .fvar _, _, h | .prim _, _, h | .const _, _, h => h
  | .bvar m, j, _ => by
    simp only [subst]
    split
    · rw [satU_lbLift]; exact hv
    · split <;> rfl
  | .lambda _ b, j, h => by simp only [subst, satU] at h ⊢; exact satU_subst hv b _ h
  | .letIn _ b c, j, h => by
    simp only [subst, satU, Bool.and_eq_true] at h ⊢; exact ⟨satU_subst hv b _ h.1, satU_subst hv c _ h.2⟩
  | .app f a, j, h => by
    simp only [subst, satU, Bool.and_eq_true] at h ⊢; exact ⟨satHU_subst hv f _ h.1, satU_subst hv a _ h.2⟩
  | .construct _ _ as, j, h => by simp only [subst, satU] at h ⊢; exact satUL_subst hv as j h
  | .case _ d bs, j, h => by
    simp only [subst, satU, Bool.and_eq_true] at h ⊢; exact ⟨satU_subst hv d _ h.1, satUB_subst hv bs j h.2⟩
  | .proj _ d, j, h => by simp only [subst, satU] at h ⊢; exact satU_subst hv d _ h
  | .fix ds _, j, h => by simp only [subst, satU] at h ⊢; exact satUD_subst hv ds _ h
theorem satHU_subst {v : LBTerm} (hv : satU v = true) : ∀ (t : LBTerm) (j : Nat), satHU t = true → satHU (subst v j t) = true
  | .box, _, h | .fvar _, _, h | .prim _, _, h | .const _, _, h => h
  | .bvar m, j, _ => by
    simp only [subst]
    split
    · rw [satHU_lbLift]; exact satHU_of_satU _ hv
    · split <;> rfl
  | .lambda _ b, j, h => by simp only [subst, satHU] at h ⊢; exact satU_subst hv b _ h
  | .letIn _ b c, j, h => by
    simp only [subst, satHU, Bool.and_eq_true] at h ⊢; exact ⟨satU_subst hv b _ h.1, satU_subst hv c _ h.2⟩
  | .app f a, j, h => by
    by_cases hf : ∃ c, f = .const c
    · obtain ⟨c, rfl⟩ := hf
      simp only [subst, satHU, Bool.and_eq_true] at h ⊢; exact ⟨h.1, satU_subst hv a _ h.2⟩
    · have hf' : ∀ c, f ≠ .const c := fun c e => hf ⟨c, e⟩
      rw [satHU_app_ne hf', Bool.and_eq_true] at h
      simp only [subst]
      exact satHU_app (satHU_subst hv f _ h.1) (satU_subst hv a _ h.2)
  | .construct _ _ as, j, h => by simp only [subst, satHU] at h ⊢; exact satUL_subst hv as j h
  | .case _ d bs, j, h => by
    simp only [subst, satHU, Bool.and_eq_true] at h ⊢; exact ⟨satU_subst hv d _ h.1, satUB_subst hv bs j h.2⟩
  | .proj _ d, j, h => by simp only [subst, satHU] at h ⊢; exact satU_subst hv d _ h
  | .fix ds _, j, h => by simp only [subst, satHU] at h ⊢; exact satUD_subst hv ds _ h
theorem satUL_subst {v : LBTerm} (hv : satU v = true) : ∀ (as : List LBTerm) (j : Nat), satUL as = true → satUL (substL v j as) = true
  | [], _, _ => rfl
  | a :: as, j, h => by
    simp only [substL, satUL, Bool.and_eq_true] at h ⊢; exact ⟨satU_subst hv a _ h.1, satUL_subst hv as j h.2⟩
theorem satUB_subst {v : LBTerm} (hv : satU v = true) : ∀ (bs : List (List BinderName × LBTerm)) (j : Nat), satUB bs = true →
    satUB (substB v j bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, j, h => by
    simp only [substB, satUB, Bool.and_eq_true] at h ⊢; exact ⟨satU_subst hv b _ h.1, satUB_subst hv bs j h.2⟩
theorem satUD_subst {v : LBTerm} (hv : satU v = true) : ∀ (ds : List (@FixDef LBTerm)) (j : Nat), satUD ds = true →
    satUD (substD v j ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, j, h => by
    simp only [substD, satUD, Bool.and_eq_true] at h ⊢; exact ⟨satU_subst hv b _ h.1, satUD_subst hv ds j h.2⟩
end

theorem satUB_get : ∀ {brs : List (List BinderName × LBTerm)} {i : Nat}
    {br : List BinderName × LBTerm}, satUB brs = true → brs[i]? = some br → satU br.2 = true
  | [], _, _, _, h => by cases h
  | (ns, b) :: brs, 0, br, hc, h => by
    simp only [satUB, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hc.1
  | (ns, b) :: brs, i + 1, br, hc, h => by
    simp only [satUB, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_succ] at h
    exact satUB_get hc.2 h

/-! ## `Sim` keeps `satU` -/

/-- The bodies of `lenv` are saturated and their constants are not realised operations. -/
structure SatEnv (lenv : GlobalDeclarations) : Prop where
  sat : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → satU b = true
  noOp : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → natOpOf kn = none

section
variable {lenv : GlobalDeclarations}

theorem sim_const_inv {c : Kername} {x : LBTerm} (h : Sim lenv (.const c) x) :
    x = .const c ∨ ∃ cb b, lookupConst lenv c = some cb ∧ cb.cst_body = some b := by
  cases h with
  | const => exact .inl rfl
  | inline hl hb _ _ => exact .inr ⟨_, _, hl, hb⟩

theorem satHU_const_of_body (hE : SatEnv lenv) {c : Kername} {cb : ConstantBody} {b : LBTerm}
    (hl : lookupConst lenv c = some cb) (hb : cb.cst_body = some b) : satHU (.const c) = true := by
  simp [satHU, hE.noOp c cb b hl hb]

/-- The head of an application whose image under `Sim` is not a constant. -/
theorem satHU_head (hE : SatEnv lenv) {f x a : LBTerm} (hs : Sim lenv f x) (hx : ∀ c, x ≠ .const c)
    (h : satHU (.app f a) = true) : satHU f = true ∧ satU a = true := by
  by_cases hf : ∃ c, f = .const c
  · obtain ⟨c, rfl⟩ := hf
    simp only [satHU, Bool.and_eq_true] at h
    rcases sim_const_inv hs with e | ⟨cb, b, hl, hb⟩
    · exact absurd e (hx c)
    · exact ⟨satHU_const_of_body hE hl hb, h.2⟩
  · have hf' : ∀ c, f ≠ .const c := fun c e => hf ⟨c, e⟩
    rw [satHU_app_ne hf', Bool.and_eq_true] at h
    exact h

mutual
theorem Sim.satU (hE : SatEnv lenv) {t t' : LBTerm} : Sim lenv t t' → satU t = true → satU t' = true
  | .box, h | .bvar _, h | .fvar _, h | .const _, h | .prim _, h => h
  | .lambda hb, h => by simp only [LBoxWf.satU] at h ⊢; exact Sim.satU hE hb h
  | .letIn hb hc, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h ⊢; exact ⟨Sim.satU hE hb h.1, Sim.satU hE hc h.2⟩
  | .app hf ha, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h ⊢; exact ⟨Sim.satHU hE hf h.1, Sim.satU hE ha h.2⟩
  | .construct has, h => by simp only [LBoxWf.satU] at h ⊢; exact SimL.satU hE has h
  | .case hd hbs, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h ⊢; exact ⟨Sim.satU hE hd h.1, SimB.satU hE hbs h.2⟩
  | .proj hd, h => by simp only [LBoxWf.satU] at h ⊢; exact Sim.satU hE hd h
  | .fix hds, h => by simp only [LBoxWf.satU] at h ⊢; exact SimD.satU hE hds h
  | .inline hl hb hs _, _ => Sim.satU hE hs (hE.sat _ _ _ hl hb)
  | .betaLet hf ha, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h ⊢
    have := Sim.satHU hE hf h.1
    simp only [satHU] at this
    exact ⟨Sim.satU hE ha h.2, this⟩
  | .betaSubst hf ha _, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h
    have := Sim.satHU hE hf h.1
    simp only [satHU] at this
    exact satU_subst (Sim.satU hE ha h.2) _ 0 this
  | .letSubst _ hb hc, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h
    exact satU_subst (Sim.satU hE hb h.1) _ 0 (Sim.satU hE hc h.2)
  | .letDead _ hc, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h
    rw [← subst_closed (v := .box) rfl]
    exact satU_subst rfl _ 0 (Sim.satU hE hc h.2)
  | .caseCtor _ hbs hbr, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h
    exact satUB_get (SimB.satU hE hbs h.2) hbr
theorem Sim.satHU (hE : SatEnv lenv) {t t' : LBTerm} : Sim lenv t t' → satHU t = true → satHU t' = true
  | .box, h | .bvar _, h | .fvar _, h | .const _, h | .prim _, h => h
  | .lambda hb, h => by simp only [LBoxWf.satHU] at h ⊢; exact Sim.satU hE hb h
  | .letIn hb hc, h => by
    simp only [LBoxWf.satHU, Bool.and_eq_true] at h ⊢; exact ⟨Sim.satU hE hb h.1, Sim.satU hE hc h.2⟩
  | @Sim.app _ f f' a a' hf ha, h => by
    by_cases hc : ∃ c, f = .const c
    · obtain ⟨c, hfc⟩ := hc
      have h' : LBoxWf.satHU (.app (.const c) a) = true := by rw [← hfc]; exact h
      have h2 : LBoxWf.satU a = true := by
        simp only [LBoxWf.satHU, Bool.and_eq_true] at h'; exact h'.2
      have hf0 : Sim lenv (.const c) f' := by rw [← hfc]; exact hf
      rcases sim_const_inv hf0 with e | ⟨cb, b, hl, hb⟩
      · rw [e]; simp only [LBoxWf.satHU, Bool.and_eq_true] at h' ⊢; exact ⟨h'.1, Sim.satU hE ha h2⟩
      · have hfh : LBoxWf.satHU f = true := by rw [hfc]; exact satHU_const_of_body hE hl hb
        exact satHU_app (Sim.satHU hE hf hfh) (Sim.satU hE ha h2)
    · have hf' : ∀ c, f ≠ .const c := fun c e => hc ⟨c, e⟩
      rw [satHU_app_ne hf', Bool.and_eq_true] at h
      exact satHU_app (Sim.satHU hE hf h.1) (Sim.satU hE ha h.2)
  | .construct has, h => by simp only [LBoxWf.satHU] at h ⊢; exact SimL.satU hE has h
  | .case hd hbs, h => by
    simp only [LBoxWf.satHU, Bool.and_eq_true] at h ⊢; exact ⟨Sim.satU hE hd h.1, SimB.satU hE hbs h.2⟩
  | .proj hd, h => by simp only [LBoxWf.satHU] at h ⊢; exact Sim.satU hE hd h
  | .fix hds, h => by simp only [LBoxWf.satHU] at h ⊢; exact SimD.satU hE hds h
  | .inline hl hb hs _, _ => satHU_of_satU _ (Sim.satU hE hs (hE.sat _ _ _ hl hb))
  | .betaLet hf ha, h => by
    obtain ⟨h1, h2⟩ := satHU_head hE hf (fun c e => by cases e) h
    have := Sim.satHU hE hf h1
    simp only [LBoxWf.satHU] at this
    exact satHU_of_satU _ (by simp only [LBoxWf.satU, Bool.and_eq_true]; exact ⟨Sim.satU hE ha h2, this⟩)
  | .betaSubst hf ha _, h => by
    obtain ⟨h1, h2⟩ := satHU_head hE hf (fun c e => by cases e) h
    have := Sim.satHU hE hf h1
    simp only [LBoxWf.satHU] at this
    exact satHU_of_satU _ (satU_subst (Sim.satU hE ha h2) _ 0 this)
  | .letSubst _ hb hc, h => by
    simp only [LBoxWf.satHU, Bool.and_eq_true] at h
    exact satHU_of_satU _ (satU_subst (Sim.satU hE hb h.1) _ 0 (Sim.satU hE hc h.2))
  | .letDead _ hc, h => by
    simp only [LBoxWf.satHU, Bool.and_eq_true] at h
    rw [← subst_closed (v := .box) rfl]
    exact satHU_of_satU _ (satU_subst rfl _ 0 (Sim.satU hE hc h.2))
  | .caseCtor _ hbs hbr, h => by
    simp only [LBoxWf.satHU, Bool.and_eq_true] at h
    exact satHU_of_satU _ (satUB_get (SimB.satU hE hbs h.2) hbr)
theorem SimL.satU (hE : SatEnv lenv) {as as' : List LBTerm} : SimL lenv as as' → satUL as = true → satUL as' = true
  | .nil, h => h
  | .cons ha has, h => by
    simp only [satUL, Bool.and_eq_true] at h ⊢; exact ⟨Sim.satU hE ha h.1, SimL.satU hE has h.2⟩
theorem SimB.satU (hE : SatEnv lenv) {bs bs' : List (List BinderName × LBTerm)} :
    SimB lenv bs bs' → satUB bs = true → satUB bs' = true
  | .nil, h => h
  | .cons hb hbs, h => by
    simp only [satUB, Bool.and_eq_true] at h ⊢; exact ⟨Sim.satU hE hb h.1, SimB.satU hE hbs h.2⟩
theorem SimD.satU (hE : SatEnv lenv) {ds ds' : List (@FixDef LBTerm)} : SimD lenv ds ds' → satUD ds = true →
    satUD ds' = true
  | .nil, h => h
  | .cons hb hds, h => by
    simp only [satUD, Bool.and_eq_true] at h ⊢; exact ⟨Sim.satU hE hb h.1, SimD.satU hE hds h.2⟩
end

end


/-! ## A round, `n` rounds -/

theorem SatEnv.of_wfLB {p : GlobalDeclarations × LBTerm} (h : WfLB p) : SatEnv p.1 where
  sat kn cb b hl hb := satU_of_satT b (h.satL kn cb b hl hb)
  noOp kn cb b hl hb := by
    cases e : natOpOf kn with
    | none => rfl
    | some op =>
      have := h.axNoBody kn (by rw [e]; rfl) cb hl
      rw [this] at hb; cases hb

theorem shrRound_eq (cfg : Cfg) (p : GlobalDeclarations × LBTerm) :
    shrRound cfg p = (PG.mapBodies (shr cfg p.1) p.1 ++ [], shr cfg p.1 p.2) := by
  simp only [shrRound, shrEnv, List.append_nil, PG.mapBodies]
  exact Prod.ext (List.map_congr_left fun d _ => shrDecl_eq cfg p.1 d) rfl

/-- **A round of shrinking preserves `WfLB`.** -/
theorem wfLB_shrRound (cfg : Cfg) {p : GlobalDeclarations × LBTerm} (h : WfLB p) :
    WfLB (shrRound cfg p) := by
  obtain ⟨L, t⟩ := p
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hE := envNoLimbs_of_B hnl.2
  have hS : SatEnv L := SatEnv.of_wfLB h
  have hnT : ∀ b, noLimbs b = true → noLimbs (shr cfg L b) = true :=
    fun b hb => SS.noLimbs hE (shr_ss (R := RNatS) (lenv' := L) cfg hE b hb) hb
  have hT : ∀ b, closedn 0 b = true → G0.wfix b = true → satT b = true → noLimbs b = true →
      closedn 0 (shr cfg L b) = true ∧ G0.wfix (shr cfg L b) = true ∧ satT (shr cfg L b) = true :=
    fun b h1 h2 h3 h4 => ⟨Sim.closedn (shr_sim cfg b) 0 h1, Sim.wfix0 h.lenvWfix (shr_sim cfg b) h2,
      satT_of_satU _ (Sim.satU hS (shr_sim cfg b) (satU_of_satT b h3)) (hnT b h4)⟩
  rw [shrRound_eq]
  have hn : noLimbsProg (PG.mapBodies (shr cfg L) L ++ [], shr cfg L t) = true := by
    simp only [noLimbsProg, Bool.and_eq_true]
    exact ⟨hnT t hnl.1, envNoLimbsB_mapApp hnl.2 hnT rfl⟩
  obtain ⟨c1, c2, c3⟩ := hT t h.closed h.wfix h.sat hnl.1
  exact wfLB_mapApp h (fun kn cb b hl hb => hT b (h.bodies kn cb b hl hb) (h.lenvWfix kn cb b hl hb)
    (h.satL kn cb b hl hb) (hE kn cb b hl hb)) NewOK.nil c1 c2 c3 hn

theorem wfLB_shrIter (cfg : Cfg) : ∀ (n : Nat) {p : GlobalDeclarations × LBTerm}, WfLB p →
    WfLB (shrIter cfg n p)
  | 0, _, h => h
  | n + 1, _, h => wfLB_shrIter cfg n (wfLB_shrRound cfg h)

/-- **A round, the simulation** at an arbitrary value, equal on encodings. -/
theorem shrRound_sim (cfg : Cfg) {p : GlobalDeclarations × LBTerm} {w : LBTerm} (h : WfLB p)
    (hv : LBEvalS RNatS defaultFlags p.1 p.2 w) :
    ∃ w', LBEvalS RNatS defaultFlags (shrRound cfg p).1 (shrRound cfg p).2 w' ∧
      ∀ n, w = enc n → w' = enc n := by
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hE := envNoLimbs_of_B hnl.2
  obtain ⟨v', ev, sv, -⟩ := ss_evalR h.bodies (shrEnv_ss cfg hE) hv h.closed (shr_ss cfg hE p.2 hnl.1)
  refine ⟨v', ev, fun n hn => ?_⟩
  subst hn
  exact ((rarg_enc (I := fun _ => false) n).ss_eq sv)

theorem shrIter_sim (cfg : Cfg) : ∀ (n : Nat) {p : GlobalDeclarations × LBTerm} {w : LBTerm},
    WfLB p → LBEvalS RNatS defaultFlags p.1 p.2 w →
    ∃ w', LBEvalS RNatS defaultFlags (shrIter cfg n p).1 (shrIter cfg n p).2 w' ∧
      ∀ m, w = enc m → w' = enc m
  | 0, _, w, _, hv => ⟨w, hv, fun _ e => e⟩
  | n + 1, p, _, h, hv => by
    obtain ⟨w₁, e₁, r₁⟩ := shrRound_sim cfg h hv
    obtain ⟨w₂, e₂, r₂⟩ := shrIter_sim cfg n (wfLB_shrRound cfg h) e₁
    exact ⟨w₂, e₂, fun m e => r₂ m (r₁ m e)⟩

/-- **M2** (`M2_statement`, pinned in `proof/Pipeline/Spec/iface.pin`). -/
theorem m2 : M2_statement := by
  intro n
  refine ⟨fun p q hp hq => ?_, fun p q w hp hq hv => ?_⟩
  · cases hq; exact wfLB_shrIter {} n hp
  · cases hq; exact shrIter_sim {} n hp hv

end Middle.LBoxWf
