import Middle.ComposeK.EtaOps.Pass

/-!
# `etaOps` establishes the saturation fields and keeps the other `WfLB` fields

* `etaOps_wfLBN`: every field of `WfLBN` (the fields of `WfLB` other than `sat`, `satL`) holds of
  `etaOps p` when it holds of `p`. No further hypothesis.
* `etaOps_opsSat`: the saturation fields `sat` and `satL` hold of `etaOps p` under `EtaOKP p`
  (`limbsOK` at every λ, every realised operation an axiom of the environment without body).
* `not_etaOps_opsSat`: the unconditional form is false: at `([], Nat.add)` the operation is not an
  axiom of the (empty) environment, the pass does not expand it (the simulation needs the axiom,
  `ER.eta`), and `satT` fails.
* `etaOps_wfLB`: `WfLBN p` and `EtaOKP p` give `WfLB (etaOps p)`.

Counterpart: `eta_expand_program_wf` and `eta_expand_program_expanded` (Peregrine/MetaRocq
`EEtaExpand.v`); MetaRocq's expandedness `isEtaExp` is `satT` here.
-/

open Lean EraseProof Pipeline.Spec
open LcnfProof.PassB LcnfProof.PassB.N
open LcnfProof.LBEnv
open Middle.SatLBInst Middle.Feat.Clo Middle.LBoxNat

namespace Middle.EtaOps

variable {lenv : GlobalDeclarations}

/-! ## The realiser -/

theorem mkApps_prop (P : LBTerm → Bool) (hP : ∀ f a, P (.app f a) = (P f && P a)) :
    ∀ (as : List LBTerm) (f : LBTerm), P f = true → (∀ a ∈ as, P a = true) →
      P (EraseProof.mkApps f as) = true
  | [], f, hf, _ => hf
  | a :: as, f, hf, ha => by
    simp only [EraseProof.mkApps]
    refine mkApps_prop P hP as (.app f a) ?_ (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    rw [hP, hf, ha a List.mem_cons_self, Bool.and_self]

theorem bvs_bvar : ∀ (k : Nat), ∀ a ∈ bvs k, ∃ i, a = .bvar i
  | 0 => by simp [bvs]
  | k + 1 => by
    intro a ha
    simp only [bvs, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨k, rfl⟩
    · exact bvs_bvar k a ha

theorem constsOf_mkApps_bvs : ∀ (k : Nat) (f : LBTerm),
    constsOf (EraseProof.mkApps f (bvs k)) = constsOf f
  | 0, f => rfl
  | k + 1, f => by
    simp only [bvs, EraseProof.mkApps]
    rw [constsOf_mkApps_bvs k (.app f (.bvar k))]
    simp [constsOf]

theorem constsOf_lams : ∀ (k : Nat) (b : LBTerm), constsOf (lams k b) = constsOf b
  | 0, _ => rfl
  | k + 1, b => by simp only [lams, constsOf]; exact constsOf_lams k b

theorem constsOf_etaP (c : Kername) (k : Nat) : constsOf (etaP c List.nil k) = [c] := by
  simp only [etaP, constsOf_lams, List.nil_append, constsOf_mkApps_bvs]
  rfl

theorem noLimbs_lams : ∀ (k : Nat) (b : LBTerm),
    Middle.LBoxNat.noLimbs (lams k b) = Middle.LBoxNat.noLimbs b
  | 0, _ => rfl
  | k + 1, b => by
    simp only [lams, Middle.LBoxNat.noLimbs]
    rw [noLimbs_lams k b]
    rfl

theorem noLimbs_etaP (c : Kername) (k : Nat) : Middle.LBoxNat.noLimbs (etaP c List.nil k) = true := by
  simp only [etaP, noLimbs_lams, List.nil_append]
  refine mkApps_prop Middle.LBoxNat.noLimbs (fun f a => by simp [Middle.LBoxNat.noLimbs]) _ _
    rfl ?_
  intro a ha
  obtain ⟨i, rfl⟩ := bvs_bvar k a ha
  rfl

theorem wfix_lams : ∀ (k : Nat) (b : LBTerm), G0.wfix (lams k b) = G0.wfix b
  | 0, _ => rfl
  | k + 1, b => by simp only [lams, G0.wfix]; exact wfix_lams k b

theorem wfix_etaP (c : Kername) (k : Nat) : G0.wfix (etaP c List.nil k) = true := by
  simp only [etaP, wfix_lams, List.nil_append]
  refine mkApps_prop G0.wfix (fun f a => by simp [G0.wfix]) _ _ rfl ?_
  intro a ha
  obtain ⟨i, rfl⟩ := bvs_bvar k a ha
  rfl

/-- The pass at a constant: the constant, or its realiser. -/
theorem etaA_const (n : Nat) (c : Kername) :
    etaA lenv n (.const c) = .const c ∨ etaA lenv n (.const c) = etaP c List.nil (etaAr lenv c) := by
  simp only [etaA]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ## The constants -/

mutual
theorem constsOf_etaA : ∀ (n : Nat) (t : LBTerm), constsOf (etaA lenv n t) = constsOf t
  | n, .const c => by
    rcases etaA_const (lenv := lenv) n c with h | h <;> rw [h]
    rw [constsOf_etaP]; rfl
  | n, .app f a => by simp only [etaA, constsOf, constsOf_etaA (n + 1) f, constsOf_etaA 0 a]
  | _, .lambda _ b => by simp only [etaA, constsOf, constsOf_etaA 0 b]
  | _, .letIn _ b c => by simp only [etaA, constsOf, constsOf_etaA 0 b, constsOf_etaA 0 c]
  | _, .construct _ _ as => by simp only [etaA, constsOf, constsOfL_etaAL as]
  | _, .case _ d bs => by simp only [etaA, constsOf, constsOf_etaA 0 d, constsOfB_etaAB bs]
  | _, .proj _ d => by simp only [etaA, constsOf, constsOf_etaA 0 d]
  | _, .fix ds _ => by simp only [etaA, constsOf, constsOfD_etaAD ds]
  | _, .box => rfl
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .prim _ => rfl
theorem constsOfL_etaAL : ∀ as : List LBTerm, constsOfL (etaAL lenv as) = constsOfL as
  | [] => rfl
  | a :: as => by simp only [etaAL, constsOfL, constsOf_etaA 0 a, constsOfL_etaAL as]
theorem constsOfB_etaAB : ∀ bs : List (List BinderName × LBTerm),
    constsOfB (etaAB lenv bs) = constsOfB bs
  | [] => rfl
  | (_, b) :: bs => by simp only [etaAB, constsOfB, constsOf_etaA 0 b, constsOfB_etaAB bs]
theorem constsOfD_etaAD : ∀ ds : List (@FixDef LBTerm), constsOfD (etaAD lenv ds) = constsOfD ds
  | [] => rfl
  | ⟨_, b, _⟩ :: ds => by simp only [etaAD, constsOfD, constsOf_etaA 0 b, constsOfD_etaAD ds]
end

theorem reachStep_mapBodiesE (lenv : GlobalDeclarations) (kns : List Kername) :
    reachStep (mapBodiesE (etaA lenv 0) lenv) kns = reachStep lenv kns := by
  unfold reachStep
  congr 1
  funext acc kn
  rw [lookupConst_mapBodiesE]
  cases lookupConst lenv kn with
  | none => rfl
  | some cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => rfl
    | some b => simp only [Option.map_some, constsOf_etaA]

theorem reachable_etaOps (p : LProg) :
    reachable (etaOps p).1 (etaOps p).2 = reachable p.1 p.2 := by
  simp only [reachable, etaOps_fst, etaOps_snd, constsOf_etaA, reachStep_mapBodiesE]
  simp [mapBodiesE]

/-! ## Fixpoint guards and `limbs` binders -/

theorem lamsAtLeast_etaA : ∀ (r : Nat) (b : LBTerm), G0.lamsAtLeast r b = true →
    G0.lamsAtLeast r (etaA lenv 0 b) = true
  | 0, .lambda _ _, _ => rfl
  | r + 1, .lambda _ b, h => by
    simp only [G0.lamsAtLeast] at h
    simp only [etaA, G0.lamsAtLeast]
    exact lamsAtLeast_etaA r b h

mutual
theorem wfix_etaA : ∀ (n : Nat) (t : LBTerm), G0.wfix t = true → G0.wfix (etaA lenv n t) = true
  | n, .const c, _ => by
    rcases etaA_const (lenv := lenv) n c with h | h <;> rw [h]
    · rfl
    · exact wfix_etaP c _
  | n, .app f a, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h
    simp only [etaA, G0.wfix, wfix_etaA (n + 1) f h.1, wfix_etaA 0 a h.2, Bool.and_self]
  | _, .lambda _ b, h => by
    simp only [G0.wfix] at h
    simp only [etaA, G0.wfix, wfix_etaA 0 b h]
  | _, .letIn _ b c, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h
    simp only [etaA, G0.wfix, wfix_etaA 0 b h.1, wfix_etaA 0 c h.2, Bool.and_self]
  | _, .construct _ _ as, h => by
    simp only [G0.wfix] at h
    simp only [etaA, G0.wfix, wfixL_etaAL as h]
  | _, .case _ d bs, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h
    simp only [etaA, G0.wfix, wfix_etaA 0 d h.1, wfixB_etaAB bs h.2, Bool.and_self]
  | _, .proj _ d, h => by
    simp only [G0.wfix] at h
    simp only [etaA, G0.wfix, wfix_etaA 0 d h]
  | _, .fix ds _, h => by
    simp only [G0.wfix] at h
    simp only [etaA, G0.wfix, wfixD_etaAD ds h]
  | _, .box, _ => rfl
  | _, .bvar _, _ => rfl
  | _, .fvar _, _ => rfl
  | _, .prim _, _ => rfl
theorem wfixL_etaAL : ∀ as : List LBTerm, G0.wfixL as = true → G0.wfixL (etaAL lenv as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [G0.wfixL, Bool.and_eq_true] at h
    simp only [etaAL, G0.wfixL, wfix_etaA 0 a h.1, wfixL_etaAL as h.2, Bool.and_self]
theorem wfixB_etaAB : ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true →
    G0.wfixB (etaAB lenv bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [G0.wfixB, Bool.and_eq_true] at h
    simp only [etaAB, G0.wfixB, wfix_etaA 0 b h.1, wfixB_etaAB bs h.2, Bool.and_self]
theorem wfixD_etaAD : ∀ ds : List (@FixDef LBTerm), G0.wfixD ds = true →
    G0.wfixD (etaAD lenv ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [G0.wfixD, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hr, hb⟩, hds⟩ := h
    simp only [etaAD, G0.wfixD, wfix_etaA 0 b hb, wfixD_etaAD ds hds, Bool.and_true,
      Bool.or_eq_true]
    rcases hr with hr | hr
    · exact Or.inl hr
    · exact Or.inr (lamsAtLeast_etaA r b hr)
end

mutual
theorem noLimbs_etaA : ∀ (n : Nat) (t : LBTerm), Middle.LBoxNat.noLimbs t = true →
    Middle.LBoxNat.noLimbs (etaA lenv n t) = true
  | n, .const c, _ => by
    rcases etaA_const (lenv := lenv) n c with h | h <;> rw [h]
    · rfl
    · exact noLimbs_etaP c _
  | n, .app f a, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    simp only [etaA, Middle.LBoxNat.noLimbs, noLimbs_etaA (n + 1) f h.1, noLimbs_etaA 0 a h.2,
      Bool.and_self]
  | _, .lambda _ b, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    simp only [etaA, Middle.LBoxNat.noLimbs, h.1, noLimbs_etaA 0 b h.2, Bool.and_self]
  | _, .letIn _ b c, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    simp only [etaA, Middle.LBoxNat.noLimbs, noLimbs_etaA 0 b h.1, noLimbs_etaA 0 c h.2,
      Bool.and_self]
  | _, .construct _ _ as, h => by
    simp only [Middle.LBoxNat.noLimbs] at h
    simp only [etaA, Middle.LBoxNat.noLimbs, noLimbsL_etaAL as h]
  | _, .case _ d bs, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    simp only [etaA, Middle.LBoxNat.noLimbs, noLimbs_etaA 0 d h.1, noLimbsB_etaAB bs h.2,
      Bool.and_self]
  | _, .proj _ d, h => by
    simp only [Middle.LBoxNat.noLimbs] at h
    simp only [etaA, Middle.LBoxNat.noLimbs, noLimbs_etaA 0 d h]
  | _, .fix ds _, h => by
    simp only [Middle.LBoxNat.noLimbs] at h
    simp only [etaA, Middle.LBoxNat.noLimbs, noLimbsD_etaAD ds h]
  | _, .box, _ => rfl
  | _, .bvar _, _ => rfl
  | _, .fvar _, _ => rfl
  | _, .prim _, _ => rfl
theorem noLimbsL_etaAL : ∀ as : List LBTerm, Middle.LBoxNat.noLimbsL as = true →
    Middle.LBoxNat.noLimbsL (etaAL lenv as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [Middle.LBoxNat.noLimbsL, Bool.and_eq_true] at h
    simp only [etaAL, Middle.LBoxNat.noLimbsL, noLimbs_etaA 0 a h.1, noLimbsL_etaAL as h.2,
      Bool.and_self]
theorem noLimbsB_etaAB : ∀ bs : List (List BinderName × LBTerm),
    Middle.LBoxNat.noLimbsB bs = true → Middle.LBoxNat.noLimbsB (etaAB lenv bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [Middle.LBoxNat.noLimbsB, Bool.and_eq_true] at h
    simp only [etaAB, Middle.LBoxNat.noLimbsB, noLimbs_etaA 0 b h.1, noLimbsB_etaAB bs h.2,
      Bool.and_self]
theorem noLimbsD_etaAD : ∀ ds : List (@FixDef LBTerm),
    Middle.LBoxNat.noLimbsD ds = true → Middle.LBoxNat.noLimbsD (etaAD lenv ds) = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [Middle.LBoxNat.noLimbsD, Bool.and_eq_true] at h
    simp only [etaAD, Middle.LBoxNat.noLimbsD, noLimbs_etaA 0 b h.1, noLimbsD_etaAD ds h.2,
      Bool.and_self]
end

/-! ## The environment -/

/-- The stored bodies after the pass, from those before. -/
theorem lookupConst_etaOps_body {p : LProg} {kn : Kername} {d : ConstantBody} {b' : LBTerm}
    (hl : lookupConst (etaOps p).1 kn = some d) (hb : d.cst_body = some b') :
    ∃ b, lookupConst p.1 kn = some ⟨some b⟩ ∧ b' = etaA p.1 0 b := by
  rw [etaOps_fst, lookupConst_mapBodiesE] at hl
  cases hl0 : lookupConst p.1 kn with
  | none => rw [hl0] at hl; cases hl
  | some cb =>
    rw [hl0] at hl
    cases hl
    obtain ⟨ob⟩ := cb
    cases ob with
    | none => cases hb
    | some b =>
      simp only [Option.map_some, Option.some.injEq] at hb
      exact ⟨b, rfl, hb.symm⟩

theorem lenvWfix_etaOps {p : LProg} (h : G0.LenvWfix p.1) : G0.LenvWfix (etaOps p).1 := by
  intro kn d b' hl hb
  obtain ⟨b, hl0, rfl⟩ := lookupConst_etaOps_body hl hb
  exact wfix_etaA 0 b (h kn _ b hl0 rfl)

theorem axNoBody_etaOps {p : LProg} (h : G0.N.AxNoBody p.1) : G0.N.AxNoBody (etaOps p).1 := by
  intro c hc d hl
  rw [etaOps_fst, lookupConst_mapBodiesE] at hl
  cases hl0 : lookupConst p.1 c with
  | none => rw [hl0] at hl; cases hl
  | some cb =>
    rw [hl0] at hl
    cases hl
    simp [h c hc cb hl0]

/-- An axiom without body after the pass is one before. -/
theorem lookupConst_etaOps_none {p : LProg} {c : Kername}
    (hl : lookupConst (etaOps p).1 c = some ⟨none⟩) : lookupConst p.1 c = some ⟨none⟩ := by
  rw [etaOps_fst, lookupConst_mapBodiesE] at hl
  cases hl0 : lookupConst p.1 c with
  | none => rw [hl0] at hl; cases hl
  | some cb =>
    rw [hl0] at hl
    obtain ⟨ob⟩ := cb
    cases ob with
    | none => rfl
    | some b => cases hl

theorem axResOK_etaOps {p : LProg} (h : G0.N.AxResOK p.1) : G0.N.AxResOK (etaOps p).1 := by
  intro c op hl hop xs hxs
  have hr := h c op (lookupConst_etaOps_none hl) hop xs hxs
  have hc := (eEnv_mapBodiesE p.1).ctor
  cases e : op.f xs <;> rw [e] at hr <;> simp_all [ResOK, etaOps_fst]

theorem bodiesClosed_etaOps {p : LProg} (h : NaturalModel.LBEvalFuel.BodiesClosed p.1) :
    NaturalModel.LBEvalFuel.BodiesClosed (etaOps p).1 :=
  bodiesClosed_mapBodiesE (lenv := p.1) h

theorem closed_etaOps {p : LProg} (h : closedn 0 p.2 = true) : closedn 0 (etaOps p).2 = true :=
  (ER_etaA (lenv := p.1) (lenv' := p.1) 0 p.2).cl 0 h

theorem envNoLimbsB_etaOps {p : LProg} (h : envNoLimbsB p.1 = true) :
    envNoLimbsB (etaOps p).1 = true := by
  rw [etaOps_fst]
  unfold envNoLimbsB mapBodiesE at *
  rw [List.all_map]
  apply List.all_eq_true.mpr
  intro e he
  have := List.all_eq_true.mp h e he
  obtain ⟨kn, d⟩ := e
  cases d with
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => rfl
    | some b => exact noLimbs_etaA 0 b this
  | inductiveDecl _ => rfl

theorem noLimbsProg_etaOps {p : LProg} (h : noLimbsProg p = true) :
    noLimbsProg (etaOps p) = true := by
  unfold noLimbsProg at *
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨noLimbs_etaA 0 _ h.1, envNoLimbsB_etaOps h.2⟩

theorem inputCheck_etaOps {p : LProg} (h : LcnfProof.PassB.N.inputCheck p.1 p.2 = true) :
    LcnfProof.PassB.N.inputCheck (etaOps p).1 (etaOps p).2 = true := by
  unfold LcnfProof.PassB.N.inputCheck at *
  rw [reachable_etaOps]
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨hc, hk⟩, hb⟩ := h
  refine ⟨⟨closed_etaOps hc, ?_⟩, ?_⟩
  · rw [etaOps_snd, constsOf_etaA]; exact hk
  · intro kn hkn
    have := hb kn hkn
    rw [etaOps_fst, lookupConst_mapBodiesE]
    cases hl : lookupConst p.1 kn with
    | none => rfl
    | some cb =>
      rw [hl] at this
      obtain ⟨ob⟩ := cb
      cases ob with
      | none => rfl
      | some b =>
        simp only [Bool.and_eq_true, List.all_eq_true] at this
        simp only [Option.map_some, Bool.and_eq_true, List.all_eq_true, constsOf_etaA]
        exact ⟨(ER_etaA (lenv := p.1) (lenv' := p.1) 0 b).cl 0 this.1, this.2⟩

/-! ## The statements -/

/-- **`etaOps` keeps the fields of `WfLB` other than the saturation fields.** Counterpart:
`eta_expand_program_wf` (Peregrine/MetaRocq `EEtaExpand.v`). -/
theorem etaOps_wfLBN {p : LProg} (h : WfLBN p) : WfLBN (etaOps p) :=
  ⟨closed_etaOps h.closed, bodiesClosed_etaOps h.bodies, wfix_etaA 0 _ h.wfix,
    lenvWfix_etaOps h.lenvWfix, axNoBody_etaOps h.axNoBody, axResOK_etaOps h.axRes,
    rgoodS_of_axResOK (axResOK_etaOps h.axRes), noLimbsProg_etaOps h.noLimbs,
    inputCheck_etaOps h.input⟩

/-- **`etaOps` establishes the saturation fields `sat` and `satL`** at a program whose realised
operations are axioms of its environment without body and whose λs satisfy `limbsOK`
(`EtaOKP`). Counterpart: `eta_expand_program_expanded` (Peregrine/MetaRocq `EEtaExpand.v`). -/
theorem etaOps_opsSat {p : LProg} (h : EtaOKP p) :
    satT (etaOps p).2 = true ∧ SatL (etaOps p).1 :=
  ⟨satT_etaA p.2 h.2, satL_of_B (satLB_etaAxEnv p.1 h.1)⟩

/-- **The unconditional form of `etaOps_opsSat` is false**: at the program `([], Nat.add)` the
realised operation `Nat.add` is not an axiom of the environment, the pass leaves it, and `satT`
fails. -/
theorem not_etaOps_opsSat :
    ¬ ∀ p : LProg, satT (etaOps p).2 = true ∧ SatL (etaOps p).1 := by
  intro h
  have := (h ([], .const (toKername ``Nat.add))).1
  revert this
  decide +kernel

/-- **`etaOps` gives `WfLB`** from `WfLBN` and `EtaOKP`. -/
theorem etaOps_wfLB {p : LProg} (h : WfLBN p) (hk : EtaOKP p) : WfLB (etaOps p) :=
  WfLB.of_N (etaOps_wfLBN h) (etaOps_opsSat hk).1 (etaOps_opsSat hk).2

end Middle.EtaOps
