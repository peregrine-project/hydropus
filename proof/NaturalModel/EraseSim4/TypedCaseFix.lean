import NaturalModel.EraseSim4.TypedRec

/-!
# The typed fixpoint condition for `recFix`'s fixpoint of a `case`

`ort_caseFix`: the typed `FixRel` of `fixRel_caseFix`, the fixpoint
`fix [λ t. case t brs] 0` of a one-member block without indices against itself, related at
`Π (ind I ps) B` under every substitution of the minors related at their skeletons `Γm`. The
branches have `recFix`'s shape (`CaseFixShapeT`): the minor `q` applied to `□`, fields, and
induction hypotheses (the fix variable at a recursive field), typed by `BrArgT`. That the left
major is not `□` and inheritance at recursive fields follow from `vrt_ind_inv` and the field
clause of the relation.
-/

namespace NaturalModel.EraseSim4

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- A typed argument of the minor in a branch with fields of skeletons `fts` (`n` fields): `□` at
`er`, a field at its skeleton, an induction hypothesis (the fix variable applied to a field whose
skeleton is the inductive `Iself`) at the motive `B`. -/
inductive BrArgT (fts : List TyC) (Iself B : TyC) : LBTerm → TyC → Prop
  | box : BrArgT fts Iself B .box .er
  | field (p : Nat) {A : TyC} : fts[p]? = some A → BrArgT fts Iself B (.bvar (fts.length - 1 - p)) A
  | ih (p : Nat) : fts[p]? = some Iself →
      BrArgT fts Iself B (.app (.bvar (fts.length + 1)) (.bvar (fts.length - 1 - p))) B

/-- The typed shape of `recFix`'s branches: the branch of constructor `c` binds the fields of
`c`, and is the minor `q` (skeleton `piN Ds B`) applied to typed arguments. -/
def CaseFixShapeT (T : TEnv) (Γm : List TyC) (I : InductiveId) (ps : List TyC) (B : TyC)
    (brs : List (List BinderName × LBTerm)) : Prop :=
  ∀ (c : Nat) (ns : List BinderName) (b : LBTerm), brs[c]? = some (ns, b) →
    ∃ fts q args Ds, T.sig I ps c = some fts ∧ ns.length = fts.length ∧
      Γm[q]? = some (piN Ds B) ∧ b = mkApps (.bvar (ns.length + 2 + q)) args ∧
      args.length = Ds.length ∧
      ∀ (i : Nat) (t : LBTerm) (D : TyC), args[i]? = some t → Ds[i]? = some D →
        BrArgT fts (.ind I ps) B t D

/-- **A branch of `recFix`'s shape**, at related fields, minors and fixpoints. -/
theorem crt_branch (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hbox : T.rz .er .box) {j q : Nat} {I : InductiveId} {ps : List TyC} {B : TyC}
    {Γm fts Ds : List TyC} {args xs ys vs ws : List LBTerm} {v w fL fR : LBTerm}
    (hxl : xs.length = fts.length) (hyl : ys.length = fts.length)
    (hcxy : ∀ (i : Nat) (l r : LBTerm), xs[i]? = some l → ys[i]? = some r → CV fl lenv l r)
    (hxy : ∀ (i : Nat) (A : TyC) (l r : LBTerm), fts[i]? = some A → xs[i]? = some l →
      ys[i]? = some r → VRT fl lenv T j A l r)
    (hvw : SRT fl lenv T Γm j vs ws)
    (hcv : closedn 0 v = true) (hcw : closedn 0 w = true)
    (hF : CV fl lenv fL fR) (hFr : VRT fl lenv T j (.pi (.ind I ps) B) fL fR)
    (hq : Γm[q]? = some (piN Ds B)) (hlen : args.length = Ds.length)
    (hargs : ∀ (i : Nat) (t : LBTerm) (D : TyC), args[i]? = some t → Ds[i]? = some D →
      BrArgT fts (.ind I ps) B t D) :
    CRT fl lenv T j B (substl (xs.reverse ++ v :: fL :: vs) (mkApps (.bvar (fts.length + 2 + q)) args))
      (substl (ys.reverse ++ w :: fR :: ws) (mkApps (.bvar (fts.length + 2 + q)) args)) := by
  obtain ⟨cv, cw⟩ := srt_closed hvw
  have cx : ∀ t ∈ xs, closedn 0 t = true := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    exact (hcxy i _ ys[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))).1
  have cy : ∀ t ∈ ys, closedn 0 t = true := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    exact (hcxy i xs[i] _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)).2.1
  have cL : ∀ t ∈ xs.reverse ++ v :: fL :: vs, closedn 0 t = true := by
    intro t ht; simp only [List.mem_append, List.mem_reverse, List.mem_cons] at ht
    rcases ht with h | rfl | rfl | h
    exacts [cx t h, hcv, hF.1, cv t h]
  have cR : ∀ t ∈ ys.reverse ++ w :: fR :: ws, closedn 0 t = true := by
    intro t ht; simp only [List.mem_append, List.mem_reverse, List.mem_cons] at ht
    rcases ht with h | rfl | rfl | h
    exacts [cy t h, hcw, hF.2.1, cw t h]
  have hqv : q < vs.length := by have := (List.getElem?_eq_some_iff.mp hq).1; rw [hvw.1]; exact this
  have hqw : q < ws.length := by have := (List.getElem?_eq_some_iff.mp hq).1; rw [hvw.2.1]; exact this
  obtain ⟨hcvq, hrq⟩ := hvw.2.2 q _ vs[q] ws[q] hq (List.getElem?_eq_getElem hqv)
    (List.getElem?_eq_getElem hqw)
  rw [substl_mkApps, substl_mkApps]
  have eL : substl (xs.reverse ++ v :: fL :: vs) (.bvar (fts.length + 2 + q)) = vs[q] :=
    substl_bvar_of cL (by rw [Nat.add_assoc, idx_minor hxl, Nat.add_comm]; simp)
  have eR : substl (ys.reverse ++ w :: fR :: ws) (.bvar (fts.length + 2 + q)) = ws[q] :=
    substl_bvar_of cR (by rw [Nat.add_assoc, idx_minor hyl, Nat.add_comm]; simp)
  rw [eL, eR]
  refine crt_mkApps hcl hfl (As := Ds) (by simp [hlen]) (by simp [hlen]) ?_
    (crt_of_vrt hcvq.2.2.1 hcvq.2.2.2 hrq)
  intro i D a a' hD ha ha'
  rw [List.getElem?_map] at ha ha'
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp ha'
  rw [ht] at ht'; cases ht'
  cases hargs i t D ht hD with
  | box =>
    simp only [substl_box]
    refine ⟨rfl, rfl, crt_of_vrt (.atom rfl) (.atom rfl) ?_⟩
    rw [vrt_eq]; exact .er rfl (.atom rfl) hbox
  | @field p A hA =>
    have hp : p < fts.length := (List.getElem?_eq_some_iff.mp hA).1
    have ex : xs[p]? = some xs[p] := List.getElem?_eq_getElem (by omega)
    have ey : ys[p]? = some ys[p] := List.getElem?_eq_getElem (by omega)
    rw [substl_bvar_of cL (by rw [idx_field hxl hp]; exact ex),
      substl_bvar_of cR (by rw [idx_field hyl hp]; exact ey)]
    have hc := hcxy p _ _ ex ey
    exact ⟨hc.1, hc.2.1, crt_of_vrt hc.2.2.1 hc.2.2.2 (hxy p D _ _ hA ex ey)⟩
  | ih p hA =>
    have hp : p < fts.length := (List.getElem?_eq_some_iff.mp hA).1
    have ex : xs[p]? = some xs[p] := List.getElem?_eq_getElem (by omega)
    have ey : ys[p]? = some ys[p] := List.getElem?_eq_getElem (by omega)
    have e₁ : substl (xs.reverse ++ v :: fL :: vs) (.bvar (fts.length + 1)) = fL :=
      substl_bvar_of cL (by rw [idx_minor hxl 1]; rfl)
    have e₂ : substl (ys.reverse ++ w :: fR :: ws) (.bvar (fts.length + 1)) = fR :=
      substl_bvar_of cR (by rw [idx_minor hyl 1]; rfl)
    rw [substl_app, substl_app, e₁, e₂, substl_bvar_of cL (by rw [idx_field hxl hp]; exact ex),
      substl_bvar_of cR (by rw [idx_field hyl hp]; exact ey)]
    have hc := hcxy p _ _ ex ey
    refine ⟨by simp [closedn, hF.1, hc.1], by simp [closedn, hF.2.1, hc.2.1], ?_⟩
    exact crt_app hcl hfl hc.1 hc.2.1 (crt_of_vrt hF.2.2.1 hF.2.2.2 hFr)
      (crt_of_vrt hc.2.2.1 hc.2.2.2 (hxy p _ _ _ hA ex ey))

/-- **The typed `FixRel` for a fixpoint of a `case`**, against itself. -/
theorem ort_caseFix (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hbox : T.rz .er .box) {Γm : List TyC} {pars : Nat} {I : InductiveId} {ps : List TyC}
    {B : TyC} {nm na : BinderName} {brs : List (List BinderName × LBTerm)}
    (hshape : CaseFixShapeT T Γm I ps B brs)
    (hcF : closedn Γm.length (caseFix nm na I pars brs) = true)
    (hrz : ∀ k σl σr, SRT fl lenv T Γm k σl σr →
      T.rz (.pi (.ind I ps) B) (substl σr (caseFix nm na I pars brs))) :
    ORT fl lenv T Γm (.pi (.ind I ps) B) (caseFix nm na I pars brs) (caseFix nm na I pars brs) := by
  refine ⟨hcF, hcF, fun k σl σr hσ => ?_⟩
  have hrz' := hrz k σl σr hσ
  obtain ⟨cl, cr⟩ := srt_closed hσ
  have hcm := inst_closed cl hσ.1 hcF
  have hcm' := inst_closed cr hσ.2.1 hcF
  unfold caseFix at hcF hcm hcm' hrz' ⊢
  rw [substl_fix1] at hcm hcm' hrz' ⊢
  rw [substl_fix1]
  simp only [substlK_lambda] at hcm hcm' hrz' ⊢
  refine crt_of_vrt (.atom rfl) (.atom rfl) ?_
  refine vrt_fixK k (by simp [cunfoldFix]; rfl) (by simp [cunfoldFix]; rfl) hcm hcm' hrz' ?_ k
    (Nat.le_refl _)
  intro j hjk IH va wa hcv hr
  simp only [fixSubst, List.length_singleton, List.range_one, List.reverse_singleton,
    List.map_singleton, substl_lambda]
  refine crt_beta hcv.2.2.1 hcv.2.2.2 ?_
  rw [csubst_substl1 hcv.1 _ _ (by simpa using hcm), csubst_substl1 hcv.2.1 _ _ (by simpa using hcm')]
  rw [substl_substlK _ σl _ 2 rfl (by simp [hcv.1, hcm]) cl,
    substl_substlK _ σr _ 2 rfl (by simp [hcv.2.1, hcm']) cr]
  rw [substl_case, substl_case, substl_bvar_of (by simp [hcv.1, hcm]; exact cl) rfl,
    substl_bvar_of (by simp [hcv.2.1, hcm']; exact cr) rfl]
  refine crt_case hfl (crt_of_vrt hcv.2.2.1 hcv.2.2.2 hr) ?_
  intro c brr fts hbr hsig
  rw [substlB_eq, List.getElem?_map] at hbr
  obtain ⟨⟨ns, b⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp hbr
  refine ⟨?brl, ?hb1, ?hb2, ?hb3⟩
  case hb1 => rw [substlB_eq, List.getElem?_map, hb, Option.map_some]
  case hb2 => rfl
  intro j' hj' ls rs hls hrs hcvs hrels
  obtain ⟨fts', q, args, Ds, hsig', hns, hq, rfl, hlen, hargs⟩ := hshape c ns b hb
  rw [hsig] at hsig'; cases hsig'
  have cx : ∀ t ∈ ls.reverse, closedn 0 t = true := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp ht)
    exact (hcvs i _ rs[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))).1
  have cy : ∀ t ∈ rs.reverse, closedn 0 t = true := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp ht)
    exact (hcvs i ls[i] _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)).2.1
  simp only
  rw [substl_substlK _ _ _ _ (by simp [hls, hns]) cx (by simp [hcv.1, hcm]; exact cl),
    substl_substlK _ _ _ _ (by simp [hrs, hns]) cy (by simp [hcv.2.1, hcm']; exact cr)]
  rw [hns]
  exact crt_branch hcl hfl hbox hls hrs hcvs (fun i A l r hA hl hr' => vrt_mono (hrels i A l r hA hl hr') (Nat.le_refl _))
    (srt_mono hσ (by omega)) hcv.1 hcv.2.1 ⟨hcm, hcm', .atom rfl, .atom rfl⟩ (IH j' hj') hq hlen hargs

end NaturalModel.EraseSim4
