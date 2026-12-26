import NaturalModel.Struct3.SK.GenPropSelf

/-!
# Propositional subsingletons with recursive fields of positive arity into other sorts

A propositional block whose sorts have at most one constructor, with propositional fields, whose
recursive fields into other sorts go down a rank (of any arity): the induction hypothesis of a
field of arity `a` into the sort `t` is realised by `λ y₁ … y_a. RSv … t ms`, a value whose body
is the erased recursor at `t`. The erased minor premises are lifted by `a` under the binders
(`lbLift a 0`), so that the erasure commutes with closing substitutions (`substl_RSv`), and
after the substitution they are closed, so the abstraction is a closed value: this needs closed
erasures (`Ep.Closed`, `erS_closed`), and the certificate is `HeadOCc`, which assumes that the
extended erasure is closed; `openCasesX_of_headOCc` assembles `OpenCasesX` from such
certificates for a closed erasure.

* `rec_claimV`, `real_recrV`, `headOC_V`;
* instance: `mutual P₁ (A : Prop) : Prop | mk (h : A → P₂ A); P₂ (A : Prop) : Prop | base end`
  (`OCPV`, `OCPVM`), erased by `EpPV` (closed): `P₁.rec m₁ m₂ h ↦ m₁ □ (λ y. m₂)` (`RSv_PV`).
  The feature (a recursive field of positive arity into another sort) needs two sorts, so the
  block is not a subsingleton (`pvBlock_not_subsingleton`, `Inductive.Subsingleton` requires one
  sort, as Lean's kernel) and its recursors eliminate exactly into `Prop`
  (`pvBlock_recAllowed_iff`); the one-sort case with a field of positive arity into its own sort
  and large elimination is `paBlock` (`GenPropSelf.lean`).
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof CategoryTheory
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.SK (PiRelL RelTeleL relO_piLv_iff piRelL_mono piRelL_app piRelL_lams
  relTeleL_closed)
open NaturalModel.Struct3 (fields_none comp_appBoxes_none rctx_closed rctx_len erS_closed
  ErExtendsP OCAt openCasesX_of_OCAt)

universe u

/-! ## Certificates under closedness -/

section certC

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) {ζ : Sigs}

/-- **The certificate of the head `θ` over the extensions whose erasure is closed**: `OCAt` holds
for `θ` in every well-formed extension of `E` with a sound head semantics and a closed erasure. -/
def HeadOCc (E : Env ζ) (H : HeadSem ζ M) (Ep : ErParams ζ) {sig : Sig} (θ : Head ζ sig) : Prop :=
  ∀ {ζ' : Sigs} (E' : Env ζ') (H' : HeadSem ζ' M) (Ep' : ErParams ζ') (A' : Allow ζ')
    (pre : E.as ⟶ E'.as), H.ExtendsP pre.sigs H' → ErExtendsP pre.sigs Ep Ep' → Ep'.Closed →
    EnvWF E' → HeadSound E' M H' ν0 → OCAt S E' H' Ep' (canonPf E') A' (θ.map pre.sigs)

variable {S}

theorem headOCc_of_headOC {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} {sig : Sig}
    {θ : Head ζ sig} (h : NaturalModel.Struct3.HeadOC S E H Ep θ) : HeadOCc S E H Ep θ :=
  fun E' H' Ep' A' pre hX hEp _ hE HS => h E' H' Ep' A' pre hX hEp hE HS

/-- **`OpenCasesX` of an environment with a closed erasure from certificates under closedness.** -/
theorem openCasesX_of_headOCc {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} (hE : EnvWF E)
    (HS : HeadSound E M H ν0) (hc : Ep.Closed) (h : ∀ {sig : Sig} (θ : Head ζ sig), HeadOCc S E H Ep θ)
    (A : Allow ζ) : OpenCasesX E H S Ep (canonPf E) A :=
  openCasesX_of_OCAt S E H Ep _ A fun θ =>
    h θ E H Ep A (𝟙 E.as) (HeadSem.ExtendsP.refl H) (ErExtendsP.refl Ep) hc hE HS

/-- **Certificates under closedness move along `E.snoc entry`.** -/
theorem headOCc_there {sig₁ : Sig} {E : Env ζ} {entry : Entry ζ sig₁} {H : HeadSem ζ M}
    {H₂ : HeadSem (ζ.snoc sig₁) M} {Ep : ErParams ζ} {Ep₂ : ErParams (ζ.snoc sig₁)}
    (hX : H.Extends H₂) (hEp : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep₂) {sig : Sig}
    {θ : Head ζ sig} (h : HeadOCc S E H Ep θ) : HeadOCc S (E.snoc entry) H₂ Ep₂ θ.there := by
  intro ζ' E' H' Ep' A' pre hX' hEp' hc' hE' HS'
  have C := h E' H' Ep' A' (NaturalModel.Struct3.preStep pre)
    (NaturalModel.Struct3.extendsP_trans_step pre hX hX')
    (NaturalModel.Struct3.erExtendsP_trans_step pre hEp hEp') hc' hE' HS'
  rw [NaturalModel.Struct3.sigs_trans_step, NaturalModel.Struct3.map_trans_step] at C
  exact C

end certC

/-! ## The erasure -/

/-- **The erased recursor**: as `RSg`, with `λ y₁ … y_a. RSv … t ms'` for a recursive field of
arity `a` into another sort `t`, `ms'` the minor premises lifted by `a`. -/
def RSv {ns : Nat} (Ns : Fin ns → Nat) {N : Nat} (fl : (s : Fin ns) → Fin (Ns s) → Fin N)
    (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (tg : (c : Fin N) → Fin (j c) → Fin ns) :
    Nat → Fin ns → List LBTerm → LBTerm
  | 0, _, _ => .box
  | n + 1, s, ms =>
    if h : 0 < Ns s then
      mkApps (ms.getD (fl s ⟨0, h⟩) .box)
        (List.ofFn (fun _ : Fin (k (fl s ⟨0, h⟩)) => LBTerm.box) ++
          List.ofFn (fun _ : Fin (j (fl s ⟨0, h⟩)) => LBTerm.box) ++
          List.ofFn (fun i => if tg (fl s ⟨0, h⟩) i = s then lams (ar (fl s ⟨0, h⟩) i) .box
            else lams (ar (fl s ⟨0, h⟩) i) (RSv Ns fl k j ar tg n (tg (fl s ⟨0, h⟩) i)
              (ms.map (lbLift (ar (fl s ⟨0, h⟩) i) 0)))))
    else .box

theorem csubst_mkAppsV (t : LBTerm) (k : Nat) : ∀ (f : LBTerm) (as : List LBTerm),
    csubst t k (mkApps f as) = mkApps (csubst t k f) (as.map (csubst t k))
  | _, List.nil => rfl
  | f, a :: as => by
    show csubst t k (mkApps (.app f a) as) = _
    rw [csubst_mkAppsV t k (.app f a) as]
    rfl

theorem csubst_lamsV (y : LBTerm) : ∀ (n k : Nat) (b : LBTerm),
    csubst y k (lams n b) = lams n (csubst y (k + n) b)
  | 0, _, _ => rfl
  | n + 1, k, b => by
    show LBTerm.lambda _ (csubst y (k + 1) (lams n b)) = .lambda _ _
    rw [csubst_lamsV y n (k + 1) b, Nat.add_assoc, Nat.add_comm 1 n]

theorem closedn_RSv {ns : Nat} (Ns : Fin ns → Nat) {N : Nat} (fl : (s : Fin ns) → Fin (Ns s) → Fin N)
    (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (tg : (c : Fin N) → Fin (j c) → Fin ns) :
    ∀ {ms : List LBTerm} {d : Nat}, (∀ w ∈ ms, closedn d w = true) → ∀ (n : Nat) (s : Fin ns),
    closedn d (RSv Ns fl k j ar tg n s ms) = true
  | _, _, _, 0, _ => rfl
  | ms, d, hms, n + 1, s => by
    unfold RSv
    split
    · refine NatI.closedn_mkApps' ?_ fun a ha => ?_
      · rw [List.getD_eq_getElem?_getD]
        cases h : ms[(fl s ⟨0, by omega⟩).val]? with
        | none => rfl
        | some w => exact hms w (List.mem_of_getElem? h)
      · simp only [List.mem_append, List.mem_ofFn] at ha
        rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
        · rfl
        · rfl
        · split
          · exact closedn_lams_box _ _
          · refine closedn_lamsJ _ d ?_
            refine closedn_RSv Ns fl k j ar tg (fun w hw => ?_) n _
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
            exact TargetLift.closedn_lbLift _ x d 0 (hms x hx) (Nat.zero_le _)
    · rfl

/-- A closed term substituted at `K` commutes with `RSv`. -/
theorem csubst_RSv {ns : Nat} (Ns : Fin ns → Nat) {N : Nat} (fl : (s : Fin ns) → Fin (Ns s) → Fin N)
    (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (tg : (c : Fin N) → Fin (j c) → Fin ns)
    {u : LBTerm} (hu : closedn 0 u = true) : ∀ (n : Nat) (K : Nat) (s : Fin ns) (ms : List LBTerm),
    csubst u K (RSv Ns fl k j ar tg n s ms) = RSv Ns fl k j ar tg n s (ms.map (csubst u K))
  | 0, _, _, _ => rfl
  | n + 1, K, s, ms => by
    unfold RSv
    split
    · rw [csubst_mkAppsV, List.map_append, List.map_append, List.map_ofFn,
        List.map_ofFn, List.map_ofFn]
      congr 1
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases ms[(fl s ⟨0, by omega⟩).val]? with
        | none => rfl
        | some w => rfl
      · congr 1
        refine congrArg List.ofFn (funext fun i => ?_)
        simp only [Function.comp_apply]
        split_ifs
        · rw [csubst_lamsV]; rfl
        · rw [csubst_lamsV, csubst_RSv Ns fl k j ar tg hu n, List.map_map, List.map_map]
          congr 2
          refine List.map_congr_left fun w _ => ?_
          exact TargetLift.csubst_lbLift hu _ w K 0 (Nat.zero_le _)
    · rfl

/-- Closing substitutions commute with `RSv`. -/
theorem substl_RSv {ns : Nat} (Ns : Fin ns → Nat) {N : Nat} (fl : (s : Fin ns) → Fin (Ns s) → Fin N)
    (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (tg : (c : Fin N) → Fin (j c) → Fin ns) :
    ∀ {σ : List LBTerm}, (∀ u ∈ σ, closedn 0 u = true) → ∀ (n : Nat) (s : Fin ns) (ms : List LBTerm),
    substl σ (RSv Ns fl k j ar tg n s ms) = RSv Ns fl k j ar tg n s (ms.map (substl σ))
  | List.nil, _, _, _, ms => by
    rw [List.map_id'' (f := substl List.nil) (fun _ => rfl) ms]
    rfl
  | u :: σ, hσ, n, s, ms => by
    show substl σ (csubst u 0 (RSv Ns fl k j ar tg n s ms)) = _
    rw [csubst_RSv Ns fl k j ar tg (hσ u (.head _)), substl_RSv Ns fl k j ar tg
      (fun x hx => hσ x (.tail _ hx)), List.map_map]
    rfl

section claim

variable {M : StructModel.{u}} {ρ : RParams} (S' : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)
variable {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}
  {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg)}
  (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
    (blockSem Sm (recrVal Sm) E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
  (HS : HeadSound E M H ν0)
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
include hX hE hE₀ HS HS₀

set_option maxHeartbeats 4000000 in
/-- **The erased recursor of a propositional subsingleton along trees**: at a tree of the sort
`s`, `RSv` with fuel above the rank of `s`, applied to closed realizers of the minor premises,
realises the value of the recursor. -/
theorem rec_claimV (hNs : ∀ s, Ns s ≤ 1) (rk : Fin ns → Nat)
    (hrk : ∀ s (c : Fin (Ns s)) i, tg (fl s c) i ≠ s → rk (tg (fl s c) i) < rk s)
    (hfl : ∀ s c f, ((I₀.ctors s c).ordinary f).level = .zero)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {ls : Fin nl → Level 0} {l : Level 0} (hl : l.eval ν0 ≠ 0)
    (h0 : I₀.level.eval (fun i => (ls i).eval ν0) = 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin ns → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ)
    (minsv : (s : Fin ns) → Fin (Ns s) → M.Obj) (msσ : List LBTerm)
    (hmsc : ∀ w ∈ msσ, closedn 0 w = true)
    (hcase : Block.CaseOK E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) Sm
      (motiveFam (l.eval ν0) fun t => den E M H ν0 Γ (ms t) γ) minsv)
    (hvs : ∀ s c, CompR ρ (S'.RelO (M.decode (den E M H ν0 Γ
        ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c) γ))
        (minsv s c)) (msσ.getD (fl s c) .box)) :
    ∀ (x : IdxSet M (genSigX nl np ns Ns ni N fl k j ar tg))
      (t : Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) x)
      (m : Nat), rk x.1 < m →
      CompR ρ (S'.RelO (M.decode (M.app (appChain (den E M H ν0 Γ (ms x.1) γ) x.2)
          (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) Sm
            x t)))
        (Block.recVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) Sm
          (l.eval ν0) minsv x t))
        (RSv Ns fl k j ar tg m x.1 msσ) := by
  intro x t
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have ihps : ∀ p, Sound E M H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env M H ν0 hE HS (hps p) hΓ γ hγ
  have ihms : ∀ t, Sound E M H ν0 Γ (ms t) (ms t)
      ((E.get (Head.here.map pre.sigs)).block.motiveType (Head.here.map pre.sigs) ls ps l t) :=
    fun t γ hγ => soundness_env M H ν0 hE HS (hms t) hΓ γ hγ
  have hS0 : ∀ k', I₀.level.eval (fun i => (ls i).eval ν0) = k' + 1 → ∀ x,
      Sm.Small k' (Metalean.StructSemantics.Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E M H ν0 Γ (ps p) γ) x) := by
    intro k' hk'; rw [h0] at hk'; exact absurd hk' (by omega)
  have hval0 : ∀ x (t : Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) x),
      Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) Sm x t
        = none := by
    intro x t; unfold Block.treeVal; rw [h0]
  induction t with
  | sup x a ch ih =>
    intro m hm
    obtain ⟨s, iv⟩ := x
    obtain ⟨c, fv, hF, htgt⟩ := a
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hc : c.val < Ns s := c.isLt
    have hpos : 0 < Ns s := by omega
    have hceq : c = ⟨0, hpos⟩ := Fin.ext (by have := hNs s; show c.val = 0; omega)
    have hRS : RSv Ns fl k j ar tg (m' + 1) s msσ = mkApps (msσ.getD (fl s c) .box)
        (List.ofFn (fun _ : Fin (k (fl s c)) => LBTerm.box) ++
          List.ofFn (fun _ : Fin (j (fl s c)) => LBTerm.box) ++
          List.ofFn (fun i => if tg (fl s c) i = s then lams (ar (fl s c) i) .box
            else lams (ar (fl s c) i) (RSv Ns fl k j ar tg m' (tg (fl s c) i)
              (msσ.map (lbLift (ar (fl s c) i) 0))))) := by
      subst hceq; rw [RSv, dite_eq_left hpos]
    show CompR ρ _ (RSv Ns fl k j ar tg (m' + 1) s msσ)
    rw [hRS]
    have happ := Block.appChain_recFieldVals hE₀' hI₀ (HS₀ _) hS0 ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ ch
    set rv := Block.recFieldVals E₀ M H₀ I₀
      (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ)
      Sm ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ ch with hrv
    set ihv := Block.ihVals E₀ M H₀ I₀
      (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ)
      (l.eval ν0) ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩
      (fun b => Block.recVal E₀ M H₀ I₀
        (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ)
        Sm (l.eval ν0) minsv _ (ch b)) with hihv
    set calls : Fin (j (fl s c)) → LBTerm := fun i => if tg (fl s c) i = s then
      lams (ar (fl s c) i) .box else lams (ar (fl s c) i) (RSv Ns fl k j ar tg m' (tg (fl s c) i)
        (msσ.map (lbLift (ar (fl s c) i) 0))) with hcalls
    -- the typings of the case telescope in three stages
    have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele
      (η := Head.here.map pre.sigs) hps) hΓ
    have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
    have hΓ₃ := (hB.caseTele (s := s) (c := c) hΓ hps hms).appendCtxWF hΓ
    have hct := caseType_typed pre hX hE hE₀ hΓ (s := s) (c := c) hps hms
    rw [Inductive.caseTele, ← Tele.append_assoc] at hΓ₃ hct
    obtain ⟨l3, hT3, hl3⟩ := pi_typed_ne (ν := ν0) hΓ₃ hct hl
    rw [Ctor.fieldTele, ← Tele.append_assoc] at hΓ₂ hΓ₃ hct hT3
    obtain ⟨l2, hT2, hl2⟩ := pi_typed_ne (ν := ν0) hΓ₂ hT3 hl3
    -- stage 1: the ordinary fields, propositions, applied to boxes
    have hpi : (E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c =
        Ctx.pi (Ctx.pi (Ctx.pi ((E.get (Head.here.map pre.sigs)).block.caseType
          (Head.here.map pre.sigs) ls ps ms s c)
          (((E.get (Head.here.map pre.sigs)).block.ctors s c).ihTele ls ps ms))
          (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k (fl s c)))
            (Expr.boundVars n (k (fl s c)) 0) _ le_rfl))
          (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
            (Head.here.map pre.sigs) ls ps) := by
      unfold Inductive.caseFnType Inductive.caseTele Ctor.fieldTele
      simp only [Ctx.pi, Tele.foldr_append]
    have hW0 := hvs s c
    rw [hpi] at hW0
    have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hF
    have hfn := fields_none hE₀' hI₀ (HS₀ _) (hfl s c) hF
    have C1 := comp_appBoxes_none (S := S') hE HS
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) hΓ₁ hT2 hl2 hfn hγf hW0
    rw [appBoxes_eq_appWs] at C1
    -- stage 2: the recursive fields, proofs, realised by boxes
    have hRr : RelTeleC E M H ρ S'
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
          (Head.here.map pre.sigs) ls ps) (Fin.append γ fv) (j (fl s c))
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k (fl s c)))
            (Expr.boundVars n (k (fl s c)) 0) _ le_rfl) rv (fun _ => .box) := by
      refine NaturalModel.Struct3.SK.relTeleC_ofTypes hE hΓ₁ (Fin.append γ fv) _
        (fun f => recFieldTypes_typed pre hX hE hE₀ hΓ hps f) rv _ fun f => ?_
      refine compR_val ρ (val_box ρ) ?_
      rw [decode_recEntry pre hX hE hE₀ HS₀ hΓ hps ihps hγ hF f]
      refine (S'.relO_zero ?_ _).2
        (Block.recFieldVals_mem hE₀' hI₀ (HS₀ _) hS0 ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ ch f)
      exact piLv_level_zero _ _ _ h0
    have hγ₂ := ctxVal_of_relTeleC hγf hRr
    have C2 := comp_appTeleC hE HS hRr hΓ₂ hT3 hl3 hγ₂ C1
    -- stage 3: the induction hypotheses, realised by the erased recursor at the target sorts
    have hγ₂f : CtxVal E M H ν0
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele (Head.here.map pre.sigs) ls ps)
        (Fin.append (Fin.append γ fv) rv) := by
      rw [Ctor.fieldTele, ← Tele.append_assoc]; exact hγ₂
    have hmemR : ∀ (f : Fin (j (fl s c))) tv (htv : CtxVal E₀ M H₀
        (fun i => (ls i).eval ν0) (Metalean.StructSemantics.Block.fieldCtx I₀ s c ++
          ((I₀.ctors s c).recursive f).tele) (Fin.append (Fin.append
            (fun p => den E M H ν0 Γ (ps p) γ) fv) tv)),
        M.Mem
          (Block.recVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) Sm
            (l.eval ν0) minsv _ (ch ⟨f, tv, htv⟩))
          ⟨l.eval ν0, motiveFam (l.eval ν0)
            (fun t => den E M H ν0 Γ (ms t) γ)
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv)
            (appChain (rv f) tv)⟩ := by
      intro f tv htv
      have h := Block.recVal_mem hE₀' hI₀ (HS₀ _) hS0 hcase _ (ch ⟨f, tv, htv⟩)
      rw [← happ ⟨f, tv, htv⟩] at h
      exact h
    have hRih : RelTeleC E M H ρ S'
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
          (Head.here.map pre.sigs) ls ps ++
          ((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k (fl s c)))
            (Expr.boundVars n (k (fl s c)) 0) _ le_rfl) (Fin.append (Fin.append γ fv) rv) (j (fl s c))
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).ihTele ls ps ms) ihv calls := by
      have hts := ihTypes_typed pre hX hE hE₀ hΓ hps hms (s := s) (c := c)
      simp only [Ctor.fieldTele, ← Tele.append_assoc] at hts
      refine NaturalModel.Struct3.SK.relTeleC_ofTypes hE hΓ₂ _ _ hts ihv calls fun f => ?_
      have hd := decode_ihEntry pre hX hE hE₀ HS₀ hΓ hps ihps hms ihms hγ₂f f
      rw [Ctor.fieldTele, ← Tele.append_assoc] at hd
      rw [hd]
      have hsem := Block.fieldTele_sem hE₀' hI₀ (HS₀ (fun i => (ls i).eval ν0)) s c f
      have hok := Block.fieldTele_ok hI₀ s c f
      have hmemI : M.Mem (ihv f) (piLv E₀ M H₀ (fun i => (ls i).eval ν0)
          (Metalean.StructSemantics.Block.fieldCtx I₀ s c) ((I₀.ctors s c).recursive f).tele (l.eval ν0)
          (Fin.append (fun p => den E M H ν0 Γ (ps p) γ) fv)
          fun tv => motiveFam (l.eval ν0)
            (fun t => den E M H ν0 Γ (ms t) γ)
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv)
            (appChain (rv f) tv)) :=
        mem_lamLv_piLv hE₀' _ hok hsem hF fun tv htv => by
          rw [dite_eq_left htv]; exact hmemR f tv htv
      by_cases hself : tg (fl s c) f = s
      · have hcf : calls f = lams (ar (fl s c) f) .box := by
          simp only [hcalls, hself, ↓reduceIte]
        rw [hcf]
        refine NaturalModel.Struct3.SK.compR_piLv_lams hE₀' _ hok hsem hl hF _ hmemI rfl
          fun tv ws hR => ?_
        exfalso
        have htv := NaturalModel.Struct3.SK.ctxVal_of_relTeleL hF hR
        exact tree_noSelf hNs hE₀' hI₀ (HS₀ _) hfl s c f hself fv hfn tv htv _ (ch ⟨f, tv, htv⟩) hself
      have hrkf := hrk s c f hself
      have hlift : msσ.map (lbLift (ar (fl s c) f) 0) = msσ :=
        (List.map_congr_left (g := id) fun w hw => TargetLift.lbLift_closedn _ w 0 (hmsc w hw)).trans
          (List.map_id msσ)
      have hcl := closedn_RSv Ns fl k j ar tg hmsc m' (tg (fl s c) f)
      have hcf : calls f = lams (ar (fl s c) f) (RSv Ns fl k j ar tg m' (tg (fl s c) f) msσ) := by
        simp only [hcalls, hself, ↓reduceIte, hlift]
      rw [hcf]
      refine NaturalModel.Struct3.SK.compR_piLv_lams hE₀' _ hok hsem hl hF _ hmemI
        (TargetLift.closedn_mono _ 0 _ hcl (Nat.zero_le _)) fun tv ws hR => ?_
      rw [substAll_closed' hcl]
      have htv := NaturalModel.Struct3.SK.ctxVal_of_relTeleL hF hR
      have hm' : rk s < m' + 1 := hm
      have IH := ih ⟨f, tv, htv⟩ m' (lt_of_lt_of_le hrkf (Nat.lt_succ_iff.1 hm'))
      have hap : appChain (ihv f) tv = Block.recVal E₀ M H₀ I₀
          (fun i => (ls i).eval ν0)
          (fun p => den E M H ν0 Γ (ps p) γ) Sm
          (l.eval ν0) minsv _ (ch ⟨f, tv, htv⟩) := by
        show appChain (lamLv _ _ _ _ _ _ _ _ _) tv = _
        rw [appChain_lamLv_sem hE₀' _ hok hsem (fun tv htv => by rw [dite_eq_left htv]; exact hmemR f tv htv)
          tv htv, dite_eq_left htv]
      have hmT : M.Mem (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E M H ν0 Γ (ps p) γ) Sm _ (ch ⟨f, tv, htv⟩))
          (M.decode (Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) Sm
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).1
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).2)) := by
        have ho := Block.treeVal_mem (S := Sm) hS0 _ (ch ⟨f, tv, htv⟩)
        obtain ⟨cc, hcc⟩ := Block.indVal_eq (S := Sm)
          (s := (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).1)
          (iv := (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).2)
          (I := I₀) (E := E₀) (H := H₀) (us := fun i => (ls i).eval ν0)
          (pv := fun p => den E M H ν0 Γ (ps p) γ) fun k' hk' => hS0 k' hk' _
        unfold Block.treeTy at ho
        change M.Mem _ ⟨_, M.decodeAt _ (Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) Sm
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).1
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).2)⟩ at ho
        rw [hcc, M.decodeAt_tyVal'] at ho
        rw [hcc, M.decode_tyVal]
        exact ho
      obtain ⟨cc, hcc⟩ := motive_app_tyVal pre hX hE hE₀ HS₀ hΓ hps ihps (hms _) (ihms _) hγ
        (Block.srcIdx_idxOK hE₀' hI₀ (HS₀ _) fv f tv htv) hmT
      have e1 : motiveFam (l.eval ν0)
          (fun t => den E M H ν0 Γ (ms t) γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv)
          (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) Sm _
            (ch ⟨f, tv, htv⟩)) = cc := by
        refine (congrArg (M.decodeAt (l.eval ν0)) hcc).trans ?_
        exact M.decodeAt_tyVal' _ _
      have e2 : M.decode (M.app
          (appChain (den E M H ν0 Γ (ms (tg (fl s c) f)) γ)
            (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E M H ν0 Γ (ps p) γ) s c fv f tv).2)
          (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E M H ν0 Γ (ps p) γ) Sm _
            (ch ⟨f, tv, htv⟩))) = ⟨l.eval ν0, cc⟩ := by
        erw [hcc, M.decode_tyVal]
      rw [hap, happ ⟨f, tv, htv⟩, e1]
      erw [e2] at IH
      exact IH
    have hγ₃ := ctxVal_of_relTeleC hγ₂ hRih
    have C3 := comp_appTeleC hE HS hRih hΓ₃ hct hl hγ₃ C2
    -- the value of the case body
    have hd := den_caseType pre hX hE hE₀ hΓ hps hms (S := Sm) (ν := ν0) (s := s) (c := c)
      γ fv rv ihv
    rw [Inductive.caseTele, ← Tele.append_assoc, Ctor.fieldTele, ← Tele.append_assoc] at hd
    rw [appWs_eq_mkApps, appWs_eq_mkApps, appWs_eq_mkApps, ← mkApps_appendR, ← mkApps_appendR,
      ← List.append_assoc] at C3
    have htv := Block.ctorVal_recFieldVals hS0 ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ ch happ
    refine compR_mono _ (fun w hw => ?_) C3
    convert hw using 3
    · rw [hd, ← htv]
      show _ = M.app (appChain _ (Block.tgt E₀
        M H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E M H ν0 Γ (ps p) γ) s c fv)) _
      exact congrArg (fun z => M.app
        (appChain (den E M H ν0 Γ (ms s) γ) z) _) htgt.symm
    · rw [← appChain_append (minsv s c) fv rv, ← appChain_append (minsv s c) (Fin.append fv rv) ihv]
      rfl


end claim

section recr

variable {M : StructModel.{u}} {ρ : RParams} {S' : AsmStruct M (kleene.{u} ρ)} {Sm : SmallModelK M}
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} {pf : ProofOracle ζ}

set_option maxHeartbeats 2000000 in
/-- **The recursor of a propositional subsingleton with recursive fields of any arity, into other
sorts down a rank, at an assignment where its level is `0`**, for a closed erasure, is realised by
`RSv` with fuel above the ranks, applied to the erased minor premises in the flat order. -/
theorem real_recrV {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    {η : Head ζ (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))}
    (law : FlatLaw ns Ns N fl) (hNs : ∀ s, Ns s ≤ 1) (rk : Fin ns → Nat)
    (hrk : ∀ s (c : Fin (Ns s)) i, tg (fl s c) i ≠ s → rk (tg (fl s c) i) < rk s) (F : Nat) (hF : ∀ s, rk s < F)
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hOK : BlockOK Sm (recrVal Sm) E H η)
    (hfl : ∀ s c f, (((E.get η).block.ctors s c).ordinary f).level = .zero)
    (hEp : ∀ (s : Fin ns) (xs : List LBTerm) (t : LBTerm), Ep.recr η s xs t = RSv Ns fl k j ar tg F s xs)
    (hc : Ep.Closed)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ns}
    {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin ns → Expr ζ 0 n}
    {mins : (s : Fin ns) → Fin (Ns s) → Expr ζ 0 n}
    {is : Fin (ni s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    (h0' : Level.eval (fun i => (ls i).eval ν0) (E.get η).block.level = 0)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' ≡ .recr η s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (ihmins : ∀ s c, Real E H S' Ep pf Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c)) :
    Real E H S' Ep pf Γ (.recr η s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hres hl
  have hp : pf Γ (.recr η s ls l ps' ms' mins' is' maj') = false := by
    simpa using (hpf Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hOK
  have hblk : (E.get (Head.here.map pre.sigs)).block = (I₀.map stepP).map pre.sigs := by
    rw [Env.get_map]; rfl
  have hfl₀ : ∀ s c f, ((I₀.ctors s c).ordinary f).level = .zero := fun s c f => by
    have h := hfl s c f; rw [hblk] at h; exact h
  have h0 : Level.eval (fun i => (ls i).eval ν0) I₀.level = 0 := by rw [hblk] at h0'; exact h0'
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  rw [erS, boxIf_of_not hp, hEp, substl_RSv Ns fl k j ar tg (rctx_closed hσ)]
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change M.Mem _ (M.decode (Block.indVal E₀ M H₀ I₀ _ _ Sm s _)) at hmem
  simp only [Block.indVal, h0] at hmem
  rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨hnone, hne⟩ := hmem
  have hne : Nonempty (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) ⟨s, fun i => den E M H ν0 Γ (is i) γ⟩) := hne
  have hrec : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) γ =
      recrVal Sm ζ₀ E₀ H₀ _ I₀ s (fun i => (ls i).eval ν0) (l.eval ν0)
        (fun p => den E M H ν0 Γ (ps p) γ) (fun t => den E M H ν0 Γ (ms t) γ)
        (fun t c => den E M H ν0 Γ (mins t c) γ) (fun i => den E M H ν0 Γ (is i) γ)
        (den E M H ν0 Γ maj γ) := by
    rw [den_recr, hX.recr Head.here]; rfl
  unfold recrVal at hrec
  simp only [h0, hne, ↓reduceDIte] at hrec
  revert hrec
  generalize Classical.choice hne = t
  intro hrec
  have ihps : ∀ p, Sound E M H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env M H ν0 hE HS (hps p) hΓ γ hγ
  have ihms : ∀ t, Sound E M H ν0 Γ (ms t) (ms t)
      ((E.get (Head.here.map pre.sigs)).block.motiveType (Head.here.map pre.sigs) ls ps l t) :=
    fun t γ hγ => soundness_env M H ν0 hE HS (hms t) hΓ γ hγ
  have hmv : (fun s c => den E M H ν0 Γ (mins s c) γ) =
      fun s c => den E M H ν0 Γ (mins' s c) γ := by
    funext s c
    exact (snd hE HS hΓ (hmins' s c) hγ).1.symm
  have hcase := NaturalModel.Struct3.SK.caseRule Sm pre hX hE hE₀ HS₀ ν0 hΓ hps hms
    (fun s c => (hmins' s c).right) ihps ihms
    (fun s c γ hγ => soundness_env M H ν0 hE HS (hmins' s c).right hΓ γ hγ) γ hγ
  rw [hmv] at hcase
  have hvs : ∀ s c, CompR ρ (S'.RelO (M.decode (den E M H ν0 Γ
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c) γ))
      (den E M H ν0 Γ (mins' s c) γ))
      ((List.map (substl σ) (List.flatten (List.ofFn fun s => List.ofFn fun c =>
        erS Ep pf Γ (mins' s c)))).getD (fl s c) .box) := by
    intro s c
    rw [law.flatten, List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [Function.comp_apply, Fin.is_lt, ↓reduceDIte, Option.getD_some]
    rw [law.right s c]
    exact ihmins s c γ σ hσ
  have hmsc : ∀ w ∈ List.map (substl σ) (List.flatten (List.ofFn fun s => List.ofFn fun c =>
      erS Ep pf Γ (mins' s c))), closedn 0 w = true := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.1 hx
    obtain ⟨s', rfl⟩ := List.mem_ofFn.1 hL
    obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hxL
    refine TargetLift.closedn_substl σ _ 0 (rctx_closed hσ) ?_
    rw [Nat.zero_add, rctx_len hσ]
    exact erS_closed hc Γ _
  have C := rec_claimV S' Sm pre hX hE hE₀ HS HS₀ hNs rk hrk hfl₀ hΓ hl h0 hps hms hγ
    (fun s c => den E M H ν0 Γ (mins' s c) γ) _ hmsc hcase hvs _ t F (hF s)
  have hv : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) Sm
        (l.eval ν0) (fun s c => den E M H ν0 Γ (mins' s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, hrec, hmv]
  have hval0 : Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) Sm _ t = none := by
    unfold Block.treeVal; rw [h0]
  have hres' : den E M H ν0 Γ (Inductive.motiveResult (ms s) is maj) γ =
      M.app (appChain (den E M H ν0 Γ (ms s) γ) (fun i => den E M H ν0 Γ (is i) γ))
        (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E M H ν0 Γ (ps p) γ) Sm _ t) := by
    rw [hval0, ← hnone]
    simp only [Inductive.motiveResult, den_app, den_apps]
  show CompR ρ _ _
  rw [hv, hres']
  exact C

end recr

/-! ## The certificate -/

section certV

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- **The certificate under closedness of the head of a propositional block of `genSigX`** with
at most one constructor per sort and propositional fields, whose recursor at the sort `s` is erased
to `RSv` with fuel `F` above the ranks (`hEp`): recursive fields into the own sort of any arity,
into other sorts of any arity going down the rank. -/
theorem headOC_V {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    (law : FlatLaw ns Ns N fl) (hNs : ∀ s, Ns s ≤ 1) (rk : Fin ns → Nat)
    (hrk : ∀ s (c : Fin (Ns s)) i, tg (fl s c) i ≠ s → rk (tg (fl s c) i) < rk s) (F : Nat) (hF : ∀ s, rk s < F)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
    (I : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg)) (hlev : I.level = .zero)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {Ep : ErParams (ζ₀.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))}
    (hEp : ∀ (s : Fin ns) (xs : List LBTerm) (t : LBTerm),
      Ep.recr Head.here s xs t = RSv Ns fl k j ar tg F s xs) :
    HeadOCc S (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg)) (blockSem Sm (recrVal Sm) E₀ H₀ I))
      Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp' hc' hE' HS'
  have hOK : BlockOK Sm (recrVal Sm) E' H' (Head.here.map pre.sigs) :=
    ⟨_, E₀, H₀, I, pre, rfl, hX, hE₀, HS₀⟩
  have hlev' : (E'.get (Head.here.map pre.sigs)).block.level = .zero := by
    rw [block_of_pre pre]; exact hlev
  have hfl' : ∀ s c f, (((E'.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).level = .zero :=
    fun s c f => by rw [block_of_pre pre]; exact hfl s c f
  have hEpr : ∀ (s : Fin ns) (xs : List LBTerm) (t : LBTerm),
      Ep'.recr (Head.here.map pre.sigs) s xs t = RSv Ns fl k j ar tg F s xs :=
    fun s xs t => (hEp'.recr _ s xs t).trans (hEp s xs t)
  have h0 : ∀ ls : Fin nl → Level 0,
      Level.eval (fun i => (ls i).eval ν0) (E'.get (Head.here.map pre.sigs)).block.level = 0 :=
    fun ls => by rw [hlev']; rfl
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _ _ _ hΓ
    obtain ⟨l, hT⟩ := Defeq.regular hd
    obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
    have hl : l.eval ν0 = 0 := by
      rw [TypeEq.sort_inj hE' hΓ hTs, hlev']; rfl
    exact ⟨fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.left hT hl,
      fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.right hT hl⟩
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ _ hΓ
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, humins, -⟩
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
    · exact real_recrV law hNs rk hrk F hF hE' HS' (canonPf_ok hE') hOK hfl' hEpr hc' hΓ
        (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left (h0 ls) hd.left
        (fun s c => (hmins s c).left) (fun s c => (ihmins s c hΓ).1 (humins s c))
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
    · exact real_recrV law hNs rk hrk F hF hE' HS' (canonPf_ok hE') hOK hfl' hEpr hc' hΓ
        (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left (h0 ls) hd.symm
        (fun s c => (hmins s c).symm) (fun s c => (ihmins s c hΓ).2 (humins s c))

end certV


/-! ## Instance: `P₁ (A : Prop) | mk (h : A → P₂ A)` mutual with `P₂ (A : Prop) | base` -/

abbrev pvSig : IndSig := genSigX 0 1 2 (fun _ => 1) (fun _ => 0) 2 flPQ (fun _ => 0) jPQ
  (fun _ _ => 1) (fun _ _ => 1)

/-- `mutual P₁ (A : Prop) : Prop | mk (h : A → P₂ A); P₂ (A : Prop) : Prop | base end`: a
recursive field of arity `1` into the other sort. -/
@[reducible] def pvBlock {ζ : Sigs} : Inductive ζ pvSig where
  params := #t[.sort .zero]
  indices _ := .nil
  level := .zero
  ctors _ _ :=
    { ordinary := fun f => f.elim0
      recursive := fun _ => ⟨#t[.var 0], fun i => i.elim0⟩
      targetIndices := fun i => i.elim0 }

theorem pvBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (pvBlock (ζ := ζ)) := by
  have h1 : E[(#t[.sort .zero] : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  refine ⟨.snoc .nil ⟨_, trivial, .sortDF⟩, fun _ => .nil, fun s c => ?_⟩
  exact ⟨fun f => f.elim0, fun _ => ⟨.snoc .nil ⟨_, fun ν => by simp, varGetL h1 0 rfl⟩,
    fun i => i.elim0⟩, fun i => i.elim0⟩

/-- `P₁`, `P₂` is not a syntactic subsingleton: it has two sorts. -/
theorem pvBlock_not_subsingleton : ¬ (pvBlock (ζ := Sigs.nil)).Subsingleton :=
  fun h => absurd h.single (by decide)

/-- **The recursors of `P₁`, `P₂` eliminate exactly into `Prop`**, as Lean's kernel allows for this
mutual block of propositions. -/
theorem pvBlock_recAllowed_iff {ℓ : Nat} (ls : Fin 0 → Level ℓ) (l : Level ℓ) :
    (pvBlock (ζ := Sigs.nil)).RecAllowed l ↔ ∀ ν, l.eval ν = 0 := by
  constructor
  · rintro (h | rfl)
    · exfalso
      rcases h with h | h
      · exact pvBlock_not_subsingleton h
      · have := h (fun _ => 0)
        simp [Level.one] at this
    · intro ν
      rfl
  · intro h
    exact .inr (Level.ext fun ν => by simpa using h ν)

/-- The erasure: constructors to `□`, the recursor at `s` to `RSv` with fuel `2`. -/
def EpPV : ErParams (Sigs.nil.snoc (.inductive pvSig)) where
  cst _ := .box
  ctor _ _ _ _ := .box
  recr _ s ms _ := if h : s < 2 then
      RSv (fun _ => 1) flPQ (fun _ => 0) jPQ (fun _ _ => 1) (fun _ _ => 1) 2 ⟨s, h⟩ ms
    else .box

theorem EpPV_closed : EpPV.Closed where
  cst _ := rfl
  ctor _ _ _ _ _ _ := rfl
  recr _ s _ _ _ hms _ := by
    show closedn _ (if h : s < 2 then _ else _) = true
    split
    · exact closedn_RSv _ _ _ _ _ _ hms _ _
    · rfl

/-- The erased recursors of `P₁`, `P₂` (kernel computation): `P₁.rec m₁ m₂ h ↦ m₁ □ (λ y. m₂)`
(`m₂` lifted under the binder), `P₂.rec m₁ m₂ h ↦ m₂`. -/
theorem RSv_PV (m₁ m₂ : LBTerm) :
    EpPV.recr Head.here 0 (m₁ :: m₂ :: List.nil) .box =
        mkApps m₁ (.box :: lams 1 (mkApps (lbLift 1 0 m₂) List.nil) :: List.nil) ∧
      EpPV.recr Head.here 1 (m₁ :: m₂ :: List.nil) .box = mkApps m₂ List.nil :=
  ⟨rfl, rfl⟩

section instV

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- **`OpenCasesX` for `P₁`, `P₂`**, every `A`. -/
theorem OCPV (A : Allow (Sigs.nil.snoc (.inductive pvSig)))
    (HS : HeadSound (Env.nil.snoc (.inductive (pvBlock (ζ := Sigs.nil)))) M
      ((HeadSem.trivial .nil M).snoc (sig := .inductive pvSig)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) pvBlock)) ν0)
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound Env.nil M (HeadSem.trivial .nil M) ν) :
    OpenCasesX (Env.nil.snoc (.inductive (pvBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil M).snoc (sig := .inductive pvSig)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) pvBlock)) S EpPV
      (canonPf (Env.nil.snoc (.inductive (pvBlock (ζ := Sigs.nil))))) A := by
  refine openCasesX_of_headOCc (.snoc .nil (.inductive (pvBlock_wf _))) HS EpPV_closed
    (fun θ => ?_) A
  cases θ with
  | here =>
    refine headOC_V S Sm lawPQ (fun _ => le_rfl) ![1, 0] (fun s c i _ => ?_) 2
      (fun s => by fin_cases s <;> decide) pvBlock rfl (fun _ _ f => f.elim0)
      (.snoc .nil (.inductive (pvBlock_wf _))) HS₀ (fun s xs t => ?_)
    · fin_cases s
      · decide
      · exact i.elim0
    · show (if h : s.val < 2 then _ else _) = _
      rw [dite_eq_left s.isLt]
  | there θ => exact nomatch θ

end instV

section modelV

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (ρ : RParams)
  (W : TreeRelK (MR hm hi ρ) LBTerm)

/-- **`OpenCasesX` for `P₁`, `P₂` in the model `MR`**, every relation family and `A`. -/
theorem OCPVM (A : Allow (Sigs.nil.snoc (.inductive pvSig))) :
    OpenCasesX (Env.nil.snoc (.inductive (pvBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil (MR hm hi ρ)).snoc (sig := .inductive pvSig)
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) Env.nil (HeadSem.trivial .nil _) pvBlock))
      (SR hm hi ρ) EpPV (canonPf (Env.nil.snoc (.inductive (pvBlock (ζ := Sigs.nil))))) A :=
  OCPV (SR hm hi ρ) (SKX hm hi W) A
    (headSound_of_ok (.snoc .nil (.inductive (pvBlock_wf _)))
      ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ))
        (Ind := structInterpK (SKX hm hi W))).ind.ok (.snoc .nil (.inductive (pvBlock_wf _)))) ν0)
    (fun ν => headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi
      (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ)) (Ind := structInterpK (SKX hm hi W))).ok .nil) ν)

end modelV

end NaturalModel.Struct3.SK.GP
