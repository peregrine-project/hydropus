import Hydropus.Univ.PartialFund

/-!
# Fixpoints, calls and constructors over a set of judgements, as in `Er/Gen/Cases.lean`
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean EraseProof
open NaturalModel.Struct3 (Val ν0 kleene CompR compR_app compR_mono compR_val compR_fwd ProofOracle OracleOK val_box)
open NaturalModel.SetModel.Real (RParams Ev substl_app substl_box substl_bvar substl_closed)

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.E4 Pm.NaturalModel.Struct3.SK
open _root_.NaturalModel.E4.Gen (Cx CxWF Mark AllowG Typed ctorTerm rl rl_get rl_closed length_rl cxWF_over cxWF_bind cxWF_bindFix mkApps_concat
  ofFn_snoc' fixDefs substl_fixDefs val_fix ev_fixDefs_call ev_fix_part closednD_iff closedn_lams' forall2_ofFn' ev_mkApps_congr ev_ctorTerm)
open _root_.NaturalModel.E4 (Names zpat)

variable {ζ : Sigs} {L : Type} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)} {J : Judg ζ}
  {R : Measure M L}

/-- **The theorem on recursion**, over `J`. -/
theorem compJ_fix (hE : EnvWF E) (HJ : JSound E H J) (hfl : ρ.fl = defaultFlags) {m n : ℕ} {C : Cx ζ L m n} (hC : CxWF E C)
    {γ : Fin n → M.Obj} {w : Fin m → LBTerm} (hσ : RSubJ E H S R C γ w) {Ns : ℕ} (f : Fin Ns → Expr ζ 0 m) (k ra : Fin Ns → ℕ)
    (Δ : (i : Fin Ns) → Ctx ζ 0 n (n + k i)) (B : (i : Fin Ns) → Expr ζ 0 (n + k i)) (l : Fin Ns → Level 0) (lab : L)
    (prm : List (Expr ζ 0 n)) (tb : Fin Ns → LBTerm) (hfJ : ∀ i, J C.Γ ((f i).subst C.s) ((f i).subst C.s) ((Δ i).pi (B i)))
    (hΔ : ∀ i, TeleJ J C.Γ (Δ i)) (hB : ∀ i, J (C.Γ ++ Δ i) (B i) (B i) (.sort (l i))) (hl0 : ∀ i, (l i).eval ν0 ≠ 0)
    (hprm : ∀ p ∈ prm, Typed E C.Γ p) (hra : ∀ i, ra i < k i) (hcl : ∀ i, closedn (m + Ns + k i) (tb i) = true)
    (hwf : WellFounded (R lab (prm.map fun p => den E M H ν0 C.Γ p γ)))
    (hb : ∀ i, CxWF E (C.fixBody lab prm f k Δ i) → RealP E H S (PJ E H S R (C.fixBody lab prm f k Δ i)) (C.Γ ++ Δ i)
      (((f i).subst C.s).applyBound (k i)) (B i) (tb i)) (i₀ : Fin Ns) :
    Comp S (M.decode (den E M H ν0 C.Γ ((Δ i₀).pi (B i₀)) γ)) (den E M H ν0 C.Γ ((f i₀).subst C.s) γ)
      (substl (rl w) (.fix (fixDefs k ra tb) i₀.val)) := by
  have hΓ := hC.ctx
  have hγ := hσ.1
  have hw : ∀ v, Val ρ (w v) := fun v => (hσ.2.2 v).1
  have hf := fun i => HJ.defeq (hfJ i)
  have hok : ∀ i, E[C.Γ ++ Δ i] ⊢ ok := fun i => HJ.tele_ok hΓ (hfJ i)
  have hl := fun i => HJ.defeq (hB i)
  have hsem : ∀ i, SemTele E M H ν0 C.Γ (Δ i) := fun i => (hΔ i).sem HJ (hok i)
  have hdec : ∀ i, M.decode (den E M H ν0 C.Γ ((Δ i).pi (B i)) γ) = piLv E M H ν0 C.Γ (Δ i) ((l i).eval ν0) γ fun tv =>
      M.decodeAt ((l i).eval ν0) (den E M H ν0 (C.Γ ++ Δ i) (B i) (Fin.append γ tv)) := fun i =>
    decode_den_pi hE (Δ i) (hok i) (hsem i) (hl i) (HJ.val (hok i) (hB i)) hγ
  have hmem := fun i => (HJ.snd (hfJ i) hΓ γ hγ).2
  simp only [hdec] at hmem
  -- the fixpoints are values
  have hvf : ∀ j : Fin Ns, Val ρ (substl (rl w) (.fix (fixDefs k ra tb) j.val)) := fun j => by
    have hc : closedn 0 (substl (rl w) (.fix (fixDefs k ra tb) j.val)) = true := by
      refine TargetLift.closedn_substl _ _ 0 (rl_closed hw) ?_
      rw [Nat.zero_add, length_rl]
      simp only [closedn]
      refine closednD_iff.2 fun d hd => ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      simp only [closedn_lams', _root_.NaturalModel.E4.Gen.fixDefs, List.length_ofFn]
      exact hcl j
    rw [substl_fixDefs] at hc ⊢
    exact val_fix hc
  -- the context of a body
  have hwk : ∀ i e, Typed E C.Γ e → Typed E (C.Γ ++ Δ i) (e.wkN (k i)) := fun i e ⟨T, h⟩ => ⟨_, h.wkN⟩
  have hvar : ∀ i (a : Fin (k i)), Typed E (C.Γ ++ Δ i) (.var (Fin.natAdd n a)) := fun i a => ⟨_, (hok i).var _⟩
  have hCi : ∀ i, CxWF E (C.fixBody lab prm f k Δ i) := fun i => by
    refine cxWF_bind (cxWF_bindFix (cxWF_over hC (hok i) (hwk i)) (fun j => hwk i _ ⟨_, hf j⟩) fun j => ⟨fun p hp => ?_, fun p hp => ?_⟩)
      (hvar i)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hwk i _ (hprm q hq)
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp; exact hvar i a
  -- all full calls compute, by induction on the measure
  have claim : ∀ c : ℕ × List M.Obj, ∀ i tv ws, c = (i.val, List.ofFn tv) → RelTeleL E M H ν0 ρ S C.Γ γ (k i) (Δ i) tv ws →
      Comp S ⟨(l i).eval ν0, M.decodeAt ((l i).eval ν0) (den E M H ν0 (C.Γ ++ Δ i) (B i) (Fin.append γ tv))⟩
        (appChain (den E M H ν0 C.Γ ((f i).subst C.s) γ) tv)
        (mkApps (substl (rl w) (.fix (fixDefs k ra tb) i.val)) (List.ofFn ws)) := by
    intro c
    induction c using hwf.induction with
    | _ c ih =>
    rintro i tv ws rfl hR
    have hγ' := ctxVal_of_relTeleL hγ hR
    have hdw : ∀ e, Typed E C.Γ e → den E M H ν0 (C.Γ ++ Δ i) (e.wkN (k i)) (Fin.append γ tv) = den E M H ν0 C.Γ e γ :=
      fun e ⟨T, h⟩ => den_wkN hE h γ (Δ i) (hok i) tv
    have hprm' : (prm.map fun e => e.wkN (k i)).map (fun p => den E M H ν0 (C.Γ ++ Δ i) p (Fin.append γ tv)) =
        prm.map fun p => den E M H ν0 C.Γ p γ := by rw [List.map_map]; exact List.map_congr_left fun p hp => hdw p (hprm p hp)
    have hcur : (List.ofFn fun a : Fin (k i) => (Expr.var (Fin.natAdd n a) : Expr ζ 0 (n + k i))).map
        (fun p => den E M H ν0 (C.Γ ++ Δ i) p (Fin.append γ tv)) = List.ofFn tv := by simp [List.map_ofFn, Function.comp_def, den_var]
    have hS1 : RSubJ E H S R (C.fixBody lab prm f k Δ i) (Fin.append γ tv)
        (Fin.append (Fin.append w fun j : Fin Ns => substl (rl w) (.fix (fixDefs k ra tb) j.val)) ws) := by
      refine rsubJ_bind (rsubJ_bindFix (rsubJ_over hC hdw hγ' hσ) fun j => ⟨hvf j, _, by
        show M.Mem (den E M H ν0 (C.Γ ++ Δ i) _ (Fin.append γ tv)) _
        rw [hdw _ ⟨_, hf j⟩]; exact hmem j, ?_⟩) fun a => ⟨relTeleL_closed hR a, ?_⟩
      · simp only [VarJ]
        show ApL S (k j) _ _ (den E M H ν0 (C.Γ ++ Δ i) _ (Fin.append γ tv)) _
        rw [hdw _ ⟨_, hf j⟩]
        refine apL_tele hE (Δ j) (hok j) (hsem j) (hl0 j) hγ _ (hmem j) fun tv' ws' hR' hlt => ?_
        refine ih _ ?_ j tv' ws' rfl hR'
        rw [← hprm', ← hcur]
        exact hlt
      · obtain ⟨T, -, hx⟩ := relTeleL_var hE hR (hok i) a
        refine ⟨M.decode (den E M H ν0 (C.Γ ++ Δ i) T (Fin.append γ tv)), ?_⟩
        show S.RelO _ (den E M H ν0 (C.Γ ++ Δ i) (.var (Fin.natAdd n a)) (Fin.append γ tv)) _
        rw [den_var, Fin.append_right]
        exact hx
    have h1 := hb i (hCi i) _ _ ⟨_, rfl, hS1⟩
    rw [den_applyBound hE (Δ i) (hok i) (hl i) (hf i), HJ.decode (hok i) hγ' (hB i)] at h1
    exact compR_fwd (fun r hr => ev_fixDefs_call hfl hw hcl i (hra i) (relTeleL_closed hR) hr) h1
  -- from full calls to the `Π`-type
  rw [hdec i₀]
  refine compR_val ρ (hvf i₀) ((relO_piLv_iff hE (Δ i₀) (hok i₀) (hsem i₀) (hl0 i₀) hγ _ (hmem i₀) _).2
    (piRelL_of_full (hvf i₀) (Δ i₀) (fun j hj ws hws => ?_) fun tv ws hR => claim _ i₀ tv ws rfl hR))
  rw [substl_fixDefs]
  refine ev_fix_part hfl (fun j => ?_) i₀ hj hws
  have hc := (hvf j).2
  rw [substl_fixDefs] at hc
  simp only [closedn] at hc
  have := closednD_iff.1 hc _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  simpa only [closedn_lams', _root_.NaturalModel.E4.Gen.fixDefs, List.length_ofFn, Nat.zero_add] using this

/-- **The use of `ApL` at an application with its judgements in `J`.** -/
theorem apLJ_use (hE : EnvWF E) (HJ : JSound E H J) {pf : ProofOracle ζ} (hpf : OracleOK E pf) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) {f : Expr ζ 0 n} {A : M.Ty} (hA : M.Mem (den E M H ν0 Γ f γ) A) {t : LBTerm} {k : ℕ}
    {as : Fin k → Expr ζ 0 n} {T : Expr ζ 0 n} (hs : SpineJ J Γ f as T) :
    ∀ {ta : Fin k → LBTerm} {Q : List M.Obj → M.Ty → M.Obj → LBTerm → Prop}, pf Γ (f.apps as) = false →
      ApL S k Q A (den E M H ν0 Γ f γ) t →
      (∀ a T', J Γ (as a) (as a) T' → Comp S (M.decode (den E M H ν0 Γ T' γ)) (den E M H ν0 Γ (as a) γ) (ta a)) →
      ∃ vs : Fin k → LBTerm, (∀ a, Ev ρ (ta a) (vs a)) ∧ Q (List.ofFn fun a => den E M H ν0 Γ (as a) γ)
        (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (f.apps as) γ) (mkApps t (List.ofFn vs)) := by
  induction hs with
  | @nil as T hT =>
    intro ta Q _ hQ _
    refine ⟨Fin.elim0, fun a => a.elim0, ?_⟩
    rw [Expr.apps_zero, ← ty_unique hA (HJ.snd hT hΓ γ hγ).2]
    exact hQ
  | @snoc k as t₁ T t' hs ha₁ hT ih =>
    intro ta Q hp hQ ha
    -- the judgement of the function part
    have hg : J Γ (f.apps fun a => as a.castSucc) (f.apps fun a => as a.castSucc) (.forallE t₁ t') := by
      generalize Expr.forallE t₁ t' = Tg at hs
      cases hs <;> assumption
    have hm := (HJ.snd hT hΓ γ hγ).2
    rw [Expr.apps_last] at hp hm ⊢
    obtain ⟨lπ, hπ⟩ := (HJ.defeq hg).regular
    obtain ⟨l₁, l₂, hd, hcod, hπl⟩ := hπ.forallE_ty_inv
    have hl₂ : l₂.eval ν0 ≠ 0 := fun h0 => Bool.false_ne_true (hp.symm.trans
      ((hpf _ _ _ _ hΓ (Defeq.app (HJ.defeq hg) (HJ.defeq ha₁)) (hcod.inst_congr (HJ.defeq ha₁))).2 h0))
    have hp' : pf Γ (f.apps fun a => as a.castSucc) = false := by
      by_contra h
      exact _root_.Metalean.StructSemantics.ModelCore.imax_ne_zero hl₂
        ((Level.eval_imax ..).symm.trans ((hpf _ _ _ _ hΓ (HJ.defeq hg) (.forallEDF hd hcod hcod)).1 (by simpa using h)))
    obtain ⟨vs, hvs, h1⟩ := ih hp' (apL_succ.1 hQ) fun a T' h => ha a.castSucc T' h
    have CA := ha (Fin.last k) _ ha₁
    obtain ⟨wa, hwa⟩ := CA.1
    obtain ⟨hva, x, hx, hrx⟩ := CA.2 wa hwa
    have hm2 := mem_app_forallE hE (hΓ.snoc ⟨_, hd⟩) hcod (HJ.snd hg hΓ γ hγ).2 rfl x
    rw [den_forallE_eq hE (hΓ.snoc ⟨_, hd⟩) hcod, M.decode_tyVal] at h1
    have h2 := h1 _ _ _ hl₂ rfl x wa hva hrx
    refine ⟨Fin.snoc (α := fun _ => LBTerm) vs wa, fun a => ?_, ?_⟩
    · cases a using Fin.lastCases <;> simp [hwa, hvs]
    rw [den_app, ← hx] at hm
    rw [ofFn_snoc', mkApps_concat, List.ofFn_succ_last, den_app, ← hx, ty_unique hm hm2]
    exact h2

/-- The value of a variable of the scope. -/
theorem substl_rl_var {m : ℕ} {w : Fin m → LBTerm} (hw : ∀ v, Val ρ (w v)) (v : Fin m) : substl (rl w) (.bvar (m - 1 - v.val)) = w v := by
  rw [substl_bvar _ _ (rl_closed hw) (by have := v.isLt; rw [length_rl]; omega), rl_get]

/-- **A constructor**, over `J`. -/
theorem compJ_ctor {N : Names ζ} {A : AllowG ζ} (HL : HeadJ E H S J N A) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν0 Γ γ) {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 n)
    (recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 n) (T : Expr ζ 0 n) (tf : Fin (ι.ctors si c).nfields → LBTerm)
    (tr : Fin (ι.ctors si c).nrecFields → LBTerm) (tq : Fin (N.ctor η si.val c.val).npars → LBTerm) (hA : A.ctor η (zpat ls))
    (ht : J Γ (.ctor η si c ls ps fds recFds) (.ctor η si c ls ps fds recFds) T) (hq : ∀ p, ∃ A y, Comp S A y (tq p))
    (hf : ∀ f, ∃ A, Comp S A (den E M H ν0 Γ (fds f) γ) (tf f)) (hr : ∀ f, ∃ A, Comp S A (den E M H ν0 Γ (recFds f) γ) (tr f)) :
    Comp S (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (.ctor η si c ls ps fds recFds) γ)
      (ctorTerm (N.ctor η si.val c.val) (List.ofFn tq) (List.ofFn tf ++ List.ofFn tr)) := by
  have key : ∀ {o : M.Obj} {t : LBTerm}, (∃ A, Comp S A o t) → ∃ v, Ev ρ t v ∧ Val ρ v ∧ ∃ A, S.RelO A o v := fun ⟨A, C⟩ => by
    obtain ⟨v, hv⟩ := C.1
    exact ⟨v, hv, (C.2 v hv).1, A, (C.2 v hv).2⟩
  choose qA qy hq using hq
  choose qv hqv using fun p => key ⟨_, hq p⟩
  choose fv hfv using fun f => key (hf f)
  choose rv hrv using fun f => key (hr f)
  obtain ⟨b, cd, hd, hn, -⟩ := HL.decl.ctor η si c (zpat ls) (.inl hA)
  have hqall : ∀ v ∈ List.ofFn qv, Val ρ v := fun v h => by obtain ⟨p, rfl⟩ := List.mem_ofFn.mp h; exact (hqv p).2.1
  have hev := ev_ctorTerm HL.decl.fl hd hn (forall2_ofFn' fun p => (hqv p).1) hqall (by simp)
    (List.rel_append (forall2_ofFn' fun f => (hfv f).1) (forall2_ofFn' fun f => (hrv f).1)) (by grind)
  have hrel := HL.ctor hΓ hγ η si c ls ps fds recFds T (List.ofFn qv) fv rv hA ht (by simp) hqall (fun f => (hfv f).2) fun f => (hrv f).2
  exact ⟨⟨_, hev.1⟩, fun r hr => by rw [Ev.det hr hev.1]; exact ⟨hev.2, hrel⟩⟩

end Pm.NaturalModel.E4.Gen
