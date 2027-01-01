import NaturalModel.Er.Gen.FixSem
import NaturalModel.Norm.Norm2SelRecr
import Asm.Nat.Laws

/-!
# The new cases of the fundamental theorem: `fix`, calls, constructors, `case`

* `comp_fix`: **the theorem on recursion**. If every body, with the members of the fixpoint marked,
  realises the member applied to its variables, the emitted fixpoint realises the member. The proof is
  a well-founded induction on the member and the values of the arguments.
* `comp_recCall`: a call through a marked variable.
* `comp_ctor`, `comp_cas`: a constructor and a `case`, from `HeadLaws`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK (RelTeleL ctxVal_of_relTeleL relTeleL_closed relO_piLv_iff)
open NaturalModel.Struct3.SK.GP (lams)
open NaturalModel.LBEvalFuel (substlAt)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {L : Type} {R : Measure M L}

/-! ## Substitution -/

theorem subst_wkN {m n : Nat} (s : Subst ζ 0 m n) (k : Nat) (e : Expr ζ 0 m) :
    e.subst (fun v => (s v).wkN k) = (e.subst s).wkN k := by
  rw [Expr.wkN_eq_subst, Expr.subst_subst]
  congr 1
  funext v
  exact Expr.wkN_eq_subst _ _

theorem var_wk {n : Nat} (v : Fin n) : (Expr.var v : Expr ζ 0 n).wk = .var v.castSucc := by
  simp [Expr.wk]

theorem wkN_var {n : Nat} (v : Fin n) : ∀ k : Nat,
    (Expr.var v : Expr ζ 0 n).wkN k = .var (Fin.castAdd k v)
  | 0 => rfl
  | k + 1 => by
    show ((Expr.var v : Expr ζ 0 n).wkN k).wk = _
    rw [wkN_var v k]
    exact var_wk _

theorem fixBody_subst {m n Ns : Nat} (C : Cx ζ L m n) (lab : L) (prm : List (Expr ζ 0 n))
    (f : Fin Ns → Expr ζ 0 m) (k : Fin Ns → Nat) (Δ : (i : Fin Ns) → Ctx ζ 0 n (n + k i))
    (i : Fin Ns) : (((f i).wkN Ns).applyBound (k i)).subst (C.fixBody lab prm f k Δ i).s =
      ((f i).subst C.s).applyBound (k i) := by
  rw [Expr.applyBound_eq_apps, Expr.subst_apps, Expr.applyBound_eq_apps]
  simp only [Cx.fixBody, Cx.bind, Cx.bindFix, Cx.over]
  rw [Expr.wkN_subst_append, Expr.wkN_subst_append, subst_wkN]
  congr 1
  funext a
  show Fin.append _ _ (Fin.natAdd (m + Ns) a) = _
  rw [Fin.append_right]

theorem branch_subst {m n : Nat} (C : Cx ζ L m n) {ι : IndSig} (η : Head ζ (.inductive ι))
    (si : Fin ι.nsorts) (c : Fin (ι.nctors si)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (is : Fin (ι.nindices si) → Expr ζ 0 n) (maj : Expr ζ 0 n)
    (ord : List Nat) (e : Expr ζ 0 m) :
    (e.wkN ord.length).subst (C.branch E η si c ls ps is maj ord).s = wkF si c (e.subst C.s) := by
  show (e.wkN ord.length).subst (Fin.append (fun v => wkF si c (C.s v)) _) = _
  rw [Expr.wkN_subst_append]
  unfold wkF
  rw [subst_wkN (fun v => (C.s v).wkN _), subst_wkN]

/-! ## The fixpoint -/

/-- **The theorem on recursion.** -/
theorem comp_fix (hE : EnvWF E) (HS : HeadSound E M H ν0) (hfl : ρ.fl = defaultFlags) {m n : Nat}
    {C : Cx ζ L m n} (hC : CxWF E C) {γ : Fin n → M.Obj} {w : Fin m → LBTerm}
    (hσ : RSubG E H S R C γ w) {Ns : Nat} (f : Fin Ns → Expr ζ 0 m) (k ra : Fin Ns → Nat)
    (Δ : (i : Fin Ns) → Ctx ζ 0 n (n + k i)) (B : (i : Fin Ns) → Expr ζ 0 (n + k i)) (lab : L)
    (prm : List (Expr ζ 0 n)) (tb : Fin Ns → LBTerm)
    (hf : ∀ i, E[C.Γ] ⊢ (f i).subst C.s : (Δ i).pi (B i))
    (hpos : ∀ i l, E[C.Γ ++ Δ i] ⊢ ok → E[C.Γ ++ Δ i] ⊢ B i : .sort l → l.eval ν0 ≠ 0)
    (hprm : ∀ p ∈ prm, Typed E C.Γ p) (hra : ∀ i, ra i < k i)
    (hcl : ∀ i, closedn (m + Ns + k i) (tb i) = true)
    (hwf : WellFounded (R lab (prm.map fun p => den E M H ν0 C.Γ p γ)))
    (hb : ∀ i, CxWF E (C.fixBody lab prm f k Δ i) →
      RealP E H S (PG E H S R (C.fixBody lab prm f k Δ i)) (C.Γ ++ Δ i)
        (((f i).subst C.s).applyBound (k i)) (B i) (tb i)) (i₀ : Fin Ns) :
    Comp S (M.decode (den E M H ν0 C.Γ ((Δ i₀).pi (B i₀)) γ))
      (den E M H ν0 C.Γ ((f i₀).subst C.s) γ) (substl (rl w) (.fix (fixDefs k ra tb) i₀.val)) := by
  have hΓ := hC.ctx
  have hγ := hσ.1
  have hw : ∀ v, Val ρ (w v) := fun v => (hσ.2.2 v).1
  -- the telescopes and the result types
  have hok : ∀ i, E[C.Γ ++ Δ i] ⊢ ok := fun i => by
    obtain ⟨l, hl⟩ := (hf i).regular
    exact (Ctx.pi_isType_inv (Δ i) hΓ hl).1
  have hB : ∀ i, ∃ l, E[C.Γ ++ Δ i] ⊢ B i : .sort l := fun i => by
    obtain ⟨l, hl⟩ := (hf i).regular
    exact (Ctx.pi_isType_inv (Δ i) hΓ hl).2
  choose l hl using hB
  have hl0 : ∀ i, (l i).eval ν0 ≠ 0 := fun i => hpos i _ (hok i) (hl i)
  have hsem : ∀ i, SemTele E M H ν0 C.Γ (Δ i) := fun i =>
    semTele_of_sound hE HS hΓ (NaturalModel.Norm.teleWF_of_append (hok i))
  have hdec : ∀ i, M.decode (den E M H ν0 C.Γ ((Δ i).pi (B i)) γ) =
      piLv E M H ν0 C.Γ (Δ i) ((l i).eval ν0) γ fun tv =>
        M.decodeAt ((l i).eval ν0) (den E M H ν0 (C.Γ ++ Δ i) (B i) (Fin.append γ tv)) := fun i =>
    decode_den_pi hE (Δ i) (hok i) (hsem i) (hl i) (fun δ hδ => by
      have hm := (snd hE HS (hok i) (hl i) hδ).2
      rw [den_sort] at hm
      exact mem_sortVal_iff.1 hm) hγ
  have hmem : ∀ i, M.Mem (den E M H ν0 C.Γ ((f i).subst C.s) γ)
      (piLv E M H ν0 C.Γ (Δ i) ((l i).eval ν0) γ fun tv =>
        M.decodeAt ((l i).eval ν0) (den E M H ν0 (C.Γ ++ Δ i) (B i) (Fin.append γ tv))) := fun i => by
    rw [← hdec i]; exact (snd hE HS hΓ (hf i) hγ).2
  -- the fixpoints are values
  have hvf : ∀ j : Fin Ns, Val ρ (substl (rl w) (.fix (fixDefs k ra tb) j.val)) := fun j => by
    have hc : closedn 0 (substl (rl w) (.fix (fixDefs k ra tb) j.val)) = true := by
      refine TargetLift.closedn_substl _ _ 0 (rl_closed hw) ?_
      rw [Nat.zero_add, length_rl]
      simp only [closedn]
      refine closednD_iff.2 fun d hd => ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      simp only [closedn_lams', fixDefs, List.length_ofFn]
      exact hcl j
    rw [substl_fixDefs] at hc ⊢
    exact val_fix hc
  -- the context of a body
  have hwk : ∀ i e, Typed E C.Γ e → Typed E (C.Γ ++ Δ i) (e.wkN (k i)) := fun i e ⟨T, h⟩ =>
    ⟨_, h.wkN⟩
  have hvar : ∀ i (a : Fin (k i)), Typed E (C.Γ ++ Δ i) (.var (Fin.natAdd n a)) := fun i a =>
    ⟨_, (hok i).var _⟩
  have hCi : ∀ i, CxWF E (C.fixBody lab prm f k Δ i) := fun i => by
    refine cxWF_bind (cxWF_bindFix (cxWF_over hC (hok i) (hwk i)) (fun j => hwk i _ ⟨_, hf j⟩)
      fun j => ⟨fun p hp => ?_, fun p hp => ?_⟩) (hvar i)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hwk i _ (hprm q hq)
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp; exact hvar i a
  -- all full calls compute, by induction on the measure
  have claim : ∀ c : Nat × List M.Obj, ∀ i tv ws, c = (i.val, List.ofFn tv) →
      RelTeleL E M H ν0 ρ S C.Γ γ (k i) (Δ i) tv ws →
      Comp S ⟨(l i).eval ν0, M.decodeAt ((l i).eval ν0)
          (den E M H ν0 (C.Γ ++ Δ i) (B i) (Fin.append γ tv))⟩
        (appChain (den E M H ν0 C.Γ ((f i).subst C.s) γ) tv)
        (mkApps (substl (rl w) (.fix (fixDefs k ra tb) i.val)) (List.ofFn ws)) := by
    intro c
    induction c using hwf.induction with
    | _ c ih =>
    rintro i tv ws rfl hR
    have hγ' := ctxVal_of_relTeleL hγ hR
    have hdw : ∀ e, Typed E C.Γ e → den E M H ν0 (C.Γ ++ Δ i) (e.wkN (k i)) (Fin.append γ tv) =
        den E M H ν0 C.Γ e γ := fun e ⟨T, h⟩ => den_wkN hE h γ (Δ i) (hok i) tv
    have hprm' : (prm.map fun e => e.wkN (k i)).map
        (fun p => den E M H ν0 (C.Γ ++ Δ i) p (Fin.append γ tv)) =
          prm.map fun p => den E M H ν0 C.Γ p γ := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => hdw p (hprm p hp)
    have hcur : (List.ofFn fun a : Fin (k i) => (Expr.var (Fin.natAdd n a) : Expr ζ 0 (n + k i))).map
        (fun p => den E M H ν0 (C.Γ ++ Δ i) p (Fin.append γ tv)) = List.ofFn tv := by
      rw [List.map_ofFn]
      congr 1
      funext a
      simp [den_var]
    have hS1 : RSubG E H S R (C.fixBody lab prm f k Δ i) (Fin.append γ tv)
        (Fin.append (Fin.append w fun j : Fin Ns => substl (rl w) (.fix (fixDefs k ra tb) j.val)) ws) := by
      refine rsubG_bind (rsubG_bindFix (rsubG_over hC (fun e T h => h.wkN) hdw hγ' hσ)
        fun j => ⟨hvf j, _, (hf j).wkN, ?_⟩) fun a => ⟨relTeleL_closed hR a, ?_⟩
      · obtain ⟨lp, hlp⟩ := (hf j).regular
        simp only [VarOK]
        show ApL S (k j) _ (M.decode (den E M H ν0 (C.Γ ++ Δ i) _ (Fin.append γ tv)))
          (den E M H ν0 (C.Γ ++ Δ i) _ (Fin.append γ tv)) _
        rw [hdw _ ⟨_, hlp⟩, hdw _ ⟨_, hf j⟩, hdec j]
        refine apL_tele hE (Δ j) (hok j) (hsem j) (hl0 j) hγ _ (hmem j) fun tv' ws' hR' hlt => ?_
        refine ih _ ?_ j tv' ws' rfl hR'
        have hlt' : R lab ((prm.map fun e => e.wkN (k i)).map
            (fun p => den E M H ν0 (C.Γ ++ Δ i) p (Fin.append γ tv))) (j.val, List.ofFn tv')
            (i.val, (List.ofFn fun a : Fin (k i) => (Expr.var (Fin.natAdd n a) : Expr ζ 0 (n + k i))).map
              (fun p => den E M H ν0 (C.Γ ++ Δ i) p (Fin.append γ tv))) := hlt
        rwa [hprm', hcur] at hlt'
      · obtain ⟨T, hT, hx⟩ := relTeleL_var hE hR (hok i) a
        refine ⟨T, hT, ?_⟩
        show S.RelO _ (den E M H ν0 (C.Γ ++ Δ i) (.var (Fin.natAdd n a)) (Fin.append γ tv)) _
        rw [den_var, Fin.append_right]
        exact hx
    have h1 := hb i (hCi i) _ _ ⟨_, rfl, hS1⟩
    rw [den_applyBound hE (Δ i) (hok i) (hl i) (hf i), decode_of_typ hE HS (hok i) (hl i) hγ'] at h1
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
  simpa only [closedn_lams', fixDefs, List.length_ofFn, Nat.zero_add] using this

/-! ## A call through a marked variable -/

theorem comp_recCall (hE : EnvWF E) (HS : HeadSound E M H ν0) {m n : Nat} {C : Cx ζ L m n}
    (hC : CxWF E C) {γ : Fin n → M.Obj} {w : Fin m → LBTerm} (hσ : RSubG E H S R C γ w) (v : Fin m)
    (μ : Mark ζ L n) (hμ : C.mk v = some μ) {as : Fin μ.nargs → Expr ζ 0 m}
    {tas : Fin μ.nargs → LBTerm} {T : Expr ζ 0 n} {l : Level 0}
    (ht : E[C.Γ] ⊢ ((Expr.var v).apps as).subst C.s : T) (hT : E[C.Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0)
    (hdc : R μ.lab (μ.prm.map fun p => den E M H ν0 C.Γ p γ)
      (μ.mem, (List.ofFn fun a => (as a).subst C.s).map fun p => den E M H ν0 C.Γ p γ)
      (μ.curMem, μ.cur.map fun p => den E M H ν0 C.Γ p γ))
    (ha : ∀ a T', E[C.Γ] ⊢ (as a).subst C.s : T' →
      Comp S (M.decode (den E M H ν0 C.Γ T' γ)) (den E M H ν0 C.Γ ((as a).subst C.s) γ)
        (substl (rl w) (tas a))) :
    Comp S (M.decode (den E M H ν0 C.Γ T γ)) (den E M H ν0 C.Γ (((Expr.var v).apps as).subst C.s) γ)
      (substl (rl w) (mkApps (.bvar (m - 1 - v.val)) (List.ofFn tas))) := by
  have hw : ∀ v, Val ρ (w v) := fun v => (hσ.2.2 v).1
  have hs : ((Expr.var v).apps as).subst C.s = (C.s v).apps fun a => (as a).subst C.s := by
    rw [Expr.subst_apps]; rfl
  rw [hs] at ht ⊢
  obtain ⟨hvv, Tv, hTv, hok⟩ := hσ.2.2 v
  rw [hμ] at hok
  simp only [VarOK] at hok
  obtain ⟨vs, hvs, hQ⟩ := apL_use hE HS hC.ctx hσ.1 hTv ht hT hl hok ha
  have hQ' := hQ (by rwa [List.map_ofFn] at hdc)
  have hlt : m - 1 - v.val < (rl w).length := by have := v.isLt; rw [length_rl]; omega
  rw [AsmNat.substl_mkApps, NaturalModel.SetModel.Real.substl_bvar _ _ (rl_closed hw) hlt, rl_get,
    List.map_ofFn]
  exact compR_fwd (fun r hr => (ev_mkApps_congr (fun _ => Iff.rfl) (forall2_ofFn' hvs) r).2 hr) hQ'

/-! ## Constructors -/

theorem substl_ctorTerm (σ : List LBTerm) (nm : CtorName) (tps args : List LBTerm) :
    substl σ (ctorTerm nm tps args) = ctorTerm nm (tps.map (substl σ)) (args.map (substl σ)) := by
  unfold ctorTerm
  rw [AsmNat.substl_mkApps, NaturalModel.SetModel.Real.substl_closed σ (.construct _ _ _) rfl,
    List.map_append, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases args[i]? with
  | none => exact NaturalModel.SetModel.Real.substl_box σ
  | some b => rfl

theorem comp_ctor {N : Names ζ} {A : AllowG ζ} (HL : HeadLaws E H S N A) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 n)
    (recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 n) (T : Expr ζ 0 n)
    (tf : Fin (ι.ctors si c).nfields → LBTerm) (tr : Fin (ι.ctors si c).nrecFields → LBTerm)
    (tq : Fin (N.ctor η si.val c.val).npars → LBTerm) (hA : A.ctor η (zpat ls))
    (ht : E[Γ] ⊢ .ctor η si c ls ps fds recFds : T)
    (hq : ∀ p, ∃ A y, Comp S A y (tq p))
    (hf : ∀ f T', E[Γ] ⊢ fds f : T' →
      Comp S (M.decode (den E M H ν0 Γ T' γ)) (den E M H ν0 Γ (fds f) γ) (tf f))
    (hr : ∀ f T', E[Γ] ⊢ recFds f : T' →
      Comp S (M.decode (den E M H ν0 Γ T' γ)) (den E M H ν0 Γ (recFds f) γ) (tr f)) :
    Comp S (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (.ctor η si c ls ps fds recFds) γ)
      (ctorTerm (N.ctor η si.val c.val) (List.ofFn tq) (List.ofFn tf ++ List.ofFn tr)) := by
  obtain ⟨_, _, _, _, h1, h2, _, _⟩ := ht.ctor_inv
  have hq' : ∀ p, ∃ v, Ev ρ (tq p) v ∧ Val ρ v := fun p => by
    obtain ⟨A, y, C⟩ := hq p
    obtain ⟨v, hv⟩ := C.1
    exact ⟨v, hv, (C.2 v hv).1⟩
  have hf' : ∀ f, ∃ v, Ev ρ (tf f) v ∧ ∀ T', E[Γ] ⊢ fds f : T' → Val ρ v ∧
      S.RelO (M.decode (den E M H ν0 Γ T' γ)) (den E M H ν0 Γ (fds f) γ) v := fun f => by
    obtain ⟨v, hv⟩ := (hf f _ (h1 f).right).1
    exact ⟨v, hv, fun T' h => (hf f T' h).2 v hv⟩
  have hr' : ∀ f, ∃ v, Ev ρ (tr f) v ∧ ∀ T', E[Γ] ⊢ recFds f : T' → Val ρ v ∧
      S.RelO (M.decode (den E M H ν0 Γ T' γ)) (den E M H ν0 Γ (recFds f) γ) v := fun f => by
    obtain ⟨v, hv⟩ := (hr f _ (h2 f).right).1
    exact ⟨v, hv, fun T' h => (hr f T' h).2 v hv⟩
  choose qv hqv using hq'
  choose fv hfv using hf'
  choose rv hrv using hr'
  obtain ⟨b, cd, hd, hn, -⟩ := HL.decl.ctor η si c (zpat ls) (.inl hA)
  have hqall : ∀ v ∈ List.ofFn qv, Val ρ v := fun v h => by
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp h; exact (hqv p).2
  have hev := ev_ctorTerm HL.decl.fl hd hn (forall2_ofFn' fun p => (hqv p).1) hqall (by simp)
    (List.rel_append (forall2_ofFn' fun f => (hfv f).1) (forall2_ofFn' fun f => (hrv f).1))
    (fun v h => by
      rcases List.mem_append.1 h with h | h <;> obtain ⟨f, rfl⟩ := List.mem_ofFn.mp h
      · exact ((hfv f).2 _ (h1 f).right).1
      · exact ((hrv f).2 _ (h2 f).right).1)
  have hrel := HL.ctor hΓ hγ η si c ls ps fds recFds T (List.ofFn qv) fv rv hA ht (by simp) hqall
    (fun f => (hfv f).2) fun f => (hrv f).2
  exact ⟨⟨_, hev.1⟩, fun r hr => by rw [Ev.det hr hev.1]; exact ⟨hev.2, hrel⟩⟩

/-! ## `case` -/

theorem append_assoc' {n a b : Nat} (Γ : Ctx ζ 0 0 n) (Δ₁ : Ctx ζ 0 n (n + a)) :
    ∀ Δ₂ : Ctx ζ 0 (n + a) (n + a + b), Γ ++ (Δ₁ ++ Δ₂) = (Γ ++ Δ₁) ++ Δ₂ := by
  intro Δ₂
  induction Δ₂ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih => rw [Tele.append_snoc, Tele.append_snoc, Tele.append_snoc, ih]

/-- Two weakenings keep typing and values. -/
theorem wk2 (hE : EnvWF E) {n a b : Nat} {Γ : Ctx ζ 0 0 n} {Δ₁ : Ctx ζ 0 n (n + a)}
    {Δ₂ : Ctx ζ 0 (n + a) (n + a + b)} (hok : E[Γ ++ (Δ₁ ++ Δ₂)] ⊢ ok) {e T : Expr ζ 0 n}
    (h : E[Γ] ⊢ e : T) : (E[Γ ++ (Δ₁ ++ Δ₂)] ⊢ (e.wkN a).wkN b : (T.wkN a).wkN b) ∧
      ∀ (γ : Fin n → M.Obj) (x : Fin a → M.Obj) (y : Fin b → M.Obj),
        den E M H ν0 (Γ ++ (Δ₁ ++ Δ₂)) ((e.wkN a).wkN b) (Fin.append (Fin.append γ x) y) =
          den E M H ν0 Γ e γ := by
  rw [append_assoc'] at hok ⊢
  have hok₁ : E[Γ ++ Δ₁] ⊢ ok := by
    clear h
    induction Δ₂ using Tele.addInduction with
    | nil => exact hok
    | snoc k Δ A ih =>
      rw [Tele.append_snoc] at hok
      cases hok with
      | snoc h1 _ => exact ih h1
  refine ⟨h.wkN.wkN, fun γ x y => ?_⟩
  rw [den_wkN hE h.wkN (Fin.append γ x) Δ₂ hok y, den_wkN hE h γ Δ₁ hok₁ x]

/-- An index into two lists of fields. -/
theorem getD_two (p q j : Nat) :
    (∃ f : Fin p, ∀ (α : Type) (a : Fin p → α) (b : Fin q → α) (d : α),
      (List.ofFn a ++ List.ofFn b).getD j d = a f) ∨
    (∃ f : Fin q, ∀ (α : Type) (a : Fin p → α) (b : Fin q → α) (d : α),
      (List.ofFn a ++ List.ofFn b).getD j d = b f) ∨
    ∀ (α : Type) (a : Fin p → α) (b : Fin q → α) (d : α),
      (List.ofFn a ++ List.ofFn b).getD j d = d := by
  rcases Nat.lt_or_ge j p with h | h
  · refine .inl ⟨⟨j, h⟩, fun α a b d => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rcases Nat.lt_or_ge (j - p) q with h' | h'
    · refine .inr (.inl ⟨⟨j - p, h'⟩, fun α a b d => ?_⟩)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using h)]
      simp [h']
    · refine .inr (.inr fun α a b d => ?_)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using h)]
      simp [h']

/-- **A `case`.** `hb` is the conclusion of the theorem for the branches. -/
theorem comp_cas (hE : EnvWF E) (HS : HeadSound E M H ν0) {N : Names ζ} {A : AllowG ζ}
    (HL : HeadLaws E H S N A) {m n : Nat} {C : Cx ζ L m n} (hC : CxWF E C) {γ : Fin n → M.Obj}
    {w : Fin m → LBTerm} (hσ : RSubG E H S R C γ w) {e maj T : Expr ζ 0 n} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (is : Fin (ι.nindices si) → Expr ζ 0 n) (iid : InductiveId)
    (np : Nat) (tmaj : LBTerm) (brs : List (List BinderName × LBTerm))
    (nms : Fin (ι.nctors si) → List BinderName) (tb : Fin (ι.nctors si) → LBTerm)
    (hA : A.cas η (zpat ls)) (ht : E[C.Γ] ⊢ e : T) (hm : E[C.Γ] ⊢ maj : .ind η si ls ps is)
    (hpos : ∀ l, E[C.Γ] ⊢ .ind η si ls ps is : .sort l → l.eval ν0 ≠ 0)
    (hid : ∀ c : Fin (ι.nctors si),
      (N.ctor η si.val c.val).ind = iid ∧ (N.ctor η si.val c.val).npars = np)
    (hbr : ∀ c, brs[(N.ctor η si.val c.val).tag]? = some (nms c, tb c))
    (hlen : ∀ c, (nms c).length = (N.ctor η si.val c.val).order.length)
    (hmaj : Comp S (M.decode (den E M H ν0 C.Γ (.ind η si ls ps is) γ)) (den E M H ν0 C.Γ maj γ)
      (substl (rl w) tmaj))
    (hb : ∀ c, CxWF E (C.branch E η si c ls ps is maj (N.ctor η si.val c.val).order) →
      E[C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢ wkF si c e : wkF si c T →
      RealP E H S (PG E H S R (C.branch E η si c ls ps is maj (N.ctor η si.val c.val).order))
        (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (wkF si c e) (wkF si c T) (tb c)) :
    Comp S (M.decode (den E M H ν0 C.Γ T γ)) (den E M H ν0 C.Γ e γ)
      (substl (rl w) (.case (iid, np) tmaj brs)) := by
  have hΓ := hC.ctx
  have hw : ∀ v, Val ρ (w v) := fun v => (hσ.2.2 v).1
  obtain ⟨l, hl⟩ := hm.regular
  obtain ⟨lT, hlT⟩ := ht.regular
  have hps := (Defeq.ind_typed hE hl).1
  have hI : InductiveWF E (E.get η).block := (hE.entryWF η).block
  -- the value of the scrutinee is a constructor
  obtain ⟨d, hd⟩ := hmaj.1
  obtain ⟨hvd, hrd⟩ := hmaj.2 d hd
  obtain ⟨c, tps, ws, rs, fv, rv, htl, rfl, hγ', ho, hix, hws, hrs⟩ :=
    HL.caseInv hΓ hσ.1 η si ls ps is l hA hl (hpos l hl) _ d hvd hrd
  have hok : E[C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢ ok :=
    TeleWF.appendCtxWF ((hI.ctors si c).fieldTele rfl hΓ hps) hΓ
  have hwk : ∀ e T, E[C.Γ] ⊢ e : T →
      (E[C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢ wkF si c e : wkF si c T) ∧
      den E M H ν0 (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (wkF si c e)
        (Fin.append (Fin.append γ fv) rv) = den E M H ν0 C.Γ e γ := fun e T h =>
    ⟨(wk2 (M := M) (H := H) hE hok h).1, (wk2 hE hok h).2 γ fv rv⟩
  have hfo := fun f => (hI.ctors si c).fieldOrdinary (η := η) (Γ := C.Γ) (ls := ls) f hps
  have hfr := fun f => (hI.ctors si c).fieldRecursive (η := η) (ls := ls) f hΓ hps
  have hnode : Typed E (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps)
      (fieldNode η si c ls ps) :=
    ⟨_, Defeq.ctor_congr hI (fun p => CtorWF.fieldParams _ p hps) hfo hfr⟩
  -- the fields in the emitted order
  let nm := N.ctor η si.val c.val
  have hfa : ∀ a : Fin nm.order.length,
      Val ρ ((List.ofFn ws ++ List.ofFn rs).getD (nm.order.get a) .box) ∧ ∃ T',
        (E[C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢
          fieldArg si c nm.order a : T') ∧
        S.RelO (M.decode (den E M H ν0 (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) T'
            (Fin.append (Fin.append γ fv) rv)))
          (den E M H ν0 (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps)
            (fieldArg si c nm.order a) (Fin.append (Fin.append γ fv) rv))
          ((List.ofFn ws ++ List.ofFn rs).getD (nm.order.get a) .box) := by
    intro a
    unfold fieldArg
    rcases getD_two (ι.ctors si c).nfields (ι.ctors si c).nrecFields (nm.order.get a) with
      ⟨f, hf⟩ | ⟨f, hf⟩ | hf
    · rw [hf, hf]
      refine ⟨(hws f _ (hfo f)).1, _, hfo f, ?_⟩
      have h1 := (hws f _ (hfo f)).2
      have h2 : den E M H ν0 (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps)
          ((ι.ctors si c).fieldOrdinary f) (Fin.append (Fin.append γ fv) rv) = fv f := by
        unfold CtorSig.fieldOrdinary
        rw [wkN_var, den_var, Fin.append_left, Fin.append_right]
      rw [h2]; exact h1
    · rw [hf, hf]
      refine ⟨(hrs f _ (hfr f)).1, _, hfr f, ?_⟩
      have h1 := (hrs f _ (hfr f)).2
      have h2 : den E M H ν0 (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps)
          ((ι.ctors si c).fieldRecursive f) (Fin.append (Fin.append γ fv) rv) = rv f := by
        unfold CtorSig.fieldRecursive
        rw [den_var, Fin.append_right]
      rw [h2]; exact h1
    · rw [hf, hf]
      have hs : E[C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢
          .sort .zero : .sort (.succ .zero) := .sortDF
      have hm := (snd hE HS hok hs hγ').2
      refine ⟨val_box ρ, _, hs, ?_⟩
      have hD : den E M H ν0 (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps)
          (.sort (.succ .zero)) (Fin.append (Fin.append γ fv) rv) = sortVal M ν0 (.succ .zero) :=
        den_sort ..
      rw [hD, decode_sortVal] at hm ⊢
      exact S.relO_univ.2 ⟨hm, rfl⟩
  have his := (Defeq.ind_typed hE hl).2
  have hnx : ∀ i, Typed E (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps)
      (fieldIndex E η si c ls ps i) := fun i => by
    obtain ⟨_, h⟩ := (Defeq.ctor_congr hI
      (fun p => CtorWF.fieldParams ((E.get η).block.ctors si c) p hps) hfo hfr).regular
    exact ⟨_, (Defeq.ind_typed hE h).2 i⟩
  have hCb : CxWF E (C.branch E η si c ls ps is maj nm.order) := by
    refine cxWF_bind (cxWF_guard (cxWF_guards (cxWF_over hC hok
      fun e ⟨T, h⟩ => ⟨_, (hwk e T h).1⟩) fun p hp => ?_) ⟨_, (hwk _ _ hm).1⟩ hnode) fun a => ?_
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨⟨_, (hwk _ _ (his i)).1⟩, hnx i⟩
    · obtain ⟨-, T', h, -⟩ := hfa a
      exact ⟨T', h⟩
  have hSb : RSubG E H S R (C.branch E η si c ls ps is maj nm.order)
      (Fin.append (Fin.append γ fv) rv)
      (Fin.append w fun a => (List.ofFn ws ++ List.ofFn rs).getD (nm.order.get a) .box) :=
    rsubG_bind (rsubG_guard (rsubG_guards (rsubG_over hC (fun e T h => (hwk e T h).1)
      (fun e ⟨T, h⟩ => (hwk e T h).2) hγ' hσ) fun p hp => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact (hwk _ _ (his i)).2.trans (hix i)) ((hwk _ _ hm).2.trans ho)) hfa
  have h1 := hb c hCb (hwk _ _ ht).1 _ _ ⟨_, rfl, hSb⟩
  rw [(hwk _ _ ht).2, (hwk _ _ hlT).2] at h1
  -- evaluation
  obtain ⟨b, cd, hdc, hn, hbf⟩ := HL.decl.ctor η si c (zpat ls) (.inr hA)
  obtain rfl := hbf hA
  refine compR_fwd (fun r hr => ?_) h1
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_case, ← (hid c).1, ← (hid c).2]
  refine ev_case_ctor HL.decl.fl hdc hn htl hd (ns := nms c)
    (tb := substlAt nm.order.length (rl w) (tb c)) ?_ (hlen c) ?_
  · rw [List.getElem?_map, hbr c]
    simp [hlen c, nm]
  · have hrl : (nm.order.map fun i => (List.ofFn ws ++ List.ofFn rs).getD i .box).reverse =
        rl fun a : Fin nm.order.length =>
          (List.ofFn ws ++ List.ofFn rs).getD (nm.order.get a) .box := by
      unfold rl
      congr 1
      conv_lhs => rw [← List.ofFn_get nm.order, List.map_ofFn]
      rfl
    rw [hrl]
    have hW := rl_closed (ρ := ρ) fun a => (hfa a).1
    have := LBEvalFuel.substl_substlAt hW (rl w) (tb c) (rl_closed hw)
    rw [length_rl] at this
    rw [this, ← rl_append]
    exact hr

end NaturalModel.E4.Gen
