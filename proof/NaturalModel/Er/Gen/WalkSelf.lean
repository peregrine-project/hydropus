import NaturalModel.Er.Gen.WalkRec
import NaturalModel.Er.Gen.WalkFact
import NaturalModel.Er.Gen.WalkDec

/-!
# The walk at a recursive call

`slf_snd`: a call of the recursive definition with all its arguments that is smaller than the current call, structurally at
one argument or by the relation of the definition, is an erasure of the application of the constant.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an an_mkApps)

variable {ζ : Sigs} {E : Env ζ}

/-- **The arguments of a function with a closed telescope** are a typed substitution. -/
theorem substWF_of_apps (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {b : Nat} (Δ : Ctx ζ 0 0 b) :
    ∀ {f : Metalean.Expr ζ 0 n} {T : Metalean.Expr ζ 0 b} (xs : Fin b → Metalean.Expr ζ 0 n) {U : Metalean.Expr ζ 0 n},
      E[Γ] ⊢ f : (Δ.pi T).subst Fin.elim0 → E[Γ] ⊢ f.apps xs : U →
      SubstWF E Δ Γ xs ∧ E[Γ] ⊢ f.apps xs : T.subst xs := by
  induction Δ with
  | nil =>
    intro f T xs U hf _
    refine ⟨fun v => v.elim0, ?_⟩
    rw [Metalean.Expr.apps_zero, show xs = Fin.elim0 from funext fun v => v.elim0]
    exact hf
  | @snoc b Δ t ih =>
    intro f T xs U hf hU
    let xs₀ : Fin b → Metalean.Expr ζ 0 n := fun p => xs p.castSucc
    rw [Metalean.Expr.apps_last] at hU ⊢
    obtain ⟨A, C, hf', ha, -⟩ := hU.app_inv
    obtain ⟨h1, h2⟩ := ih (T := .forallE t T) xs₀ hf hf'
    have h3 := (TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf' h2)).1.conv ha
    obtain ⟨_, hr⟩ := h2.regular
    obtain ⟨l₁, l₂, hA, hB, -⟩ := hr.forallE_ty_inv
    have happ := Metalean.Defeq.appDF hA hB h2 h3 (hB.inst_congr h3)
    have hx : Metalean.Subst.extend xs₀ (xs (Fin.last b)) = xs := Fin.snoc_init_self xs
    rw [Metalean.Expr.inst_subst_lift, hx] at happ
    refine ⟨?_, happ⟩
    have := Metalean.SubstEq.extend h3 h1
    rw [hx] at this
    exact this

theorem apps_zero_add {n K : Nat} (f : Metalean.Expr ζ 0 n) (xs : Fin (0 + K) → Metalean.Expr ζ 0 n) :
    f.apps (fun a : Fin K => xs (Fin.natAdd 0 a)) = f.apps xs := by
  rw [← appList_ofFn, ← appList_ofFn, Rc.ofFn_zero_add]

/-- **A call of a marked variable.** -/
theorem ErV.recCall {L : Type} {X : Sys ζ L} {m n : Nat} {C : Cx ζ L m n} {v : Fin m} {μ : Mark ζ L n}
    {As : Fin μ.nargs → Metalean.Expr ζ 0 n} {tas : Fin μ.nargs → LBTerm} (hm : C.mk v = some μ)
    (hp : X.pf C.Γ ((C.s v).apps As) = false) (hd : X.Dc C.Γ C.eqs μ (List.ofFn As)) (ha : ∀ a, ErV E X C (As a) (tas a)) :
    ErV E X C ((C.s v).apps As) (mkApps (.bvar (m - 1 - v.val)) (List.ofFn tas)) := by
  choose as has h using ha
  have e : ((Metalean.Expr.var v).apps as).subst C.s = (C.s v).apps As := by
    rw [Metalean.Expr.subst_apps]
    simp only [has]
    rfl
  refine ⟨_, e, .recCall v μ as tas hm (by rw [e]; exact hp) ?_ h⟩
  simp only [has]
  exact hd

/-- The mark of the only member of a block with a measure by a relation. -/
theorem Rc.mark_wf {r : Rc ζ} {l : WfLab ζ} (hw : r.wf = some l) (ho : r.o = 0) {n : Nat} (cur : Subst ζ 0 (0 + r.K r.o) n) :
    r.mark r.o cur = ⟨.wf l, 0, r.K r.o, List.nil, 0, List.ofFn fun a : Fin (r.K r.o) => cur (Fin.natAdd 0 a)⟩ := by
  have key : ∀ (o k : Nat) (c : List (Metalean.Expr ζ 0 n)), o = 0 →
      (⟨.wf l, o, k, List.nil, o, c⟩ : Mark ζ (Lab ζ) n) = ⟨.wf l, 0, k, List.nil, 0, c⟩ := by rintro _ _ _ rfl; rfl
  unfold Rc.mark Rc.lab
  rw [hw]
  exact key _ _ _ ho

/-- **A call of the member `q` at a smaller argument is smaller.** -/
theorem Rc.dc {r : Rc ζ} (hE : EnvWF E) (hr : r.OK E) (hw : r.wf = none) {q : Nat} (hq : q < r.Ns) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {G : Guards ζ n} {cur : Subst ζ 0 (0 + r.K r.o) n} (hcur : SubstWF E (r.Δ r.o) Γ cur)
    {σ' : Subst ζ 0 (0 + r.K q) n} (hσ' : SubstWF E (r.Δ q) Γ σ')
    (hs : r.Sm₀ E Γ G cur (σ' (Fin.natAdd 0 (r.j q))) .lt) :
    DcG E Γ G (r.mark q cur) (List.ofFn fun a : Fin (r.K q) => σ' (Fin.natAdd 0 a)) := by
  obtain ⟨s, is, hty, hsub⟩ := hs
  have ho := hr.mem _ hr.cur
  have hr := hr.mem _ hq
  have harg := hr.arg.substitution hσ'
  have hu := Defeq.uniqTy hE hΓ harg hty
  obtain ⟨-, -, hss⟩ := EraseProof.CtorInv.TypeEq.ind_model_head_eq hE hΓ hu
  obtain rfl := eq_of_heq hss
  obtain ⟨l, hl⟩ := hu.sort_uniq hE hΓ
  obtain ⟨-, h1, h2⟩ := Defeq.ind_model_inv hE hΓ hl
  obtain ⟨l₀, hl₀⟩ := hr.arg.regular
  obtain ⟨hps, his⟩ := Defeq.ind_typed hE hl₀
  obtain ⟨l₁, hl₁⟩ := ho.arg.regular
  obtain ⟨hps', his'⟩ := Defeq.ind_typed hE hl₁
  unfold Rc.mark Rc.lab
  rw [hw]
  exact .str _ q r.o (r.K q) List.nil _ _ σ' cur (Rc.ofFn_zero_add σ') (Rc.ofFn_zero_add cur) hr.ctx ho.ctx hσ' hcur
    (fun p => ⟨_, hps p⟩) (fun p => ⟨_, his p⟩) ⟨_, hr.arg⟩ (fun p => ⟨_, hps' p⟩) (fun p => ⟨_, his' p⟩) ⟨_, ho.arg⟩
    (fun p => .defeq (h1 p).choose_spec) (hsub.conv (fun i => .defeq (h2 i).choose_spec) (.defeq hty))

section

variable {R : Option (Rc ζ)} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}
  {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

/-- **A recursive call** of the member `q`. -/
theorem slf_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {sw : SelfW} (hsw : w.self = some sw) {q : Nat} {m' : SelfM}
    (hqm : sw[q]? = some m') {vs : List Level} {as : List Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ∀ a ∈ as, ConstsIn Old a)
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const m'.f vs) as.toArray) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    (hl : as.length = m'.k) {i : Nat} {ts : List LBTerm} (hi : i + 1 + q = xs.length) (hvs : isParams vs w.lps = true)
    (hd : w.isData ls (mkAppN (.const m'.f vs) as.toArray) = true) {a : Expr} (ha : as[m'.j]? = some a)
    (hg : callOK w ls xs m' as a = true) (hw : walkArgs rec ls xs k as ts = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an (mkApps (.bvar i) ts)) := by
  have hp := isData_snd W h he ht hd
  obtain ⟨r, hR, hS₀⟩ := W.self sw hsw
  have hS := hS₀.mem q m' hqm
  obtain ⟨cur, hcur, hvars, hargs⟩ := h.self r hR
  obtain ⟨v, hv, hmk, hsv⟩ := hvars q hS.lt
  have hns : ¬ SpecialHead B (.const m'.f vs) := by
    rintro ⟨c, vs', b, hc, hb, hs⟩
    cases hc
    rw [hS.head] at hb
    cases hb; cases hs
  obtain ⟨f', as', hf, has, rfl⟩ := CasesWhred.trM_spine_inv hns as he
  obtain ⟨l, rfl, hlv⟩ := SrcDefeq.trM_const_inv' hS.head hf
  have hlf := hS₀.lvl vs l hvs hlv
  obtain ⟨T, hT⟩ := ht
  have hTC := h.defeq hT
  have hty : ∀ a' ∈ as', ∃ T, E[Γ₀] ⊢ a' : T := (InstPre.appList_inv hT).2
  have e0 : tm us τ (.const (r.η q) l) = .const (r.η q) r.lsf := by rw [← hlf]; rfl
  have hlen : as'.length = r.K q := by rw [← has.length_eq, hl, hS.k]
  obtain ⟨hlt, hget⟩ := walkArgs_get hw
  rw [tm_appList, e0] at hTC hp ⊢
  -- the arguments as a substitution
  let σ' : Subst ζ 0 (0 + r.K q) n := fun a => tm us τ (as'[a.val]'(by rw [hlen]; have := a.isLt; omega))
  have eσ : as'.map (tm us τ) = List.ofFn σ' := by
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp [σ']
  have hσ' : SubstWF E (r.Δ q) C.Γ σ' := by
    obtain ⟨Tc, hTc⟩ := (hS₀.stat.mem q hS.lt).type
    have hel : SubstWF E .nil C.Γ Fin.elim0 := fun v => v.elim0
    have hc := hTc.substitution hel
    rw [eσ, appList_ofFn] at hTC
    exact (substWF_of_apps W.wf h.wfC (r.Δ q) σ' hc hTC).1
  have hget' : ∀ a : Fin (r.K q), ErV E (genSys E ρ N A) C (σ' (Fin.natAdd 0 a)) (an (ts.getD a.val .box)) := by
    intro a
    have h1 : a.val < as.length := by rw [hl, ← hS.k]; exact a.isLt
    have h2 : a.val < ts.length := hlt ▸ h1
    have h3 : a.val < as'.length := by rw [hlen]; exact a.isLt
    have e : σ' (Fin.natAdd 0 a) = tm us τ as'[a.val] := by simp [σ']
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    exact hr h (ho _ (List.getElem_mem h1)) (List.forall₂_iff_get.1 has |>.2 a.val h1 h3) (hty _ (List.getElem_mem h3))
      (hget _ _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2))
  -- the smaller argument
  have hj : (r.j q).val < as'.length := by rw [hlen]; exact (r.j q).isLt
  have ej : σ' (Fin.natAdd 0 (r.j q)) = tm us τ as'[(r.j q).val] := by simp [σ']
  have hta : TrM E B w.lps Γ₀ Δ₀ a as'[(r.j q).val] := by
    rw [← hS.j] at ha
    obtain ⟨b, hb, h⟩ := CasesWhred.forall₂_getElem? has ha
    rw [List.getElem?_eq_getElem hj] at hb
    cases hb
    exact h
  have hdc : DcG E C.Γ C.eqs (r.mark q cur) (List.ofFn fun a : Fin (r.K q) => σ' (Fin.natAdd 0 a)) := by
    have hM := hS₀.meas q m' hqm
    unfold MeasOK at hM
    unfold callOK at hg
    split at hM
    · -- structurally
      rename_i hwf
      rw [hwf] at hg
      refine Rc.dc W.wf hS₀.stat hM hS.lt h.wfC hcur hσ' ?_
      rcases isLt_snd W h hta (hty _ (List.getElem_mem hj)).choose_spec hg with h0 | ⟨r', hr', v', cur', hv', hmk', hsm⟩
      · cases h0
      · rw [hR] at hr'
        cases hr'
        obtain ⟨v₀, hv₀, hmk₀, -⟩ := hvars 0 (by have := hS.lt; omega)
        obtain rfl : v₀ = v' := Fin.ext (hv₀.trans hv'.symm)
        rw [hmk₀] at hmk'
        obtain rfl := Rc.mark_inj (Option.some.inj hmk')
        rw [ej]
        exact hsm.here h.wfC
    · -- by the relation
      rename_i wm hwf
      rw [hwf] at hg
      obtain ⟨hNs, η, x, hB', S, hrw⟩ := hM
      have ho := hS₀.stat.cur
      have hlt' := hS.lt
      obtain rfl : q = r.o := by omega
      obtain ⟨l', e', hlv'⟩ := SrcDefeq.trM_const_inv' hB' hf
      rw [Rc.mark_wf hrw (by omega)]
      refine decOK_snd W h hB' S has (hl.trans hS.k.symm) hvs hlv' ⟨T, by rw [← e']; exact hT⟩ (fun a => ?_)
        (by rw [hS.k]; exact hg) eσ _
      obtain ⟨v, hv, e⟩ := hargs a
      exact ⟨v, by rw [hv, hNs], e⟩
  have key := ErV.recCall (X := genSys E ρ N A) (As := fun a : Fin (r.K q) => σ' (Fin.natAdd 0 a)) (μ := r.mark q cur)
    (tas := fun a : Fin (r.K q) => an (ts.getD a.val .box)) hmk (by
      have : (C.s v).apps (fun a : Fin (r.K q) => σ' (Fin.natAdd 0 a)) =
          (Metalean.Expr.const (r.η q) r.lsf).appList (as'.map (tm us τ)) := by
        rw [hsv, apps_zero_add, eσ, appList_ofFn]
      exact this ▸ hp) hdc hget'
  have e1 : (Metalean.Expr.const (r.η q) r.lsf).appList (as'.map (tm us τ)) =
      (C.s v).apps (fun a : Fin (r.K q) => σ' (Fin.natAdd 0 a)) := by rw [hsv, apps_zero_add, eσ, appList_ofFn]
  have e2 : an (mkApps (.bvar i) ts) = mkApps (.bvar (m - 1 - v.val))
      (List.ofFn fun a : Fin (r.K q) => an (ts.getD a.val .box)) := by
    rw [an_mkApps]
    congr 1
    · have := h.len
      show LBTerm.bvar i = _
      congr 1; omega
    · refine List.ext_getElem (by simp [← hlt, hl, hS.k]) fun i h₁ h₂ => ?_
      rw [List.length_map] at h₁
      simp [List.getElem?_eq_getElem h₁]
  rw [e1, e2]
  exact key

end

end NaturalModel.E4.Gen
