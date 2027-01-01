import NaturalModel.Er.Gen.WalkStep
import EraseProof.Core.StepsB
import EraseProof.Bridge.RecWhred

/-!
# The walk on a spine: too many and too few arguments, and constants

* `satTr_snoc`, `trM_app_sat`: the kernel term of a saturated special head with one more argument is an application.
* `walkApp_snd`, `walkEta_snd`: the steps `walkApp` and `walkEta` are sound.
* `cst_snd`: a kept constant.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an)

variable {ζ : Sigs}

/-- The number of arguments that a special head takes. -/
def satArity : MBinding ζ → Nat
  | .const _ => 0
  | .ind (ι := ι) _ s => ι.nparams + ι.nindices s
  | .ctor (ι := ι) _ s c _ => ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
  | .recr (ι := ι) _ s _ => ι.recrEnd s
  | .quot _ k => quotArity k

theorem append_snoc_inv {α : Type} {l r as : List α} {a : α} (h : l ++ r = as ++ [a]) (hl : l.length ≤ as.length) :
    ∃ r', r = r' ++ [a] ∧ as = l ++ r' := by
  rcases List.eq_nil_or_concat r with rfl | ⟨r', b, rfl⟩
  · have := congrArg List.length h
    simp at this; omega
  · rw [List.concat_eq_append] at h ⊢
    rw [← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    cases h2
    exact ⟨r', rfl, h1.symm⟩

theorem appList_snoc {ℓ n : Nat} (f a : Metalean.Expr ζ ℓ n) (r : List (Metalean.Expr ζ ℓ n)) :
    f.appList (r ++ [a]) = .app (f.appList r) a := by rw [TrApps.appList_append]; rfl

/-- **A saturated special head with one more argument.** -/
theorem satTr_snoc {E : Env ζ} {lps : List Name} {n : Nat} {b : MBinding ζ} {us : List Level}
    {as : List (Metalean.Expr ζ lps.length n)} {a t : Metalean.Expr ζ lps.length n}
    (h : SatTr E lps b us (as ++ [a]) t) (hl : satArity b ≤ as.length) :
    ∃ f', SatTr E lps b us as f' ∧ t = .app f' a := by
  generalize hx : as ++ [a] = bs at h
  have hlen := congrArg List.length hx
  simp only [List.length_append, List.length_singleton] at hlen
  cases h with
  | indSat ps is rest hls =>
    obtain ⟨r, rfl, rfl⟩ := append_snoc_inv hx.symm (by simpa [satArity] using hl)
    exact ⟨_, .indSat ps is r hls, appList_snoc ..⟩
  | ctorSat ps fs rest fds recFds hls hfs hord hperm =>
    obtain ⟨r, rfl, rfl⟩ := append_snoc_inv hx.symm (by simp [satArity] at hl ⊢; omega)
    exact ⟨_, .ctorSat ps fs r fds recFds hls hfs hord hperm, appList_snoc ..⟩
  | recrSat mo A rest mins hRL hls hmo hw =>
    obtain ⟨r, rfl, rfl⟩ := append_snoc_inv hx.symm (by simpa [satArity] using hl)
    exact ⟨_, .recrSat mo A r mins hRL hls hmo hw, appList_snoc ..⟩
  | quotType hu =>
    obtain ⟨r, rfl, rfl⟩ := append_snoc_inv hx.symm (by simpa [satArity, quotArity] using hl)
    exact ⟨_, .quotType hu, appList_snoc ..⟩
  | quotMk hu =>
    obtain ⟨r, rfl, rfl⟩ := append_snoc_inv hx.symm (by simpa [satArity, quotArity] using hl)
    exact ⟨_, .quotMk hu, appList_snoc ..⟩
  | quotLift hu =>
    obtain ⟨r, rfl, rfl⟩ := append_snoc_inv hx.symm (by simpa [satArity, quotArity] using hl)
    exact ⟨_, .quotLift hu, appList_snoc ..⟩
  | quotInd hu =>
    obtain ⟨r, rfl, rfl⟩ := append_snoc_inv hx.symm (by simpa [satArity, quotArity] using hl)
    exact ⟨_, .quotInd hu, appList_snoc ..⟩
  | indEta _ hlt | ctorEta _ hlt _ | recrEta _ _ _ _ hlt _ | quotEta _ hlt _ => simp only [satArity] at hl; omega

section

variable {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}

theorem spine_eq {e : Expr} {c : Name} {vs : List Level} (h : (spine e).1 = .const c vs) :
    e = mkAppN (.const c vs) (spine e).2.toArray := by rw [← h, CasesShape.spine_mkAppN]

/-- **An application whose head, if it is special, has its arguments.** -/
theorem trM_app_sat {lps : List Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {f a : Expr}
    {t : Metalean.Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.app f a) t)
    (hs : ∀ c vs b, (spine f).1 = .const c vs → B c = some b → b.isSpecial = true → satArity b ≤ (spine f).2.length) :
    ∃ f' a', t = .app f' a' ∧ TrM E B lps Γ Δ f f' ∧ TrM E B lps Γ Δ a a' := by
  by_cases hsp : SpecialHead B f
  · obtain ⟨c, vs, b, hc, hb, hbs⟩ := hsp
    rw [← OracleWhnf.spine_head] at hc
    have hl := hs c vs b hc hb hbs
    have he := spine_eq hc
    generalize (spine f).2 = as at he hl
    subst he
    rw [← SrcDefeq.mkAppN_snoc] at h
    obtain ⟨bs, hlen, hargs, hsat⟩ := TrM.special_inv hb hbs h
    rcases List.eq_nil_or_concat bs with rfl | ⟨bs, a', rfl⟩
    · simp at hlen
    rw [List.concat_eq_append] at *
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
    obtain ⟨f', hf', rfl⟩ := satTr_snoc hsat (hlen ▸ hl)
    refine ⟨f', a', rfl, .special hb hbs hlen (fun i x x' h₁ h₂ => ?_) hf', ?_⟩
    · refine hargs i x x' ?_ ?_
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₁).1]; exact h₁
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₂).1]; exact h₂
    · exact hargs as.length a a' (by simp) (by simp [hlen])
  · exact NaturalModel.EraseSim.trM_app_inv hsp h

/-- The arity of `headW` is that of the special head. -/
theorem headW_arity (W : WEnv E P B R N A w us Old) {h : Expr} (hbad : headW w h ≠ .bad) {c : Name} {vs : List Level}
    {b : MBinding ζ} (hc : h = .const c vs) (hb : B c = some b) (hs : b.isSpecial = true) :
    satArity b = (headW w h).arity := by
  subst hc
  simp only [headW] at hbad ⊢
  split at hbad
  · rename_i i m hsw
    obtain ⟨sw, h1, h2⟩ := Option.bind_eq_some_iff.1 hsw
    obtain ⟨h3, rfl⟩ := mem?_some h2
    obtain ⟨r, -, hr⟩ := W.self sw h1
    rw [(hr.mem _ _ h3).head] at hb
    cases hb; cases hs
  split at hbad
  · rename_i ci hci
    obtain ⟨iv, d, -, hd, -⟩ := StepsCases.casesInfo?_arity hci
    exact absurd hd (OracleWhnf.special_not_defn W.prog W.sub hb hs d)
  rename_i hci
  split at hbad
  · rename_i cv hf
    obtain ⟨ι, η, s, c', o, hB, -, hp, hn, -⟩ := W.prog.lookup_ctor (OracleWhnf.findConst_sub W.sub hf)
    rw [hb] at hB
    cases hB
    split at hbad
    · simp only [satArity, HeadW.arity, hp, hn]
    · exact absurd rfl hbad
  · rename_i q hf
    obtain ⟨η, hB⟩ := W.prog.lookup_quot (OracleWhnf.findConst_sub W.sub hf)
    rw [hb] at hB
    cases hB
    split at hbad
    · rename_i hk; simp only [hk]; rfl
    · rename_i hk; simp only [hk]; rfl
    · exact absurd rfl hbad
  · rename_i r hf
    obtain ⟨ι, η, s, os, hB, ha⟩ := W.prog.lookup_recr (OracleWhnf.findConst_sub W.sub hf)
    rw [hb] at hB
    cases hB
    simp only [satArity, HeadW.arity, ha]
  · rename_i d hf
    exact absurd hf (OracleWhnf.special_not_defn W.prog W.sub hb hs d)
  · rename_i d hf
    rcases SrcDefeq.special_kind W.prog hb hs (OracleWhnf.findConst_sub W.sub hf) with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · rename_i d hf
    rcases SrcDefeq.special_kind W.prog hb hs (OracleWhnf.findConst_sub W.sub hf) with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · exact absurd rfl hbad

variable {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

theorem walkApp_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr} {t : Metalean.Expr ζ w.lps.length n₀} (ho : ConstsIn Old e)
    (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T) (hbad : headW w (spine e).1 ≠ .bad)
    (hl : (headW w (spine e).1).arity < (spine e).2.length) {tb : LBTerm} (hw : walkApp w rec ls xs k e tb = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  unfold walkApp at hw
  split at hw
  · rename_i f a tf ta
    simp only [Bool.and_eq_true] at hw
    rw [OracleWhnf.spine_app] at hl hbad
    dsimp only at hl hbad
    simp only [List.length_append, List.length_singleton] at hl
    obtain ⟨f', a', rfl, hf, ha⟩ := trM_app_sat he fun c vs b hc hb hs => by
      rw [headW_arity W hbad hc hb hs]; omega
    exact app_snd W hr h ho he hf ha ht hw.1.1 hw.1.2 hw.2
  · cases hw

theorem walkEta_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr} {t : Metalean.Expr ζ w.lps.length n₀} (ho : ConstsIn Old e)
    (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T) {tb : LBTerm} (hw : walkEta w rec ls xs k e tb = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  unfold walkEta at hw
  split at hw
  · rename_i na tb
    split at hw
    · rename_i T hT
      split at hw
      · rename_i x D b bi hW
        obtain ⟨T', hT', htT⟩ := Pure.inferType_sound W.prog W.wf W.sub h.ok₀ h.loc h.nobv he ht hT
        obtain ⟨D', C', hD, hC, hDt, heq⟩ :=
          Pure.whnf_forallE (cx := ⟨w.decls⟩) W.prog W.wf W.sub h.ok₀ h.loc hT' htT.regular hW
        have htp := heq.conv htT
        have hx := h.fresh k (Nat.le_refl k)
        have hok : E[Γ₀.snoc D'] ⊢ ok := .snoc h.ok₀ hDt
        have hv : TrM E B w.lps (Γ₀.snoc D') (Δ₀.pushLam (some (fv k))) (.fvar (fv k)) (.var (Fin.last n₀)) :=
          TrM.fvar (by simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote])
        obtain ⟨t₂, ht₂, hred⟩ := TrM.apps (TrM.weakFV (A := D') hx he) (.cons hv .nil)
        have happ := app_var_typed htp hok
        have hd := Metalean.WHRedS.defeq W.wf hok hred happ
        have h' := h.push (x := x) hD hDt
        have key := hr h' (show ConstsIn Old (.app e (.fvar (fv k))) from ⟨ho, trivial⟩) ht₂ ⟨_, hd.right⟩ hw
        refine ErV.eta cvIn_gen h.cover (h.defeq htp) (key.conv cvIn_gen h'.cover ?_)
        have := CvG.defeq (G := (C.ext (tm us τ D')).eqs) (h'.defeq hd)
        have e1 : tm us τ.lift (.app t.wk (.var (Fin.last n₀))) = .app (tm us τ t).wk (.var (Fin.last n)) := by
          show Metalean.Expr.app ((t.wk{us}).subst τ.lift) (τ.lift (Fin.last n₀)) = _
          rw [Subst.lift_last, ← Metalean.Expr.wk_subst_lift]
          simp [Metalean.Expr.wk]
        exact e1 ▸ this
      · cases hw
    · cases hw
  · cases hw

/-- The pattern of the levels of a constant. -/
theorem map_zAt (W : WEnv E P B R N A w us Old) {vs : List Level} {nl : Nat}
    {l : Fin nl → Metalean.Level w.lps.length} (hl : TrLevels w.lps vs nl = some l) :
    vs.map (zAt w.lps w.p) = List.ofFn (zpat fun i => (l i){us}) := by
  obtain ⟨hk, hget⟩ := TrLevels_get hl
  subst hk
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_ofFn, zpat]
  have := zAt_iff W.pat (hget ⟨i, by simpa using h₁⟩)
  rw [Bool.eq_iff_iff, this]
  simp

/-- **A kept constant.** -/
theorem cst_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Level}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : Old c) (he : TrM E B w.lps Γ₀ Δ₀ (.const c vs) t)
    (hns : ∀ b, B c = some b → b.isSpecial = false) (hsl : ¬ w.IsSelf c) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    (hS : (c, vs.map (zAt w.lps w.p)) ∈ w.S) (hd : w.isData ls (.const c vs) = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (.const (toKername c)) := by
  have hp := isData_snd W h he ht hd
  obtain ⟨kind, nl, η, hB⟩ : ∃ (kind : ConstKind) (nl : Nat) (η : Head ζ (.const kind nl)), B c = some (.const η) := by
    generalize hx : Expr.const c vs = e at he
    cases he with
    | const hb _ => cases hx; exact ⟨_, _, _, hb⟩
    | @special c' _ _ _ _ _ _ b _ hb hs =>
      have := congrArg Expr.getAppFn hx
      rw [mkAppN_eq_foldl, foldl_app_getAppFn] at this
      cases this
      rw [hns b hb] at hs; cases hs
    | _ => cases hx
  obtain ⟨l, rfl, hl⟩ := SrcDefeq.trM_const_inv' hB he
  rw [map_zAt W hl] at hS
  rw [← W.names.cst hB (zpat fun i => (l i){us})]
  exact ErV.const (X := genSys E ρ N A) hp (W.cst hB ho hsl hS)

end

end NaturalModel.E4.Gen
