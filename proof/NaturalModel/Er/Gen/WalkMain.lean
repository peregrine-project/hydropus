import NaturalModel.Er.Gen.WalkRed
import NaturalModel.Er.Gen.WalkAbs
import NaturalModel.Er.Gen.WalkEqCases

/-!
# The walk is sound: the main theorem

`walk_snd`: by induction on the fuel, from the lemmas for the forms of a node.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an)
open EraseProof.Extend (ConstsIn_mkAppN)

variable {ζ : Sigs} {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams}
  {w : WCtx} {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}

theorem trM_mdata_inv {lps : List Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {d : MData}
    {e : Expr} {t : Metalean.Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.mdata d e) t) : TrM E B lps Γ Δ e t := by
  generalize hx : Expr.mdata d e = x at h
  cases h with
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | mdata h => cases hx; exact h
  | _ => cases hx

/-! What the forms of a head say about the declaration of the head. -/

theorem headW_ctor {e : Expr} {cv : ConstructorVal} {iv : InductiveVal} (h : headW w e = .ctor cv iv) :
    ∃ c vs, e = .const c vs ∧ findConst w.decls c = some (.ctorInfo cv) ∧
      findConst w.decls cv.induct = some (.inductInfo iv) := by
  unfold headW at h
  split at h
  case h_2 => cases h
  rename_i c' vs'
  split at h
  · cases h
  split at h
  · split at h <;> cases h
  split at h
  · rename_i cv' hf
    split at h
    · rename_i iv' hi
      cases h
      refine ⟨_, _, rfl, hf, ?_⟩
      unfold WCtx.indOf at hi
      split at hi
      · rename_i hg; cases hi; exact hg
      · cases hi
    · cases h
  · split at h <;> cases h
  all_goals cases h

theorem headW_cases {e : Expr} {ci : CasesInfo} {iv : InductiveVal} (h : headW w e = .cases ci iv) :
    ∃ c vs, e = .const c vs ∧ casesInfo? w.decls c = some ci ∧
      findConst w.decls ci.indName = some (.inductInfo iv) := by
  unfold headW at h
  split at h
  case h_2 => cases h
  rename_i c' vs'
  split at h
  · cases h
  split at h
  · rename_i ci' hci
    split at h
    · rename_i hf; cases h; exact ⟨_, _, rfl, hci, hf⟩
    · cases h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  all_goals cases h

theorem headW_recr {e : Expr} {r : RecursorVal} (h : headW w e = .recr r) :
    ∃ c vs, e = .const c vs ∧ findConst w.decls c = some (.recInfo r) := by
  unfold headW at h
  split at h
  case h_2 => cases h
  rename_i c' vs'
  split at h
  · cases h
  split at h
  · split at h <;> cases h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · rename_i hf; cases h; exact ⟨_, _, rfl, hf⟩
  all_goals cases h

theorem headW_quot {e : Expr} :
    (headW w e = .quotMk → ∃ c vs q, e = .const c vs ∧ findConst w.decls c = some (.quotInfo q) ∧ q.kind = .ctor) ∧
    (headW w e = .quotLift → ∃ c vs q, e = .const c vs ∧ findConst w.decls c = some (.quotInfo q) ∧ q.kind = .lift) := by
  constructor <;> intro h <;> unfold headW at h
  all_goals
    split at h
    case h_2 => cases h
    rename_i c' vs'
    split at h
    · cases h
    split at h
    · split at h <;> cases h
    split at h
    · split at h <;> cases h
    · rename_i q hf
      split at h <;> first | cases h; done | exact ⟨_, _, q, rfl, hf, by assumption⟩
    all_goals cases h

variable {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

/-- **A head with exactly its arguments.** -/
theorem walkHead_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr} {t : Metalean.Expr ζ w.lps.length n₀} (ho : ConstsIn Old e)
    (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    (hl : (spine e).2.length = (headW w (spine e).1).arity) {tb : LBTerm}
    (hw : walkHead w rec (headW w (spine e).1) ls xs k e (spine e).2 tb = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  have hfc : ∀ {c ci}, findConst w.decls c = some ci → findDecl P c = some ci := OracleWhnf.findConst_sub W.sub
  generalize hhd : headW w (spine e).1 = hd at hl hw
  have hsp : ∀ {c vs}, (spine e).1 = .const c vs → e = mkAppN (.const c vs) (spine e).2.toArray := spine_eq
  generalize (spine e).2 = as at hl hw hsp
  generalize (spine e).1 = f at hhd hsp
  cases hd with
  | slf q m vs =>
    obtain ⟨rfl, sw, hsw, hqm⟩ := headW_slf hhd
    obtain rfl := hsp rfl
    simp only [walkHead] at hw
    split at hw
    · rename_i i ts a hts ha
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      obtain ⟨⟨⟨⟨hi, hvs⟩, hd⟩, hg⟩, hw⟩ := hw
      have := slf_snd W hr h hsw hqm (ConstsIn_mkAppN.1 ho).2 he ht hl hi hvs hd ha hg hw
      have e : mkApps (.bvar i) ts = tb := by
        have := lbSpine_eq tb List.nil
        rw [hts] at this
        exact this
      rwa [e] at this
    · cases hw
  | cst c vs =>
    obtain ⟨rfl, hns, hsl⟩ := headW_cst W hhd
    obtain rfl : as = [] := List.length_eq_zero_iff.1 hl
    have e0 := hsp rfl
    have e1 : e = .const c vs := e0
    clear e0 hsp
    subst e1
    simp only [walkHead] at hw
    split at hw
    · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hw
      obtain ⟨⟨rfl, hS⟩, hd⟩ := hw
      exact cst_snd W h ho he hns hsl ht hS hd
    · cases hw
  | ctor cv iv =>
    obtain ⟨c, vs, rfl, hcv, hiv⟩ := headW_ctor hhd
    obtain rfl := hsp rfl
    simp only [walkHead] at hw
    split at hw
    · rename_i i j ts hts
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      obtain ⟨⟨⟨hi, rfl⟩, hd⟩, hw⟩ := hw
      obtain rfl := iidB_eq hi
      have := ctor_snd W hr h (ConstsIn_mkAppN.1 ho).2 he ht (hfc hcv) (hfc hiv) hl hd hw
      have e : mkApps (.construct (WCtx.iid iv) cv.cidx .nil) ts = tb := by
        have := lbSpine_eq tb List.nil
        rw [hts] at this
        exact this
      rwa [e] at this
    · cases hw
  | quotMk =>
    obtain ⟨c, vs, q, rfl, hq, hk⟩ := headW_quot.1 hhd
    obtain rfl := hsp rfl
    simp only [walkHead] at hw
    split at hw
    · exact quotMk_snd W hr h ((ConstsIn_mkAppN.1 ho).2 _ (by simp)) he ht (hfc hq) hk hw
    · cases hw
  | quotLift =>
    obtain ⟨c, vs, q, rfl, hq, hk⟩ := headW_quot.2 hhd
    obtain rfl := hsp rfl
    simp only [walkHead] at hw
    split at hw
    · simp only [Bool.and_eq_true] at hw
      exact quotLift_snd W hr h ((ConstsIn_mkAppN.1 ho).2 _ (by simp)) ((ConstsIn_mkAppN.1 ho).2 _ (by simp))
        he ht (hfc hq) hk hw.1.1 hw.1.2 hw.2
    · cases hw
  | cases ci iv =>
    obtain ⟨c, vs, rfl, hci, hiv⟩ := headW_cases hhd
    obtain rfl := hsp rfl
    simp only [walkHead, Bool.or_eq_true] at hw
    rcases hw with hw | hw
    · exact cases_snd W hr h (ConstsIn_mkAppN.1 ho).2 he ht hci hiv hl hw
    · exact eqCases_snd W hr h (ConstsIn_mkAppN.1 ho).2 he ht hci hiv hl hw
  | recr r =>
    obtain ⟨c, vs, rfl, hcr⟩ := headW_recr hhd
    obtain rfl := hsp rfl
    exact recr_snd W hL hr h (ConstsIn_mkAppN.1 ho).2 he ht hcr hl hw
  | bad => cases hw
  | other => cases hw

theorem walkSpine_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr} {t : Metalean.Expr ζ w.lps.length n₀} (ho : ConstsIn Old e)
    (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T) {tb : LBTerm}
    (hw : walkSpine w rec ls xs k e tb = true) : ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  unfold walkSpine at hw
  split at hw
  · cases hw
  · rename_i ho'
    refine walkApp_snd W hr h ho he ht (by rw [ho']; simp) ?_ hw
    rw [ho']
    unfold walkApp at hw
    split at hw
    · rw [OracleWhnf.spine_app]; simp [HeadW.arity]
    · cases hw
  · rename_i hb _
    split at hw
    · exact walkEta_snd W hr h ho he ht hw
    · rename_i h1
      split at hw
      · rename_i h2; exact walkHead_snd W hL hr h ho he ht h2 hw
      · rename_i h2; exact walkApp_snd W hr h ho he ht hb (by omega) hw

theorem walkApps_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv)
    (hr : Snd E B R ρ N A w us Old rec) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ConstsIn Old e)
    (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T) {tb : LBTerm}
    (hw : walkApps w rec ls xs k e tb = true) : ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  unfold walkApps at hw
  split at hw
  · exact walkSpine_snd W hL hr h ho he ht hw
  · exact walkRed_snd W hL hr h ho he ht hw

/-- **One node.** -/
theorem walkStep_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv)
    (hr : Snd E B R ρ N A w us Old rec) : Snd E B R ρ N A w us Old (walkStep w rec) := by
  intro m n₀ n Γ₀ Δ₀ τ C ls xs k h e t tb ho he ht hw
  unfold walkStep at hw
  split at hw
  · exact box_snd W h he ht hw
  · have he' := trM_mdata_inv he
    exact hr h (by exact ho) he' ht hw
  · split at hw
    · split at hw
      · rename_i y g hy
        obtain rfl := (fvarId_beq_iff _ _).mp hw
        exact fvar_snd h he hy
      · cases hw
    · cases hw
  · split at hw
    · exact lam_snd hr h ho.2 he ht hw
    · cases hw
  · split at hw
    · rw [Bool.and_eq_true] at hw
      exact letE_snd hr h ho.2.1 ho.2.2 he ht hw.1 hw.2
    · cases hw
  · split at hw
    · rename_i hiv
      rw [Bool.and_eq_true] at hw
      exact lit_snd W h he (OracleWhnf.findConst_sub W.sub hiv) hw.1 hw.2
    · cases hw
  · split at hw
    · rename_i hiv _
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      obtain ⟨⟨⟨⟨⟨⟨hi, hp⟩, hf⟩, hd⟩, hde⟩, hdm⟩, hw⟩ := hw
      exact proj_snd W hL hr h ho.2 he ht (OracleWhnf.findConst_sub W.sub hiv) (iidB_eq hi) hp hf hd hde hdm hw
    · cases hw
  · exact walkApps_snd W hL hr h ho he ht hw

/-- **The walk is sound**: if `walk` accepts a Lean term and a λ□ term, then the second is an erasure of the kernel
term of the first, at all level arguments with the pattern of the walk. -/
theorem walk_snd (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv) :
    ∀ fuel : Nat, Snd E B R ρ N A w us Old (walk w fuel)
  | 0 => fun _ _ _ _ _ _ _ hw => by cases hw
  | fuel + 1 => walkStep_snd W hL (walk_snd W hL fuel)

end NaturalModel.E4.Gen
