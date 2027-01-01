import Hydropus.Univ.PartialErase

/-!
# The laws of the oracles and of the heads over a set of judgements, and the cases of proofs, arities and `λ`

The lemmas are those of `Er/Gen/{Cases,Steps,Fund}.lean`, with soundness for members of `J` in place of soundness for all derivations, and
`ty_unique` in place of the uniqueness of types.
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean EraseProof
open NaturalModel.Struct3 (Val ν0 kleene CompR compR_app compR_mono compR_val compR_fwd ProofOracle OracleOK val_box)
open NaturalModel.SetModel.Real (RParams Ev substl_box substl_lambda final_box final_lambda ev_app_lambda csubst_substl1 substl1)

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.E4 Pm.NaturalModel.Struct3.SK
open _root_.NaturalModel.E4.Gen (Sys Mark AllowG DeclOK Guards ctorTerm rl fieldNode fieldIndex mkApps_concat)
open _root_.NaturalModel.E4 (Names zpat)

variable {ζ : Sigs} {L : Type} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}

/-! ## The laws -/

variable (E H) in
/-- **Correctness of the oracles in the model.** As `SysOK`, without the types of the sides of a conversion (they are in `ErJ`) and without a law
for the arity oracle. -/
structure SysJ (ρ : RParams) (R : Measure M L) (X : Sys ζ L) : Prop where
  pf : OracleOK E X.pf
  cv : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {a b : Expr ζ 0 n}, E[Γ] ⊢ ok → X.Cv Γ G a b →
    ∀ γ, CtxVal E M H ν0 Γ γ → GuardsOK E H Γ G γ → den E M H ν0 Γ a γ = den E M H ν0 Γ b γ
  ab : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n}, E[Γ] ⊢ ok → X.Ab Γ G → ∀ γ, CtxVal E M H ν0 Γ γ → ¬ GuardsOK E H Γ G γ
  sim : ∀ {m : ℕ} {t t' : LBTerm}, X.Sim m t t' → ∀ w : Fin m → LBTerm, (∀ v, Val ρ (w v)) →
    ∀ v, Ev ρ (substl (rl w) t') v → Ev ρ (substl (rl w) t) v
  wf : ∀ l ps, WellFounded (R l ps)
  dc : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {μ : Mark ζ L n} {as : List (Expr ζ 0 n)}, E[Γ] ⊢ ok → X.Dc Γ G μ as →
    ∀ γ, CtxVal E M H ν0 Γ γ → GuardsOK E H Γ G γ → R μ.lab (μ.prm.map fun p => den E M H ν0 Γ p γ)
      (μ.mem, as.map fun p => den E M H ν0 Γ p γ) (μ.curMem, μ.cur.map fun p => den E M H ν0 Γ p γ)

variable (E H) in
/-- **The laws of the heads over `J`.** As `HeadLaws`: the judgements are those of `J`, and the realizers of the fields have semantic types. -/
structure HeadJ (S : AsmStruct M (kleene.{u} ρ)) (J : Judg ζ) (N : Names ζ) (A : AllowG ζ) : Prop where
  decl : DeclOK ρ N A
  const : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj}, E[Γ] ⊢ ok → CtxVal E M H ν0 Γ γ →
    ∀ {kind : ConstKind} {nl : ℕ} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0) (T : Expr ζ 0 n), A.const η (zpat ls) →
      J Γ (.const η ls) (.const η ls) T →
      Comp S (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (.const η ls) γ) (.const (N.cst η (zpat ls)))
  ctor : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj}, E[Γ] ⊢ ok → CtxVal E M H ν0 Γ γ →
    ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si)) (ls : Fin ι.nlevels → Level 0)
      (ps : Fin ι.nparams → Expr ζ 0 n) (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 n)
      (recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 n) (T : Expr ζ 0 n) (tps : List LBTerm)
      (ws : Fin (ι.ctors si c).nfields → LBTerm) (rs : Fin (ι.ctors si c).nrecFields → LBTerm),
      A.ctor η (zpat ls) → J Γ (.ctor η si c ls ps fds recFds) (.ctor η si c ls ps fds recFds) T →
      tps.length = (N.ctor η si c).npars → (∀ t ∈ tps, Val ρ t) →
      (∀ f, Val ρ (ws f) ∧ ∃ A, S.RelO A (den E M H ν0 Γ (fds f) γ) (ws f)) →
      (∀ f, Val ρ (rs f) ∧ ∃ A, S.RelO A (den E M H ν0 Γ (recFds f) γ) (rs f)) →
      S.RelO (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (.ctor η si c ls ps fds recFds) γ)
        (ctorTerm (N.ctor η si c) tps (List.ofFn ws ++ List.ofFn rs))
  caseInv : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj}, E[Γ] ⊢ ok → CtxVal E M H ν0 Γ γ →
    ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
      (is : Fin (ι.nindices si) → Expr ζ 0 n) (l : Level 0), A.cas η (zpat ls) →
      J Γ (.ind η si ls ps is) (.ind η si ls ps is) (.sort l) → l.eval ν0 ≠ 0 →
      ∀ (o : M.Obj) (w : LBTerm), Val ρ w → S.RelO (M.decode (den E M H ν0 Γ (.ind η si ls ps is) γ)) o w →
      ∃ (c : Fin (ι.nctors si)) (tps : List LBTerm) (ws : Fin (ι.ctors si c).nfields → LBTerm)
        (rs : Fin (ι.ctors si c).nrecFields → LBTerm) (fv : Fin (ι.ctors si c).nfields → M.Obj)
        (rv : Fin (ι.ctors si c).nrecFields → M.Obj),
        tps.length = (N.ctor η si c).npars ∧ w = ctorTerm (N.ctor η si c) tps (List.ofFn ws ++ List.ofFn rs) ∧
        CtxVal E M H ν0 (Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (Fin.append (Fin.append γ fv) rv) ∧
        o = den E M H ν0 (Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (fieldNode η si c ls ps)
          (Fin.append (Fin.append γ fv) rv) ∧
        (∀ i, den E M H ν0 Γ (is i) γ = den E M H ν0 (Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps)
          (fieldIndex E η si c ls ps i) (Fin.append (Fin.append γ fv) rv)) ∧
        (∀ f, Val ρ (ws f) ∧ ∃ A, S.RelO A (fv f) (ws f)) ∧ ∀ f, Val ρ (rs f) ∧ ∃ A, S.RelO A (rv f) (rs f)
  quotMk : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop}, EnvOK E H P Γ → E[Γ] ⊢ ok →
    ∀ (η : Head ζ .quot) (l : Level 0) (α r a T : Expr ζ 0 n) (ta : LBTerm), A.quot η →
      J Γ (.quotMk η l α r a) (.quotMk η l α r a) T → RealP E H S P Γ a α ta → RealP E H S P Γ (.quotMk η l α r a) T ta
  quotLift : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop}, EnvOK E H P Γ → E[Γ] ⊢ ok →
    ∀ (η : Head ζ .quot) (l₁ l₂ : Level 0) (α r β f h a T Tf Ta : Expr ζ 0 n) (tf ta : LBTerm), A.quot η → l₂.eval ν0 ≠ 0 →
      J Γ (.quotLift η l₁ l₂ α r β f h a) (.quotLift η l₁ l₂ α r β f h a) T → J Γ f f Tf → J Γ a a Ta →
      RealP E H S P Γ f Tf tf → RealP E H S P Γ a Ta ta → RealP E H S P Γ (.quotLift η l₁ l₂ α r β f h a) T (.app tf ta)

/-! ## Proofs, arities, `λ` -/

variable {S : AsmStruct M (kleene.{u} ρ)} {J : Judg ζ} {R : Measure M L}

section cases
variable (HJ : JSound E H J) {n : ℕ} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop} (hP : EnvOK E H P Γ) (hΓ : E[Γ] ⊢ ok)
include HJ hP hΓ

/-- **A computation of values realises a proof**, at each type `T'` that `J` gives to it. -/
theorem realJ_zero {e T T' : Expr ζ 0 n} {l : Level 0} (he : J Γ e e T) (hT : J Γ T T (.sort l)) (hl : l.eval ν0 = 0) (ht : J Γ e e T')
    {tb : LBTerm} (hh : ∀ γ σ, P γ σ → CompR ρ (fun _ => True) (substl σ tb)) : RealP E H S P Γ e T' tb := fun γ σ hσ =>
  have hγ := hP.val γ σ hσ
  HJ.retype hΓ hγ ht (compR_mono ρ (fun w _ => (S.relO_zero (by rw [HJ.decode hΓ hγ hT]; exact hl) _).2 (HJ.snd he hΓ γ hγ).2) (hh γ σ hσ))

/-- **`λ`.** -/
theorem realJ_lam (hE : EnvWF E) {t T : Expr ζ 0 n} {e' t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} {tb : LBTerm}
    {P' : (Fin (n + 1) → M.Obj) → List LBTerm → Prop}
    (hP' : ∀ γ σ x w, P γ σ → Val ρ w → S.RelO (M.decode (den E M H ν0 Γ t γ)) x w → P' (Fin.snoc (α := fun _ => M.Obj) γ x) (w :: σ))
    (hT : J Γ (.lam t e') (.lam t e') T) (ht : E[Γ] ⊢ t : .sort l₁) (ht' : J (Γ.snoc t) t' t' (.sort l₂)) (he' : J (Γ.snoc t) e' e' t')
    (hl : l₂.eval ν0 ≠ 0) (hc : ∀ γ σ, P γ σ → closedn σ.length (.lambda .anon tb) = true) (ih : RealP E H S P' (Γ.snoc t) e' t' tb) :
    RealP E H S P Γ (.lam t e') T (.lambda .anon tb) := by
  have hΓt := hΓ.snoc ⟨_, ht⟩
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  have hσc := hP.closed γ σ hσ
  refine HJ.retype hΓ hγ (A := M.decode (den E M H ν0 Γ (.forallE t t') γ)) hT ?_
  have hcl : closedn 0 (substl σ (.lambda .anon tb)) = true :=
    TargetLift.closedn_substl _ _ 0 hσc (by rw [Nat.zero_add]; exact hc γ σ hσ)
  rw [substl_lambda] at hcl ⊢
  have hv : Val ρ (.lambda .anon (substl1 σ tb)) := ⟨final_lambda ρ _ _, hcl⟩
  refine compR_val ρ hv ?_
  choose g hg using body_mem hγ (HJ.snd ht' hΓt) (HJ.snd he' hΓt)
  rw [den_lam_eq hE hΓt (HJ.defeq he') (HJ.defeq ht'), M.lam_eq _ hl _ g (fun x => (hg x).symm), den_forallE_eq hE hΓt (HJ.defeq ht'),
    M.decode_tyVal]
  refine S.relO_enc.2 ((S.rel_pi _ _ hl _ _).2 ⟨hv, fun x vx hvx hrx => ?_⟩)
  rw [ModelCore.piElt, (M.piEquiv _ _).apply_symm_apply]
  have C := ih _ _ (hP' γ σ _ vx hσ hvx (S.relO_enc.2 hrx))
  rw [HJ.decode hΓt (ctxVal_snoc hγ x) ht', ← hg x] at C
  refine compR_fwd (fun r hr => (ev_app_lambda ρ hvx.1).2 ?_) (compR_mono ρ (fun w hw => S.relO_enc.1 hw) C)
  rwa [csubst_substl1 hvx.2 _ _ hσc]

end cases

/-- A type with its judgement in `J` has a value of its level. -/
theorem JSound.val (HJ : JSound E H J) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {T : Expr ζ 0 n} {l : Level 0} (hT : J Γ T T (.sort l))
    (δ : Fin n → M.Obj) (hδ : CtxVal E M H ν0 Γ δ) : ∃ c, den E M H ν0 Γ T δ = M.tyVal ⟨l.eval ν0, c⟩ :=
  mem_sortVal_iff.mp (den_sort (E := E) (H := H) (Γ := Γ) .. ▸ (HJ.snd hT hΓ δ hδ).2)

/-- A telescope with its judgements in `J` has semantic types. -/
theorem TeleJ.sem (HJ : JSound E H J) {n : ℕ} {Γ : Ctx ζ 0 0 n} : ∀ {b : ℕ} {Δ : Ctx ζ 0 n b}, TeleJ J Γ Δ → E[Γ ++ Δ] ⊢ ok →
    SemTele E M H ν0 Γ Δ
  | _, .nil, _, _ => trivial
  | _, .snoc Δ A, hT, hok => by
    obtain ⟨h, l, hA⟩ : TeleJ J Γ Δ ∧ ∃ l, J (Γ ++ Δ) A A (.sort l) := hT
    have hok' : E[Γ ++ Δ] ⊢ ok := by cases (show E[(Γ ++ Δ).snoc A] ⊢ ok from hok); assumption
    exact ⟨TeleJ.sem HJ h hok', l, HJ.defeq hA, HJ.val hok' hA⟩

/-- The context of the type `Δ.pi B` of a judgement of `J`. -/
theorem JSound.tele_ok (HJ : JSound E H J) {n b : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {Δ : Ctx ζ 0 n b} {f : Expr ζ 0 n} {B : Expr ζ 0 b}
    (h : J Γ f f (Δ.pi B)) : E[Γ ++ Δ] ⊢ ok :=
  have ⟨_, hl⟩ := (HJ.defeq h).regular
  (Ctx.pi_isType_inv Δ hΓ hl).1

/-- `□` applied to values runs to `□`. -/
theorem ev_box_apps : ∀ l : List LBTerm, (∀ a ∈ l, Val ρ a) → Ev ρ (mkApps .box l) .box := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ => (final_box ρ).1
  | append_singleton l a ih =>
    intro h
    rw [mkApps_concat]
    exact Ev.box (ih fun b hb => h b (List.mem_append_left _ hb)) (h a (by simp)).1.1

/-- **A term whose type is an arity** is realised by `□`. -/
theorem realJ_arity (hE : EnvWF E) (HJ : JSound E H J) {n k : ℕ} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop}
    (hP : EnvOK E H P Γ) (hΓ : E[Γ] ⊢ ok) {e : Expr ζ 0 n} (Δ : Ctx ζ 0 n (n + k)) (v : Level 0) (hΔ : TeleJ J Γ Δ)
    (he : J Γ e e (Δ.pi (.sort v))) : RealP E H S P Γ e (Δ.pi (.sort v)) .box := by
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  have hok := HJ.tele_ok hΓ he
  have hv : E[Γ ++ Δ] ⊢ .sort v : .sort (.succ v) := .sortDF
  have hvs : ∀ δ, CtxVal E M H ν0 (Γ ++ Δ) δ → ∃ c, den E M H ν0 (Γ ++ Δ) (.sort v) δ = M.tyVal ⟨(Level.succ v).eval ν0, c⟩ :=
    fun δ _ => by rw [Level.eval_succ]; exact ⟨M.univ _, den_sort ..⟩
  have hm₀ := (HJ.snd he hΓ γ hγ).2
  have hm := hm₀
  have hd := decode_den_pi hE Δ hok (hΔ.sem HJ hok) hv hvs hγ
  rw [hd] at hm ⊢
  rw [substl_box]
  have hl : (Level.succ v).eval ν0 ≠ 0 := by rw [Level.eval_succ]; exact Nat.succ_ne_zero _
  refine compR_val ρ (val_box ρ) ((relO_piLv_iff hE Δ hok (hΔ.sem HJ hok) hl hγ _ hm _).2 (piRelL_of_full (val_box ρ) Δ
    (fun j _ ws hws => ⟨_, ev_box_apps _ (fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact hws i), val_box ρ⟩)
    fun tv ws hR => ?_))
  have hws := ev_box_apps (ρ := ρ) (List.ofFn ws) fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact relTeleL_closed hR i
  have hδ := ctxVal_of_relTeleL hγ hR
  have hm' := mem_appChain_pi hE Δ hok (hΔ.sem HJ hok) hv hvs hm₀ tv hδ
  refine ⟨⟨_, hws⟩, fun r hr => ?_⟩
  rw [Ev.det hr hws]
  rw [den_sort] at hm' ⊢
  rw [decode_sortVal] at hm'
  rw [Level.eval_succ, sortVal, M.decodeAt_tyVal']
  exact ⟨val_box ρ, S.relO_univ.2 ⟨hm', rfl⟩⟩

end Pm.NaturalModel.E4.Gen
