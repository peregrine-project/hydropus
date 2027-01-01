import NaturalModel.Er.Gen.WalkSelf

/-!
# The walk at a step of computation

`walkRed_snd`: the source is replaced by the result of a `β`- or a `δ`-step, and the emitted term by the result of the
same step, if it has the redex too. The kernel terms are definitionally equal, and every value of the new λ□ term is a
value of the old one (`SimE`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an anL anB anD an_mkApps length_anD)
open NaturalModel.LBEvalFuel (substlAt AllClosed)
open EraseProof.Extend (ConstsIn_mkAppN)

/-! ## Binder names and substitution -/

mutual
theorem an_lbLift (n : Nat) : ∀ (t : LBTerm) (k : Nat), an (lbLift n k t) = lbLift n k (an t)
  | .box, _ | .fvar _, _ | .const _, _ | .prim _, _ => rfl
  | .bvar i, k => by by_cases h : k ≤ i <;> simp [lbLift, an, h]
  | .lambda na b, k => by simp only [lbLift, an, an_lbLift n b (k + 1)]
  | .letIn na b b', k => by simp only [lbLift, an, an_lbLift n b k, an_lbLift n b' (k + 1)]
  | .app u v, k => by simp only [lbLift, an, an_lbLift n u k, an_lbLift n v k]
  | .construct i c as, k => by simp only [lbLift, an, anL_lbLift n as k]
  | .case ip c brs, k => by simp only [lbLift, an, an_lbLift n c k, anB_lbLift n brs k]
  | .proj p c, k => by simp only [lbLift, an, an_lbLift n c k]
  | .fix defs i, k => by simp only [lbLift, an, length_anD, anD_lbLift n defs (k + defs.length)]
theorem anL_lbLift (n : Nat) : ∀ (as : List LBTerm) (k : Nat), anL (lbLiftL n k as) = lbLiftL n k (anL as)
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, anL, an_lbLift n a k, anL_lbLift n as k]
theorem anB_lbLift (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    anB (lbLiftB n k bs) = lbLiftB n k (anB bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [lbLiftB, anB, an_lbLift n b (k + ns.length), anB_lbLift n bs k, List.length_replicate]
theorem anD_lbLift (n : Nat) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), anD (lbLiftD n k ds) = lbLiftD n k (anD ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by simp only [lbLiftD, anD, an_lbLift n b k, anD_lbLift n ds k]
end

mutual
theorem an_instAt (a : LBTerm) : ∀ (t : LBTerm) (k : Nat), an (instAt a k t) = instAt (an a) k (an t)
  | .box, _ | .fvar _, _ | .const _, _ | .prim _, _ => rfl
  | .bvar i, k => by
    simp only [instAt, an]
    split
    · rfl
    · split
      · exact an_lbLift k a 0
      · rfl
  | .lambda na b, k => by simp only [instAt, an, an_instAt a b (k + 1)]
  | .letIn na b b', k => by simp only [instAt, an, an_instAt a b k, an_instAt a b' (k + 1)]
  | .app u v, k => by simp only [instAt, an, an_instAt a u k, an_instAt a v k]
  | .construct i c as, k => by simp only [instAt, an, anL_instAt a as k]
  | .case ip c brs, k => by simp only [instAt, an, an_instAt a c k, anB_instAt a brs k]
  | .proj p c, k => by simp only [instAt, an, an_instAt a c k]
  | .fix defs i, k => by simp only [instAt, an, length_anD, anD_instAt a defs (k + defs.length)]
theorem anL_instAt (a : LBTerm) : ∀ (as : List LBTerm) (k : Nat), anL (instAtL a k as) = instAtL (an a) k (anL as)
  | [], _ => rfl
  | b :: as, k => by simp only [instAtL, anL, an_instAt a b k, anL_instAt a as k]
theorem anB_instAt (a : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    anB (instAtB a k bs) = instAtB (an a) k (anB bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [instAtB, anB, an_instAt a b (k + ns.length), anB_instAt a bs k, List.length_replicate]
theorem anD_instAt (a : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    anD (instAtD a k ds) = instAtD (an a) k (anD ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by simp only [instAtD, anD, an_instAt a b k, anD_instAt a ds k]
end

/-! ## Steps at the head of a spine -/

variable {ρ : RParams}

theorem SimE.mkApps {m : Nat} : ∀ {as : List LBTerm} {f f' : LBTerm}, SimE ρ m f f' →
    SimE ρ m (EraseProof.mkApps f as) (EraseProof.mkApps f' as)
  | [], _, _, h => h
  | a :: as, _, _, h => SimE.mkApps (as := as) (SimE.app h (SimE.refl a))

theorem ev_mkApps_head : ∀ {as : List LBTerm} {f f' : LBTerm}, (∀ v, Ev ρ f v → Ev ρ f' v) →
    ∀ v, Ev ρ (mkApps f as) v → Ev ρ (mkApps f' as) v
  | [], _, _, h, v, hv => h v hv
  | a :: as, f, f', h, v, hv => ev_mkApps_head (as := as) (f := .app f a) (f' := .app f' a) (fun v hv => by
      obtain ⟨wf, wa, h1, h2, h3⟩ := Ev.appSplit.1 hv
      exact Ev.appSplit.2 ⟨wf, wa, h _ h1, h2, h3⟩) v hv

/-- **`β` at the head of a spine as a `let`.** The other arguments move below the `let`. -/
theorem SimE.betaLetApps {m : Nat} (hcl : EvClosed ρ) {a b : LBTerm} {ts : List LBTerm} (ha : closedn m a = true) :
    SimE ρ m (EraseProof.mkApps (.app (.lambda .anon b) a) ts)
      (.letIn .anon a (EraseProof.mkApps b (ts.map (lbLift 1 0)))) := by
  intro w hw v h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_letIn] at h
  rw [NaturalModel.Asm.substl_mkApps, LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_app,
    LBEvalFuel.substlAt_lambda]
  cases h.inv with
  | zeta h1 h2 =>
    rename_i va
    have hva : closedn 0 va = true := hcl _ _ (closed_substl' (rl_closed hw) (by rw [length_rl]; exact ha)) h1
    have hc1 : AllClosed ([va] : List LBTerm) := fun t ht => by
      rw [List.mem_singleton.1 ht]; exact hva
    have e0 : ∀ t, csubst va 0 (substlAt 1 (rl w) t) = substl (([va] : List LBTerm) ++ rl w) t := fun t =>
      LBEvalFuel.substl_substlAt hc1 (rl w) t (rl_closed hw)
    rw [show (0 : Nat) + 1 = 1 from rfl, e0, NaturalModel.Asm.substl_mkApps, ← e0, List.map_map] at h2
    have e1 : (substl (([va] : List LBTerm) ++ rl w)) ∘ (lbLift 1 0) = substl (rl w) :=
      funext fun t => NaturalModel.EraseSim3.substl_append_lift ([va]) (rl w) t
    rw [e1] at h2
    exact ev_mkApps_head (fun v hv => .beta (NaturalModel.SetModel.Real.final_lambda ρ _ _).1 h1 hv) v h2
  | atom ha => exact absurd ha Bool.false_ne_true

variable {ζ : Sigs}

section erv

variable {L : Type} {E : Env ζ} {X : Sys ζ L} {m n : Nat} {C : Cx ζ L m n}

theorem ErV.run {T : Metalean.Expr ζ 0 n} {tb tb' : LBTerm} (hs : X.Sim m tb tb') (hc : closedn m tb = true)
    (h : ErV E X C T tb') : ErV E X C T tb := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, .run hs hc h⟩

/-- A `let` of λ□ that the kernel term does not have. -/
theorem ErV.letV (hX : CvIn E X) (hC : C.Cover) {v b : Metalean.Expr ζ 0 n} {va tb : LBTerm} (hvT : Typed E C.Γ v)
    (hb : Typed E C.Γ b) (hv : ErV E X C v va) (h : ErV E X (C.letv v) b tb) : ErV E X C b (.letIn .anon va tb) := by
  obtain ⟨Tv, hTv⟩ := hvT
  obtain ⟨U, hU⟩ := hb
  obtain ⟨u, hu⟩ := hTv.regular
  obtain ⟨l, hl⟩ := hU.regular
  refine (ErV.letE (A := Tv) hX hC ⟨U, hU⟩ hv h).conv hX hC (.symm (.defeq (T := U) ?_))
  have z := Defeq.zeta (e' := b.wk) hu hTv hl (by rw [Metalean.Expr.inst_wk]; exact hU)
  rwa [Metalean.Expr.inst_wk] at z

end erv

/-! ## The kernel side -/

section src

variable {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {lps : List Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n}
  {Δ : MLCtx ζ lps.length n}

/-- Another head of a translated spine. -/
theorem trM_head (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {g : Expr} {as : List Expr} {f' g' F T : Metalean.Expr ζ lps.length n}
    {as' : List (Metalean.Expr ζ lps.length n)} (hg : TrM E B lps Γ Δ g g')
    (has : List.Forall₂ (TrM E B lps Γ Δ) as as') (hd : E[Γ] ⊢ f' ≡ g' : F) (hT : E[Γ] ⊢ f'.appList as' : T) :
    ∃ t', TrM E B lps Γ Δ (mkAppN g as.toArray) t' ∧ E[Γ] ⊢ f'.appList as' ≡ t' : T := by
  obtain ⟨t', ht', hred⟩ := TrM.apps hg has
  have h1 := appList_cong hE hΓ hd hT
  exact ⟨t', ht', h1.trans (Metalean.WHRedS.defeq hE hΓ hred h1.right)⟩

/-- **A `β`-redex of the source.** -/
theorem trM_beta (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {x : Name} {A b a : Expr} {bi : BinderInfo}
    {as : List Expr} {t T : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (mkAppN (.lam x A b bi) (a :: as).toArray) t) (hT : E[Γ] ⊢ t : T) :
    ∃ (A' : Metalean.Expr ζ lps.length n) (b' : Metalean.Expr ζ lps.length (n + 1)) (a' : Metalean.Expr ζ lps.length n)
      (as' : List (Metalean.Expr ζ lps.length n)) (F : Metalean.Expr ζ lps.length n) (Tb' : Metalean.Expr ζ lps.length (n + 1)),
      TrM E B lps Γ Δ A A' ∧ TrM E B lps (Γ.snoc A') (Δ.pushLam none) b b' ∧ TrM E B lps Γ Δ a a' ∧
        List.Forall₂ (TrM E B lps Γ Δ) as as' ∧ t = (Metalean.Expr.app (.lam A' b') a').appList as' ∧ E[Γ] ⊢ a' : A' ∧
        E[Γ.snoc A'] ⊢ b' : Tb' ∧ E[Γ] ⊢ .app (.lam A' b') a' ≡ b'.inst a' : F := by
  have hns : ¬ SpecialHead B (.lam x A b bi) := by rintro ⟨c, vs, b, hc, -⟩; cases hc
  obtain ⟨f', as₀, hf, has, rfl⟩ := CasesWhred.trM_spine_inv hns (a :: as) h
  obtain ⟨A', b', rfl, hA, hb⟩ := Steps.trM_lam_inv hf
  cases has with
  | @cons _ a' _ as' ha has =>
    obtain ⟨⟨T₁, hT₁⟩, -⟩ := InstPre.appList_inv (f := .app (.lam A' b') a') (as := as') hT
    obtain ⟨A₂, B₂, hf₂, ha₂, -⟩ := hT₁.app_inv
    obtain ⟨U, hAt, hbt, hTy⟩ := hf₂.lam_inv
    have hlam := hTy.conv hf₂
    have h3 := (TypeEq.forallE_inj hE hΓ hTy).1.conv ha₂
    exact ⟨A', b', a', as', T₁, U, hA, hb, ha, has, rfl, h3, hbt, Metalean.WHRed.beta_defeq hE hΓ hT₁⟩

end src

/-! ## The step -/

section

variable {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ}
  {w : WCtx} {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}

/-- What the form `slf` of a head says. -/
theorem headW_slf {e : Expr} {i : Nat} {m : SelfM} {vs : List Level} (h : headW w e = .slf i m vs) :
    e = .const m.f vs ∧ ∃ sw, w.self = some sw ∧ sw[i]? = some m := by
  unfold headW at h
  split at h
  case h_2 => cases h
  rename_i c' vs'
  split at h
  · rename_i i' m' hsw
    cases h
    obtain ⟨sw, h1, h2⟩ := Option.bind_eq_some_iff.1 hsw
    obtain ⟨h3, rfl⟩ := mem?_some h2
    exact ⟨rfl, sw, h1, h3⟩
  · split at h
    · split at h <;> cases h
    · split at h
      · split at h <;> cases h
      · split at h <;> cases h
      all_goals cases h

/-- What the form `cst` of a head says about the declaration of the head. -/
theorem headW_cst {e : Expr} {c : Name} {vs : List Level} (W : WEnv E P B R N A w us Old) (h : headW w e = .cst c vs) :
    e = .const c vs ∧ (∀ b, B c = some b → b.isSpecial = false) ∧ ¬ w.IsSelf c := by
  unfold headW at h
  split at h
  case h_2 => cases h
  rename_i c' vs'
  split at h
  · cases h
  rename_i hsw
  have hsl : ¬ w.IsSelf c' := by
    rintro ⟨sw, hs, m, hm, he⟩
    rw [hs, Option.bind_some] at hsw
    exact mem?_none.1 hsw m hm he
  split at h
  · split at h <;> cases h
  have key : ∀ ci, findConst w.decls c' = some ci → (∀ i, ci ≠ .inductInfo i) → (∀ i, ci ≠ .ctorInfo i) →
      (∀ i, ci ≠ .recInfo i) → (∀ i, ci ≠ .quotInfo i) → ∀ b, B c' = some b → b.isSpecial = false := by
    intro ci hf h1 h2 h3 h4 b hb
    by_contra hs
    rcases SrcDefeq.special_kind W.prog hb (by simpa using hs) (OracleWhnf.findConst_sub W.sub hf) with
      ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
    all_goals first | exact h1 i h | exact h2 i h | exact h3 i h | exact h4 i h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h
  · rename_i d hf; cases h; exact ⟨rfl, key _ hf (by simp) (by simp) (by simp) (by simp), hsl⟩
  · rename_i d hf; cases h; exact ⟨rfl, key _ hf (by simp) (by simp) (by simp) (by simp), hsl⟩
  · rename_i d hf; cases h; exact ⟨rfl, key _ hf (by simp) (by simp) (by simp) (by simp), hsl⟩
  · cases h

variable {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

theorem lbLift_map_an (ts : List LBTerm) : (ts.map (lbLift 1 0)).map an = (ts.map an).map (lbLift 1 0) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun t _ => an_lbLift 1 t 0

/-- **A step of computation.** -/
theorem walkRed_snd {rec : WalkT} {both : Bool} (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv)
    (hr : Snd E B R ρ N A w us Old rec) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ConstsIn Old e) (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {tb : LBTerm} (hw : walkRed w rec both ls xs k e tb = true) : ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  have hee := (CasesShape.spine_mkAppN e).symm
  have htb : mkApps (lbSpine tb List.nil).1 (lbSpine tb List.nil).2 = tb := lbSpine_eq tb List.nil
  have hord := W.prog.metaOrderOK
  obtain ⟨T, hT⟩ := ht
  unfold walkRed at hw
  split at hw
  · -- `β`
    rename_i x D b bi a as tf ts hsp hlb
    rw [hsp] at hee
    rw [hlb] at htb
    dsimp only at hee htb
    subst hee
    obtain ⟨hoh, hoa⟩ := ConstsIn_mkAppN.1 ho
    have hob : ConstsIn Old b := hoh.2
    have hoa' : ConstsIn Old a := hoa a List.mem_cons_self
    have hoas : ∀ y ∈ as, ConstsIn Old y := fun y hy => hoa y (List.mem_cons_of_mem _ hy)
    obtain ⟨A', b', a', as', F, Tb', hA, hb, ha, has, rfl, haA, hbT, hbeta⟩ := trM_beta W.wf h.ok₀ he hT
    -- the reduct with `a`
    have plain : ∀ tb', rec ls xs k (mkAppN (b.instantiate1' a) as.toArray) tb' = true →
        ErV E (genSys E ρ N A) C (tm us τ ((Metalean.Expr.app (.lam A' b') a').appList as')) (an tb') := by
      intro tb' hw
      obtain ⟨t₁, ht₁, hd₁⟩ := TrM.inst W.wf h.ok₀ hord hb ha haA hbT
      obtain ⟨t', ht', hd'⟩ := trM_head W.wf h.ok₀ ht₁ has
        (hbeta.trans (Defeq.retype W.wf h.ok₀ hd₁.symm hbeta.right)) hT
      exact (hr h (ConstsIn_mkAppN.2 ⟨EraseProof.Extend.ConstsIn_instantiate1' hoa' hob, hoas⟩) ht'
        ⟨_, hd'.right⟩ hw).conv cvIn_gen h.cover (.defeq (h.defeq hd'))
    -- the reduct with a new variable
    have letv : ∀ na ta tb' ts', tb = mkApps (.lambda na tb') (ta :: ts') → closedn xs.length (an tb) = true →
        rec ls xs k a ta = true →
        rec (⟨fv k, x, D, some a⟩ :: ls) (some (fv k, ⟨tagOf xs a, none⟩) :: xs) (k + 1)
          (mkAppN (b.instantiate1' (.fvar (fv k))) as.toArray) (mkApps tb' (ts'.map (lbLift 1 0))) = true →
        ErV E (genSys E ρ N A) C (tm us τ ((Metalean.Expr.app (.lam A' b') a').appList as')) (an tb) := by
      intro na ta tb' ts' htb hcl hw₁ hw₂
      have hx := h.fresh k (Nat.le_refl k)
      have h' := h.pushLet (x := x) hA ha haA (tagOf_snd h ha)
      have hsub : MLCtx.Sub Δ₀ ((some (fv k), .vlet a') :: Δ₀) := by
        refine ⟨fun i t ht => by simpa [MLCtx.findB] using ht, fun y t ht => ?_⟩
        have hy : (fv k == y) = false := by
          rcases Bool.eq_false_or_eq_true (fv k == y) with h | h
          · cases (fvarId_beq_iff (fv k) y).mp h; simp [hx] at ht
          · exact h
        simp [MLCtx.findF, hy, ht]
      have hfv : TrM E B w.lps Γ₀ ((some (fv k), .vlet a') :: Δ₀) (.fvar (fv k)) a' :=
        TrM.fvar (by simp [MLCtx.findF, MLDecl.denote])
      obtain ⟨t₁, ht₁, hd₁⟩ := TrM.inst W.wf h.ok₀ hord (hb.mono hsub.pushLam) hfv haA hbT
      obtain ⟨t', ht', hd'⟩ := trM_head W.wf h.ok₀ ht₁ (has.imp fun _ _ hq => hq.mono hsub)
        (hbeta.trans (Defeq.retype W.wf h.ok₀ hd₁.symm hbeta.right)) hT
      have k₁ := hr h hoa' ha ⟨_, haA⟩ hw₁
      have k₂ := hr h' (ConstsIn_mkAppN.2 ⟨Steps.ConstsIn_inst_fvar hob, hoas⟩) ht' ⟨_, hd'.right⟩ hw₂
      have key := (ErV.letV cvIn_gen h.cover ⟨_, h.defeq haA⟩ ⟨_, h.defeq hd'.right⟩ k₁ k₂).conv cvIn_gen h.cover
        (.defeq (h.defeq hd'))
      rw [h.len] at hcl
      subst htb
      rw [an_mkApps] at hcl ⊢
      rw [an_mkApps, lbLift_map_an] at key
      refine key.run (SimE.betaLetApps hL.ev ?_) hcl
      exact (closedn_mkApps.1 hcl).2 _ (List.mem_map_of_mem List.mem_cons_self)
    split at hw
    · rename_i na tb' ta ts'
      split at hw
      · -- a function
        rename_i y₁ D₁ b₁ bi₁ na₁ u₁
        rw [Bool.and_eq_true] at hw
        have key := plain _ hw.2
        have hcl := hw.1
        rw [h.len] at hcl
        subst htb
        rw [an_mkApps] at hcl ⊢
        rw [an_mkApps, an_instAt] at key
        refine key.run (tb := mkApps (.app (.lambda .anon (an tb')) (an (.lambda na₁ u₁))) (ts'.map an))
          (SimE.mkApps (SimE.beta (HVal.lam ?_))) hcl
        exact (closedn_mkApps.1 hcl).2 (an (.lambda na₁ u₁)) (List.mem_map_of_mem List.mem_cons_self)
      · simp only [Bool.and_eq_true] at hw
        exact letv _ _ _ _ htb.symm hw.1.1 hw.1.2 hw.2
    · exact plain _ hw
  · -- `δ`
    rename_i c vs as tf ts hsp hlb
    rw [hsp] at hee
    rw [hlb] at htb
    dsimp only at hee htb
    subst hee
    obtain ⟨hoc, hoas⟩ := ConstsIn_mkAppN.1 ho
    split at hw
    · rename_i c₁ vs₁ d hhd hfd
      obtain ⟨hc, hns, hsl⟩ := headW_cst W hhd
      cases hc
      have hfP := OracleWhnf.findConst_sub W.sub hfd
      obtain ⟨η, hB, hval⟩ := W.prog.lookup_def hfP
      have hsn : ¬ SpecialHead B (.const c vs) := by
        rintro ⟨c', vs', b, hc, hb, hs⟩
        cases hc
        rw [hns b hb] at hs; cases hs
      obtain ⟨f', as', hf, has, rfl⟩ := CasesWhred.trM_spine_inv hsn as he
      obtain ⟨l, rfl, hlv⟩ := SrcDefeq.trM_const_inv' hB hf
      obtain ⟨⟨F, hF⟩, -⟩ := InstPre.appList_inv hT
      have hd := Metalean.WHRed.defeq W.wf .delta h.ok₀ hF
      have hv := OracleWhnf.trM_closed (Δ := Δ₀) hord h.ok₀ (TrM.instLevels hlv hval) ⟨_, hd.right⟩
      obtain ⟨t', ht', hd'⟩ := trM_head W.wf h.ok₀ hv has hd hT
      have plain : ∀ tb', rec ls xs k (mkAppN (Pure.instLevels d.levelParams vs d.value) as.toArray) tb' = true →
          ErV E (genSys E ρ N A) C (tm us τ ((Metalean.Expr.const η l).appList as')) (an tb') := fun tb' hw =>
        (hr h (ConstsIn_mkAppN.2 ⟨EraseProof.Extend.ConstsIn_instLevels (W.old hoc hsl hfd), hoas⟩) ht'
          ⟨_, hd'.right⟩ hw).conv cvIn_gen h.cover (.defeq (h.defeq hd'))
      dsimp only at hw
      split at hw
      · rename_i kn
        split at hw
        · split at hw
          · rename_i b hb
            simp only [Bool.and_eq_true] at hw
            obtain ⟨⟨⟨-, hc0⟩, hcl⟩, hw⟩ := hw
            have key := plain _ hw
            rw [h.len] at hcl
            subst htb
            rw [an_mkApps] at hcl ⊢
            rw [an_mkApps] at key
            exact key.run (SimE.mkApps (SimE.delta (hL.body hb) rfl hc0)) hcl
          · cases hw
        · exact plain _ hw
      · exact plain _ hw
    · cases hw
  · cases hw

end

end NaturalModel.E4.Gen
