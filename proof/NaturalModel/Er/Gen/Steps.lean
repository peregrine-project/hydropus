import NaturalModel.Er.Gen.FixEv

/-!
# The steps of a context: weakening, new variables, guards

For each operation on contexts (`Cx.over`, `bind`, `bindFix`, `guard`, `ext`, `letv`) the lemma that it
keeps typed contexts (`cxWF_…`) and the lemma that it keeps realizers (`rsubG_…`).

`apL_use`: the use of `ApL` at a typed application whose arguments are realised.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK (RelTeleL relTeleL_snoc appChain_snoc)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {L : Type} {R : Measure M L}

/-! ## Weakening -/

theorem varOK_congr {n n' : Nat} {Γ : Ctx ζ 0 0 n} {Γ' : Ctx ζ 0 0 n'} {γ : Fin n → M.Obj}
    {γ' : Fin n' → M.Obj} {w : Expr ζ 0 n → Expr ζ 0 n'} {T e : Expr ζ 0 n} {t : LBTerm}
    {o : Option (Mark ζ L n)} (hT : den E M H ν0 Γ' (w T) γ' = den E M H ν0 Γ T γ)
    (he : den E M H ν0 Γ' (w e) γ' = den E M H ν0 Γ e γ)
    (hm : ∀ μ, o = some μ → ∀ p, p ∈ μ.prm ∨ p ∈ μ.cur →
      den E M H ν0 Γ' (w p) γ' = den E M H ν0 Γ p γ)
    (h : VarOK E H S R Γ γ T e t o) :
    VarOK E H S R Γ' γ' (w T) (w e) t (o.map fun μ => μ.over w) := by
  cases o with
  | none => simp only [VarOK, Option.map_none] at h ⊢; rw [hT, he]; exact h
  | some μ =>
    simp only [VarOK, Option.map_some, Mark.over, List.map_map] at h ⊢
    have h1 : μ.prm.map ((fun p => den E M H ν0 Γ' p γ') ∘ w) =
        μ.prm.map fun p => den E M H ν0 Γ p γ :=
      List.map_congr_left fun p hp => hm μ rfl p (.inl hp)
    have h2 : μ.cur.map ((fun p => den E M H ν0 Γ' p γ') ∘ w) =
        μ.cur.map fun p => den E M H ν0 Γ p γ :=
      List.map_congr_left fun p hp => hm μ rfl p (.inr hp)
    rw [hT, he, h1, h2]
    exact h

theorem cxWF_over {m n n' : Nat} {C : Cx ζ L m n} (hC : CxWF E C) {Δ : Ctx ζ 0 n n'}
    {w : Expr ζ 0 n → Expr ζ 0 n'} (hΓ' : E[C.Γ ++ Δ] ⊢ ok)
    (hw : ∀ e, Typed E C.Γ e → Typed E (C.Γ ++ Δ) (w e)) : CxWF E (C.over Δ w) where
  ctx := hΓ'
  s v := hw _ (hC.s v)
  eqs p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨hw _ (hC.eqs q hq).1, hw _ (hC.eqs q hq).2⟩
  mrk v μ hμ := by
    obtain ⟨μ', h', rfl⟩ := Option.map_eq_some_iff.1 hμ
    have := hC.mrk v μ' h'
    constructor
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hw _ (this.1 q hq)
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hw _ (this.2 q hq)

theorem rsubG_over {m n n' : Nat} {C : Cx ζ L m n} (hC : CxWF E C) {Δ : Ctx ζ 0 n n'}
    {w : Expr ζ 0 n → Expr ζ 0 n'} {γ : Fin n → M.Obj} {γ' : Fin n' → M.Obj}
    (hw : ∀ e T, E[C.Γ] ⊢ e : T → E[C.Γ ++ Δ] ⊢ w e : w T)
    (hd : ∀ e, Typed E C.Γ e → den E M H ν0 (C.Γ ++ Δ) (w e) γ' = den E M H ν0 C.Γ e γ)
    (hγ' : CtxVal E M H ν0 (C.Γ ++ Δ) γ') {v : Fin m → LBTerm} (h : RSubG E H S R C γ v) :
    RSubG E H S R (C.over Δ w) γ' v := by
  obtain ⟨-, hG, hv⟩ := h
  refine ⟨hγ', fun p hp => ?_, fun x => ⟨(hv x).1, ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (hd _ (hC.eqs q hq).1).trans ((hG q hq).trans (hd _ (hC.eqs q hq).2).symm)
  · obtain ⟨T, hT, hx⟩ := (hv x).2
    obtain ⟨l, hTl⟩ := hT.regular
    exact ⟨w T, hw _ _ hT, varOK_congr (hd _ ⟨_, hTl⟩) (hd _ ⟨_, hT⟩) (fun μ hμ p hp =>
      hd _ (hp.elim ((hC.mrk x μ hμ).1 p) ((hC.mrk x μ hμ).2 p))) hx⟩

/-! ## New variables of the scope, and guards -/

theorem cxWF_bind {m n k : Nat} {C : Cx ζ L m n} (hC : CxWF E C) {xs : Fin k → Expr ζ 0 n}
    (hx : ∀ a, Typed E C.Γ (xs a)) : CxWF E (C.bind xs) where
  ctx := hC.ctx
  s v := by
    refine Fin.addCases (fun v => ?_) (fun a => ?_) v
    · simpa only [Cx.bind, Fin.append_left] using hC.s v
    · simpa only [Cx.bind, Fin.append_right] using hx a
  eqs := hC.eqs
  mrk v μ := by
    refine Fin.addCases (fun v => ?_) (fun a => ?_) v
    · simpa only [Cx.bind, Fin.append_left] using hC.mrk v μ
    · simp only [Cx.bind, Fin.append_right]
      intro h; cases h

theorem rsubG_bind {m n k : Nat} {C : Cx ζ L m n} {xs : Fin k → Expr ζ 0 n} {γ : Fin n → M.Obj}
    {v : Fin m → LBTerm} (h : RSubG E H S R C γ v) {ws : Fin k → LBTerm}
    (hw : ∀ a, Val ρ (ws a) ∧ ∃ T, (E[C.Γ] ⊢ xs a : T) ∧
      S.RelO (M.decode (den E M H ν0 C.Γ T γ)) (den E M H ν0 C.Γ (xs a) γ) (ws a)) :
    RSubG E H S R (C.bind xs) γ (Fin.append v ws) := by
  refine ⟨h.1, h.2.1, fun x => ?_⟩
  refine Fin.addCases (fun x => ?_) (fun a => ?_) x
  · simpa only [Cx.bind, Fin.append_left] using h.2.2 x
  · simpa only [Cx.bind, Fin.append_right, VarOK] using hw a

theorem cxWF_bindFix {m n k : Nat} {C : Cx ζ L m n} (hC : CxWF E C) {fs : Fin k → Expr ζ 0 n}
    {μs : Fin k → Mark ζ L n} (hx : ∀ a, Typed E C.Γ (fs a))
    (hμ : ∀ a, (∀ p ∈ (μs a).prm, Typed E C.Γ p) ∧ ∀ p ∈ (μs a).cur, Typed E C.Γ p) :
    CxWF E (C.bindFix fs μs) where
  ctx := hC.ctx
  s v := by
    refine Fin.addCases (fun v => ?_) (fun a => ?_) v
    · simpa only [Cx.bindFix, Fin.append_left] using hC.s v
    · simpa only [Cx.bindFix, Fin.append_right] using hx a
  eqs := hC.eqs
  mrk v μ := by
    refine Fin.addCases (fun v => ?_) (fun a => ?_) v
    · simpa only [Cx.bindFix, Fin.append_left] using hC.mrk v μ
    · simp only [Cx.bindFix, Fin.append_right]
      intro h; cases h; exact hμ a

theorem rsubG_bindFix {m n k : Nat} {C : Cx ζ L m n} {fs : Fin k → Expr ζ 0 n}
    {μs : Fin k → Mark ζ L n} {γ : Fin n → M.Obj} {v : Fin m → LBTerm} (h : RSubG E H S R C γ v)
    {ws : Fin k → LBTerm} (hw : ∀ a, Val ρ (ws a) ∧ ∃ T, (E[C.Γ] ⊢ fs a : T) ∧
      VarOK E H S R C.Γ γ T (fs a) (ws a) (some (μs a))) :
    RSubG E H S R (C.bindFix fs μs) γ (Fin.append v ws) := by
  refine ⟨h.1, h.2.1, fun x => ?_⟩
  refine Fin.addCases (fun x => ?_) (fun a => ?_) x
  · simpa only [Cx.bindFix, Fin.append_left] using h.2.2 x
  · simpa only [Cx.bindFix, Fin.append_right] using hw a

theorem cxWF_guard {m n : Nat} {C : Cx ζ L m n} (hC : CxWF E C) {a b : Expr ζ 0 n}
    (ha : Typed E C.Γ a) (hb : Typed E C.Γ b) : CxWF E (C.guard a b) where
  ctx := hC.ctx
  s := hC.s
  eqs p hp := by
    rcases List.mem_cons.1 hp with rfl | hp
    exacts [⟨ha, hb⟩, hC.eqs p hp]
  mrk := hC.mrk

theorem rsubG_guard {m n : Nat} {C : Cx ζ L m n} {a b : Expr ζ 0 n} {γ : Fin n → M.Obj}
    {v : Fin m → LBTerm} (h : RSubG E H S R C γ v)
    (hab : den E M H ν0 C.Γ a γ = den E M H ν0 C.Γ b γ) : RSubG E H S R (C.guard a b) γ v :=
  ⟨h.1, fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    exacts [hab, h.2.1 p hp], h.2.2⟩

theorem cxWF_guards {m n : Nat} {C : Cx ζ L m n} (hC : CxWF E C) {G : Guards ζ n}
    (hG : ∀ p ∈ G, Typed E C.Γ p.1 ∧ Typed E C.Γ p.2) : CxWF E (C.guards G) where
  ctx := hC.ctx
  s := hC.s
  eqs p hp := (List.mem_append.1 hp).elim (hG p) (hC.eqs p)
  mrk := hC.mrk

theorem rsubG_guards {m n : Nat} {C : Cx ζ L m n} {G : Guards ζ n} {γ : Fin n → M.Obj}
    {v : Fin m → LBTerm} (h : RSubG E H S R C γ v) (hG : GuardsOK E H C.Γ G γ) :
    RSubG E H S R (C.guards G) γ v :=
  ⟨h.1, fun p hp => (List.mem_append.1 hp).elim (hG p) (h.2.1 p), h.2.2⟩

/-! ## A `λ` and a kept `let` -/

theorem cxWF_ext {m n : Nat} {C : Cx ζ L m n} (hC : CxWF E C) {t : Expr ζ 0 n}
    (ht : E[C.Γ] ⊢ t typ) : CxWF E (C.ext t) := by
  have hΓt : E[C.Γ.snoc t] ⊢ ok := hC.ctx.snoc ht
  have hw : ∀ e, Typed E C.Γ e → Typed E (C.Γ.snoc t) e.wk := fun e ⟨T, h⟩ => ⟨_, h.wk t⟩
  refine ⟨hΓt, fun v => ?_, fun p hp => ?_, fun v μ hμ => ?_⟩
  · cases v using Fin.lastCases with
    | last => simpa only [Cx.ext, Subst.lift_last] using ⟨_, hΓt.var (Fin.last n)⟩
    | cast v => simpa only [Cx.ext, Subst.lift_castSucc] using hw _ (hC.s v)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨hw _ (hC.eqs q hq).1, hw _ (hC.eqs q hq).2⟩
  · cases v using Fin.lastCases with
    | last => simp only [Cx.ext, Fin.snoc_last] at hμ; cases hμ
    | cast v =>
      simp only [Cx.ext, Fin.snoc_castSucc] at hμ
      obtain ⟨μ', h', rfl⟩ := Option.map_eq_some_iff.1 hμ
      have := hC.mrk v μ' h'
      constructor
      · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hw _ (this.1 q hq)
      · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hw _ (this.2 q hq)

theorem rsubG_ext (hE : EnvWF E) {m n : Nat} {C : Cx ζ L m n} (hC : CxWF E C) {t : Expr ζ 0 n}
    (ht : E[C.Γ] ⊢ t typ) {γ : Fin n → M.Obj} {v : Fin m → LBTerm} (h : RSubG E H S R C γ v)
    {x : M.Obj} {w : LBTerm} (hw : Val ρ w)
    (hr : S.RelO (M.decode (den E M H ν0 C.Γ t γ)) x w) :
    RSubG E H S R (C.ext t) (Fin.snoc (α := fun _ => M.Obj) γ x)
      (Fin.snoc (α := fun _ => LBTerm) v w) := by
  obtain ⟨hγ, hG, hv⟩ := h
  have hΓt : E[C.Γ.snoc t] ⊢ ok := hC.ctx.snoc ht
  have hd : ∀ e, Typed E C.Γ e → den E M H ν0 (C.Γ.snoc t) e.wk
      (Fin.snoc (α := fun _ => M.Obj) γ x) = den E M H ν0 C.Γ e γ := fun e ⟨T, h⟩ =>
    (substFacts hE).wk hC.ctx ht h γ x
  refine ⟨⟨by simpa using hγ, by simpa using S.relO_mem hr⟩, fun p hp => ?_, fun y => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (hd _ (hC.eqs q hq).1).trans ((hG q hq).trans (hd _ (hC.eqs q hq).2).symm)
  cases y using Fin.lastCases with
  | last =>
    simp only [Cx.ext, Fin.snoc_last, Subst.lift_last]
    have hvar := hΓt.var (Fin.last n)
    rw [Ctx.get_last] at hvar
    obtain ⟨u, hu⟩ := ht
    refine ⟨hw, t.wk, hvar, ?_⟩
    simp only [VarOK]
    rw [hd _ ⟨_, hu⟩, den_var, Fin.snoc_last]
    exact hr
  | cast y =>
    simp only [Cx.ext, Fin.snoc_castSucc, Subst.lift_castSucc]
    obtain ⟨hvy, T, hT, hx⟩ := hv y
    obtain ⟨l, hTl⟩ := hT.regular
    exact ⟨hvy, T.wk, hT.wk t, varOK_congr (hd _ ⟨_, hTl⟩) (hd _ ⟨_, hT⟩) (fun μ hμ p hp =>
      hd _ (hp.elim ((hC.mrk y μ hμ).1 p) ((hC.mrk y μ hμ).2 p))) hx⟩

theorem cxWF_letv {m n : Nat} {C : Cx ζ L m n} (hC : CxWF E C) {a : Expr ζ 0 n}
    (ha : Typed E C.Γ a) : CxWF E (C.letv a) := by
  refine ⟨hC.ctx, fun v => ?_, hC.eqs, fun v μ hμ => ?_⟩
  · cases v using Fin.lastCases with
    | last => simpa only [Cx.letv, Subst.extend_last] using ha
    | cast v => simpa only [Cx.letv, Subst.extend_castSucc] using hC.s v
  · cases v using Fin.lastCases with
    | last => simp only [Cx.letv, Fin.snoc_last] at hμ; cases hμ
    | cast v => simp only [Cx.letv, Fin.snoc_castSucc] at hμ; exact hC.mrk v μ hμ

theorem rsubG_letv {m n : Nat} {C : Cx ζ L m n} {a T : Expr ζ 0 n} (ha : E[C.Γ] ⊢ a : T)
    {γ : Fin n → M.Obj} {v : Fin m → LBTerm} (h : RSubG E H S R C γ v) {w : LBTerm} (hw : Val ρ w)
    (hr : S.RelO (M.decode (den E M H ν0 C.Γ T γ)) (den E M H ν0 C.Γ a γ) w) :
    RSubG E H S R (C.letv a) γ (Fin.snoc (α := fun _ => LBTerm) v w) := by
  refine ⟨h.1, h.2.1, fun y => ?_⟩
  cases y using Fin.lastCases with
  | last => simpa only [Cx.letv, Fin.snoc_last, Subst.extend_last, VarOK] using ⟨hw, T, ha, hr⟩
  | cast y => simpa only [Cx.letv, Fin.snoc_castSucc, Subst.extend_castSucc] using h.2.2 y

/-! ## Use of a marked variable -/

/-- **`ApL` at a typed application**: if the arguments are realised by computations, they have values
`vs`, and `Q` holds of the values of the arguments, the type and the value of the application, and
the application to `vs`. -/
theorem apL_use (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) {f Tf : Expr ζ 0 n}
    (hf : E[Γ] ⊢ f : Tf) {t : LBTerm} : ∀ {k : Nat} {as : Fin k → Expr ζ 0 n} {ta : Fin k → LBTerm}
      {T : Expr ζ 0 n} {l : Level 0} {Q : List M.Obj → M.Ty → M.Obj → LBTerm → Prop},
      E[Γ] ⊢ f.apps as : T → E[Γ] ⊢ T : .sort l → l.eval ν0 ≠ 0 →
      ApL S k Q (M.decode (den E M H ν0 Γ Tf γ)) (den E M H ν0 Γ f γ) t →
      (∀ a T', E[Γ] ⊢ as a : T' →
        Comp S (M.decode (den E M H ν0 Γ T' γ)) (den E M H ν0 Γ (as a) γ) (ta a)) →
      ∃ vs : Fin k → LBTerm, (∀ a, Ev ρ (ta a) (vs a)) ∧
        Q (List.ofFn fun a => den E M H ν0 Γ (as a) γ) (M.decode (den E M H ν0 Γ T γ))
          (den E M H ν0 Γ (f.apps as) γ) (mkApps t (List.ofFn vs))
  | 0, as, ta, T, l, Q, hT, _, _, hQ, _ => by
    refine ⟨Fin.elim0, fun a => a.elim0, ?_⟩
    rw [Expr.apps_zero] at hT ⊢
    rw [← den_types_eq hE HS hΓ hf hT hγ]
    exact hQ
  | k + 1, as, ta, T, l, Q, hT, hTl, hl, hQ, ha => by
    rw [Expr.apps_last] at hT ⊢
    obtain ⟨t₁, t', hg, ha₁, hT'⟩ := hT.app_inv
    obtain ⟨lπ, hπ⟩ := hg.regular
    obtain ⟨l₁, l₂, hd, hcod, hπl⟩ := hπ.forallE_ty_inv
    have hΓt := hΓ.snoc ⟨_, hd⟩
    have hi := hcod.inst_congr ha₁
    -- the level of the codomain
    have hl₂ : l₂.eval ν0 ≠ 0 := by
      have h1 := decode_of_typ hE HS hΓ hTl hγ
      have h2 := decode_of_typ hE HS hΓ hi hγ
      rw [den_of_typeEq hE HS hΓ hT' hγ, h2] at h1
      have := congrArg Sigma.fst h1
      simp only at this
      rw [this]; exact hl
    have hπ' : E[Γ] ⊢ .forallE t₁ t' : .sort (l₁.imax l₂) := .forallEDF hd hcod hcod
    have hπ0 : (l₁.imax l₂).eval ν0 ≠ 0 := by
      rw [Level.eval_imax]; exact ModelCore.imax_ne_zero hl₂
    obtain ⟨vs, hvs, h1⟩ := apL_use hE HS hΓ hγ hf hg hπ' hπ0 (apL_succ.1 hQ)
      fun a T' h => ha a.castSucc T' h
    have CA := ha (Fin.last k) _ ha₁
    obtain ⟨wa, hwa⟩ := CA.1
    obtain ⟨hva, x, hx, hrx⟩ := CA.2 wa hwa
    rw [den_forallE_eq hE hΓt hcod, M.decode_tyVal] at h1
    have h2 := h1 _ _ _ hl₂ rfl x wa hva hrx
    refine ⟨Fin.snoc (α := fun _ => LBTerm) vs wa, fun a => ?_, ?_⟩
    · cases a using Fin.lastCases with
      | last => simpa using hwa
      | cast a => simpa using hvs a
    rw [ofFn_snoc', mkApps_concat, List.ofFn_succ_last, den_app, ← hx,
      den_of_typeEq hE HS hΓ hT' hγ, (substFacts hE).inst hΓ hcod ha₁ γ, ← hx,
      decode_of_typ hE HS hΓt hcod (ctxVal_snoc hγ x)]
    exact h2

end NaturalModel.E4.Gen
