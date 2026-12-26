import EraseProof.Machine.Trav.M.CasesBox
import EraseProof.Core.StepsCasesCase
import EraseProof.Machine.Iface8.DepA

/-!
# The `case` branch of `visitCases` at `.machine`

The copy of `Core/StepsCasesCase.lean` for the `.machine` specification of the traversal of expressions: the alternatives under their fields'
binders (`lambdaOrIntroM_spec`, `visitAltM_spec`, `ErasesAltM.absN`), `visitCasesOn` on an
inductive other than `Nat` and `Int` (`visitCasesOnM_spec`), and the saturated spine erased to a
λ□ `case` (`casesSatM_case`, rule `ErasesM.cases`). The fragment test `Q` passes to opened
alternatives (`FragLAM.lamQ`, `hQfvapp`), and its `casesOn` spines are not headed by `Nat.casesOn`
or `Int.casesOn` (`hQci`; the `Nat` branch is `casesNat`, `Trav/CasesNat.lean`).

Counterpart: the `tCase` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tCase` (`MR E/Extract.v:111`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM ErasesAltM)
open Metalean (Defeq TypeEq EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame StepsCases StepsCasesCase

/-! ## The λs of an alternative and the `Π`s of its type -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- Abstracting `x` into the bound variable `d`, on both sides, keeps the erasure of an
alternative, when the λ□ body has no loose index from `d` on below the alternative's binders and
`x` is no fix variable (`AbsFV.FixRel`). -/
theorem ErasesAltM.absN {σ : EvalEnv} (x : FVarId)
    (hty : ∀ c ci, findDecl σ.decls c = some ci →
      AbsFV.LBV 0 ci.type ∧ FVarsIn (fun _ => False) ci.type)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {k : Nat} {e : Lean.Expr}
    {br : List BinderName × LBTerm} (h : ErasesAltM E B lps σ Γ Δ k e br) :
    ∀ (d : Nat) (Δ₁ : MLCtx ζ lps.length n), AbsFV.Rel x d Δ Δ₁ → AbsFV.FixRel x Δ Δ₁ →
      closedn (d + br.1.length) br.2 = true →
      ErasesAltM E B lps σ Γ Δ₁ k (AbsFV.absFV x d e) (br.1, _root_.toBvar x (d + br.1.length) br.2) := by
  refine ErasesAltM.rec (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Γ Δ k e br _ => ∀ (d : Nat) Δ₁, AbsFV.Rel x d Δ Δ₁ → AbsFV.FixRel x Δ Δ₁ →
      closedn (d + br.1.length) br.2 = true →
      ErasesAltM E B lps σ Γ Δ₁ k (AbsFV.absFV x d e) (br.1, _root_.toBvar x (d + br.1.length) br.2))
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litSmall ?litBig ?litVal ?natZero ?natSucc ?casesNat ?natRec ?quotMk ?quotLift ?recLet ?recFix
    ?mdata ?box ?done ?alam ?intro h
  case done =>
    intro _ _ _ _ _ he _ d Δ₁ W F hcl
    simp only [List.length_nil, Nat.add_zero] at hcl ⊢
    exact .done (ErasesM.absN x hty he d _ W F hcl)
  case alam =>
    intro _ _ _ _ _ _ _ _ _ _ _ hA hAt _ ih d Δ₁ W F hcl
    have e1 : ∀ l : Nat, d + 1 + l = d + (l + 1) := fun l => by omega
    dsimp only at hcl ih ⊢
    simp only [List.length_cons] at hcl ⊢
    have := ih (d + 1) _ W.pushLam F.pushLam (by rw [e1]; exact hcl)
    rw [e1] at this
    simp only [AbsFV.absFV]
    exact .lam (AbsFV.TrM.absN hA W) hAt this
  case intro =>
    intro _ _ _ e _ _ _ _ _ _ _ he hty' _ ih d Δ₁ W F hcl
    have e1 : ∀ l : Nat, d + 1 + l = d + (l + 1) := fun l => by omega
    dsimp only at hcl ih ⊢
    simp only [List.length_cons] at hcl ⊢
    have := ih (d + 1) _ W.pushLam F.pushLam (by rw [e1]; exact hcl)
    rw [e1] at this
    simp only [AbsFV.absFV, show (0 : Nat) < d + 1 by omega, ↓reduceIte] at this
    rw [show AbsFV.absFV x (d + 1) (e.liftLooseBVars' 0 1) =
      (AbsFV.absFV x d e).liftLooseBVars' 0 1 from AbsFV.absFV_lift x 1 e (Nat.zero_le d)] at this
    exact .intro (AbsFV.TrM.absN he W) hty' this
  all_goals intros; trivial

end

/-! ## Runs of the binder helpers -/

/-! ## Opening one binder of an alternative -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name}

open InstPre in
/-- The translation and typing of the opened body and of the opened type, and the erasure of an
alternative from the erasure of its opened body, on one binder of an alternative `e` that is not a
λ: the binder is η-introduced (the η rule for alternatives). The `Π` is `T`'s or its weak-head normal form's
(`forallMonocular`). -/
theorem openM_intro (henv : ProgEnv P ζ E B) (hE : EnvWF E) {decls : List ConstantInfo}
    (hsub : SubEnv decls P) {σ : EvalEnv}
    (hty : ∀ c ci, findDecl σ.decls c = some ci →
      AbsFV.LBV 0 ci.type ∧ FVarsIn (fun _ => False) ci.type)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {ls : List Local}
    (hΓ : E[Γ] ⊢ ok) (hloc : LocalsOK E B lps Γ Δ ls) {x : FVarId} (hx : Δ.findF x = none)
    {e T : Lean.Expr} {t T' : Metalean.Expr ζ lps.length n} (he : TrM E B lps Γ Δ e t)
    (hT : TrM E B lps Γ Δ T T') (ht : E[Γ] ⊢ t : T') {y : Name} {D C : Lean.Expr} {bi : BinderInfo}
    (hW : T = .forallE y D C bi ∨
      Pure.whnf ⟨decls⟩ oracleFuel ls T = .ok (.forallE y D C bi)) :
    ∃ D', TrM E B lps Γ Δ D D' ∧ E[Γ] ⊢ D' typ ∧
      (∃ t' T'', TrM E B lps (Γ.snoc D') (Δ.pushLam (some x)) (.app e (.fvar x)) t' ∧
        TrM E B lps (Γ.snoc D') (Δ.pushLam (some x)) (C.instantiate1' (.fvar x)) T'' ∧
        E[Γ.snoc D'] ⊢ t' : T'') ∧
      ∀ k ns tb, ErasesAltM E B lps σ (Γ.snoc D') (Δ.pushLam (some x)) k (.app e (.fvar x))
          (ns, tb) → closedn ns.length tb = true →
        ErasesAltM E B lps σ Γ Δ (k + 1) e (binderNameOf y :: ns, _root_.toBvar x ns.length tb) := by
  obtain ⟨D', C', hD, hC, hD', ht'⟩ : ∃ D' C', TrM E B lps Γ Δ D D' ∧
      TrM E B lps (Γ.snoc D') (Δ.pushLam none) C C' ∧ E[Γ] ⊢ D' typ ∧
      E[Γ] ⊢ t : .forallE D' C' := by
    obtain ⟨_, hTs⟩ := ht.regular
    rcases hW with rfl | hw
    · obtain ⟨D', C', rfl, hD, hC⟩ := SrcDefeq.trM_forallE_inv hT
      exact ⟨D', C', hD, hC, (Metalean.Defeq.forallE_inv hTs).1, ht⟩
    · obtain ⟨D', C', hD, hC, hD', heq⟩ :=
        Pure.whnf_forallE (cx := ⟨decls⟩) henv hE hsub hΓ hloc hT ⟨_, hTs⟩ hw
      exact ⟨D', C', hD, hC, hD', heq.conv ht⟩
  have hΓ' : E[Γ.snoc D'] ⊢ ok := .snoc hΓ hD'
  have hxv : TrM E B lps (Γ.snoc D') (Δ.pushLam (some x)) (.fvar x) (.var (Fin.last n)) :=
    TrM.fvar (by simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote])
  have happ := app_var_typed ht' hΓ'
  have hew := TrM.weakFV (A := D') hx he
  refine ⟨D', hD, hD', ?_, ?_⟩
  · by_cases hsh : SpecialHead B e
    · obtain ⟨c, us, b, hc, hb, hs⟩ := hsh
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hc
      obtain ⟨bs', hlen, hargs, hsat⟩ := TrM.special_inv hb hs hew
      obtain ⟨t₂, hsat₂, hred⟩ := SatTr.append hsat (List.cons (.var (Fin.last n)) List.nil)
      have htr : TrM E B lps (Γ.snoc D') (Δ.pushLam (some x))
          (.app (mkAppN (.const c us) bs.toArray) (.fvar x)) t₂ := by
        rw [← SrcDefeq.mkAppN_snoc]
        refine .special hb hs (by simp [hlen]) (fun i a a' h₁ h₂ => ?_) hsat₂
        rcases Nat.lt_or_ge i bs.length with hi | hi
        · rw [List.getElem?_append_left hi] at h₁
          rw [List.getElem?_append_left (by omega)] at h₂
          exact hargs i a a' h₁ h₂
        · rw [List.getElem?_append_right hi] at h₁
          rw [List.getElem?_append_right (by omega)] at h₂
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h₁
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 h₂
          simpa using hxv
      exact ⟨t₂, C', htr, TrM.inst_fvar hx hC, (Metalean.WHRedS.defeq hE hΓ' hred happ).right⟩
    · exact ⟨_, C', .app hsh hew hxv, TrM.inst_fvar hx hC, happ⟩
  · intro k ns tb h hcl
    have := ErasesAltM.absN x hty h 0 _ (AbsFV.Rel.zero x Δ) (AbsFV.FixRel.zero x Δ)
      (by simpa using hcl)
    have hfv : FVarsIn (· ≠ x) e := by
      refine fvarsIn_mono (fun z hz hzx => ?_) (TrM.fvarsIn he)
      subst hzx; simp [hx] at hz
    simp only [AbsFV.absFV, absFV_fresh hfv, (fvarId_beq_iff x x).mpr rfl, ↓reduceIte,
      Nat.zero_add] at this
    exact .intro he ht' this

/-- The translation and typing of the opened body and of the opened type, and the erasure of an
alternative from the erasure of its opened body, on one binder of an alternative that is a λ,
whose type is a `Π` with the λ's binder name and domain (`LamMatch`): the λ is peeled
(`ErasesAltM.lam`), under the translation of its own domain. -/
theorem openM_lam (henv : ProgEnv P ζ E B) (hE : EnvWF E) {σ : EvalEnv}
    (hty : ∀ c ci, findDecl σ.decls c = some ci →
      AbsFV.LBV 0 ci.type ∧ FVarsIn (fun _ => False) ci.type)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    (hΓ : E[Γ] ⊢ ok) (hnb : ∀ i, Δ.findB i = none) {x : FVarId} (hx : Δ.findF x = none)
    {z : Name} {A b B₀ : Lean.Expr} {bi₀ bi : BinderInfo} {t T' : Metalean.Expr ζ lps.length n}
    (he : TrM E B lps Γ Δ (.lam z A b bi₀) t) (hT : TrM E B lps Γ Δ (.forallE z A B₀ bi) T')
    (ht : E[Γ] ⊢ t : T') :
    ∃ D', TrM E B lps Γ Δ A D' ∧ E[Γ] ⊢ D' typ ∧
      (∃ t' T'', TrM E B lps (Γ.snoc D') (Δ.pushLam (some x)) (b.instantiate1' (.fvar x)) t' ∧
        TrM E B lps (Γ.snoc D') (Δ.pushLam (some x)) (B₀.instantiate1' (.fvar x)) T'' ∧
        E[Γ.snoc D'] ⊢ t' : T'') ∧
      ∀ k ns tb, ErasesAltM E B lps σ (Γ.snoc D') (Δ.pushLam (some x)) k
          (b.instantiate1' (.fvar x)) (ns, tb) → closedn ns.length tb = true →
        ErasesAltM E B lps σ Γ Δ (k + 1) (.lam z A b bi₀)
          (binderNameOf z :: ns, _root_.toBvar x ns.length tb) := by
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := trM_lam_inv he
  obtain ⟨A₁, B₁, rfl, -, hB₁⟩ := SrcDefeq.trM_forallE_inv hT
  obtain ⟨tb, -, hbt, heq⟩ := Metalean.Defeq.lam_inv ht
  obtain ⟨h01, htb, -⟩ := Metalean.TypeEq.forallE_inj hE hΓ heq.symm
  obtain ⟨_, hTs⟩ := ht.regular
  obtain ⟨u, hBu⟩ := (Metalean.Defeq.forallE_inv hTs).2
  obtain ⟨B'', hB'', hd⟩ := trM_open_conv hE henv.metaOrderOK hΓ hnb hx h01.left h01.symm hB₁ hBu
  refine ⟨A₀, hA₀, h01.left, ⟨b₀, B'', TrM.inst_fvar hx hb₀, hB'',
    (htb.trans (Metalean.TypeEq.ofDefEq hd)).conv hbt⟩, fun k ns tb' h hcl => ?_⟩
  have := ErasesAltM.absN x hty h 0 _ (AbsFV.Rel.zero x Δ) (AbsFV.FixRel.zero x Δ)
      (by simpa using hcl)
  have hfv : FVarsIn (· ≠ x) b := by
    have h' := (TrM.fvarsIn (TrM.lam (x := z) (bi := bi₀) hA₀ hb₀)).2
    refine fvarsIn_mono (fun w hw hwx => ?_) h'
    subst hwx; simp [hx] at hw
  rw [AbsFV.absFV_inst hfv, Nat.zero_add] at this
  exact .lam hA₀ h01.left this
end


/-! ## Opening an alternative to its arity -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- `lambdaOrIntroToArity e T k K` at the pure backend, on a translated alternative `e` typed at
the translation of `T`, whose λs are `T`'s `Π`s (`LamMatch`): every successful run is a run of the
continuation `K` on the opened body and the `k` fresh variables, under locals and a context
extended by the opened binders and the same fix variables, where an erasure of the opened body closed over the variables
(`altBody`, as `mkAlt` closes it) erases `e` under its `k` binders (`ErasesAltM`). `G` is a property
of the alternative that opening keeps. -/
theorem lambdaOrIntroM_spec (hG : CoreEnvM E B P decls view cfg) {α : Type} [Inhabited α]
    (Q : α → ErasureState → PureState → Prop) (G : Lean.Expr → Prop)
    (hGl : ∀ z A b bi y, G (.lam z A b bi) → G (b.instantiate1' (.fvar y)))
    (hGa : ∀ e y, G e → G (.app e (.fvar y))) :
    ∀ (k : Nat) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {e T : Lean.Expr} {t T' : Metalean.Expr ζ lps.length n}
      {tc : TravCtx} {ps : PureState} {st : ErasureState}
      {K : Lean.Expr → List FVarId → EraseT PureM α} {a : α} {st' : ErasureState} {ps' : PureState},
      CtxOK E B lps Γ Δ cfg tc ps → TrM E B lps Γ Δ e t → TrM E B lps Γ Δ T T' →
      E[Γ] ⊢ t : T' → LamMatch e T → G e →
      (∀ {m : Nat} (Γ' : Metalean.Ctx ζ lps.length 0 m) (Δ' : MLCtx ζ lps.length m) (e' : Lean.Expr)
          (t' : Metalean.Expr ζ lps.length m) (tc' : TravCtx) (ps₁ : PureState) (xs : List FVarId),
        CtxOK E B lps Γ' Δ' cfg tc' ps₁ → ps.next ≤ ps₁.next → TrM E B lps Γ' Δ' e' t' →
        (∃ U, E[Γ'] ⊢ t' : U) → G e' → tc'.fixvars = tc.fixvars →
        (∃ L, tc'.locals = L ++ tc.locals ∧ ∀ l ∈ L, ∃ j, ps.next ≤ j ∧ l.fvarId = pureFVar j) →
        (∃ ns, namesOf tc'.locals xs = some ns) → xs.length = k →
        (∀ r, closedn 0 r = true → ErasesM E B lps (evalEnvOf view cfg decls) Γ' Δ' e' r →
          ∀ ns, namesOf tc'.locals xs = some ns →
            ErasesAltM E B lps (evalEnvOf view cfg decls) Γ Δ k e (ns, altBody xs r)) →
        (K e' xs).runPure st tc' ⟨decls, view⟩ ps₁ = .ok ((a, st'), ps') → Q a st' ps') →
      (lambdaOrIntroToArity (m := PureM) e T k K).runPure st tc ⟨decls, view⟩ ps =
        .ok ((a, st'), ps') → Q a st' ps' := by
  have hty := AbsFV.closed_types (σ := evalEnvOf view cfg decls) hG.prog hG.sub
  intro k
  induction k with
  | zero =>
    intro lps n Γ Δ e T t T' tc ps st K a st' ps' hctx he _ ht _ hGe hK hrun
    rw [lambdaOrIntroToArity] at hrun
    refine hK Γ Δ e t tc ps List.nil hctx (Nat.le_refl _) he ⟨_, ht⟩ hGe rfl ⟨List.nil, rfl, fun _ h => nomatch h⟩
      ⟨[], rfl⟩ rfl (fun r _ hr ns hns => ?_) hrun
    cases hns
    exact .done hr
  | succ k ih =>
    intro lps n Γ Δ e T t T' tc ps st K a st' ps' hctx he hT ht hm hGe hK hrun
    rw [lambdaOrIntroToArity, lambdaMonocularOrIntro_eq] at hrun
    obtain ⟨y, D, C, bi, hW, hrun⟩ := forallMonocular_inv hrun
    have hx := hctx.freshNext
    generalize hxd : pureFVar ps.next = x at hrun hx
    -- the opened binder
    obtain ⟨D', hD, hD', ⟨t₁, T₁, he₁, hT₁, ht₁⟩, hm₁, hG₁, hlift⟩ :
        ∃ D', TrM E B lps Γ Δ D D' ∧ E[Γ] ⊢ D' typ ∧
          (∃ t' T'', TrM E B lps (Γ.snoc D') (Δ.pushLam (some x)) (openAlt e x) t' ∧
            TrM E B lps (Γ.snoc D') (Δ.pushLam (some x)) (C.instantiate1' (.fvar x)) T'' ∧
            E[Γ.snoc D'] ⊢ t' : T'') ∧
          LamMatch (openAlt e x) (C.instantiate1' (.fvar x)) ∧ G (openAlt e x) ∧
          ∀ k ns tb, ErasesAltM E B lps (evalEnvOf view cfg decls) (Γ.snoc D')
              (Δ.pushLam (some x)) k (openAlt e x) (ns, tb) → closedn ns.length tb = true →
            ErasesAltM E B lps (evalEnvOf view cfg decls) Γ Δ (k + 1) e
              (binderNameOf y :: ns, _root_.toBvar x ns.length tb) := by
      cases e with
      | lam z A b bi₀ =>
        obtain ⟨B₀, bi₁, rfl, hmb⟩ := hm
        have hTe : Lean.Expr.forallE z A B₀ bi₁ = .forallE y D C bi := by
          rcases hW with h | h
          · exact h
          · exact (OracleInfer.whnf_forallE h).symm
        cases hTe
        obtain ⟨D', hD, hD', htr, hl⟩ :=
          openM_lam hG.prog hG.wf hty hctx.wf hctx.nobv hx he hT ht
        exact ⟨D', hD, hD', htr, LamMatch.inst x hmb, hGl _ _ _ _ x hGe, hl⟩
      | _ =>
        obtain ⟨D', hD, hD', htr, hl⟩ :=
          openM_intro hG.prog hG.wf hG.sub hty hctx.wf hctx.locals hx he hT ht hW
        exact ⟨D', hD, hD', htr, trivial, hGa _ x hGe, hl⟩
    subst hxd
    have hctx₁ := hctx.pushFVar (nm := y) hD hD' (tc.lctx.mkLocalDecl (pureFVar ps.next) y D bi)
    refine ih (K := fun e fs => K e (pureFVar ps.next :: fs)) hctx₁ he₁ hT₁ ht₁ hm₁ hG₁
      (fun Γ' Δ' e' t' tc' ps₁ xs hctx' hps he' ht' hGe' hfx hL hns' hlen' hE' hrun' => ?_) hrun
    obtain ⟨L, hLe, hLj⟩ := hL
    have hfind : tc'.locals.find? (·.fvarId == pureFVar ps.next) =
        some ⟨pureFVar ps.next, y, D, none⟩ := by
      rw [hLe]
      dsimp only
      rw [List.find?_append, List.find?_cons, (fvarId_beq_iff _ _).mpr rfl]
      have : L.find? (·.fvarId == pureFVar ps.next) = none := by
        rw [List.find?_eq_none]
        intro l hl hb
        obtain ⟨j, hj, hjl⟩ := hLj l hl
        rw [hjl] at hb
        have := pureFVar_inj ((fvarId_beq_iff _ _).mp hb)
        dsimp only at hj
        omega
      rw [this]
      rfl
    refine hK Γ' Δ' e' t' tc' ps₁ (pureFVar ps.next :: xs) hctx' (by dsimp only at hps; omega)
      he' ht' hGe' hfx ⟨L ++ [⟨pureFVar ps.next, y, D, none⟩], by rw [hLe]; simp, fun l hl => ?_⟩
      ?_ (by simp [hlen']) (fun r hr her ns hns => ?_) hrun'
    · rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨j, hj, hjl⟩ := hLj l hl
        exact ⟨j, by dsimp only at hj; omega, hjl⟩
      · simp only [List.mem_singleton] at hl
        subst hl
        exact ⟨ps.next, Nat.le_refl _, rfl⟩
    · obtain ⟨ns', hns'⟩ := hns'
      refine ⟨binderNameOf y :: ns', ?_⟩
      simp only [namesOf] at hns' ⊢
      simp [List.mapM_cons, hfind, hns']
    · simp only [namesOf, List.mapM_cons, Option.bind_eq_bind, hfind] at hns
      cases hr' : namesOf tc'.locals xs with
      | none => simp only [namesOf] at hr'; simp [hr'] at hns
      | some ns' =>
        simp only [namesOf] at hr'
        simp [hr'] at hns
        subst hns
        have hlen := namesOf_length (show namesOf tc'.locals xs = some ns' from hr')
        have := hlift k ns' (altBody xs r) (hE' r hr her ns' hr')
          (by rw [hlen]; exact closedn_altBody hr xs)
        rw [hlen] at this
        exact this

theorem ErasesDepsM.altBody {σ : EvalEnv} {lenv : GlobalDeclarations} {r : LBTerm}
    (h : ErasesDepsM E B σ lenv r) : ∀ xs, ErasesDepsM E B σ lenv (StepsCasesCase.altBody xs r)
  | [] => h
  | _ :: xs => ErasesDepsM.toBvar (ErasesDepsM.altBody h xs) xs.length

/-- `visitAlt (j + 1) k masks [] alt` at the pure backend, with masks that keep every field and no
substituted field, from `visitExpr` at `j` (`ih`): on a translated, typed alternative, a successful
run erases it under its `k` field binders (`ErasesAltM`), with erased λ□ dependencies, and grows.
Reference: the branches of the `tCase` case of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem visitAltM_specI (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x))) {j : Nat} {I : ErasureState → Prop} {X : Name → Prop}
    (ih : ∀ e, ExprSpecMI E B view cfg decls I X Q j e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {k : Nat}
    {alt : Lean.Expr} {t : Metalean.Expr ζ lps.length n} {br : List BinderName × LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hocc : ∀ d ls, OccursAt d ls alt → InScope tc lps S d ls) (hq : Q alt)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc) (he : TrM E B lps Γ Δ alt t)
    (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitAlt (m := PureM) (j + 1) k (Array.replicate k .keep) List.nil alt).runPure st tc
      ⟨decls, view⟩ ps = .ok ((br, st'), ps')) :
    ErasesAltM E B lps (evalEnvOf view cfg decls) Γ Δ k alt br ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls br.2 ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  rw [visitAlt, runPure_read_bind, runPure_read_bind, runPure_bind, inferType_runPure] at hrun
  cases hinf : Pure.inferType ⟨decls⟩ oracleFuel tc.locals List.nil alt with
  | error err => rw [hinf] at hrun; cases hrun
  | «ok» T =>
  rw [hinf] at hrun
  dsimp only [Except.map] at hrun
  rw [ok_bind'] at hrun
  dsimp only at hrun
  obtain ⟨T', hT', htT'⟩ := Pure.inferType_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals
    hctx.nobv he ht hinf
  refine lambdaOrIntroM_spec hG (fun br st' ps' => ErasesAltM E B lps (evalEnvOf view cfg decls) Γ Δ
      k alt br ∧ ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls br.2 ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps')
    (fun e => (∀ d ls, OccursAt d ls e → InScope tc lps S d ls) ∧ Q e)
    (fun z A b bi y h => ⟨fun d ls hd => h.1 d ls ((occursAt_inst_fvar b 0).1 hd), hF.lamQ h.2⟩)
    (fun e y h => ⟨fun d ls hd => h.1 d ls (by
        rcases hd with hd | hd
        · exact hd
        · exact hd.elim), hQfvapp _ _ h.2⟩)
    k hctx he hT' htT' (inferType_lamMatch _ _ _ hinf) ⟨hocc, hq⟩
    (fun Γ' Δ' e' t' tc' ps₁ xs hctx' hps he' ht' hGe' hfx _ hns hlen hE' hrun' => ?_) hrun
  simp only [List.isEmpty_nil, ↓reduceIte] at hrun'
  rw [runPure_bind] at hrun'
  obtain ⟨⟨⟨r, st₁⟩, ps₂⟩, hr, hrun'⟩ := OracleWhnf.ok_of_bind hrun'
  obtain ⟨ns, hns⟩ := hns
  rw [filter_keep _ _ (by simp [hlen]), List.toList_toArray, mkAlt_run hns] at hrun'
  cases hrun'
  have hocc' : ∀ d ls, OccursAt d ls e' → InScope tc' lps S d ls := fun d ls h => by
    have := hGe'.1 d ls h
    unfold InScope at this ⊢
    rw [hfx]
    exact this
  have ⟨her, hdeps, hgr⟩ := ih e' hctx' hsc hocc' hGe'.2 hok hI
    (fun c y h => hfX c y (by rw [← hfx]; exact h)) he' ht' hr
  have hcl : closedn 0 r = true := by
    have := ErasesM.closed he' her
    rwa [countP_none hctx'.nobv] at this
  exact ⟨hE' r hcl her ns hns, ErasesDepsM.altBody hdeps xs,
    ⟨hgr.inv, hgr.ext, Nat.le_trans hps hgr.next, hgr.scope⟩⟩

theorem visitAltM_spec (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x))) {j : Nat}
    (ih : ∀ e, ExprSpecM E B view cfg decls Q j e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {k : Nat}
    {alt : Lean.Expr} {t : Metalean.Expr ζ lps.length n} {br : List BinderName × LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls alt → InScope tc lps S d ls) (hq : Q alt)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (he : TrM E B lps Γ Δ alt t)
    (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitAlt (m := PureM) (j + 1) k (Array.replicate k .keep) List.nil alt).runPure st tc
      ⟨decls, view⟩ ps = .ok ((br, st'), ps')) :
    ErasesAltM E B lps (evalEnvOf view cfg decls) Γ Δ k alt br ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls br.2 ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitAltM_specI (I := fun _ => True) (X := fun _ => False) hG hF hQfvapp (fun e => (ih e).toI) hctx (ScopeOK.toX hsc) hocc hq hok trivial (fixFree_false _)
    he ht hrun

end

/-! ## Loops of the pure traversal -/


section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- `visitCasesOn (f + 1) iv m ∅ none d` at the pure backend, from `visitExpr` below `f` (`ih`), when
the map `m` gives each constructor of `iv` its number of fields and its alternative, and the
machine branches are not taken: a successful run registers `iv` and returns the λ□ `case` of its
λ□ inductive on `d`, whose branches erase the alternatives under their fields' binders.
Reference: the `tCase` case of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem visitCasesOnM_specI (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x))) {f : Nat} {I : ErasureState → Prop} {X : Name → Prop}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : ∀ j < f, ∀ e, ExprSpecMI E B view cfg decls I X Q j e) {iv : InductiveVal}
    (hiv : findDecl decls iv.name = some (.inductInfo iv))
    (hnm : cfg.nat = .machine → iv.name ≠ ``Nat ∧ iv.name ≠ ``Int)
    {m : Erasure.AssocMap Name (Nat × Lean.Expr)} {alts : List Lean.Expr}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {d r : LBTerm}
    (hm : ∀ (i : Nat) cn, iv.ctors[i]? = some cn → ∃ cv alt,
      findDecl decls cn = some (.ctorInfo cv) ∧ alts[i]? = some alt ∧
      m[cn]? = some (cv.numFields, alt))
    (halts : ∀ alt ∈ alts, (∀ d ls, OccursAt d ls alt → InScope tc lps S d ls) ∧ Q alt ∧ ∃ a', TrM E B lps Γ Δ alt a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hIst : I st) (hfX : FixFree X tc)
    (hdd : ErasesDepsM E B (evalEnvOf view cfg decls) st.gdecls d)
    (hrun : (visitCasesOn (m := PureM) (f + 1) iv m ∅ none d).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ iid brs, IndIdOf (evalEnvOf view cfg decls) iv.name = some iid ∧
      r = .case (iid, iv.numParams) d brs ∧ brs.length = iv.ctors.length ∧
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields (evalEnvOf view cfg decls) cn = some k →
        ErasesAltM E B lps (evalEnvOf view cfg decls) Γ Δ k alt br) ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  rw [visitCasesOn, runPure_bind, StepsCases.runPure_pure, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_read_bind] at hrun
  split at hrun
  · rename_i h1 h2
    exact ((hnm (by rw [← hctx.config]; exact h2)).1 h1).elim
  · rename_i h1 h2
    exact ((hnm (by rw [← hctx.config]; exact h2)).2 h1).elim
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨⟨indid, argmasks⟩, st₂⟩, ps₂⟩, hreg, hrun₂⟩ := OracleWhnf.ok_of_bind hrun
  clear hrun
  have hirr : tc.config.remove_irrel_constr_args = false := by
    rw [hctx.config]; exact hG.irr iv ⟨_, (findDecl_eq_some hiv).1, rfl⟩
  have hph : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
      PhaseIDecl view tc.config (evalEnvOf view cfg decls).decls ci := by
    rw [hctx.config]; exact hG.phase
  obtain ⟨hok₂, hext₂, hcst₂, hid, hkm⟩ := register_inductive_okM (σ := evalEnvOf view cfg decls)
    hG.prog hG.wf hG.sub hok rfl hirr hph hG.bn hiv hreg
  have hmem₂ := register_inductive_mem (σ := evalEnvOf view cfg decls) hG.prog hG.sub rfl hirr hph
    hiv hreg
  have hps₂ : ps₂ = ps := KeepsPS.register_inductive iv _ _ _ _ _ _ hreg
  subst hps₂
  have hgr₂ : GrowsM E B (evalEnvOf view cfg decls) S st st₂ ps₂ ps₂ :=
    ⟨hok₂, hext₂, Nat.le_refl _, fun c kn h h' => by rw [hcst₂, h] at h'; cases h'⟩
  dsimp only at hrun₂
  rw [runPure_bind] at hrun₂
  obtain ⟨⟨⟨⟨brs, s'⟩, st₃⟩, ps₃⟩, hloop, hrun₃⟩ := OracleWhnf.ok_of_bind hrun₂
  cases hrun₃
  have hlenm := hkm.1
  have hI := forIn_inv (tc := tc) (pc := ⟨decls, view⟩) (L := iv.ctors)
    (fun pre (b : Array (List BinderName × LBTerm) × List ConstructorArgMask) st₁ ps₁ =>
      b.2 = argmasks.drop pre.length ∧ b.1.toList.length = pre.length ∧
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt →
        b.1.toList[i]? = some br → ctorFields (evalEnvOf view cfg decls) cn = some k →
        ErasesAltM E B lps (evalEnvOf view cfg decls) Γ Δ k alt br) ∧
      (∀ br ∈ b.1.toList, ErasesDepsM E B (evalEnvOf view cfg decls) st₁.gdecls br.2) ∧
      GrowsM E B (evalEnvOf view cfg decls) S st₂ st₁ ps₂ ps₁) _ ?_ iv.ctors List.nil (#[], argmasks)
    st₂ ps₂ _ _ _ rfl ⟨rfl, rfl, fun i _ _ br _ _ _ h => by simp at h, fun _ h => by simp at h,
      .refl hok₂⟩ hloop
  · obtain ⟨-, hlen, hE, hD, hgr⟩ := hI
    refine ⟨indid, brs.toList, hid, rfl, hlen, hE, ?_, hgr₂.trans hgr⟩
    exact .case (T := iv.name) hid (StateLemmas.ErasesInd.ext hgr.ext (hok₂.inductives iv.name _ hmem₂).2.1)
      (ErasesDepsM.ext (LenvExt.trans hext₂ hgr.ext) hdd) hD
  · intro pre cn rest ⟨as₁, s₁⟩ st₁ ps₁ res st₁' ps₁' hL ⟨hs, hlen, hE, hD, hgr⟩ hb
    dsimp only at hs hlen hE hD hb
    have hk : pre.length < iv.ctors.length := by rw [← hL]; simp
    have hcn : iv.ctors[pre.length]? = some cn := by rw [← hL]; simp
    obtain ⟨cv, alt, hcv, halt, hmc⟩ := hm _ _ hcn
    have hmask := hkm.2 pre.length cn cv hcn hcv
    rw [hs, List.drop_eq_getElem_cons (by rw [hlenm]; exact hk), (List.getElem?_eq_some_iff.1 hmask).2] at hb
    simp only [show ∀ (a : ConstructorArgMask) (l : List ConstructorArgMask),
      Std.Stream.next? (a :: l) = some (a, l) from fun _ _ => rfl, hmc,
      Erasure.AssocMap.getD_empty] at hb
    rw [runPure_bind] at hb
    obtain ⟨⟨⟨br, st₄⟩, ps₄⟩, hvis, hb⟩ := OracleWhnf.ok_of_bind hb
    cases hb
    cases f with
    | zero => rw [visitAlt] at hvis; cases hvis
    | succ f =>
    obtain ⟨hoa, hqa, a', hta, A, hA⟩ := halts alt (List.mem_of_getElem? halt)
    have ⟨hEa, hDa, hga⟩ := visitAltM_specI hG hF hQfvapp (ih f (by omega)) (hctx.mono hgr.next) hsc hoa hqa hgr.inv
      (hK.grows hok₂ hgr (hK.congr hcst₂ hIst)) hfX hta ⟨A, hA⟩ hvis
    refine ⟨_, rfl, by simp, by simp [hlen], ?_, ?_,
      hgr.trans hga⟩
    · intro i cn' alt' br' k hi hai hbi hk'
      rw [Array.toList_push] at hbi
      rcases Nat.lt_or_ge i pre.length with hlt | hge
      · rw [List.getElem?_append_left (by omega)] at hbi
        exact hE i cn' alt' br' k hi hai hbi hk'
      · rw [List.getElem?_append_right (by omega)] at hbi
        obtain ⟨hi0, rfl⟩ := List.getElem?_eq_some_iff.1 hbi
        simp only [List.length_singleton] at hi0
        have hip : i = pre.length := by omega
        subst hip
        rw [hcn] at hi; cases hi
        rw [halt] at hai; cases hai
        have : k = cv.numFields := by
          simp only [ctorFields, evalEnvOf] at hk'
          rw [show findDecl decls cn = _ from hcv] at hk'
          cases hk'; rfl
        subst this
        simpa using hEa
    · intro br' hbr
      rw [Array.toList_push] at hbr
      rcases List.mem_append.1 hbr with hbr | hbr
      · exact ErasesDepsM.ext hga.ext (hD br' hbr)
      · simp only [List.mem_singleton] at hbr
        subst hbr
        exact hDa

theorem visitCasesOnM_spec (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x))) {f : Nat}
    (ih : ∀ j < f, ∀ e, ExprSpecM E B view cfg decls Q j e) {iv : InductiveVal}
    (hiv : findDecl decls iv.name = some (.inductInfo iv))
    (hnm : cfg.nat = .machine → iv.name ≠ ``Nat ∧ iv.name ≠ ``Int)
    {m : Erasure.AssocMap Name (Nat × Lean.Expr)} {alts : List Lean.Expr}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {d r : LBTerm}
    (hm : ∀ (i : Nat) cn, iv.ctors[i]? = some cn → ∃ cv alt,
      findDecl decls cn = some (.ctorInfo cv) ∧ alts[i]? = some alt ∧
      m[cn]? = some (cv.numFields, alt))
    (halts : ∀ alt ∈ alts, (∀ d ls, OccursAt d ls alt → InScope tc lps S d ls) ∧ Q alt ∧ ∃ a', TrM E B lps Γ Δ alt a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hdd : ErasesDepsM E B (evalEnvOf view cfg decls) st.gdecls d)
    (hrun : (visitCasesOn (m := PureM) (f + 1) iv m ∅ none d).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ iid brs, IndIdOf (evalEnvOf view cfg decls) iv.name = some iid ∧
      r = .case (iid, iv.numParams) d brs ∧ brs.length = iv.ctors.length ∧
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields (evalEnvOf view cfg decls) cn = some k →
        ErasesAltM E B lps (evalEnvOf view cfg decls) Γ Δ k alt br) ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitCasesOnM_specI hG hF hQfvapp keepI_true (fun j hj e => (ih j hj e).toI) hiv hnm hm halts hctx
    (ScopeOK.toX hsc) hok trivial (fixFree_false _) hdd hrun

end

/-! ## The semantic side conditions of the `case` rule -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name}
open Metalean (TypeEq)

end

/-! ## The `case` branch of `visitCases` -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {lps : List Name}

/-- The `case` branch of `visitCases` (`LeanToLambdaBox/Erasure.lean:870`): on a saturated spine of
a recognized `casesOn` with more universe parameters than its inductive (not the `□` branch), when
the oracle's level `u` of the discriminant's type is never zero or the inductive does not have
exactly one constructor (not the reduced branch), a successful run erases the spine to the λ□
`case` of the inductive on the erased major, with one branch per constructor (`visitCasesOn`,
`visitAlt`), applied to the erasures of the extra arguments (`ErasesM.cases`). The recognizer gives one alternative per
constructor and no catch-all, the constructors have no index field (`NoIndexFields`), and the
machine branches of `visitCasesOn` are not taken (`c` is neither `Nat.casesOn` nor
`Int.casesOn`). Reference: the
`tCase` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule `erases_tCase`
(`MR E/Extract.v:111`). -/
theorem casesSatM_caseI (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    {j : Nat}
    {I : ErasureState → Prop} {X : Name → Prop} (hK : KeepI E B (evalEnvOf view cfg decls) I)
    (ih : StepIHMI E B view cfg decls I X Q j) {c : Name} {ci : CasesInfo}
    (hci : casesInfo? decls c = some ci) {cd : DefinitionVal} {iv : InductiveVal}
    (hd : findDecl decls c = some (.defnInfo cd))
    (hiv : findDecl decls ci.indName = some (.inductInfo iv))
    (hlp : cd.levelParams.length ≠ iv.levelParams.length) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {S : Name → Prop}
    {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ lps.length n} {st : ErasureState}
    {tc : TravCtx} {ps : PureState} {r : LBTerm} {st' : ErasureState} {ps' : PureState}
    {u : Level} (hu : ∀ m, as[casesMajor iv]? = some m →
      Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u)
    (hC3 : u.isNeverZero = true ∨ iv.ctors.length ≠ 1)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hocc : ∀ d ls, OccursAt d ls (mkAppN (.const c us) as.toArray) → InScope tc lps S d ls)
    (hq : Q (mkAppN (.const c us) as.toArray))
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hsat : ci.arity ≤ as.length) (hnm0 : c ≠ ``Nat.casesOn ∧ c ≠ ``Int.casesOn)
    (hrun : (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  obtain ⟨iv', cd', hiv', hd', hdn, hcs, har, hdp⟩ :=
    StepsCases.casesInfo?_eval (view := view) (cfg := cfg) hci
  rw [hiv] at hiv'; cases hiv'
  rw [hd] at hd'; cases hd'
  obtain ⟨alts, halts, hanp, hrange⟩ := StepsCases.casesInfo?_alts hci hiv
  obtain ⟨hlena, haltsg⟩ := ctorAlts_get halts
  have hmlt : casesMajor iv < as.length := by
    rw [har] at hsat; simp only [casesArity] at hsat; omega
  have hdisc : as.toArray[ci.discrPos]? = some (as[casesMajor iv]'hmlt) := by
    rw [hdp]; simp
  cases j with
  | zero => rw [visitCases] at hrun; cases hrun
  | succ j =>
  rw [visitCases, TravFrame.runPure_bind, StepsCases.getOrFail_run hdisc, Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [TravFrame.runPure_bind,
    StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hiv),
    Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [TravFrame.runPure_bind, hdn,
    StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hd),
    Steps.ok_bind'] at hrun
  dsimp only at hrun
  simp only [show (cd.levelParams.length == iv.levelParams.length) = false by simpa using hlp,
    Bool.false_eq_true, ↓reduceIte] at hrun
  rw [TravFrame.runPure_read_bind, TravFrame.runPure_read_bind, TravFrame.runPure_bind,
    TravFrame.runPure_liftM, TravFrame.typeLevel_run, hu _ (List.getElem?_eq_getElem _)] at hrun
  dsimp only [Except.map] at hrun
  rw [Steps.ok_bind', Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [hanp, hrange, TravFrame.runPure_bind, TravFrame.range'_rco] at hrun
  obtain ⟨⟨⟨⟨mp, ca, s₀⟩, st₁⟩, ps₁⟩, hloop, hrun⟩ := OracleWhnf.ok_of_bind hrun
  have hLlen : (casesMajor iv + 1...casesArity iv).toList.length = alts.length := by
    rw [Nat.length_toList_rco, hlena]; simp [casesArity]
  have hI := forIn_inv (tc := tc) (pc := ⟨decls, view⟩) (L := (casesMajor iv + 1...casesArity iv).toList)
    (fun pre (b : Erasure.AssocMap Name (Nat × Lean.Expr) × Option (Nat × Lean.Expr) × List CasesAltInfo)
        st₂ ps₂ => st₂ = st ∧ ps₂ = ps ∧ b.2.1 = none ∧ b.2.2 = alts.drop pre.length ∧
      ∀ i < pre.length, ∀ cn, iv.ctors[i]? = some cn → ∃ cv a,
        findConst decls cn = some (.ctorInfo cv) ∧ as[casesMajor iv + 1 + i]? = some a ∧
        b.1[cn]? = some (cv.numFields, a)) _ ?_ _ List.nil _ st ps _ _ _ rfl
    ⟨rfl, rfl, rfl, by simp [Std.toStream], fun i hi => by simp at hi⟩ hloop
  swap
  · intro pre i rest ⟨mp, ca, s⟩ st₂ ps₂ res st₃ ps₃ hL ⟨rfl, rfl, hca, hs, hmap⟩ hb
    dsimp only at hca hs hmap hb
    have hk : pre.length < alts.length := by
      rw [← hLlen, ← hL]; simp
    have hi : i = casesMajor iv + 1 + pre.length := by
      have h1 : (casesMajor iv + 1...casesArity iv).toList[pre.length]? = some i := by
        rw [← hL]; simp
      rw [Nat.getElem?_toList_rco] at h1
      split at h1
      · cases h1; rfl
      · cases h1
    subst hi
    obtain ⟨cn, hcn⟩ : ∃ cn, iv.ctors[pre.length]? = some cn :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlena]; exact hk)⟩
    obtain ⟨cv, hcv, hacn⟩ := haltsg _ _ hcn
    have hsa : alts[pre.length]'hk = CasesAltInfo.ctor cn cv.numFields :=
      (List.getElem?_eq_some_iff.1 hacn).2
    rw [hs, List.drop_eq_getElem_cons hk, hsa] at hb
    dsimp only [Std.Stream.next?] at hb
    have hbd : casesMajor iv + 1 + pre.length < as.length := by
      rw [har] at hsat; simp only [casesArity] at hsat; rw [hlena] at hk; omega
    have has : as.toArray[casesMajor iv + 1 + pre.length]? =
        some (as[casesMajor iv + 1 + pre.length]'hbd) := by
      simp
    rw [TravFrame.runPure_bind, StepsCases.getOrFail_run has, Steps.ok_bind'] at hb
    cases hb
    refine ⟨_, rfl, rfl, rfl, hca, by simp only [List.length_append, List.length_singleton],
      fun i' hi' cn' hcn' => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi'
    rw [Erasure.AssocMap.getElem?_insert]
    rcases Nat.lt_or_ge i' pre.length with hlt' | hge
    · have hne : (cn == cn') = false := by
        rcases Bool.eq_false_or_eq_true (cn == cn') with h' | h'
        · have e := beq_iff_eq.mp h'
          subst e
          have := ctors_inj hG.prog (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hiv) hcn hcn'
          omega
        · exact h'
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hmap i' hlt' cn' hcn'
    · have : i' = pre.length := by omega
      subst this
      rw [hcn] at hcn'; cases hcn'
      exact ⟨cv, _, hcv, List.getElem?_eq_getElem hbd, by simp⟩
  obtain ⟨hst₁, hps₁, hca, -, hmap⟩ := hI
  dsimp only at hst₁ hps₁ hca hmap hrun
  rw [hst₁, hps₁, hca] at hrun
  -- no index is substituted
  have hctorc : ∀ cn ∈ iv.ctors, ∃ cv, findConst decls cn = some (.ctorInfo cv) := by
    intro cn hcn
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcn
    obtain ⟨cv, hcv, -⟩ := haltsg _ _ hi
    exact ⟨cv, hcv⟩
  by_cases hni : (!u.isNeverZero && decide (iv.numIndices > 0)) = true
  all_goals first
    | (rw [ite_eq_left hni, TravFrame.runPure_bind] at hrun
       obtain ⟨⟨⟨idx, st₂⟩, ps₂⟩, hloop₂, hrun⟩ := OracleWhnf.ok_of_bind hrun
       obtain ⟨rfl, hs₂, hp₂⟩ := forIn_inv (tc := tc) (pc := ⟨decls, view⟩) (L := iv.ctors)
         (fun _ (b : Erasure.AssocMap Name (List (Option Lean.Expr))) st₂ ps₂ => b = ∅ ∧ st₂ = st ∧ ps₂ = ps)
         _ (fun pre cn rest b st₂ ps₂ res st₃ ps₃ hL ⟨hb, hs, hp⟩ hrb => by
           subst hb hs hp
           have hcn : cn ∈ iv.ctors := by rw [← hL]; simp
           obtain ⟨cv, hcv⟩ := hctorc cn hcn
           rw [TravFrame.runPure_bind, StepsCases.getConst_run (pc := ⟨decls, view⟩) hcv,
             Steps.ok_bind'] at hrb
           dsimp only at hrb
           rw [ite_eq_left (hG.idx c ci iv hci hiv cn hcn cv hcv)] at hrb
           cases hrb
           exact ⟨_, rfl, rfl, rfl, rfl⟩) _ List.nil ∅ st ps _ _ _ rfl ⟨rfl, rfl, rfl⟩ hloop₂
       rw [hs₂, hp₂] at hrun)
    | rw [ite_eq_right hni] at hrun
  all_goals
  dsimp only at hrun
  have hc2 : (!u.isNeverZero && iv.numCtors == 1) = false := by
    rw [InductiveVal.numCtors]
    rcases hC3 with h | h <;> simp [h]
  rw [ite_eq_right (by rw [hc2]; decide), TravFrame.runPure_bind] at hrun
  obtain ⟨⟨⟨dnt, st₂⟩, ps₂⟩, hdrun, hrun⟩ := OracleWhnf.ok_of_bind hrun
  have hall : (iv.ctors.all fun x => mp.contains x) = true := by
    rw [List.all_eq_true]
    intro cn hcn
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcn
    obtain ⟨cv, a, -, -, hma⟩ := hmap i (by rw [hLlen, hlena]; exact (List.getElem?_eq_some_iff.1 hi).1) cn hi
    simp [hma]
  rw [ite_eq_left hall, TravFrame.runPure_bind] at hrun
  obtain ⟨⟨⟨ret, st₃⟩, ps₃⟩, hcrun, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hcrun hrun
  cases j with
  | zero => rw [visitExpr] at hdrun; cases hdrun
  | succ f =>
  obtain ⟨T, hT⟩ := ht
  -- the arguments
  have hsp := mkAppN_toArray (.const c us) as
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) →
      Q (mkAppN (.const c us) as.toArray) → Q (.const c us) ∧ ∀ a ∈ as, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← hsp]; exact h)
  have hoccA := (hQ (Q := fun x => ∀ d ls, OccursAt d ls x → InScope tc lps S d ls)
    (fun f a h => ⟨fun d ls hd => h d ls (.inl hd), fun d ls hd => h d ls (.inr hd)⟩) hocc).2
  have hqA := hQ (Q := Q) hF.appQ hq
  have htyA := (spine_typed (StepsCases.casesOn_notSpecial (σ := evalEnvOf view cfg decls)
    hG.prog hG.sub hd) he ⟨T, hT⟩).2
  have hargs : ∀ a ∈ as, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hoccA a ha, hqA.2 a ha, htyA a ha⟩
  -- the discriminant
  obtain ⟨hoa, hqa, a', hta, A, hA⟩ := hargs _ (List.getElem_mem hmlt)
  have ⟨herd, hdepd, hgrd⟩ := ih.expr (f + 1) (by omega) _ hctx hsc hoa hqa hok hI hfX hta
    ⟨A, hA⟩ hdrun
  -- the alternatives and the `case`
  have hname : iv.name = ci.indName := (findDecl_eq_some hiv).2
  obtain ⟨⟨T₀, hc₀, hT₀⟩, -⟩ := casesInfo?_spec hci
  have hnm' : iv.name ≠ ``Nat ∧ iv.name ≠ ``Int := by
    refine ⟨fun h => hnm0.1 ?_, fun h => hnm0.2 ?_⟩
    · rw [hc₀, ← hT₀, ← hname, h]
    · rw [hc₀, ← hT₀, ← hname, h]
  have hnm : cfg.nat = .machine → iv.name ≠ ``Nat ∧ iv.name ≠ ``Int := fun _ => hnm'
  have hk : casesMajor iv + 1 + iv.ctors.length ≤ as.length := by
    rw [har] at hsat; exact hsat
  generalize halts' : (as.drop (casesMajor iv + 1)).take iv.ctors.length = altsL
  have haltsL : ∀ (i : Nat), i < iv.ctors.length → altsL[i]? = as[casesMajor iv + 1 + i]? := by
    intro i hi
    rw [← halts', List.getElem?_take_of_lt hi, List.getElem?_drop]
  obtain ⟨iid, brs, hid, rfl, hlenb, hEb, hdepsC, hgrC⟩ := visitCasesOnM_specI (alts := altsL) hG
    hF hQfvapp hK (fun j' hj' => ih.expr j' (by omega)) (by rw [hname]; exact hiv) hnm
    (fun i cn hcn => by
      have hil : i < iv.ctors.length := (List.getElem?_eq_some_iff.1 hcn).1
      obtain ⟨cv, a, hcv, ha, hma⟩ := hmap i (by rw [hLlen, hlena]; exact hil) cn hcn
      exact ⟨cv, a, hcv, by rw [haltsL i hil, ha], hma⟩)
    (fun alt halt => hargs alt (by
      rw [← halts'] at halt; exact List.mem_of_mem_drop (List.mem_of_mem_take halt)))
    (hctx.mono hgrd.next) hsc hgrd.inv (hK.grows hok hgrd hI) hfX hdepd hcrun
  -- the extra arguments
  have hsl : (as.toArray.extract ci.arity as.toArray.size).toList = as.drop ci.arity := by
    simp only [Array.toList_extract, List.extract_eq_take_drop]
    simp
  rw [TravFrame.array_forIn, hsl, TravFrame.runPure_bind] at hrun
  obtain ⟨⟨⟨ret', st₄⟩, ps₄⟩, hext, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  obtain ⟨es, hF, rfl, hDe, hgrE⟩ := forIn_inv (tc := tc) (pc := ⟨decls, view⟩)
    (L := as.drop ci.arity)
    (fun pre (b : LBTerm) st₅ ps₅ => ∃ es, List.Forall₂
        (ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ) pre es ∧
      b = mkApps (.case (iid, iv.numParams) dnt brs) es ∧
      (∀ e ∈ es, ErasesDepsM E B (evalEnvOf view cfg decls) st₅.gdecls e) ∧
      GrowsM E B (evalEnvOf view cfg decls) S st₃ st₅ ps₃ ps₅) _
    (fun pre a rest b st₅ ps₅ res st₆ ps₆ hL ⟨es, hF, hb, hD, hg⟩ hrb => by
      have ha : a ∈ as := List.mem_of_mem_drop (by rw [← hL]; simp)
      rw [TravFrame.runPure_bind] at hrb
      obtain ⟨⟨⟨x, st₇⟩, ps₇⟩, hx, hrb⟩ := OracleWhnf.ok_of_bind hrb
      cases hrb
      obtain ⟨hoa, hqa, a', hta, A, hA⟩ := hargs a ha
      have ⟨hex, hdx, hgx⟩ := ih.expr (f + 1) (by omega) _
        (hctx.mono (Nat.le_trans (Nat.le_trans hgrd.next hgrC.next) hg.next)) hsc hoa hqa
        hg.inv (hK.grows hgrC.inv hg (hK.grows hgrd.inv hgrC (hK.grows hok hgrd hI))) hfX hta ⟨A, hA⟩ hx
      refine ⟨_, rfl, es ++ [x], CasesWhred.forall₂_snoc hF hex, ?_, ?_, hg.trans hgx⟩
      · rw [hb, ← StepsCases.mkApps_append]; rfl
      · intro e he'
        rcases List.mem_append.1 he' with he' | he'
        · exact ErasesDepsM.ext hgx.ext (hD e he')
        · simp only [List.mem_singleton] at he'; subst he'; exact hdx)
    _ List.nil _ st₃ ps₃ _ _ _ (by simp) ⟨List.nil, .nil, rfl, ⟨fun _ h => by simp at h, GrowsM.refl hgrC.inv⟩⟩ hext
  dsimp only
  refine ⟨?_, depsM_mkApps_of (ErasesDepsM.ext hgrE.ext hdepsC) hDe,
    hgrd.trans (hgrC.trans hgrE)⟩
  have hsat' : casesArity iv ≤ as.length := by rw [← har]; exact hsat
  have hlev : ∀ m m'', as[casesMajor iv]? = some m → TrM E B lps Γ Δ m m'' →
      (∃ M, E[Γ] ⊢ m'' : M) →
      ∃ l M, TrLevel lps u = some l ∧ E[Γ] ⊢ m'' : M ∧ E[Γ] ⊢ M : .sort l :=
    fun m m'' hm hmt hmty => Pure.typeLevel_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals
      hctx.nobv hmt hmty (hu m hm)
  have hnr := not_casesReduced (σ := evalEnvOf view cfg decls) (us := us) hG.prog hG.wf hG.sub
    hctx.wf hcs hd hsat' he hT hlev hC3
  have hss := subsingleton_largeA (σ := evalEnvOf view cfg decls) hG.prog hG.wf hG.sub hG.deps
    hG.idx hctx.wf hci hcs hd hlp hsat' he hT
  have has : as = as.take (casesMajor iv) ++ [as[casesMajor iv]'hmlt] ++ altsL ++
      as.drop ci.arity := by
    rw [← halts', har, casesArity]
    calc as = as.take (casesMajor iv) ++ as.drop (casesMajor iv) := (List.take_append_drop _ _).symm
      _ = as.take (casesMajor iv) ++ (as[casesMajor iv]'hmlt :: as.drop (casesMajor iv + 1)) := by
        rw [← List.drop_eq_getElem_cons hmlt]
      _ = _ := by
        rw [← List.take_append_drop iv.ctors.length (as.drop (casesMajor iv + 1)), List.drop_drop]
        simp
  have hlenA : altsL.length = iv.ctors.length := by
    rw [← halts']; simp; omega
  have key := ErasesM.cases (σ := evalEnvOf view cfg decls) (us := us) (lps := lps) (Γ := Γ)
    (Δ := Δ) (pre := as.take (casesMajor iv)) (maj := as[casesMajor iv]'hmlt) (alts := altsL)
    (extra := as.drop ci.arity) (brs := brs) (extra' := es) hcs hnm'.1 hnr hss hid
    (by simp only [List.length_take]; omega) hlenA herd (by rw [hlenb, hlenA])
    (fun i cn hcn => by
      obtain ⟨cv, hcv, -⟩ := haltsg i cn hcn
      simp [ctorFields, evalEnvOf, show findDecl decls cn = _ from hcv])
    hEb hF.length_eq (fun i a a' ha ha' => by
      obtain ⟨b, hb, hab⟩ := CasesWhred.forall₂_getElem? hF ha
      rw [ha'] at hb; cases hb; exact hab)
  rw [← has] at key
  exact key

/-! ### At `I := fun _ => True` -/

theorem casesSatM_case (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hQci : ∀ c us xs0, Q (mkAppN (.const c us) (List.toArray xs0)) → c ≠ ``Nat.casesOn ∧ c ≠ ``Int.casesOn) {j : Nat}
    (ih : StepIHM E B view cfg decls Q j) {c : Name} {ci : CasesInfo}
    (hci : casesInfo? decls c = some ci) {cd : DefinitionVal} {iv : InductiveVal}
    (hd : findDecl decls c = some (.defnInfo cd))
    (hiv : findDecl decls ci.indName = some (.inductInfo iv))
    (hlp : cd.levelParams.length ≠ iv.levelParams.length) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {S : Name → Prop}
    {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ lps.length n} {st : ErasureState}
    {tc : TravCtx} {ps : PureState} {r : LBTerm} {st' : ErasureState} {ps' : PureState}
    {u : Level} (hu : ∀ m, as[casesMajor iv]? = some m →
      Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u)
    (hC3 : u.isNeverZero = true ∨ iv.ctors.length ≠ 1)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls (mkAppN (.const c us) as.toArray) → InScope tc lps S d ls)
    (hq : Q (mkAppN (.const c us) as.toArray))
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hsat : ci.arity ≤ as.length)
    (hrun : (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  casesSatM_caseI hG hF hQfvapp keepI_true ih.toI hci hd hiv hlp hu hC3 hctx (ScopeOK.toX hsc) hocc hq hok
    trivial (fixFree_false _) he ht hsat (hQci c us as hq) hrun

end


end EraseProof.Machine.Trav.M
