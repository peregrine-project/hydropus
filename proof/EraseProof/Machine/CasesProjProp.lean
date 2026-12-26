import EraseProof.Machine.CasesProj

/-!
# The heads of λ□ results at `nat := .machine`

`LBEvalS RNatS` is λ□ evaluation in which the realizer `RNatS` computes the `Nat` constants. The
realizer's results are numbers, `Bool` values and `Decidable` values, so none is headed by `□` or by
a projection (`rNatS_head`). Hence an evaluation result headed by `□` is `□`
(`evalS_eq_box_of_headOf`), and no evaluation result is headed by a projection
(`evalS_headOf_ne_proj`). `isAtom_not_specialM`: an atom constant is no constructor, `casesOn`,
recursor, or quotient constant with an evaluation arity.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The head of a result of the realizer is neither `□` nor a projection. -/
theorem rNatS_head {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    {ws : List LBTerm} {r : LBTerm} (hc : RNatS c = some (ar, g)) (hg : g ws = some r) :
    headOf r ≠ .box ∧ ∀ p x, headOf r ≠ .proj p x := by
  obtain ⟨op, xs, -, rfl⟩ := Middle.LBoxNat.rNatS_res hc hg
  cases op.f xs with
  | nat n =>
    simp only [NatRes.toLB]
    unfold enc
    split <;> simp [primN, limbVal, headOf]
  | bool b => simp [NatRes.toLB, boolT, headOf]
  | dec b => simp [NatRes.toLB, decT, headOf_mkApps, headOf]

/-- A λ□ (`LBEvalS`) result headed by `□` is `□`. -/
theorem evalS_eq_box_of_headOf {s t : LBTerm} (hev : LBEvalS RNatS defaultFlags lenv s t)
    (hh : headOf t = .box) : t = .box := by
  induction hev with
  | box => rfl
  | beta _ _ _ _ _ _ ih => exact ih hh
  | zeta _ _ _ ih => exact ih hh
  | iota _ _ _ _ _ _ _ _ ih => exact ih hh
  | iotaSing _ _ _ _ _ _ ih => exact ih hh
  | fix _ _ _ _ _ _ _ ih => exact ih hh
  | fixValue => simp only [headOf, headOf_mkApps] at hh; cases hh
  | fix' _ _ _ _ _ _ _ ih => exact ih hh
  | delta _ _ _ ih => exact ih hh
  | proj _ _ _ _ _ _ _ ih => exact ih hh
  | projProp => rfl
  | construct => simp only [headOf, headOf_mkApps] at hh; cases hh
  | @appCong _ f' _ _ _ hb _ ihf =>
    have hf : f' = .box := ihf hh
    subst hf
    simp [isBoxT] at hb
  | prim => cases hh
  | atom ha =>
    rename_i t
    cases t with
    | box => rfl
    | app => simp [lbAtom] at ha
    | _ => cases hh
  | axConst => cases hh
  | axPartial => simp only [headOf_mkApps] at hh; cases hh
  | axFull _ _ hRc _ _ hg => exact absurd hh (rNatS_head hRc hg).1

/-- A λ□ (`LBEvalS`) result is not headed by a projection (`LBEval.headOf_ne_proj`). -/
theorem evalS_headOf_ne_proj {s t : LBTerm} (hev : LBEvalS RNatS defaultFlags lenv s t) :
    ∀ p x, headOf t ≠ .proj p x := by
  induction hev with
  | box | projProp | prim | axConst => intro _ _ h; cases h
  | beta _ _ _ _ _ _ ih | zeta _ _ _ ih | iota _ _ _ _ _ _ _ _ ih
  | iotaSing _ _ _ _ _ _ ih | fix _ _ _ _ _ _ _ ih | fix' _ _ _ _ _ _ _ ih | delta _ _ _ ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | fixValue | construct | axPartial => intro _ _ h; simp only [headOf, headOf_mkApps] at h; cases h
  | appCong _ _ _ ihf => exact ihf
  | atom ha =>
    rename_i t
    intro _ _ h
    cases t with
    | proj => simp [lbAtom] at ha
    | app => simp [lbAtom] at ha
    | _ => cases h
  | axFull _ _ hRc _ _ hg => exact (rNatS_head hRc hg).2

theorem isAtom_not_specialM {c : Name} (h : σ.isAtom c = true) :
    ¬ ((∃ cv, findDecl σ.decls c = some (.ctorInfo cv)) ∨ (∃ iv, σ.casesOn? c = some iv) ∨
      (∃ qv, findDecl σ.decls c = some (.quotInfo qv) ∧ (quotEvalArity qv.kind).isSome) ∨
      ∃ rv, findDecl σ.decls c = some (.recInfo rv)) := by
  unfold EvalEnv.isAtom at h
  rintro (⟨cv, hc⟩ | ⟨iv, hiv⟩ | ⟨qv, hc, hq⟩ | ⟨rv, hc⟩)
  · rw [hc] at h
    simp [OwnRules] at h
  · split at h
    · rw [hiv] at h
      simp at h
    · cases h
  · rw [hc] at h
    cases hk : qv.kind <;> simp [OwnRules, quotEvalArity, hk] at h hq
  · rw [hc] at h
    simp [OwnRules] at h

/-- An erasure of an atom spine is headed by `□`. -/
theorem ErasesM.headOf_atomSpine (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {tb : LBTerm}
    (hsp : AtomSpine σ e) (h : ErasesM E B lps σ Γ Δ e tb) : headOf tb = .box := by
  obtain ⟨⟨cz, hcz, -⟩, ⟨cs, hcs, -⟩⟩ := H.natDecl
  induction hsp generalizing tb with
  | @const c₀ us₀ ha =>
    have hns := isAtom_not_specialM ha
    have hfn : (Lean.Expr.const c₀ us₀).getAppFn = .const c₀ us₀ := rfl
    generalize hx : Lean.Expr.const c₀ us₀ = x at h
    cases h with
    | box => rfl
    | const hat | fixVar hat | constFix _ _ _ hat => cases hx; rw [ha] at hat; cases hat
    | ctor hc => obtain rfl := mkAppN_head hx.symm hfn; exact absurd (.inl ⟨_, hc⟩) hns
    | cases hc | casesReduced hc | casesNat hc =>
      obtain rfl := mkAppN_head hx.symm hfn; exact absurd (.inr (.inl ⟨_, hc⟩)) hns
    | quotMk hc hk | quotLift hc hk =>
      obtain rfl := mkAppN_head hx.symm hfn
      exact absurd (.inr (.inr (.inl ⟨_, hc, by rw [hk]; rfl⟩))) hns
    | recLet hc | recFix hc | natRec hc =>
      obtain rfl := mkAppN_head hx.symm hfn; exact absurd (.inr (.inr (.inr ⟨_, hc⟩))) hns
    | eta heta =>
      obtain rfl := mkAppN_head hx.symm hfn
      obtain ⟨_, har, _⟩ := SimCases.etaSpine?_lt heta
      rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hqa⟩ |
        ⟨rv, hrv, -⟩
      · exact absurd (.inl ⟨_, hcv⟩) hns
      · exact absurd (.inr (.inl ⟨_, hiv⟩)) hns
      · exact absurd (.inr (.inr (.inl ⟨_, hqv, by rw [hqa]; rfl⟩))) hns
      · exact absurd (.inr (.inr (.inr ⟨_, hrv⟩))) hns
    | natZero => cases hx; exact absurd (.inl ⟨_, hcz⟩) hns
    | bvar | fvar | lam | letE | app | proj | litSmall | litBig | litVal | natSucc | mdata =>
      cases hx
  | @app f a hf ih =>
    obtain ⟨c₀, us₀, he₀, ha₀⟩ := RelInst.atomSpine_head (AtomSpine.app (a := a) hf)
    have hns := isAtom_not_specialM ha₀
    generalize hx : Lean.Expr.app f a = x at h he₀
    cases h with
    | box => rfl
    | app _ hf' => cases hx; have h1 := ih hf'; simp only [headOf]; exact h1
    | ctor hc => rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀; exact absurd (.inl ⟨_, hc⟩) hns
    | cases hc | casesReduced hc | casesNat hc =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀; exact absurd (.inr (.inl ⟨_, hc⟩)) hns
    | quotMk hc hk | quotLift hc hk =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀
      exact absurd (.inr (.inr (.inl ⟨_, hc, by rw [hk]; rfl⟩))) hns
    | recLet hc | recFix hc | natRec hc =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀; exact absurd (.inr (.inr (.inr ⟨_, hc⟩))) hns
    | eta heta =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀
      obtain ⟨_, har, _⟩ := SimCases.etaSpine?_lt heta
      rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hqa⟩ |
        ⟨rv, hrv, -⟩
      · exact absurd (.inl ⟨_, hcv⟩) hns
      · exact absurd (.inr (.inl ⟨_, hiv⟩)) hns
      · exact absurd (.inr (.inr (.inl ⟨_, hqv, by rw [hqa]; rfl⟩))) hns
      · exact absurd (.inr (.inr (.inr ⟨_, hrv⟩))) hns
    | natSucc =>
      cases hx
      simp only [Lean.Expr.getAppFn] at he₀
      cases he₀
      exact absurd (.inl ⟨_, hcs⟩) hns
    | bvar | fvar | lam | letE | const | fixVar | constFix | proj | litSmall | litBig | litVal
      | natZero | mdata => cases hx

/-- An erasure of a `PropProj` spine is headed by `□` or by a λ□ projection. -/
theorem ErasesM.headOf_propProj {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {tb : LBTerm} (hp : PropProj σ e)
    (h : ErasesM E B lps σ Γ Δ e tb) : headOf tb = .box ∨ ∃ p x, headOf tb = .proj p x := by
  induction hp generalizing tb with
  | proj | projProj =>
    generalize hx : Lean.Expr.proj _ _ _ = x at h
    cases h with
    | box => exact .inl rfl
    | proj => exact .inr ⟨_, _, rfl⟩
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
      exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | bvar | fvar | lam | letE | app | const | fixVar | constFix | litSmall | litBig | litVal
      | natZero | natSucc | mdata => cases hx
  | @app f a hf ih =>
    obtain ⟨S₀, i₀, e₀, he₀⟩ := RelInst.propProj_head (PropProj.app (a := a) hf)
    generalize hx : Lean.Expr.app f a = x at h he₀
    cases h with
    | box => exact .inl rfl
    | app _ hf' => cases hx; have h1 := ih hf'; simp only [headOf]; exact h1
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀
    | natSucc => cases hx; simp [Lean.Expr.getAppFn] at he₀
    | bvar | fvar | lam | letE | const | fixVar | constFix | proj | litSmall | litBig | litVal
      | natZero | mdata => cases hx

/-- An erasure of an atom spine that λ□ reaches is `□`. -/
theorem atomSpine_boxM (H : MachineEnv E B lps σ lenv) {e : Lean.Expr} {tb s : LBTerm}
    (hsp : AtomSpine σ e) (h : ErasesM E B lps σ .nil List.nil e tb)
    (hv : LBEvalS RNatS defaultFlags lenv s tb) : tb = .box :=
  evalS_eq_box_of_headOf hv (ErasesM.headOf_atomSpine H hsp h)

/-- An erasure of a `PropProj` spine that λ□ reaches is `□`. -/
theorem propProj_boxM {e : Lean.Expr} {tb s : LBTerm} (hp : PropProj σ e)
    (h : ErasesM E B lps σ .nil List.nil e tb) (hv : LBEvalS RNatS defaultFlags lenv s tb) :
    tb = .box := by
  rcases ErasesM.headOf_propProj hp h with hb | ⟨p, x, hpx⟩
  · exact evalS_eq_box_of_headOf hv hb
  · exact absurd hpx (evalS_headOf_ne_proj hv p x)

/-- An erasure of a spine headed by the proof field of a comparison is headed by `□` or by a λ□
projection. -/
theorem ErasesM.headOf_decPf {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {tb : LBTerm} (hp : DecPfSpine e)
    (h : ErasesM E B lps σ Γ Δ e tb) : headOf tb = .box ∨ ∃ p x, headOf tb = .proj p x := by
  induction hp generalizing tb with
  | base c x y =>
    generalize hx : decPf c (.lit (.natVal x)) (.lit (.natVal y)) = z at h
    unfold decPf at hx
    cases h with
    | box => exact .inl rfl
    | proj => exact .inr ⟨_, _, rfl⟩
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
      exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | bvar | fvar | lam | letE | app | const | fixVar | constFix | litSmall | litBig | litVal
      | natZero | natSucc | mdata => cases hx
  | @app f a hf ih =>
    obtain ⟨S₀, i₀, e₀, he₀⟩ := (DecPfSpine.app a hf).head
    generalize hx : Lean.Expr.app f a = x at h he₀
    cases h with
    | box => exact .inl rfl
    | app _ hf' => cases hx; have h1 := ih hf'; simp only [headOf]; exact h1
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀
    | natSucc => cases hx; simp [Lean.Expr.getAppFn] at he₀
    | bvar | fvar | lam | letE | const | fixVar | constFix | proj | litSmall | litBig | litVal
      | natZero | mdata => cases hx

/-- An erasure of a projection-headed spine (`PropProj`, `DecPfSpine`) that λ□ reaches is `□`. -/
theorem projSpine_boxM {e : Lean.Expr} {tb s : LBTerm} (hp : PropProj σ e ∨ DecPfSpine e)
    (h : ErasesM E B lps σ .nil List.nil e tb) (hv : LBEvalS RNatS defaultFlags lenv s tb) :
    tb = .box := by
  rcases hp.elim (fun hp => ErasesM.headOf_propProj hp h) (fun hp => ErasesM.headOf_decPf hp h) with
    hb | ⟨p, x, hpx⟩
  · exact evalS_eq_box_of_headOf hv hb
  · exact absurd hpx (evalS_headOf_ne_proj hv p x)

/-- **The projection of a neutral proof** (`SrcEvalM.projProp`). -/
theorem simM_projProp (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) {S : Name} {i : Nat} {e m : Lean.Expr}
    (hS : σ.propInd S = true) (hm : SrcEvalM σ (SrcConv E B lps) e m)
    (hv : AtomSpine σ m ∨ PropProj σ m) (ih : SimM E B lps σ lenv e m) :
    SimM E B lps σ lenv (.proj S i e) (.proj S i m) := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalM σ (SrcConv E B lps) (.proj S i e) (.proj S i m) := .projProp hS hm hv
  rcases ErasesM.proj_inv her with ⟨rfl, hbx⟩ | ⟨iid, iv, e', -, hid, hiv, -, he', rfl⟩
  · exact simM_box H sr hsrc hbx
  obtain ⟨e₀, M, he₀, hM⟩ := SimInd.trM_proj_major he ht
  cases hdeps with
  | proj hidT hindT hde =>
  have hindS : ErasesInd E B σ lenv S := by
    rw [SimInd.indIdOf_inj hbinj hidT hid] at hindT; exact hindT
  obtain ⟨mb, hmb, hevmb, -⟩ := ih he₀ ⟨M, hM⟩ he' hde
  have hmb0 : mb = .box := hv.elim (fun h => atomSpine_boxM H h hmb hevmb)
    (fun h => propProj_boxM h hmb hevmb)
  subst hmb0
  have hP := PropInductive.of_propInd henv hE hsub hS
  obtain ⟨b, hb, hbP⟩ := SimInd.indIsPropAndPars_of hid hindS hiv
  obtain rfl : b = true := hbP.mpr hP
  obtain ⟨w, hw, hdw⟩ := sr he ht hsrc
  have hpp : PropProj σ (.proj S i m) := hv.elim (.proj hS) (.projProj hS)
  exact ⟨.box, .box (ErasableS.propProj henv hE hsub hpp hw hdw.right),
    .projProp (p := ⟨iid, iv.numParams, i⟩) rfl hevmb hb, fun x hx => by cases hx⟩

end EraseProof.Machine
