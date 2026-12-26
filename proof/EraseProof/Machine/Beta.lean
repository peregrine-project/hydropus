import EraseProof.Machine.HeadEval

/-!
# Two lemmas for β in the setting `nat := .machine`

In this setting λ□ encodes a large number as a λ whose binder is named `limbs`, and the λ□ rule
`LBEvalS.beta` does not apply such a λ. `encLit_none_of`: a λ whose binder is not named `limbs`
encodes no number (`encLit?`). `defn_of_isDefinition`: a declaration for which
`ConstantInfo.isDefinition` holds is a definition of the environment.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

section
open Metalean InstPre RelInst
variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name}

/-- The premises of the generalised substitution at depth `0`, for a λ-bound variable. -/
theorem inst_setupS {P : List ConstantInfo} {σ : EvalEnv} {n : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a b : Lean.Expr} {a' : LBTerm}
    {b₀ : Expr ζ lps.length (n + 1)} {a₀ : Expr ζ lps.length n}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hsub : SubEnv σ.decls P)
    {A : Expr ζ lps.length n} {T : Expr ζ lps.length (n + 1)} (hval : SpecialSpine σ a → ShapeM σ a)
    (htb : TrM E B lps (Γ.snoc A) (Δ.pushLam none) b b₀) (hbT : E[Γ.snoc A] ⊢ b₀ : T)
    (ha : ErasesM E B lps σ Γ Δ a a') (hta : TrM E B lps Γ Δ a a₀) (hA : E[Γ] ⊢ a₀ : A) :
    E[Γ] ⊢ Subst.id.extend a₀ ⊣ Γ.snoc A ∧
      MLCtx.InstA E B lps a 0 (Subst.id.extend a₀) (Δ.pushLam none) Δ ∧
      ErasesM E B lps σ Γ Δ (a.liftLooseBVars' 0 0) a' ∧
      HeadInv σ E a (Γ.snoc A) (Δ.pushLam none) 0 b := by
  have hord := henv.metaOrderOK
  obtain ⟨u, hAu⟩ := hA.regular
  have hΓA : E[Γ.snoc A] ⊢ ok := .snoc hΓ ⟨u, hAu⟩
  have W : MLCtx.InstA E B lps a 0 (Subst.id.extend a₀) (Δ.pushLam none) Δ := by
    constructor
    · intro i t ht
      cases i with
      | zero =>
        simp only [MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
        subst ht
        refine ⟨by omega, fun _ => ⟨a₀, ?_, ?_⟩, by omega⟩
        · rw [liftLooseBVars'_zero]; exact PreTr.ofTrM hta
        · simp only [Expr.subst, Subst.extend_last]; exact fun {_ _} => .refl
      | succ i =>
        simp only [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, Option.map_eq_some_iff] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        refine ⟨by omega, by omega, fun _ => ⟨u, by simpa using hu, ?_⟩⟩
        rw [Expr.wk_subst_extend, Expr.subst_id]
        exact fun {_ _} => .refl
    · intro x t ht
      simp only [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      refine ⟨u, hu, ?_⟩
      rw [Expr.wk_subst_extend, Expr.subst_id]
      exact fun {_ _} => .refl
  have hς : E[Γ] ⊢ Subst.id.extend a₀ ⊣ Γ.snoc A :=
    SubstEq.extend (by simpa using hA) (SubstWF.id hΓ)
  have Ea : ErasesM E B lps σ Γ Δ (a.liftLooseBVars' 0 0) a' := by
    rw [liftLooseBVars'_zero]; exact ha
  have hfd : (Δ.pushLam none).findB 0 = some (.var (Fin.last n)) := by
    simp [MLCtx.pushLam, MLCtx.findB, MLDecl.denote]
  refine ⟨hς, W, Ea, fun hs => ?_⟩
  have hhb := HB.var_of_node hΓ hΓA hA (node_of_shapeM henv hsub (hval hs) hta)
  refine ⟨hΓA, ?_, _, hfd, hhb⟩
  exact PreTr.noHead hE hord (PreTr.ofTrM htb) (ρ := Ren.id) hfd hΓA
    (by rw [Expr.rename_id]; exact hhb) ⟨_, by rw [Expr.rename_id]; exact hbT⟩

/-- Substitution of a typed source value for the innermost bound variable of a typed body, under
locals without fix variables: the erasure of the instantiated body is the closed substitution of
the value's erasure into the body's erasure. Reference: `erases_subst0` (`MR E/ESubstitution.v:612`), with `wf_ext`,
`wf_local` and the typings of the body and the value as `henv`, `hsub`, `hE`, `hΓ` and the
typed translations. -/
theorem ErasesM.instS {P : List ConstantInfo} {σ : EvalEnv} {n : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a b : Lean.Expr} {b' a' : LBTerm}
    {b₀ : Expr ζ lps.length (n + 1)} {a₀ : Expr ζ lps.length n}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hsub : SubEnv σ.decls P)
    {A : Expr ζ lps.length n} {T : Expr ζ lps.length (n + 1)} (hval : SpecialSpine σ a → ShapeM σ a)
    (hb : ErasesM E B lps σ (Γ.snoc A) (Δ.pushLam none) b b')
    (htb : TrM E B lps (Γ.snoc A) (Δ.pushLam none) b b₀) (hbT : E[Γ.snoc A] ⊢ b₀ : T)
    (ha : ErasesM E B lps σ Γ Δ a a')
    (hta : TrM E B lps Γ Δ a a₀) (hA : E[Γ] ⊢ a₀ : A) (hcl : closedn 0 a' = true)
    (hΔ : ∀ y, Δ.findFix y = none) :
    ErasesM E B lps σ Γ Δ (b.instantiate1' a) (csubst a' 0 b') := by
  have hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type :=
    fun c ci h => (AbsFV.closed_types henv hsub c ci h).1
  obtain ⟨hς, W, Ea, hi⟩ := inst_setupS henv hE hΓ hsub hval htb hbT ha hta hA
  exact (ErasesM.instG hE henv.metaOrderOK hty hcl).1 _ _ _ _ _ hb _ _ _ 0 _ (noFV_pushLam hΔ) hΓ hς
    W Ea hi

/-- Substitution of a typed source value into a `casesOn` alternative erased under its field
binders, under locals without fix variables: the branch's body is substituted below the field
binders (the step of `iotaRed`, `MR E/EGlobalEnv.v:281 iota_red`, `substl`). Reference:
`erases_subst0` (`MR E/ESubstitution.v:612`) on the branches of `MR E/Extract.v:111 erases_tCase`.
-/
theorem ErasesAltM.instS {P : List ConstantInfo} {σ : EvalEnv} {n k : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a b : Lean.Expr} {a' t : LBTerm}
    {ns : List BinderName} {b₀ : Expr ζ lps.length (n + 1)} {a₀ : Expr ζ lps.length n}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hsub : SubEnv σ.decls P)
    {A : Expr ζ lps.length n} {T : Expr ζ lps.length (n + 1)} (hval : SpecialSpine σ a → ShapeM σ a)
    (hb : ErasesAltM E B lps σ (Γ.snoc A) (Δ.pushLam none) k b (ns, t))
    (htb : TrM E B lps (Γ.snoc A) (Δ.pushLam none) b b₀) (hbT : E[Γ.snoc A] ⊢ b₀ : T)
    (ha : ErasesM E B lps σ Γ Δ a a')
    (hta : TrM E B lps Γ Δ a a₀) (hA : E[Γ] ⊢ a₀ : A) (hcl : closedn 0 a' = true)
    (hΔ : ∀ y, Δ.findFix y = none) :
    ErasesAltM E B lps σ Γ Δ k (b.instantiate1' a) (ns, csubst a' ns.length t) := by
  have hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type :=
    fun c ci h => (AbsFV.closed_types henv hsub c ci h).1
  obtain ⟨hς, W, Ea, hi⟩ := inst_setupS henv hE hΓ hsub hval htb hbT ha hta hA
  have := (ErasesM.instG hE henv.metaOrderOK hty hcl).2 _ _ _ _ _ _ hb _ _ _ 0 _ (noFV_pushLam hΔ)
    hΓ hς W Ea hi
  simpa using this

end

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

theorem defn_of_isDefinition {c : Name} {ci : ConstantInfo}
    (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true) :
    ∃ d, findDecl σ.decls c = some (.defnInfo d) := by
  cases ci <;> simp_all [ConstantInfo.isDefinition]

/-- **A spine with a saturating head that is not an eliminator does not evaluate to a λ**: a
constructor with at least its arity of arguments, an inductive type or `Quot` (the conclusion of
`SrcDefeq.SpineOK` used by the β case, for `SrcEvalM`). -/
theorem spine_not_lam (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) {e v : Lean.Expr} (hev : SrcEvalM σ C e v) :
    ∀ {c : Name} {us : List Level} {bs : List Lean.Expr} {bb : MBinding ζ} {n : Name}
      {A b : Lean.Expr} {bi : BinderInfo},
      v = .lam n A b bi → e = mkAppN (.const c us) bs.toArray → B c = some bb →
      bb.isSpecial = true → (∀ η k, bb = .quot η k → k = .type) →
      (∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) os,
        bb ≠ .recr η s os) →
      (∀ cv, findDecl σ.decls c = some (.ctorInfo cv) → cv.numParams + cv.numFields ≤ bs.length) →
      False := by
  have head : ∀ {c c' : Name} {us us' : List Level} {as bs : List Lean.Expr},
      mkAppN (.const c' us') as.toArray = mkAppN (.const c us) bs.toArray → c' = c := by
    intro c c' us us' as bs hx
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact (foldl_app_const_inj hx).1
  have notLam : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {n : Name} {A b : Lean.Expr}
      {bi : BinderInfo}, mkAppN (.const c us) as.toArray ≠ .lam n A b bi := fun h =>
    CasesWhred.ne_mkAppN_const (fun _ _ h => by cases h) h.symm
  have defn : ∀ {c : Name} {d : DefinitionVal} {bb : MBinding ζ},
      findDecl σ.decls c = some (.defnInfo d) → B c = some bb → bb.isSpecial = true → False :=
    fun hd hb hs => SrcDefeq.defn_not_special henv hsub hd hb hs
  induction hev with
  | beta hns _ _ _ ihf =>
    intro c us bs bb n A b bi _ hx hb hs hq hr _
    obtain ⟨bs', -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact ihf rfl rfl hb hs hq hr fun cv hcv => SrcDefeq.spine_cond hns cv hcv
  | appCong =>
    intro c us bs bb n A b bi hv
    cases hv
  | delta _ hu =>
    intro c us bs bb n A b bi _ hx hb hs
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.unfold?_defn hu
    exact (defn hd hb hs).elim
  | deltaRec _ hc hdef =>
    intro c us bs bb n A b bi _ hx hb hs
    cases head hx
    obtain ⟨d, hd⟩ := defn_of_isDefinition hc hdef
    exact (defn hd hb hs).elim
  | constAtom => intro c us bs bb n A b bi hv; cases hv
  | eta he =>
    intro c us bs bb n A b bi _ hx hb hs hq hr hctor
    cases head hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt he
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, rfl⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hqa⟩ |
      ⟨rv, hrv, -⟩
    · have := hctor cv hcv
      obtain ⟨-, -, rfl⟩ := (by rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx; exact foldl_app_const_inj hx :
        _ ∧ _ ∧ _)
      omega
    · obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hiv
      exact (defn hd hb hs).elim
    · obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hqv)
      rw [hB] at hb; cases hb
      have := hq η _ rfl
      cases hk : qv.kind <;> rw [hk] at this hqa <;> simp [quotKindOf, quotEvalArity] at this hqa
    · obtain ⟨ι, η, s, os, hB, -⟩ := henv.lookup_recr (SrcDefeq.findDecl_sub hsub hrv)
      rw [hB] at hb; cases hb
      exact hr ι η s os rfl
  | ctor => intro c us bs bb n A b bi hv; exact (notLam hv).elim
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    intro c us bs bb n A b bi _ hx hb hs
    cases head hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    exact (defn hd hb hs).elim
  | quotMk => intro c us bs bb n A b bi hv; exact (notLam hv).elim
  | quotLift hc hk =>
    intro c us bs bb n A b bi _ hx hb hs hq
    cases head hx
    obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
    rw [hB] at hb; cases hb
    have := hq η _ rfl
    rw [hk] at this
    cases this
  | recIota hc | recIotaMut hc | recIotaNested hc =>
    intro c us bs bb n A b bi _ hx hb _ _ hr
    cases head hx
    obtain ⟨ι, η, s, os, hB, -⟩ := henv.lookup_recr (SrcDefeq.findDecl_sub hsub hc)
    rw [hB] at hb; cases hb
    exact (hr ι η s os rfl).elim
  | kernelConst => intro c us bs bb n A b bi hv; cases hv
  | kernelOp hk =>
    intro c us bs bb n A b bi _ hx hb hs
    cases head hx
    rw [H.tableNS _ _ _ hk hb] at hs
    cases hs
  | natZero | natSucc | lit => intro c us bs bb n A b bi hv; cases hv
  | zeta | proj | projProp | mdata =>
    intro c us bs bb n A b bi _ hx
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | atom ha =>
    rename_i e
    intro c us bs bb n A b bi _ hx
    refine absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => ?_)
    cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h

/-- A λ whose binder is not named `limbs` encodes no number (`encLit?`). -/
theorem encLit_none_of {x : Name} {b : LBTerm} (h : binderNameOf x ≠ .named "limbs") :
    encLit? (.lambda (binderNameOf x) b) = none := by
  cases hx : binderNameOf x with
  | named s =>
    have : s ≠ "limbs" := fun e => h (by rw [hx, e])
    simp [encLit?, this]
  | anon => simp [encLit?]

/-- **β** (`SrcEvalM.beta`) for a λ whose binder is not named `limbs`. -/
theorem simM_beta (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    {f a a' b v A : Lean.Expr} {x : Name} {bi : BinderInfo} (hns : ¬ ShortSpine σ (.app f a))
    (hlimbs : binderNameOf x ≠ .named "limbs")
    (hf : SrcEvalM σ (SrcConv E B lps) f (.lam x A b bi))
    (ha : SrcEvalM σ (SrcConv E B lps) a a')
    (hb : SrcEvalM σ (SrcConv E B lps) (b.instantiate1' a') v)
    (ihf : SimM E B lps σ lenv f (.lam x A b bi)) (iha : SimM E B lps σ lenv a a')
    (ihb : SimM E B lps σ lenv (b.instantiate1' a') v) :
    SimM E B lps σ lenv (.app f a) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hev : SrcEvalM σ (SrcConv E B lps) (.app f a) v := .beta hns hf ha hb
  have hnq : ∀ c us (bs : List Lean.Expr) (bb : MBinding ζ), f = mkAppN (.const c us) bs.toArray →
      B c = some bb → bb.isSpecial = true → (∀ η k, bb = .quot η k → k = .type) →
      (∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) os,
        bb ≠ .recr η s os) → False := by
    intro c us bs bb hfe hbb hs hq hr
    subst hfe
    exact spine_not_lam H henv hsub hf rfl rfl hbb hs hq hr (SrcDefeq.spine_cond hns)
  have hnc : ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv) := by
    intro c us cv hfn hc
    obtain ⟨ι, η, s, k, o, hB, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
    exact hnq c us bs _ rfl hB rfl (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  rcases app_invM H hns hnc her with
    ⟨rfl, hbx⟩ | ⟨tf, ta, rfl, herf, hera⟩
  · exact simM_box H sr hev hbx
  obtain ⟨f₀, a₀, hf₀, ha₀, rfl, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ : ∃ f₀ a₀, TrM E B lps .nil List.nil f f₀ ∧
      TrM E B lps .nil List.nil a a₀ ∧ t = .app f₀ a₀ ∧ (∃ F, E[.nil] ⊢ f₀ : F) ∧
      ∃ A, E[.nil] ⊢ a₀ : A := by
    by_cases hsp : SpecialHead B f
    · obtain ⟨c, us, bb, hfn, hb, hs⟩ := hsp
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
      by_cases hq : ∃ η k, bb = .quot η k ∧ k ≠ .type
      · obtain ⟨η, k, rfl, hk⟩ := hq
        exact quot_app_trM H henv hsub hb hk hf hns he ht
      · by_cases hr : ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι))
            (s : Fin ι.nsorts) (os : List (List (List Nat))), bb = .recr η s os
        · obtain ⟨ι, η, s, os, rfl⟩ := hr
          exact rec_app_trM H henv hsub hb hf hns he ht
        · exact (hnq c us bs bb rfl hb hs
            (fun η k h => Classical.byContradiction fun hk => hq ⟨η, k, h, hk⟩)
            fun ι η s os h => hr ⟨ι, η, s, os, h⟩).elim
    · exact TrM.wf_app hE hok hsp he ht
  cases hdeps with
  | app hdf hda =>
  obtain ⟨vf, hvf, hevf, -⟩ := ihf hf₀ ⟨F, hF⟩ herf hdf
  obtain ⟨va, hva, heva, -⟩ := iha ha₀ ⟨A₁, hA₁⟩ hera hda
  -- the typed translations of the λ and of the argument's value
  obtain ⟨tl, htl, hdl⟩ := sr hf₀ hF hf
  obtain ⟨ta', hta', hda'⟩ := sr ha₀ hA₁ ha
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv htl
  have h1 : E[.nil] ⊢ .app f₀ a₀ ≡ .app (.lam A₀ b₀) ta' : T :=
    DCong.defeq hE not_false (.app (.leaf hdl) (.leaf hda')) hok (DCong.CtxConv.refl hok) ht
  obtain ⟨X, Y, hl, hta'', -⟩ := h1.right.app_inv
  obtain ⟨T₀, -, hb₀T, hπ⟩ := hl.lam_inv
  have htaA : E[.nil] ⊢ ta' : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hta''
  obtain ⟨u, hA₀u⟩ := htaA.regular
  obtain ⟨tb', htb', hdb'⟩ := TrM.inst hE hok hord hb₀ hta' htaA hb₀T
  have hval : SpecialSpine σ a' → ShapeM σ a' := fun hs => valueSpecial H.table hB ha hs
  generalize hlv : Lean.Expr.lam x A b bi = lv at hvf
  cases hvf with
  | lam hA'' hAt hbody =>
    cases hlv
    obtain ⟨l, hl''⟩ := hAt
    have hAA : E[.nil] ⊢ A₀ ≡ _ : .sort u := SimCases.trM_defeq hE hA₀ hA'' hA₀u hl''
    have hb₀T'' := Defeq.snocConv hAA hb₀T
    have hokA : E[Metalean.Ctx.nil.snoc _] ⊢ ok := .snoc hok ⟨l, hl''⟩
    have htb'' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
      ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T''⟩
    have hsubst := ErasesM.instS henv hE hok hsub hval hbody htb'' hb₀T'' hva hta'
      (Defeq.defeqDF hAA htaA) (closed0M hta' hva) fun _ => rfl
    have hdl' := ErasesDepsM.eval H.resDeps hdf hevf
    cases hdl' with
    | lambda hdb =>
    obtain ⟨res, hres, hevres, hnum⟩ := ihb htb' ⟨_, hdb'.left⟩ hsubst
      (ErasesDepsM.csubst (ErasesDepsM.eval H.resDeps hda heva) hdb)
    exact ⟨res, hres, .beta hevf (encLit_none_of hlimbs) heva hevres, hnum⟩
  | box hbx =>
    subst hlv
    obtain ⟨t₁, htr₁, U, ht₁, hU⟩ := hbx
    have hlam : IsErasable E .nil (.lam A₀ b₀) :=
      RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE htr₁ htl ht₁ hl) hU
    obtain ⟨W, hW, hWe⟩ := IsErasable.inst hE htaA (IsErasable.lam_inv hE hok hlam)
    have hEb : IsErasable E .nil tb' :=
      RelInst.IsErasable.of_defeq (Defeq.retype hE hok hdb'.symm hW) hWe
    have hEv := ErasableS.evalM sr hb ⟨tb', htb', hEb⟩
    refine ⟨.box, .box hEv, .box hevf heva, fun k hk => ?_⟩
    subst hk
    exact absurd hEv (H.natNE _ (.lit k))
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hlv (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc | mdata => cases hlv

end EraseProof.Machine
