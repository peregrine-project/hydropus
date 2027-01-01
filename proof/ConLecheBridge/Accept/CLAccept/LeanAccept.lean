import CLAccept.LeanTr
import CLAccept.Carve.LeanAccept

/-!
# Acceptance yields `ProgEnv` and `EnvWF` (definitions)

The target form: from `checkDecls .verified pins maxNatSize (conv P) = .ok env`, a
Metalean environment `E` with `ProgEnv P ζ E B` (lean-to-lambdabox's relation between Lean's
declarations and Metalean's environment, over `TrM`) and `EnvWF E`. Here for the definitions of
`P` over a base (the declarations before them, with their correspondence as a hypothesis). Each
definition's entry is the `TrM` translation of its type and value; it is typed through the `TrX`
translation of the con-leche form (`accept_defn_step`, at the level context `leanLv
v.levelParams` of size `v.levelParams.length`, as `ProgEnv` requires) and the adequacy of `TrM`
against `TrX ∘ conv` (`Adequate`), which holds with equal translations on the core fragment
(`Adequate.ofCore`, from `trM_trX`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)

/-! ## Lean definitions as con-leche reads them -/

/-- A Lean definition as a con-leche declaration (`CLB.conv` on its type and value). -/
def convDefn (v : Lean.DefinitionVal) : ConLeche.Declaration :=
  .defnDecl ⟨ConLeche.Name.ofLeanName v.name, v.levelParams.map ConLeche.Name.ofLeanName,
    CLB.conv v.type⟩ (CLB.conv v.value) (convHintK v.hints)

/-! ## The bindings after a definition -/

theorem natLitM_map {ζ₁ ζ₂ : Sigs} {ℓ : Nat} (pre : ζ₁ ⟶ ζ₂)
    (η : Head ζ₁ (.inductive EraseProof.natSig)) :
    ∀ (k : Nat) {m : Nat}, (EraseProof.natLitM (ℓ := ℓ) (n := m) η k).map pre =
      EraseProof.natLitM (η.map pre) k
  | 0, _ => by
    show Expr.ctor _ _ _ _ _ _ _ = _
    simp only [EraseProof.natLitM]
    congr 1 <;> funext i <;> exact Fin.elim0 i
  | k + 1, _ => by
    show Expr.ctor _ _ _ _ _ _ _ = _
    simp only [EraseProof.natLitM]
    congr 1
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
    · funext i
      have : i = 0 := Subsingleton.elim _ _
      subst this
      exact natLitM_map pre η k

theorem bindsCorr_defn {ζ : Sigs} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorr B B') (c : Lean.Name) (nl : Nat) :
    BindsCorr (B.wk.set c (.const (.here : Head (ζ.snoc (.const .def nl)) _)))
      (extendBinds B' (ConLeche.Name.ofLeanName c) nl) where
  const {c'} kind nl' η h := by
    simp only [EraseProof.Binds.set] at h
    by_cases hc : c' = c
    · subst hc
      simp only [ite_true, Option.some.injEq] at h
      cases h
      simp only [extendBinds, ite_true]; rfl
    · rw [ite_eq_right hc] at h
      simp only [EraseProof.Binds.wk, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, hbw⟩ := h
      cases b with
      | const η₀ =>
        cases hbw
        have hne : ConLeche.Name.ofLeanName c' ≠ ConLeche.Name.ofLeanName c :=
          fun h => hc (ofLeanName_injective h)
        simp only [extendBinds, hne, ite_false, CBinds.map, hB.const hb, Option.map_some]
        rfl
      | _ => cases hbw
  lit {ηNat o₀ o₁} k hN hz hs := by
    have hof : ∀ {n : Lean.Name} {b : EraseProof.MBinding (ζ.snoc (.const .def nl))},
        (B.wk.set c (.const (.here : Head (ζ.snoc (.const .def nl)) _))) n = some b → n ≠ c →
        (B n).map EraseProof.MBinding.wk = some b := by
      intro n b h hn
      simp only [EraseProof.Binds.set, ite_eq_right hn] at h
      exact h
    by_cases hcN : ``Nat = c
    · subst hcN; simp [EraseProof.Binds.set] at hN
    by_cases hcz : ``Nat.zero = c
    · subst hcz; simp [EraseProof.Binds.set] at hz
    by_cases hcs : ``Nat.succ = c
    · subst hcs; simp [EraseProof.Binds.set] at hs
    have hN' := hof hN hcN
    have hz' := hof hz hcz
    have hs' := hof hs hcs
    simp only [Option.map_eq_some_iff] at hN' hz' hs'
    obtain ⟨bN, hbN, hwN⟩ := hN'
    obtain ⟨bz, hbz, hwz⟩ := hz'
    obtain ⟨bs, hbs, hws⟩ := hs'
    cases bN with
    | ind η₀ s₀ =>
      cases hwN
      cases bz with
      | ctor η₁ s₁ c₁ o =>
        cases hwz
        cases bs with
        | ctor η₂ s₂ c₂ o' =>
          cases hws
          simp only [extendBinds, CBinds.map, hB.lit k hbN hbz hbs, Option.map_some,
            Option.some.injEq]
          simp only [LitHead.map, natLitHead, natLitM_map]
          rfl
        | _ => cases hws
      | _ => cases hwz
    | _ => cases hwN
  ind0 {c'} ι η s h hp hi := by
    simp only [EraseProof.Binds.set] at h
    by_cases hc : c' = c
    · subst hc; simp at h
    · rw [ite_eq_right hc] at h
      simp only [EraseProof.Binds.wk, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, hbw⟩ := h
      cases b with
      | ind η₀ s₀ =>
        cases hbw
        have hne : ConLeche.Name.ofLeanName c' ≠ ConLeche.Name.ofLeanName c :=
          fun h => hc (ofLeanName_injective h)
        simp only [extendBinds, hne, ite_false, CBinds.map, hB.ind0 hb hp hi, Option.map_some,
          indHead0_map]
        rfl
      | _ => cases hbw

/-! ## The chain -/

/-- The con-leche constant of a Lean definition. -/
def cvOf (v : Lean.DefinitionVal) : ConLeche.ConstantVal :=
  ⟨ConLeche.Name.ofLeanName v.name, v.levelParams.map ConLeche.Name.ofLeanName, CLB.conv v.type⟩

/-- The names of `P` are stored in `env`. -/
def NameCorr (P : List Lean.ConstantInfo) (env : ConLeche.Env) : Prop :=
  ∀ c ci, EraseProof.findDecl P c = some ci → ∃ ci', env.find? (ConLeche.Name.ofLeanName c) = some ci'

theorem nameCorr_defn {P : List Lean.ConstantInfo} {env : ConLeche.Env} (h : NameCorr P env)
    (v : Lean.DefinitionVal) (value : CExpr) (hint : ConLeche.ReducibilityHint) :
    NameCorr (.defnInfo v :: P) ⟨.defnInfo (cvOf v) value hint :: env.consts, env.tables⟩ := by
  intro c ci hc
  rw [find?_cons]
  by_cases hn : v.name = c
  · subst hn; exact ⟨_, ite_eq_left rfl⟩
  · have hn' : ¬ (ConLeche.ConstantInfo.defnInfo (cvOf v) value hint).name =
        ConLeche.Name.ofLeanName c := fun h => hn (ofLeanName_injective h)
    rw [ite_eq_right hn']
    simp only [EraseProof.findDecl, List.find?_cons] at hc
    have hb : ((Lean.ConstantInfo.defnInfo v).name == c) = false := by
      have : (Lean.ConstantInfo.defnInfo v).name = v.name := rfl
      rw [this]; simpa using hn
    rw [hb] at hc
    exact h c ci hc

/-- The Lean-side states the definition steps reach from a base. -/
inductive LReach {ζ₀ : Sigs} (E₀ : Env ζ₀) (B₀ : EraseProof.Binds ζ₀) (B₀' : CBinds ζ₀)
    (env₀ : ConLeche.Env) (P₀ : List Lean.ConstantInfo) :
    {ζ : Sigs} → Env ζ → EraseProof.Binds ζ → CBinds ζ → ConLeche.Env →
      List Lean.ConstantInfo → Prop
  | base : LReach E₀ B₀ B₀' env₀ P₀ E₀ B₀ B₀' env₀ P₀
  | defn {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ} {env : ConLeche.Env}
      {P : List Lean.ConstantInfo} {v : Lean.DefinitionVal}
      {t e : Expr ζ v.levelParams.length 0} :
      LReach E₀ B₀ B₀' env₀ P₀ E B B' env P →
      LReach E₀ B₀ B₀' env₀ P₀ (E.snoc (.def t e)) (B.wk.set v.name (.const .here))
        (extendBinds B' (ConLeche.Name.ofLeanName v.name) v.levelParams.length)
        ⟨.defnInfo (cvOf v) (CLB.conv v.value) (convHintK v.hints) :: env.consts, env.tables⟩
        (.defnInfo v :: P)

/-- The adequacy of `TrM` against `TrX ∘ conv` for one definition at a state: its type and value
have `TrM` translations (which `ProgEnv` records) and `TrX` translations of their con-leche forms,
and once the `TrX` ones are typed (which con-leche's acceptance gives) the `TrM` ones are
convertible to them. On the core fragment the two translations coincide (`Adequate.ofCore`); with
saturated inductive heads they differ by β, with `let` by ζ (TrM inlines the value). -/
def Adequate {ζ : Sigs} (E : Env ζ) (B : EraseProof.Binds ζ) (B' : CBinds ζ)
    (v : Lean.DefinitionVal) : Prop :=
  ∃ t e t' e' : Expr ζ v.levelParams.length 0,
    EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.type t ∧
    EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.value e ∧
    TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.type) t' ∧
    TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.value) e' ∧
    (∀ u, E[.nil] ⊢ t' : .sort u → E[.nil] ⊢ t ≡ t' : .sort u) ∧
    (∀ T, E[.nil] ⊢ e' : T → E[.nil] ⊢ e ≡ e' : T) ∧
    WPT E B' (leanLv v.levelParams) .nil (CLB.conv v.type) t' ∧
    WPT E B' (leanLv v.levelParams) .nil (CLB.conv v.value) e'

/-- On the core fragment, adequacy holds with equal translations (`trM_trX`). -/
theorem Adequate.ofCore {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hBC : BindsCorr B B') {v : Lean.DefinitionVal} (hct : CoreTerm B v.type)
    (hcv : CoreTerm B v.value) {t e : Expr ζ v.levelParams.length 0}
    (htM : EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.type t)
    (heM : EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.value e) :
    Adequate E B B' v :=
  ⟨t, e, t, e, htM, heM, trM_trX hBC htM hct, trM_trX hBC heM hcv,
    fun _ h => h, fun _ h => h, .noProj (noProj_conv_of_coreTerm hct),
    .noProj (noProj_conv_of_coreTerm hcv)⟩

/-- The hypotheses along the Lean-side chain: the open steps at the reached states; the adequacy
of the definitions' translations there; the two Lean-side facts con-leche does not check
(`safety`, `all`). -/
structure LHyps {ζ₀ : Sigs} (E₀ : Env ζ₀) (B₀ : EraseProof.Binds ζ₀) (B₀' : CBinds ζ₀)
    (env₀ : ConLeche.Env) (P₀ : List Lean.ConstantInfo) (vs : List Lean.DefinitionVal) : Prop where
  open_ : ∀ {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ} {env : ConLeche.Env}
      {P : List Lean.ConstantInfo}, LReach E₀ B₀ B₀' env₀ P₀ E B B' env P → ∀ L, Open E B' L env
  adequate : ∀ {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
      {env : ConLeche.Env} {P : List Lean.ConstantInfo},
      LReach E₀ B₀ B₀' env₀ P₀ E B B' env P → BindsCorr B B' → ∀ v ∈ vs, Adequate E B B' v
  safe : ∀ v ∈ vs, v.safety = .safe
  all : ∀ v ∈ vs, v.all = [v.name]

/-- **Acceptance of Lean definitions yields `ProgEnv` and `EnvWF`**, along a run. -/
theorem accept_progEnv_defs {pins : List ConLeche.NatOpPinSet} {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {B₀ : EraseProof.Binds ζ₀} {B₀' : CBinds ζ₀} {env₀ : ConLeche.Env}
    {P₀ : List Lean.ConstantInfo} {vsAll : List Lean.DefinitionVal}
    (hH : LHyps E₀ B₀ B₀' env₀ P₀ vsAll) :
    ∀ {vs : List Lean.DefinitionVal}, (∀ v ∈ vs, v ∈ vsAll) →
      ∀ {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ} {env env' : ConLeche.Env}
        {P : List Lean.ConstantInfo},
      ConLeche.PureRun pins (vs.map convDefn) env env' →
      LReach E₀ B₀ B₀' env₀ P₀ E B B' env P →
      EraseProof.ProgEnv P ζ E B → (∀ L, EnvCorr E B' L env) → BindsCorr B B' → NameCorr P env →
      ∃ (ζ' : Sigs) (E' : Env ζ') (B₁ : EraseProof.Binds ζ') (B₁' : CBinds ζ'),
        EraseProof.ProgEnv (vs.reverse.map .defnInfo ++ P) ζ' E' B₁ ∧
          (∀ L, EnvCorr E' B₁' L env') ∧ Metalean.EnvWF E'
  | [], _, _, E, B, B', _, _, _, .nil _, _, hP, hEC, _, _ =>
    ⟨_, E, B, B', by simpa using hP, hEC, (hEC (.ofNames [])).wf⟩
  | v :: vs, hsub, _, E, B, B', env, env', P, .cons hstep rest, hr, hP, hEC, hBC, hNC => by
    have hv : v ∈ vsAll := hsub v (List.mem_cons_self ..)
    have hrun : ConLeche.Semantics.DeclDefnRun env (cvOf v) (CLB.conv v.value)
        (convHintK v.hints) _ :=
      (ConLeche.Semantics.checkDeclRun_of (Ind := fun _ _ _ => True) (fun _ => trivial)
        hstep).2
    have hnd : (v.levelParams.map ConLeche.Name.ofLeanName).Nodup := by
      obtain ⟨_, _, hcv, -⟩ := hrun
      exact nodup_of_nodup hcv.2.1
    obtain ⟨t, e, t', e', htM, heM, htX, heX, hadt, hade, htw, hew⟩ := hH.adequate hr hBC v hv
    obtain ⟨⟨u, htu⟩, he', henv₂, hnone⟩ :=
      accept_defn_step (hEC (leanLv v.levelParams)) (hH.open_ hr (leanLv v.levelParams)) hrun
        htX heX htw hew
    subst henv₂
    have htt := hadt u htu
    have hee : E[.nil] ⊢ e ≡ e' : t := .defeqDF htt.symm (hade _ he')
    have hfind : EraseProof.findDecl P v.name = none := by
      cases hf : EraseProof.findDecl P v.name with
      | none => rfl
      | some ci =>
        obtain ⟨ci', hci'⟩ := hNC _ _ hf
        have h1 : ConLeche.Name.ofLeanName v.name = (cvOf v).name := rfl
        rw [h1, hnone] at hci'
        cases hci'
    have hP' := EraseProof.ProgEnv.defn1 hP hfind (List.Nodup.of_map _ hnd) (hH.safe v hv)
      (hH.all v hv) htM heM
    have hEC' := envCorr_defn (L₀ := leanLv v.levelParams) (hint := convHintK v.hints) hEC hnone
      (leanLv_reads _) htX heX htt hee
    obtain ⟨ζ', E', B₁, B₁', hP₁, hEC₁, hwf⟩ :=
      accept_progEnv_defs hH (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) rest
        (.defn (v := v) (t := t) (e := e) hr) hP' hEC' (bindsCorr_defn hBC v.name _)
        (nameCorr_defn hNC v _ _)
    exact ⟨ζ', E', B₁, B₁', by simpa using hP₁, hEC₁, hwf⟩

/-! ## From the checker's verdict -/

/-- **The target statement for definitions over a base**: a stream accepted by
`checkDecls .verified`, made of a prefix `dsBase` and the definitions `vs` (as con-leche reads
them, `convDefn`), gives `ProgEnv` for the definitions over the base's `P₀` and a well-formed
Metalean environment, which contains the typing of every definition's translated value at its
translated type (`EntryWF.def`). `hbase`: the base's correspondence (for the inductive types it
installs, group 2) and the chain hypotheses. -/
theorem accept_progEnv {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    {dsBase : List ConLeche.Declaration} {vs : List Lean.DefinitionVal} {env : ConLeche.Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize
      (dsBase ++ vs.map convDefn).toArray = .ok env)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {B₀ : EraseProof.Binds ζ₀} {B₀' : CBinds ζ₀}
    {P₀ : List Lean.ConstantInfo}
    (hbase : ∀ env₀, ConLeche.PureRun pins dsBase ConLeche.Env.empty env₀ →
      EraseProof.ProgEnv P₀ ζ₀ E₀ B₀ ∧ (∀ L, EnvCorr E₀ B₀' L env₀) ∧ BindsCorr B₀ B₀' ∧
        NameCorr P₀ env₀ ∧ LHyps E₀ B₀ B₀' env₀ P₀ vs) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : EraseProof.Binds ζ),
      EraseProof.ProgEnv (vs.reverse.map .defnInfo ++ P₀) ζ E B ∧ Metalean.EnvWF E := by
  obtain ⟨env₀, h₀, h₁⟩ := pureRun_split (checkDecls_pureRun h)
  obtain ⟨hP, hEC, hBC, hNC, hH⟩ := hbase env₀ h₀
  obtain ⟨ζ, E, B, -, hP', -, hwf⟩ :=
    accept_progEnv_defs hH (fun _ hv => hv) h₁ .base hP hEC hBC hNC
  exact ⟨ζ, E, B, hP', hwf⟩

theorem bindsCorr_empty : BindsCorr (fun _ => none : EraseProof.Binds .nil) (CBinds.empty .nil) where
  const h := nomatch h
  lit _ h := nomatch h
  ind0 h := nomatch h

/-- **The target statement for a program of definitions**: `checkDecls .verified pins maxNatSize
(conv P) = .ok env` gives `∃ ζ E B, ProgEnv P ζ E B ∧ EnvWF E`, for `P` the definitions `vs`
(newest first, as `ProgEnv` lists them), under the chain hypotheses (`LHyps`: the open steps, the
adequacy of the translations, `safety` and `all`). -/
theorem accept_progEnv_program {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    {vs : List Lean.DefinitionVal} {env : ConLeche.Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (vs.map convDefn).toArray = .ok env)
    (hH : LHyps (Env.nil : Env .nil) (fun _ => none) (CBinds.empty .nil) ConLeche.Env.empty
      List.nil vs) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : EraseProof.Binds ζ),
      EraseProof.ProgEnv (vs.reverse.map .defnInfo) ζ E B ∧ Metalean.EnvWF E := by
  obtain ⟨ζ, E, B, -, hP', -, hwf⟩ :=
    accept_progEnv_defs hH (fun _ hv => hv) (checkDecls_pureRun h) .base .nil envCorr_empty
      bindsCorr_empty (fun _ _ h => by simp [EraseProof.findDecl] at h)
  exact ⟨ζ, E, B, by simpa using hP', hwf⟩

/-- The chain hypotheses on the core fragment: the definitions' types and values are core terms
with `TrM` translations at every reached state. -/
theorem LHyps.ofCore {ζ₀ : Sigs} {E₀ : Env ζ₀} {B₀ : EraseProof.Binds ζ₀} {B₀' : CBinds ζ₀}
    {env₀ : ConLeche.Env} {P₀ : List Lean.ConstantInfo} {vs : List Lean.DefinitionVal}
    (hO : ∀ {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ} {env : ConLeche.Env}
      {P : List Lean.ConstantInfo}, LReach E₀ B₀ B₀' env₀ P₀ E B B' env P → ∀ L, Open E B' L env)
    (hcore : ∀ {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
      {env : ConLeche.Env} {P : List Lean.ConstantInfo},
      LReach E₀ B₀ B₀' env₀ P₀ E B B' env P → ∀ v ∈ vs,
      CoreTerm B v.type ∧ CoreTerm B v.value ∧
      ∃ t e : Expr ζ v.levelParams.length 0,
        EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.type t ∧
          EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.value e)
    (hsafe : ∀ v ∈ vs, v.safety = .safe) (hall : ∀ v ∈ vs, v.all = [v.name]) :
    LHyps E₀ B₀ B₀' env₀ P₀ vs where
  open_ := hO
  adequate hr hBC v hv := by
    obtain ⟨hct, hcv, t, e, htM, heM⟩ := hcore hr v hv
    exact Adequate.ofCore hBC hct hcv htM heM
  safe := hsafe
  all := hall

end CLAccept
