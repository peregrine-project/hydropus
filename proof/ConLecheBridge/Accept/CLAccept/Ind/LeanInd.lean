import CLAccept.Ind.Adequacy
import CLAccept.Ind.HeadMap
import CLAccept.Carve.Ind.LeanInd

/-!
# The Lean-level target over installed inductive types

Group 1's Lean-level statement (`accept_progEnv`, `LeanAccept.lean`) for definitions over a base,
with the adequacy of `TrM` against `TrX ∘ conv` now discharged for definitions whose types and
values mention inductive types, constructors and recursors (`IndTerm`, `Adequate.ofInd`), not only
for the core fragment (`CoreTerm`, which excludes every inductive head, `Nat` included).

The adequacy at a state needs that state's environment well formed and the binding of the
inductive names to read the η-heads (`BindsCorrI`); both are invariants of the construction:
`EnvWF` from the environment correspondence, `BindsCorrI` preserved by each definition step
(`bindsCorrI_defn`, by `CHead.map` of the η-heads, `EraseProof.indTerm_map`, `ctorTerm_map`,
`recrTerm_map`, `get_there_block`, `leanLargeElim_map`). So the fold is group 1's with that
invariant (`accept_progEnv_defsI`), and its hypotheses (`LHypsI`) ask for the adequacy only at
well-formed states with that binding.

`accept_progEnvI`: `checkDecls .verified pins maxNatSize (dsBase ++ vs.map convDefn) = .ok env`
gives `∃ ζ E B, ProgEnv (vs.reverse.map .defnInfo ++ P₀) ζ E B ∧ EnvWF E` from the base's
correspondence (with `BindsCorrI`) and `LHypsI`; `LHypsI.ofInd` gives `LHypsI` from the `TrM`
translations of definitions in `IndTerm`.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType EnvWF Level Inductive IndSig)
open CategoryTheory

variable {ζ : Sigs}

/-! ## Heads along a signature prefix -/

theorem ctorTerm_map_ok {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} {I : Inductive ζ ι}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {o : List Nat}
    {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.ctorTerm I η s k (paramLs ι.nlevels) o = .ok t₀) :
    Metalean.Frontend.ctorTerm (I.map pre) (η.map pre) s k (paramLs ι.nlevels) o = .ok (t₀.map pre) := by
  rw [EraseProof.ctorTerm_map, hok]; rfl

theorem ctorTermD_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} {I : Inductive ζ ι}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {o : List Nat}
    {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.ctorTerm I η s k (paramLs ι.nlevels) o = .ok t₀) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) :
    (ctorTermD I η s k o ls).map pre = ctorTermD (I.map pre) (η.map pre) s k o ls := by
  rw [ctorTermD_eq hok, ctorTermD_eq (ctorTerm_map_ok pre hok), Expr.map_instL]

theorem ctorHead_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} {I : Inductive ζ ι}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {o : List Nat}
    {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.ctorTerm I η s k (paramLs ι.nlevels) o = .ok t₀) :
    (ctorHead I η s k o hok).map pre = ctorHead (I.map pre) (η.map pre) s k o (ctorTerm_map_ok pre hok) :=
  CHead.ext_nl fun ls => ctorTermD_map pre hok ls

theorem recrTermL_map_ok {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} {I : Inductive ζ ι}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat} {t₀ : Expr ζ (ι.nlevels + 1) 0}
    (hok : Metalean.Frontend.recrTerm I η s (fun i => paramLs (ι.nlevels + 1) i.succ)
      (paramLs (ι.nlevels + 1) 0) mo = .ok t₀) :
    Metalean.Frontend.recrTerm (I.map pre) (η.map pre) s (fun i => paramLs (ι.nlevels + 1) i.succ)
      (paramLs (ι.nlevels + 1) 0) mo = .ok (t₀.map pre) := by
  rw [EraseProof.recrTerm_map, hok]; rfl

theorem recrTerm0_map_ok {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} {I : Inductive ζ ι}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat} {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.recrTerm I η s (paramLs ι.nlevels) .zero mo = .ok t₀) :
    Metalean.Frontend.recrTerm (I.map pre) (η.map pre) s (paramLs ι.nlevels) .zero mo =
      .ok (t₀.map pre) := by
  rw [EraseProof.recrTerm_map, hok]; rfl

theorem recrTermL_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} {I : Inductive ζ ι}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat} {t₀ : Expr ζ (ι.nlevels + 1) 0}
    (hok : Metalean.Frontend.recrTerm I η s (fun i => paramLs (ι.nlevels + 1) i.succ)
      (paramLs (ι.nlevels + 1) 0) mo = .ok t₀) {ℓ : Nat} (ls : Fin (ι.nlevels + 1) → Level ℓ) :
    (recrTermL I η s mo ls).map pre = recrTermL (I.map pre) (η.map pre) s mo ls := by
  rw [recrTermL_eq hok, recrTermL_eq (recrTermL_map_ok pre hok), Expr.map_instL]

theorem recrTerm0_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} {I : Inductive ζ ι}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat} {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.recrTerm I η s (paramLs ι.nlevels) .zero mo = .ok t₀) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) :
    (recrTerm0 I η s mo ls).map pre = recrTerm0 (I.map pre) (η.map pre) s mo ls := by
  rw [recrTerm0_eq hok, recrTerm0_eq (recrTerm0_map_ok pre hok), Expr.map_instL]

theorem recrHeadL_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} {I : Inductive ζ ι}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat} {t₀ : Expr ζ (ι.nlevels + 1) 0}
    (hok : Metalean.Frontend.recrTerm I η s (fun i => paramLs (ι.nlevels + 1) i.succ)
      (paramLs (ι.nlevels + 1) 0) mo = .ok t₀) :
    (recrHeadL I η s mo hok).map pre = recrHeadL (I.map pre) (η.map pre) s mo (recrTermL_map_ok pre hok) :=
  CHead.ext_nl fun ls => recrTermL_map pre hok ls

theorem recrHead0_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} {I : Inductive ζ ι}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat} {t₀ : Expr ζ ι.nlevels 0}
    (hok : Metalean.Frontend.recrTerm I η s (paramLs ι.nlevels) .zero mo = .ok t₀) :
    (recrHead0 I η s mo hok).map pre = recrHead0 (I.map pre) (η.map pre) s mo (recrTerm0_map_ok pre hok) :=
  CHead.ext_nl fun ls => recrTerm0_map pre hok ls

/-! ## The binding along a definition step -/

theorem mbinding_wk_ind {sig : Metalean.Sig} {b₀ : EraseProof.MBinding ζ} {ι : IndSig}
    {η' : Head (ζ.snoc sig) (.inductive ι)} {s : Fin ι.nsorts} (h : b₀.wk = .ind η' s) :
    ∃ η, b₀ = .ind η s ∧ η' = η.there := by
  cases b₀ <;> simp [EraseProof.MBinding.wk] at h
  rename_i ι₀ η s₀
  obtain ⟨rfl, h₁, h₂⟩ := h
  subst h₁; subst h₂
  exact ⟨_, rfl, rfl⟩

theorem mbinding_wk_ctor {sig : Metalean.Sig} {b₀ : EraseProof.MBinding ζ} {ι : IndSig}
    {η' : Head (ζ.snoc sig) (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)}
    {o : List Nat} (h : b₀.wk = .ctor η' s k o) :
    ∃ η, b₀ = .ctor η s k o ∧ η' = η.there := by
  cases b₀ <;> simp [EraseProof.MBinding.wk] at h
  rename_i ι₀ η s₀ k₀ o₀
  obtain ⟨rfl, h₁, h₂, h₃, h₄⟩ := h
  subst h₁; subst h₂; subst h₃; subst h₄
  exact ⟨_, rfl, rfl⟩

theorem mbinding_wk_recr {sig : Metalean.Sig} {b₀ : EraseProof.MBinding ζ} {ι : IndSig}
    {η' : Head (ζ.snoc sig) (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))}
    (h : b₀.wk = .recr η' s os) :
    ∃ η, b₀ = .recr η s os ∧ η' = η.there := by
  cases b₀ <;> simp [EraseProof.MBinding.wk] at h
  rename_i ι₀ η s₀ os₀
  obtain ⟨rfl, h₁, h₂, h₃⟩ := h
  subst h₁; subst h₂; subst h₃
  exact ⟨_, rfl, rfl⟩

/-- **`BindsCorrI` along a definition step.** -/
theorem bindsCorrI_defn {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorrI E B B') (c : Lean.Name) {nl : Nat} {t e : Expr ζ nl 0} :
    BindsCorrI (E.snoc (.def t e)) (B.wk.set c (.const (.here : Head (ζ.snoc (.const .def nl)) _)))
      (extendBinds B' (ConLeche.Name.ofLeanName c) nl) where
  toBindsCorr := bindsCorr_defn hB.toBindsCorr c nl
  ind {c'} ι η' s h := by
    by_cases hne : c' = c
    · subst hne; simp [EraseProof.Binds.set] at h
    · simp only [EraseProof.Binds.set, ite_eq_right hne, EraseProof.Binds.wk,
        Option.map_eq_some_iff] at h
      obtain ⟨b₀, hb₀, hw⟩ := h
      obtain ⟨η, rfl, rfl⟩ := mbinding_wk_ind hw
      obtain ⟨I, hI, hB'⟩ := hB.ind hb₀
      refine ⟨I.map (.step .refl), ?_, ?_⟩
      · rw [← hI]; exact EraseProof.get_there_block (E := E) (ent := .def t e) η
      · rw [extendBinds_ne hne, hB']
        show some ((indHead I η s).map (.step .refl)) = _
        rw [indHead_map']; rfl
  ctor {c'} ι η' s k o h := by
    by_cases hne : c' = c
    · subst hne; simp [EraseProof.Binds.set] at h
    · simp only [EraseProof.Binds.set, ite_eq_right hne, EraseProof.Binds.wk,
        Option.map_eq_some_iff] at h
      obtain ⟨b₀, hb₀, hw⟩ := h
      obtain ⟨η, rfl, rfl⟩ := mbinding_wk_ctor hw
      obtain ⟨I, t₀, hok, hI, hB'⟩ := hB.ctor hb₀
      refine ⟨I.map (.step .refl), t₀.map (.step .refl), ctorTerm_map_ok (.step .refl) hok, ?_, ?_⟩
      · rw [← hI]; exact EraseProof.get_there_block (E := E) (ent := .def t e) η
      · rw [extendBinds_ne hne, hB']
        show some ((ctorHead I η s k o hok).map (.step .refl)) = _
        rw [ctorHead_map]; rfl
  recr {c'} ι η' s orders h := by
    by_cases hne : c' = c
    · subst hne; simp [EraseProof.Binds.set] at h
    · simp only [EraseProof.Binds.set, ite_eq_right hne, EraseProof.Binds.wk,
        Option.map_eq_some_iff] at h
      obtain ⟨b₀, hb₀, hw⟩ := h
      obtain ⟨η, rfl, rfl⟩ := mbinding_wk_recr hw
      obtain ⟨I, mo, hI, hmo, hL, h0⟩ := hB.recr hb₀
      refine ⟨I.map (.step .refl), mo, ?_, hmo, fun hl => ?_, fun hl => ?_⟩
      · rw [← hI]; exact EraseProof.get_there_block (E := E) (ent := .def t e) η
      · obtain ⟨t₀, hok, hB'⟩ := hL ((EraseProof.leanLargeElim_map I _).mp hl)
        refine ⟨t₀.map (.step .refl), recrTermL_map_ok (.step .refl) hok, ?_⟩
        rw [extendBinds_ne hne, hB']
        show some ((recrHeadL I η s mo hok).map (.step .refl)) = _
        rw [recrHeadL_map]; rfl
      · obtain ⟨t₀, hok, hB'⟩ := h0 (fun h' => hl ((EraseProof.leanLargeElim_map I _).mpr h'))
        refine ⟨t₀.map (.step .refl), recrTerm0_map_ok (.step .refl) hok, ?_⟩
        rw [extendBinds_ne hne, hB']
        show some ((recrHead0 I η s mo hok).map (.step .refl)) = _
        rw [recrHead0_map]; rfl

/-! ## The fold with the invariant -/

/-- The Lean-side states reached from a base, indexed by the definitions processed so far (as group
1's `LReach`, with the index). -/
inductive LReachP {ζ₀ : Sigs} (E₀ : Env ζ₀) (B₀ : EraseProof.Binds ζ₀) (B₀' : CBinds ζ₀)
    (env₀ : ConLeche.Env) (P₀ : List Lean.ConstantInfo) :
    List Lean.DefinitionVal → {ζ : Sigs} → Env ζ → EraseProof.Binds ζ → CBinds ζ →
      ConLeche.Env → List Lean.ConstantInfo → Prop
  | base : LReachP E₀ B₀ B₀' env₀ P₀ List.nil E₀ B₀ B₀' env₀ P₀
  | defn {pre : List Lean.DefinitionVal} {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ}
      {B' : CBinds ζ} {env : ConLeche.Env} {P : List Lean.ConstantInfo} {v : Lean.DefinitionVal}
      {t e : Expr ζ v.levelParams.length 0} :
      LReachP E₀ B₀ B₀' env₀ P₀ pre E B B' env P →
      LReachP E₀ B₀ B₀' env₀ P₀ (pre ++ [v]) (E.snoc (.def t e)) (B.wk.set v.name (.const .here))
        (extendBinds B' (ConLeche.Name.ofLeanName v.name) v.levelParams.length)
        ⟨.defnInfo (cvOf v) (CLB.conv v.value) (convHintK v.hints) :: env.consts, env.tables⟩
        (.defnInfo v :: P)

/-- The hypotheses along the Lean-side chain, as group 1's `LHyps`, with each definition's
adequacy asked at the states reached by exactly the definitions before it (where the constants it
mentions are bound), well formed and with `BindsCorrI`. -/
structure LHypsI {ζ₀ : Sigs} (E₀ : Env ζ₀) (B₀ : EraseProof.Binds ζ₀) (B₀' : CBinds ζ₀)
    (env₀ : ConLeche.Env) (P₀ : List Lean.ConstantInfo) (vs : List Lean.DefinitionVal) : Prop where
  open_ : ∀ {pre : List Lean.DefinitionVal} {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ}
      {B' : CBinds ζ} {env : ConLeche.Env} {P : List Lean.ConstantInfo},
      LReachP E₀ B₀ B₀' env₀ P₀ pre E B B' env P → ∀ L, Open E B' L env
  adequate : ∀ {pre post : List Lean.DefinitionVal} {v : Lean.DefinitionVal},
      vs = pre ++ v :: post →
      ∀ {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
      {env : ConLeche.Env} {P : List Lean.ConstantInfo},
      LReachP E₀ B₀ B₀' env₀ P₀ pre E B B' env P → EnvWF E → BindsCorrI E B B' →
      Adequate E B B' v
  safe : ∀ v ∈ vs, v.safety = .safe
  all : ∀ v ∈ vs, v.all = [v.name]

/-- **Acceptance of Lean definitions yields `ProgEnv` and `EnvWF`**, along a run, with the
invariant `BindsCorrI`. -/
theorem accept_progEnv_defsI {pins : List ConLeche.NatOpPinSet} {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {B₀ : EraseProof.Binds ζ₀} {B₀' : CBinds ζ₀} {env₀ : ConLeche.Env}
    {P₀ : List Lean.ConstantInfo} {vsAll : List Lean.DefinitionVal}
    (hH : LHypsI E₀ B₀ B₀' env₀ P₀ vsAll) :
    ∀ {vs pre : List Lean.DefinitionVal}, vsAll = pre ++ vs →
      ∀ {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ} {env env' : ConLeche.Env}
        {P : List Lean.ConstantInfo},
      ConLeche.PureRun pins (vs.map convDefn) env env' →
      LReachP E₀ B₀ B₀' env₀ P₀ pre E B B' env P →
      EraseProof.ProgEnv P ζ E B → (∀ L, EnvCorr E B' L env) → BindsCorrI E B B' →
      NameCorr P env →
      ∃ (ζ' : Sigs) (E' : Env ζ') (B₁ : EraseProof.Binds ζ') (B₁' : CBinds ζ'),
        EraseProof.ProgEnv (vs.reverse.map .defnInfo ++ P) ζ' E' B₁ ∧
          (∀ L, EnvCorr E' B₁' L env') ∧ Metalean.EnvWF E'
  | [], _, _, _, E, B, B', _, _, _, .nil _, _, hP, hEC, _, _ =>
    ⟨_, E, B, B', by simpa using hP, hEC, (hEC (.ofNames [])).wf⟩
  | v :: vs, pre, hsplit, _, E, B, B', env, env', P, .cons hstep rest, hr, hP, hEC, hBI, hNC => by
    have hv : v ∈ vsAll := by rw [hsplit]; simp
    have hrun : ConLeche.Semantics.DeclDefnRun env (cvOf v) (CLB.conv v.value)
        (convHintK v.hints) _ :=
      (ConLeche.Semantics.checkDeclRun_of (Ind := fun _ _ _ => True) (fun _ => trivial)
        hstep).2
    have hnd : (v.levelParams.map ConLeche.Name.ofLeanName).Nodup := by
      obtain ⟨_, _, hcv, -⟩ := hrun
      exact nodup_of_nodup hcv.2.1
    obtain ⟨t, e, t', e', htM, heM, htX, heX, hadt, hade, htw, hew⟩ :=
      hH.adequate hsplit hr (hEC (.ofNames [])).wf hBI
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
      accept_progEnv_defsI hH (pre := pre ++ [v]) (by rw [hsplit]; simp) rest
        (.defn (v := v) (t := t) (e := e) hr) hP' hEC' (bindsCorrI_defn hBI v.name)
        (nameCorr_defn hNC v _ _)
    exact ⟨ζ', E', B₁, B₁', by simpa using hP₁, hEC₁, hwf⟩

/-- **The target statement for definitions over a base of inductive types**:
a stream accepted by `checkDecls .verified`, made of a prefix `dsBase` (which installs the base,
for instance its inductive blocks) and the definitions `vs`, gives `ProgEnv` over the base's `P₀`
and a well-formed Metalean environment, which contains the typing of every definition's
translated value at its translated type (`EntryWF.def`). -/
theorem accept_progEnvI {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    {dsBase : List ConLeche.Declaration} {vs : List Lean.DefinitionVal} {env : ConLeche.Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize
      (dsBase ++ vs.map convDefn).toArray = .ok env)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {B₀ : EraseProof.Binds ζ₀} {B₀' : CBinds ζ₀}
    {P₀ : List Lean.ConstantInfo}
    (hbase : ∀ env₀, ConLeche.PureRun pins dsBase ConLeche.Env.empty env₀ →
      EraseProof.ProgEnv P₀ ζ₀ E₀ B₀ ∧ (∀ L, EnvCorr E₀ B₀' L env₀) ∧ BindsCorrI E₀ B₀ B₀' ∧
        NameCorr P₀ env₀ ∧ LHypsI E₀ B₀ B₀' env₀ P₀ vs) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : EraseProof.Binds ζ),
      EraseProof.ProgEnv (vs.reverse.map .defnInfo ++ P₀) ζ E B ∧ Metalean.EnvWF E := by
  obtain ⟨env₀, h₀, h₁⟩ := pureRun_split (checkDecls_pureRun h)
  obtain ⟨hP, hEC, hBI, hNC, hH⟩ := hbase env₀ h₀
  obtain ⟨ζ, E, B, -, hP', -, hwf⟩ :=
    accept_progEnv_defsI hH (pre := []) (by simp) h₁ .base hP hEC hBI hNC
  exact ⟨ζ, E, B, hP', hwf⟩

/-- **The chain hypotheses at inductive-type heads**: the definitions' types and values are in
`IndTerm` with `TrM` translations at every reached state; the adequacy is `Adequate.ofInd`. -/
theorem LHypsI.ofInd {ζ₀ : Sigs} {E₀ : Env ζ₀} {B₀ : EraseProof.Binds ζ₀} {B₀' : CBinds ζ₀}
    {env₀ : ConLeche.Env} {P₀ : List Lean.ConstantInfo} {vs : List Lean.DefinitionVal}
    (hO : ∀ {pre : List Lean.DefinitionVal} {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ}
      {B' : CBinds ζ} {env : ConLeche.Env} {P : List Lean.ConstantInfo},
      LReachP E₀ B₀ B₀' env₀ P₀ pre E B B' env P → ∀ L, Open E B' L env)
    (hind : ∀ {pre post : List Lean.DefinitionVal} {v : Lean.DefinitionVal},
      vs = pre ++ v :: post →
      ∀ {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
      {env : ConLeche.Env} {P : List Lean.ConstantInfo},
      LReachP E₀ B₀ B₀' env₀ P₀ pre E B B' env P →
      IndTerm B v.type ∧ IndTerm B v.value ∧
      ∃ t e : Expr ζ v.levelParams.length 0,
        EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.type t ∧
          EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.value e)
    (hsafe : ∀ v ∈ vs, v.safety = .safe) (hall : ∀ v ∈ vs, v.all = [v.name]) :
    LHypsI E₀ B₀ B₀' env₀ P₀ vs where
  open_ := hO
  adequate := by
    intro pre post v hsplit ζ E B B' env P hr hE hBI
    obtain ⟨hct, hcv, t, e, htM, heM⟩ := hind hsplit hr
    exact Adequate.ofInd hE hBI hct hcv htM heM
  safe := hsafe
  all := hall

end CLAccept
