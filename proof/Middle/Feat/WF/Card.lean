import Middle.Feat.Rec.WFCheck
import Middle.Feat.Rec.WFFix
import Middle.AllProg.UniReal
import Middle.AllProg.MutHyp
import EraseProof.Simulation.RecPre
import LcnfProof.Nest.NoBlocks
import Middle.Feat.WF.NormLet
import Middle.Feat.WF.TyTrans

/-!
# Well-founded recursion and mutual blocks

Well-founded recursion: a definition compiled by `WellFounded.fix` (or `WellFounded.Nat.fix`,
`WellFounded.extrinsicFix`), whose relation is arbitrary, with a kernel-checked equation lemma
`f.eq_def : ∀ xs, f xs = rhs` whose right-hand side is the body of the compiled `_unsafe_rec`
companion (the check `eqDefB`). The source semantics unfolds such a call by the checked equation
(`deltaEq`), as Coq's `Function`/`Equations` unfold a definition by its unfolding lemma
(`f_equation`) rather than by conversion, and MetaRocq unfolds `tFix` (`red_fix`).

Mutual blocks: `ErasedAdequacyM` (`Middle/AllProg/MutHyp.lean`) from the adequacy in MetaRocq's
form (`ErasedAdequacyE`, `Middle/AllProg/UniReal.lean`), on the block-normalised program `normP`.
-/

open Lean Erasure EraseProof Metalean Metalean.StructSemantics
open Middle.Feat.Rec.WFCheck EraseProof.SimRecPre
open EraseProof.ProgModel.Gen (exprEqL exprEqL_sound GEnv)

namespace Middle.Feat.WF

/-! ## Card `wf`: the grammar -/

/-- The kernel heads through which Lean compiles a definition by well-founded recursion. -/
def wfFixHeads : List Name :=
  [``WellFounded.fix, ``WellFounded.Nat.fix, ``WellFounded.extrinsicFix,
    ``WellFounded.extrinsicFix₂, ``WellFounded.extrinsicFix₃]

/-- The body under the leading λs (and metadata). -/
def stripLams : Lean.Expr → Lean.Expr
  | .lam _ _ b _ => stripLams b
  | .mdata _ e => stripLams e
  | e => e

/-- The kernel value of a definition by well-founded recursion, under its λs: an application of a
head of `wfFixHeads` (the relation and the functional arbitrary), or of a definition of the view
whose value is again one (the unary `PSigma` packing of a definition of several arguments). -/
inductive WFValue (view : EnvView) : Lean.Expr → Prop
  | fix {e : Lean.Expr} {c : Name} {us : List Level} :
      e.getAppFn = .const c us → c ∈ wfFixHeads → WFValue view e
  | pack {e : Lean.Expr} {c : Name} {us : List Level} {d : DefinitionVal} :
      e.getAppFn = .const c us → view.find? c = some (.defnInfo d) →
      WFValue view (stripLams d.value) → WFValue view e

/-- No metavariable node (`Expr.mvar`): every declaration Lean's kernel accepts is so. -/
def NoMVar : Lean.Expr → Prop
  | .mvar _ => False
  | .app f a => NoMVar f ∧ NoMVar a
  | .lam _ t b _ | .forallE _ t b _ => NoMVar t ∧ NoMVar b
  | .letE _ t v b _ => NoMVar t ∧ NoMVar v ∧ NoMVar b
  | .mdata _ e | .proj _ _ e => NoMVar e
  | _ => True

/-- **The grammar of card `wf`.** A definition `f` of the view compiled through a head of
`wfFixHeads` (`WFValue`), with an `_unsafe_rec` companion (the compiled body) and the equation lemma
`f.eq_def` at the same level parameters whose statement is `EqStmt` against the renamed companion,
which has no metavariable. Counterpart: Coq's `Function`/`Equations` definitions with their
unfolding lemma `f_equation`; MetaRocq has none (PCUIC has `tFix` as syntax). -/
inductive WFGrammar (view : EnvView) (f : Name) : Prop
  | mk {d u : DefinitionVal} {t : TheoremVal} :
      view.find? f = some (.defnInfo d) → WFValue view (stripLams d.value) →
      view.find? (Compiler.mkUnsafeRecName f) = some (.defnInfo u) →
      view.find? (f.str "eq_def") = some (.thmInfo t) → t.levelParams = d.levelParams →
      NoMVar (renameUnsafeRec u.value) →
      EqStmt (thmB view) (.const f (d.levelParams.map .param)) 0
        (lamCount (renameUnsafeRec u.value)) t.type (renameUnsafeRec u.value) →
      WFGrammar view f

/-- No metadata and no metavariable node: the terms on which `exprEqL` is reflexive. -/
def Plain : Lean.Expr → Prop
  | .mvar _ | .mdata _ _ => False
  | .app f a => Plain f ∧ Plain a
  | .lam _ t b _ | .forallE _ t b _ => Plain t ∧ Plain b
  | .letE _ t v b _ => Plain t ∧ Plain v ∧ Plain b
  | .proj _ _ e => Plain e
  | _ => True

theorem levelEqL_refl : ∀ u : Level, EraseProof.ProgModel.Gen.levelEqL u u = true
  | .zero => rfl
  | .succ u => by simp only [EraseProof.ProgModel.Gen.levelEqL, levelEqL_refl u]
  | .max a b | .imax a b => by
    simp only [EraseProof.ProgModel.Gen.levelEqL, levelEqL_refl a, levelEqL_refl b, Bool.and_self]
  | .param _ | .mvar _ => by simp [EraseProof.ProgModel.Gen.levelEqL]

theorem levelsEqL_refl : ∀ us : List Level, EraseProof.ProgModel.Gen.levelsEqL us us = true
  | [] => rfl
  | u :: us => by
    simp only [EraseProof.ProgModel.Gen.levelsEqL, levelEqL_refl u, levelsEqL_refl us,
      Bool.and_self]

theorem binderInfoEqL_refl (bi : BinderInfo) : EraseProof.ProgModel.Gen.binderInfoEqL bi bi = true := by
  cases bi <;> rfl

theorem literalEqL_refl (l : Literal) : EraseProof.ProgModel.Gen.literalEqL l l = true := by
  cases l <;> simp [EraseProof.ProgModel.Gen.literalEqL]

/-- **`exprEqL` is reflexive on plain terms.** -/
theorem exprEqL_refl : ∀ {e : Lean.Expr}, Plain e → exprEqL e e = true
  | .bvar _, _ => by simp [exprEqL]
  | .fvar _, _ => by simp [exprEqL]
  | .sort u, _ => by simp only [exprEqL, levelEqL_refl]
  | .const _ us, _ => by simp only [exprEqL, beq_self_eq_true, levelsEqL_refl, Bool.and_self]
  | .app f a, h => by simp only [exprEqL, exprEqL_refl h.1, exprEqL_refl h.2, Bool.and_self]
  | .lam _ t b bi, h | .forallE _ t b bi, h => by
    simp only [exprEqL, beq_self_eq_true, exprEqL_refl h.1, exprEqL_refl h.2, binderInfoEqL_refl,
      Bool.and_self]
  | .letE _ t v b _, h => by
    simp only [exprEqL, beq_self_eq_true, exprEqL_refl h.1, exprEqL_refl h.2.1,
      exprEqL_refl h.2.2, Bool.and_self]
  | .lit l, _ => by simp only [exprEqL, literalEqL_refl]
  | .proj _ _ e, h => by simp only [exprEqL, beq_self_eq_true, exprEqL_refl (e := e) h, Bool.and_self]
  | .mvar _, h | .mdata _ _, h => h.elim

/-- `normLet` removes the metadata: on a term without metavariables its result is plain. -/
theorem plain_normLet (thm : Name → Bool) : ∀ {e : Lean.Expr}, NoMVar e → Plain (normLet thm e)
  | .app f a, h => by
    unfold normLet
    split
    · exact trivial
    · exact ⟨plain_normLet thm h.1, plain_normLet thm h.2⟩
  | .const c us, _ => by
    unfold normLet
    split <;> exact trivial
  | .lam _ t b _, h | .forallE _ t b _, h => by
    unfold normLet; exact ⟨plain_normLet thm h.1, plain_normLet thm h.2⟩
  | .letE _ t v b _, h => by
    unfold normLet; exact ⟨plain_normLet thm h.1, plain_normLet thm h.2.1, plain_normLet thm h.2.2⟩
  | .mdata _ e, h => by unfold normLet; exact plain_normLet thm (e := e) h
  | .proj _ _ e, h => by unfold normLet; exact plain_normLet thm (e := e) h
  | .bvar _, _ | .fvar _, _ | .sort _, _ | .lit _, _ => by unfold normLet; exact trivial
  | .mvar _, h => h.elim

theorem plain_mkAppN_const (c : Name) (us : List Level) :
    ∀ (k : Nat), Plain (mkAppN (.const c us) (bvarsDesc k).toArray) := by
  have h : ∀ (l : List Lean.Expr) (f : Lean.Expr), Plain f → (∀ x ∈ l, Plain x) →
      Plain (mkAppN f l.toArray) := by
    intro l
    induction l with
    | nil => intro f hf _; simpa [mkAppN] using hf
    | cons x l ih =>
      intro f hf hl
      have : mkAppN f (x :: l).toArray = mkAppN (.app f x) l.toArray := by
        simp [mkAppN]; rfl
      rw [this]
      exact ih _ ⟨hf, hl x (by simp)⟩ fun y hy => hl y (by simp [hy])
  intro k
  refine h _ _ trivial fun x hx => ?_
  induction k with
  | zero => simp [bvarsDesc] at hx
  | succ k ih =>
    simp only [bvarsDesc, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact trivial
    · exact ih hx

/-- **Completeness of `eqStmtB`** on a body without metavariables. -/
theorem eqStmtB_complete (thm : Name → Bool) (f : Lean.Expr) (hf : ∀ k, Plain (mkAppN f (bvarsDesc k).toArray)) :
    ∀ {k n : Nat} {ty body : Lean.Expr}, EqStmt thm f k n ty body → NoMVar body →
      eqStmtB thm f k n ty body = true := by
  intro k n ty body h hb
  induction h with
  | @bind k n x y A A' B b bi bi' hA _ ih =>
    simp only [eqStmtB, hA, Bool.and_eq_true]
    exact ⟨exprEqL_refl (plain_normLet thm hb.1), ih hb.2⟩
  | @eq k u T rhs body hr =>
    show eqStmtB thm f k 0
      (.app (.app (.app (.const ``Eq u) T) (mkAppN f (bvarsDesc k).toArray)) rhs) body = true
    simp only [eqStmtB, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, hr]
    exact ⟨exprEqL_refl (hf k), exprEqL_refl (plain_normLet thm hb)⟩

/-- **Completeness of `eqDefB`** on the grammar. Counterpart: none (`Function` generates the
lemma, it does not check it). -/
theorem eqDefB_complete {view : EnvView} {f : Name} (h : WFGrammar view f) :
    eqDefB view f = true := by
  obtain ⟨hd, -, hu, ht, hl, hnm, hst⟩ := h
  unfold eqDefB
  rw [hd, hu, ht]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨hl, eqStmtB_complete _ _ (plain_mkAppN_const f _) hst hnm⟩

/-! ## Card `wf`: the source rule `deltaEq` -/

/-- **The premise of `deltaEq`**: `a` is the call `c vs` of a definition whose equation lemma
`eqDefB` checks against its companion `u`, and `b` is the pre-definition the eraser emits for `c`
(the companion's body after `inlineMacros`) at the same levels and arguments. -/
def EqPrem (view : EnvView) (σ : EvalEnv) (a b : Lean.Expr) : Prop :=
  ∃ (c : Name) (us : List Level) (ci : ConstantInfo) (u : DefinitionVal) (pre : Lean.Expr)
    (vs : List Lean.Expr),
    a = mkAppN (.const c us) vs.toArray ∧
    b = mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray ∧
    findDecl σ.decls c = some ci ∧ σ.recPre? ci = some pre ∧ eqDefB view c = true ∧
    view.find? (Compiler.mkUnsafeRecName c) = some (.defnInfo u) ∧
    pre = inlineMacros view macroInlineFuel (renameUnsafeRec u.value)

/-- **The source semantics with `deltaEq`**: `SrcEval` whose recursive-definition premise is the
conversion `C` or the checked equation (`EqPrem`). Counterpart: PCUIC's `eval` with `eval_fix`
(`MR P/PCUICWcbvEval.v:273`); the unfolding by a propositional equation is Coq's `f_equation`. -/
def SrcEvalEq (σ : EvalEnv) (view : EnvView) (C : Lean.Expr → Lean.Expr → Prop) : Lean.Expr → Lean.Expr → Prop :=
  SrcEval σ (fun a b => C a b ∨ EqPrem view σ a b)

/-- **The rule `deltaEq`**: a call of a definition with a checked `f.eq_def` steps to the
pre-definition at the argument values: the companion's body after `inlineMacros`, which is the
right-hand side of `f.eq_def` up to `normLet` (`eqDefB_sound`). -/
theorem SrcEvalEq.deltaEq {σ : EvalEnv} {view : EnvView} {C : Lean.Expr → Lean.Expr → Prop} {c : Name}
    {ci : ConstantInfo} {us : List Level} {pre v : Lean.Expr} {u : DefinitionVal} {as vs : List Lean.Expr}
    (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true)
    (hco : σ.casesOn? c = none) (hat : σ.isAtom c = false) (hax : σ.axiomatized ci = false)
    (hrp : σ.recPre? ci = some pre) (hpos : 0 < lamArity pre) (hlen : as.length = lamArity pre)
    (hlen' : as.length = vs.length)
    (hev : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEvalEq σ view C a w)
    (hq : eqDefB view c = true) (hu : view.find? (Compiler.mkUnsafeRecName c) = some (.defnInfo u))
    (hpre : pre = inlineMacros view macroInlineFuel (renameUnsafeRec u.value))
    (hb : SrcEvalEq σ view C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v) :
    SrcEvalEq σ view C (mkAppN (.const c us) as.toArray) v :=
  SrcEval.deltaRec hc hdef hco hat hax hrp hpos hlen hlen' hev
    (.inr ⟨c, us, ci, u, pre, vs, rfl, rfl, hc, hrp, hq, hu, hpre⟩) hb

/-- **`SrcEval` embeds in `SrcEvalEq`.** -/
theorem srcEval_le_srcEvalEq {σ : EvalEnv} {view : EnvView} {C : Lean.Expr → Lean.Expr → Prop}
    {e v : Lean.Expr} (h : SrcEval σ C e v) : SrcEvalEq σ view C e v :=
  EraseProof.Nest.srcEval_noBlocks (ρ := ⟨⟨[], [], [], []⟩, fun _ => none⟩) rfl
    (fun a b hab => by
      rw [EraseProof.Nest.sigma_noBlocks rfl, EraseProof.Nest.sigma_noBlocks rfl]
      exact .inl hab) h

/-! ## Card `wf`: the transport along `normLet` and the simulation case -/

/-- **The transport along `normLet`** (without proof marks): two terms without metadata that
agree up to binder names, binder information and the `let` flags (`normN`) have the same
translations (`trM_normN`). Counterpart: MetaRocq's α-equivalence (`eq_term` up to names,
`PCUICEquality.v`). The transport with proof marks (`normLet (thmB view)`) and metadata is open. -/
theorem normLet_transport {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {a b : Lean.Expr} (hna : NoMData a) (hnb : NoMData b) (hab : normN a = normN b)
    {t : Metalean.Expr ζ lps.length n} (ha : TrM E B lps Γ Δ a t) : TrM E B lps Γ Δ b t :=
  trM_normN ha hna hnb hab

/-- **The simulation case of `deltaEq`**: the premise on the pre-definition's application is its
typed translation at the type of the call (`TyTrans`), which is weaker than the conversion premise
of the rule `deltaRec` (`tyTrans_of_srcConv`); `erases_correct_deltaEq_decl` derives it from the
typings of the constant and of the pre-definition. The equation itself is not used by the erasure
step, only by the meaning of the source rule. Counterpart: the `eval_fix` case of MetaRocq's
`erases_correct` (`MR E/ErasureCorrectness.v:579`). -/
theorem erases_correct_deltaEq {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls) {c : Name} {ci : ConstantInfo}
    {us : List Level} {pre v : Lean.Expr} {as vs : List Lean.Expr}
    (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true)
    (hco : σ.casesOn? c = none) (hat : σ.isAtom c = false) (hax : σ.axiomatized ci = false)
    (hrp : σ.recPre? ci = some pre) (hpos : 0 < lamArity pre) (hlen : as.length = lamArity pre)
    (hlen' : as.length = vs.length)
    (hev : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ (SrcConv E B lps) a w)
    (hty : TyTrans E B lps (mkAppN (.const c us) vs.toArray)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray))
    (hb : SrcEval σ (SrcConv E B lps)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v)
    (ih : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → ErasesSim E B lps σ lenv a w)
    (ihb : ErasesSim E B lps σ lenv (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v) :
    ErasesSim E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci <;> first | exact ⟨_, rfl⟩ | cases hdef
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub hc)
  have hns : ¬ SpecialHead B (.const c us) := fun ⟨_, _, _, hfn, hb', hs⟩ => by
    cases hfn; rw [hB] at hb'; cases hb'; cases hs
  have hne : as ≠ [] := fun h => by subst h; simp at hlen; omega
  obtain ⟨⟨th, hth⟩, hargs⟩ := spine_tr hE hns as he ht
  -- every erasure of an argument evaluates to an erasure of its value
  have harg : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w →
      Erases E B lps σ .nil List.nil a a' → ErasesDeps E B σ lenv a' →
      ∃ z, Erases E B lps σ .nil List.nil w z ∧ LBEval defaultFlags lenv a' z := by
    intro i a w a' ha hw hea hda
    obtain ⟨a₀, A, ha₀, hA⟩ := hargs i a ha
    exact ih i a w ha hw ha₀ ⟨A, hA⟩ hea hda
  have hS : List.Forall₂ (SrcDefeq.Sound E B lps) as vs :=
    CasesWhred.forall₂_of_getElem? hlen' fun i a w h1 h2 => by
      intro t T he ht
      exact SrcEval.defeq henv hE hsub he ht (hev i a w h1 h2)
  rcases spine_inv hc hco hrp as her with ⟨hd, as'', rfl, hnb, hhd, hall⟩ |
    ⟨k, as'', hk, rfl, hpe, hall⟩
  · obtain ⟨hdh, hdas⟩ := ErasesDeps.mkApps_iff.1 hdeps
    -- the typed translation of the pre-definition's application
    obtain ⟨t₂, ht₂, hd₂⟩ := SrcDefeq.apps_sound hE hS hns (fun he ht => ⟨_, he, ht⟩) he ht
    obtain ⟨t₃, ht₃, hd₃⟩ := hty ht₂ hd₂.right
    have hlen'' : as.length = as''.length := hall.length_eq
    have harg' : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w → as''[i]? = some a' →
        ∃ z, Erases E B lps σ .nil List.nil w z ∧ LBEval defaultFlags lenv a' z :=
      fun i a w a' ha hw ha' => harg i a w a' ha hw (forall₂_getElem? hall i a a' ha ha')
        (hdas a' (List.mem_of_getElem? ha'))
    rcases head_inv hc hco hrp hhd with ⟨rfl, -⟩ | rfl | ⟨x, b, t₁, rfl, hca, hp, ht₁, hbody, hcl, hfv⟩
    · exact absurd rfl hnb
    · -- the λ□ constant: its declaration is the fixpoint, at the definition's level parameters
      generalize hk : toKername c = kn at hdh
      cases hdh with
      | @const c' ci' cb hfd₂ hl hdecl hbody =>
      cases hinj c c' (by rw [hc]; rfl) (by rw [hfd₂]; rfl) hk
      rw [hc] at hfd₂
      cases hfd₂
      simp only [ErasesDecl, ConstantInfo.value?] at hdecl
      rcases hdecl with ⟨hax', -⟩ | ⟨-, hrp', -⟩ |
        ⟨-, pre', x, b₀, t₀, hrp', hcb, hca, hp, ht₀, hb₀, hcl, hfv⟩
      · rw [hax] at hax'; cases hax'
      · rw [hrp] at hrp'; cases hrp'
      rw [hrp] at hrp'; cases hrp'
      obtain ⟨ls, rfl, hls⟩ := SrcDefeq.trM_const_inv' hB hth
      obtain ⟨p, hpT⟩ := hp
      have hnd : d.levelParams.Nodup :=
        henv.levelParams_nodup (findDecl_eq_some (SrcDefeq.findDecl_sub hsub hc)).1
      have hlu : us.length = d.levelParams.length :=
        RelLevels.TrM.lvlOK henv hE hsub hth _ hc (.inr (.inl ⟨_, rfl⟩))
      have hname : (ConstantInfo.defnInfo d).name = c := (findDecl_eq_some hc).2
      rw [hname] at hca ht₀ hcb
      obtain ⟨t₀', rfl⟩ : ∃ t₀' : Metalean.Expr ζ d.levelParams.length 0, t₀' = t₀ := ⟨t₀, rfl⟩
      have ht₁ : TrM E B lps .nil List.nil (.const c us) (t₀'{ls}) := by
        have := TrM.instL hls ht₀
        simpa [MLCtx.instL, Pure.instLevels, ConstantInfo.levelParams, ConstantInfo.toConstantVal,
          map_param_instLevel hnd hlu] using this
      have hb₁ := RelLevels.Erases.instL_gen henv hE hsub hls hb₀
        (RelLevels.TrM.lvlOK henv hE hsub hpT)
      have hb₁' : Erases E B lps σ .nil (List.cons (some x, .vfix (t₀'{ls})) List.nil)
          (Pure.instLevels d.levelParams us pre) b₀ := hb₁
      exact unfold_sim henv hE hsub hc hco hat hax hrp hpos hca ⟨p, hpT⟩ ht₁ hb₁'
        hcl hfv (.delta hl hcb (.atom rfl)) (hbody _ hcb) hne hlen' hlen'' harg' hdas ht₃
        hd₃ ihb
    · exact unfold_sim henv hE hsub hc hco hat hax hrp hpos hca hp ht₁ hbody hcl hfv (.atom rfl)
        hdh hne hlen' hlen'' harg' hdas ht₃ hd₃ ihb
  · -- `□` after an erasable prefix: the spine is erasable, and so is its value
    have hwhole : ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray) := by
      have h := erasable_spine hE (f := mkAppN (.const c us) (as.take k).toArray)
        (fun l => by rw [mkAppN_mkAppN]; exact spine_not_special hns _) hpe (as.drop k)
        (t := t) (T := T) (by rw [mkAppN_mkAppN, List.take_append_drop]; exact he) ht
      rwa [mkAppN_mkAppN, List.take_append_drop] at h
    have hdas := (ErasesDeps.mkApps_iff.1 hdeps).2
    -- the pre-definition's application is erasable at the spine's type, and so is its value
    have hval : ErasableS E B lps .nil List.nil v := by
      obtain ⟨t₀, he₀, T₀, ht₀, hT₀⟩ := hwhole
      obtain ⟨t₂, ht₂, hd₂⟩ := SrcDefeq.apps_sound hE hS hns (fun he ht => ⟨_, he, ht⟩) he₀ ht₀
      obtain ⟨t₃, ht₃, hd₃⟩ := hty ht₂ hd₂.right
      exact ErasableS.eval henv hE hsub ht₃ hd₃ hb ⟨t₃, ht₃, T₀, hd₃, hT₀⟩
    refine ⟨.box, .box hval, eval_box_spine _ ?_⟩
    intro a' ha'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha'
    have hj' : j < (as.drop k).length := by rw [hall.length_eq]; exact hj
    have ha : as[k + j]? = some (as.drop k)[j] := by
      rw [← List.getElem?_drop]; exact List.getElem?_eq_getElem hj'
    have hkj : k + j < vs.length := by simp at hj'; omega
    have hw : vs[k + j]? = some vs[k + j] := List.getElem?_eq_getElem hkj
    obtain ⟨z, -, hz⟩ := harg (k + j) _ _ _ ha hw
      (forall₂_getElem? hall j _ _ (List.getElem?_eq_getElem hj') (List.getElem?_eq_getElem hj))
      (hdas _ ha')
    exact ⟨z, hz⟩

/-- The conversion premise of the rule `deltaRec` gives the typed transport that
`erases_correct_deltaEq` asks for. -/
theorem tyTrans_of_srcConv {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {lps : List Name} {a b : Lean.Expr} (h : SrcConv E B lps a b) : TyTrans E B lps a b :=
  fun ha ht => let ⟨t', hb, hd⟩ := h ha ht; ⟨t', hb, hd.right⟩

/-- **The simulation case of `deltaEq` with its premise at the declaration's levels**: the typed
transport of the call is discharged by `tyTrans_apps` and `tyTrans_const_pre` from typed
translations of the constant and of the pre-definition at one type, at the definition's own
level parameters (`hdecl`; `PreDefsOK` types the pre-definition at a translation of the
definition's type). -/
theorem erases_correct_deltaEq_decl {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls) {c : Name} {d : DefinitionVal}
    {us : List Level} {pre v : Lean.Expr} {as vs : List Lean.Expr}
    (hc : findDecl σ.decls c = some (.defnInfo d))
    (hco : σ.casesOn? c = none) (hat : σ.isAtom c = false)
    (hax : σ.axiomatized (.defnInfo d) = false)
    (hrp : σ.recPre? (.defnInfo d) = some pre) (hpos : 0 < lamArity pre)
    (hlen : as.length = lamArity pre) (hlen' : as.length = vs.length)
    (hev : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ (SrcConv E B lps) a w)
    (hdecl : ∃ (t₀ T₀ p : Metalean.Expr ζ d.levelParams.length 0),
      TrM E B d.levelParams .nil List.nil (.const c (d.levelParams.map .param)) t₀ ∧
      E[.nil] ⊢ t₀ : T₀ ∧ TrM E B d.levelParams .nil List.nil pre p ∧ E[.nil] ⊢ p : T₀)
    (hb : SrcEval σ (SrcConv E B lps)
      (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) v)
    (ih : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → ErasesSim E B lps σ lenv a w)
    (ihb : ErasesSim E B lps σ lenv
      (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) v) :
    ErasesSim E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  have hns : ¬ SpecialHead B (.const c us) := fun ⟨_, _, b, hfn, hb', hs⟩ => by
    cases hfn; exact SrcDefeq.defn_not_special henv hsub hc hb' hs
  have hty : TyTrans E B lps (mkAppN (.const c us) vs.toArray)
      (mkAppN (Pure.instLevels d.levelParams us pre) vs.toArray) :=
    tyTrans_apps hE (SimRecPre.spine_not_special hns) (tyTrans_const_pre henv hE hsub hc hdecl) vs
  intro t tb h1 h2 h3 h4
  exact erases_correct_deltaEq (ci := .defnInfo d) henv hE hsub hinj hc rfl hco hat hax hrp hpos
    hlen hlen' hev hty hb ih ihb h1 h2 h3 h4

/-! ## Card `wf`: a witness of the grammar -/

namespace Toy

open Middle.Feat.Rec.WFCheck.Toy (fU fT)

/-- `f x := WellFounded.fix … x` (the relation and the functional left out), with `Toy`'s companion
and equation. -/
def fW : DefinitionVal :=
  { name := `f, levelParams := List.nil, type := .forallE `x (.const ``Nat List.nil) (.const ``Nat List.nil) .default,
    value := .lam `x (.const ``Nat List.nil) (.app (.const ``WellFounded.fix List.nil) (.bvar 0)) .default,
    hints := .opaque, safety := .safe, all := [`f] }

def viewW : EnvView where
  find? n := if n == `f then some (.defnInfo fW)
    else if n == Compiler.mkUnsafeRecName `f then some (.defnInfo fU)
    else if n == `f.eq_def then some (.thmInfo fT) else none
  isExtern _ := false
  inlineAttr? _ := none
  implementedBy? _ := none

theorem eqDefB_W : eqDefB viewW `f = true := by decide

/-- **`WFGrammar` is satisfiable.** -/
theorem wfGrammar_W : WFGrammar viewW `f := by
  obtain ⟨d, u, t, hd, hu, ht, hl, hst⟩ := eqDefB_sound eqDefB_W
  have hd' : d = fW := by
    have : viewW.find? `f = some (.defnInfo fW) := rfl
    rw [this] at hd; cases hd; rfl
  subst hd'
  refine .mk hd (.fix (c := ``WellFounded.fix) (us := List.nil) (by rfl) (by decide)) hu ht hl ?_ hst
  have hu' : u = fU := by
    have : viewW.find? (Compiler.mkUnsafeRecName `f) = some (.defnInfo fU) := rfl
    rw [this] at hu; cases hu; rfl
  subst hu'
  exact ⟨trivial, trivial, trivial⟩

end Toy

/-! ## Card `wf`: theorems of the closure by their statements -/

/-- **A theorem loaded by its statement**: the environment extended by an axiom of the translated
statement, a proposition, is well formed; Lean's kernel checked the proof. Counterpart: none in
MetaRocq (`wf_ext` keeps the body of every declaration). -/
theorem envBuild_thm_by_statement {P : List ConstantInfo} (g : GEnv P) {v : TheoremVal}
    {t : Metalean.Expr g.ζ v.levelParams.length 0}
    (_ht : TrM g.E g.B v.levelParams .nil List.nil v.type t) (hp : g.E[.nil] ⊢ t : .prop) :
    EnvWF (g.E.snoc (.«axiom» t)) :=
  .snoc g.hwf (.«axiom» ⟨_, hp⟩)

section ThmStep
open EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF EraseProof.ProgModel.QEnv
  EraseProof.ProgModel

/-- The builder's step for a theorem of the closure loaded by its statement: the statement is
translated and checked to be a proposition (as `stepDecl`'s theorem case), the proof is neither
translated nor typed. -/
def thmStmtStep (k tk : Nat) {P : List ConstantInfo} (g : GEnv P) (v : TheoremVal) :
    Except String (Σ' t : Metalean.Expr g.ζ v.levelParams.length 0,
      PLift (TrM g.E g.B v.levelParams .nil List.nil v.type t ∧ g.E[.nil] ⊢ t : .prop)) := do
  let ⟨t, ht⟩ ← orErr s!"theorem {v.name}: statement not translated"
    (trAny g.E g.B g.hwf k tk v.levelParams v.type)
  let ⟨hp⟩ ← chk s!"theorem {v.name}: statement not a proposition"
    ((EraseProof.ProgModel.SlowW.recSel k).checkAgainst g.hwf ctxWF_nil t .prop ⟨_, .sortDF⟩)
  pure ⟨t, ⟨ht, hp⟩⟩

/-- **The step keeps the environment well formed**: its result, added as an axiom of the
translated statement, extends `g.E` to a well-formed environment. -/
theorem thmStmtStep_wf {k tk : Nat} {P : List ConstantInfo} {g : GEnv P} {v : TheoremVal}
    {r : Σ' t : Metalean.Expr g.ζ v.levelParams.length 0,
      PLift (TrM g.E g.B v.levelParams .nil List.nil v.type t ∧ g.E[.nil] ⊢ t : .prop)}
    (_h : thmStmtStep k tk g v = .ok r) :
    EnvWF (g.E.snoc (.«axiom» r.1)) ∧ TrM g.E g.B v.levelParams .nil List.nil v.type r.1 :=
  ⟨envBuild_thm_by_statement g r.2.down.1 r.2.down.2, r.2.down.1⟩

end ThmStep

/-! ## Card `mutual` -/

open Middle.AllProg

/-- **`ErasedAdequacyE` with the block-aware hypotheses**: the program relation on `normP p.P`,
`PreDefsOKM`, and the source evaluation over the normalised declarations. -/
def ErasedAdequacyEM.{u} (frag : AdeqProg → Prop) : Prop :=
  ∀ p : AdeqProg, frag p →
    ProgEnv (normP p.P) p.ζ p.E p.B → Metalean.EnvWF p.E → ViewAgrees p.view p.P →
    PreDefsOKM p.E p.B p.view p.cfg p.P → TrM p.E p.B List.nil .nil List.nil p.e p.t →
    p.B ``Nat = some (.ind p.ηN 0) →
    p.E[.nil] ⊢ p.t : LM.Init.natTyM p.ηN →
    ∀ (lenv : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
      eraseEntry p.view p.cfg p.e = pure (.untyped lenv (some tb), inl) →
      ∀ (v : Lean.Expr) (n : Nat),
        SrcEval (evalEnvOf p.view p.cfg (normP p.P)) (SrcConv p.E p.B List.nil) p.e v →
        NaturalModel.AdeqUni.Eval.IsNatVal v n →
        LBEval defaultFlags lenv tb (LM.Init.numL natIndP' n) ∧ ReadsAs.{u} p n

/-- The normalisation of the source over the normalised declarations (MetaRocq's `Heval`). -/
def SrcNormNatM (frag : AdeqProg → Prop) : Prop :=
  ∀ p : AdeqProg, frag p → AdeqHypM p →
    ∃ (v : Lean.Expr) (n : Nat),
      SrcEval (evalEnvOf p.view p.cfg (normP p.P)) (SrcConv p.E p.B List.nil) p.e v ∧
        NaturalModel.AdeqUni.Eval.IsNatVal v n

/-- **`ErasedAdequacyM` from the adequacy in MetaRocq's form** on the same fragment, with the
normalisation of the source. Counterpart: MetaRocq's `erases_correct` with its hypothesis `Heval`. -/
theorem erasedAdequacyM_of_E.{u} {frag : AdeqProg → Prop} (hA : ErasedAdequacyEM.{u} frag)
    (hN : SrcNormNatM frag) : ErasedAdequacyM.{u} frag := by
  intro p hp henv hwf hview hpre he hB hty lenv tb inl hrun
  obtain ⟨v, n, hev, hv⟩ := hN p hp ⟨henv, hwf, hview, hpre, he, hB, hty⟩
  exact ⟨n, hA p hp henv hwf hview hpre he hB hty lenv tb inl hrun v n hev hv⟩

/-- On single blocks `PreDefsOKM` is `PreDefsOK`: a pre-definition belongs to a definition, whose
block is itself. -/
theorem preDefsOK_of_M {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {P : List ConstantInfo} (hs : singleBlocksB P = true)
    (h : PreDefsOKM E B view cfg P) : PreDefsOK E B view cfg P := by
  intro P₁ ci P₀ pre hP hp
  obtain ⟨hc, ha, rest⟩ := h P₁ ci P₀ pre hP hp
  refine ⟨NonRec.ConstsIn_mono (fun c hc' => ?_) hc, ha, rest⟩
  rcases hc' with h | h | h
  · exact .inl h
  · obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
      cases ci <;> first | exact ⟨_, rfl⟩ | simp [preDef?] at hp
    have hci : ConstantInfo.defnInfo d ∈ P := by rw [hP]; simp
    have h1 := List.all_eq_true.1 hs _ hci
    simp only [singleBlockB, beq_iff_eq] at h1
    simp only [ConstantInfo.all, h1, List.mem_singleton] at h
    exact .inl h
  · exact .inr h

/-- **`ErasedAdequacyE` gives `ErasedAdequacyEM`** on the programs whose definitions are alone in
their blocks (`normP` is then the identity). -/
theorem erasedAdequacyEM_of_E.{u} {frag : AdeqProg → Prop} (hA : ErasedAdequacyE.{u} frag) :
    ErasedAdequacyEM.{u} (fun p => frag p ∧ singleBlocksB p.P = true) := by
  intro p ⟨hp, hs⟩ henv hwf hview hpre he hB hty lenv tb inl hrun v n hev hv
  rw [normP_of_single hs] at henv hev
  exact hA p hp henv hwf hview (preDefsOK_of_M hs hpre) he hB hty lenv tb inl hrun v n hev hv

/-- **`ErasedAdequacyEM` on `FragE`** (single blocks), from `erasedAdequacyE_fragE`. -/
theorem erasedAdequacyM_fragE.{u} :
    ErasedAdequacyEM.{u} (fun p => FragE p ∧ singleBlocksB p.P = true) :=
  erasedAdequacyEM_of_E erasedAdequacyE_fragE

end Middle.Feat.WF
