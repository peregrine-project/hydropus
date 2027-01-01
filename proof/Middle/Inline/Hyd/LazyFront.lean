import Middle.Inline.Hyd.LazyConv
import Middle.Inline.Hyd.LazyEnv
import Middle.Inline.Hyd.Text
import Middle.Typed.End
import EraseProof.Bridge.Order

/-!
# The step keeps the premises of the main theorem and the value

`p` is a user's front program. The step changes the values of definitions (`F`) and the main term, before the front.

* `front_step`: if each new value, and the new main term, is convertible to the old one, the new program satisfies `FrontHyp`, the premise of
  the main theorem, in an environment that agrees with the user's up to definitionally equal values; its main term is convertible to the
  user's.
* `valsConv_lazy`, `conv_lazy`: the premise on the values and the main term holds for the unfolding of `@[macro_inline]` functions, for every program, where
  the bodies of the table are convertible to their constants (`TableOK`).
* `value_step`: if the user's program evaluates to `n`, the new program evaluates to no other number.
* `lazy_text`: the text of `Route.frontText` for the new program is correct for the value of the user's program.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof
open Metalean (Sigs Env EnvWF Defeq CtxWF)
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open EraseProof.Machine EraseProof.MachineEnv
open Middle.ComposeK.Iface13

namespace Middle.Inline.Hyd.LazyArgs

/-- The new program: the values `F`, the view `view'` and the main term `e'`, over the same names. -/
def stepProg (p : FrontProg) (F : DefinitionVal → Lean.Expr) (view' : EnvView) (e' : Lean.Expr) (E' : Env p.ζ)
    (t' : Metalean.Expr p.ζ p.lps.length 0) : FrontProg :=
  ⟨p.P.map (setVal F), p.ζ, E', p.B, view', p.cfg, p.lps, e', t'⟩

/-- `x'` is convertible to `x`: each typed translation of `x` has a translation of `x'` that is equal to it by definition. -/
def Conv {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (lps : List Name) (x x' : Lean.Expr) : Prop :=
  ∀ t T, TrM E B lps .nil List.nil x t → Defeq E .nil t t T → ∃ t', TrM E B lps .nil List.nil x' t' ∧ Defeq E .nil t' t T

/-- The compiled pre-definition does not read the value of the definition. -/
theorem preDef?_setVal (view : EnvView) (cfg : ErasureConfig) (F : DefinitionVal → Lean.Expr) (ci : ConstantInfo) :
    preDef? view cfg (setVal F ci) = preDef? view cfg ci := by
  cases ci <;> rfl

theorem setVal_levelParams (F : DefinitionVal → Lean.Expr) (ci : ConstantInfo) : (setVal F ci).levelParams = ci.levelParams := by
  cases ci <;> rfl

theorem setVal_type (F : DefinitionVal → Lean.Expr) (ci : ConstantInfo) : (setVal F ci).type = ci.type := by
  cases ci <;> rfl

theorem setVal_all (F : DefinitionVal → Lean.Expr) (ci : ConstantInfo) : (setVal F ci).all = ci.all := by
  cases ci <;> rfl

/-- An evident proposition does not depend on the values. -/
theorem evidentProp_setVal (F : DefinitionVal → Lean.Expr) (P : List ConstantInfo) (x : Lean.Expr) :
    EvidentProp (P.map (setVal F)) x = EvidentProp P x := by
  induction x with
  | forallE _ _ b _ _ ihb => simp only [EvidentProp]; exact ihb
  | mdata _ e ih => simp only [EvidentProp]; exact ih
  | _ =>
    simp only [EvidentProp]
    generalize Lean.Expr.getAppFn _ = g
    cases g <;> try rfl
    dsimp only
    rw [findDecl_setVal]
    rename_i h _
    cases findDecl P h with
    | none => rfl
    | some ci => cases ci <;> rfl

/-- The recognized `casesOn` functions are the same in the program with the values `F`. -/
abbrev CasesKept (F : DefinitionVal → Lean.Expr) (view : EnvView) (cfg : ErasureConfig) (P : List ConstantInfo) : Prop :=
  ∀ c, (evalEnvOf view cfg (P.map (setVal F))).casesOn? c = (evalEnvOf view cfg P).casesOn? c

/-- The atoms do not depend on the values. -/
theorem isAtom_setVal {F : DefinitionVal → Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {P : List ConstantInfo}
    (hc : CasesKept F view cfg P) (c : Name) :
    (evalEnvOf view cfg (P.map (setVal F))).isAtom c = (evalEnvOf view cfg P).isAtom c := by
  have hd : findDecl (evalEnvOf view cfg (P.map (setVal F))).decls c = (findDecl (evalEnvOf view cfg P).decls c).map (setVal F) :=
    findDecl_setVal F P c
  have hu : ((evalEnvOf view cfg (P.map (setVal F))).unfold? c).isNone = ((evalEnvOf view cfg P).unfold? c).isNone := by
    unfold EvalEnv.unfold?
    rw [hd, hc c]
    cases findDecl (evalEnvOf view cfg P).decls c with
    | none => rfl
    | some ci =>
      cases ci with
      | defnInfo v =>
        dsimp only [Option.map_some, setVal]
        split <;> split
        · rfl
        · rename_i h1 h2; exact absurd h1 h2
        · rename_i h1 h2; exact absurd h2 h1
        · rfl
      | _ => rfl
  have hE : ∀ x, EvidentProp (evalEnvOf view cfg (P.map (setVal F))).decls x = EvidentProp (evalEnvOf view cfg P).decls x :=
    evidentProp_setVal F P
  unfold EvalEnv.isAtom
  simp only [hu, hc c, hd, hE]
  cases findDecl (evalEnvOf view cfg P).decls c with
  | none => rfl
  | some ci => cases ci <;> rfl

/-- **The conditions on the compiled pre-definitions hold in the new environment**, for blocks of several functions too. For these the step has to
keep the recognized `casesOn` functions. -/
theorem preDefsB_setVal {ζ : Sigs} {E E' : Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig} {P : List ConstantInfo}
    (F : DefinitionVal → Lean.Expr) (hR : EnvRepl E E') (hc : SingleBlocks P ∨ CasesKept F view cfg P) (h : PreDefsB E B view cfg P) :
    PreDefsB E' B view cfg (P.map (setVal F)) := by
  have hdef : ∀ d', ConstantInfo.defnInfo d' ∈ P.map (setVal F) →
      ∃ d, ConstantInfo.defnInfo d ∈ P ∧ d' = { d with value := F d } := by
    intro d' hd'
    obtain ⟨ci, hci, he⟩ := List.mem_map.1 hd'
    cases ci with
    | defnInfo d => exact ⟨d, hci, by simpa [setVal] using he.symm⟩
    | _ => simp [setVal] at he
  refine ⟨fun d' hd' => ?_, fun d' hd' => ?_, fun ci' hci' pre hp => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := hdef d' hd'
    exact h.single d hd
  · obtain ⟨d, hd, rfl⟩ := hdef d' hd'
    rcases hc with hs | hc
    · exact .inl (by show d.all.length = 1; rw [hs d hd]; rfl)
    · refine (h.cases d hd).imp id fun h => ?_
      show (evalEnvOf view cfg (P.map (setVal F))).casesOn? d.name = none ∧ (evalEnvOf view cfg (P.map (setVal F))).isAtom d.name = false
      rw [hc, isAtom_setVal hc]
      exact h
  · obtain ⟨ci, hci, rfl⟩ := List.mem_map.1 hci'
    rw [preDef?_setVal] at hp
    obtain ⟨hn, hnd, P₁, P₀, hP, hm, hin, hat, p, T, ht, hT, hty⟩ := h.pre ci hci pre hp
    rw [setVal_name, setVal_all, setVal_levelParams, setVal_type]
    refine ⟨hn, hnd, P₁.map (setVal F), P₀.map (setVal F), by rw [hP, List.map_append], fun g hg => ?_, ?_, hat, p, T,
      trM_envRepl hR ht, trM_envRepl hR hT, defeq_envRepl hR hty⟩
    · obtain ⟨d, hd, h1, h2, h3⟩ := hm g hg
      exact ⟨{ d with value := F d }, by rw [findDecl_setVal, hd]; rfl, h1, h2, h3⟩
    · refine NonRec.ConstsIn_mono (fun c hc => hc.imp id fun hc => ?_) hin
      rw [findDecl_setVal, Option.isSome_map]; exact hc

/-- **A step with convertible values keeps the premise `FrontHyp` of the main theorem.** `view'` is the view of the new program: it has the
new declarations, and its compiled pre-definitions satisfy their conditions over the user's environment. If a definition is in a block of several
functions, the step has to keep the recognized `casesOn` functions (`hc`). -/
theorem front_step {p : FrontProg} (hF : FrontHyp p) (F : DefinitionVal → Lean.Expr) (hV : ValsConv F p.P) {view' : EnvView}
    (hview : ViewAgrees view' (p.P.map (setVal F))) (hpre : PreDefsB p.E p.B view' p.cfg p.P)
    (hc : SingleBlocks p.P ∨ CasesKept F view' p.cfg p.P) {e' : Lean.Expr} (he : Conv p.E p.B p.lps p.e e') :
    ∃ (E' : Env p.ζ) (t' : Metalean.Expr p.ζ p.lps.length 0), FrontHyp (stepProg p F view' e' E' t') ∧ EnvRepl p.E E' ∧
      EnvRepl E' p.E ∧ ∀ T, Defeq p.E .nil p.t p.t T → Defeq E' .nil t' p.t T := by
  obtain ⟨E', hP', hE', hR, hL⟩ := progEnv_setVal F hF.henv hF.hwf hV
  obtain ⟨T, hT⟩ := hF.hty
  obtain ⟨t', ht', hq⟩ := he p.t T hF.he hT
  refine ⟨E', t', ⟨hP', hE', hview, preDefsB_setVal F hR hc hpre, trM_envRepl hR ht', T, defeq_envRepl hR hq.left⟩, hR, hL, fun T' hT' => ?_⟩
  exact defeq_envRepl hR (Metalean.Defeq.retype hF.hwf .nil hq.symm hT').symm

/-- **Unfolding the functions of a table is a step with convertible values**, for every program: `F v` is the old value or its unfolding,
and the bodies of the table are convertible to their constants over the declarations before each definition that is unfolded. -/
theorem valsConv_lazy {P : List ConstantInfo} (tab : Table) {F : DefinitionVal → Lean.Expr}
    (hF : ∀ P₁ v P₀, P = P₁ ++ .defnInfo v :: P₀ → F v = v.value ∨ F v = lazyArgs tab v.value ∧
      ∀ (ζ₀ : Sigs) (E₀ : Env ζ₀) (B₀ : Binds ζ₀), ProgEnv P₀ ζ₀ E₀ B₀ → EnvWF E₀ → TableOK E₀ B₀ (tableView tab)) :
    ValsConv F P := by
  intro P₁ v P₀ hs ζ₀ E₀ B₀ hP₀ hE₀ e T he ht
  rcases hF P₁ v P₀ hs with h | ⟨h, hT⟩
  · rw [h]; exact ⟨e, he, ht⟩
  · rw [h]
    exact trM_inlineMacros hE₀ hP₀.metaOrderOK (hT ζ₀ E₀ B₀ hP₀ hE₀) _ .nil he ht

theorem conv_lazy {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (hP : ProgEnv P ζ E B) (hE : EnvWF E) (tab : Table)
    (hT : TableOK E B (tableView tab)) (lps : List Name) (x : Lean.Expr) : Conv E B lps x (lazyArgs tab x) :=
  fun _ _ hx ht => trM_inlineMacros hE hP.metaOrderOK hT _ .nil hx ht

/-! ## The value -/

/-- What the main theorem's premises say about evaluation: the conditions on the operations and on `Bool`, which the driver checks. -/
structure Checked (p : FrontProg) : Prop where
  src : MachineSrc p.E p.B p.lps p.σ
  bool : Iface2.boolIndB p.σ.decls Middle.Typed.lenvS = true

/-- A program that evaluates to `n` has a main term that is equal to the numeral by definition. -/
theorem defeq_of_eval {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) {ηN : Metalean.Head p.ζ (.inductive natSig)}
    (hN : p.B ``Nat = some (.ind ηN 0)) {n : Nat} (hn : LeanMN.Eval p n) {T : Metalean.Expr p.ζ p.lps.length 0}
    (hT : Defeq p.E .nil p.t p.t T) : Defeq p.E .nil p.t (natLitM ηN n) T := by
  obtain ⟨v, hv, rfl⟩ := hn
  exact Middle.Typed.defeq_of_evalN (Middle.Typed.subjRed_of_src hM.src hM.bool hF.henv hF.hwf
    fun _ h => CasesWhred.findDecl_of_nodup hF.henv.fresh h) hN hF.he hT hv

/-- **The value is the user's**: where a step with convertible values gives the program `q`, and the user's program evaluates to `n`,
`q` evaluates to no other number. -/
theorem value_step {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) {F : DefinitionVal → Lean.Expr} {view' : EnvView} {e' : Lean.Expr}
    {E' : Env p.ζ} {t' : Metalean.Expr p.ζ p.lps.length 0} (hF' : FrontHyp (stepProg p F view' e' E' t'))
    (hM' : Checked (stepProg p F view' e' E' t')) (hR : EnvRepl p.E E')
    (hq : ∀ T, Defeq p.E .nil p.t p.t T → Defeq E' .nil t' p.t T) {n m : Nat} (hn : LeanMN.Eval p n)
    (hm : LeanMN.Eval (stepProg p F view' e' E' t') m) : m = n := by
  obtain ⟨ηN, _, _, hN, -, -⟩ := id hM.src.natBinds
  obtain ⟨T, hT⟩ := hF.hty
  have h₁ : Defeq E' .nil p.t (natLitM ηN n) T := defeq_envRepl hR (defeq_of_eval hF hM hN hn hT)
  have h₂ : Defeq E' .nil t' p.t T := hq T hT
  have h₃ : Defeq E' .nil t' (natLitM ηN m) T := defeq_of_eval hF' hM' hN hm h₂.left
  exact Middle.Typed.natLitM_inj hF'.hwf (Iface8.natLev_of_src hM'.src (lps' := p.lps) ηN hN) (h₃.symm.trans (h₂.trans h₁))

/-! ## The conditions on the operations -/

/-- What the step must keep of the declarations: which constants are `casesOn` functions, and the declarations that the comparisons with a
result in `Decidable` ask for. Both are read from the declarations, by evaluation. -/
structure DeclsKept (σ σ' : EvalEnv) : Prop where
  cases : ∀ c, σ'.casesOn? c = σ.casesOn? c
  dec : ∀ o, EraseProof.Machine.decDeclB σ' o = true → EraseProof.Machine.decDeclB σ o = true

theorem typeEq_envRepl {ζ : Sigs} {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {a b : Metalean.Expr ζ ℓ n} (h : Metalean.TypeEq E₁ Γ a b) : Metalean.TypeEq E₂ Γ a b := by
  induction h with
  | single h => obtain ⟨u, h⟩ := h; exact .single ⟨u, defeq_envRepl hR h⟩
  | tail _ h ih => obtain ⟨u, h⟩ := h; exact ih.tail ⟨u, defeq_envRepl hR h⟩

theorem erasableS_envRepl {ζ : Sigs} {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} (h : ErasableS E₁ B lps Γ Δ e) :
    ErasableS E₂ B lps Γ Δ e := by
  obtain ⟨t, ht, T, hT, h⟩ := h
  refine ⟨t, trM_envRepl hR ht, T, defeq_envRepl hR hT, h.imp ?_ (defeq_envRepl hR)⟩
  rintro ⟨k, Θ, u, hk⟩
  exact ⟨k, Θ, u, typeEq_envRepl hR hk⟩

theorem propInductive_envRepl {ζ : Sigs} {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {B : Binds ζ} {T : Name} (h : PropInductive E₁ B T) :
    PropInductive E₂ B T := by
  obtain ⟨ι, η, s, hB, hl⟩ := h
  exact ⟨ι, η, s, hB, by rw [← hR.block]; exact hl⟩

/-- A property of the shape of subject reduction holds in an environment that agrees in both directions. -/
theorem srcConv_envRepl {ζ : Sigs} {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) (hL : EnvRepl E₂ E₁) {B : Binds ζ} {lps : List Name}
    {v : Lean.Expr} {t T : Metalean.Expr ζ lps.length 0}
    (h : Defeq E₁ .nil t t T → ∃ t', TrM E₁ B lps .nil List.nil v t' ∧ Defeq E₁ .nil t t' T) (ht : Defeq E₂ .nil t t T) :
    ∃ t', TrM E₂ B lps .nil List.nil v t' ∧ Defeq E₂ .nil t t' T :=
  let ⟨t', hv, hd⟩ := h (defeq_envRepl hL ht)
  ⟨t', trM_envRepl hR hv, defeq_envRepl hR hd⟩

theorem ctor_of_setVal {F : DefinitionVal → Lean.Expr} {P : List ConstantInfo} {c : Name} {cv : ConstructorVal}
    (h : findDecl P c = some (.ctorInfo cv)) : findDecl (P.map (setVal F)) c = some (.ctorInfo cv) := by
  rw [findDecl_setVal, h]; rfl

/-- **The conditions on the operations hold for the new program**, where the step keeps the declarations they name. -/
theorem machineSrc_step {ζ : Sigs} {E E' : Env ζ} {B : Binds ζ} {lps : List Name} {P : List ConstantInfo} {view view' : EnvView}
    {cfg : ErasureConfig} {F : DefinitionVal → Lean.Expr} (hR : EnvRepl E E') (hL : EnvRepl E' E) (hx : view'.isExtern = view.isExtern)
    (hK : DeclsKept (evalEnvOf view cfg P) (evalEnvOf view' cfg (P.map (setVal F)))) (h : MachineSrc E B lps (evalEnvOf view cfg P)) :
    MachineSrc E' B lps (evalEnvOf view' cfg (P.map (setVal F))) where
  table c op hc := by
    obtain ⟨har, hz, hs, hax⟩ := h.table c op hc
    refine ⟨?_, hz, hs, fun ci hci => ?_⟩
    · have hcs := hK.cases c
      simp only [specialArity, evalEnvOf] at har ⊢ hcs
      rw [findDecl_setVal, hcs]
      revert har
      cases findDecl P c with
      | none => exact id
      | some ci => cases ci <;> exact id
    · change findDecl (P.map (setVal F)) c = some ci at hci
      rw [findDecl_setVal, Option.map_eq_some_iff] at hci
      obtain ⟨ci₀, h₀, rfl⟩ := hci
      have := hax ci₀ h₀
      simp only [evalEnvOf, axiomatized, setVal_name, hx] at this ⊢
      cases ci₀ <;> exact this
  natNE e he hr := h.natNE e he (erasableS_envRepl hL hr)
  spineNE c us as op hc hl hr := h.spineNE c us as op hc hl (erasableS_envRepl hL hr)
  tableNS := h.tableNS
  natDecl := by
    obtain ⟨⟨c₀, h₀, r₀⟩, ⟨c₁, h₁, r₁⟩⟩ := h.natDecl
    exact ⟨⟨c₀, ctor_of_setVal h₀, r₀⟩, ⟨c₁, ctor_of_setVal h₁, r₁⟩⟩
  tableKn := h.tableKn
  tableLvl c op ci hc hci := by
    change findDecl (P.map (setVal F)) c = some ci at hci
    rw [findDecl_setVal, Option.map_eq_some_iff] at hci
    obtain ⟨ci₀, h₀, rfl⟩ := hci
    rw [setVal_levelParams]; exact h.tableLvl c op ci₀ hc h₀
  natRecKn c ci hci hk := by
    change findDecl (P.map (setVal F)) c = some ci at hci
    rw [findDecl_setVal, Option.map_eq_some_iff] at hci
    obtain ⟨ci₀, h₀, rfl⟩ := hci
    obtain ⟨rv, rfl⟩ := h.natRecKn c ci₀ h₀ hk
    exact ⟨rv, rfl⟩
  natCases c iv hc := h.natCases c iv (by rw [← hK.cases]; exact hc)
  boolNP hp := h.boolNP (propInductive_envRepl hL hp)
  defeq hc hl hv ht := srcConv_envRepl hR hL (h.defeq hc hl hv (trM_envRepl hL ht))
  dec :=
    { np := fun c o hc hd hp => h.dec.np c o hc (hK.dec o hd) (propInductive_envRepl hL hp)
      defeq := fun hc hd hk hf ht => srcConv_envRepl hR hL (h.dec.defeq hc (hK.dec _ hd) hk hf (trM_envRepl hL ht))
      prop := fun x y hc hd => erasableS_envRepl hR (h.dec.prop x y hc (hK.dec _ hd))
      pf := fun x y hc hd => erasableS_envRepl hR (h.dec.pf x y hc (hK.dec _ hd)) }
  boolDecl := by
    obtain ⟨hi, ⟨c₀, h₀, r₀⟩, ⟨c₁, h₁, r₁⟩⟩ := h.boolDecl
    refine ⟨?_, ⟨c₀, ctor_of_setVal h₀, r₀⟩, ⟨c₁, ctor_of_setVal h₁, r₁⟩⟩
    simp only [IndIdOf, evalEnvOf] at hi ⊢
    rw [findDecl_setVal]
    revert hi
    cases findDecl P ``Bool with
    | none => exact id
    | some ci => cases ci <;> exact id
  natBinds := h.natBinds

theorem opTypes_envRepl {ζ : Sigs} {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {B : Binds ζ} (h : Pipeline.Spec.OpTypes E₁ B) :
    Pipeline.Spec.OpTypes E₂ B := by
  obtain ⟨ηN, ηB, h₁, h₂, ⟨k, η, hb, ht⟩, ⟨k', η', hb', ht'⟩⟩ := h
  exact ⟨ηN, ηB, h₁, h₂, ⟨k, η, hb, defeq_envRepl hR ht⟩, ⟨k', η', hb', defeq_envRepl hR ht'⟩⟩

/-- The step keeps the declaration of `Bool`. -/
theorem boolIndB_setVal (F : DefinitionVal → Lean.Expr) (P : List ConstantInfo) (L : GlobalDeclarations) :
    Iface2.boolIndB (P.map (setVal F)) L = Iface2.boolIndB P L := by
  unfold Iface2.boolIndB
  rw [findDecl_setVal]
  cases findDecl P ``Bool with
  | none => rfl
  | some ci =>
    cases ci with
    | inductInfo iv =>
      simp only [Option.map_some, setVal]
      congr 1
      split
      · congr 2
        funext k
        split
        · rename_i cn cb _ _
          rw [findDecl_setVal]
          cases findDecl P cn with
          | none => rfl
          | some ci => cases ci <;> rfl
        · rfl
      · rfl
    | _ => rfl

/-- **The text for the new program is correct for the user's value.** `p` is the user's program, with the premises of the main theorem; `s` is
the source after the step, which the driver compiles: the same names, the values `F v`, the view `view'` and the main term `e'`. A text of
`Route.frontText` for `s` is the text of a built module that is correct for the number `n` to which the user's program evaluates, if the new
program evaluates to a number at all. -/
theorem lazy_text {p : FrontProg} (hF : FrontHyp p) (hM : Checked p) (hOp : Pipeline.Spec.OpTypes p.E p.B) {F : DefinitionVal → Lean.Expr}
    (hV : ValsConv F p.P) {s : Middle.FrontProg.Closed.FrontSrc} (hP : s.P = p.P.map (setVal F)) (hcfg : s.cfg = Middle.FrontProg.Inst.cfgK)
    (hpc : p.cfg = s.cfg) (hview : ViewAgrees s.view s.P) (hx : s.view.isExtern = p.view.isExtern)
    (hpre : PreDefsB p.E p.B s.view p.cfg p.P) (hK : DeclsKept p.σ (evalEnvOf s.view p.cfg s.P)) (he : Conv p.E p.B p.lps p.e s.e)
    {r : Route} {ds : Array (Decl .impure)} {txt : String} (ht : r.frontText s = .ok (ds, txt))
    {n : Nat} (hn : LeanMN.Eval p n) :
    ∃ (E' : Env p.ζ) (t' : Metalean.Expr p.ζ p.lps.length 0), FrontHyp (stepProg p F s.view s.e E' t') ∧
      ∀ m, LeanMN.Eval (stepProg p F s.view s.e E' t') m → m = n ∧
        ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ r.Correct ds q n := by
  obtain ⟨E', t', hF', hR, hL, hq⟩ := front_step hF F hV (hP ▸ hview) hpre (.inr (hP ▸ hK).cases) he
  have hsrc : MachineSrc E' p.B p.lps (evalEnvOf s.view p.cfg (p.P.map (setVal F))) := machineSrc_step hR hL hx (hP ▸ hK) hM.src
  have hM' : Checked (stepProg p F s.view s.e E' t') := ⟨hsrc, by
    show Iface2.boolIndB (p.P.map (setVal F)) _ = true
    rw [boolIndB_setVal]; exact hM.bool⟩
  refine ⟨E', t', hF', fun m hm => ?_⟩
  obtain rfl := value_step hF hM hF' hM' hR hq hn hm
  refine ⟨rfl, ?_⟩
  unfold Route.frontText at ht
  split at ht
  · rename_i hf
    split at ht
    · rename_i hc
      split at ht
      · rename_i ds' hrun
        split at ht
        · rename_i txt' htxt
          cases ht
          obtain ⟨ds', hrun', hcp⟩ := Middle.ComposeK.Iface15.compileK4E_of_run (n₀ := 3) (p := stepProg p F s.view s.e E' t') rfl hpc rfl
            (by rw [hrun]; rfl)
          rw [hrun] at hrun'
          cases hrun'
          have H := Middle.RouteRR.RcB.leanPure_at (p := stepProg p F s.view s.e E' t') hcfg hP.symm rfl hpc rfl hF' hsrc (opTypes_envRepl hR hOp) hf hc 3 ds hcp m hm
          exact Route.text_correct H.1 H.2.wcheck htxt
        · cases ht
      · cases ht
    · cases ht
  · cases ht

end Middle.Inline.Hyd.LazyArgs
