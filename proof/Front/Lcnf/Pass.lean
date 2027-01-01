import Pipeline.Instances
import LcnfProof.Keq.Compose
import LcnfProof.Checked.Checks
import LcnfProof.PassB5.Bridge
import LcnfProof.LBEnv.NoEmptyFix
import LcnfProof.Keq.TypedRun
import LcnfProof.Keq.SuccExt

/-!
# The LCNF front as a `Pass`

The source language `LeanLcnf`: a declaration `f` without parameters, its LCNF components `comps`
and the context `pc` of `#erase_lcnf`, with the evaluation environment `σ` and the conversion `C`
of the kernel semantics (the source evaluation). A program carries the hypotheses that are not decidable
(`LcnfHyp`): `σ` reads the declarations of `pc` (`hdecls`), its constructors are well formed
(`CtorsWF`), the constructor indices of `Nat` agree (`NatOK`), and the code of `f` implements the
δ-unfolding of `f` in the proved fragment of the simulation (`VCode`, `LetFresh`). Its evaluation
is the source evaluation with first-order results.

* `keq_lambdabox_vdataT`: `keq_lambdabox_vdata` with the success of the typed run `evalDeclT`
  in place of the type check of the program.
* `lcnfFront : Pass LeanLcnf LBoxPT`: the compiler is `eraseLcnfPure` (the translation of
  `#erase_lcnf`), the check is `checkAll` (the decidable hypotheses of `erase_lcnf_correct`) and
  the success of the typed run at the program's clock; correct by `keq_lambdabox_vdataT` (the
  simulation `vdecl_sim` composed with `erase_lcnf_correct_evalDeclT`). The target `LBoxPT` is λ□ with the builtins realized (`LBEvalP` with
  `natRealizer`) and first-order results; the relation is the reading `srcErase σ v []`.
* `noAxBridge : Pass LBoxPT EnvFO`: on a λ□ environment without axioms (`noAxioms`, decidable)
  `LBEvalP` is `LBEval` (`LBEvalP.toEval`), so `ref_to_evalEnv_checked` applies under `envCheck`; without empty fixpoint
  blocks (`fixNE`) the value has no number from `2 ^ 63` on.
* `lcnfPure = lcnfFront ≫ₚ (noAxBridge ≫ₚ passBPass)`: Lean to λpure through the LCNF front.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF LcnfProof.LBEnv

namespace Front.Lcnf

open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked LcnfProof.PassB Pipeline

/-! ## λ□ with realized builtins, without axioms -/

/-- The λ□ environment declares no axiom (no constant without a body). -/
def noAxioms (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun p => match p.2 with
    | .constantDecl ⟨none⟩ => false
    | _ => true

theorem lookupConst_ne_ax {lenv : GlobalDeclarations} (h : noAxioms lenv = true) (c : Kername) :
    lookupConst lenv c ≠ some ⟨none⟩ := by
  intro hc
  unfold lookupConst at hc
  split at hc
  · rename_i cb hf
    cases hc
    have hm := List.mem_of_find?_eq_some hf
    have := List.all_eq_true.mp h _ hm
    simp at this
  · cases hc

/-- Without axioms, `LBEvalP` is `LBEval` (the three rules of axioms do not apply). -/
theorem LBEvalP.toEval {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}
    (hfl : fl.with_constructor_as_block = false)
    (hno : ∀ c, lookupConst lenv c ≠ some ⟨none⟩) :
    ∀ {t v : LBTerm}, LBEvalP R fl lenv t v → LBEval fl lenv t v
  | _, _, .box h1 h2 => .box (LBEvalP.toEval hfl hno h1) (LBEvalP.toEval hfl hno h2)
  | _, _, .beta h1 h2 h3 =>
    .beta (LBEvalP.toEval hfl hno h1) (LBEvalP.toEval hfl hno h2) (LBEvalP.toEval hfl hno h3)
  | _, _, .zeta h1 h2 => .zeta (LBEvalP.toEval hfl hno h1) (LBEvalP.toEval hfl hno h2)
  | _, _, .iota a h1 c d e f h2 =>
    .iota a (LBEvalP.toEval hfl hno h1) c d e f (LBEvalP.toEval hfl hno h2)
  | _, _, .iotaBlock a .. => absurd a (by rw [hfl]; decide)
  | _, _, .iotaSing a h1 c d h2 =>
    .iotaSing a (LBEvalP.toEval hfl hno h1) c d (LBEvalP.toEval hfl hno h2)
  | _, _, .fix a h1 h2 d h3 =>
    .fix a (LBEvalP.toEval hfl hno h1) (LBEvalP.toEval hfl hno h2) d (LBEvalP.toEval hfl hno h3)
  | _, _, .fixValue a h1 h2 d e =>
    .fixValue a (LBEvalP.toEval hfl hno h1) (LBEvalP.toEval hfl hno h2) d e
  | _, _, .fix' a h1 c h2 h3 =>
    .fix' a (LBEvalP.toEval hfl hno h1) c (LBEvalP.toEval hfl hno h2) (LBEvalP.toEval hfl hno h3)
  | _, _, .delta a b h => .delta a b (LBEvalP.toEval hfl hno h)
  | _, _, .proj a h1 c d e h2 =>
    .proj a (LBEvalP.toEval hfl hno h1) c d e (LBEvalP.toEval hfl hno h2)
  | _, _, .projBlock a .. => absurd a (by rw [hfl]; decide)
  | _, _, .projProp a h c => .projProp a (LBEvalP.toEval hfl hno h) c
  | _, _, .construct a b h1 d h2 =>
    .construct a b (LBEvalP.toEval hfl hno h1) d (LBEvalP.toEval hfl hno h2)
  | _, _, .constructBlock a .. => absurd a (by rw [hfl]; decide)
  | _, _, .appCong h1 b h2 => .appCong (LBEvalP.toEval hfl hno h1) b (LBEvalP.toEval hfl hno h2)
  | _, _, .prim => .prim
  | _, _, .atom a => .atom a
  | _, _, .axConst hc .. => absurd hc (hno _)
  | _, _, .axPartial _ hc .. => absurd hc (hno _)
  | _, _, .axFull _ hc .. => absurd hc (hno _)

theorem natTerm_foTerm (n : Nat) : FOTermN (natTerm n) := by
  unfold natTerm
  split
  · exact .prim _
  · exact .num n

/-- The reading `srcErase` of any expression is a first-order λ□ term (with numbers of any size). -/
theorem srcErase_foTerm (σ : EvalEnv) :
    ∀ (e : Expr) (acc : List LBTerm), (∀ a ∈ acc, FOTermN a) → FOTermN (srcErase σ e acc)
  | .lit (.natVal n), [], _ => by rw [srcErase]; exact natTerm_foTerm n
  | .lit (.natVal _), _ :: _, _ => by unfold srcErase; exact .box
  | .lit (.strVal _), _, _ => by unfold srcErase; exact .box
  | .app f a, acc, h => by
    rw [srcErase]
    refine srcErase_foTerm σ f _ fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact srcErase_foTerm σ a [] (by simp)
    · exact h x hx
  | .const c us, acc, h => by
    rw [srcErase]
    split
    · split
      · exact natTerm_foTerm _
      · exact .box
    · split
      · unfold natSuccTerm
        split
        · exact natTerm_foTerm _
        · exact natTerm_foTerm _
        · exact natTerm_foTerm _
        · exact .box
      · exact PassB5.foErase_ind .box .ctor σ _ acc h
  | .bvar _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .lam .., _, _
  | .forallE .., _, _ | .letE .., _, _ | .mdata .., _, _ | .proj .., _, _ => by
    unfold srcErase; exact .box

/-- λ□ programs with the reading of the builtins (`natRealizer` at the declarations `F`) and
first-order results. -/
def LBoxPT : Lang where
  Prog := (Name → Option ConstantInfo) × GlobalDeclarations × LBTerm
  Val := LBTerm
  Eval p w := LBEvalP (natRealizer p.1) defaultFlags p.2.1 p.2.2 w ∧ FOTermN w

/-- The check of `noAxBridge`: no axioms, the conditions of λ□env, and no empty fixpoint block. Without the last one a value could be the
number from `2 ^ 63` on that an empty block stands for (`natTerm`). -/
def noAxCheck (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  noAxioms lenv && IRSem.LBox.envCheck lenv t && envFixNE lenv && fixNE t

/-- From λ□ with realized builtins to λ□env, on environments without axioms. -/
def noAxBridge : Pass LBoxPT EnvFO where
  Err := Empty
  compile p := .ok p.2
  check p := noAxCheck p.2.1 p.2.2
  Rel _ w v := FOVal v ∧ rbE v = w
  correct := by
    rintro ⟨F, lenv, t⟩ q w hk hq ⟨hw, hfo⟩
    cases hq
    simp only [noAxCheck, Bool.and_eq_true] at hk
    obtain ⟨⟨⟨hax, henv⟩, hE⟩, ht⟩ := hk
    have hr : IRSem.LBox.Ref lenv t w := LBEvalP.toEval rfl (lookupConst_ne_ax hax) hw
    obtain ⟨rv, d, hf, hr⟩ := IRSem.LBox.ref_to_evalEnv_checked henv hr (hfo.toFO (LBEval.fixNE rfl hE hr ht))
    exact ⟨rv, ⟨d, hf⟩, hf, hr⟩

/-! ## The source language -/

/-- A declaration without parameters with its LCNF components, the context of `#erase_lcnf`, and
the kernel semantics' environment and conversion. -/
structure LcnfProg where
  σ : EvalEnv
  C : Expr → Expr → Prop
  pc : PureCtx
  comps : List Component
  f : Name
  /-- The clock of the typed run that the check performs. -/
  fuel : Nat

/-- The program of LCNF declarations of `p`. -/
abbrev LcnfProg.prog (p : LcnfProg) : Prog := progOfComps (findConst p.pc.decls) p.comps

/-- The program with the unbounded successor, in which the simulation runs (`SuccExt.lean`). -/
abbrev LcnfProg.progS (p : LcnfProg) : Prog := p.prog.withSucc

/-- The hypotheses of `keq_lambdabox_vdata` that are not decidable. -/
structure LcnfHyp (p : LcnfProg) : Prop where
  /-- The kernel semantics reads the declarations of the context. -/
  hdecls : ∀ c, findDecl p.σ.decls c = findConst p.pc.decls c
  /-- The constructors of `σ` are well formed. -/
  hwf : CtorsWF p.σ
  /-- The constructors of `Nat` in `σ` and in the program (with the unbounded successor). -/
  hN : NatOK p.σ p.progS
  /-- The code of `f` implements the δ-unfolding of `f` in the fragment of `vcode_sim`, in the
  program with the unbounded successor. -/
  hcode : ∃ (d : Decl .pure) (body : Code .pure) (ci : ConstantInfo) (e : Expr),
    p.prog.decl? p.f = some d ∧ d.params.isEmpty = true ∧ d.value = .code body ∧
    p.σ.unfold? p.f = some (ci, e) ∧
    VCode p.σ p.C p.progS [] RCtx.none [] [] (Pure.instLevels ci.levelParams [] e) body ∧
    LetFresh [] body

/-- Lean declarations with their LCNF code, under `LcnfHyp`, evaluated by `SrcEval` with
first-order results. -/
def LeanLcnf : Lang where
  Prog := { p : LcnfProg // LcnfHyp p }
  Val := Expr
  Eval p v := SrcEval p.1.σ p.1.C (.const p.1.f []) v ∧ FirstOrderValue p.1.σ v

/-- The translation of `#erase_lcnf` (pure route), with the declarations of the context. A case on `Int` is a case on its constructors
(`intCtors`). -/
def lcnfCompile (p : LcnfProg) :
    Except EraseError ((Name → Option ConstantInfo) × GlobalDeclarations × LBTerm) :=
  match eraseLcnfPure p.pc { intCtors := true } .base p.comps p.f with
  | .ok (.untyped lenv (some main), _) => .ok (findConst p.pc.decls, lenv, main)
  | .ok (.untyped _ none, _) => .error (.failed "no main term")
  | .error err => .error err

/-- The typed run (`evalDeclT`) of `f` at the clock `fuel` succeeds. -/
def typedRunOkD (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat) : Bool :=
  match evalDeclT (findConst pc.decls) (progOfComps (findConst pc.decls) comps) fuel f with
  | .ok _ => true
  | _ => false

/-- The decidable hypotheses on the data of a program: those of `erase_lcnf_correct`
(`checkAll`) and the success of the typed run, which replaces the type check of the program
(`erase_lcnf_correct_evalDeclT`). -/
def lcnfCheckD (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat) : Bool :=
  checkAll pc comps f true && typedRunOkD pc comps f fuel

/-- The check of a program. -/
def lcnfCheck (p : LcnfProg) : Bool := lcnfCheckD p.pc p.comps p.f p.fuel

theorem typedRunOkD_spec {pc : PureCtx} {comps : List Component} {f : Name} {fuel : Nat}
    (h : typedRunOkD pc comps f fuel = true) :
    ∃ v, evalDeclT (findConst pc.decls) (progOfComps (findConst pc.decls) comps) fuel f =
      .ok v := by
  unfold typedRunOkD at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

/-- **The simulation composed with the λ□ theorem, with the typed run.** The statement of
`keq_lambdabox_vdata` with the success of the typed run `evalDeclT` (a decidable hypothesis that
the kernel evaluates) in place of the type check of the program, and the simulation in the program with the
unbounded successor (`Prog.withSucc`): the run of the simulation (`vdecl_sim`) and the typed run,
carried to that program (`evalDeclT_evalDecl`, `evalDecl_ext`), compute the same value
(`evalDecl_mono`), to which `erase_lcnf_correct_evalDeclT` applies. -/
theorem keq_lambdabox_vdataT {σ : EvalEnv} {C : Expr → Expr → Prop} (pc : PureCtx)
    (comps : List Component) (f : Name) (fuel : Nat)
    (hdecls : ∀ c, findDecl σ.decls c = findConst pc.decls c) (hwf : CtorsWF σ)
    (hN : NatOK σ (progOfComps (findConst pc.decls) comps).withSucc)
    {d : Lean.Compiler.LCNF.Decl .pure}
    {body : Code .pure} {ci : ConstantInfo} {e : Expr}
    (hd : (progOfComps (findConst pc.decls) comps).decl? f = some d)
    (hp : d.params.isEmpty = true)
    (hb : d.value = .code body) (hu : σ.unfold? f = some (ci, e))
    (hc : VCode σ C (progOfComps (findConst pc.decls) comps).withSucc [] RCtx.none [] []
      (Pure.instLevels ci.levelParams [] e) body)
    (hfr : LetFresh [] body)
    {ic : Bool} (hchk : checkAll pc comps f ic = true) {vT : Val}
    (hTyped : evalDeclT (findConst pc.decls) (progOfComps (findConst pc.decls) comps) fuel f =
      .ok vT)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws))
    {v : Expr} (hev : SrcEval σ C (.const f []) v) :
    ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalP (natRealizer (findConst pc.decls)) defaultFlags lenv main (srcErase σ v []) := by
  obtain ⟨fuel', w, hrun, hrel⟩ := vdecl_sim hwf hN hd hp hb hu hc hfr hev
  have hrunT := evalDecl_ext (withSucc_ext _ _) (evalDeclT_evalDecl hTyped)
  have hw : vT = w := by
    have h1 := evalDecl_mono hrunT (Nat.le_max_left fuel fuel')
    have h2 := evalDecl_mono hrun (Nat.le_max_right fuel fuel')
    rw [h1] at h2
    cases h2; rfl
  subst hw
  have hrb : srcErase σ v [] = readback (findConst pc.decls) vT := by
    rw [srcErase_readback hwf hrel]
    congr 1
    funext c
    exact hdecls c
  rw [hrb]
  simp only [checkAll, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfr', hE⟩, hC⟩, hNP⟩, hB⟩, hD⟩, hL⟩, hN'⟩, hI⟩, hK⟩, hR⟩, hP⟩ := hchk
  exact erase_lcnf_correct_evalDeclT pc comps f fuel vT (check_frag_sound hfr')
    (VRel.firstOrder hrel) (ctxOf pc comps) rfl (check_env_sound hE) (ctxOf_heads pc comps)
    (check_bool_sound hB) (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (check_dec_sound hD)
    (check_comps_sound hC) (check_noPure_sound hNP) (check_last_sound hL) (check_nc_sound hN')
    (check_inj_sound hI) (check_blk_sound hK) (check_BR_sound hR) (check_prop_sound hP) hTyped
    hTrans

theorem lcnfCompile_ok {p : LcnfProg} {F : Name → Option ConstantInfo} {lenv : GlobalDeclarations}
    {main : LBTerm} (h : lcnfCompile p = .ok (F, lenv, main)) :
    F = findConst p.pc.decls ∧
      ∃ ws, eraseLcnfPure p.pc { intCtors := true } .base p.comps p.f = .ok (.untyped lenv (some main), ws) := by
  unfold lcnfCompile at h
  split at h
  · rename_i lenv' main' ws hr
    cases h
    exact ⟨rfl, ws, hr⟩
  · cases h
  · cases h

/-- **The LCNF front as a `Pass`**: `keq_lambdabox_vdataT`, with the decidable hypotheses
`checkAll` and the success of the typed run. -/
def lcnfFront : Pass LeanLcnf LBoxPT where
  Err := EraseError
  compile p := lcnfCompile p.1
  check p := lcnfCheck p.1
  Rel p v w := w = srcErase p.1.σ v []
  correct := by
    rintro ⟨p, H⟩ ⟨F, lenv, main⟩ v hk hq ⟨hev, -⟩
    obtain ⟨rfl, ws, hr⟩ := lcnfCompile_ok hq
    simp only [lcnfCheck, lcnfCheckD, Bool.and_eq_true] at hk
    obtain ⟨hchk, hT⟩ := hk
    obtain ⟨vT, hTyped⟩ := typedRunOkD_spec hT
    obtain ⟨d, body, ci, e, hd, hp, hb, hu, hc, hfresh⟩ := H.hcode
    obtain ⟨lenv', main', ws', hr', hlb⟩ := keq_lambdabox_vdataT (C := p.C) p.pc p.comps p.f
      p.fuel H.hdecls H.hwf H.hN hd hp hb hu hc hfresh hchk hTyped ⟨lenv, main, ws, hr⟩ hev
    rw [hr] at hr'
    cases hr'
    exact ⟨_, ⟨hlb, srcErase_foTerm _ _ _ (by simp)⟩, rfl⟩

/-! ## The composite to λpure -/

/-- Lean to λpure through the LCNF front: the front, the change of semantics to λ□env on
environments without axioms, pass B. -/
def lcnfPure : Pass LeanLcnf PureL :=
  lcnfFront.comp (noAxBridge.comp passBPass)

/-- **Correctness of Lean to λpure through the LCNF front**, an instance of `Pass.comp_correct`. -/
theorem lcnfPure_correct {p : LeanLcnf.Prog} {P : LcnfProof.Impure.IProg} {v : Expr}
    (hc : lcnfPure.check p = true) (hP : lcnfPure.compile p = .ok P) (hv : LeanLcnf.Eval p v) :
    ∃ w, IRSem.Pure.Ref P LcnfProof.PassB.mainName w ∧ lcnfPure.Rel p v w :=
  lcnfPure.correct hc hP hv

/-- The relation of the composite, unfolded: the λpure value is related by pass B to a first-order
λ□env value whose read-back is the reading of the kernel value. -/
theorem lcnfPure_rel {p : LeanLcnf.Prog} {v : Expr} {w : LcnfProof.Impure.IVal}
    (h : lcnfPure.Rel p v w) :
    ∃ F lenv main rv, lcnfCompile p.1 = .ok (F, lenv, main) ∧ FOVal rv ∧
      rbE rv = srcErase p.1.σ v [] ∧ PassBRel lenv rv w := by
  obtain ⟨⟨F, lenv, main⟩, u, hq, rfl, hrest⟩ := h
  obtain ⟨q', rv, hq', ⟨hfo, hrb⟩, hB⟩ := hrest
  cases hq'
  exact ⟨F, lenv, main, rv, hq, hfo, hrb, hB⟩

end Front.Lcnf
