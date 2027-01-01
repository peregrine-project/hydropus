import NaturalModel.Er.Gen.WalkAbs
import NaturalModel.Er.Gen.WalkCases

/-!
# The walk at a `casesOn` on an equation

`eqCases_snd`: the step `walkEqCases` is sound. `match h : a = b with | rfl => m` is `Eq.casesOn`, which reduces to the recursor of `Eq`
(`casesOn_parts`), and this recursor is its minor premise (`cvG_eqRec`). The eraser emits the alternative, so the walk of `m` is what is asked.
`String.decEq` has a match of this form, and every function that rewrites data by an equation of its arguments.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.Can
open NaturalModel.Struct3.Anon (an)

variable {ζ : Sigs} {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams}
  {w : WCtx} {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}
variable {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

/-- **A `casesOn` on an equation** is its alternative. -/
theorem eqCases_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Level} {as : List Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ∀ a ∈ as, ConstsIn Old a)
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const c vs) as.toArray) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {ci : CasesInfo} {iv : InductiveVal} (hci : casesInfo? w.decls c = some ci)
    (hiv : findConst w.decls ci.indName = some (.inductInfo iv)) (hl : as.length = ci.arity) {tb : LBTerm}
    (hw : walkEqCases rec ci iv ls xs k as tb = true) : ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  unfold walkEqCases at hw
  split at hw
  case h_2 => cases hw
  rename_i alt halt
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨hEq, hw⟩ := hw
  obtain ⟨iv', alts, hiv', har, hdp, hlo, halts, hanp⟩ := casesInfo_spec hci
  obtain rfl : iv = iv' := by simpa using hiv.symm.trans hiv'
  have hivP := OracleWhnf.findConst_sub W.sub hiv
  have hname : iv.name = ci.indName := (findDecl_eq_some hivP).2
  obtain ⟨ι, η, s, hBT, hnp, hni, hnc⟩ := W.prog.lookup_ind hivP
  -- the block is that of `Eq`
  have hBs := hBT
  rw [← hname, hEq] at hBs
  obtain ⟨ηq, hBq, hq⟩ := W.eq (by rw [hBs]; simp)
  rw [hBs] at hBq
  simp only [Option.some.injEq, MBinding.ind.injEq] at hBq
  obtain ⟨rfl, e1, e2⟩ := hBq
  cases e1; cases e2
  have hcs : (⟨w.decls, fun _ => false, fun _ => none⟩ : EvalEnv).casesOn? c = some iv := by
    unfold EvalEnv.casesOn?
    simp only [hci]
    rw [show findDecl w.decls ci.indName = _ from hiv]
  obtain ⟨nl, ηc, orders, hBc, hcM, hcA, hord, lsR, lR, PS, MS, MINS, IS, hparts⟩ :=
    CasesWhred.casesOn_parts W.prog W.sub hcs (hname ▸ hBT)
  -- the kernel term
  have hns : ¬ SpecialHead B (.const c vs) := by
    rintro ⟨c', us'', b, h1, h2, h3⟩
    cases h1; rw [hBc] at h2; cases h2; cases h3
  obtain ⟨h', xs', hh', hxs, rfl⟩ := CasesWhred.trM_spine_inv hns as he
  obtain ⟨lsc, rfl⟩ := CasesWhred.trM_const_inv hBc hh'
  have hxl : xs'.length = casesArity iv := by rw [← hxs.length_eq, hl, har]
  let x₀ : Subst ζ w.lps.length (0 + casesArity iv) n₀ := fun v => xs'[v.val]'(by have := v.isLt; omega)
  have hx₀ : List.ofFn x₀ = xs' := by
    refine List.ext_getElem (by simp [hxl]) fun i h₁ h₂ => by simp [x₀]
  let x : Subst ζ 0 (0 + casesArity iv) n := fun v => tm us τ (x₀ v)
  let lsc' : Metalean.Param nl → Metalean.Level 0 := fun i => (lsc i){us}
  have hT : tm us τ ((Metalean.Expr.const ηc lsc).appList xs') = (Metalean.Expr.const ηc lsc').appList (List.ofFn x) := by
    rw [← hx₀]
    show ((((Metalean.Expr.const ηc lsc).appList (List.ofFn x₀)){us}).subst τ) = _
    rw [ML.Expr.instL_appList, CasesWhred.subst_appList]
    congr 1
    show (List.map _ (List.ofFn x₀)).map _ = _
    rw [List.map_map, List.map_ofFn]
    rfl
  have hcA' : casesArity iv = casesMajor iv + 1 + 1 := hcA
  have hMl : casesMajor iv < 0 + casesArity iv := by omega
  -- the recursor, and its minor premise
  have hred := (hparts lsc' x).1 hMl
  have htyT := h.typed ht
  have hargs := InstPre.appList_inv ht.choose_spec
  rw [hT] at htyT ⊢
  obtain ⟨U, htyU⟩ := htyT
  have hdR := Metalean.WHRedS.defeq W.wf h.wfC hred htyU
  obtain ⟨-, -, -, hmins, -, -⟩ := Defeq.recr_typed W.wf hdR.right
  have hkl : casesMajor iv + 1 + (0 : Fin 1).val < 0 + casesArity iv := by simp; omega
  have halt2 := (hparts lsc' x).2 0 (fun f => f.elim0) (fun f => f.elim0) .nil rfl (fun j => j.elim0) hkl
  rw [hq, eqB_iotaRhs] at halt2
  have hd3 := Metalean.WHRedS.defeq W.wf h.wfC halt2 (hmins 0 0)
  -- the alternative
  have halt' : as[casesMajor iv + 1]? = some alt := by rw [← hlo]; exact halt
  obtain ⟨a', hxa, ha'⟩ := CasesWhred.forall₂_getElem? hxs halt'
  have hma : a' = x₀ ⟨casesMajor iv + 1 + (0 : Fin 1).val, hkl⟩ := ((List.getElem?_eq_some_iff.1 hxa).2).symm
  have key := hr h (ho alt (List.mem_of_getElem? halt')) ha' (hargs.2 a' (List.mem_of_getElem? hxa)) hw
  rw [hma] at key
  exact key.conv cvIn_gen h.cover (.trans (.defeq hdR) (.trans (cvG_eqRec W.wf hq hdR.right C.eqs) (.defeq hd3)))

end NaturalModel.E4.Gen
