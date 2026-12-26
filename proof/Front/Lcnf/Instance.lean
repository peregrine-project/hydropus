import Front.Lcnf.Pass
import LcnfProof.Checked

/-!
# The LCNF front on a program, every hypothesis discharged

The program `frontPair : Prod Bool Bool := (true, false)`, a closed constructor term with type
arguments. Its LCNF components and the context of `#erase_lcnf` are those of
`#erase_lcnf_certify` (`frontPair.lcnf_comps`, `frontPair.lcnf_decls`); the evaluation
environment `σ1` holds these declarations and the kernel declaration of `frontPair` (`kdecl`,
compared with the environment's by `run_meta`), with no axiomatized constant and no
pre-definition. `LcnfHyp` is proved: `CtorsWF` and the σ-side fields of `NatOK` by kernel
evaluation of Boolean checks (`ctorsWFB`, `ctorOK`), the successor field from the definition of
`progOfComps` (`natOK_psucc`), and the code relation `VCode` by its rules. The check of the pass
(`checkAll` and the typed run) is a kernel evaluation (`decide +kernel`).

The translation `eraseLcnfPure` keeps its state in a `HashMap`, which the kernel does not
evaluate (`#erase_lcnf_certify` leaves its success as a hypothesis for the same reason), so the
statement keeps the success of the compiler, the premise of `Pass.correct` itself.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf.Ex

/-- The program. -/
def frontPair : Prod Bool Bool := (Bool.true, Bool.false)

end Front.Lcnf.Ex

#erase_lcnf_certify Front.Lcnf.Ex.frontPair

namespace Front.Lcnf

/-! ## Boolean checks of the hypotheses on the environment -/

/-- Every constructor's inductive is declared, as a member of its own block. -/
def ctorsWFB (ds : List ConstantInfo) : Bool :=
  ds.all fun ci => match ci with
    | .ctorInfo cv => match findDecl ds cv.induct with
      | some (.inductInfo iv) => iv.all.contains cv.induct
      | _ => false
    | _ => true

theorem ctorsWF_of {σ : EvalEnv} (h : ctorsWFB σ.decls = true) : CtorsWF σ := by
  intro c cv hc
  have hm : ConstantInfo.ctorInfo cv ∈ σ.decls := List.mem_of_find?_eq_some hc
  have := List.all_eq_true.mp h _ hm
  simp only at this
  split at this
  · rename_i iv hiv
    exact ⟨iv, hiv, by simpa using this⟩
  · cases this

/-- `c` is a constructor of `σ` with `np` parameters and `nf` fields, of an inductive not in
`Prop`, not a recognized `casesOn`, and a constructor of the program with these counts. -/
def ctorOK (σ : EvalEnv) (P : Prog) (c : Name) (np nf : Nat) : Bool :=
  match findDecl σ.decls c with
  | some (.ctorInfo cv) => cv.numParams == np && cv.numFields == nf && !σ.propInd cv.induct &&
      (σ.casesOn? c).isNone && P.ctor? c == some (np, nf)
  | _ => false

theorem ctorOK_spec {σ : EvalEnv} {P : Prog} {c : Name} {np nf : Nat}
    (h : ctorOK σ P c np nf = true) :
    ∃ cv, findDecl σ.decls c = some (.ctorInfo cv) ∧ cv.numParams = np ∧ cv.numFields = nf ∧
      σ.propInd cv.induct = false ∧ σ.casesOn? c = none ∧ P.ctor? c = some (np, nf) := by
  unfold ctorOK at h
  split at h
  · rename_i cv hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨cv, hc, h1, h2, h3, h4, h5⟩
  · cases h

/-- A saturated constructor spine of a constructor that `ctorOK` accepts. -/
theorem vconv_ctorOK {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {N : List FVarId}
    {R : RCtx} {c : Name} {np nf : Nat} {us : List Level} {ds : List Den} {es : List Expr}
    (h : ctorOK σ P c np nf = true) (hz : c ≠ ``Nat.zero) (hs : c ≠ ``Nat.succ)
    (hl : es.length = np + nf) (hL : VConvL σ C P N R ds es)
    (hpe : ∀ d ∈ ds.take np, d = .erased := by simp) :
    VConv σ C P N R (.const c ds) (mkAppN (.const c us) es.toArray) := by
  obtain ⟨cv, hc, rfl, rfl, hp, hcs, hP⟩ := ctorOK_spec h
  exact .ctor hc hz hs hp hcs hP hl hL (.inr hpe)

/-- `vconv_ctorOK` for a constructor of an inductive with a value parameter (`valParams`), whose
run-time parameters are values. -/
theorem vconv_ctorOKV {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {N : List FVarId}
    {R : RCtx} {c : Name} {cv : ConstructorVal} {us : List Level} {ds : List Den}
    {es : List Expr} (hcv : findDecl σ.decls c = some (.ctorInfo cv))
    (h : ctorOK σ P c cv.numParams cv.numFields = true) (hz : c ≠ ``Nat.zero)
    (hs : c ≠ ``Nat.succ) (hl : es.length = cv.numParams + cv.numFields)
    (hL : VConvL σ C P N R ds es)
    (hpe : valParams σ cv.induct = true ∨ ∀ d ∈ ds.take cv.numParams, d = .erased) :
    VConv σ C P N R (.const c ds) (mkAppN (.const c us) es.toArray) := by
  obtain ⟨cv', hc, -, -, hp, hcs, hP⟩ := ctorOK_spec h
  rw [hcv] at hc
  cases hc
  exact .ctor hcv hz hs hp hcs hP hl hL hpe

theorem srcEval_ctorOK {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {c : Name}
    {np nf : Nat} {us : List Level} {as vs : List Expr} (h : ctorOK σ P c np nf = true)
    (hl : as.length = np + nf) (hl' : as.length = vs.length)
    (hargs : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) :
    SrcEval σ C (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray) := by
  obtain ⟨cv, hc, rfl, rfl, -⟩ := ctorOK_spec h
  exact .ctor hc hl hl' hargs

/-- A type former that is an atom of `σ` and that `srcErase` reads as `□` is an erased argument. -/
theorem vconv_erased_atom {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} {N : List FVarId}
    {R : RCtx} {c : Name} {us : List Level} (ha : σ.isAtom c = true)
    (hb : srcErase σ (.const c us) [] = .box) : VConv σ C P N R .erased (.const c us) :=
  .erased fun θ v h => by
    rw [substF_const] at h
    rw [SimIota.fixed_const ha v h]
    exact hb

/-- The successor of `progOfComps`: the builtin of `natPrims63`. -/
theorem natOK_psucc {F : Name → Option ConstantInfo} {comps : List Component}
    (hd : (progOfComps F comps).decl? ``Nat.succ = none) :
    ∀ w0 k w, constApp (progOfComps F comps) k ``Nat.succ [w0] = .ok w →
      ∃ n, w0 = .nat n ∧ w = .nat (n + 1) := by
  intro w0 k w h
  have hc : (progOfComps F comps).ctor? ``Nat.succ = none := by simp [progOfComps]
  have hp : (progOfComps F comps).prim? ``Nat.succ = natPrims63 ``Nat.succ := rfl
  simp only [constApp, hc, hd] at h
  cases k with
  | zero => simp [applyVal] at h
  | succ k =>
    simp only [applyVal, hd, hp, List.nil_append] at h
    cases w0 with
    | nat a =>
      simp [natPrims63] at h
      obtain ⟨r, hr, h2⟩ := resBind_ok h
      split at hr
      · cases hr
        cases k with
        | zero => simp [applyVal] at h2
        | succ k => simp only [applyVal] at h2; cases h2; exact ⟨a, rfl, rfl⟩
      · cases hr
    | _ => simp [natPrims63, Res.ofOption, bind, Res.bind] at h

/-! ## The program `frontPair` -/

namespace Ex

/-- The kernel declaration of `frontPair`. -/
def kval : DefinitionVal where
  name := `Front.Lcnf.Ex.frontPair
  levelParams := []
  type := mkApp2 (.const `Prod [Level.zero, Level.zero]) (.const `Bool []) (.const `Bool [])
  value := mkAppN (.const `Prod.mk [Level.zero, Level.zero])
    #[.const `Bool [], .const `Bool [], .const `Bool.true [], .const `Bool.false []]
  hints := .abbrev
  safety := .safe
  all := [`Front.Lcnf.Ex.frontPair]

def kdecl : ConstantInfo := .defnInfo kval

-- `kdecl` is the declaration of the environment.
run_meta do
  let some ci := (← getEnv).find? `Front.Lcnf.Ex.frontPair | throwError "frontPair not found"
  unless ci.value! == kval.value && ci.type == kval.type && ci.levelParams == kval.levelParams do
    throwError "kdecl differs from the environment: {ci.value!}"

/-- The declarations: those of `#erase_lcnf_certify` and the kernel declaration of the program. -/
noncomputable def decls1 : List ConstantInfo := frontPair.lcnf_decls ++ [kdecl]

noncomputable def pc1 : PureCtx := { decls := decls1, view := viewOf decls1 frontPair.lcnf_externs }

/-- The evaluation environment: the declarations, nothing axiomatized, no pre-definition. -/
noncomputable def σ1 : EvalEnv := ⟨decls1, fun _ => false, fun _ => none⟩

/-- The program, for any conversion `C` of the kernel semantics. -/
noncomputable def prog1 (C : Expr → Expr → Prop) : LcnfProg :=
  ⟨σ1, C, pc1, frontPair.lcnf_comps, `Front.Lcnf.Ex.frontPair, 100⟩

theorem check0 : lcnfCheckD pc1 frontPair.lcnf_comps `Front.Lcnf.Ex.frontPair 100 = true := by
  decide +kernel

theorem check1 (C : Expr → Expr → Prop) : lcnfCheck (prog1 C) = true := check0

/-! ### The code and its decomposition -/

/-- The LCNF declaration of `frontPair`. -/
noncomputable def d0 : Decl .pure :=
  match frontPair.lcnf_comps with
  | [[(_, some d)]] => d
  | _ => default

/-- Its code. -/
noncomputable def body0 : Code .pure :=
  match d0.value with
  | .code b => b
  | _ => .return default

noncomputable def ld1 : LetDecl .pure := match body0 with | .let d _ => d | _ => default
noncomputable def k1 : Code .pure := match body0 with | .let _ k => k | _ => .return default
noncomputable def ld2 : LetDecl .pure := match k1 with | .let d _ => d | _ => default
noncomputable def k2 : Code .pure := match k1 with | .let _ k => k | _ => .return default
noncomputable def ld3 : LetDecl .pure := match k2 with | .let d _ => d | _ => default
noncomputable def k3 : Code .pure := match k2 with | .let _ k => k | _ => .return default

theorem body0_eq : body0 = .let ld1 (.let ld2 (.let ld3 (.return ⟨.num `_uniq 3⟩))) := rfl

theorem ld1_fv : ld1.fvarId = ⟨.num `_uniq 1⟩ := rfl
theorem ld2_fv : ld2.fvarId = ⟨.num `_uniq 2⟩ := rfl
theorem ld3_fv : ld3.fvarId = ⟨.num `_uniq 3⟩ := rfl

/-- The kernel term: the δ-unfolding of `frontPair`. -/
def eP : Expr := mkAppN (.const `Prod.mk [Level.zero, Level.zero])
  #[.const `Bool [], .const `Bool [], .const `Bool.true [], .const `Bool.false []]

theorem e_eq : Pure.instLevels kdecl.levelParams [] kval.value = eP := rfl

/-- The denotation of the constructor application of the code. -/
def dP : Den := .const `Prod.mk [.erased, .erased, .const `Bool.true [], .const `Bool.false []]

theorem letDen1 : letDen [] ld1.value = .const `Bool.true [] := rfl
theorem letDen2 (δ : DEnv) : letDen δ ld2.value = .const `Bool.false [] := rfl
theorem letDen3 : letDen [(⟨.num `_uniq 2⟩, .const `Bool.false []), (⟨.num `_uniq 1⟩, .const `Bool.true [])]
    ld3.value = dP := rfl

theorem ld_notFvar1 : ∀ f args, ld1.value ≠ .fvar f args := fun _ _ h => by cases h
theorem ld_notFvar2 : ∀ f args, ld2.value ≠ .fvar f args := fun _ _ h => by cases h
theorem ld_notFvar3 : ∀ f args, ld3.value ≠ .fvar f args := fun _ _ h => by cases h

/-! ### The facts of the environment, by kernel evaluation -/

theorem ctorsWF1 : ctorsWFB decls1 = true := by decide +kernel

theorem okTrue (C : Expr → Expr → Prop) : ctorOK σ1 (prog1 C).progS `Bool.true 0 0 = true := by
  show ctorOK σ1 (progOfComps (findConst decls1) frontPair.lcnf_comps).withSucc
    `Bool.true 0 0 = true
  decide +kernel
theorem okFalse (C : Expr → Expr → Prop) : ctorOK σ1 (prog1 C).progS `Bool.false 0 0 = true := by
  show ctorOK σ1 (progOfComps (findConst decls1) frontPair.lcnf_comps).withSucc
    `Bool.false 0 0 = true
  decide +kernel
theorem okProd (C : Expr → Expr → Prop) : ctorOK σ1 (prog1 C).progS `Prod.mk 2 2 = true := by
  show ctorOK σ1 (progOfComps (findConst decls1) frontPair.lcnf_comps).withSucc
    `Prod.mk 2 2 = true
  decide +kernel

theorem atomBool : σ1.isAtom `Bool = true := by decide +kernel

theorem boxBool : srcErase σ1 (.const `Bool []) [] = .box := by
  simp only [srcErase, foErase]
  rfl

/-! ### The hypotheses `LcnfHyp` -/

section
variable (C : Expr → Expr → Prop)

/-- The argument of type `Bool` is erased. -/
theorem vBool : VConv σ1 C (prog1 C).progS [] RCtx.none .erased (.const `Bool []) :=
  vconv_erased_atom atomBool boxBool

theorem vTrue : VConv σ1 C (prog1 C).progS [] RCtx.none (.const `Bool.true []) (.const `Bool.true []) :=
  vconv_ctorOK (us := []) (es := []) (okTrue C) (by decide) (by decide) rfl .nil

theorem vFalse :
    VConv σ1 C (prog1 C).progS [] RCtx.none (.const `Bool.false []) (.const `Bool.false []) :=
  vconv_ctorOK (us := []) (es := []) (okFalse C) (by decide) (by decide) rfl .nil

/-- The constructor application of the code matches the kernel term. -/
theorem vPair : VConv σ1 C (prog1 C).progS [] RCtx.none dP eP :=
  vconv_ctorOK (okProd C) (by decide) (by decide) rfl
    (.cons (vBool C) (.cons (vBool C) (.cons (vTrue C) (.cons (vFalse C) .nil))))

theorem evBool : SrcEval σ1 C (.const `Bool []) (.const `Bool []) := .constAtom atomBool

theorem evTrue : SrcEval σ1 C (.const `Bool.true []) (.const `Bool.true []) :=
  srcEval_ctorOK (us := []) (as := []) (vs := []) (okTrue C) rfl rfl (by simp)

theorem evFalse : SrcEval σ1 C (.const `Bool.false []) (.const `Bool.false []) :=
  srcEval_ctorOK (us := []) (as := []) (vs := []) (okFalse C) rfl rfl (by simp)

theorem evPair : SrcEval σ1 C eP eP := by
  refine srcEval_ctorOK (okProd C) rfl rfl ?_
  intro i a v ha hv
  rw [ha] at hv
  cases hv
  match i, ha with
  | 0, ha => cases ha; exact evBool C
  | 1, ha => cases ha; exact evBool C
  | 2, ha => cases ha; exact evTrue C
  | 3, ha => cases ha; exact evFalse C
  | _ + 4, ha => simp at ha

/-- **The code of `frontPair` implements its δ-unfolding** (`VCode`, by the rules `let_` and
`ret`). -/
theorem code1 : VCode σ1 C (prog1 C).progS [] RCtx.none [] []
    (Pure.instLevels kdecl.levelParams [] kval.value) body0 := by
  rw [e_eq, body0_eq]
  refine VCode.let_ (e' := .const `Bool.true []) ld_notFvar1 ?_ ?_ ?_
  · rw [letDen1]; exact vTrue C
  · intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, evTrue C⟩
  refine VCode.let_ (e' := .const `Bool.false []) ld_notFvar2 ?_ ?_ ?_
  · rw [letDen2]; exact vFalse C
  · intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, evFalse C⟩
  rw [ld1_fv, letDen1, ld2_fv, letDen2]
  refine VCode.let_ (e' := eP) ld_notFvar3 ?_ ?_ ?_
  · rw [letDen3]; exact vPair C
  · intro θ ρ _ _ _
    have : substF θ 0 eP = eP := rfl
    rw [this]; exact ⟨_, evPair C⟩
  rw [ld3_fv, letDen3]
  exact VCode.ret (vPair C)

end

theorem fresh1 : LetFresh [] body0 := by
  rw [body0_eq]
  refine .let_ rfl fun v1 => .let_ ?_ fun v2 => .let_ ?_ fun v3 => .ret
  · rw [ld2_fv, ld1_fv]; rfl
  · rw [ld3_fv, ld2_fv, ld1_fv]; rfl

/-- `Nat.zero` and `Nat.succ` in the declarations: constructors with their counts and indices. -/
def natCtorB (ds : List ConstantInfo) (c : Name) (np nf k : Nat) : Bool :=
  match findDecl ds c with
  | some (.ctorInfo cv) => cv.numParams == np && cv.numFields == nf && cv.cidx == k
  | _ => false

theorem natCtorB_spec {ds : List ConstantInfo} {c : Name} {np nf k : Nat}
    (h : natCtorB ds c np nf k = true) :
    (∃ cv, findDecl ds c = some (.ctorInfo cv) ∧ cv.numParams = np ∧ cv.numFields = nf) ∧
      ∀ cv, findDecl ds c = some (.ctorInfo cv) → cv.cidx = k := by
  unfold natCtorB at h
  split at h
  · rename_i cv hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨⟨cv, hc, h.1.1, h.1.2⟩, fun cv' hc' => ?_⟩
    rw [hc] at hc'; cases hc'; exact h.2
  · cases h

theorem natZero1 : natCtorB decls1 `Nat.zero 0 0 0 = true := by decide +kernel
theorem natSucc1 : natCtorB decls1 `Nat.succ 0 1 1 = true := by decide +kernel

theorem natOK1 (C : Expr → Expr → Prop) : NatOK σ1 (prog1 C).progS where
  zero := (natCtorB_spec natZero1).1
  succ := (natCtorB_spec natSucc1).1
  zeroCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  succCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  pzero := by
    show (progOfComps (findConst decls1) frontPair.lcnf_comps).withSucc.ctor? `Nat.zero =
      some (0, 0)
    decide +kernel
  psucc := withSucc_psucc (P := progOfComps (findConst decls1) frontPair.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))
  zeroIdx := (natCtorB_spec natZero1).2
  succIdx := (natCtorB_spec natSucc1).2

/-- **`LcnfHyp` of the program**, for every conversion `C` of the kernel semantics. -/
theorem hyp1 (C : Expr → Expr → Prop) : LcnfHyp (prog1 C) where
  hdecls _ := rfl
  hwf := ctorsWF_of ctorsWF1
  hN := natOK1 C
  hcode := ⟨d0, body0, kdecl, kval.value, rfl, rfl, rfl, rfl, code1 C, fresh1⟩

/-! ### The kernel evaluation of the program -/

theorem unfold1 : σ1.unfold? `Front.Lcnf.Ex.frontPair = some (kdecl, kval.value) := rfl

/-- The kernel semantics evaluates `frontPair` to `(true, false)`. -/
theorem ev1 (C : Expr → Expr → Prop) : SrcEval σ1 C (.const `Front.Lcnf.Ex.frontPair []) eP :=
  .delta unfold1 (by rw [e_eq]; exact evPair C)

/-- A constructor of an inductive whose declared sort is never zero. -/
def foCtorB (σ : EvalEnv) (c : Name) (np nf : Nat) : Bool :=
  match findDecl σ.decls c with
  | some (.ctorInfo cv) => cv.numParams == np && cv.numFields == nf &&
    match findDecl σ.decls cv.induct with
    | some (.inductInfo iv) => match arityShape iv.type with
      | some (_, u) => u.isNeverZero
      | none => false
    | _ => false
  | _ => false

theorem firstOrder_ctor {σ : EvalEnv} {c : Name} {np nf : Nat} {us : List Level}
    {as : List Expr} (h : foCtorB σ c np nf = true) (hl : as.length = np + nf)
    (hargs : ∀ a ∈ as, FirstOrderValue σ a) : FirstOrderValue σ (mkAppN (.const c us) as.toArray) := by
  unfold foCtorB at h
  split at h
  · rename_i cv hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    split at h3
    · rename_i iv hi
      split at h3
      · rename_i n u ha
        exact .ctor hc hi ha h3 (by rw [hl, h1, h2]) hargs
      · cases h3
    · cases h3
  · cases h

theorem foPair1 : foCtorB σ1 `Prod.mk 2 2 = true := by decide +kernel
theorem foTrue1 : foCtorB σ1 `Bool.true 0 0 = true := by decide +kernel
theorem foFalse1 : foCtorB σ1 `Bool.false 0 0 = true := by decide +kernel

/-- The kernel value `(true, false)` is first-order. -/
theorem fo1 : FirstOrderValue σ1 eP := by
  refine firstOrder_ctor foPair1 rfl ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact .atom (.const atomBool)
  · exact .atom (.const atomBool)
  · exact firstOrder_ctor (us := []) (as := []) foTrue1 rfl (by simp)
  · exact firstOrder_ctor (us := []) (as := []) foFalse1 rfl (by simp)

/-! ### The front -/

/-- The source program of the pass. -/
noncomputable def src1 (C : Expr → Expr → Prop) : LeanLcnf.Prog := ⟨prog1 C, hyp1 C⟩

/-- **The LCNF front on `frontPair`**: `LcnfHyp` and the check discharged; for every result of
the translation and every first-order kernel value, the λ□ program evaluates (with the realized
builtins) to the reading of the value. -/
theorem front1 (C : Expr → Expr → Prop) {q : LBoxPT.Prog}
    (hq : lcnfFront.compile (src1 C) = .ok q) {v : Expr}
    (hev : SrcEval σ1 C (.const `Front.Lcnf.Ex.frontPair []) v) (hfo : FirstOrderValue σ1 v) :
    ∃ w, LBoxPT.Eval q w ∧ w = srcErase σ1 v [] :=
  lcnfFront.correct (p := src1 C) (check1 C) hq ⟨hev, hfo⟩

/-- The λ□ program of `frontPair` (the output of `eraseLcnfPure` on `pc1`, printed by
`run_meta`; the kernel does not evaluate the translation). -/
def lenv0 : GlobalDeclarations :=
  [({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex", id := "frontPair" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.letIn
                      (BinderName.named "_x.1")
                      (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 } 1 [])
                      (LBTerm.letIn
                        (BinderName.named "_x.2")
                        (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 } 0 [])
                        (LBTerm.letIn
                          (BinderName.named "_x.3")
                          (LBTerm.app
                            (LBTerm.app
                              (LBTerm.app
                                (LBTerm.app
                                  (LBTerm.construct
                                    { mutualBlockName := { mp := ModPath.MPfile [], id := "Prod" }, idx := 0 }
                                    0
                                    [])
                                  (LBTerm.box))
                                (LBTerm.box))
                              (LBTerm.bvar 1))
                            (LBTerm.bvar 0))
                          (LBTerm.bvar 0)))) }),
   ({ mp := ModPath.MPfile [], id := "Prod" },
    GlobalDecl.inductiveDecl
      { finite := RecursivityKind.finite,
        npars := 2,
        bodies := [{ name := "Prod",
                     propositional := false,
                     kelim := AllowedEliminations.IntoAny,
                     ctors := [{ name := "Prod.mk", nargs := 2 }],
                     projs := [{ name := "0" }, { name := "1" }] }] }),
   ({ mp := ModPath.MPfile [], id := "Bool" },
    GlobalDecl.inductiveDecl
      { finite := RecursivityKind.finite,
        npars := 0,
        bodies := [{ name := "Bool",
                     propositional := false,
                     kelim := AllowedEliminations.IntoAny,
                     ctors := [{ name := "Bool.false", nargs := 0 }, { name := "Bool.true", nargs := 0 }],
                     projs := [] }] })]

def main0 : LBTerm := LBTerm.const
  { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex",
    id := "frontPair" }

-- The translation of `pc1` returns `lenv0` and `main0` (an execution, as for
-- `#erase_lcnf_certify`; the kernel does not evaluate the translation's `HashMap`).
run_meta do
  let f := `Front.Lcnf.Ex.frontPair
  let env ← getEnv
  let comps ← componentsOf .base {} f
  let decls := declsOf env comps
  let externs := externsOf env comps decls
  let decls1 := decls ++ [kdecl]
  let pc : PureCtx := ⟨decls1, viewOf decls1 externs⟩
  match eraseLcnfPure pc {} .base comps f with
  | .ok (.untyped lenv (some main), _) =>
    unless toString (repr lenv) == toString (repr lenv0) && toString (repr main) == toString (repr main0) do
      throwError "the translation differs from lenv0, main0"
  | _ => throwError "the translation fails"

theorem envCheck0 : (noAxioms lenv0 && IRSem.LBox.envCheck lenv0 main0) = true := by
  decide +kernel

theorem inputCheck0 : LcnfProof.PassB.inputCheck lenv0 main0 = true := by decide +kernel

/-- The output of a run of pass B. -/
def outOf : Except LcnfProof.PassB.PassBError LcnfProof.PassB.PassBOut → LcnfProof.PassB.PassBOut
  | .ok o => o
  | .error _ => ⟨#[], List.nil⟩

def isOkB : Except LcnfProof.PassB.PassBError LcnfProof.PassB.PassBOut → Bool
  | .ok _ => true
  | .error _ => false

theorem eq_ok_outOf {x : Except LcnfProof.PassB.PassBError LcnfProof.PassB.PassBOut}
    (h : isOkB x = true) : x = .ok (outOf x) := by
  cases x <;> simp_all [isOkB, outOf]

/-- The output of pass B. -/
def out0 : LcnfProof.PassB.PassBOut := outOf (LcnfProof.PassB.passBOut lenv0 main0)

theorem passB0 : LcnfProof.PassB.passBOut lenv0 main0 = .ok out0 :=
  eq_ok_outOf (by decide +kernel)

theorem passB_eq0 :
    LcnfProof.PassB.passB (lenv0, main0) = .ok (LcnfProof.PassB.progOfDecls out0.decls) := by
  unfold LcnfProof.PassB.passB LcnfProof.PassB.passBDecls
  rw [passB0]
  rfl

/-- **Lean to λpure through the LCNF front, on `frontPair`**: every hypothesis of
`lcnfPure_correct` discharged except the result of the translation `hq` (a computation that the
kernel does not perform), for every conversion `C` and every first-order kernel value. -/
theorem pure1 (C : Expr → Expr → Prop)
    (hq : lcnfCompile (prog1 C) = .ok (findConst decls1, lenv0, main0)) {v : Expr}
    (hev : SrcEval σ1 C (.const `Front.Lcnf.Ex.frontPair []) v) (hfo : FirstOrderValue σ1 v) :
    ∃ w, IRSem.Pure.Ref (LcnfProof.PassB.progOfDecls out0.decls) LcnfProof.PassB.mainName w ∧
      lcnfPure.Rel (src1 C) v w := by
  have hc : lcnfPure.check (src1 C) = true :=
    Pass.comp_check_of (A := lcnfFront) (p := src1 C) hq (check1 C)
      (Pass.comp_check_of (A := noAxBridge) (B := passBPass) (q := (lenv0, main0)) rfl
        envCheck0 inputCheck0)
  have hP : lcnfPure.compile (src1 C) = .ok (LcnfProof.PassB.progOfDecls out0.decls) :=
    Pass.comp_compile_ok.mpr ⟨_, hq, Pass.comp_compile_ok.mpr ⟨(lenv0, main0), rfl,
      passB_eq0⟩⟩
  exact lcnfPure_correct hc hP ⟨hev, hfo⟩

/-- The composite on the kernel value of `frontPair`: with `ev1` and `fo1`, the only premise left
is the result of the translation. -/
theorem pure1_run (C : Expr → Expr → Prop)
    (hq : lcnfCompile (prog1 C) = .ok (findConst decls1, lenv0, main0)) :
    ∃ w, IRSem.Pure.Ref (LcnfProof.PassB.progOfDecls out0.decls) LcnfProof.PassB.mainName w ∧
      lcnfPure.Rel (src1 C) eP w :=
  pure1 C hq (ev1 C) fo1

end Ex

end Front.Lcnf
