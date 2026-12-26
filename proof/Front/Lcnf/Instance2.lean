import Front.Lcnf.Instance

/-!
# The LCNF front on a program with a call and a `cases`

`negEx := neg true` with `neg b := Bool.casesOn b true false`: the code of `negEx` calls `neg`
(rule `VConv.app`), whose code is a `cases` on its parameter (rule `VCode.cases`). As for
`frontPair` (`Instance.lean`), the context and the components are those of
`#erase_lcnf_certify`; the evaluation environment adds the kernel declarations of `neg`, `negEx`,
`Bool.casesOn` and `Bool.rec` (`kdecls`, compared with the environment's by `run_meta`), and the
check, the λ□ checks and pass B are kernel evaluations. The result of the translation remains the
premise `hq` (the kernel does not evaluate the translation's `HashMap`; `run_meta` compares it with
`lenv0`, `main0`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf.Ex2

/-- Negation by `Bool.casesOn`. -/
def neg (b : Bool) : Bool := Bool.casesOn (motive := fun _ => Bool) b Bool.true Bool.false

/-- The program. -/
def negEx : Bool := neg Bool.true

end Front.Lcnf.Ex2

#erase_lcnf_certify Front.Lcnf.Ex2.negEx

namespace Front.Lcnf.Ex2

/-- The kernel declarations of `neg`, `negEx`, `Bool.casesOn`, `Bool.rec` (printed from the
environment). -/
def kdecls : List ConstantInfo := [
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex2.neg,
                         levelParams := [],
                         type := Lean.Expr.forallE
                                   `b
                                   (Lean.Expr.const `Bool [])
                                   (Lean.Expr.const `Bool [])
                                   (Lean.BinderInfo.default) },
      value := Lean.Expr.lam
                 `b
                 (Lean.Expr.const `Bool [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Bool.casesOn [Lean.Level.succ (Lean.Level.zero)])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 1717405508) "_hygCtx") "_hyg") 7)
                           (Lean.Expr.const `Bool [])
                           (Lean.Expr.const `Bool [])
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 0))
                     (Lean.Expr.const `Bool.true []))
                   (Lean.Expr.const `Bool.false []))
                 (Lean.BinderInfo.default),
      hints := Lean.ReducibilityHints.regular 1,
      safety := Lean.DefinitionSafety.safe,
      all := [`Front.Lcnf.Ex2.neg] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex2.negEx, levelParams := [], type := Lean.Expr.const `Bool [] },
      value := Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex2.neg []) (Lean.Expr.const `Bool.true []),
      hints := Lean.ReducibilityHints.regular 2,
      safety := Lean.DefinitionSafety.safe,
      all := [`Front.Lcnf.Ex2.negEx] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Bool.casesOn,
                         levelParams := [`u],
                         type := Lean.Expr.forallE
                                   `motive
                                   (Lean.Expr.forallE
                                     `t
                                     (Lean.Expr.const `Bool [])
                                     (Lean.Expr.sort (Lean.Level.param `u))
                                     (Lean.BinderInfo.default))
                                   (Lean.Expr.forallE
                                     `t
                                     (Lean.Expr.const `Bool [])
                                     (Lean.Expr.forallE
                                       `false
                                       (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.false []))
                                       (Lean.Expr.forallE
                                         `true
                                         (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Bool.true []))
                                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.implicit) },
      value := Lean.Expr.lam
                 `motive
                 (Lean.Expr.forallE
                   `t
                   (Lean.Expr.const `Bool [])
                   (Lean.Expr.sort (Lean.Level.param `u))
                   (Lean.BinderInfo.default))
                 (Lean.Expr.lam
                   `t
                   (Lean.Expr.const `Bool [])
                   (Lean.Expr.lam
                     `false
                     (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.false []))
                     (Lean.Expr.lam
                       `true
                       (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Bool.true []))
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app (Lean.Expr.const `Bool.rec [Lean.Level.param `u]) (Lean.Expr.bvar 3))
                             (Lean.Expr.bvar 1))
                           (Lean.Expr.bvar 0))
                         (Lean.Expr.bvar 2))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.implicit),
      hints := Lean.ReducibilityHints.abbrev,
      safety := Lean.DefinitionSafety.safe,
      all := [`Bool.casesOn] },
    Lean.ConstantInfo.recInfo
    { toConstantVal := { name := `Bool.rec,
                         levelParams := [`u],
                         type := Lean.Expr.forallE
                                   `motive
                                   (Lean.Expr.forallE
                                     `t
                                     (Lean.Expr.const `Bool [])
                                     (Lean.Expr.sort (Lean.Level.param `u))
                                     (Lean.BinderInfo.default))
                                   (Lean.Expr.forallE
                                     `false
                                     (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Bool.false []))
                                     (Lean.Expr.forallE
                                       `true
                                       (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.true []))
                                       (Lean.Expr.forallE
                                         `t
                                         (Lean.Expr.const `Bool [])
                                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.implicit) },
      all := [`Bool],
      numParams := 0,
      numIndices := 0,
      numMotives := 1,
      numMinors := 2,
      rules := [{ ctor := `Bool.false,
                  nfields := 0,
                  rhs := Lean.Expr.lam
                           `motive
                           (Lean.Expr.forallE
                             `t
                             (Lean.Expr.const `Bool [])
                             (Lean.Expr.sort (Lean.Level.param `u))
                             (Lean.BinderInfo.default))
                           (Lean.Expr.lam
                             `false
                             (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Bool.false []))
                             (Lean.Expr.lam
                               `true
                               (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.true []))
                               (Lean.Expr.bvar 1)
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default) },
                { ctor := `Bool.true,
                  nfields := 0,
                  rhs := Lean.Expr.lam
                           `motive
                           (Lean.Expr.forallE
                             `t
                             (Lean.Expr.const `Bool [])
                             (Lean.Expr.sort (Lean.Level.param `u))
                             (Lean.BinderInfo.default))
                           (Lean.Expr.lam
                             `false
                             (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Bool.false []))
                             (Lean.Expr.lam
                               `true
                               (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.true []))
                               (Lean.Expr.bvar 0)
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default) }],
      k := false,
      isUnsafe := false }
  ]

-- `kdecls` are the declarations of the environment (types, values, recursor rules).
run_meta do
  for ci in kdecls do
    let some ci' := (← getEnv).find? ci.name | throwError "{ci.name} not found"
    let same := ci'.type == ci.type && ci'.levelParams == ci.levelParams &&
      ci'.value? (allowOpaque := true) == ci.value? (allowOpaque := true) &&
      (match ci', ci with
        | .recInfo r', .recInfo r => r'.rules.map (·.rhs) == r.rules.map (·.rhs) &&
            r'.rules.map (·.nfields) == r.rules.map (·.nfields) && r'.all == r.all &&
            r'.numParams == r.numParams && r'.numMinors == r.numMinors &&
            r'.numMotives == r.numMotives && r'.numIndices == r.numIndices
        | .recInfo _, _ | _, .recInfo _ => false
        | _, _ => true)
    unless same do throwError "{ci.name} differs from the environment"

noncomputable def decls2 : List ConstantInfo := negEx.lcnf_decls ++ kdecls

noncomputable def pc2 : PureCtx := { decls := decls2, view := viewOf decls2 negEx.lcnf_externs }

noncomputable def σ2 : EvalEnv := ⟨decls2, fun _ => false, fun _ => none⟩

noncomputable def prog2 (C : Expr → Expr → Prop) : LcnfProg :=
  ⟨σ2, C, pc2, negEx.lcnf_comps, `Front.Lcnf.Ex2.negEx, 100⟩

theorem check0 : lcnfCheckD pc2 negEx.lcnf_comps `Front.Lcnf.Ex2.negEx 100 = true := by
  decide +kernel

theorem check2 (C : Expr → Expr → Prop) : lcnfCheck (prog2 C) = true := check0

/-- The λ□ program of `negEx` (the output of `eraseLcnfPure` on `pc2`). -/
def lenv0 : GlobalDeclarations :=
  [({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex2", id := "negEx" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.letIn
                      (BinderName.named "_x.1")
                      (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 } 1 [])
                      (LBTerm.letIn
                        (BinderName.named "_x.2")
                        (LBTerm.app
                          (LBTerm.const
                            { mp := ModPath.MPdot
                                      (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                      "Ex2",
                              id := "neg" })
                          (LBTerm.bvar 0))
                        (LBTerm.bvar 0))) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex2", id := "neg" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.lambda
                      (BinderName.named "b")
                      (LBTerm.case
                        ({ mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 }, 0)
                        (LBTerm.bvar 0)
                        [([],
                          LBTerm.letIn
                            (BinderName.named "_x.1")
                            (LBTerm.construct
                              { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 }
                              1
                              [])
                            (LBTerm.bvar 0)),
                         ([],
                          LBTerm.letIn
                            (BinderName.named "_x.2")
                            (LBTerm.construct
                              { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 }
                              0
                              [])
                            (LBTerm.bvar 0))])) }),
   ({ mp := ModPath.MPfile [], id := "Bool" },
    GlobalDecl.inductiveDecl
      { finite := RecursivityKind.finite,
        npars := 0,
        bodies := [{ name := "Bool",
                     propositional := false,
                     kelim := AllowedEliminations.IntoAny,
                     ctors := [{ name := "Bool.false", nargs := 0 }, { name := "Bool.true", nargs := 0 }],
                     projs := [] }] })]

def main0 : LBTerm :=
  LBTerm.const
    { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex2", id := "negEx" }

/-! ### The code -/

noncomputable def dNeg : Decl .pure :=
  match negEx.lcnf_comps with
  | [[(_, some d)], _] => d
  | _ => default

noncomputable def dEx : Decl .pure :=
  match negEx.lcnf_comps with
  | [_, [(_, some d)]] => d
  | _ => default

noncomputable def bodyNeg : Code .pure := match dNeg.value with | .code b => b | _ => .return default
noncomputable def bodyEx : Code .pure := match dEx.value with | .code b => b | _ => .return default
noncomputable def csNeg : Cases .pure := match bodyNeg with | .cases c => c | _ => default
noncomputable def le1 : LetDecl .pure := match bodyEx with | .let d _ => d | _ => default
noncomputable def le2 : LetDecl .pure :=
  match bodyEx with | .let _ (.let d _) => d | _ => default
noncomputable def altFcode : Code .pure :=
  match csNeg.alts.toList with | [.alt _ _ c _, _] => c | _ => .return default
noncomputable def altTcode : Code .pure :=
  match csNeg.alts.toList with | [_, .alt _ _ c _] => c | _ => .return default
noncomputable def la1 : LetDecl .pure := match altFcode with | .let d _ => d | _ => default
noncomputable def la2 : LetDecl .pure := match altTcode with | .let d _ => d | _ => default

def u1 : FVarId := ⟨.num `_uniq 1⟩
def u2 : FVarId := ⟨.num `_uniq 2⟩
def u3 : FVarId := ⟨.num `_uniq 3⟩

theorem bodyEx_eq : bodyEx = .let le1 (.let le2 (.return u2)) := rfl
theorem bodyNeg_eq : bodyNeg = .cases csNeg := rfl
theorem altF_eq : altFcode = .let la1 (.return u2) := rfl
theorem altT_eq : altTcode = .let la2 (.return u3) := rfl
theorem le1_fv : le1.fvarId = u1 := rfl
theorem le2_fv : le2.fvarId = u2 := rfl
theorem la1_fv : la1.fvarId = u2 := rfl
theorem la2_fv : la2.fvarId = u3 := rfl
theorem csNeg_discr : csNeg.discr = u1 := rfl
theorem declParams_neg : declParams dNeg = [u1] := rfl

theorem altFor_neg : ∀ k ps code, altFor csNeg.alts.toList k = some (ps, code) →
    (k = `Bool.false ∧ ps = [] ∧ code = altFcode) ∨ (k = `Bool.true ∧ ps = [] ∧ code = altTcode) := by
  intro k ps code h
  by_cases hf : k = `Bool.false
  · subst hf
    have : altFor csNeg.alts.toList `Bool.false = some ([], altFcode) := rfl
    rw [this] at h; cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · by_cases ht : k = `Bool.true
    · subst ht
      have : altFor csNeg.alts.toList `Bool.true = some ([], altTcode) := rfl
      rw [this] at h; cases h; exact .inr ⟨rfl, rfl, rfl⟩
    · exfalso
      have hb : ∀ n : Name, (n == k) = false ↔ n ≠ k := fun n => by simp
      revert h
      show (((csNeg.alts.toList.findSome? fun
        | .alt n ps code _ => if n == k then some (ps.toList.map (·.fvarId), code) else none
        | _ => none).orElse fun _ => csNeg.alts.toList.findSome? fun
        | .default code => some ([], code)
        | _ => none) = some (ps, code)) → False
      have h1 : (`Bool.false == k) = false := (hb _).mpr (Ne.symm hf)
      have h2 : (`Bool.true == k) = false := (hb _).mpr (Ne.symm ht)
      have hl : csNeg.alts.toList = [.alt `Bool.false #[] altFcode (by purity_tac),
        .alt `Bool.true #[] altTcode (by purity_tac)] := rfl
      rw [hl]
      simp [List.findSome?, h1, h2, Option.orElse]

/-- The motive of the `casesOn` in `neg`. -/
def motiveNeg : Expr :=
  match (kdecls[0]!).value! with
  | .lam _ _ (.app (.app (.app (.app _ m) _) _) _) _ => m
  | _ => default

/-- The kernel term of `neg`, applied to its parameter. -/
def asNeg : List Expr := [motiveNeg, .fvar u1, .const `Bool.true [], .const `Bool.false []]

def eNeg : Expr := mkAppN (.const `Bool.casesOn [Level.succ Level.zero]) asNeg.toArray

theorem betaNeg : betaN (Pure.instLevels [] [] (kdecls[0]!).value!) ((declParams dNeg).map .fvar)
    = eNeg := rfl

/-! ### The environment, by kernel evaluation -/

/-- The definition `Bool.casesOn` and the inductive it recognizes. -/
noncomputable def dvC : DefinitionVal :=
  match findDecl decls2 `Bool.casesOn with
  | some (.defnInfo d) => d
  | _ => default

theorem findC : findDecl σ2.decls `Bool.casesOn = some (.defnInfo dvC) := rfl

theorem casesSome : (σ2.casesOn? `Bool.casesOn).isSome = true := by decide +kernel

noncomputable def ivB : InductiveVal := (σ2.casesOn? `Bool.casesOn).get casesSome

theorem casesB : σ2.casesOn? `Bool.casesOn = some ivB := (Option.some_get casesSome).symm

theorem ivB_facts : (asNeg.length == casesArity ivB && ivB.name != `Nat && !σ2.propInd ivB.name &&
    (casesSortLevel ivB [Level.succ Level.zero]).all (fun l => !EvidentZero l) &&
    casesMajor ivB == 1 && ivB.name == `Bool) = true := by
  decide +kernel

theorem ivB_len : asNeg.length = casesArity ivB := by
  have := ivB_facts; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1
theorem ivB_name : ivB.name = `Bool := by
  have := ivB_facts; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
theorem ivB_major : casesMajor ivB = 1 := by
  have := ivB_facts; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2
theorem ivB_prop : σ2.propInd ivB.name = false := by
  have := ivB_facts
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.1.1.1.2
theorem ivB_sort : ∀ l, casesSortLevel ivB [Level.succ Level.zero] = some l →
    EvidentZero l = false := by
  intro l hl
  have := ivB_facts
  simp only [Bool.and_eq_true] at this
  have h := this.1.1.2
  rw [hl] at h
  simpa using h

/-- The constructors of `Bool` in `decls2` are `Bool.false` and `Bool.true`. -/
def boolCtorsB (ds : List ConstantInfo) : Bool :=
  ds.all fun ci => match ci with
    | .ctorInfo cv => cv.induct != `Bool || cv.name == `Bool.false || cv.name == `Bool.true
    | _ => true

theorem boolCtors2 : boolCtorsB decls2 = true := by decide +kernel

noncomputable def cvF : ConstructorVal :=
  match findDecl decls2 `Bool.false with | some (.ctorInfo c) => c | _ => default
noncomputable def cvT : ConstructorVal :=
  match findDecl decls2 `Bool.true with | some (.ctorInfo c) => c | _ => default

theorem findF : findDecl decls2 `Bool.false = some (.ctorInfo cvF) := rfl
theorem findT : findDecl decls2 `Bool.true = some (.ctorInfo cvT) := rfl

theorem cv_facts : (cvF.cidx == 0 && cvT.cidx == 1 && cvF.numFields == 0 && cvT.numFields == 0 &&
    cvF.numParams == 0 && cvT.numParams == 0) = true := by decide +kernel

theorem bool_ctor_cases {k : Name} {cv : ConstructorVal}
    (hk : findDecl σ2.decls k = some (.ctorInfo cv)) (hi : cv.induct = `Bool) :
    (k = `Bool.false ∧ cv = cvF) ∨ (k = `Bool.true ∧ cv = cvT) := by
  have hm : ConstantInfo.ctorInfo cv ∈ decls2 := List.mem_of_find?_eq_some hk
  have hn : (ConstantInfo.ctorInfo cv).name = k := by
    have := List.find?_some hk
    simpa using this
  have := List.all_eq_true.mp boolCtors2 _ hm
  simp only [hi, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
  have hn' : cv.name = k := hn
  rcases this with h | h
  · left; rw [← hn', h]; refine ⟨rfl, ?_⟩
    rw [h] at hn'; subst hn'
    have := hk.symm.trans findF; cases this; rfl
  · right; rw [← hn', h]; refine ⟨rfl, ?_⟩
    rw [h] at hn'; subst hn'
    have := hk.symm.trans findT; cases this; rfl

theorem cvF_cidx : cvF.cidx = 0 := by
  have := cv_facts; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1
theorem cvT_cidx : cvT.cidx = 1 := by
  have := cv_facts; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.2
theorem cvF_nf : cvF.numFields = 0 := by
  have := cv_facts; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.2
theorem cvT_nf : cvT.numFields = 0 := by
  have := cv_facts; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.2
theorem cvF_np : cvF.numParams = 0 := by
  have := cv_facts; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2
theorem cvT_np : cvT.numParams = 0 := by
  have := cv_facts; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2

/-- The kernel declarations of `neg` and `negEx` and their values. -/
noncomputable def kNeg : ConstantInfo :=
  match findDecl decls2 `Front.Lcnf.Ex2.neg with | some ci => ci | none => default
noncomputable def kEx : ConstantInfo :=
  match findDecl decls2 `Front.Lcnf.Ex2.negEx with | some ci => ci | none => default
noncomputable def vNeg : Expr := match kNeg with | .defnInfo v => v.value | _ => default
noncomputable def vEx : Expr := match kEx with | .defnInfo v => v.value | _ => default

theorem unfoldNeg : σ2.unfold? `Front.Lcnf.Ex2.neg = some (kNeg, vNeg) := rfl
theorem unfoldEx : σ2.unfold? `Front.Lcnf.Ex2.negEx = some (kEx, vEx) := rfl
theorem betaNeg' : betaN (Pure.instLevels kNeg.levelParams [] vNeg) ((declParams dNeg).map .fvar)
    = eNeg := rfl
theorem eEx_eq : Pure.instLevels kEx.levelParams [] vEx =
    .app (.const `Front.Lcnf.Ex2.neg []) (.const `Bool.true []) := rfl

section
variable (C : Expr → Expr → Prop)

theorem okTrue2 : ctorOK σ2 (prog2 C).progS `Bool.true 0 0 = true := by
  show ctorOK σ2 (progOfComps (findConst decls2) negEx.lcnf_comps).withSucc `Bool.true 0 0 = true
  decide +kernel
theorem okFalse2 : ctorOK σ2 (prog2 C).progS `Bool.false 0 0 = true := by
  show ctorOK σ2 (progOfComps (findConst decls2) negEx.lcnf_comps).withSucc `Bool.false 0 0 = true
  decide +kernel

theorem vTrue2 :
    VConv σ2 C (prog2 C).progS [] RCtx.none (.const `Bool.true []) (.const `Bool.true []) :=
  vconv_ctorOK (us := []) (es := []) (okTrue2 C) (by decide) (by decide) rfl .nil
theorem vFalse2 :
    VConv σ2 C (prog2 C).progS [] RCtx.none (.const `Bool.false []) (.const `Bool.false []) :=
  vconv_ctorOK (us := []) (es := []) (okFalse2 C) (by decide) (by decide) rfl .nil

theorem evTrue2 : SrcEval σ2 C (.const `Bool.true []) (.const `Bool.true []) :=
  srcEval_ctorOK (P := (prog2 C).progS) (us := []) (as := []) (vs := []) (okTrue2 C) rfl rfl
    (by simp)
theorem evFalse2 : SrcEval σ2 C (.const `Bool.false []) (.const `Bool.false []) :=
  srcEval_ctorOK (P := (prog2 C).progS) (us := []) (as := []) (vs := []) (okFalse2 C) rfl rfl
    (by simp)

/-- An alternative: `let x := c; return x` against the constructor `c`. -/
theorem codeAlt {la : LetDecl .pure} {x : FVarId} {c : Name} (hx : la.fvarId = x)
    (hv : letDen [] la.value = .const c []) (hnf : ∀ f args, la.value ≠ .fvar f args)
    (hc : VConv σ2 C (prog2 C).progS [] RCtx.none (.const c []) (.const c []))
    (he : SrcEval σ2 C (.const c []) (.const c [])) :
    VCode σ2 C (prog2 C).progS [] RCtx.none [] [] (.const c []) (.let la (.return x)) := by
  refine VCode.let_ (e' := .const c []) hnf ?_ ?_ ?_
  · rw [hv]; exact hc
  · intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, he⟩
  · refine VCode.ret ?_
    have : look ((la.fvarId, letDen [] la.value) :: []) x = .const c [] := by
      rw [hx, hv]; simp [look]
    rw [this]; exact hc

/-- **The code of `neg` implements `Bool.casesOn motive b true false`** (rule `cases`). -/
theorem codeNeg : VCode σ2 C (prog2 C).progS [] RCtx.none [] [] eNeg bodyNeg := by
  rw [bodyNeg_eq]
  refine VCode.cases (c := `Bool.casesOn) (us := [Level.succ Level.zero]) (as := asNeg)
    (m := .fvar u1) findC casesB ivB_len (by rw [ivB_name]; decide) ivB_prop ivB_sort
    (by rw [ivB_major]; rfl) ?_ ?_ ?_
  · rw [csNeg_discr]; exact VConv.var
  · intro k cv hk hi
    rw [ivB_name] at hi
    rcases bool_ctor_cases hk hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by decide, ?_, .const `Bool.true [], [], altFcode, ?_, rfl, ?_, .nil,
        ?_, by simp, by simp, fun y hy => by simp at hy⟩
      · rw [cvF_np, cvF_nf]
        show (progOfComps (findConst decls2) negEx.lcnf_comps).withSucc.ctor? `Bool.false =
          some (0, 0)
        decide +kernel
      · rw [ivB_major, cvF_cidx]; rfl
      · rw [cvF_nf]; rfl
      · rw [cvF_nf]; exact Nat.zero_le _
    · refine ⟨by decide, by decide, ?_, .const `Bool.false [], [], altTcode, ?_, rfl, ?_, .nil,
        ?_, by simp, by simp, fun y hy => by simp at hy⟩
      · rw [cvT_np, cvT_nf]
        show (progOfComps (findConst decls2) negEx.lcnf_comps).withSucc.ctor? `Bool.true =
          some (0, 0)
        decide +kernel
      · rw [ivB_major, cvT_cidx]; rfl
      · rw [cvT_nf]; rfl
      · rw [cvT_nf]; exact Nat.zero_le _
  · intro k cv minor ps code hk hi hmin halt
    rw [ivB_name] at hi
    rcases altFor_neg k ps code halt with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases bool_ctor_cases hk hi with ⟨-, rfl⟩ | ⟨h, -⟩
      · rw [ivB_major, cvF_cidx] at hmin
        cases hmin
        show VCode σ2 C (prog2 C).progS [] RCtx.none [] [] (.const `Bool.true []) altFcode
        rw [altF_eq]
        exact codeAlt C la1_fv rfl (fun _ _ h => by cases h) (vTrue2 C) (evTrue2 C)
      · exact absurd h (by decide)
    · rcases bool_ctor_cases hk hi with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h (by decide)
      · rw [ivB_major, cvT_cidx] at hmin
        cases hmin
        show VCode σ2 C (prog2 C).progS [] RCtx.none [] [] (.const `Bool.false []) altTcode
        rw [altT_eq]
        exact codeAlt C la2_fv rfl (fun _ _ h => by cases h) (vFalse2 C) (evFalse2 C)

end

/-! ### The call, the kernel evaluation, the hypotheses -/

/-- The parts of the λ of `neg`'s value. -/
noncomputable def nNeg : Name := match vNeg with | .lam n _ _ _ => n | _ => .anonymous
noncomputable def aNeg : Expr := match vNeg with | .lam _ A _ _ => A | _ => default
noncomputable def bNeg : Expr := match vNeg with | .lam _ _ b _ => b | _ => default
noncomputable def biNeg : BinderInfo := match vNeg with | .lam _ _ _ bi => bi | _ => .default

theorem vNeg_lam : vNeg = .lam nNeg aNeg bNeg biNeg := rfl

/-- `neg`'s body at `true`. -/
def asNegT : List Expr := [motiveNeg, .const `Bool.true [], .const `Bool.true [],
  .const `Bool.false []]

theorem bNeg_inst : bNeg.instantiate1' (.const `Bool.true []) =
    mkAppN (.const `Bool.casesOn [Level.succ Level.zero]) asNegT.toArray := rfl

theorem specialNeg : specialArity σ2 `Front.Lcnf.Ex2.neg = none := by decide +kernel

theorem notShort :
    ¬ ShortSpine σ2 (.app (.const `Front.Lcnf.Ex2.neg []) (.const `Bool.true [])) := by
  rintro ⟨c, us, ar, hfn, hsa, -⟩
  have : c = `Front.Lcnf.Ex2.neg := by
    have h' : (Expr.const `Front.Lcnf.Ex2.neg [] : Expr) = .const c us := hfn
    cases h'; rfl
  subst this
  rw [specialNeg] at hsa
  cases hsa

theorem cvT_induct : cvT.induct = ivB.name := by
  rw [ivB_name]
  have : (cvT.induct == `Bool) = true := by decide +kernel
  simpa using this

section
variable (C : Expr → Expr → Prop)

/-- `neg true` evaluates to `false` in the kernel semantics (β after δ, then the ι of
`Bool.casesOn`). -/
theorem evNegTrue : SrcEval σ2 C (.app (.const `Front.Lcnf.Ex2.neg []) (.const `Bool.true []))
    (.const `Bool.false []) := by
  refine SrcEval.beta (n := nNeg) (A := aNeg) (b := bNeg) (bi := biNeg) notShort ?_ (evTrue2 C) ?_
  · refine SrcEval.delta (us := []) unfoldNeg ?_
    show SrcEval σ2 C vNeg (.lam nNeg aNeg bNeg biNeg)
    rw [vNeg_lam]
    exact .atom trivial
  · rw [bNeg_inst]
    refine SrcEval.casesIota (iv := ivB) (as := asNegT) (m := .const `Bool.true [])
      (mv := .const `Bool.true []) (i := 1) (fs := []) (alt := .const `Bool.false [])
      casesB ivB_len (by rw [ivB_major]; rfl) (evTrue2 C)
      ⟨`Bool.true, [], cvT, [], findT, cvT_induct, cvT_cidx, by rw [cvT_np]; rfl,
        by rw [cvT_nf]; rfl, rfl⟩
      (by rw [ivB_major]; rfl) (evFalse2 C)

/-- The call of `neg` in `negEx` (rule `app`): the code of `neg` implements its unfolding at its
parameter (`codeNeg`). -/
theorem vCall : VConv σ2 C (prog2 C).progS [] RCtx.none
    (.const `Front.Lcnf.Ex2.neg [.const `Bool.true []])
    (mkAppN (.const `Front.Lcnf.Ex2.neg []) [.const `Bool.true []].toArray) := by
  refine VConv.app (Ng := []) (dg := dNeg) (body := bodyNeg) (ci := kNeg) (eg := vNeg)
    ?_ rfl rfl unfoldNeg rfl (by decide) ?_ ?_ ?_ ?_ (fun q hq => by simp at hq) ?_
    (.cons (vTrue2 C) .nil)
  · show (progOfComps (findConst decls2) negEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex2.neg = none
    decide +kernel
  · rw [show Pure.instLevels kNeg.levelParams [] vNeg = vNeg from rfl, vNeg_lam]
    simp [lamArity]
  · rw [declParams_neg]; simp
  · intro q; rfl
  · intro ws
    rw [declParams_neg, bodyNeg_eq]
    refine .cases ?_ ?_
    · intro k ps code h y hy
      rcases altFor_neg k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp at hy
    · intro k ps code h ws'
      rcases altFor_neg k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [altF_eq]
        refine .let_ ?_ fun _ => .ret
        rw [la1_fv]
        cases ws with
        | nil => rfl
        | cons w _ => rfl
      · rw [altT_eq]
        refine .let_ ?_ fun _ => .ret
        rw [la2_fv]
        cases ws with
        | nil => rfl
        | cons w _ => rfl
  · rw [betaNeg']; exact codeNeg C

/-- **The code of `negEx` implements `neg true`** (rules `let_`, `app`, `ret`). -/
theorem codeEx : VCode σ2 C (prog2 C).progS [] RCtx.none [] []
    (Pure.instLevels kEx.levelParams [] vEx) bodyEx := by
  rw [eEx_eq, bodyEx_eq]
  refine VCode.let_ (e' := .const `Bool.true []) (fun _ _ h => by cases h) ?_ ?_ ?_
  · exact vTrue2 C
  · intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, evTrue2 C⟩
  refine VCode.let_ (e' := .app (.const `Front.Lcnf.Ex2.neg []) (.const `Bool.true []))
    (fun _ _ h => by cases h) ?_ ?_ ?_
  · rw [le1_fv]; exact vCall C
  · intro θ ρ _ _ _
    exact ⟨_, evNegTrue C⟩
  · refine VCode.ret ?_
    rw [le2_fv, le1_fv]
    exact vCall C

/-- The kernel semantics evaluates `negEx` to `false`. -/
theorem ev2 : SrcEval σ2 C (.const `Front.Lcnf.Ex2.negEx []) (.const `Bool.false []) :=
  .delta unfoldEx (by rw [eEx_eq]; exact evNegTrue C)

end

theorem freshEx : LetFresh [] bodyEx := by
  rw [bodyEx_eq]
  refine .let_ rfl fun v1 => .let_ ?_ fun _ => .ret
  rw [le2_fv, le1_fv]; rfl

theorem ctorsWF2 : ctorsWFB decls2 = true := by decide +kernel
theorem natZero2 : Front.Lcnf.Ex.natCtorB decls2 `Nat.zero 0 0 0 = true := by
  decide +kernel
theorem natSucc2 : Front.Lcnf.Ex.natCtorB decls2 `Nat.succ 0 1 1 = true := by
  decide +kernel

theorem natOK2 (C : Expr → Expr → Prop) : NatOK σ2 (prog2 C).progS where
  zero := (Front.Lcnf.Ex.natCtorB_spec natZero2).1
  succ := (Front.Lcnf.Ex.natCtorB_spec natSucc2).1
  zeroCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  succCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  pzero := by
    show (progOfComps (findConst decls2) negEx.lcnf_comps).withSucc.ctor? `Nat.zero = some (0, 0)
    decide +kernel
  psucc := withSucc_psucc (P := progOfComps (findConst decls2) negEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))
  zeroIdx := (Front.Lcnf.Ex.natCtorB_spec natZero2).2
  succIdx := (Front.Lcnf.Ex.natCtorB_spec natSucc2).2

/-- **`LcnfHyp` of `negEx`**, for every conversion `C`. -/
theorem hyp2 (C : Expr → Expr → Prop) : LcnfHyp (prog2 C) where
  hdecls _ := rfl
  hwf := ctorsWF_of ctorsWF2
  hN := natOK2 C
  hcode := ⟨dEx, bodyEx, kEx, vEx, rfl, rfl, rfl, unfoldEx, codeEx C, freshEx⟩

/-! ### The front and the composite to λpure -/

theorem foFalse2 : Ex.foCtorB σ2 `Bool.false 0 0 = true := by decide +kernel

/-- The kernel value `false` is first-order. -/
theorem fo2 : FirstOrderValue σ2 (.const `Bool.false []) :=
  Ex.firstOrder_ctor (us := []) (as := []) foFalse2 rfl (by simp)

noncomputable def src2 (C : Expr → Expr → Prop) : LeanLcnf.Prog := ⟨prog2 C, hyp2 C⟩

/-- **The LCNF front on `negEx`.** -/
theorem front2 (C : Expr → Expr → Prop) {q : LBoxPT.Prog}
    (hq : lcnfFront.compile (src2 C) = .ok q) {v : Expr}
    (hev : SrcEval σ2 C (.const `Front.Lcnf.Ex2.negEx []) v) (hfo : FirstOrderValue σ2 v) :
    ∃ w, LBoxPT.Eval q w ∧ w = srcErase σ2 v [] :=
  lcnfFront.correct (p := src2 C) (check2 C) hq ⟨hev, hfo⟩

-- The translation of `pc2` returns `lenv0` and `main0` (an execution).
run_meta do
  let f := `Front.Lcnf.Ex2.negEx
  let env ← getEnv
  let comps ← componentsOf .base {} f
  let decls := declsOf env comps
  let externs := externsOf env comps decls
  let decls1 := decls ++ kdecls
  let pc : PureCtx := ⟨decls1, viewOf decls1 externs⟩
  match eraseLcnfPure pc {} .base comps f with
  | .ok (.untyped lenv (some main), _) =>
    unless toString (repr lenv) == toString (repr lenv0) &&
        toString (repr main) == toString (repr main0) do
      throwError "the translation differs from lenv0, main0"
  | _ => throwError "the translation fails"

theorem envCheck0 : (noAxioms lenv0 && IRSem.LBox.envCheck lenv0 main0) = true := by
  decide +kernel

theorem inputCheck0 : LcnfProof.PassB.inputCheck lenv0 main0 = true := by decide +kernel

def out0 : LcnfProof.PassB.PassBOut := Ex.outOf (LcnfProof.PassB.passBOut lenv0 main0)

theorem passB0 : LcnfProof.PassB.passBOut lenv0 main0 = .ok out0 :=
  Ex.eq_ok_outOf (by decide +kernel)

theorem passB_eq0 :
    LcnfProof.PassB.passB (lenv0, main0) = .ok (LcnfProof.PassB.progOfDecls out0.decls) := by
  unfold LcnfProof.PassB.passB LcnfProof.PassB.passBDecls
  rw [passB0]
  rfl

/-- **Lean to λpure through the LCNF front, on `negEx`**: every hypothesis of `lcnfPure_correct`
discharged except the result of the translation `hq`. -/
theorem pure2 (C : Expr → Expr → Prop)
    (hq : lcnfCompile (prog2 C) = .ok (findConst decls2, lenv0, main0)) {v : Expr}
    (hev : SrcEval σ2 C (.const `Front.Lcnf.Ex2.negEx []) v) (hfo : FirstOrderValue σ2 v) :
    ∃ w, IRSem.Pure.Ref (LcnfProof.PassB.progOfDecls out0.decls) LcnfProof.PassB.mainName w ∧
      lcnfPure.Rel (src2 C) v w := by
  have hc : lcnfPure.check (src2 C) = true :=
    Pass.comp_check_of (A := lcnfFront) (p := src2 C) hq (check2 C)
      (Pass.comp_check_of (A := noAxBridge) (B := passBPass) (q := (lenv0, main0)) rfl
        envCheck0 inputCheck0)
  have hP : lcnfPure.compile (src2 C) = .ok (LcnfProof.PassB.progOfDecls out0.decls) :=
    Pass.comp_compile_ok.mpr ⟨_, hq, Pass.comp_compile_ok.mpr ⟨(lenv0, main0), rfl,
      passB_eq0⟩⟩
  exact lcnfPure_correct hc hP ⟨hev, hfo⟩

/-- The composite on the kernel value of `negEx`: the only premise left is the result of the
translation. -/
theorem pure2_run (C : Expr → Expr → Prop)
    (hq : lcnfCompile (prog2 C) = .ok (findConst decls2, lenv0, main0)) :
    ∃ w, IRSem.Pure.Ref (LcnfProof.PassB.progOfDecls out0.decls) LcnfProof.PassB.mainName w ∧
      lcnfPure.Rel (src2 C) (.const `Bool.false []) w :=
  pure2 C hq (ev2 C) fo2

end Front.Lcnf.Ex2
