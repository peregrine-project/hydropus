import Front.Lcnf.Instance3

/-!
# The LCNF front with the discriminant reused

`andTEx := andT false true` with `@[noinline] andT b c := Bool.casesOn b false c`: the LCNF code of
`andT`'s `false` alternative returns the discriminant `b` for `false` (rule `VCode.casesD`, whose
alternatives see the discriminant as the alternative's constructor). As in `Instance2.lean`, the
check, the λ□ checks and pass B are kernel evaluations; the result of the translation remains the
premise `hq`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf.Ex4

/-- Conjunction by `Bool.casesOn`, not inlined. -/
@[noinline] def andT (b c : Bool) : Bool := Bool.casesOn (motive := fun _ => Bool) b false c

/-- The program. -/
def andTEx : Bool := andT false true

end Front.Lcnf.Ex4

#erase_lcnf_certify Front.Lcnf.Ex4.andTEx

namespace Front.Lcnf.Ex4

/-- The kernel declarations of `andT`, `andTEx`, `Bool.casesOn`, `Bool.rec`. -/
def kdecls : List ConstantInfo := [
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex4.andT,
                         levelParams := [],
                         type := Lean.Expr.forallE
                                   `b
                                   (Lean.Expr.const `Bool [])
                                   (Lean.Expr.forallE
                                     `c
                                     (Lean.Expr.const `Bool [])
                                     (Lean.Expr.const `Bool [])
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default) },
      value := Lean.Expr.lam
                 `b
                 (Lean.Expr.const `Bool [])
                 (Lean.Expr.lam
                   `c
                   (Lean.Expr.const `Bool [])
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.const `Bool.casesOn [Lean.Level.succ (Lean.Level.zero)])
                           (Lean.Expr.lam
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 727411428) "_hygCtx") "_hyg") 8)
                             (Lean.Expr.const `Bool [])
                             (Lean.Expr.const `Bool [])
                             (Lean.BinderInfo.default)))
                         (Lean.Expr.bvar 1))
                       (Lean.Expr.const `Bool.false []))
                     (Lean.Expr.bvar 0))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default),
      hints := Lean.ReducibilityHints.regular 1,
      safety := Lean.DefinitionSafety.safe,
      all := [`Front.Lcnf.Ex4.andT] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex4.andTEx, levelParams := [], type := Lean.Expr.const `Bool [] },
      value := Lean.Expr.app
                 (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex4.andT []) (Lean.Expr.const `Bool.false []))
                 (Lean.Expr.const `Bool.true []),
      hints := Lean.ReducibilityHints.regular 2,
      safety := Lean.DefinitionSafety.safe,
      all := [`Front.Lcnf.Ex4.andTEx] },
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

noncomputable def decls4 : List ConstantInfo := andTEx.lcnf_decls ++ kdecls

noncomputable def pc4 : PureCtx := { decls := decls4, view := viewOf decls4 andTEx.lcnf_externs }

noncomputable def σ4 : EvalEnv := ⟨decls4, fun _ => false, fun _ => none⟩

noncomputable def prog4 (C : Expr → Expr → Prop) : LcnfProg :=
  ⟨σ4, C, pc4, andTEx.lcnf_comps, `Front.Lcnf.Ex4.andTEx, 100⟩

theorem check0 : lcnfCheckD pc4 andTEx.lcnf_comps `Front.Lcnf.Ex4.andTEx 100 = true := by
  decide +kernel

theorem check4 (C : Expr → Expr → Prop) : lcnfCheck (prog4 C) = true := check0

/-- The λ□ program of `andTEx`. -/
def lenv0 : GlobalDeclarations :=
  [({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex4", id := "andTEx" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.letIn
                      (BinderName.named "_x.1")
                      (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 } 0 [])
                      (LBTerm.letIn
                        (BinderName.named "_x.2")
                        (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 } 1 [])
                        (LBTerm.letIn
                          (BinderName.named "_x.3")
                          (LBTerm.app
                            (LBTerm.app
                              (LBTerm.const
                                { mp := ModPath.MPdot
                                          (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                          "Ex4",
                                  id := "andT" })
                              (LBTerm.bvar 1))
                            (LBTerm.bvar 0))
                          (LBTerm.bvar 0)))) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex4", id := "andT" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.lambda
                      (BinderName.named "b")
                      (LBTerm.lambda
                        (BinderName.named "c")
                        (LBTerm.case
                          ({ mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 }, 0)
                          (LBTerm.bvar 1)
                          [([], LBTerm.bvar 1), ([], LBTerm.bvar 0)]))) }),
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
    { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex4", id := "andTEx" }

/-! ### The code and the kernel terms -/

noncomputable def dA : Decl .pure :=
  match andTEx.lcnf_comps with | [[(_, some d)], _] => d | _ => default
noncomputable def dX : Decl .pure :=
  match andTEx.lcnf_comps with | [_, [(_, some d)]] => d | _ => default
noncomputable def bodyA : Code .pure := match dA.value with | .code b => b | _ => .return default
noncomputable def bodyX : Code .pure := match dX.value with | .code b => b | _ => .return default
noncomputable def csA : Cases .pure := match bodyA with | .cases c => c | _ => default
noncomputable def x1 : LetDecl .pure := match bodyX with | .let d _ => d | _ => default
noncomputable def x2 : LetDecl .pure :=
  match bodyX with | .let _ (.let d _) => d | _ => default
noncomputable def x3 : LetDecl .pure :=
  match bodyX with | .let _ (.let _ (.let d _)) => d | _ => default

def u (i : Nat) : FVarId := ⟨.num `_uniq i⟩

theorem bodyA_eq : bodyA = .cases csA := rfl
theorem bodyX_eq : bodyX = .let x1 (.let x2 (.let x3 (.return (u 3)))) := rfl
theorem csA_discr : csA.discr = u 1 := rfl
theorem params_A : declParams dA = [u 1, u 2] := rfl
theorem fv_x1 : x1.fvarId = u 1 := rfl
theorem fv_x2 : x2.fvarId = u 2 := rfl
theorem fv_x3 : x3.fvarId = u 3 := rfl

theorem altFor_A : ∀ k ps code, altFor csA.alts.toList k = some (ps, code) →
    (k = `Bool.false ∧ ps = [] ∧ code = .return (u 1)) ∨
      (k = `Bool.true ∧ ps = [] ∧ code = .return (u 2)) := by
  intro k ps code h
  by_cases h1 : k = `Bool.false
  · subst h1
    have : altFor csA.alts.toList `Bool.false = some ([], .return (u 1)) := rfl
    rw [this] at h; cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · by_cases h2 : k = `Bool.true
    · subst h2
      have : altFor csA.alts.toList `Bool.true = some ([], .return (u 2)) := rfl
      rw [this] at h; cases h; exact .inr ⟨rfl, rfl, rfl⟩
    · exfalso
      have e1 : (`Bool.false == k) = false := by simpa using Ne.symm h1
      have e2 : (`Bool.true == k) = false := by simpa using Ne.symm h2
      revert h
      show (((csA.alts.toList.findSome? fun
        | .alt n ps code _ => if n == k then some (ps.toList.map (·.fvarId), code) else none
        | _ => none).orElse fun _ => csA.alts.toList.findSome? fun
        | .default code => some ([], code)
        | _ => none) = some (ps, code)) → False
      have hl : csA.alts.toList.map (fun a => match a with | .alt n _ _ _ => some n | _ => none) =
        [some `Bool.false, some `Bool.true] := rfl
      cases hc : csA.alts.toList with
      | nil => rw [hc] at hl; simp at hl
      | cons a1 r =>
        cases r with
        | nil => rw [hc] at hl; simp at hl
        | cons a2 r =>
          cases r with
          | cons => rw [hc] at hl; simp at hl
          | nil =>
            rw [hc] at hl
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
            obtain ⟨ha1, ha2⟩ := hl
            cases a1 <;> simp at ha1
            cases a2 <;> simp at ha2
            subst ha1 ha2
            simp [List.findSome?, e1, e2, Option.orElse]

noncomputable def kA : ConstantInfo :=
  match findDecl decls4 `Front.Lcnf.Ex4.andT with | some ci => ci | none => default
noncomputable def kX : ConstantInfo :=
  match findDecl decls4 `Front.Lcnf.Ex4.andTEx with | some ci => ci | none => default
noncomputable def vA : Expr := match kA with | .defnInfo v => v.value | _ => default
noncomputable def vX : Expr := match kX with | .defnInfo v => v.value | _ => default

theorem unfoldA : σ4.unfold? `Front.Lcnf.Ex4.andT = some (kA, vA) := rfl
theorem unfoldX : σ4.unfold? `Front.Lcnf.Ex4.andTEx = some (kX, vX) := rfl

/-- `andT`'s unfolding at its parameters: `Bool.casesOn motive b false c`. -/
noncomputable def asA : List Expr :=
  match betaN (Pure.instLevels kA.levelParams [] vA) [.fvar (u 1), .fvar (u 2)] with
  | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
def l1 : Level := .succ .zero
theorem betaA : betaN (Pure.instLevels kA.levelParams [] vA) ((declParams dA).map .fvar) =
    mkAppN (.const `Bool.casesOn [l1]) asA.toArray := rfl
theorem asA_F : asA[1 + 1 + 0]? = some (.const `Bool.false []) := rfl
theorem asA_T : asA[1 + 1 + 1]? = some (.fvar (u 2)) := rfl

/-- The pieces at the arguments `false`, `true`. -/
noncomputable def asFT : List Expr :=
  match betaN (Pure.instLevels kA.levelParams [] vA) [.const `Bool.false [], .const `Bool.true []] with
  | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem betaFT : betaN (Pure.instLevels kA.levelParams [] vA)
    [.const `Bool.false [], .const `Bool.true []] =
    mkAppN (.const `Bool.casesOn [l1]) asFT.toArray := rfl

theorem vX_eq : Pure.instLevels kX.levelParams [] vX =
    mkAppN (.const `Front.Lcnf.Ex4.andT []) #[.const `Bool.false [], .const `Bool.true []] := rfl

/-! ### The environment, by kernel evaluation -/

theorem someB : (σ4.casesOn? `Bool.casesOn).isSome = true := by decide +kernel
noncomputable def ivB : InductiveVal := (σ4.casesOn? `Bool.casesOn).get someB
theorem casesB : σ4.casesOn? `Bool.casesOn = some ivB := (Option.some_get someB).symm
theorem findCasesB : findDecl σ4.decls `Bool.casesOn =
    some (.defnInfo (match findDecl decls4 `Bool.casesOn with
      | some (.defnInfo d) => d | _ => default)) := rfl
theorem factsA : Ex3.casesFactsB σ4 ivB [l1] asA `Bool 1 = true := by decide +kernel
theorem factsFT : Ex3.casesFactsB σ4 ivB [l1] asFT `Bool 1 = true := by decide +kernel
theorem ctorsB : Ex3.ctorsInB decls4 `Bool [`Bool.false, `Bool.true] = true := by decide +kernel

noncomputable def cvOf (c : Name) : ConstructorVal :=
  match findDecl decls4 c with | some (.ctorInfo cv) => cv | _ => default
theorem findF : findDecl decls4 `Bool.false = some (.ctorInfo (cvOf `Bool.false)) := rfl
theorem findT : findDecl decls4 `Bool.true = some (.ctorInfo (cvOf `Bool.true)) := rfl
theorem shF : Ex3.cvShape (cvOf `Bool.false) 0 0 0 = true := by decide +kernel
theorem shT : Ex3.cvShape (cvOf `Bool.true) 1 0 0 = true := by decide +kernel
theorem indF : (cvOf `Bool.false).induct = `Bool := by
  have : ((cvOf `Bool.false).induct == `Bool) = true := by decide +kernel
  simpa using this

section
variable (C : Expr → Expr → Prop)

theorem okC (c : Name) (np nf : Nat)
    (h : ctorOK σ4 (progOfComps (findConst decls4) andTEx.lcnf_comps).withSucc c np nf = true) :
    ctorOK σ4 (prog4 C).progS c np nf = true := h

theorem vC0 {N : List FVarId} {R : RCtx} (c : Name) (hz : c ≠ `Nat.zero) (hs : c ≠ `Nat.succ)
    (h : ctorOK σ4 (progOfComps (findConst decls4) andTEx.lcnf_comps).withSucc c 0 0 = true) :
    VConv σ4 C (prog4 C).progS N R (.const c []) (.const c []) :=
  vconv_ctorOK (us := []) (es := []) (okC C c 0 0 h) hz hs rfl .nil

theorem evC0 (c : Name)
    (h : ctorOK σ4 (progOfComps (findConst decls4) andTEx.lcnf_comps).withSucc c 0 0 = true) :
    SrcEval σ4 C (.const c []) (.const c []) :=
  srcEval_ctorOK (us := []) (as := []) (vs := []) (okC C c 0 0 h) rfl rfl (by simp)

/-- **The code of `andT` implements its unfolding** (rule `casesD`: the `false` alternative
returns the discriminant). -/
theorem codeA : VCode σ4 C (prog4 C).progS [] RCtx.none [] []
    (betaN (Pure.instLevels kA.levelParams [] vA) ((declParams dA).map .fvar)) bodyA := by
  obtain ⟨hl, hn, hp, hs, hm, hi⟩ := Ex3.casesFacts_spec factsA
  rw [betaA, bodyA_eq]
  refine VCode.casesD (c := `Bool.casesOn) (us := [l1]) (as := asA) (m := .fvar (u 1))
    findCasesB casesB hl hn hp hs (by rw [hm]; rfl) ?_ ?_ ?_
  · rw [csA_discr]; exact VConv.var
  · intro k cv hk hi'
    rw [hi] at hi'
    have hmem := Ex3.ctor_mem ctorsB hk hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have := hk.symm.trans findF; cases this
      obtain ⟨hi0, hp0, hf0⟩ := Ex3.cvShape_spec shF
      refine ⟨by decide, by decide, ?_, .const `Bool.false [], [], .return (u 1), ?_, rfl,
        by rw [hf0]; rfl, .nil, by rw [hf0]; exact Nat.zero_le _, by simp, by simp,
        fun _ _ _ hj => by simp at hj, hp0⟩
      · rw [hp0, hf0]
        show (progOfComps (findConst decls4) andTEx.lcnf_comps).withSucc.ctor? `Bool.false =
          some (0, 0)
        decide +kernel
      · rw [hm, hi0]; exact asA_F
    · have := hk.symm.trans findT; cases this
      obtain ⟨hi0, hp0, hf0⟩ := Ex3.cvShape_spec shT
      refine ⟨by decide, by decide, ?_, .fvar (u 2), [], .return (u 2), ?_, rfl,
        by rw [hf0]; rfl, .nil, by rw [hf0]; exact Nat.zero_le _, by simp, by simp,
        fun _ _ _ hj => by simp at hj, hp0⟩
      · rw [hp0, hf0]
        show (progOfComps (findConst decls4) andTEx.lcnf_comps).withSucc.ctor? `Bool.true =
          some (0, 0)
        decide +kernel
      · rw [hm, hi0]; exact asA_T
  · intro k cv minor ps code hk hi' hmin halt
    rw [hi] at hi'
    rcases altFor_A k ps code halt with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have := hk.symm.trans findF; cases this
      obtain ⟨hi0, -, -⟩ := Ex3.cvShape_spec shF
      rw [hm, hi0, asA_F] at hmin
      cases hmin
      show VCode σ4 C (prog4 C).progS [] _ [] [(u 1, .const `Bool.false [])]
        (.const `Bool.false []) (.return (u 1))
      refine VCode.ret ?_
      rw [look_cons_eq]
      exact vC0 C `Bool.false (by decide) (by decide) (by decide +kernel)
    · have := hk.symm.trans findT; cases this
      obtain ⟨hi0, -, -⟩ := Ex3.cvShape_spec shT
      rw [hm, hi0, asA_T] at hmin
      cases hmin
      show VCode σ4 C (prog4 C).progS [] _ [] [(u 1, .const `Bool.true [])]
        (.fvar (u 2)) (.return (u 2))
      refine VCode.ret ?_
      rw [look_cons_ne (by decide)]
      exact VConv.var

theorem freshA : ∀ ws, LetFresh (bindParams [] (declParams dA) ws) bodyA := by
  intro ws
  rw [bodyA_eq]
  refine .cases ?_ ?_
  · intro k ps code h y hy
    rcases altFor_A k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp at hy
  · intro k ps code h _
    rcases altFor_A k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact .ret

/-- The call of `andT` in `andTEx` (rule `app`). -/
theorem vCall : VConv σ4 C (prog4 C).progS [] RCtx.none
    (.const `Front.Lcnf.Ex4.andT [.const `Bool.false [], .const `Bool.true []])
    (mkAppN (.const `Front.Lcnf.Ex4.andT []) [.const `Bool.false [], .const `Bool.true []].toArray) := by
  refine VConv.app (Ng := []) (dg := dA) (body := bodyA) (ci := kA) (eg := vA)
    ?_ rfl rfl unfoldA rfl (by decide) ?_ (by rw [params_A]; decide) (fun q => rfl) freshA
    (fun q hq => by simp at hq) (codeA C)
    (.cons (vC0 C `Bool.false (by decide) (by decide) (by decide +kernel))
      (.cons (vC0 C `Bool.true (by decide) (by decide) (by decide +kernel)) .nil))
  · show (progOfComps (findConst decls4) andTEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex4.andT =
      none
    decide +kernel
  · show 2 ≤ lamArity (Pure.instLevels kA.levelParams [] vA)
    decide +kernel

/-- **The code of `andTEx` implements `andT false true`.** -/
theorem codeX : VCode σ4 C (prog4 C).progS [] RCtx.none [] []
    (Pure.instLevels kX.levelParams [] vX) bodyX := by
  rw [vX_eq, bodyX_eq]
  refine VCode.let_ (e' := .const `Bool.false []) (fun _ _ h => by cases h) ?_ ?_ ?_
  · exact vC0 C `Bool.false (by decide) (by decide) (by decide +kernel)
  · intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, evC0 C `Bool.false (by decide +kernel)⟩
  rw [fv_x1]
  refine VCode.let_ (e' := .const `Bool.true []) (fun _ _ h => by cases h) ?_ ?_ ?_
  · exact vC0 C `Bool.true (by decide) (by decide) (by decide +kernel)
  · intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, evC0 C `Bool.true (by decide +kernel)⟩
  rw [fv_x2]
  refine VCode.let_ (e' := mkAppN (.const `Front.Lcnf.Ex4.andT [])
    #[.const `Bool.false [], .const `Bool.true []]) (fun _ _ h => by cases h) ?_
    (letPre_of_strict .refl) ?_
  · exact vCall C
  · refine VCode.ret ?_
    rw [fv_x3]
    exact vCall C

/-- The kernel semantics evaluates `andTEx` to `false`. -/
theorem ev4 : SrcEval σ4 C (.const `Front.Lcnf.Ex4.andTEx []) (.const `Bool.false []) := by
  obtain ⟨hl, -, -, -, hm, hi⟩ := Ex3.casesFacts_spec factsFT
  refine .delta unfoldX ?_
  rw [vX_eq]
  refine srcEval_mkAppN_delta (us := []) unfoldA (by decide +kernel)
    [.const `Bool.false [], .const `Bool.true []] (by decide +kernel) ?_ _ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact evC0 C `Bool.false (by decide +kernel)
    · exact evC0 C `Bool.true (by decide +kernel)
  · rw [betaFT]
    obtain ⟨hi0, hp0, hf0⟩ := Ex3.cvShape_spec shF
    exact SrcEval.casesIota (iv := ivB) (i := 0) (fs := []) (m := .const `Bool.false [])
      (mv := .const `Bool.false []) (alt := .const `Bool.false []) casesB hl
      (by rw [hm]; rfl) (evC0 C `Bool.false (by decide +kernel))
      ⟨`Bool.false, [], cvOf `Bool.false, [], findF, by rw [hi, indF], hi0, by rw [hp0]; rfl,
        by rw [hf0]; rfl, rfl⟩
      (by rw [hm]; rfl) (evC0 C `Bool.false (by decide +kernel))

end

theorem freshX : LetFresh [] bodyX := by
  rw [bodyX_eq]
  refine .let_ rfl fun _ => .let_ ?_ fun _ => .let_ ?_ fun _ => .ret
  · rw [fv_x2, fv_x1]; rfl
  · rw [fv_x3, fv_x2, fv_x1]; rfl

theorem ctorsWF4 : ctorsWFB decls4 = true := by decide +kernel
theorem natZero4 : Ex.natCtorB decls4 `Nat.zero 0 0 0 = true := by decide +kernel
theorem natSucc4 : Ex.natCtorB decls4 `Nat.succ 0 1 1 = true := by decide +kernel

theorem natOK4 (C : Expr → Expr → Prop) : NatOK σ4 (prog4 C).progS where
  zero := (Ex.natCtorB_spec natZero4).1
  succ := (Ex.natCtorB_spec natSucc4).1
  zeroCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  succCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  pzero := by
    show (progOfComps (findConst decls4) andTEx.lcnf_comps).withSucc.ctor? `Nat.zero = some (0, 0)
    decide +kernel
  psucc := withSucc_psucc (P := progOfComps (findConst decls4) andTEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))
  zeroIdx := (Ex.natCtorB_spec natZero4).2
  succIdx := (Ex.natCtorB_spec natSucc4).2

/-- **`LcnfHyp` of `andTEx`.** -/
theorem hyp4 (C : Expr → Expr → Prop) : LcnfHyp (prog4 C) where
  hdecls _ := rfl
  hwf := ctorsWF_of ctorsWF4
  hN := natOK4 C
  hcode := ⟨dX, bodyX, kX, vX, rfl, rfl, rfl, unfoldX, codeX C, freshX⟩

noncomputable def src4 (C : Expr → Expr → Prop) : LeanLcnf.Prog := ⟨prog4 C, hyp4 C⟩

-- The translation of `pc4` returns `lenv0` and `main0` (an execution).
run_meta do
  let f := `Front.Lcnf.Ex4.andTEx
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

theorem foFalse4 : Ex.foCtorB σ4 `Bool.false 0 0 = true := by decide +kernel

/-- **Lean to λpure through the LCNF front, on `andTEx`**: the only premise is the result of
the translation. -/
theorem pure4_run (C : Expr → Expr → Prop)
    (hq : lcnfCompile (prog4 C) = .ok (findConst decls4, lenv0, main0)) :
    ∃ w, IRSem.Pure.Ref (LcnfProof.PassB.progOfDecls out0.decls) LcnfProof.PassB.mainName w ∧
      lcnfPure.Rel (src4 C) (.const `Bool.false []) w := by
  have hc : lcnfPure.check (src4 C) = true :=
    Pass.comp_check_of (A := lcnfFront) (p := src4 C) hq (check4 C)
      (Pass.comp_check_of (A := noAxBridge) (B := passBPass) (q := (lenv0, main0)) rfl
        envCheck0 inputCheck0)
  have hP : lcnfPure.compile (src4 C) = .ok (LcnfProof.PassB.progOfDecls out0.decls) :=
    Pass.comp_compile_ok.mpr ⟨_, hq, Pass.comp_compile_ok.mpr ⟨(lenv0, main0), rfl,
      passB_eq0⟩⟩
  exact lcnfPure_correct hc hP ⟨ev4 C,
    Ex.firstOrder_ctor (us := []) (as := []) foFalse4 rfl (by simp)⟩

end Front.Lcnf.Ex4
