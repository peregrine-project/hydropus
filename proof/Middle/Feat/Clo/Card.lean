import LcnfProof.Init.FunChkR
import LcnfProof.KlSim.FunRel
import Middle.LcnfInit.RootCloCtor

/-!
# One typed closure relation and the grammar of the closure checker

Definitions, and statements of theorems as propositions (`…Stmt : Prop`), so this file holds no
proof obligation.

* `CloIR`: the data of a left-hand IR of a closure relation: its terms, the admissible arguments
  and results (`Res`), a side condition on function terms (`FnOK`), the application judgement
  (`App f x v`), the data relation (`VData`), the constructor case (`VCtor`) and the side
  condition on a constructor field (`FieldOK`). Instances: kernel terms evaluated by `SrcEval`
  (`kernelIR`, the side of `LRel`) and λ□ terms evaluated by `LBEval` (`lboxIR`, the
  side of `KlSim.LRelE`).
* `LRelU I : FTy → I.Term → Val → Prop`: the typed relation by recursion on `FTy`. Counterpart:
  CertiRocq's value relation `preord_val` (LambdaANF `logical_relations.v`), case `Vfun`, and
  `cc_approx_val` (closure conversion): a function value is related when related arguments give
  related results. CertiRocq indexes these relations by a step count because its types are not
  stratified; `FTy` has no recursion through a function space, so `LRelU` is structural in the
  type, as `LRel` is (a deviation: no step index).
* `CloGrammar`: the pairs (kernel term, LCNF code) that `fchkR` is meant to decide, as an
  inductive predicate with one constructor per case of `fchkR` (local functions, applications of
  function-typed variables, calls of constants with or without arguments, `cases`, join points
  and local functions that `inl` inlines, `⊥`, kernel `let`, conversion steps). The premises of a
  constructor are the decidable leaf checks of the case and the grammar at the sub-terms; the
  index is the depth (the fuel of `fchkR`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest

namespace Middle.Feat.Clo

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunRec LcnfProof.Init.FunCall LcnfProof.Init.FunSplit Front.Lcnf.Check
  LcnfProof.Init.FunChk LcnfProof.Init.FunChkR
open LcnfProof.Total (RTy HasTy)

/-! ## The left-hand IR -/

/-- **A left-hand IR of a closure relation.** Counterpart: none as a structure; CertiRocq states
`preord_val` for LambdaANF values and `cc_approx_val` for closure conversion separately, and
MetaRocq has no closure relation. The fields are what the `.arr`, data and constructor cases of
the typed relation use. -/
structure CloIR where
  /-- The terms of the IR (kernel `Expr`, λ□ `LBTerm`). -/
  Term : Type
  /-- The LCNF program whose values are on the right. -/
  P : Prog
  /-- Admissible arguments and results of an application (kernel: `SimIota.Res`). -/
  Res : Term → Prop
  /-- A side condition on a term related at a function type (λ□: closed). -/
  FnOK : Term → Prop
  /-- The application judgement: `f x` evaluates to `v`. -/
  App : Term → Term → Term → Prop
  /-- The relation at a data type. -/
  VData : Term → Val → Prop
  /-- The constructor case, given the relation of the fields. -/
  VCtor : Name → (List Term → List Val → Prop) → Term → Val → Prop
  /-- A side condition on a constructor field at its type. -/
  FieldOK : FTy → Term → Prop

mutual
/-- **The typed closure relation.** At a data type `VData` (with the run-time type when one is
given); at `a ⇒ b` a term `f` with `FnOK f` and an LCNF value `w` are related when every
admissible argument related at `a` gives, for every admissible result `v` of `f x`, a result of
`applyVal` related at `b`; at a constructor type the constructor case of the IR with the fields
related type by type. Counterpart: CertiRocq `preord_val` (`Vfun` case) and `cc_approx_val`. -/
def LRelU (I : CloIR) : FTy → I.Term → Val → Prop
  | .data none, e, w => I.VData e w
  | .data (some t), e, w => I.VData e w ∧ HasTy t w
  | .arr a b, f, w => I.FnOK f ∧ ∀ x u, I.Res x → LRelU I a x u →
      ∀ v, I.App f x v → I.Res v → ∃ n r, applyVal I.P n w (List.cons u List.nil) = .ok r ∧ LRelU I b v r
  | .ctor c fs, e, w => I.VCtor c (fun as ws => LRelUF I fs as ws) e w
/-- Fields related type by type. -/
def LRelUF (I : CloIR) : List FTy → List I.Term → List Val → Prop
  | [], [], [] => True
  | t :: ts, a :: as, w :: ws => I.FieldOK t a ∧ LRelU I t a w ∧ LRelUF I ts as ws
  | _, _, _ => False
end

/-! ## The two instances -/

/-- Kernel terms evaluated by `SrcEval`: the left-hand side of `LRel`. -/
def kernelIR (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : CloIR where
  Term := Expr
  P := P
  Res := SimIota.Res σ C
  FnOK _ := True
  App f x v := SrcEval σ C (.app f x) v
  VData := VRel σ
  VCtor c R e w := ∃ (cv : ConstructorVal) (us : List Level) (ps as : List Expr) (ws : List Val),
      findDecl σ.decls c = some (.ctorInfo cv) ∧ σ.propInd cv.induct = false ∧
      P.ctor? c = some (cv.numParams, cv.numFields) ∧ c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ ∧
      ps.length = cv.numParams ∧ as.length = cv.numFields ∧ (∀ a ∈ ps, SimIota.Res σ C a) ∧
      e = mkAppN (.const c us) (ps ++ as).toArray ∧
      w = .ctor c (List.replicate cv.numParams .erased ++ ws) ∧ R as ws
  FieldOK t a := SimIota.Res σ C a ∧ LamOK t a

/-- λ□ terms evaluated by `LBEval`: the left-hand side of `LRelE` (no constructor case:
`LRelE` is `False` at `FTy.ctor`). -/
def lboxIR (T : KlSim.Tab) : CloIR where
  Term := LBTerm
  P := T.P
  Res _ := True
  FnOK f := closedn 0 f = true
  App f x r := LBEval defaultFlags T.lenv (.app f x) r
  VData := KlSim.VRelE T
  VCtor _ _ _ _ := False
  FieldOK _ _ := True

/-- The statement that `LRel` is `LRelU` at the kernel IR. -/
def LRel_iff_LRelU_Stmt : Prop :=
  ∀ (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (t : FTy) (e : Expr) (w : Val),
    LRel σ C P t e w ↔ LRelU (kernelIR σ C P) t e w

/-- The statement that `LRelE` is `LRelU` at the λ□ IR. -/
def LRelE_iff_LRelU_Stmt : Prop :=
  ∀ (T : KlSim.Tab) (t : FTy) (e : LBTerm) (w : Val),
    KlSim.LRelE T t e w ↔ LRelU (lboxIR T) t e w

/-! ## `FSem` with `LRelU` -/

/-- `FRel` with `LRelU`: each function-typed variable of `Φ` is bound to a value related to its
kernel λ at its type. -/
def FRelU (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (Φ : List (FVarId × FTy × Expr))
    (ρ : Env) : Prop :=
  ∀ f t lam, (f, t, lam) ∈ Φ → KVal σ C t lam ∧
    ∃ fv, ρ.find? f = some fv ∧ LRelU (kernelIR σ C P) t lam fv

/-- `FSem` with `FRelU` in place of `FRel`. -/
def FSemU (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Expr)) (N : List FVarId) (R : RCtx) (e : Expr) (c : Code .pure) :
    Prop :=
  ∀ (θ : List (FVarId × Expr)) (ρ : Env) (B : Nat) (v : Expr), NatEnv N ρ → Total.TyEnv R.ty ρ →
    SubstRel σ C θ ρ → SzOK R θ B → H B → FRelU σ C P Φ ρ → Fresh ρ c →
    SrcEval σ C (substF (phiSubst Φ ++ θ) 0 e) v → ∃ n w, evalCode P n ρ c = .ok w ∧ VRel σ v w

/-- The statement of `fchkR_sound` for `LRelU`. -/
def fchkR_soundU_Stmt : Prop :=
  ∀ (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog), CtorsWF σ → NatOK σ P →
    ∀ (rec : Q → Bool), (∀ q, rec q = true → q.holds σ C P) → ∀ (ctx : FCtx),
    (∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True)) →
    ∀ (n : Nat) (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr)
      (c : Code .pure) (Φ : List (FVarId × FTy × Expr)), shapeOf Φ = Ft → (Ft.map (·.1)).Nodup →
      fchkR σ P rec ctx n Ft N R e c = true → FSemU σ C P (ctx.H σ C P) Φ N R e c

/-! ## The grammar of the closure checker -/

/-- The type of a local function or of the function-typed variable applied to `k` data
arguments. -/
abbrev dataArrs (k : Nat) : FTy := FTy.arrs (List.replicate k (.data none)) (.data none)

mutual
/-- **The closure grammar.** `CloGrammar σ P rec ctx n Ft N R e c`: the kernel term `e` and the
LCNF code `c` (with function-typed variables `Ft`) have the shape of a case of `fchkR` at every
node of depth below `n`, with the leaf checks of the case holding. Counterpart: MetaRocq's safe
checker proves its type inference complete for the typing judgement; CertiRocq has no checker.
The leaf checks are those of `fchkR`; what the grammar fixes is the recursion: which sub-terms
are checked, in which context.

The constructors: `ret`, `appVar`, `call`,
`cases`, `fn`, `conv`, `unreach`, `inl`, `zetaApp`, `zetaCall` (`fchk`'s cases with join points,
`⊥` and kernel `let`s), `pap` and `over` (partial application and over-application of a variable
at `data ⇒ … ⇒ data`, `FunPap`), `funG` (a local function whose body returns at a run-time type
synthesised by `fchkRT`, sound by `fsem_funG`), `funH` (a local function with parameters at the
run-time types of their Lean types, functions among them, its body checked under `FRelH` by
`fchkH`, sound by `fsem_funH`). Completeness of `fchkR` on the grammar is stated as
`fchkR_complete_Stmt`. -/
inductive CloGrammar (σ : EvalEnv) (P : Prog) (rec : Q → Bool) (ctx : FCtx) :
    Nat → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Prop
  /-- `return x`: the code relation's oracle accepts the variable. -/
  | ret {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {x : FVarId} : R.self = none → noFt Ft e = true → rec (.code N R List.nil e (.return x)) = true →
      CloGrammar σ P rec ctx (n + 1) Ft N R e (.return x)
  /-- `let r := f y₁ … yₖ` with `f` a function-typed variable (full or partial application). -/
  | appVar {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {d : LetDecl .pure} {k : Code .pure} {f : FVarId} {args : Array (Arg .pure)}
      {ys : List FVarId} {a e' : Expr} :
      d.value = .fvar f args → Init.argVars? args = some ys →
      Ft.any (fun p => p.1 == f && ftyEq p.2 (FTy.arrs (ys.map fun _ => .data none) (.data none))) = true →
      ys.all (fun y => !inFt Ft y) = true →
      splitFind σ d.fvarId (appTgtN f ys) e = some (a, e') →
      CloGrammar σ P rec ctx n Ft N R e' k → CloGrammar σ P rec ctx (n + 1) Ft N R e (.let d k)
  /-- `let r := g y₁ … yₖ` with `g` a constant (a declaration, a constructor; `k = 0` allowed). -/
  | call {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {d : LetDecl .pure} {k : Code .pure} {g : Name} {us0 us : List Level}
      {args : Array (Arg .pure)} {hp : Purity.pure = Purity.pure} {ys : List FVarId} {a e' : Expr} {h0 : Name} :
      d.value = .const g us0 args hp → Init.argVars? args = some ys →
      splitFind σ d.fvarId (callTgt g ys) e = some (a, e') → headOf a = some (h0, us) →
      spineOKR σ g us ys.length = true → callSrc rec ctx Ft R g us ys = true →
      CloGrammar σ P rec ctx n Ft N R e' k → CloGrammar σ P rec ctx (n + 1) Ft N R e (.let d k)
  /-- `cases` against a `casesOn` spine: each alternative in the grammar, or a nullary alternative
  that returns the discriminant. -/
  | cases {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {cs : Cases .pure} {c0 : Name} {us : List Level} {dv : DefinitionVal}
      {iv : InductiveVal} {x : FVarId} :
      headOf e = some (c0, us) → findDecl σ.decls c0 = some (.defnInfo dv) → σ.casesOn? c0 = some iv →
      ((argsOf e).length == casesArity iv) = true →
      (casesSortLevel iv us).all (fun l => !EvidentZero l) = true →
      (iv.name != ``Nat) = true → σ.propInd iv.name = false →
      Front.Lcnf.Ex3.ctorsInB σ.decls iv.name iv.ctors = true →
      iv.ctors.all (Front.Lcnf.Ex9.casesSideB σ P iv (argsOf e) cs List.nil false) = true →
      (argsOf e)[casesMajor iv]? = some (.fvar x) → x = cs.discr → inFt Ft x = false →
      (∀ k ∈ iv.ctors, CloAlt σ P rec ctx n Ft N R x e cs iv k) →
      CloGrammar σ P rec ctx (n + 1) Ft N R e (.cases cs)
  /-- A local function `fun f ys := b; k` against the kernel λ at the first λ argument of a spine. -/
  | fn {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = Purity.pure}
      {g : Name} {us : List Level} {i : Nat} {lam : Expr} :
      R.self = none → inFt Ft d.fvarId = false → (funParams d).isEmpty = false →
      (funParams d).Nodup → headOf e = some (g, us) → firstIdx isLamB (argsOf e) = some i →
      (argsOf e)[i]? = some lam → (funParams d).length ≤ lamArity lam →
      (funParams d).all (fun y => !fvOcc y lam) = true → noFt Ft lam = true →
      (argsOf e).all (fun b => !fvOcc d.fvarId b) = true →
      rec (.code N R List.nil (betaN lam ((funParams d).map .fvar)) d.value) = true →
      CloGrammar σ P rec ctx n
        ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none)) :: Ft)
        N R (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k →
      CloGrammar σ P rec ctx (n + 1) Ft N R e (.fun d k hp)
  /-- A conversion step of the kernel term. -/
  | conv {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e e' : Expr} {c : Code .pure} : convStep σ e = some e' → CloGrammar σ P rec ctx n Ft N R e' c →
      CloGrammar σ P rec ctx (n + 1) Ft N R e c
  /-- `⊥` against a kernel term without a value. -/
  | unreach {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {ty : Expr} : noValHead σ 4 e = true →
      CloGrammar σ P rec ctx (n + 1) Ft N R e (.unreach ty)
  /-- Join points and local functions that `inl` inlines (code other than `fun` and `⊥`). -/
  | inl {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {c c' : Code .pure} : (∀ d k h, c ≠ .fun d k h) → (∀ ty, c ≠ .unreach ty) →
      Init.inl List.nil c = some c' → CloGrammar σ P rec ctx n Ft N R e c' →
      CloGrammar σ P rec ctx (n + 1) Ft N R e c
  /-- A kernel `let` against the application of a function-typed variable. -/
  | zetaApp {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {nm : Name} {T v b : Expr} {nd : Bool} {d : LetDecl .pure} {k : Code .pure}
      {f : FVarId} {args : Array (Arg .pure)} {ys : List FVarId} :
      fvOcc d.fvarId b = false → d.value = .fvar f args → Init.argVars? args = some ys →
      Ft.any (fun p => p.1 == f && ftyEq p.2 (FTy.arrs (ys.map fun _ => .data none) (.data none))) = true →
      ys.all (fun y => !inFt Ft y) = true → appTgtN f ys v = true →
      CloGrammar σ P rec ctx n Ft N R (b.instantiate1' (.fvar d.fvarId)) k →
      CloGrammar σ P rec ctx (n + 1) Ft N R (.letE nm T v b nd) (.let d k)
  /-- A kernel `let` against a call of a constant. -/
  | zetaCall {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {nm : Name} {T v b : Expr} {nd : Bool} {d : LetDecl .pure} {k : Code .pure}
      {g : Name} {us0 us : List Level} {args : Array (Arg .pure)} {hp : Purity.pure = Purity.pure}
      {ys : List FVarId} {h0 : Name} :
      fvOcc d.fvarId b = false → d.value = .const g us0 args hp → Init.argVars? args = some ys →
      callTgt g ys v = true → headOf v = some (h0, us) → spineOKR σ g us ys.length = true →
      callSrc rec ctx Ft R g us ys = true →
      CloGrammar σ P rec ctx n Ft N R (b.instantiate1' (.fvar d.fvarId)) k →
      CloGrammar σ P rec ctx (n + 1) Ft N R (.letE nm T v b nd) (.let d k)
  /-- `let r := f y₁ … yⱼ` with `f` at `data ⇒ … ⇒ data` with `m + j` arrows, `m > 0` (partial
  application): `r` enters `Ft` at the remaining `data ⇒ … ⇒ data`. -/
  | pap {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {d : LetDecl .pure} {k : Code .pure} {f : FVarId} {args : Array (Arg .pure)}
      {ys : List FVarId} {a e' : Expr} {m : Nat} :
      d.value = .fvar f args → Init.argVars? args = some ys →
      LcnfProof.Init.FunPap.papRest Ft f ys.length = some m →
      ys.isEmpty = false → ys.all (fun y => !inFt Ft y) = true → inFt Ft d.fvarId = false →
      splitFind σ d.fvarId (appTgtN f ys) e = some (a, e') →
      CloGrammar σ P rec ctx n ((d.fvarId, FTy.arrs (List.replicate m (.data none)) (.data none)) :: Ft) N R e' k →
      CloGrammar σ P rec ctx (n + 1) Ft N R e (.let d k)
  /-- `let r := f y₁ … yⱼ` with `f` at `data ⇒ … ⇒ data ⇒ t` (`j` data arrows), `t` an arrow
  type (over-application of the data arguments): `r` enters `Ft` at `t`. -/
  | over {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {d : LetDecl .pure} {k : Code .pure} {f : FVarId} {args : Array (Arg .pure)}
      {ys : List FVarId} {a e' : Expr} {p : FVarId × FTy} {t : FTy} :
      d.value = .fvar f args → Init.argVars? args = some ys →
      Ft.find? (fun p => p.1 == f) = some p → LcnfProof.Init.FunPap.overRest ys.length p.2 = some t →
      ys.isEmpty = false → ys.all (fun y => !inFt Ft y) = true → inFt Ft d.fvarId = false →
      splitFind σ d.fvarId (appTgtN f ys) e = some (a, e') →
      CloGrammar σ P rec ctx n ((d.fvarId, t) :: Ft) N R e' k →
      CloGrammar σ P rec ctx (n + 1) Ft N R e (.let d k)

  /-- A local function whose body returns at the run-time type `t` that `fchkRT` synthesises
  (`LcnfProof/Init/FunChkRT.lean`; a leaf check, as `rec` is for `fn`): the closure enters `Ft`
  at `data ⇒ … ⇒ data ⇒ t`. -/
  | funG {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = Purity.pure}
      {g : Name} {us : List Level} {i : Nat} {lam : Expr} {t : FTy} :
      inFt Ft d.fvarId = false → (funParams d).isEmpty = false → (funParams d).Nodup →
      (funParams d).all (fun y => !inFt Ft y) = true →
      headOf e = some (g, us) → firstIdx isLamB (argsOf e) = some i →
      (argsOf e)[i]? = some lam → (funParams d).all (fun y => !fvOcc y lam) = true →
      (argsOf e).all (fun b => !fvOcc d.fvarId b) = true →
      LcnfProof.Init.FunChkRT.fchkRT σ P rec ctx n Ft N R
        (betaN lam ((funParams d).map .fvar)) d.value = some t →
      (funParams d).length + arrArity t ≤ lamArity lam →
      CloGrammar σ P rec ctx n
        ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) t) :: Ft)
        N R (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k →
      CloGrammar σ P rec ctx (n + 1) Ft N R e (.fun d k hp)

  /-- A local function with parameters at the run-time types of their Lean types (`parTys`;
  functions among them), its body checked under `FRelH` by `fchkH`
  (`LcnfProof/Init/FunChkH.lean`; a leaf check) with every parameter in `Ft`: the closure enters
  `Ft` at `a₁ ⇒ … ⇒ aₖ ⇒ t`. -/
  | funH {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = Purity.pure}
      {g : Name} {us : List Level} {i : Nat} {lam : Expr} {t : FTy} :
      inFt Ft d.fvarId = false → (funParams d).isEmpty = false → (funParams d).Nodup →
      (funParams d).all (fun y => !inFt Ft y) = true →
      headOf e = some (g, us) → firstIdx isLamB (argsOf e) = some i →
      (argsOf e)[i]? = some lam → (funParams d).all (fun y => !fvOcc y lam) = true →
      (argsOf e).all (fun b => !fvOcc d.fvarId b) = true →
      LcnfProof.Init.FunChkH.fchkH σ P rec ctx n
        (((funParams d).zip (LcnfProof.Init.FunChkH.parTys d)).reverse ++ Ft) N R
        (betaN lam ((funParams d).map .fvar)) d.value = some t →
      (funParams d).length + arrArity t ≤ lamArity lam →
      CloGrammar σ P rec ctx n
        ((d.fvarId, FTy.arrs (LcnfProof.Init.FunChkH.parTys d) t) :: Ft)
        N R (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k →
      CloGrammar σ P rec ctx (n + 1) Ft N R e (.fun d k hp)

/-- An alternative of a `cases` in the grammar: the minor premise of constructor `k` and the
alternative's code in the grammar (`rec`), or a nullary alternative that returns the
discriminant (`ret`). -/
inductive CloAlt (σ : EvalEnv) (P : Prog) (rec : Q → Bool) (ctx : FCtx) :
    Nat → List (FVarId × FTy) → List FVarId → RCtx → FVarId → Expr → Cases .pure → InductiveVal →
      Name → Prop
  | sub {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {x : FVarId} {e : Expr}
      {cs : Cases .pure} {iv : InductiveVal} {k : Name} {cv : ConstructorVal} {minor : Expr}
      {ps : List FVarId} {code : Code .pure} :
      findDecl σ.decls k = some (.ctorInfo cv) →
      (argsOf e)[casesMajor iv + 1 + cv.cidx]? = some minor →
      altFor cs.alts.toList k = some (ps, code) →
      CloGrammar σ P rec ctx n Ft N (R.ext (.fvar x) ps) (betaN minor (ps.map .fvar)) code →
      CloAlt σ P rec ctx n Ft N R x e cs iv k
  | ret {n : Nat} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {x : FVarId} {e : Expr}
      {cs : Cases .pure} {iv : InductiveVal} {k : Name} {cv : ConstructorVal} {minor : Expr}
      {ps : List FVarId} {code : Code .pure} :
      findDecl σ.decls k = some (.ctorInfo cv) →
      (argsOf e)[casesMajor iv + 1 + cv.cidx]? = some minor →
      altFor cs.alts.toList k = some (ps, code) →
      retB code x = true → ps = List.nil → valParams σ iv.name = false →
      nullaryB σ k cv.numParams minor = true →
      CloAlt σ P rec ctx n Ft N R x e cs iv k
end

/-- **The statement of completeness of `fchkR` on the grammar.** -/
def fchkR_complete_Stmt : Prop :=
  ∀ (σ : EvalEnv) (P : Prog) (rec : Q → Bool) (ctx : FCtx) (n : Nat) (Ft : List (FVarId × FTy))
    (N : List FVarId) (R : RCtx) (e : Expr) (c : Code .pure),
    CloGrammar σ P rec ctx n Ft N R e c → fchkR σ P rec ctx n Ft N R e c = true

/-! ## First-order types -/

mutual
/-- First-order run-time types: no function type, also not inside a constructor's fields. -/
def FTy.FirstOrder : FTy → Prop
  | .data _ => True
  | .arr _ _ => False
  | .ctor _ fs => FTy.FirstOrderL fs
/-- `FirstOrder` field by field. -/
def FTy.FirstOrderL : List FTy → Prop
  | [] => True
  | t :: ts => FTy.FirstOrder t ∧ FTy.FirstOrderL ts
end

/-- The statement that on first-order types, `VRelC` at every index follows from `LRelU` at the
kernel IR. -/
def vrelC_of_LRelU_firstOrder_Stmt : Prop :=
  ∀ (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (t : FTy), FTy.FirstOrder t →
    ∀ (e : Expr) (w : Val), LRelU (kernelIR σ C P) t e w → ∀ k, Middle.LcnfInit.RootClo.VRelC σ C P k e w

end Middle.Feat.Clo
