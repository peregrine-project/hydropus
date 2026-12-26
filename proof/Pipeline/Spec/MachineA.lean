import Pipeline.Spec.Machine

/-!
# The source semantics `SrcEvalMA`

`SrcEvalMA` is the evaluation of Lean terms in the simulation theorem of the kernel front. It
differs from `SrcEvalM` (`Pipeline/Spec/Machine.lean`) in four points:

* `appCong` tests `¬ KernelFull (.app f' a')` on the value in place of the unevaluated
  application;
* the rule `kernelOp` also gives a value to the comparisons `Nat.decEq`, `Nat.decLt`, `Nat.decLe` on
  literals (`resExprA`);
* the rule `recProof`: the recursor of an inductive proposition with one constructor without
  fields, at a proof of an equation between literals that is not a constructor;
* the rule `kernelOpApp`: an application whose head evaluates to a table constant applied to
  literals, one argument short of the arity, and whose argument evaluates to a literal, evaluates
  to the result of the operation, as Lean's kernel reduces `Nat.add 1 2` whatever the syntax of
  the head.

Under `SrcEvalM`, `(id (Nat.add 1)) 2` evaluates to the stuck value `Nat.add 1 2`; under
`SrcEvalMA` it evaluates to `3`.

Counterpart: MetaRocq's `eval` (`P/PCUICWcbvEval.v`), with MetaRocq's `eval_app_cong` (`:311`) and
`eval_prim`; CertiRocq applies a primitive with a realizer (CertiRocq's `wcbvEval` on `TPrim`, in
its directory `LambdaBoxMut`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF)

namespace EraseProof.Machine

/-! ## The value of a comparison on literals

In Lean `Nat.decEq n m`, `Nat.decLe n m` and `Nat.decLt n m` unfold to `Decidable.intro b h` at the
proposition `n = m`, `n ≤ m`, `n + 1 ≤ m`, with `b` the kernel operation `Nat.beq n m`,
`Nat.ble n m`, `Nat.ble (n + 1) m` and `h` a proof of `Bool.Reflects b p`. On literals `b` is a
constructor of `Bool` by the kernel's literal rule, so the comparison is definitionally equal to
`Decidable.intro (true or false) h`. The source semantics gives this constructor value. It writes the
proof `h` as the second field of the comparison itself: any two proofs of `h`'s statement are
definitionally equal, and this one mentions no declaration outside the closure (the closure does not
read the definition of a realised operation). -/

/-- The constant `n` occurs in the term (also as the structure of a projection). -/
def mentions (n : Name) : Lean.Expr → Bool
  | .const c _ => c == n
  | .app f a => mentions n f || mentions n a
  | .lam _ t b _ => mentions n t || mentions n b
  | .forallE _ t b _ => mentions n t || mentions n b
  | .letE _ t v b _ => mentions n t || mentions n v || mentions n b
  | .mdata _ e => mentions n e
  | .proj S _ e => S == n || mentions n e
  | _ => false

/-- A comparison of the table: the operation, the inductive proposition it decides, and the
definitions through which its type refers to that proposition. -/
structure DecOp where
  op : Name
  head : Name
  path : List Name

/-- The comparisons of the kernel table. -/
def decOps : List DecOp :=
  [⟨``Nat.decEq, ``Eq, List.nil⟩, ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩,
    ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩]

/-- The comparison named `c`. -/
def decOp? (c : Name) : Option DecOp := decOps.find? (·.op == c)

/-- The proposition that the comparison `c` decides at `a` and `b`, with `a'` for the successor of
`a`. -/
def decProp (c : Name) (a a' b : Lean.Expr) : Lean.Expr :=
  if c == ``Nat.decEq then
    mkAppN (.const ``Eq [.succ .zero]) ([.const ``Nat List.nil, a, b] : List Lean.Expr).toArray
  else mkAppN (.const ``Nat.le List.nil)
    ([if c == ``Nat.decLt then a' else a, b] : List Lean.Expr).toArray

/-- The comparison `c a b` (the comparisons have no universe parameters). -/
def decApp (c : Name) (a b : Lean.Expr) : Lean.Expr :=
  mkAppN (.const c List.nil) ([a, b] : List Lean.Expr).toArray

/-- The proof field of the comparison `c a b`. -/
def decPf (c : Name) (a b : Lean.Expr) : Lean.Expr := .proj ``Decidable 1 (decApp c a b)

/-- The constructor form of the comparison `c a b`: `Decidable.intro` at the proposition, the
`Bool` `d` and the second field of the comparison. -/
def decE (c : Name) (a a' b d : Lean.Expr) : Lean.Expr :=
  mkAppN (.const ``Decidable.intro List.nil)
    ([decProp c a a' b, d, decPf c a b] : List Lean.Expr).toArray

/-- The constructor of `Bool`. -/
def boolE (b : Bool) : Lean.Expr := .const (if b then ``Bool.true else ``Bool.false) List.nil

/-- The value of the comparison `c` on the literals `x`, `y` with the result `b`. -/
def decV (c : Name) (x y : Nat) (b : Bool) : Lean.Expr :=
  decE c (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y)) (boolE b)

/-- `h` occurs in `e` through the given definitions, each unfolded by the evaluation. -/
def viaB (σ : EvalEnv) (h : Name) : List Name → Lean.Expr → Bool
  | [], e => mentions h e
  | i :: is, e => mentions i e && match findDecl σ.decls i with
    | some (.defnInfo d) =>
      !σ.axiomatized (.defnInfo d) && (σ.casesOn? i).isNone && viaB σ h is d.value
    | _ => false

/-- **The declarations that the value of a comparison names**: the operation is declared, its type
refers to `Decidable`, `Nat` and the proposition; `Decidable` is a structure with the constructor
`Decidable.intro` of one parameter and two fields; `Nat` and the proposition are atoms (inductive
types). It holds in every environment that contains Lean's definitions; it is tested on the
declarations so that the value exists in the closure of a program that names the operation. -/
def decDeclB (σ : EvalEnv) (o : DecOp) : Bool :=
  (match findDecl σ.decls o.op with
    | some ci => mentions ``Decidable ci.type && mentions ``Nat ci.type && viaB σ o.head o.path ci.type
    | none => false) &&
  (match findDecl σ.decls ``Decidable with
    | some (.inductInfo iv) => iv.all == [``Decidable] && iv.ctors.contains ``Decidable.intro
    | _ => false) &&
  (match findDecl σ.decls ``Decidable.intro with
    | some (.ctorInfo cv) => cv.induct == ``Decidable && cv.cidx == 0 && cv.numParams == 1 &&
        cv.numFields == 2
    | _ => false) &&
  σ.isAtom ``Nat && σ.isAtom o.head

/-- The value of a `Decidable` result of the table operation `c.{us}` on the literals `xs`. -/
def decVal (σ : EvalEnv) (c : Name) (us : List Level) (xs : List Nat) (b : Bool) : Option Lean.Expr :=
  match decOp? c, us, xs with
  | some o, [], [x, y] => if decDeclB σ o then some (decV c x y b) else none
  | _, _, _ => none

/-- **The source value of a result of the table operation `c.{us}` on the literals `xs`**: a literal,
a `Bool` constructor (`resExpr`), or the constructor of `Decidable` (`decVal`). -/
def resExprA (σ : EvalEnv) (c : Name) (us : List Level) (xs : List Nat) : NatRes → Option Lean.Expr
  | .nat n => resExpr (.nat n)
  | .bool b => resExpr (.bool b)
  | .dec b => decVal σ c us xs b

/-- A result of `resExprA` is one of `resExpr` or the value of a comparison. -/
theorem resExprA_cases {σ : EvalEnv} {c : Name} {us : List Level} {xs : List Nat} {r : NatRes}
    {v : Lean.Expr} (h : resExprA σ c us xs r = some v) :
    resExpr r = some v ∨ ∃ b o x y, r = .dec b ∧ decOp? c = some o ∧ us = [] ∧ xs = [x, y] ∧
      decDeclB σ o = true ∧ v = decV c x y b := by
  cases r with
  | nat n => exact .inl h
  | bool b => exact .inl h
  | dec b =>
    right
    simp only [resExprA, decVal] at h
    split at h
    · rename_i o x y ho
      split at h
      · rename_i hd; cases h; exact ⟨b, o, x, y, rfl, ho, rfl, rfl, hd, rfl⟩
      · cases h
    · cases h

/-- A result of `resExpr` is one of `resExprA`. -/
theorem resExprA_of {σ : EvalEnv} {c : Name} {us : List Level} {xs : List Nat} {r : NatRes}
    {v : Lean.Expr} (h : resExpr r = some v) : resExprA σ c us xs r = some v := by
  cases r with
  | nat n => exact h
  | bool b => exact h
  | dec b => cases h

/-- The comparisons of the table have two arguments and a `Decidable` result, and their names and
propositions are those of `decOps`. -/
theorem decOp?_spec {c : Name} {o : DecOp} (h : decOp? c = some o) : o ∈ decOps ∧ o.op = c := by
  unfold decOp? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- What `decDeclB` tests, as propositions. -/
theorem decDeclB_spec {σ : EvalEnv} {o : DecOp} (h : decDeclB σ o = true) :
    (∃ ci, findDecl σ.decls o.op = some ci ∧ mentions ``Decidable ci.type = true ∧
      mentions ``Nat ci.type = true ∧ viaB σ o.head o.path ci.type = true) ∧
    (∃ iv, findDecl σ.decls ``Decidable = some (.inductInfo iv) ∧ iv.all = [``Decidable] ∧
      ``Decidable.intro ∈ iv.ctors) ∧
    (∃ cv, findDecl σ.decls ``Decidable.intro = some (.ctorInfo cv) ∧ cv.induct = ``Decidable ∧
      cv.cidx = 0 ∧ cv.numParams = 1 ∧ cv.numFields = 2) ∧
    σ.isAtom ``Nat = true ∧ σ.isAtom o.head = true := by
  simp only [decDeclB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, ?_, ?_, h4, h5⟩
  · split at h1
    · rename_i ci hci
      simp only [Bool.and_eq_true] at h1
      exact ⟨ci, hci, h1.1.1, h1.1.2, h1.2⟩
    · cases h1
  · split at h2
    · rename_i iv hiv
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h2
      exact ⟨iv, hiv, h2.1, h2.2⟩
    · cases h2
  · split at h3
    · rename_i cv hcv
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      exact ⟨cv, hcv, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩
    · cases h3

/-- The λ□ inductive of `Decidable`. -/
theorem decDeclB_indId {σ : EvalEnv} {o : DecOp} (h : decDeclB σ o = true) :
    IndIdOf σ ``Decidable = some decInd := by
  obtain ⟨-, ⟨iv, hiv, hall, -⟩, -⟩ := decDeclB_spec h
  unfold IndIdOf
  rw [hiv]
  simp [hall, blockKername, decInd]

/-- **The per-operation lemma of the comparisons** (`KernelOpsDefeq` for the results that
`resExprA` adds), at the comparisons that `σ` declares: `Decidable` is not a proposition; a
comparison on literals is definitionally equal to its value (`defeq`), of which the proposition is a
type and the second field a proof (`prop`, `pf`: both are erased to `□`). Counterpart: none. -/
structure DecOpsOK {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) : Prop where
  np : ∀ c o, decOp? c = some o → decDeclB σ o = true → ¬ PropInductive E B ``Decidable
  defeq : ∀ {c : Name} {o : DecOp} {op : NatOp} {x y : Nat} {b : Bool}
    {t T : Metalean.Expr ζ lps.length 0}, decOp? c = some o → decDeclB σ o = true →
    kernelOp? c = some op → op.f ([x, y]) = .dec b →
    TrM E B lps .nil [] (decApp c (.lit (.natVal x)) (.lit (.natVal y))) t → E[.nil] ⊢ t : T →
    ∃ t', TrM E B lps .nil [] (decV c x y b) t' ∧ E[.nil] ⊢ t ≡ t' : T
  prop : ∀ {c : Name} {o : DecOp} (x y : Nat), decOp? c = some o → decDeclB σ o = true →
    ErasableS E B lps .nil [] (decProp c (.lit (.natVal x)) (.lit (.natVal (x + 1)))
      (.lit (.natVal y)))
  pf : ∀ {c : Name} {o : DecOp} (x y : Nat), decOp? c = some o → decDeclB σ o = true →
    ErasableS E B lps .nil [] (decPf c (.lit (.natVal x)) (.lit (.natVal y)))

/-- An equation `m = n` between `Nat` literals, the statement of the proof that a `match` on literals leaves in
the branch of a literal. -/
def litEqB : Lean.Expr → Bool
  | .app (.app (.app (.const c _) (.const _ _)) (.lit (.natVal _))) (.lit (.natVal _)) => c == ``Eq
  | _ => false

/-- **The source semantics of the proved simulation**: `SrcEvalM` with `appCong` testing
`KernelFull` on the value, the values `resExprA` of the comparisons, and the rules `recProof` and
`kernelOpApp`. Counterpart: MetaRocq's `eval` (`P/PCUICWcbvEval.v`). The names `eval_…` in the
comments of the rules are MetaRocq's, and the line numbers without a file name are those of
`P/PCUICWcbvEval.v`. -/
inductive SrcEvalMA (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) : Lean.Expr → Lean.Expr → Prop
  /-- `eval_beta` (`MR P/PCUICWcbvEval.v:234`). -/
  | beta : ¬ ShortSpine σ (.app f a) → SrcEvalMA σ C f (.lam n A b bi) → SrcEvalMA σ C a a' →
      SrcEvalMA σ C (b.instantiate1' a') v → SrcEvalMA σ C (.app f a) v
  /-- `eval_zeta` (`:241`). -/
  | zeta : SrcEvalMA σ C val val' → SrcEvalMA σ C (b.instantiate1' val') v →
      SrcEvalMA σ C (.letE n T val b nd) v
  /-- `eval_delta` (`:247`). -/
  | delta : kernelOp? c = none → σ.unfold? c = some (ci, body) →
      SrcEvalMA σ C (Pure.instLevels ci.levelParams us body) v → SrcEvalMA σ C (.const c us) v
  /-- A recursive definition, not a recognized `casesOn`, that the configuration
  erases through its compiled pre-definition `pre` (`EvalEnv.recPre?`), applied to as many
  arguments as `pre` has leading λs
  (at least one): the arguments evaluate to `vs`, the application of the constant to `vs` is
  convertible to that of `pre` (`C`; `SrcConv` in the statements), and the latter evaluates to
  `v`. Lean's code generator runs the definition so (`addAndCompilePartialRec`,
  `Lean/Elab/PreDefinition/Basic.lean:280`), and λ□ unfolds the emitted fixpoint at the first
  argument (`eval_fix`, `MR P/PCUICWcbvEval.v:273`). -/
  | deltaRec {as vs : List Lean.Expr} : kernelOp? c = none → findDecl σ.decls c = some ci →
      ci.isDefinition = true →
      σ.casesOn? c = none → σ.isAtom c = false → σ.axiomatized ci = false →
      σ.recPre? ci = some pre → 0 < lamArity pre → as.length = lamArity pre →
      as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalMA σ C a v) →
      C (mkAppN (.const c us) vs.toArray)
        (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) →
      SrcEvalMA σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
      SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v
  /-- `eval_atom` on inductive types (MetaRocq's `tInd`) and propositional constants (`:331`). -/
  | constAtom : σ.isAtom c = true → SrcEvalMA σ C (.const c us) (.const c us)
  /-- A spine with an arity (`specialArity`) and missing arguments is its η-expansion, a
  λ. -/
  | eta {as : List Lean.Expr} : σ.etaSpine? c us as = some e' →
      SrcEvalMA σ C (mkAppN (.const c us) as.toArray) e'
  /-- `eval_construct` (`:303`): a saturated constructor spine evaluates its arguments. -/
  | ctor {as vs : List Lean.Expr} : findDecl σ.decls c = some (.ctorInfo cv) → cv.induct ≠ ``Nat →
      as.length = cv.numParams + cv.numFields → as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalMA σ C a v) →
      SrcEvalMA σ C (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray)
  /-- `eval_iota` (`:253`): a saturated recognized `casesOn`; the major evaluates to a constructor
  value; the alternative of its constructor is applied to its fields. -/
  | casesIota {as : List Lean.Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalMA σ C m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalMA σ C (mkAppN alt fs.toArray) v →
      SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v
  /-- `eval_iota` on a Nat literal major: `0` and `k+1`. -/
  | casesLitZero {as : List Lean.Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalMA σ C m (.lit (.natVal 0)) → as[casesMajor iv + 1]? = some alt → SrcEvalMA σ C alt v →
      SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v
  | casesLitSucc {as : List Lean.Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalMA σ C m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalMA σ C (.app alt (.lit (.natVal k))) v → SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v
  /-- `eval_iota` on a proof that is not a constructor (as λ□ `eval_iota_sing`,
  `MR E/EWcbvEval.v:162`, which the eraser applies at erasure time, `ErasesM.casesReduced`): a
  saturated recognized `casesOn` whose discriminant's sort is zero at its levels and whose inductive's
  only constructor `cn` has no field, on a major that evaluates to an atom spine (a theorem, an
  axiom, an opaque proof) whose declared statement is the type of `cn` at some parameters, continues
  with the alternative. Metalean: proof irrelevance at the statement makes the major `cn ps`, then
  ι. -/
  | casesProof {as ps : List Lean.Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalMA σ C m mv → AtomSpine σ mv →
      casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
      σ.spineType? mv = some st → ps.length = cv.numParams →
      piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st →
      as[casesMajor iv + 1]? = some alt → SrcEvalMA σ C alt v →
      SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v
  /-- `Quot.mk α r a` evaluates its element, the type and the relation unevaluated (as
  `eval_construct` on the quotient's constructor). -/
  | quotMk : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → SrcEvalMA σ C a a' →
      SrcEvalMA σ C (mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray) (mkAppN (.const c us) ([α, r, a'] : List Lean.Expr).toArray)
  /-- The quotient ι (Metalean's `quotIota`, `Syntax/Reduction.lean:74`: `Quot.lift f h (Quot.mk r a) ⤳ f
  a`) as `eval_beta`: `f` evaluates to a λ and `q` to `Quot.mk α' r' a`; the λ's body continues at
  the element `a`. The type, the relation, the result type and the compatibility proof are not
  evaluated. -/
  | quotLift : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      SrcEvalMA σ C f (.lam x A b bi) → SrcEvalMA σ C q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray) →
      findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
      SrcEvalMA σ C (b.instantiate1' a) v →
      SrcEvalMA σ C (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v
  /-- The recursor ι (Metalean's `WHRed.iota`, `Syntax/Reduction.lean:60`) under call by value, as the
  eraser's fixpoint computes it: a saturated recursor `T.rec` of a single inductive `T` without
  indices, whose induction hypotheses take no arguments (`recShape` of the recursor's type; a
  recursive field may precede other fields of its constructor), evaluates its minor premises and its
  major premise. The minor of a constructor whose induction hypotheses are not about its last
  fields is an atom (`SrcAtom`: Metalean permutes that constructor's fields and wraps its minor,
  Metalean's `Frontend.wrapCase`, so the minor itself is simulated without its typing). The major is a
  constructor value of `T`, a Nat literal read as its constructor form
(`natLitCtor`), and the value of its constructor's minor is
  applied to the fields and to the values `ihvs` of one induction hypothesis `T.rec ps ms mvs f` per
  recursive field `f` (`rfs`, in the order of the minor's induction hypotheses), at the values `mvs`
  of the minors. The induction hypotheses are evaluated before the minor is applied, as λ□
  evaluates the arguments of an application; the parameters and the motive are not
  evaluated. -/
  | recIota {ps ms mins mvs fs rfs ihvs : List Lean.Expr} : findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalMA σ C m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
        mi.ihs.map (fun h => (h.field, h.binders)) ≠
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
        SrcAtom m) →
      SrcEvalMA σ C maj mj → CtorValue σ T (natLitCtor mj) k fs → minors[k]? = some mi →
      mvs[k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalMA σ C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalMA σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalMA σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The recursor ι of a block: `T.rec` of a member `T` of a block of inductive types
  without indices (`T` at position `j` of `rv.all`), whose induction hypotheses take no arguments
  and are about the last fields, applied to parameters, motives, minors and a major premise that
  evaluates to a constructor value of `T` (its `k`-th constructor, whose minor premise follows those
  of the members before `T`). The induction hypothesis of a recursive field `f` into the member
  `m` is `T_m.rec ps ms mvs f`. The recursors of the block's members are declarations, of the same
  block, that read the same minor premises and motives, and the block's members have the same
  sort, as Lean's kernel generates them. For a block of one type it is `recIota`. -/
  | recIotaMut {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {ivs : List InductiveVal} {j : Nat} :
      findDecl σ.decls c = some (.recInfo rv) → T ∈ rv.all → c = mkRecName T →
      σ.recBlock? rv = some (ivs, cvs) → rv.numIndices = 0 → (∀ iv ∈ ivs, iv.numIndices = 0) →
      rv.all.idxOf? T = some j →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length) →
      (∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
        rv'.all = rv.all ∧
        recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
          some (motives, minors)) →
      (∀ iv ∈ ivs, ∀ iv' ∈ ivs,
        (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalMA σ C m mv) →
      SrcEvalMA σ C maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalMA σ C (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalMA σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalMA σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The recursor ι of a nested block: a recursor `c` of the `j`-th motive of a block
  whose first type `T₀` has auxiliary types (`numNested ≠ 0`; `c` is `T.rec` of a type `T` of the
  block or the recursor `T₀.rec_i` of an auxiliary type, `blockRecName`). The recursors of the
  block's motives (`blockRecs?`) have the same types of the block, counts and shape (`recShape`
  at the field counts of their rules, in order), no indices, and induction hypotheses without
  arguments about the last fields. Applied to parameters, motives, minors and a major premise,
  it evaluates the minors and the major; the major is a value of the constructor of the `k`-th
  rule of `c` (`RuleValue`, a constructor of the container for an auxiliary type), whose minor
  follows those of the rules of the recursors before `c`; the value of that minor is applied to
  the fields and to the values of the induction hypotheses, the hypothesis of a field into the
  motive `m` being the recursor of `m` applied to `ps ms mvs f`. As `recIotaMut`, with the
  constructors and field counts read from the recursors' rules (`RecursorRule`). -/
  | recIotaNested {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {rvs : List RecursorVal}
      {Ts : List Name} {j k : Nat} :
      findDecl σ.decls c = some (.recInfo rv) → rv.all = T₀ :: Ts → σ.indOf? T₀ = some iv₀ →
      iv₀.numNested ≠ 0 → rv.numMotives = rv.all.length + iv₀.numNested →
      σ.blockRecs? rv = some rvs → rvs[j]? = some rv →
      c = blockRecName rv.all j → rv.numIndices = 0 →
      (∀ r ∈ rvs, r.all = rv.all ∧ r.numParams = rv.numParams ∧ r.numMotives = rv.numMotives ∧
        r.numMinors = rv.numMinors ∧ r.numIndices = 0 ∧
        recShape r.numParams r.numMotives r.type ((rvs.flatMap (·.rules)).map (·.nfields)) =
          some (motives, minors)) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.numMotives) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalMA σ C m mv) →
      SrcEvalMA σ C maj mj → rv.rules[k]? = some rl → RuleValue σ rl mj fs →
      minors[((rvs.take j).map (·.rules.length)).sum + k]? = some mi →
      mvs[((rvs.take j).map (·.rules.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalMA σ C (mkAppN (.const (blockRecName rv.all h.member) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalMA σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalMA σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- **The recursor ι at a proof that is not a constructor** (`Eq.rec` at `Eq.symm …`, which Lean's
  `match` on literals leaves in the branch of a literal). A saturated recursor with indices of a single
  inductive in `Prop` (its sort is evidently zero at the recursor's levels), whose only constructor `cn` has no
  field and for which Lean's kernel uses K (`rv.k`), at a major premise that evaluates to an atom spine (a
  theorem, an axiom, an opaque proof) whose declared statement is an equation between `Nat` literals
  (`litEqB`) and is the type of `cn` at some parameters `qs`, continues with the minor premise. The indices are evaluated and their values dropped, as λ□ evaluates the
  arguments of a fixpoint; the parameters and the motive are not evaluated. The syntactic test on the statement
  stands for the kernel's conversion test between the major's type and the type of `cn` (`to_cnstr_when_K`,
  `src/kernel/inductive.h`). Metalean: proof irrelevance at the statement makes the major `cn qs`, then ι. -/
  | recProof {ps ms is iws qs : List Lean.Expr} : findDecl σ.decls c = some (.recInfo rv) →
      rv.k = true → rv.all = [T] → T ≠ ``Nat → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) →
      rv.numIndices ≠ 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, mi.ihs = []) →
      ps.length = rv.numParams → ms.length = rv.numMotives → rv.numMinors = 1 →
      is.length = rv.numIndices → is.length = iws.length →
      (∀ (i : Nat) a w, is[i]? = some a → iws[i]? = some w → SrcEvalMA σ C a w) →
      SrcEvalMA σ C maj mj → AtomSpine σ mj →
      casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] →
      findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
      σ.spineType? mj = some st → qs.length = cv.numParams →
      piInst qs (Pure.instLevels cv.levelParams vs cv.type) = some st → litEqB st = true →
      SrcEvalMA σ C m v →
      SrcEvalMA σ C (mkAppN (.const c us) (ps ++ ms ++ [m] ++ is ++ [maj]).toArray) v
  /-- `eval_proj` (`:264`). -/
  | proj : SrcEvalMA σ C e m → CtorValue σ S m 0 fs → fs[i]? = some a → SrcEvalMA σ C (.proj S i e) a
  /-- `eval_proj` on a proof that is not a constructor (λ□ `eval_proj_prop`, `MR E/EWcbvEval.v:238`):
  the projection of a `Prop` inductive out of a neutral proof is a neutral proof (`PropProj`). -/
  | projProp : σ.propInd S = true → SrcEvalMA σ C e m → (AtomSpine σ m ∨ PropProj σ m) →
      SrcEvalMA σ C (.proj S i e) (.proj S i m)
  /-- Nat literals are values (`eval_atom` on primitive values). -/
  | lit : SrcEvalMA σ C (.lit (.natVal k)) (.lit (.natVal k))
  /-- `eval_app_cong` (`:311`). -/
  | appCong : ¬ ShortSpine σ (.app f a) → ¬ KernelFull (.app f' a') → SrcEvalMA σ C f f' → ¬ BlocksCong σ f' → SrcEvalMA σ C a a' →
      SrcEvalMA σ C (.app f a) (.app f' a')
  /-- Metadata is transparent. -/
  | mdata : SrcEvalMA σ C e v → SrcEvalMA σ C (.mdata d e) v
  /-- `eval_atom` (`:331`) on λ, sort, Π. -/
  | atom : SrcAtom e → SrcEvalMA σ C e e

  /-- A constant of the kernel table (`kernelOp?`) is a value, as an axiom of the realizer in λ□
  (`LBEvalS.axConst`); it has no δ. -/
  | kernelConst : kernelOp? c = some op → SrcEvalMA σ C (.const c us) (.const c us)
  /-- **The kernel's literal rule** (Lean's kernel reduces the operations of `kernelOps` on
  literals, `Nat` acceleration in `src/kernel/type_checker.cpp`, `reduce_nat`): a saturated
  application of a table constant whose arguments evaluate to literals evaluates to the result of
  the operation (`resExprA`: a literal, a `Bool` constructor, or for the comparisons `Nat.decEq`,
  `Nat.decLt`, `Nat.decLe` the constructor of `Decidable` to which their definitions unfold). -/
  | kernelOp {as : List Lean.Expr} {xs : List Nat} : kernelOp? c = some op → as.length = op.ar →
      as.length = xs.length →
      (∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x → SrcEvalMA σ C a (.lit (.natVal x))) →
      resExprA σ c us xs (op.f xs) = some v → SrcEvalMA σ C (mkAppN (.const c us) as.toArray) v
  /-- `Nat.zero` is the literal `0` (the kernel's `Nat.zero ≡ 0`). -/
  | natZero : SrcEvalMA σ C (.const ``Nat.zero us) (.lit (.natVal 0))
  /-- `Nat.succ` on a literal is the next literal (the kernel's literal rule for `Nat.succ`). -/
  | natSucc : SrcEvalMA σ C a (.lit (.natVal k)) →
      SrcEvalMA σ C (.app (.const ``Nat.succ us) a) (.lit (.natVal (k + 1)))
  /-- **The kernel's literal rule at an application whose head evaluates to a partial table
  spine**: the head evaluates to a table constant applied to literals, one
  argument short of the operation's arity, and the argument to a literal; the application
  evaluates to the result of the operation, as Lean's kernel reduces `Nat.add 1 2` whatever the
  syntax of the head (`reduce_nat` after `whnf` of the head). -/
  | kernelOpApp {ys : List Nat} : ¬ ShortSpine σ (.app f a) → kernelOp? c = some op →
      ys.length + 1 = op.ar →
      SrcEvalMA σ C f (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray) →
      SrcEvalMA σ C a (.lit (.natVal x)) →
      resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x])) = some v →
      SrcEvalMA σ C (.app f a) v


end EraseProof.Machine
