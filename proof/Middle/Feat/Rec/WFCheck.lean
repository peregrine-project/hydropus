import LeanToLambdaBox.Erasure.Pure
import LcnfProof.ProgModel.LeanEq

/-!
# The per-program check that the kernel value is a fixpoint of the compiled body

A definition by well-founded recursion (`termination_by`) has a kernel value through
`WellFounded.fix` and a compiled body, the value of its `_unsafe_rec` companion (safety `partial`),
which the eraser reads through `preDef?` (`LeanToLambdaBox/Erasure/Pure.lean:535`) after
`renameUnsafeRec` and `inlineMacros`. Lean also adds the equation lemma `f.eq_def :
∀ xs, f xs = rhs`, proved through `WellFounded.fix_eq` and checked by the kernel. `eqDefB` checks
that `rhs` is the body of the renamed companion, binder by binder (`EqStmt`), up to binder names
and binder information, the non-dependency flag of `let`, metadata and proofs (`normLet`). Lean's
elaborator writes `have` in the equation where the companion has `let` (`Nat.bitwise`), and an
auxiliary theorem `f._proof_1 …` where the companion has the proof inline
(`Decidable.byContradiction …` in `Array.qsort.sort`, `And.intro …` in `qpartition.loop`):
`normLet` replaces every application spine headed by a theorem or by a constructor of an inductive
proposition of the view (`thmB`) by one mark. None of these changes a term's typing or its
definitional equalities: both terms are kernel-checked, a proof sits at a position whose expected
type is fixed by the equal context, and two proofs of one proposition are definitionally equal
(proof irrelevance). Terms are compared by the structural `exprEqL`
(`LcnfProof/ProgModel/LeanEq.lean`; `Expr`'s `BEq` is the opaque `Expr.eqv`).

Where it holds, the kernel value `f` is a fixpoint of the compiled body's functional by a
kernel-checked theorem: the hypothesis `IsFix` of `run_eq_of_fix` (`WFFix.lean`) for that definition, with
no assumption on `R` (the well-foundedness proof is inside `f.eq_def`). `eqDefB_sound` turns the
check into the statement `EqStmt`; `preDef?_eq_inline` relates the checked body to the
pre-definition the eraser emits (the same body after `inlineMacros`).

The check needs `f.eq_def` in the environment; Lean realizes it on demand
(`Meta.getUnfoldEqnFor?`), so a view without it fails the check (conservatively).
-/

open Lean Erasure
open EraseProof.ProgModel.Gen (exprEqL exprEqL_sound)

namespace Middle.Feat.Rec.WFCheck

/-- The type of an inductive proposition: a telescope ending in `Prop`. -/
def propArity : Expr → Bool
  | .forallE _ _ b _ => propArity b
  | .sort .zero => true
  | _ => false

/-- The head of a proof: a theorem of the view, or a constructor of an inductive proposition. -/
def thmB (view : EnvView) (c : Name) : Bool :=
  match view.find? c with
  | some (.thmInfo _) => true
  | some (.ctorInfo cv) =>
    match view.find? cv.induct with
    | some (.inductInfo iv) => propArity iv.type
    | _ => false
  | _ => false

/-- Whether the head of the application spine `e` is a constant satisfying `thm`. -/
def headThm (thm : Name → Bool) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => thm c
  | _ => false

/-- The mark that replaces a proof. -/
def proofMark : Expr := .const .anonymous []

/-- `e` with anonymous binders of default information, without the non-dependency flags of
`let` and without metadata, and with every application spine headed by a theorem or a constructor
of an inductive proposition (`thm`), a proof, replaced by `proofMark`. -/
def normLet (thm : Name → Bool) : Expr → Expr
  | e@(.app f a) => if headThm thm e then proofMark else .app (normLet thm f) (normLet thm a)
  | .const c us => if thm c then proofMark else .const c us
  | .lam _ t b _ => .lam .anonymous (normLet thm t) (normLet thm b) .default
  | .forallE _ t b _ => .forallE .anonymous (normLet thm t) (normLet thm b) .default
  | .letE _ t v b _ => .letE .anonymous (normLet thm t) (normLet thm v) (normLet thm b) false
  | .mdata _ e => normLet thm e
  | .proj S i e => .proj S i (normLet thm e)
  | e => e

/-- The number of leading λs. -/
def lamCount : Expr → Nat
  | .lam _ _ b _ => lamCount b + 1
  | _ => 0

/-- The bound variables `#(k-1) … #0`, the arguments of the definition under `k` binders. -/
def bvarsDesc : Nat → List Expr
  | 0 => []
  | k + 1 => .bvar k :: bvarsDesc k

/-- The statement of `eq_def` against a compiled body, as a relation: `EqStmt f k n ty body`
says that `ty` is `∀ x₁ … xₙ, @Eq T (f #(k+n-1) … #0) rhs`, with the binder types of `ty` those
of the leading λs of `body` and `rhs` its body, up to `normLet thm`; `k` counts the binders already
passed. -/
inductive EqStmt (thm : Name → Bool) (f : Expr) : Nat → Nat → Expr → Expr → Prop
  | bind {k n : Nat} {x y : Name} {A A' B b : Expr} {bi bi' : BinderInfo} :
      normLet thm A = normLet thm A' → EqStmt thm f (k + 1) n B b →
      EqStmt thm f k (n + 1) (.forallE x A B bi) (.lam y A' b bi')
  | eq {k : Nat} {u : List Level} {T rhs body : Expr} :
      normLet thm rhs = normLet thm body →
      EqStmt thm f k 0 (mkAppN (.const ``Eq u) #[T, mkAppN f (bvarsDesc k).toArray, rhs]) body

/-- The decision of `EqStmt`. -/
def eqStmtB (thm : Name → Bool) (f : Expr) (k : Nat) : Nat → Expr → Expr → Bool
  | n + 1, .forallE _ A B _, .lam _ A' b _ =>
      exprEqL (normLet thm A) (normLet thm A') && eqStmtB thm f (k + 1) n B b
  | 0, .app (.app (.app (.const c _) _) lhs) rhs, body =>
      c == ``Eq && exprEqL lhs (mkAppN f (bvarsDesc k).toArray) &&
        exprEqL (normLet thm rhs) (normLet thm body)
  | _, _, _ => false

theorem eqStmtB_sound (thm : Name → Bool) (f : Expr) :
    ∀ (k n : Nat) (ty body : Expr), eqStmtB thm f k n ty body = true →
      EqStmt thm f k n ty body := by
  intro k n
  induction n generalizing k with
  | zero =>
    intro ty body h
    unfold eqStmtB at h
    split at h
    next => exfalso; omega
    next us T lhs rhs _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hl⟩, hr⟩ := h
      rw [exprEqL_sound hl]
      exact EqStmt.eq (u := us) (T := T) (exprEqL_sound hr)
    next => cases h
  | succ n ih =>
    intro ty body h
    unfold eqStmtB at h
    split at h
    next m _ A B _ _ A' b _ heq =>
      simp only [Bool.and_eq_true] at h
      obtain rfl : n = m := by omega
      exact .bind (exprEqL_sound h.1) (ih (k + 1) B b h.2)
    next => exfalso; omega
    next => cases h

/-- **The check**: `f` is a definition with an `_unsafe_rec` companion and an equation lemma
`f.eq_def` at the same level parameters whose statement is `EqStmt` against the renamed
companion's value. -/
def eqDefB (view : EnvView) (f : Name) : Bool :=
  match view.find? f, view.find? (Compiler.mkUnsafeRecName f), view.find? (f.str "eq_def") with
  | some (.defnInfo d), some (.defnInfo u), some (.thmInfo t) =>
    let raw := renameUnsafeRec u.value
    t.levelParams == d.levelParams &&
      eqStmtB (thmB view) (.const f (d.levelParams.map .param)) 0 (lamCount raw) t.type raw
  | _, _, _ => false

/-- **Soundness of the check**: the view holds the definition, its companion and the theorem
`f.eq_def`, whose statement is `∀ xs, f xs = rhs` with `rhs` the body of the renamed companion. -/
theorem eqDefB_sound {view : EnvView} {f : Name} (h : eqDefB view f = true) :
    ∃ d u t, view.find? f = some (.defnInfo d) ∧
      view.find? (Compiler.mkUnsafeRecName f) = some (.defnInfo u) ∧
      view.find? (f.str "eq_def") = some (.thmInfo t) ∧ t.levelParams = d.levelParams ∧
      EqStmt (thmB view) (.const f (d.levelParams.map .param)) 0
        (lamCount (renameUnsafeRec u.value)) t.type (renameUnsafeRec u.value) := by
  unfold eqDefB at h
  split at h
  next d u t hf hu ht =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨d, u, t, hf, hu, ht, h.1, eqStmtB_sound _ _ _ _ _ _ h.2⟩
  next => cases h

/-- The pre-definition the eraser emits is the checked body after `inlineMacros`. -/
theorem preDef?_eq_inline {view : EnvView} {cfg : ErasureConfig} {d : DefinitionVal}
    {u : DefinitionVal} {pre : Expr}
    (hu : view.find? (Compiler.mkUnsafeRecName d.name) = some (.defnInfo u))
    (h : preDef? view cfg (.defnInfo d) = some pre) :
    pre = inlineMacros view macroInlineFuel (renameUnsafeRec u.value) := by
  simp only [preDef?, hu] at h
  split at h
  next => exact (Option.some.inj h).symm
  next => cases h

/-- The check over a closure: every definition with a companion whose value is not by structural
recursion passes `eqDefB`. -/
def wfClosureB (view : EnvView) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => match ci with
    | .defnInfo d =>
      !(view.find? (Compiler.mkUnsafeRecName d.name)).isSome || isStructuralRecursive ci ||
        eqDefB view d.name
    | _ => true

/-- **Soundness of the closure check**: every definition of the closure with a companion, not by
structural recursion, passes `eqDefB` (so `eqDefB_sound` applies to it). -/
theorem wfClosureB_sound {view : EnvView} {decls : List ConstantInfo}
    (h : wfClosureB view decls = true) {d : DefinitionVal} (hd : ConstantInfo.defnInfo d ∈ decls)
    (hc : (view.find? (Compiler.mkUnsafeRecName d.name)).isSome = true)
    (hs : isStructuralRecursive (.defnInfo d) = false) : eqDefB view d.name = true := by
  have := List.all_eq_true.1 h _ hd
  simp only [hc, hs] at this
  simpa using this

/-! ## Witness: a view on which the check holds -/

namespace Toy

/-- `f x := x` with companion `f._unsafe_rec := fun x => f._unsafe_rec x` and the equation
`f.eq_def : ∀ x, f x = f x`. -/
def fD : DefinitionVal :=
  { name := `f, levelParams := [], type := .forallE `x (.const ``Nat []) (.const ``Nat []) .default,
    value := .lam `x (.const ``Nat []) (.bvar 0) .default, hints := .opaque, safety := .safe,
    all := [`f] }

def fU : DefinitionVal :=
  { name := Compiler.mkUnsafeRecName `f, levelParams := [],
    type := .forallE `x (.const ``Nat []) (.const ``Nat []) .default,
    value := .lam `x (.const ``Nat []) (.app (.const (Compiler.mkUnsafeRecName `f) []) (.bvar 0))
      .default,
    hints := .opaque, safety := .partial, all := [Compiler.mkUnsafeRecName `f] }

def fT : TheoremVal :=
  { name := `f.eq_def, levelParams := [],
    type := .forallE `x (.const ``Nat [])
      (mkAppN (.const ``Eq [1]) #[.const ``Nat [], .app (.const `f []) (.bvar 0),
        .app (.const `f []) (.bvar 0)]) .default,
    value := .const `f.eq_def [], all := [`f.eq_def] }

def view : EnvView where
  find? n := if n == `f then some (.defnInfo fD)
    else if n == Compiler.mkUnsafeRecName `f then some (.defnInfo fU)
    else if n == `f.eq_def then some (.thmInfo fT) else none
  isExtern _ := false
  inlineAttr? _ := none
  implementedBy? _ := none

theorem eqDefB_toy : eqDefB view `f = true := by decide

end Toy

end Middle.Feat.Rec.WFCheck
