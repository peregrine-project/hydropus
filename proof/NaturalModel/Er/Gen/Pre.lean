import NaturalModel.Er.Gen.CheckG

/-!
# A recursive definition from its pre-definition

The checker needs a recursive definition as a `RecDef` (the body with a variable at the calls, and the unfolding
equation) and a measure. `mkRec` computes the `RecDef` from the kernel form `q` of the compiled pre-definition
and the arity `k`, and checks its two premises. The unfolding equation holds by definition, or by a kernel proof
`pr : ∀ xs, f xs = q[f] xs`. `mkStr` is the structural measure at the argument `j`. `Kept.ofPre` puts them
together.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.ProgModel.SlowW (recSel)
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {E : Env ζ}

/-! ## The body with a variable at the calls -/

def liftR {n m : Nat} (r : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) fun i => (r i).castSucc

/-- The term with the variable `f` for the constant at the position `pos`; the other variables are renamed. -/
def toVar (pos : Nat) : {n : Nat} → Expr ζ 0 n → {m : Nat} → (Fin n → Fin m) → Fin m → Expr ζ 0 m
  | _, .var v, _, r, _ => .var (r v)
  | _, .sort l, _, _, _ => .sort l
  | _, .const η ls, _, _, f => if headPos η = pos then .var f else .const η ls
  | _, .ind η s ls ps is, _, r, f => .ind η s ls (fun i => toVar pos (ps i) r f) fun i => toVar pos (is i) r f
  | _, .ctor η s c ls ps fds rs, _, r, f => .ctor η s c ls (fun i => toVar pos (ps i) r f)
      (fun i => toVar pos (fds i) r f) fun i => toVar pos (rs i) r f
  | _, .recr η s ls l ps ms mins is maj, _, r, f => .recr η s ls l (fun i => toVar pos (ps i) r f)
      (fun i => toVar pos (ms i) r f) (fun i j => toVar pos (mins i j) r f) (fun i => toVar pos (is i) r f)
      (toVar pos maj r f)
  | _, .quot η l a b, _, r, f => .quot η l (toVar pos a r f) (toVar pos b r f)
  | _, .quotMk η l a b c, _, r, f => .quotMk η l (toVar pos a r f) (toVar pos b r f) (toVar pos c r f)
  | _, .quotLift η l l' a b c d e g, _, r, f => .quotLift η l l' (toVar pos a r f) (toVar pos b r f)
      (toVar pos c r f) (toVar pos d r f) (toVar pos e r f) (toVar pos g r f)
  | _, .quotInd η l a b c d e, _, r, f => .quotInd η l (toVar pos a r f) (toVar pos b r f) (toVar pos c r f)
      (toVar pos d r f) (toVar pos e r f)
  | _, .app a b, _, r, f => .app (toVar pos a r f) (toVar pos b r f)
  | _, .lam a b, _, r, f => .lam (toVar pos a r f) (toVar pos b (liftR r) f.castSucc)
  | _, .forallE a b, _, r, f => .forallE (toVar pos a r f) (toVar pos b (liftR r) f.castSucc)
  | _, .letE a b c, _, r, f => .letE (toVar pos a r f) (toVar pos b r f) (toVar pos c (liftR r) f.castSucc)

/-- The first `k` binders of an abstraction, and its body. -/
def lamTele (e : Expr ζ 0 0) : (k : Nat) → Except Metalean.Frontend.Failure (Ctx ζ 0 0 (0 + k) × Expr ζ 0 (0 + k))
  | 0 => .ok (.nil, e)
  | k + 1 => do
    let (Δ, b) ← lamTele e k
    match b with
    | .lam t b => pure (Δ.snoc t, b)
    | _ => noCk

/-- The body of a `Π`-type under `k` binders. -/
def piBody (T : Expr ζ 0 0) : (k : Nat) → Except Metalean.Frontend.Failure (Expr ζ 0 (0 + k))
  | 0 => .ok T
  | k + 1 => do
    match ← piBody T k with
    | .forallE _ b => pure b
    | _ => noCk

/-- The variables of a scope. -/
def allVars (n : Nat) : List (Expr ζ 0 n) := (List.finRange n).map .var

variable (E) in
/-- The head of `Eq` in the environment. -/
abbrev EqHead : Type := { η : Head ζ (.inductive Eq.sig) // (E.get η).block = Eq.block }

/-- An unfolding equation, by definition or by the proof `pr`. -/
def eqnCk (hE : EnvWF E) {n : Nat} (Γ : Ctx ζ 0 0 n) (pr : Option (EqHead E × Expr ζ 0 0)) (α a b : Expr ζ 0 n) :
    Ck (CvG E Γ List.nil a b) :=
  match pr with
  | none => cvG hE Γ List.nil a b
  | some (⟨ηeq, he⟩, pr) => do
    let ⟨h⟩ ← ctxCk hE Γ
    let ⟨l, hα⟩ ← (recSel 400).checkIsType hE h α
    let ⟨h₁⟩ ← tyCk hE Γ (pr.wkClosed.appList (allVars n)) (Quot.eqApp ηeq l α a b)
    let ⟨h₂⟩ ← tyCk hE Γ (Quot.eqApp ηeq l α a b) (.sort .zero)
    let ⟨h₃⟩ ← tyCk hE Γ a α
    let ⟨h₄⟩ ← tyCk hE Γ b α
    pure ⟨eqn_of_proof ηeq he h₁ h₂ hα h₃ h₄⟩

/-- **The recursive definition of a pre-definition** `q` with `k` arguments. -/
def mkRec (hE : EnvWF E) {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0) (q : Expr ζ 0 0) (k : Nat)
    (pr : Option (EqHead E × Expr ζ 0 0)) : Except Metalean.Frontend.Failure (RecDef E 1 nl) := do
  let (Δ, b) ← lamTele q k
  let B ← piBody ((E.get η).constType{ls}) k
  let p : Expr ζ 0 (0 + 1 + k) := toVar (headPos η) b (fun a => ⟨a.val + 1, by omega⟩) ⟨0, by omega⟩
  let ⟨ht⟩ ← tyCk hE .nil (.const η ls) (Δ.pi B)
  let ⟨he⟩ ← eqnCk hE ((Ctx.nil : Ctx ζ 0 0 0) ++ Δ) pr B ((Expr.const η ls).applyBound k)
    (p.subst (recSubst (fun _ : Fin 1 => η) ls k))
  pure { η := fun _ => η, ls := ls, k := fun _ => k, Δ := fun _ => Δ, B := fun _ => B, p := fun _ => p,
         type := fun _ => ht, eqn := fun _ => he }

/-- **The structural measure at the variable `j`** of the context `Δ`. -/
def mkStr {k : Nat} (Δ : Ctx ζ 0 0 k) (j : Fin k) : Except Metalean.Frontend.Failure (Lab ζ) :=
  match Δ.get j with
  | @Expr.ind _ _ _ ι η s ls ps is => .ok (.str
    { ι := ι
      η := η
      ls := ls
      k := fun _ => k
      Θ := fun _ => Δ
      so := fun _ => s
      par := fun _ => ps
      ix := fun _ => is
      maj := fun _ => .var j })
  | _ => noCk

/-- **A kept recursive constant**: the pre-definition `q` at level arguments `0`, the number `k` of its arguments,
the position `j` of the argument on which it recurses, and a proof of the unfolding equation if it does not hold
by definition. If the premises are not confirmed, the constant has no fixpoint and the checker refuses it. -/
def Kept.ofPre (hE : EnvWF E) {nl : Nat} (η : Head ζ (.const .def nl)) (q : Expr ζ 0 0) (k j : Nat)
    (pr : Option (EqHead E × Expr ζ 0 0) := none) : Kept E where
  nl := nl
  η := η
  recd := (do
    let D ← mkRec hE η (lvs0 nl) q k pr
    if h : j < 0 + D.k 0 then
      let lab ← mkStr (D.Δ 0) ⟨j, h⟩
      pure ⟨1, D, lab, 0⟩
    else noCk : Except Metalean.Frontend.Failure _).toOption

/-- **The measure by a well-founded relation**: the type `α`, the relation `r` and the measure `arg` are closed
functions of the arguments of the definition. -/
def mkWf {k : Nat} (Δ : Ctx ζ 0 0 k) (α r arg : Expr ζ 0 0) : Lab ζ := .wf
  { k := fun _ => k
    Θ := fun _ => Δ
    α := fun _ => α.wkClosed.appList (allVars k)
    r := fun _ => r.wkClosed.appList (allVars k)
    arg := fun _ => arg.wkClosed.appList (allVars k) }

/-- **A kept constant by well-founded recursion**: as `Kept.ofPre`, with the measure `α`, `r`, `arg` and its
proofs `d`. -/
def Kept.ofWf (hE : EnvWF E) {nl : Nat} (η : Head ζ (.const .def nl)) (q : Expr ζ 0 0) (k : Nat)
    (pr : Option (EqHead E × Expr ζ 0 0)) (α r arg : Expr ζ 0 0) (d : WfData ζ) : Kept E where
  nl := nl
  η := η
  recd := (do
    let D ← mkRec hE η (lvs0 nl) q k pr
    pure ⟨1, D, mkWf (D.Δ 0) α r arg, 0⟩ : Except Metalean.Frontend.Failure _).toOption
  wfs := d :: List.nil

end NaturalModel.E4.Gen
