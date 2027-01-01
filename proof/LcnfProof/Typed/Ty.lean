import LcnfProof.Sim.Typed

/-!
# Types for the typing judgement of LCNF

`Ty` is the type language of the judgement (`LcnfProof/Typed/Judgement.lean`): the part of an LCNF
type that the extra conditions of `evalCodeT` depend on.

* `ind t as`: the inductive `t` applied to the parameters `as`; its indices are left out (`indArg`). A parameter whose head is an
  inductive that may be a proposition (`mayBeProp`) is `top`, so that the kernel's `Decidable (n = m)`
  and LCNF's `Decidable lcErased` have the same type.
* `var x`: a type variable, the parameter `x` of a declaration or local function (LCNF types refer
  to the type parameters of the code as free variables), or, in the field types of a constructor,
  the parameter number `i` of the inductive (`pv i`).
* `arr a b`: a non-dependent function type.
* `top`: every other type (sorts, `lcErased`, `lcAny`, dependent function types, applications of
  definitions or of variables).

`exprToTy` reads a `Ty` from an `Expr`. It is a function of the constants `F` only; the checker
evaluates it by `rfl`, so it uses no `@[extern]` operation of `Expr` (it has its own
`looseBVarIn` instead of `Expr.hasLooseBVar`).
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Typed

inductive Ty where
  | top
  | var (x : FVarId)
  | ind (t : Name) (as : List Ty)
  | arr (a b : Ty)
  deriving Inhabited

mutual
  def Ty.beq : Ty → Ty → Bool
    | .top, .top => true
    | .var x, .var y => x.name == y.name
    | .ind t as, .ind u bs => t == u && Ty.beqL as bs
    | .arr a b, .arr c d => Ty.beq a c && Ty.beq b d
    | _, _ => false
  def Ty.beqL : List Ty → List Ty → Bool
    | [], [] => true
    | a :: as, b :: bs => Ty.beq a b && Ty.beqL as bs
    | _, _ => false
end

mutual
  theorem Ty.beq_iff : ∀ A B : Ty, Ty.beq A B = true ↔ A = B
    | .top, .top => by simp [Ty.beq]
    | .var ⟨x⟩, .var ⟨y⟩ => by simp [Ty.beq]
    | .ind t as, .ind u bs => by simp [Ty.beq, Ty.beqL_iff as bs]
    | .arr a b, .arr c d => by simp [Ty.beq, Ty.beq_iff a c, Ty.beq_iff b d]
    | .top, .var _ | .top, .ind .. | .top, .arr .. | .var _, .top | .var _, .ind ..
    | .var _, .arr .. | .ind .., .top | .ind .., .var _ | .ind .., .arr .. | .arr .., .top
    | .arr .., .var _ | .arr .., .ind .. => by simp [Ty.beq]
  theorem Ty.beqL_iff : ∀ as bs : List Ty, Ty.beqL as bs = true ↔ as = bs
    | [], [] => by simp [Ty.beqL]
    | a :: as, b :: bs => by simp [Ty.beqL, Ty.beq_iff a b, Ty.beqL_iff as bs]
    | [], _ :: _ | _ :: _, [] => by simp [Ty.beqL]
end

instance : DecidableEq Ty := fun A B =>
  if h : Ty.beq A B = true then .isTrue ((Ty.beq_iff A B).1 h)
  else .isFalse (fun e => h ((Ty.beq_iff A B).2 e))

mutual
  def Ty.subst (σ : FVarId → Ty) : Ty → Ty
    | .top => .top
    | .var x => σ x
    | .ind t as => .ind t (Ty.substL σ as)
    | .arr a b => .arr (a.subst σ) (b.subst σ)
  def Ty.substL (σ : FVarId → Ty) : List Ty → List Ty
    | [] => []
    | a :: as => a.subst σ :: Ty.substL σ as
end

theorem Ty.substL_eq (σ : FVarId → Ty) : ∀ as : List Ty, Ty.substL σ as = as.map (·.subst σ)
  | [] => rfl
  | a :: as => by simp [Ty.substL, Ty.substL_eq σ as]

mutual
  theorem Ty.subst_subst (σ₁ σ₂ : FVarId → Ty) :
      ∀ A : Ty, (A.subst σ₁).subst σ₂ = A.subst (fun x => (σ₁ x).subst σ₂)
    | .top => rfl
    | .var _ => rfl
    | .ind t as => by simp only [Ty.subst]; rw [Ty.substL_substL σ₁ σ₂ as]
    | .arr a b => by simp only [Ty.subst]; rw [Ty.subst_subst σ₁ σ₂ a, Ty.subst_subst σ₁ σ₂ b]
  theorem Ty.substL_substL (σ₁ σ₂ : FVarId → Ty) :
      ∀ as : List Ty, Ty.substL σ₂ (Ty.substL σ₁ as) = Ty.substL (fun x => (σ₁ x).subst σ₂) as
    | [] => rfl
    | a :: as => by simp only [Ty.substL]; rw [Ty.subst_subst σ₁ σ₂ a, Ty.substL_substL σ₁ σ₂ as]
end

/-- Function types. -/
def arrows (As : List Ty) (B : Ty) : Ty := As.foldr .arr B

@[simp] theorem arrows_nil (B : Ty) : arrows [] B = B := rfl
@[simp] theorem arrows_cons (A : Ty) (As : List Ty) (B : Ty) :
    arrows (A :: As) B = .arr A (arrows As B) := rfl

theorem arrows_subst (σ : FVarId → Ty) (As : List Ty) (B : Ty) :
    (arrows As B).subst σ = arrows (As.map (·.subst σ)) (B.subst σ) := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [Ty.subst, ih]

theorem arrows_append (As Bs : List Ty) (C : Ty) :
    arrows (As ++ Bs) C = arrows As (arrows Bs C) := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [ih]

/-- Two decompositions of a function type. -/
theorem arrows_eq_le : ∀ {X As : List Ty} {Y R : Ty}, arrows X Y = arrows As R →
    As.length ≤ X.length → X.take As.length = As ∧ R = arrows (X.drop As.length) Y
  | X, [], Y, R, h, _ => by simp at h; simp [h]
  | [], _ :: _, _, _, _, hl => by simp at hl
  | x :: X, a :: As, Y, R, h, hl => by
    simp only [arrows_cons, Ty.arr.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have := arrows_eq_le h2 (by simp at hl; omega)
    simp [h1, this.1, this.2]

theorem arrows_eq_ge : ∀ {X As : List Ty} {Y R : Ty}, arrows X Y = arrows As R →
    X.length ≤ As.length → As.take X.length = X ∧ Y = arrows (As.drop X.length) R
  | [], As, Y, R, h, _ => by simp at h; simp [h]
  | _ :: _, [], _, _, _, hl => by simp at hl
  | x :: X, a :: As, Y, R, h, hl => by
    simp only [arrows_cons, Ty.arr.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have := arrows_eq_ge h2 (by simp at hl; omega)
    simp [h1, this.1, this.2]

/-- Subsumption: every type is below `top`. -/
def Le (A B : Ty) : Prop := B = .top ∨ A = B

instance (A B : Ty) : Decidable (Le A B) := inferInstanceAs (Decidable (_ ∨ _))

theorem Le.refl (A : Ty) : Le A A := .inr rfl

theorem Le.subst {A B : Ty} (σ : FVarId → Ty) (h : Le A B) : Le (A.subst σ) (B.subst σ) := by
  rcases h with h | h
  · exact .inl (by rw [h]; rfl)
  · exact .inr (by rw [h])

/-! ## Parameters of inductives in the field types of constructors -/

/-- The `i`-th parameter of the inductive, in the field types of its constructors. -/
def pv (i : Nat) : FVarId := ⟨.num `_tp i⟩

def pIdx (x : FVarId) : Option Nat :=
  match x.name with
  | .num (.str .anonymous "_tp") i => some i
  | _ => none

/-- The instantiation of the parameters of an inductive by the arguments `as`. -/
def ctorσ (as : List Ty) (x : FVarId) : Ty :=
  match pIdx x with
  | some i => as.getD i .top
  | none => .top

theorem ctorσ_subst (as : List Ty) (σ : FVarId → Ty) (x : FVarId) :
    (ctorσ as x).subst σ = ctorσ (Ty.substL σ as) x := by
  unfold ctorσ
  split
  · rename_i i _
    rw [Ty.substL_eq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases as[i]? <;> rfl
  · rfl

theorem subst_ctorσ (A : Ty) (as : List Ty) (σ : FVarId → Ty) :
    (A.subst (ctorσ as)).subst σ = A.subst (ctorσ (Ty.substL σ as)) := by
  rw [Ty.subst_subst]
  congr 1
  funext x
  exact ctorσ_subst as σ x

/-! ## Types of values that the conditions of `evalCodeT` inspect -/

/-- The types of a Nat value. -/
def natOk : Ty → Bool
  | .top => true
  | .ind t _ => t == ``Nat
  | _ => false

/-- The types of an erased value: proposition-like inductives, and functions returning them. -/
def erasedOk (F : Name → Option ConstantInfo) : Ty → Bool
  | .top => true
  | .var _ => false
  | .ind t _ => t != ``Nat && Sim.propLike F t
  | .arr _ b => erasedOk F b

theorem natOk_subst (σ : FVarId → Ty) : ∀ {A : Ty}, natOk A = true → natOk (A.subst σ) = true
  | .top, _ => rfl
  | .ind _ _, h => h
  | .var _, h => by simp [natOk] at h
  | .arr _ _, h => by simp [natOk] at h

theorem erasedOk_subst (F : Name → Option ConstantInfo) (σ : FVarId → Ty) :
    ∀ {A : Ty}, erasedOk F A = true → erasedOk F (A.subst σ) = true
  | .top, _ => rfl
  | .ind _ _, h => h
  | .var _, h => by simp [erasedOk] at h
  | .arr _ b, h => by simp only [erasedOk, Ty.subst] at h ⊢; exact erasedOk_subst F σ h

theorem erasedOk_arrows (F : Name → Option ConstantInfo) :
    ∀ (As : List Ty) (R : Ty), erasedOk F (arrows As R) = true → erasedOk F R = true
  | [], _, h => h
  | _ :: As, R, h => erasedOk_arrows F As R h

theorem Le.natOk {A B : Ty} (h : Le A B) (hA : natOk A = true) : natOk B = true := by
  rcases h with h | h <;> subst h <;> simp_all [LcnfProof.Typed.natOk]

theorem Le.erasedOk {F : Name → Option ConstantInfo} {A B : Ty} (h : Le A B)
    (hA : LcnfProof.Typed.erasedOk F A = true) : LcnfProof.Typed.erasedOk F B = true := by
  rcases h with h | h <;> subst h <;> simp_all [LcnfProof.Typed.erasedOk]

/-! ## Reading types from expressions -/

/-- Whether the loose bound variable `k` occurs. -/
def looseBVarIn : Expr → Nat → Bool
  | .bvar i, k => i == k
  | .app f a, k => looseBVarIn f k || looseBVarIn a k
  | .lam _ t b _, k => looseBVarIn t k || looseBVarIn b (k + 1)
  | .forallE _ t b _, k => looseBVarIn t k || looseBVarIn b (k + 1)
  | .letE _ t v b _, k => looseBVarIn t k || looseBVarIn v k || looseBVarIn b (k + 1)
  | .mdata _ e, k => looseBVarIn e k
  | .proj _ _ e, k => looseBVarIn e k
  | _, _ => false

def isInd (F : Name → Option ConstantInfo) (n : Name) : Bool :=
  match F n with
  | some (.inductInfo _) => true
  | _ => false

/-- An argument of an inductive type: `top` if it is an inductive that may be a proposition. -/
def tyArg (F : Name → Option ConstantInfo) : Ty → Ty
  | .ind t as =>
    match Sim.inductOf F t with
    | some iv => if Erasure.FromLCNF.mayBeProp iv then .top else .ind t as
    | none => .ind t as
  | A => A

/-- `ind n as` applied to one more argument `a`. Only the parameters of an inductive type are arguments: the field types of its constructors are
instances at the parameters, and no condition of `evalCodeT` depends on an index. So `Vec Nat 3` and `Vec Nat (n + 1)` are both `ind Vec [Nat]`. -/
def indArg (F : Name → Option ConstantInfo) (n : Name) (as : List Ty) (a : Ty) : Ty :=
  match Sim.inductOf F n with
  | some iv => if as.length < iv.numParams then .ind n (as ++ [tyArg F a]) else .ind n as
  | none => .top

/-- The `Ty` of an LCNF or kernel type; `ctx` gives the types of the loose bound variables. -/
def exprToTy (F : Name → Option ConstantInfo) : List Ty → Expr → Ty
  | ctx, .bvar i => ctx.getD i .top
  | _, .fvar x => .var x
  | ctx, .mdata _ e => exprToTy F ctx e
  | _, .const n _ => if isInd F n then .ind n [] else .top
  | ctx, .app f a =>
    match exprToTy F ctx f with
    | .ind n as => indArg F n as (exprToTy F ctx a)
    | _ => .top
  | ctx, .forallE _ a b _ =>
    if looseBVarIn b 0 then .top else .arr (exprToTy F ctx a) (exprToTy F (.top :: ctx) b)
  | _, _ => .top

/-- The result type of a function type after its parameters `ps` (bound to their variables). -/
def retTy (F : Name → Option ConstantInfo) : List FVarId → List Ty → Expr → Ty
  | [], ctx, e => exprToTy F ctx e
  | p :: ps, ctx, .forallE _ _ b _ => retTy F ps (.var p :: ctx) b
  | ps, ctx, .mdata _ e => retTy F ps ctx e
  | _ :: _, _, _ => .top

/-- The field types of a constructor type with `np` parameters, the parameters as `pv i`. -/
def fieldsOf (F : Name → Option ConstantInfo) (np : Nat) : Nat → List Ty → Expr → List Ty
  | k, ctx, .forallE _ a b _ =>
    let rest := fieldsOf F np (k + 1) (.var (pv k) :: ctx) b
    if k < np then rest else exprToTy F ctx a :: rest
  | k, ctx, .mdata _ e => fieldsOf F np k ctx e
  | _, _, _ => []

/-- The field types of the constructor `c`. -/
def ctorFields (F : Name → Option ConstantInfo) (c : Name) : List Ty :=
  match F c with
  | some (.ctorInfo ci) => fieldsOf F ci.numParams 0 [] ci.type
  | _ => []

end LcnfProof.Typed
