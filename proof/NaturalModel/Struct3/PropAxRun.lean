import NaturalModel.Struct3.PropAxEnv
import NaturalModel.Struct3.EqRec
import EraseProof.Test.NVPModel
import NaturalModel.LBEvalFuel.MachineSound
import Metalean.SetTheory.Cardinal.Inaccessible

open Metalean.OldSet

/-!
# Non-vacuity of `vdecide_structX_propext`: a `Dec` instance transported along `propext`

In `E5` (`B`, `Dec`, `Eq`, `Iff`, `propext`), with `P := (B.t = B.t)`, `Q := (B.f = B.f)` and
`h : P ↔ Q := ⟨fun _ => rfl, fun _ => rfl⟩`:

* `instQ : Dec Q := @Eq.rec Prop P (fun X _ => Dec X) (Dec.isTrue rfl) Q (propext P Q h)`, the form
  in which `simp` and `decidable_of_iff` rewrite a `Decidable` instance along an equation of
  propositions;
* `tD := Dec.rec (motive := fun _ => B) (fun _ => B.f) (fun _ => B.t) instQ`, the decision of `Q`
  as a Boolean.

The closure of `tD` contains `propext`; it occurs in the major premise of `Eq.rec`, a proof.
-/

namespace NaturalModel.Struct3.PropAxRun

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVP (eqA reflA eqA_typed reflA_typed eqBlock_subsingleton typed_of_eq')
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.PropAx
open NaturalModel.Struct3 (InFrag erSS_eq pfL pfL_ok Uses Allow)
open NaturalModel.Struct3.SK.GP (ρG hWB1B)
open NaturalModel.Struct3.SK (structInterpK_classical)
open NaturalModel.Struct3.SK.BSK (hfo_BK)
open NaturalModel.Struct3.BlockKB (MR SR)
open CategoryTheory

universe u

/-! ## Heads of `E5` -/

abbrev ηB5 : Head ζ5 (.inductive bSig) := .there (.there (.there (.there .here)))
abbrev ηD5 : Head ζ5 (.inductive decSig) := .there (.there (.there .here))
abbrev ηeq5 : Head ζ5 (.inductive Eq.sig) := .there (.there .here)
abbrev ηiff5 : Head ζ5 (.inductive Iff.sig) := .there .here
abbrev ηpe5 : Head ζ5 (.const .axiom 0) := .here

@[simp] theorem decBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) :
    (@decBlock ζ₁).map pre = @decBlock ζ₂ := by
  dsimp [Inductive.map]
  congr
  funext s c
  fin_cases s
  fin_cases c
  all_goals
    dsimp [Ctor.map, Field.map]
    congr
    all_goals (funext i; first | exact Fin.elim0 i | (fin_cases i; rfl))

theorem hb5 : (E5.get ηB5).block = bBlock := by simp! [E5, E4, E3, E2, SK.IB.EB, Env.get, Entry.block]
theorem hd5 : (E5.get ηD5).block = decBlock := by simp! [E5, E4, E3, E2, Env.get, Entry.block]
theorem heq5 : (E5.get ηeq5).block = Eq.block := by simp! [E5, E4, E3, Env.get, Entry.block]
theorem hiff5 : (E5.get ηiff5).block = Iff.block := by simp! [E5, E4, Env.get, Entry.block]

theorem constType_pe5 : (E5.get ηpe5).constType = propextType ηeq5 ηiff5 := by
  simp! [E5, Env.get, Entry.constType, propextType, Expr.map, Head.map]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-! ## Terms -/

section terms

variable {n : Nat}

abbrev l1 : Level 0 := .succ .zero

/-- `@Eq.{1} Prop a b`, as in `propextType`. -/
abbrev eqP (a b : Expr ζ5 0 n) : Expr ζ5 0 n := .ind ηeq5 0 (fun _ => l1) ![.prop, a] ![b]

/-- `P := (B.t = B.t)`, `Q := (B.f = B.f)`. -/
abbrev PT : Expr ζ5 0 n := eqA ηeq5 l1 (mB ηB5) (mT ηB5) (mT ηB5)
abbrev QF : Expr ζ5 0 n := eqA ηeq5 l1 (mB ηB5) (mF ηB5) (mF ηB5)

abbrev reflT : Expr ζ5 0 n := reflA ηeq5 l1 (mB ηB5) (mT ηB5)
abbrev reflF : Expr ζ5 0 n := reflA ηeq5 l1 (mB ηB5) (mF ηB5)

/-- `h : P ↔ Q := ⟨fun _ => rfl, fun _ => rfl⟩`. -/
def hPQ : Expr ζ5 0 n :=
  .ctor ηiff5 0 0 ![] ![PT, QF] ![.lam PT reflF, .lam QF reflT] ![]

/-- `propext P Q h : P = Q`. -/
def peT : Expr ζ5 0 n := .app (.app (.app (.const ηpe5 Fin.elim0) PT) QF) hPQ

/-- The field type of `Dec.isFalse` at the parameter `X`: `X → ∀ q : Prop, q`. -/
abbrev negT (X : Expr ζ5 0 n) : Expr ζ5 0 n :=
  .forallE X (.forallE .prop (.var (Fin.last (n + 1))))

/-- `Dec X`. -/
abbrev decT (X : Expr ζ5 0 n) : Expr ζ5 0 n := .ind ηD5 0 Fin.elim0 ![X] Fin.elim0

/-- `Dec.isTrue rfl : Dec P`. -/
def instP : Expr ζ5 0 n := .ctor ηD5 0 1 Fin.elim0 ![PT] ![reflT] Fin.elim0

end terms

/-! ## Typing of the pieces -/

section typing

variable {n : Nat} {Γ : Ctx ζ5 0 0 n}

theorem hB5 : E5[Γ] ⊢ mB ηB5 : .sort l1 := indB_typed hb5
theorem hT5 : E5[Γ] ⊢ mT ηB5 : mB ηB5 := ctorB_typed hb5
theorem hF5 : E5[Γ] ⊢ mF ηB5 : mB ηB5 := ctorB_typed hb5

theorem PT_typed : E5[Γ] ⊢ (PT : Expr ζ5 0 n) : .prop := eqA_typed heq5 hB5 hT5 hT5
theorem QF_typed : E5[Γ] ⊢ (QF : Expr ζ5 0 n) : .prop := eqA_typed heq5 hB5 hF5 hF5
theorem reflT_typed : E5[Γ] ⊢ (reflT : Expr ζ5 0 n) : PT := reflA_typed heq5 hB5 hT5
theorem reflF_typed : E5[Γ] ⊢ (reflF : Expr ζ5 0 n) : QF := reflA_typed heq5 hB5 hF5

/-- `P ↔ Q`. -/
abbrev iffPQ : Expr ζ5 0 0 := .ind ηiff5 0 ![] ![PT, QF] ![]

theorem iffPQ_typed : E5[.nil] ⊢ iffPQ : .prop := by
  suffices h : E5[.nil] ⊢ iffPQ : .sort (E5.get ηiff5).block.level{(![] : Fin 0 → Level 0)} by
    simpa [hiff5, Iff.block] using h
  apply Defeq.indDF
  · intro p
    fin_cases p
    · rw [hiff5]; simpa [Inductive.paramType, Ctx.entry] using PT_typed
    · rw [hiff5]; simpa [Inductive.paramType, Ctx.entry] using QF_typed
  · exact fun i => Fin.elim0 i

theorem hPQ_typed : E5[.nil] ⊢ (hPQ : Expr ζ5 0 0) : iffPQ := by
  have hps : ∀ p, E5[.nil] ⊢ (![PT, QF] : Fin 2 → Expr ζ5 0 0) p ≡ (![PT, QF] : Fin 2 → Expr ζ5 0 0) p :
      (E5.get ηiff5).block.paramType ![] ![PT, QF] p := by
    intro p
    fin_cases p
    · rw [hiff5]; simpa [Inductive.paramType, Ctx.entry] using PT_typed
    · rw [hiff5]; simpa [Inductive.paramType, Ctx.entry] using QF_typed
  have hmp : E5[.nil] ⊢ (.lam PT reflF : Expr ζ5 0 0) : .forallE PT QF :=
    .lamDF PT_typed QF_typed QF_typed reflF_typed reflF_typed
  have hmpr : E5[.nil] ⊢ (.lam QF reflT : Expr ζ5 0 0) : .forallE QF PT :=
    .lamDF QF_typed PT_typed PT_typed reflT_typed reflT_typed
  have h := Defeq.ctorDF (E := E5) (Γ := .nil) (η := ηiff5) (s := 0) (c := 0) (ls := ![])
    (ps₁ := ![PT, QF]) (ps₂ := ![PT, QF]) (fds₁ := ![.lam PT reflF, .lam QF reflT])
    (fds₂ := ![.lam PT reflF, .lam QF reflT]) (recFds₁ := ![]) (recFds₂ := ![])
    (fieldLevels := ![.imax .zero .zero, .imax .zero .zero]) (recFieldLevels := fun f => Fin.elim0 f)
    hps
    (fun f => by
      fin_cases f <;> rw [hiff5]
      · exact typed_of_eq hmp (by eqsimp [Iff.block, Ctor.ordinaryFieldExpr, Ctor.fieldType, Fin.append, Fin.addCases])
      · exact typed_of_eq hmpr (by eqsimp [Iff.block, Ctor.ordinaryFieldExpr, Ctor.fieldType, Fin.append, Fin.addCases]))
    (fun f => Fin.elim0 f)
    (fun f => by
      fin_cases f <;> rw [hiff5]
      · convert (Defeq.forallEDF PT_typed QF_typed QF_typed :
          E5[.nil] ⊢ (.forallE PT QF : Expr ζ5 0 0) : _) using 2
        all_goals eqsimp [Iff.block, Ctor.ordinaryFieldExpr, Ctor.fieldType, Fin.append, Fin.addCases]
      · convert (Defeq.forallEDF QF_typed PT_typed PT_typed :
          E5[.nil] ⊢ (.forallE QF PT : Expr ζ5 0 0) : _) using 2
        all_goals eqsimp [Iff.block, Ctor.ordinaryFieldExpr, Ctor.fieldType, Fin.append, Fin.addCases])
    (fun f => Fin.elim0 f)
    (by
      have := iffPQ_typed
      rw [hiff5]
      convert this using 2
      all_goals first
        | rfl
        | (funext i; exact i.elim0))
  unfold hPQ
  convert h using 2

theorem const_pe_typed : E5[.nil] ⊢ (.const ηpe5 Fin.elim0 : Expr ζ5 0 0) : propextType ηeq5 ηiff5 :=
  const_typed wf5 ηpe5 Fin.elim0 (by
    have e0 : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun i => i.elim0
    rw [e0, Expr.instL_param, constType_pe5]
    rfl)

theorem pe_typed : E5[.nil] ⊢ (peT : Expr ζ5 0 0) : eqP PT QF := by
  have h1 := app_typed const_pe_typed (PT_typed (Γ := .nil))
  have h1' : E5[.nil] ⊢ (.app (.const ηpe5 Fin.elim0) PT : Expr ζ5 0 0) :
      .forallE .prop (.forallE (.ind ηiff5 0 ![] ![PT, #0] ![]) (eqP PT #0)) :=
    typed_of_eq h1 (by eqsimp [propextType])
  have h2 := app_typed h1' (QF_typed (Γ := .nil))
  have h2' : E5[.nil] ⊢ (.app (.app (.const ηpe5 Fin.elim0) PT) QF : Expr ζ5 0 0) :
      .forallE iffPQ (eqP PT QF) :=
    typed_of_eq h2 (by eqsimp [propextType])
  have h3 := app_typed h2' hPQ_typed
  exact typed_of_eq h3 (by eqsimp [propextType])

theorem decPs {X : Expr ζ5 0 n} (hX : E5[Γ] ⊢ X : .prop) :
    ∀ p, E5[Γ] ⊢ (![X] : Fin 1 → Expr ζ5 0 n) p ≡ (![X] : Fin 1 → Expr ζ5 0 n) p :
      (E5.get ηD5).block.paramType Fin.elim0 ![X] p := by
  intro p; fin_cases p; rw [hd5]; simpa [Inductive.paramType, Ctx.entry] using hX

theorem decT_typed {X : Expr ζ5 0 n} (hX : E5[Γ] ⊢ X : .prop) : E5[Γ] ⊢ decT X : .sort l1 := by
  have h := Defeq.indDF (E := E5) (Γ := Γ) (η := ηD5) (s := 0) (ls := Fin.elim0)
    (ps₁ := ![X]) (ps₂ := ![X]) (is₁ := Fin.elim0) (is₂ := Fin.elim0) (decPs hX)
    (fun i => Fin.elim0 i)
  rw [hd5] at h
  simpa using h

/-- `Dec.isFalse x`, `Dec.isTrue x` at the parameter `X`. -/
abbrev ctorD (c : Fin 2) (X x : Expr ζ5 0 n) : Expr ζ5 0 n :=
  .ctor ηD5 0 c Fin.elim0 ![X] ![x] Fin.elim0

/-- The field type of the constructor `c` of `Dec X`. -/
abbrev fieldD (c : Fin 2) (X : Expr ζ5 0 n) : Expr ζ5 0 n :=
  match c with
  | 0 => negT X
  | 1 => X

theorem negT_typed (hΓ : E5[Γ] ⊢ ok) {X : Expr ζ5 0 n} (hX : E5[Γ] ⊢ X : .prop) :
    E5[Γ] ⊢ negT X : .sort (.imax .zero (.imax (.succ .zero) .zero)) := by
  have h1 : E5[Γ.snoc X] ⊢ ok := .snoc hΓ ⟨_, hX⟩
  have h2 : E5[(Γ.snoc X).snoc .prop] ⊢ ok := .snoc h1 ⟨_, .sortDF⟩
  have hv : E5[(Γ.snoc X).snoc .prop] ⊢ (.var (Fin.last (n + 1)) : Expr ζ5 0 (n + 2)) : .prop :=
    var_of_get h2 _ (by nvsimp)
  exact .forallEDF hX (.forallEDF .sortDF hv hv) (.forallEDF .sortDF hv hv)

theorem fieldD_typed (hΓ : E5[Γ] ⊢ ok) (c : Fin 2) {X : Expr ζ5 0 n} (hX : E5[Γ] ⊢ X : .prop) :
    E5[Γ] ⊢ fieldD c X : .prop := by
  fin_cases c
  · exact typed_of_eq' (negT_typed hΓ hX) (by ext ν; simp [Nat.imax])
  · exact hX

theorem ctorD_typed (hΓ : E5[Γ] ⊢ ok) (c : Fin 2) {X x : Expr ζ5 0 n} (hX : E5[Γ] ⊢ X : .prop)
    (hx : E5[Γ] ⊢ x : fieldD c X) : E5[Γ] ⊢ ctorD c X x : decT X := by
  have h := Defeq.ctorDF (E := E5) (Γ := Γ) (η := ηD5) (s := 0) (c := c) (ls := Fin.elim0)
    (ps₁ := ![X]) (ps₂ := ![X]) (fds₁ := ![x]) (fds₂ := ![x])
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := ![.zero]) (recFieldLevels := fun f => Fin.elim0 f)
    (decPs hX)
    (fun f => by
      fin_cases f; rw [hd5]
      fin_cases c
      · exact typed_of_eq hx (by eqsimp [decBlock, Fin.append, Fin.addCases, fieldD, negT])
      · exact typed_of_eq hx (by eqsimp [decBlock, Fin.append, Fin.addCases, fieldD, negT]))
    (fun f => Fin.elim0 f)
    (fun f => by
      fin_cases f; rw [hd5]
      fin_cases c
      · convert (fieldD_typed hΓ 0 hX) using 2
        all_goals eqsimp [decBlock, Ctor.ordinaryFieldExpr, Fin.append, Fin.addCases, fieldD, negT]
      · convert (fieldD_typed hΓ 1 hX) using 2
        all_goals eqsimp [decBlock, Ctor.ordinaryFieldExpr, Fin.append, Fin.addCases, fieldD, negT])
    (fun f => Fin.elim0 f)
    (by
      have := decT_typed hX
      rw [hd5]
      convert this using 2
      all_goals first
        | rfl
        | (funext i; exact i.elim0))
  convert h using 2

theorem instP_typed : E5[.nil] ⊢ (instP : Expr ζ5 0 0) : decT PT := by
  have h := Defeq.ctorDF (E := E5) (Γ := .nil) (η := ηD5) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps₁ := ![PT]) (ps₂ := ![PT]) (fds₁ := ![reflT]) (fds₂ := ![reflT])
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := ![.zero]) (recFieldLevels := fun f => Fin.elim0 f)
    (decPs PT_typed)
    (fun f => by
      fin_cases f; rw [hd5]
      exact typed_of_eq reflT_typed (by eqsimp [decBlock, Fin.append, Fin.addCases]))
    (fun f => Fin.elim0 f)
    (fun f => by
      fin_cases f; rw [hd5]
      convert (PT_typed : E5[.nil] ⊢ (PT : Expr ζ5 0 0) : .prop) using 2
      all_goals eqsimp [decBlock, Ctor.ordinaryFieldExpr, Fin.append, Fin.addCases])
    (fun f => Fin.elim0 f)
    (by
      have := decT_typed (PT_typed (Γ := .nil))
      rw [hd5]
      convert this using 2
      all_goals first
        | rfl
        | (funext i; exact i.elim0))
  unfold instP
  convert h using 2

theorem beta_typed5 {T a : Expr ζ5 0 n} {b B : Expr ζ5 0 (n + 1)} {l : Level 0}
    (hT : E5[Γ] ⊢ T : .sort l) (hb : E5[Γ.snoc T] ⊢ b : B) (ha : E5[Γ] ⊢ a : T) :
    E5[Γ] ⊢ .app (.lam T b) a ≡ b.inst a : B.inst a := by
  obtain ⟨l₂, hB⟩ := hb.regular
  have h1 := hB.inst_congr ha
  exact Defeq.beta hT hB hb ha (by simpa [Expr.inst, Expr.subst] using h1) (hb.inst_congr ha)

/-- The motive `fun (X : Prop) (_ : P = X) => Dec X`. -/
def motD : Expr ζ5 0 0 := .lam .prop (.lam (eqP PT #0) (decT #0))

theorem eqP_typed {a b : Expr ζ5 0 n} (ha : E5[Γ] ⊢ a : .prop) (hb : E5[Γ] ⊢ b : .prop) :
    E5[Γ] ⊢ eqP a b : .prop := by
  suffices h : E5[Γ] ⊢ eqP a b :
      .sort (E5.get ηeq5).block.level{fun _ : Fin 1 => (Level.succ .zero : Level 0)} by
    simpa [heq5, Eq.block] using h
  apply Defeq.indDF
  · intro p
    fin_cases p
    · rw [heq5]
      exact typed_of_eq .sortDF (by eqsimp)
    · rw [heq5]
      exact typed_of_eq ha (by eqsimp)
  · intro i
    fin_cases i
    rw [heq5]
    exact typed_of_eq hb (by eqsimp)

theorem h1D : E5[(#t[.prop] : Ctx ζ5 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩

theorem var1D : E5[(#t[.prop] : Ctx ζ5 0 0 1)] ⊢ (#0 : Expr ζ5 0 1) : .prop :=
  var_of_get h1D ⟨0, by decide⟩ (by nvsimp)

theorem motD_inner_typed : E5[(#t[.prop] : Ctx ζ5 0 0 1)] ⊢
    (.lam (eqP PT #0) (decT #0) : Expr ζ5 0 1) : .forallE (eqP PT #0) (.sort l1) := by
  have hE := eqP_typed (PT_typed) var1D
  have h2 : E5[(#t[.prop] : Ctx ζ5 0 0 1).snoc (eqP PT #0)] ⊢ ok := .snoc h1D ⟨_, hE⟩
  have hv : E5[(#t[.prop] : Ctx ζ5 0 0 1).snoc (eqP PT #0)] ⊢ (#0 : Expr ζ5 0 2) : .prop :=
    var_of_get h2 ⟨0, by decide⟩ (by eqsimp)
  exact .lamDF hE .sortDF .sortDF (decT_typed hv) (decT_typed hv)

theorem motD_typed : E5[.nil] ⊢ motD : .forallE .prop (.forallE (eqP PT #0) (.sort l1)) := by
  have hE := eqP_typed (PT_typed) var1D
  exact .lamDF .sortDF (.forallEDF hE .sortDF .sortDF) (.forallEDF hE .sortDF .sortDF)
    motD_inner_typed motD_inner_typed

/-- `motD b e ≡ Dec b`. -/
theorem motD_beta {b e : Expr ζ5 0 0} (hb : E5[.nil] ⊢ b : .prop) (he : E5[.nil] ⊢ e : eqP PT b) :
    E5[.nil] ⊢ .app (.app motD b) e ≡ decT b : .sort l1 := by
  have h1 := beta_typed5 (Γ := .nil) (T := .prop) .sortDF motD_inner_typed hb
  have hEb := eqP_typed (Γ := .nil) PT_typed hb
  have h1' : E5[.nil] ⊢ .app motD b ≡ .lam (eqP PT b) (decT b.wk) :
      .forallE (eqP PT b) (.sort l1) := by
    convert h1 using 2 <;> eqsimp [motD]
  have h2 := Defeq.appDF (Γ := .nil) hEb .sortDF h1' he .sortDF
  have hDw : E5[(Ctx.nil : Ctx ζ5 0 0 0).snoc (eqP PT b)] ⊢ decT b.wk : .sort l1 :=
    decT_typed (hb.wk _)
  have h3 := beta_typed5 (Γ := .nil) hEb hDw he
  have hw : (decT b.wk : Expr ζ5 0 1) = (decT b).wk := by eqsimp [decT]
  have h3' : E5[.nil] ⊢ .app (.lam (eqP PT b) (decT b.wk)) e ≡ decT b : .sort l1 := by
    convert h3 using 2
    · rw [hw, Expr.inst_wk]
    · simp [Expr.inst, Expr.subst]
  have h2' : E5[.nil] ⊢ .app (.app motD b) e ≡ .app (.lam (eqP PT b) (decT b.wk)) e : .sort l1 := by
    convert h2 using 2
    simp [Expr.inst, Expr.subst]
  exact h2'.trans h3'

/-- `@Eq.refl.{1} Prop P`, at the level function of `eqP`. -/
abbrev reflP : Expr ζ5 0 0 := .ctor ηeq5 0 0 (fun _ => l1) ![.prop, PT] Fin.elim0 Fin.elim0

theorem reflP_typed : E5[.nil] ⊢ reflP : eqP PT PT := by
  have h := reflA_typed (η := ηeq5) (Γ := .nil) (l := l1) heq5 (Defeq.sortDF (l := .zero)) PT_typed
  have e1 : reflP = reflA ηeq5 l1 .prop PT := by
    unfold reflA reflP; congr 1; funext i; fin_cases i; rfl
  have e2 : (eqP PT PT : Expr ζ5 0 0) = eqA ηeq5 l1 .prop PT PT := by
    simp only [eqP, eqA, Quot.eqApp]; congr 1; funext i; fin_cases i; rfl
  rw [e1, e2]; exact h

/-- `instQ := @Eq.rec Prop P (fun X _ => Dec X) (Dec.isTrue rfl) Q (propext P Q h) : Dec Q`. -/
def instQ : Expr ζ5 0 0 :=
  .recr ηeq5 0 (fun _ => l1) l1 ![.prop, PT] (fun _ => motD) (fun _ _ => instP) ![QF] peT

theorem instQ_typed : E5[.nil] ⊢ instQ : decT QF := by
  have hal : (E5.get ηeq5).block.RecAllowed l1 := by
    rw [heq5]; exact eqBlock_subsingleton
  have hps : ∀ p, E5[(Ctx.nil : Ctx ζ5 0 0 0)] ⊢ (![.prop, PT] : Fin 2 → Expr ζ5 0 0) p :
      (E5.get ηeq5).block.paramType (fun _ => l1) ![.prop, PT] p := by
    intro p; fin_cases p
    · rw [heq5]; exact typed_of_eq .sortDF (by eqsimp)
    · rw [heq5]; exact typed_of_eq PT_typed (by eqsimp)
  have hms : ∀ s, E5[(Ctx.nil : Ctx ζ5 0 0 0)] ⊢ (fun _ => motD) s :
      (E5.get ηeq5).block.motiveType ηeq5 (fun _ => l1) ![.prop, PT] l1 s := by
    intro s; fin_cases s; rw [heq5]; exact typed_of_eq motD_typed (by eqsimp [motD])
  have hmins : ∀ s c, E5[(Ctx.nil : Ctx ζ5 0 0 0)] ⊢ (fun _ _ => (instP : Expr ζ5 0 0)) s c :
      (E5.get ηeq5).block.caseFnType ηeq5 (fun _ => l1) ![.prop, PT] (fun _ => motD) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rw [caseFnType_Eq heq5]
    exact .defeqDF (motD_beta PT_typed reflP_typed).symm instP_typed
  have his : ∀ i, E5[(Ctx.nil : Ctx ζ5 0 0 0)] ⊢ (![QF] : Fin 1 → Expr ζ5 0 0) i :
      (E5.get ηeq5).block.indexType (fun _ => l1) 0 ![.prop, PT] ![QF] i := by
    intro i; fin_cases i; rw [heq5]; exact typed_of_eq QF_typed (by eqsimp)
  have hβ := motD_beta QF_typed pe_typed
  have h := Defeq.recrDF (E := E5) (Γ := .nil) (η := ηeq5) (s := 0) (ls := fun _ => l1) (l := l1)
    (ps₁ := ![.prop, PT]) (ps₂ := ![.prop, PT]) (ms₁ := fun _ => motD)
    (ms₂ := fun _ => motD) (mins₁ := fun _ _ => instP) (mins₂ := fun _ _ => instP)
    (is₁ := ![QF]) (is₂ := ![QF]) (maj₁ := peT) (maj₂ := peT) hal hps hms hmins his
    pe_typed (by rw [motiveResult_Eq]; exact hβ.left)
  rw [motiveResult_Eq] at h
  exact .defeqDF hβ h

end typing


theorem caseFnType_Dec0 {n : Nat} (ls : Fin 0 → Level 0) (ps : Fin 1 → Expr ζ5 0 n)
    (ms : Fin 1 → Expr ζ5 0 n) :
    (E5.get ηD5).block.caseFnType ηD5 ls ps ms 0 0 =
      .forallE (negT (ps 0)) (.app (ms 0).wk (.ctor ηD5 0 0 ls (fun i => (ps i).wk)
        ![.var (Fin.last n)] Fin.elim0)) := by
  rw [hd5]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL]
  first
    | exact Fin.ext (by simp)
    | exact ⟨Fin.ext (by simp), Fin.ext (by simp)⟩

theorem caseFnType_Dec1 {n : Nat} (ls : Fin 0 → Level 0) (ps : Fin 1 → Expr ζ5 0 n)
    (ms : Fin 1 → Expr ζ5 0 n) :
    (E5.get ηD5).block.caseFnType ηD5 ls ps ms 0 1 =
      .forallE (ps 0) (.app (ms 0).wk (.ctor ηD5 0 1 ls (fun i => (ps i).wk)
        ![.var (Fin.last n)] Fin.elim0)) := by
  rw [hd5]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL]
  first
    | exact Fin.ext (by simp)
    | exact ⟨Fin.ext (by simp), Fin.ext (by simp)⟩


/-! ## The program -/

section prog

theorem mB_inst5 {n : Nat} (a : Expr ζ5 0 n) : (mB ηB5 : Expr ζ5 0 (n + 1)).inst a = mB ηB5 := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

/-- The motive `fun _ : Dec Q => B`. -/
def motB {n : Nat} : Expr ζ5 0 n := .lam (decT QF) (mB ηB5)

theorem motB_beta {n : Nat} {Γ : Ctx ζ5 0 0 n} {a : Expr ζ5 0 n} (ha : E5[Γ] ⊢ a : decT QF) :
    E5[Γ] ⊢ .app motB a ≡ mB ηB5 : .sort l1 := by
  have h := Defeq.beta (t := decT QF) (e' := mB ηB5) (t' := .sort l1) (decT_typed QF_typed)
    .sortDF hB5 ha .sortDF (by rw [mB_inst5]; exact hB5)
  rw [mB_inst5] at h
  exact h

theorem motB_typed : E5[.nil] ⊢ (motB : Expr ζ5 0 0) : .forallE (decT QF) (.sort l1) :=
  .lamDF (decT_typed QF_typed) .sortDF .sortDF hB5 hB5

/-- The minor premises `fun _ => B.f` (`isFalse`) and `fun _ => B.t` (`isTrue`). -/
def minD : Fin 2 → Expr ζ5 0 0
  | 0 => .lam (negT QF) (mF ηB5)
  | 1 => .lam QF (mT ηB5)

theorem minD_typed (c : Fin 2) : E5[.nil] ⊢ minD c : .forallE (fieldD c QF) (mB ηB5) := by
  fin_cases c
  · exact .lamDF (fieldD_typed .nil 0 QF_typed) hB5 hB5 hF5 hF5
  · exact .lamDF (fieldD_typed .nil 1 QF_typed) hB5 hB5 hT5 hT5

theorem minTyD_hv (c : Fin 2) :
    E5[(#t[fieldD c QF] : Ctx ζ5 0 0 1)] ⊢ ok ∧
      E5[(#t[fieldD c QF] : Ctx ζ5 0 0 1)] ⊢ #0 : fieldD c QF := by
  have h1 : E5[(#t[fieldD c QF] : Ctx ζ5 0 0 1)] ⊢ ok := .snoc .nil ⟨_, fieldD_typed .nil c QF_typed⟩
  exact ⟨h1, var_of_get h1 ⟨0, by decide⟩ (by fin_cases c <;> eqsimp [fieldD, negT])⟩

theorem minTyD_defeq0 :
    E5[.nil] ⊢ (E5.get ηD5).block.caseFnType ηD5 Fin.elim0 ![QF] (fun _ => motB) 0 0 ≡
      .forallE (fieldD 0 QF) (mB ηB5) : .sort (.imax .zero l1) := by
  obtain ⟨h1, hv0⟩ := minTyD_hv 0
  have hβ := motB_beta (ctorD_typed h1 0 QF_typed hv0)
  rw [caseFnType_Dec0]
  have e : (Expr.app (motB : Expr ζ5 0 0).wk (.ctor ηD5 0 0 Fin.elim0
      (fun i => ((![QF] : Fin 1 → Expr ζ5 0 0) i).wk) ![.var (Fin.last 0)] Fin.elim0) :
      Expr ζ5 0 1) = .app motB (ctorD 0 QF #0) := by
    eqsimp [motB, ctorD]
  rw [e]
  exact .forallEDF (fieldD_typed .nil 0 QF_typed) hβ hβ

theorem minTyD_defeq1 :
    E5[.nil] ⊢ (E5.get ηD5).block.caseFnType ηD5 Fin.elim0 ![QF] (fun _ => motB) 0 1 ≡
      .forallE (fieldD 1 QF) (mB ηB5) : .sort (.imax .zero l1) := by
  obtain ⟨h1, hv0⟩ := minTyD_hv 1
  have hβ := motB_beta (ctorD_typed h1 1 QF_typed hv0)
  rw [caseFnType_Dec1]
  have e : (Expr.app (motB : Expr ζ5 0 0).wk (.ctor ηD5 0 1 Fin.elim0
      (fun i => ((![QF] : Fin 1 → Expr ζ5 0 0) i).wk) ![.var (Fin.last 0)] Fin.elim0) :
      Expr ζ5 0 1) = .app motB (ctorD 1 QF #0) := by
    eqsimp [motB, ctorD]
  rw [e]
  exact .forallEDF (fieldD_typed .nil 1 QF_typed) hβ hβ

theorem minTyD_defeq (c : Fin 2) :
    E5[.nil] ⊢ (E5.get ηD5).block.caseFnType ηD5 Fin.elim0 ![QF] (fun _ => motB) 0 c ≡
      .forallE (fieldD c QF) (mB ηB5) : .sort (.imax .zero l1) := by
  fin_cases c
  · exact minTyD_defeq0
  · exact minTyD_defeq1

theorem motiveType_D {n : Nat} (ls : Fin 0 → Level 0) (ps : Fin 1 → Expr ζ5 0 n) (l : Level 0) :
    (E5.get ηD5).block.motiveType ηD5 ls ps l 0 =
      .forallE (.ind ηD5 0 ls ps Fin.elim0) (.sort l) := by
  rw [hd5]
  simp! [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele]

theorem recAllowedD {l : Level 0} :
    (E5.get ηD5).block.RecAllowed l := by
  rw [hd5]
  have h : LeanLargeElim (decBlock (ζ := ζ5)) := Or.inl le_rfl
  exact Or.inl h.toLargeElim

/-- **The program**: `Dec.rec (motive := fun _ => B) (fun _ => B.f) (fun _ => B.t) instQ`. -/
def tD : Expr ζ5 0 0 :=
  .recr ηD5 0 Fin.elim0 l1 ![QF] (fun _ => motB) (fun _ c => minD c) Fin.elim0 instQ

theorem tD_typed : E5[.nil] ⊢ tD : mB ηB5 := by
  have hres : E5[.nil] ⊢ Inductive.motiveResult ((fun _ => motB) 0) Fin.elim0 (instQ : Expr ζ5 0 0) :
      .sort l1 := by
    simp only [Inductive.motiveResult, Expr.apps_zero]
    exact (motB_beta instQ_typed).left
  have h := Defeq.recrDF (E := E5) (Γ := .nil) (η := ηD5) (s := 0) (ls := Fin.elim0)
    (l := l1) (ps₁ := ![QF]) (ps₂ := ![QF])
    (ms₁ := fun _ => motB) (ms₂ := fun _ => motB) (mins₁ := fun _ c => minD c)
    (mins₂ := fun _ c => minD c) (is₁ := Fin.elim0) (is₂ := Fin.elim0) (maj₁ := instQ)
    (maj₂ := instQ) recAllowedD (decPs QF_typed) ?_ ?_ (fun i => Fin.elim0 i) instQ_typed hres
  · simp only [Inductive.motiveResult, Expr.apps_zero] at h
    exact Defeq.defeqDF (motB_beta instQ_typed) h
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _; rw [motiveType_D]; exact motB_typed
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    exact .defeqDF (minTyD_defeq c).symm (minD_typed c)

end prog

/-! ## Uses, fragment, erasure and run -/

section run

/-- Every head allowed: the certificates of `headOCc_E4` and `headOC_propAx` hold for every `A`. -/
def A5 : Allow ζ5 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

theorem uses_reflA {n : Nat} {Γ : Ctx ζ5 0 0 n} (pf : ProofOracle ζ5) (l : Level 0)
    (α a : Expr ζ5 0 n) : Uses pf A5 Γ (reflA ηeq5 l α a) := by
  unfold reflA; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem uses_ctorB {n : Nat} {Γ : Ctx ζ5 0 0 n} (pf : ProofOracle ζ5) (c : Fin 2) :
    Uses pf A5 Γ (.ctor ηB5 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) := by
  rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem uses_tD (pf : ProofOracle ζ5) : Uses pf A5 Ctx.nil tD := by
  unfold tD; rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · fin_cases c
    · show Uses _ _ _ (minD 0); unfold minD; rw [Uses]; exact Or.inr (uses_ctorB pf 0)
    · show Uses _ _ _ (minD 1); unfold minD; rw [Uses]; exact Or.inr (uses_ctorB pf 1)
  · unfold instQ; rw [Uses]
    refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
    · show Uses _ _ _ instP; unfold instP; rw [Uses]
      refine Or.inr ⟨trivial, fun f => ?_, fun f => f.elim0⟩
      fin_cases f; exact uses_reflA pf _ _ _
    · unfold peT; rw [Uses]; refine Or.inr ⟨?_, ?_⟩
      · rw [Uses]; refine Or.inr ⟨?_, by rw [Uses]; trivial⟩
        rw [Uses]; refine Or.inr ⟨?_, by rw [Uses]; trivial⟩
        rw [Uses]; exact Or.inr trivial
      · unfold hPQ; rw [Uses]
        refine Or.inr ⟨trivial, fun f => ?_, fun f => f.elim0⟩
        fin_cases f
        · show Uses _ _ _ (.lam PT reflF); rw [Uses]; exact Or.inr (uses_reflA pf _ _ _)
        · show Uses _ _ _ (.lam QF reflT); rw [Uses]; exact Or.inr (uses_reflA pf _ _ _)

theorem tD_frag : InFrag tD := by
  refine ⟨fun s c => ?_, ?_⟩
  · fin_cases c
    · show InFrag (minD 0); exact ⟨fun f => f.elim0, fun f => f.elim0⟩
    · show InFrag (minD 1); exact ⟨fun f => f.elim0, fun f => f.elim0⟩
  · refine ⟨fun s c => ?_, ?_⟩
    · exact ⟨fun f => by fin_cases f; exact ⟨fun f => f.elim0, fun f => f.elim0⟩, fun f => f.elim0⟩
    · refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, fun f => ?_, fun f => f.elim0⟩
      fin_cases f
      · exact ⟨fun f => f.elim0, fun f => f.elim0⟩
      · exact ⟨fun f => f.elim0, fun f => f.elim0⟩

/-- The erasure of `E5`: `Ep4`, `propext` to `□`. -/
abbrev Ep5 : ErParams ζ5 := EpSnoc Ep4 .box

/-- **The run of the erasure** at the oracle by level inference, checked by the kernel
(the fuel evaluator of λ□ and its soundness, `rfl`): `construct iidB 1 []`, i.e. `B.t`. -/
theorem tD_eval : Ev ρD (erS Ep5 (pfL E5) .nil tD) (.construct iidB 1 List.nil) := by
  rw [← erSS_eq Ep5 (pfL E5) tD .nil tD_frag]
  exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) rfl

end run

/-! ## The meta-theorem at `tD` -/

section main

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The head values of `E5`: those of `E4`, `none` for `propext`. -/
noncomputable abbrev H5 : HeadSem ζ5 (MR hm hi ρD) :=
  (H4 hm hi).snoc (sig := .const .axiom 0) fun _ => none

theorem HS5 : HeadSound E5 (MR hm hi ρD) (H5 hm hi) ν0 :=
  headSound_snoc_propext (structInterpK_classical _) (mE4 hm hi) wf4 heq4 hiff4 wf5 ν0

/-- **`vdecide` with `propext` in the closure**: from the run of the erasure of
`tD = Dec.rec (fun _ => B.f) (fun _ => B.t) (Eq.rec (Dec.isTrue rfl) (propext P Q h))`,
`⟦tD⟧ = ⟦B.t⟧` in the tower model of `E5`. Every hypothesis of `vdecide_structX_propext` is
discharged; the tower (`hm`, `hi`) is the only one left. -/
theorem vdecide_tD :
    den E5 (MR hm hi ρD) (H5 hm hi) ν0 Ctx.nil tD Fin.elim0 =
      den E5 (MR hm hi ρD) (H5 hm hi) ν0 Ctx.nil (mT ηB5) Fin.elim0 :=
  vdecide_structX_propext (structInterpK_classical _) (mE4 hm hi) wf4 heq4 hiff4 hc4
    (headOCc_E4 hm hi) A5 (pfL_ok wf5) tD_typed tD_frag (uses_tD _)
    (hfo_BK hm hi ρD wf5 (HS5 hm hi) hb5 (hWB1B hm hi rfl decBlock decSig_ne _ _)
      (fun _ _ _ _ _ _ => rfl))
    tD_eval

/-- **`vdecide_tD` in the tower of Metalean's inaccessibles** (`Cardinal.exists_inaccessibles`): no
hypothesis left. -/
theorem vdecide_tD_metalean :
    den E5 (MR Cardinal.inaccessible_strictMono.{u} Cardinal.inaccessible_isInaccessible ρD)
        (H5 Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil tD
        Fin.elim0 =
      den E5 (MR Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible ρD)
        (H5 Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil
        (mT ηB5) Fin.elim0 :=
  vdecide_tD Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible

end main

end NaturalModel.Struct3.PropAxRun
