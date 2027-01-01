import NaturalModel.Er.Gen.LevelInst
import NaturalModel.Er.Gen.InClass

/-!
# The bound on the universe levels of a program: statement

The end theorem is to be stated with a chain of `k` set universes. The levels of the program are finitely many (`instances`), but a typing
derivation may use a level that does not occur in the program, and the type checker returns only `PLift (E[Γ] ⊢ e : t)`, from which no level
can be read. This file has

* `DefeqB al E Γ a b t`: the judgement `Defeq` of Metalean with derivations in which every level satisfies `al`. The command `bounded_copy`
  makes it from the constructors of `Defeq`: each rule has one more premise, `JOk al a b t` for its conclusion. `DefeqB.defeq` and
  `defeqB_true` say that it is the same judgement if `al` is true everywhere.
* `LevelBound`: **the statement, without a proof**: if the check types the program, then all of the program that `e` reaches has
  derivations with levels up to `topLevel + 2`.
* `not_defeqB_sort`, `not_defeqB_example`: an example of a derivation that needs a level which does not occur in the program.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Lvl

open Lean Erasure EraseProof
open Metalean (Env Sigs Head Defeq)

/-! ## The judgement with bounded levels -/

/-- Every level of the term satisfies `al`. -/
def LvOK {ζ : Sigs} {ℓ : Nat} (al : Metalean.Level ℓ → Prop) : {n : Nat} → Metalean.Expr ζ ℓ n → Prop
  | _, .var _ => True
  | _, .sort l => al l
  | _, .const _ ls => ∀ i, al (ls i)
  | _, .ind _ _ ls ps is => (∀ i, al (ls i)) ∧ (∀ i, LvOK al (ps i)) ∧ ∀ i, LvOK al (is i)
  | _, .ctor _ _ _ ls ps fds rs => (∀ i, al (ls i)) ∧ (∀ i, LvOK al (ps i)) ∧ (∀ i, LvOK al (fds i)) ∧ ∀ i, LvOK al (rs i)
  | _, .recr _ _ ls l ps ms mins is maj => (∀ i, al (ls i)) ∧ al l ∧ (∀ i, LvOK al (ps i)) ∧ (∀ i, LvOK al (ms i)) ∧
      (∀ s c, LvOK al (mins s c)) ∧ (∀ i, LvOK al (is i)) ∧ LvOK al maj
  | _, .quot _ l a r => al l ∧ LvOK al a ∧ LvOK al r
  | _, .quotMk _ l a r x => al l ∧ LvOK al a ∧ LvOK al r ∧ LvOK al x
  | _, .quotLift _ l₁ l₂ a r b f h x => al l₁ ∧ al l₂ ∧ LvOK al a ∧ LvOK al r ∧ LvOK al b ∧ LvOK al f ∧ LvOK al h ∧ LvOK al x
  | _, .quotInd _ l a r b f x => al l ∧ LvOK al a ∧ LvOK al r ∧ LvOK al b ∧ LvOK al f ∧ LvOK al x
  | _, .app f a => LvOK al f ∧ LvOK al a
  | _, .lam t b => LvOK al t ∧ LvOK al b
  | _, .forallE t b => LvOK al t ∧ LvOK al b
  | _, .letE t v b => LvOK al t ∧ LvOK al v ∧ LvOK al b

/-- Every level of a judgement satisfies `al`. -/
def JOk {ζ : Sigs} {ℓ : Nat} (al : Metalean.Level ℓ → Prop) {n : Nat} (a b t : Metalean.Expr ζ ℓ n) : Prop :=
  LvOK al a ∧ LvOK al b ∧ LvOK al t

open Meta in
/-- Declares `DefeqB`: the constructors of `Metalean.Defeq` with the premise `JOk al` for the conclusion. -/
elab "bounded_copy" : command => Elab.Command.liftTermElabM do
  let old := ``Metalean.Defeq
  let new := `NaturalModel.E4.Gen.Lvl.DefeqB
  let iv ← getConstInfoInduct old
  let us := iv.levelParams.map mkLevelParam
  unless iv.numParams == 3 do throwError "other parameters"
  -- under the parameters `ζ E ℓ` and `al`
  let under (bi : BinderInfo) (ty : Lean.Expr) (k : Array Lean.Expr → Lean.Expr → Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
    forallBoundedTelescope ty (some 3) fun ps body => do
      withLocalDecl `al bi (← mkArrow (mkApp (mkConst ``Metalean.Level) ps[2]!) (mkSort 0)) fun al => do
        mkForallFVars (ps.push al) (← k ps al body)
  let type ← under .default iv.type fun _ _ body => return body
  let ctors ← iv.ctors.mapM fun c => do
    let ci ← getConstInfo c
    let ty ← under .implicit ci.type fun ps al body => do
      forallTelescope body fun ys concl => do
        let as := concl.getAppArgs
        unless concl.getAppFn.isConstOf old && as.size == 8 do throwError "other conclusion {concl}"
        let h := mkAppN (mkConst ``JOk) #[ps[0]!, ps[2]!, al, as[3]!, as[5]!, as[6]!, as[7]!]
        return (← mkForallFVars ys (← mkArrow h concl)).replace fun e =>
          if e == mkAppN (mkConst old us) ps then some (mkAppN (mkConst new us) (ps.push al)) else none
    return { name := new ++ c.componentsRev.head!, type := ty : Constructor }
  addDecl (.inductDecl iv.levelParams 4 ({ name := new, type := type, ctors := ctors } :: .nil) false)
  mkCasesOn new
  mkRecOn new

bounded_copy

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {al : Metalean.Level ℓ → Prop}

/-- A derivation with a bound is a derivation. -/
theorem DefeqB.defeq {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {a b t : Metalean.Expr ζ ℓ n} (h : DefeqB E al Γ a b t) : Defeq E Γ a b t := by
  induction h with
  | var _ _ i1 => exact .var i1
  | symm _ _ i1 => exact .symm i1
  | trans _ _ _ i1 i2 => exact .trans i1 i2
  | sortDF _ => exact .sortDF
  | constDF _ _ i1 => exact .constDF i1
  | indDF _ _ _ i1 i2 => exact .indDF i1 i2
  | ctorDF _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .ctorDF i1 i2 i3 i4 i5 i6
  | recrDF h _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .recrDF h i1 i2 i3 i4 i5 i6
  | appDF _ _ _ _ _ _ i1 i2 i3 i4 i5 => exact .appDF i1 i2 i3 i4 i5
  | lamDF _ _ _ _ _ _ i1 i2 i3 i4 i5 => exact .lamDF i1 i2 i3 i4 i5
  | forallEDF _ _ _ _ i1 i2 i3 => exact .forallEDF i1 i2 i3
  | defeqDF _ _ _ i1 i2 => exact .defeqDF i1 i2
  | beta _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .beta i1 i2 i3 i4 i5 i6
  | zeta _ _ _ _ _ i1 i2 i3 i4 => exact .zeta i1 i2 i3 i4
  | eta _ _ _ _ _ _ i1 i2 i3 i4 i5 => exact .eta i1 i2 i3 i4 i5
  | etaStruct h _ _ _ _ i1 i2 i3 => exact .etaStruct h i1 i2 i3
  | proofIrrel _ _ _ _ i1 i2 i3 => exact .proofIrrel i1 i2 i3
  | iota h _ _ _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 i7 i8 => exact .iota h i1 i2 i3 i4 i5 i6 i7 i8
  | quotDF _ _ _ i1 i2 => exact .quotDF i1 i2
  | quotMkDF _ _ _ _ i1 i2 i3 => exact .quotMkDF i1 i2 i3
  | quotLiftDF _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .quotLiftDF i1 i2 i3 i4 i5 i6
  | quotIndDF _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .quotIndDF i1 i2 i3 i4 i5 i6
  | quotIota _ _ _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 i7 i8 => exact .quotIota i1 i2 i3 i4 i5 i6 i7 i8
  | delta _ _ _ i1 i2 => exact .delta i1 i2

theorem lvOK_true {n : Nat} (e : Metalean.Expr ζ ℓ n) : LvOK (fun _ => True) e := by
  induction e <;> simp_all [LvOK]

/-- Every derivation is one without a bound: the copy has all rules. -/
theorem defeqB_true {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {a b t : Metalean.Expr ζ ℓ n} (h : Defeq E Γ a b t) :
    DefeqB E (fun _ => True) Γ a b t := by
  have j {n : Nat} {a b t : Metalean.Expr ζ ℓ n} : JOk (fun _ => True) a b t := ⟨lvOK_true a, lvOK_true b, lvOK_true t⟩
  induction h with
  | var _ i1 => exact .var i1 j
  | symm _ i1 => exact .symm i1 j
  | trans _ _ i1 i2 => exact .trans i1 i2 j
  | sortDF => exact .sortDF j
  | constDF _ i1 => exact .constDF i1 j
  | indDF _ _ i1 i2 => exact .indDF i1 i2 j
  | ctorDF _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .ctorDF i1 i2 i3 i4 i5 i6 j
  | recrDF h _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .recrDF h i1 i2 i3 i4 i5 i6 j
  | appDF _ _ _ _ _ i1 i2 i3 i4 i5 => exact .appDF i1 i2 i3 i4 i5 j
  | lamDF _ _ _ _ _ i1 i2 i3 i4 i5 => exact .lamDF i1 i2 i3 i4 i5 j
  | forallEDF _ _ _ i1 i2 i3 => exact .forallEDF i1 i2 i3 j
  | defeqDF _ _ i1 i2 => exact .defeqDF i1 i2 j
  | beta _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .beta i1 i2 i3 i4 i5 i6 j
  | zeta _ _ _ _ i1 i2 i3 i4 => exact .zeta i1 i2 i3 i4 j
  | eta _ _ _ _ _ i1 i2 i3 i4 i5 => exact .eta i1 i2 i3 i4 i5 j
  | etaStruct h _ _ _ i1 i2 i3 => exact .etaStruct h i1 i2 i3 j
  | proofIrrel _ _ _ i1 i2 i3 => exact .proofIrrel i1 i2 i3 j
  | iota h _ _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 i7 i8 => exact .iota h i1 i2 i3 i4 i5 i6 i7 i8 j
  | quotDF _ _ i1 i2 => exact .quotDF i1 i2 j
  | quotMkDF _ _ _ i1 i2 i3 => exact .quotMkDF i1 i2 i3 j
  | quotLiftDF _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .quotLiftDF i1 i2 i3 i4 i5 i6 j
  | quotIndDF _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .quotIndDF i1 i2 i3 i4 i5 i6 j
  | quotIota _ _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 i7 i8 => exact .quotIota i1 i2 i3 i4 i5 i6 i7 i8 j
  | delta _ _ i1 i2 => exact .delta i1 i2 j

/-! ## The levels of a program -/

/-- The levels of the sorts and of the constants of a term. -/
def levelsOf : Lean.Expr → List Lean.Level
  | .sort u => u :: .nil
  | .const _ us => us
  | .app f a => levelsOf f ++ levelsOf a
  | .lam _ A b _ | .forallE _ A b _ => levelsOf A ++ levelsOf b
  | .letE _ T v b _ => levelsOf T ++ levelsOf v ++ levelsOf b
  | .mdata _ e | .proj _ _ e => levelsOf e
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => .nil

/-- The largest value of the levels of `ts` at the values `ns` of the parameters. -/
def topOf (lps : List Name) (ns : List Nat) (ts : List Lean.Expr) : Nat :=
  (ts.flatMap levelsOf).foldl (fun m u => max m (evalL lps ns u)) 0

/-- **The largest ground level** of the term `e` and of the declarations of `P` at the instances `W`. -/
def topLevel (P : List ConstantInfo) (W : Insts) (e : Lean.Expr) : Nat :=
  P.foldl (fun m ci => (W.getD ci.name .nil).foldl (fun m ns => max m (topOf ci.levelParams ns (termsOf (fun _ => none) ci))) m)
    (topOf .nil .nil (e :: .nil))

/-! ## The statement -/

/-- The level has at most the value `k` if the parameters have the values `ns`. -/
def LeAt {ℓ : Nat} (ns : List Nat) (k : Nat) (l : Metalean.Level ℓ) : Prop := l.eval (fun i => ns.getD i.val 0) ≤ k

/-- The value of a definition, a theorem or an opaque constant. -/
def valueOf? : ConstantInfo → Option Lean.Expr
  | .defnInfo d => some d.value
  | .thmInfo d => some d.value
  | .opaqueInfo d => some d.value
  | _ => none

/-- The declarations of `P` have, at the instances `W`, derivations with levels up to `k`: the type is a type, and the value has it. -/
def BoundAt {P : List ConstantInfo} (g : ProgModel.Gen.GEnv P) (W : Insts) (k : Nat) : Prop :=
  ∀ ci ∈ P, ∀ ns, In (ci.name, ns) W → ∀ t, TrM g.E g.B ci.levelParams .nil .nil ci.type t →
    (∃ l, DefeqB g.E (LeAt ns k) .nil t t (.sort l)) ∧
    ∀ v, valueOf? ci = some v → ∀ a, TrM g.E g.B ci.levelParams .nil .nil v a → DefeqB g.E (LeAt ns k) .nil a a t

/-- **The bound, as a statement without a proof.** `Q`: the declarations of `P` in blocks, the newest first. If the check types the
program (`srcTyped`, a part of `inClass`: `srcTyped_run`), and `M` is the largest ground level of the instances that `e` reaches, then
the main term and these instances have derivations with levels up to `M + 2`.

Why `M + 2`: the program has terms with levels up to `M`. The type of `Sort M` is `Sort (M + 1)`, and the rules ask for a sort of each type
(`Defeq.lamDF`: `t' : sort l₂`, for the type `t'` of the body), so of `Sort (M + 1)`, too. -/
def LevelBound : Prop :=
  ∀ (P : List ConstantInfo) (Q : List (List ConstantInfo)) (pos : Name → Option Nat) (e : Lean.Expr) (k : Nat) (g : ProgModel.Gen.GEnv P),
    buildEnvQ k P.length P = .ok g → (pre? g.E).isSome = true → eqB g.E g.B = true →
    (∀ ci, ci ∈ P ↔ ∃ b ∈ Q, ci ∈ b) → orderedB pos (progAll (fun _ => none) Q) = true →
    ∀ p, natTermAt g k k e = some p →
      let W := instances (fun _ => none) Q e
      let M := topLevel P W e
      DefeqB g.E (LeAt .nil (M + 2)) .nil p.1.2 p.1.2 (Test.NVL.mN p.1.1) ∧ BoundAt g W (M + 2)

/-- What an accepted check gives: the premises of `LevelBound` on `g` and `p`. -/
theorem srcTyped_run {k : Nat} {P : List ConstantInfo} {e : Lean.Expr} (h : srcTyped k P e = true) :
    ∃ g, buildEnvQ k P.length P = .ok g ∧ (pre? g.E).isSome = true ∧ eqB g.E g.B = true ∧ ∃ p, natTermAt g k k e = some p := by
  unfold srcTyped at h
  split at h
  · cases h
  · rename_i g hg
    simp only [Bool.and_eq_true] at h
    exact ⟨g, hg, h.1.1, h.1.2, Option.isSome_iff_exists.1 h.2⟩

/-! ## An example -/

/-- `Sort l` occurs in no derivation in which the level `l + 1` is not allowed. -/
theorem not_defeqB_sort {l : Metalean.Level ℓ} (hl : ¬ al l.succ) {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {a b t : Metalean.Expr ζ ℓ n}
    (h : DefeqB E al Γ a b t) : a ≠ .sort l ∧ b ≠ .sort l := by
  induction h with
  | sortDF j => constructor <;> (intro h; cases h; exact hl j.2.2)
  | symm _ _ i1 => exact ⟨i1.2, i1.1⟩
  | trans _ _ _ i1 i2 => exact ⟨i1.1, i2.2⟩
  | defeqDF _ _ _ _ i2 => exact i2
  | beta _ _ _ _ _ _ _ _ _ _ _ _ i6 => exact ⟨nofun, i6.1⟩
  | zeta _ _ _ _ _ _ _ _ i4 => exact ⟨nofun, i4.1⟩
  | eta _ _ _ _ _ _ _ _ _ _ i5 => exact ⟨nofun, i5.1⟩
  | etaStruct _ _ _ _ _ _ i2 i3 => exact ⟨i3.1, i2.1⟩
  | proofIrrel _ _ _ _ _ i2 i3 => exact ⟨i2.1, i3.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i8 => exact ⟨nofun, i8.1⟩
  | delta _ _ _ _ i2 => exact ⟨nofun, i2.1⟩
  | var | constDF | indDF | ctorDF | recrDF | appDF | lamDF | forallEDF | quotDF | quotMkDF | quotLiftDF | quotIndDF =>
    exact ⟨nofun, nofun⟩

/-- The same for a function on `Sort l`. -/
theorem not_defeqB_lam {l : Metalean.Level ℓ} (hl : ¬ al l.succ) {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {a b t : Metalean.Expr ζ ℓ n}
    (h : DefeqB E al Γ a b t) : (∀ c, a ≠ .lam (.sort l) c) ∧ ∀ c, b ≠ .lam (.sort l) c := by
  induction h with
  | lamDF h1 =>
    constructor <;> (intro c h; cases h)
    · exact (not_defeqB_sort hl h1).1 rfl
    · exact (not_defeqB_sort hl h1).2 rfl
  | symm _ _ i1 => exact ⟨i1.2, i1.1⟩
  | trans _ _ _ i1 i2 => exact ⟨i1.1, i2.2⟩
  | defeqDF _ _ _ _ i2 => exact i2
  | beta _ _ _ _ _ _ _ _ _ _ _ _ i6 => exact ⟨nofun, i6.1⟩
  | zeta _ _ _ _ _ _ _ _ i4 => exact ⟨nofun, i4.1⟩
  | eta h1 _ _ _ _ _ _ _ _ _ i5 =>
    refine ⟨?_, i5.1⟩
    intro c h
    cases h
    exact (not_defeqB_sort hl h1).1 rfl
  | etaStruct _ _ _ _ _ _ i2 i3 => exact ⟨i3.1, i2.1⟩
  | proofIrrel _ _ _ _ _ i2 i3 => exact ⟨i2.1, i3.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i8 => exact ⟨nofun, i8.1⟩
  | delta _ _ _ _ i2 => exact ⟨nofun, i2.1⟩
  | var | sortDF | constDF | indDF | ctorDF | recrDF | appDF | forallEDF | quotDF | quotMkDF | quotLiftDF | quotIndDF =>
    exact ⟨nofun, nofun⟩

/-- The same for an application of such a function. -/
theorem not_defeqB_app {l : Metalean.Level ℓ} (hl : ¬ al l.succ) {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {a b t : Metalean.Expr ζ ℓ n}
    (h : DefeqB E al Γ a b t) : (∀ c d, a ≠ .app (.lam (.sort l) c) d) ∧ ∀ c d, b ≠ .app (.lam (.sort l) c) d := by
  induction h with
  | appDF _ _ h3 =>
    constructor <;> (intro c d h; cases h)
    · exact (not_defeqB_lam hl h3).1 _ rfl
    · exact (not_defeqB_lam hl h3).2 _ rfl
  | symm _ _ i1 => exact ⟨i1.2, i1.1⟩
  | trans _ _ _ i1 i2 => exact ⟨i1.1, i2.2⟩
  | defeqDF _ _ _ _ i2 => exact i2
  | beta h1 _ _ _ _ _ _ _ _ _ _ _ i6 =>
    refine ⟨?_, i6.1⟩
    intro c d h
    cases h
    exact (not_defeqB_sort hl h1).1 rfl
  | zeta _ _ _ _ _ _ _ _ i4 => exact ⟨nofun, i4.1⟩
  | eta _ _ _ _ _ _ _ _ _ _ i5 => exact ⟨nofun, i5.1⟩
  | etaStruct _ _ _ _ _ _ i2 i3 => exact ⟨i3.1, i2.1⟩
  | proofIrrel _ _ _ _ _ i2 i3 => exact ⟨i2.1, i3.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i8 => exact ⟨nofun, i8.1⟩
  | delta _ _ _ _ i2 => exact ⟨nofun, i2.1⟩
  | var | sortDF | constDF | indDF | ctorDF | recrDF | lamDF | forallEDF | quotDF | quotMkDF | quotLiftDF | quotIndDF =>
    exact ⟨nofun, nofun⟩

/-- **The example**: `(fun _ : Type => c) d`, as `(fun _ : Type => 0) Nat`. Its largest level is that of `Type = Sort 1`, and each
derivation has the level 2, in every environment and at every type. -/
theorem not_defeqB_example {Γ : Metalean.Ctx ζ 0 0 0} (c : Metalean.Expr ζ 0 1) (d t : Metalean.Expr ζ 0 0) :
    ¬ DefeqB E (LeAt .nil 1) Γ (.app (.lam (.sort .one) c) d) (.app (.lam (.sort .one) c) d) t := fun h =>
  (not_defeqB_app (by simp [LeAt, Metalean.Level.one]) h).1 _ _ rfl

/-- The source of the example: a term of type `Nat`. -/
example : Nat := (fun _ : Type => Nat.zero) Nat
def exampleTerm : Lean.Expr := .app (.lam `x (.sort (.succ .zero)) (.const ``Nat.zero .nil) .default) (.const ``Nat .nil)
#guard topOf .nil .nil (exampleTerm :: .nil) == 1

end NaturalModel.E4.Gen.Lvl
