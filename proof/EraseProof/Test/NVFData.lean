import EraseProof.Test.NV1Data

/-!
# A program with `if`: the input data

    inductive B | f | t
    def useIf : B := if True then B.t else B.f    -- `@ite B True instDecidableTrue B.t B.f`
    set_option erase.reduceInstances true in
    set_option erase.ifsAsCases true in
    #erase useIf                                  -- evaluates to B.t

`B` is that of `Test/NV1Data.lean`; the other declarations are `Init`'s. The declarations as Lean
v4.35.0 has them (the dependency closure of `useIf`, binder names without their macro scopes),
newest first: `P = [useIf, ite, dite, instDecidableTrue, Decidable.isTrue, trivial, True.rec,
True.intro, True, Decidable.reflects_decide, Decidable.decide, Decidable.rec, Decidable.intro,
Decidable, Bool.Reflects, Not, False.rec, False, Bool.Reflects.match_1, Bool.casesOn, Bool.rec,
Bool.false, Bool.true, Bool, B.rec, B.f, B.t, B]`. `ite` unfolds to `dite`, a `Bool.casesOn` on
`Decidable.decide c h` (the first field of the structure `Decidable`) whose alternatives take the
proof `Decidable.reflects_decide c h`. Under `erase.reduceInstances` and `erase.ifsAsCases`,
`#erase` reads the view `EnvView.withValues env m` where `reducedValues (.const useIf []) false
true` returns `m = {useIf ↦ @Bool.casesOn.{1} (fun _ => B) Bool.true B.f B.t}`: `simp only
[ite_eq_casesOn]` rewrites `useIf`'s body to `@Bool.casesOn.{1} (fun _ => B) (@Decidable.decide
True instDecidableTrue) B.f B.t`, then `Meta.unfoldProjInst?` unfolds the instance to
`Decidable.intro True Bool.true trivial` and projects the field `Bool.true`; the kernel accepts the
declaration `useIf's body = new body` with `simp`'s proof. Of the ten reachable definitions only
`useIf`'s body changes. So `#erase` erases `P'`, which is `P` with `useIf`'s value replaced by
`@Bool.casesOn.{1} (fun _ => B) Bool.true B.f B.t`. The views `view` and `view'` are `P` and `P'`
as lists, with `Init`'s inline attributes (`@[macro_inline]` on `ite` and `dite`, `@[inline]` on
`Decidable.isTrue`, `Bool.Reflects` and `Bool.Reflects.match_1`), no `@[extern]` or
`implemented_by` attribute; the configuration is the default one.
-/

open Lean Erasure

namespace EraseProof.Test.NVF

open EraseProof.Test.NV1 (tB cF cT B_ind Bf_ctor Bt_ctor B_rec)

/-- `Prop` -/
def prop : Expr := .sort .zero
def tBool : Expr := .const `Bool []
def bF : Expr := .const `Bool.false []
def bT : Expr := .const `Bool.true []
def tTrue : Expr := .const `True []
def tFalse : Expr := .const `False []
def tDec : Expr := .const `Decidable []
def tRefl : Expr := .const `Bool.Reflects []
def tNot : Expr := .const `Not []

/-! ## `Bool` -/

def Bool_ind : InductiveVal :=
  { name := `Bool, levelParams := [], type := .sort (.succ .zero), numParams := 0,
    numIndices := 0, all := [`Bool], ctors := [`Bool.false, `Bool.true], numNested := 0,
    isRec := false, isUnsafe := false, isReflexive := false }

def Boolf_ctor : ConstructorVal :=
  { name := `Bool.false, levelParams := [], type := tBool, induct := `Bool, cidx := 0,
    numParams := 0, numFields := 0, isUnsafe := false }

def Boolt_ctor : ConstructorVal :=
  { name := `Bool.true, levelParams := [], type := tBool, induct := `Bool, cidx := 1,
    numParams := 0, numFields := 0, isUnsafe := false }

/-- `(t : Bool) → Sort u` -/
def motTyBool : Expr := .forallE `t tBool (.sort (.param `u)) .default

/-- `{motive : Bool → Sort u} → (false : motive false) → (true : motive true) → (t : Bool) →
motive t` -/
def recTyBool : Expr :=
  .forallE `motive motTyBool
    (.forallE `false (.app (.bvar 0) bF)
      (.forallE `true (.app (.bvar 1) bT)
        (.forallE `t tBool (.app (.bvar 3) (.bvar 0)) .default) .default) .default) .implicit

def recRhsBool (i : Nat) : Expr :=
  .lam `motive motTyBool
    (.lam `false (.app (.bvar 0) bF) (.lam `true (.app (.bvar 1) bT) (.bvar i) .default) .default)
    .default

def Bool_rec : RecursorVal :=
  { name := `Bool.rec, levelParams := [`u], type := recTyBool, all := [`Bool], numParams := 0,
    numIndices := 0, numMotives := 1, numMinors := 2,
    rules := [{ ctor := `Bool.false, nfields := 0, rhs := recRhsBool 1 },
              { ctor := `Bool.true, nfields := 0, rhs := recRhsBool 0 }],
    k := false, isUnsafe := false }

/-- `{motive : Bool → Sort u} → (t : Bool) → motive false → motive true → motive t` -/
def casesOnTyBool : Expr :=
  .forallE `motive motTyBool
    (.forallE `t tBool
      (.forallE `false (.app (.bvar 1) bF)
        (.forallE `true (.app (.bvar 2) bT) (.app (.bvar 3) (.bvar 2)) .default) .default) .default)
    .implicit

/-- `fun {motive} t false true => @Bool.rec motive false true t` -/
def casesOnValBool : Expr :=
  .lam `motive motTyBool
    (.lam `t tBool
      (.lam `false (.app (.bvar 1) bF)
        (.lam `true (.app (.bvar 2) bT)
          (.app (.app (.app (.app (.const `Bool.rec [.param `u]) (.bvar 3)) (.bvar 1)) (.bvar 0))
            (.bvar 2)) .default) .default) .default) .implicit

def Bool_casesOn : DefinitionVal :=
  { name := `Bool.casesOn, levelParams := [`u], type := casesOnTyBool, value := casesOnValBool,
    hints := .abbrev, safety := .safe, all := [`Bool.casesOn] }

/-! ## `Bool.Reflects` and its matcher -/

/-- `Bool → Prop → Sort u_1` -/
def m1MotTy : Expr := .forallE `x tBool (.forallE `x prop (.sort (.param `u_1)) .default) .default

/-- `(p : Prop) → motive b p`, the motive `k` binders out. -/
def m1AltTy (k : Nat) (b : Expr) : Expr := .forallE `p prop (.app (.app (.bvar k) b) (.bvar 0)) .default

/-- `(motive : Bool → Prop → Sort u_1) → (x : Bool) → (x : Prop) → ((p : Prop) → motive false p)
→ ((p : Prop) → motive true p) → motive x x` -/
def m1Ty : Expr :=
  .forallE `motive m1MotTy (.forallE `x tBool (.forallE `x prop
    (.forallE `h_1 (m1AltTy 3 bF) (.forallE `h_2 (m1AltTy 4 bT)
      (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2)) .default) .default) .default) .default) .default

/-- `fun motive x x' h_1 h_2 => @Bool.casesOn (fun x => motive x x') x (h_1 x') (h_2 x')` -/
def m1Val : Expr :=
  .lam `motive m1MotTy (.lam `x tBool (.lam `x prop
    (.lam `h_1 (m1AltTy 3 bF) (.lam `h_2 (m1AltTy 4 bT)
      (.app (.app (.app (.app (.const `Bool.casesOn [.param `u_1])
          (.lam `x tBool (.app (.app (.bvar 5) (.bvar 0)) (.bvar 3)) .default))
        (.bvar 3)) (.app (.bvar 1) (.bvar 2))) (.app (.bvar 0) (.bvar 2)))
      .default) .default) .default) .default) .default

def m1_def : DefinitionVal :=
  { name := `Bool.Reflects.match_1, levelParams := [`u_1], type := m1Ty, value := m1Val,
    hints := .abbrev, safety := .safe, all := [`Bool.Reflects.match_1] }

/-! ## `False` and `Not` -/

def False_ind : InductiveVal :=
  { name := `False, levelParams := [], type := prop, numParams := 0, numIndices := 0,
    all := [`False], ctors := [], numNested := 0, isRec := false, isUnsafe := false,
    isReflexive := false }

/-- `(motive : False → Sort u) → (t : False) → motive t` -/
def False_rec : RecursorVal :=
  { name := `False.rec, levelParams := [`u],
    type := .forallE `motive (.forallE `t tFalse (.sort (.param `u)) .default)
      (.forallE `t tFalse (.app (.bvar 1) (.bvar 0)) .default) .default,
    all := [`False], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0,
    rules := [], k := false, isUnsafe := false }

/-- `fun a => a → False` -/
def not_def : DefinitionVal :=
  { name := `Not, levelParams := [], type := .forallE `a prop prop .default,
    value := .lam `a prop (.forallE `a (.bvar 0) tFalse .default) .default, hints := .regular 1,
    safety := .safe, all := [`Not] }

/-- `fun x x' => Bool.Reflects.match_1.{1} (fun _ _ => Prop) x x' (fun p => Not p) (fun p => p)` -/
def reflVal : Expr :=
  .lam `x tBool (.lam `x prop
    (.app (.app (.app (.app (.app (.const `Bool.Reflects.match_1 [.succ .zero])
        (.lam `x tBool (.lam `x prop prop .default) .default)) (.bvar 1)) (.bvar 0))
      (.lam `p prop (.app tNot (.bvar 0)) .default)) (.lam `p prop (.bvar 0) .default))
    .default) .default

def refl_def : DefinitionVal :=
  { name := `Bool.Reflects, levelParams := [],
    type := .forallE `a tBool (.forallE `a prop prop .default) .default, value := reflVal,
    hints := .abbrev, safety := .safe, all := [`Bool.Reflects] }

/-! ## `Decidable` -/

def Dec_ind : InductiveVal :=
  { name := `Decidable, levelParams := [], type := .forallE `p prop (.sort (.succ .zero)) .default,
    numParams := 1, numIndices := 0, all := [`Decidable], ctors := [`Decidable.intro],
    numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }

/-- `{p : Prop} → (decide : Bool) → Bool.Reflects decide p → Decidable p` -/
def Dec_intro : ConstructorVal :=
  { name := `Decidable.intro, levelParams := [],
    type := .forallE `p prop (.forallE `decide tBool
      (.forallE `reflects_decide (.app (.app tRefl (.bvar 0)) (.bvar 1)) (.app tDec (.bvar 2))
        .default) .default) .implicit,
    induct := `Decidable, cidx := 0, numParams := 1, numFields := 2, isUnsafe := false }

/-- `(t : Decidable p) → Sort u`, under `p`. -/
def decMotTy : Expr := .forallE `t (.app tDec (.bvar 0)) (.sort (.param `u)) .default

/-- `(decide : Bool) → (reflects_decide : Bool.Reflects decide p) → motive (Decidable.intro p
decide reflects_decide)`, under `p motive`. -/
def decMinTy : Expr :=
  .forallE `decide tBool (.forallE `reflects_decide (.app (.app tRefl (.bvar 0)) (.bvar 2))
    (.app (.bvar 2) (.app (.app (.app (.const `Decidable.intro []) (.bvar 3)) (.bvar 1)) (.bvar 0)))
    .default) .default

def decRhs : Expr :=
  .lam `p prop (.lam `motive decMotTy (.lam `intro decMinTy
    (.lam `decide tBool (.lam `reflects_decide (.app (.app tRefl (.bvar 0)) (.bvar 3))
      (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) .default) .default) .default) .default) .default

def Dec_rec : RecursorVal :=
  { name := `Decidable.rec, levelParams := [`u],
    type := .forallE `p prop (.forallE `motive decMotTy (.forallE `intro decMinTy
      (.forallE `t (.app tDec (.bvar 2)) (.app (.bvar 2) (.bvar 0)) .default) .default) .implicit)
      .implicit,
    all := [`Decidable], numParams := 1, numIndices := 0, numMotives := 1, numMinors := 1,
    rules := [{ ctor := `Decidable.intro, nfields := 2, rhs := decRhs }], k := false,
    isUnsafe := false }

/-- `fun p [self : Decidable p] => self.1` -/
def decide_def : DefinitionVal :=
  { name := `Decidable.decide, levelParams := [],
    type := .forallE `p prop (.forallE `self (.app tDec (.bvar 0)) tBool .instImplicit) .default,
    value := .lam `p prop
      (.lam `self (.app tDec (.bvar 0)) (.proj `Decidable 0 (.bvar 0)) .instImplicit) .default,
    hints := .abbrev, safety := .safe, all := [`Decidable.decide] }

/-- `(p : Prop) → [self : Decidable p] → Bool.Reflects (Decidable.decide p self) p`, a theorem
(its value, the projection `self.2`, is not used). -/
def rdTy : Expr :=
  .forallE `p prop (.forallE `self (.app tDec (.bvar 0))
    (.app (.app tRefl (.app (.app (.const `Decidable.decide []) (.bvar 1)) (.bvar 0))) (.bvar 1))
    .instImplicit) .default

def rd_thm : TheoremVal :=
  { name := `Decidable.reflects_decide, levelParams := [], type := rdTy,
    value := .lam `p prop (.lam `self (.app tDec (.bvar 0)) (.proj `Decidable 1 (.bvar 0))
      .instImplicit) .default,
    all := [`Decidable.reflects_decide] }

/-! ## `True`, `trivial`, `Decidable.isTrue` and `instDecidableTrue` -/

def True_ind : InductiveVal :=
  { name := `True, levelParams := [], type := prop, numParams := 0, numIndices := 0,
    all := [`True], ctors := [`True.intro], numNested := 0, isRec := false, isUnsafe := false,
    isReflexive := false }

def True_intro : ConstructorVal :=
  { name := `True.intro, levelParams := [], type := tTrue, induct := `True, cidx := 0,
    numParams := 0, numFields := 0, isUnsafe := false }

/-- `(t : True) → Sort u` -/
def motTyTrue : Expr := .forallE `t tTrue (.sort (.param `u)) .default

/-- `True.rec`'s rule for `True.intro`: `fun motive intro => intro`. -/
def trueRhs : Expr :=
  .lam `motive motTyTrue (.lam `intro (.app (.bvar 0) (.const `True.intro [])) (.bvar 0) .default)
    .default

def True_rec : RecursorVal :=
  { name := `True.rec, levelParams := [`u],
    type := .forallE `motive motTyTrue (.forallE `intro (.app (.bvar 0) (.const `True.intro []))
      (.forallE `t tTrue (.app (.bvar 2) (.bvar 0)) .default) .default) .implicit,
    all := [`True], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
    rules := [{ ctor := `True.intro, nfields := 0, rhs := trueRhs }],
    k := true, isUnsafe := false }

/-- `theorem trivial : True := ⟨⟩` -/
def trivial_thm : TheoremVal :=
  { name := `trivial, levelParams := [], type := tTrue, value := .const `True.intro [],
    all := [`trivial] }

/-- `fun {p} h => Decidable.intro p true h` -/
def isTrue_def : DefinitionVal :=
  { name := `Decidable.isTrue, levelParams := [],
    type := .forallE `p prop (.forallE `h (.bvar 0) (.app tDec (.bvar 1)) .default) .implicit,
    value := .lam `p prop (.lam `h (.bvar 0)
      (.app (.app (.app (.const `Decidable.intro []) (.bvar 1)) bT) (.bvar 0)) .default) .implicit,
    hints := .abbrev, safety := .safe, all := [`Decidable.isTrue] }

/-- `Decidable.isTrue True trivial` -/
def instVal : Expr := .app (.app (.const `Decidable.isTrue []) tTrue) (.const `trivial [])

def inst_def : DefinitionVal :=
  { name := `instDecidableTrue, levelParams := [], type := .app tDec tTrue, value := instVal,
    hints := .regular 1, safety := .safe, all := [`instDecidableTrue] }

/-! ## `dite` and `ite` -/

/-- `{α : Sort u} → (c : Prop) → [h : Decidable c] → (c → α) → (Not c → α) → α` -/
def diteTy : Expr :=
  .forallE `α (.sort (.param `u)) (.forallE `c prop (.forallE `h (.app tDec (.bvar 0))
    (.forallE `t (.forallE `a (.bvar 1) (.bvar 3) .default)
      (.forallE `e (.forallE `a (.app tNot (.bvar 2)) (.bvar 4) .default) (.bvar 4) .default)
      .default) .instImplicit) .default) .implicit

/-- `fun α c h t e => @Bool.casesOn.{u} (fun x => Bool.Reflects x c → α) (Decidable.decide c h) e t
(Decidable.reflects_decide c h)` -/
def diteVal : Expr :=
  .lam `α (.sort (.param `u)) (.lam `c prop (.lam `h (.app tDec (.bvar 0))
    (.lam `t (.forallE `a (.bvar 1) (.bvar 3) .default)
      (.lam `e (.forallE `a (.app tNot (.bvar 2)) (.bvar 4) .default)
        (.app (.app (.app (.app (.app (.const `Bool.casesOn [.param `u])
            (.lam `x tBool (.forallE `x (.app (.app tRefl (.bvar 0)) (.bvar 4)) (.bvar 6) .default)
              .default))
            (.app (.app (.const `Decidable.decide []) (.bvar 3)) (.bvar 2))) (.bvar 0)) (.bvar 1))
          (.app (.app (.const `Decidable.reflects_decide []) (.bvar 3)) (.bvar 2)))
        .default) .default) .instImplicit) .default) .implicit

def dite_def : DefinitionVal :=
  { name := `dite, levelParams := [`u], type := diteTy, value := diteVal, hints := .regular 2,
    safety := .safe, all := [`dite] }

/-- `{α : Sort u} → (c : Prop) → [h : Decidable c] → α → α → α` -/
def iteTy : Expr :=
  .forallE `α (.sort (.param `u)) (.forallE `c prop (.forallE `h (.app tDec (.bvar 0))
    (.forallE `t (.bvar 2) (.forallE `e (.bvar 3) (.bvar 4) .default) .default) .instImplicit)
    .default) .implicit

/-- `fun α c h t e => @dite.{u} α c h (fun _ => t) (fun _ => e)` -/
def iteVal : Expr :=
  .lam `α (.sort (.param `u)) (.lam `c prop (.lam `h (.app tDec (.bvar 0))
    (.lam `t (.bvar 2) (.lam `e (.bvar 3)
      (.app (.app (.app (.app (.app (.const `dite [.param `u]) (.bvar 4)) (.bvar 3)) (.bvar 2))
        (.lam `x (.bvar 3) (.bvar 2) .default)) (.lam `x (.app tNot (.bvar 3)) (.bvar 1) .default))
      .default) .default) .instImplicit) .default) .implicit

def ite_def : DefinitionVal :=
  { name := `ite, levelParams := [`u], type := iteTy, value := iteVal, hints := .regular 3,
    safety := .safe, all := [`ite] }

/-! ## `useIf` -/

/-- `@ite.{1} B True instDecidableTrue B.t B.f` -/
def useVal : Expr :=
  .app (.app (.app (.app (.app (.const `ite [.succ .zero]) tB) tTrue)
    (.const `instDecidableTrue [])) cT) cF

def use_def : DefinitionVal :=
  { name := `useIf, levelParams := [], type := tB, value := useVal, hints := .regular 4,
    safety := .safe, all := [`useIf] }

/-- The motive `fun _ => B`. -/
def motB : Expr := .lam `x tBool tB .default

/-- `@Bool.casesOn.{1} (fun _ => B) Bool.true B.f B.t`, the value that `erase.ifsAsCases` gives
`useIf`. -/
def useVal' : Expr := .app (.app (.app (.app (.const `Bool.casesOn [.succ .zero]) motB) bT) cF) cT

/-- `useIf` with the value that `erase.ifsAsCases` gives it. -/
def use_def' : DefinitionVal := { use_def with value := useVal' }

/-- The declarations below `useIf`, newest first. -/
def P0 : List ConstantInfo :=
  [.defnInfo ite_def, .defnInfo dite_def, .defnInfo inst_def, .defnInfo isTrue_def,
    .thmInfo trivial_thm, .recInfo True_rec, .ctorInfo True_intro, .inductInfo True_ind,
    .thmInfo rd_thm, .defnInfo decide_def, .recInfo Dec_rec, .ctorInfo Dec_intro,
    .inductInfo Dec_ind, .defnInfo refl_def, .defnInfo not_def, .recInfo False_rec,
    .inductInfo False_ind, .defnInfo m1_def, .defnInfo Bool_casesOn, .recInfo Bool_rec,
    .ctorInfo Boolf_ctor, .ctorInfo Boolt_ctor, .inductInfo Bool_ind,
    .recInfo B_rec, .ctorInfo Bf_ctor, .ctorInfo Bt_ctor, .inductInfo B_ind]

/-- The program as elaborated, newest first. -/
def P : List ConstantInfo := .defnInfo use_def :: P0

/-- The program `#erase` erases under `erase.ifsAsCases`: `useIf`'s value is
`@Bool.casesOn.{1} (fun _ => B) Bool.true B.f B.t`. -/
def P' : List ConstantInfo := .defnInfo use_def' :: P0

/-- The erased term `useIf`. -/
def e : Expr := .const `useIf []

/-- `Init`'s inline attributes on the declarations of `P`. -/
def inlineAttr (n : Name) : Option Compiler.InlineAttributeKind :=
  if n == `ite || n == `dite then some .macroInline
  else if n == `Decidable.isTrue || n == `Bool.Reflects || n == `Bool.Reflects.match_1 then
    some .inline
  else none

/-- The view of the elaborated program: `P` as a list, `Init`'s inline attributes, no `@[extern]`
or `implemented_by` attribute. -/
def view : EnvView where
  find? := Erasure.findConst P
  isExtern _ := false
  inlineAttr? := inlineAttr
  implementedBy? _ := none

/-- The view `#erase` reads under `erase.ifsAsCases` (`EnvView.withValues` of the program with
`{useIf ↦ @Bool.casesOn.{1} (fun _ => B) Bool.true B.f B.t}`), as the list `P'`. -/
def view' : EnvView where
  find? := Erasure.findConst P'
  isExtern _ := false
  inlineAttr? := inlineAttr
  implementedBy? _ := none

/-- The default configuration (`#erase` without options). -/
def cfg : ErasureConfig := {}

end EraseProof.Test.NVF
