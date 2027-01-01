import EraseProof.MachineEnv.EnvBuildLit
import EraseProof.MachineEnv.DeltaTwo
import EraseProof.MachineEnv.EnvQuot
import EraseProof.MachineEnv.ShareC
import LcnfProof.ProgModel.BlockGenM

/-!
# The front's model for ordinary programs

`frontGen` rejects a definition of every benchmark program. `frontGenD fs` is the same fold over the declarations, with three
rules changed, for all terms:

* **Literals.** The literals of a declaration above `litSmall` are variables of type `Nat` while the type and the value are
  translated and typed together (`declLits`), and are instantiated afterwards (`trM_instLit`). `frontGenL` does this for the
  value of a definition only; here it is done for each kind of declaration and also in types. A declaration whose typing needs
  the value of a literal (`decide (17 < 20) = true` by `rfl`) is typed with compact numerals (`LitTwo.lean`, `Arith.lean`): the
  checker computes the operations on `Nat` and unfolds a definition to its value with compact numerals (`DeltaTwo.lean`), so the
  size of the literal does not matter. Where the environment has no `Nat.mul` yet,
  or this fails, unary numerals are tried up to `100` times the fuel (`EnvBuild.litMax` is not used).
* **Conversion.** The checker is `SlowC.recC` (lazy unfolding, and no computed types in comparisons).
* **Fuel.** `fs` is a list of fuels; each declaration is tried at each of them in turn (`firstOk`). The result has the type
  `FrontOK s`, which contains `FrontHyp`, for every list `fs`, so the caller may raise the fuel until the check decides.

Counterpart: none (MetaRocq's `wf_ext Σ` is not checked per program).
-/

open Lean Erasure EraseProof Metalean
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open EraseProof.ProgModel.QEnv
open Middle.FrontProg.Closed EraseProof.MachineEnv.Lit

namespace EraseProof.MachineEnv.Lazy

/-- The checker at the fuel `f`: `f` levels of calls, and `30 * f` calls per top-level call (`SlowW.workOf`). -/
abbrev chkD {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (f : Nat) : SlowF.Rec E ℓ := SlowC.recC (SlowW.workOf f) f

/-- The first success over a list of fuels, or the last error. -/
def firstOk {α : Type} (step : Nat → Except String α) : List Nat → Except String α
  | [] => .error "no fuel"
  | [f] => step f
  | f :: fs => match step f with
    | .ok a => .ok a
    | .error _ => firstOk step fs

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-! ## Typed translations with the literals as variables -/

section
variable {lps : List Name}

/-- A translation in a context, with a given checker (`trGen`, or `trTL` at projections). -/
def trR (R : SlowF.Rec E lps.length) (hE : EnvWF E) (tk : Nat) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (hΓ : E[Γ] ⊢ ok)
    (Δ : MLCtx ζ lps.length n) (e : Lean.Expr) : Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t} :=
  match h : trGen E B lps (largeOf E B) Δ e with
  | some t => some ⟨t, trGen_sound E B lps (largeOf E B) (largeOf_ok E B) h⟩
  | none => trTL E B lps R hE tk Γ hΓ Δ e

/-- The parameter for the equations of the operations, the first of the driver (`driverParams`). -/
def opsPar : Nat := SlowC.cOff + 3000

/-- The checker at the fuel `f` with the built-in functions `F`. The translation has it too: where a term has projections, it types binders and the
terms that are projected, and a proof there may need an evaluation. -/
abbrev chkA (F : SlowC.Fast E) {ℓ : Nat} (f : Nat) : SlowF.Rec E ℓ := SlowC.recC (SlowW.workOf f) f F

/-- The built-in functions at the fuel `f`: the operations `A`, and the constants of `P` with compact numerals in their values and types. The values are
typed by the checker with `A` only, the types by the one with `A` and the values: a type may need the unfolding of a definition with a literal. -/
def fastD (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (A : Arith.Ar E B)
    (f : Nat) (tab : SlowC.Look E := progLook E P) : SlowC.Fast E :=
  let F : SlowC.Fast E := Arith.fast A hE (look := tab)
  let vals : Table (Compact E) := tableOf P (compactOf henv hE (natHead_ar hN A) (fun Γ hΓ Δ e => trR (B := B) (chkA F f) hE f Γ hΓ Δ e) (chkA F f))
  let types : Table (CType E) := tableOf P (ctypeOf henv hE (natHead_ar hN A) (fun Γ hΓ Δ e => trR (B := B) (chkA F f) hE f Γ hΓ Δ e)
    (chkA (Arith.fast A hE (deltaOf hE vals) (look := tab)) f))
  Arith.fast A hE (deltaOf hE vals) (typOf types) (tab)

/-- The functions of `Arith.ar?` in the first pass. Not `Nat.land`, `Nat.lor` and `Nat.xor`: the check of their equations takes 14 s for each, and by `Nat.div` and
`Nat.mod` they are computed in as many steps as the arguments have bits. The pass with compact numerals has them. -/
def opNames : List Name := [``Nat.add, ``Nat.mul, ``Nat.ble, ``Nat.beq, ``Nat.sub, ``Nat.div, ``Nat.mod, ``Nat.pow, ``Nat.shiftLeft, ``Nat.shiftRight,
  ``Nat.gcd]

/-- A term that can be a value for `Arith.evalA`, by its first `k` levels: constructors, and applications of the functions with the indices `ops`. -/
def mayValue (ops : Thunk (List Nat)) : Nat → {ℓ n : Nat} → Metalean.Expr ζ ℓ n → Bool
  | 0, _, _, _ => true
  | k + 1, _, _, e => match e with
    | .ctor _ _ _ _ _ _ recFds => (List.ofFn recFds).all fun a => mayValue ops k a
    | .app (.app (.const η _) a) b => mayValue ops k a && mayValue ops k b && ops.get.contains (hidx η)
    | .app (.const η _) a => mayValue ops k a && ops.get.contains (hidx η)
    | _ => false

/-- **`fastD` for a declaration without large literals**: its parts are made when they are first needed, since most declarations do not compute. `isOp` looks at
the term first (`mayValue`), and a value or a type with compact numerals is asked only at a constant whose value or type has a large literal. The others are the stored ones. -/
def fastL (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (f : Nat)
    (K : Arith.OpsK E B := .new opsPar hE) (tab : SlowC.Look E := progLook E P) : SlowC.Fast E :=
  let ops : Thunk (List Nat) := Thunk.mk fun _ => opNames.filterMap fun c => (Arith.constHead? B c).map fun p => hidx p.1.2
  let F : Thunk (SlowC.Fast E) := Thunk.mk fun _ => match Arith.ar? opsPar hE hN.1 K with
    | some A => fastD henv hE hN { A with ops := A.ops.filter fun p => ops.get.contains p.1 } f tab
    | none => .none
  let bigV : Thunk (Array (Thunk Bool)) := Thunk.mk fun _ => ((entriesOf P).map fun o => Thunk.mk fun _ => match o with
    | some (.defnInfo d) => !(bigLits litSmall d.value List.nil).isEmpty
    | _ => false).toArray
  let bigT : Thunk (Array (Thunk Bool)) := Thunk.mk fun _ => ((entriesOf P).map fun o => Thunk.mk fun _ => match o with
    | some ci => !(bigLits litSmall ci.type List.nil).isEmpty
    | none => false).toArray
  { isOp := fun e => match e with
      | .app .. => mayValue ops 4 e && F.get.isOp e
      | _ => false
    value := fun e => F.get.value e
    head := fun e => F.get.head e
    delta := fun e => match e with
      | .const η _ => match bigV.get[hidx η]? with
        | some b => if b.get then F.get.delta _ else none
        | none => none
      | _ => none
    ctype := fun e => match e with
      | .const η _ => match bigT.get[hidx η]? with
        | some b => if b.get then F.get.ctype _ else none
        | none => none
      | .app .. => if mayValue ops 4 e then F.get.ctype _ else none
      | _ => none
    look := tab
    isNum := fun e => match e with
      | .app .. => mayValue ops 4 e && F.get.isNum e
      | _ => false }

/-- The condition on the name table under which `TrM` is stable under instantiation (`ProgEnv.metaOrderOK`). -/
abbrev OrdOK (B : Binds ζ) : Prop :=
  ∀ c {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (k : Fin (ι.nctors s)) (o : List Nat),
    B c = some (.ctor η s k o) → MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields

/-- A translated type with its sort. -/
abbrev TyIn (E : Env ζ) (B : Binds ζ) (lps : List Name) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (ty : Lean.Expr) : Type :=
  {r : Metalean.Expr ζ lps.length n × Metalean.Level lps.length // TrM E B lps Γ Δ ty r.1 ∧ E[Γ] ⊢ r.1 : .sort r.2}

/-- A translated type with its sort, and a translated term of this type. -/
abbrev DeclIn (E : Env ζ) (B : Binds ζ) (lps : List Name) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (ty e : Lean.Expr) : Type :=
  {r : Metalean.Expr ζ lps.length n × Metalean.Expr ζ lps.length n × Metalean.Level lps.length //
    TrM E B lps Γ Δ ty r.1 ∧ TrM E B lps Γ Δ e r.2.1 ∧ E[Γ] ⊢ r.1 : .sort r.2.2 ∧ E[Γ] ⊢ r.2.1 : r.1}

/-- **A type, with the literals `ks` as variables.** -/
def tyLits (hE : EnvWF E) (hord : OrdOK B) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (F : SlowC.Fast E) (f : Nat) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) →
      (ty : Lean.Expr) → Option (TyIn E B lps Γ Δ ty)
  | [], _, Γ, hΓ, Δ, ty =>
    match trR (B := B) (chkA F f) hE f Γ hΓ Δ ty with
    | some ⟨t, ht⟩ =>
      match (chkA F f).checkIsType hE hΓ t with
      | .ok ⟨l, h⟩ => some ⟨(t, l), ht, h⟩
      | .error _ => none
    | none => none
  | j :: ks, _, Γ, hΓ, Δ, ty =>
    match tyLits hE hord hN F f ks (Γ.snoc (natTyM ηN)) (.snoc hΓ (natTyM_typ ηN Γ)) (Δ.pushLam none) (absLit j ty 0) with
    | some ⟨(t, l), ht, htl⟩ =>
      some ⟨(t.inst (natLitM ηN j), l), by
        have h := trM_instLit hord hN hΓ ht (SlowW.natLitM_typedL ηN j) htl
        rwa [absLit_inst] at h, (Defeq.inst_congr htl (SlowW.natLitM_typedL ηN j)).left⟩
    | none => none

/-- **A type and a term of this type, with the literals `ks` as variables in both.** -/
def declLits (hE : EnvWF E) (hord : OrdOK B) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (F : SlowC.Fast E) (f : Nat) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) →
      (ty e : Lean.Expr) → Option (DeclIn E B lps Γ Δ ty e)
  | [], _, Γ, hΓ, Δ, ty, e =>
    match trR (B := B) (chkA F f) hE f Γ hΓ Δ ty, trR (B := B) (chkA F f) hE f Γ hΓ Δ e with
    | some ⟨t, ht⟩, some ⟨v, hv⟩ =>
      match (chkA F f).checkIsType hE hΓ t with
      | .ok ⟨l, h⟩ =>
        match SlowC.checkShared (chkA F f) hE hΓ v t ⟨l, h⟩ with
        | .ok ⟨hvt⟩ => some ⟨(t, v, l), ht, hv, h, hvt⟩
        | .error _ => none
      | .error _ => none
    | _, _ => none
  | j :: ks, _, Γ, hΓ, Δ, ty, e =>
    match declLits hE hord hN F f ks (Γ.snoc (natTyM ηN)) (.snoc hΓ (natTyM_typ ηN Γ)) (Δ.pushLam none) (absLit j ty 0)
        (absLit j e 0) with
    | some ⟨(t, v, l), ht, hv, htl, hvt⟩ =>
      some ⟨(t.inst (natLitM ηN j), v.inst (natLitM ηN j), l), by
        have h := trM_instLit hord hN hΓ ht (SlowW.natLitM_typedL ηN j) htl
        rwa [absLit_inst] at h, by
        have h := trM_instLit hord hN hΓ hv (SlowW.natLitM_typedL ηN j) hvt
        rwa [absLit_inst] at h, (Defeq.inst_congr htl (SlowW.natLitM_typedL ηN j)).left,
        (Defeq.inst_congr hvt (SlowW.natLitM_typedL ηN j)).left⟩
    | none => none

/-- **A term with some type, with the literals `ks` as variables.** -/
def termLits (hE : EnvWF E) (hord : OrdOK B) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (F : SlowC.Fast E) (f : Nat) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) →
      (e : Lean.Expr) → Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t ∧ ∃ T, E[Γ] ⊢ t : T}
  | [], _, Γ, hΓ, Δ, e =>
    match trR (B := B) (chkA F f) hE f Γ hΓ Δ e with
    | some ⟨t, ht⟩ =>
      match (chkA F f).infer hE hΓ t with
      | .ok ⟨T, h⟩ => some ⟨t, ht, T, h⟩
      | .error _ => none
    | none => none
  | j :: ks, _, Γ, hΓ, Δ, e =>
    match termLits hE hord hN F f ks (Γ.snoc (natTyM ηN)) (.snoc hΓ (natTyM_typ ηN Γ)) (Δ.pushLam none) (absLit j e 0) with
    | some ⟨b, hb, hbT⟩ =>
      some ⟨b.inst (natLitM ηN j), by
        obtain ⟨T, hbT⟩ := hbT
        have h := trM_instLit hord hN hΓ hb (SlowW.natLitM_typedL ηN j) hbT
        rwa [absLit_inst] at h, by
        obtain ⟨T, hbT⟩ := hbT
        exact ⟨_, (Defeq.inst_congr hbT (SlowW.natLitM_typedL ηN j)).left⟩⟩
    | none => none

/-! ### Compact numerals

The literals `ks` are compact numerals while the terms are typed, and the checker has the operations on `Nat` as built-in functions
(`Arith.fast`). The result is the translation with unary numerals, as above. -/

/-- `tyLits` with compact numerals. -/
def tyTwo (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (f : Nat) (ks : List Nat)
    {n : Nat} (Γ : Ctx ζ lps.length 0 n) (hΓ : E[Γ] ⊢ ok) (Δ : MLCtx ζ lps.length n) (ty : Lean.Expr) (K : Arith.OpsK E B := .new opsPar hE)
    (tab : SlowC.Look E := progLook E P) : Option (TyIn E B lps Γ Δ ty) :=
  match Arith.ar? opsPar hE hN.1 K with
  | none => none
  | some A =>
    let F := fastD henv hE hN A f tab
    match twoLits (natHead_ar hN A) (trR (B := B) (chkA F f) hE f) ks Γ hΓ Δ ty with
    | none => none
    | some ⟨(a, b), hb, h⟩ =>
      match (chkA F f).checkIsType hE hΓ a with
      | .ok ⟨l, ha⟩ => have ht := (h.cv hE hΓ ha).right; some ⟨(b, l), trM_of_two henv.metaOrderOK hΓ hb ht, ht⟩
      | .error _ => none

/-- `declLits` with compact numerals. -/
def declTwo (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (f : Nat) (ks : List Nat)
    {n : Nat} (Γ : Ctx ζ lps.length 0 n) (hΓ : E[Γ] ⊢ ok) (Δ : MLCtx ζ lps.length n) (ty e : Lean.Expr) (K : Arith.OpsK E B := .new opsPar hE)
    (tab : SlowC.Look E := progLook E P) : Option (DeclIn E B lps Γ Δ ty e) :=
  have hord := henv.metaOrderOK
  match Arith.ar? opsPar hE hN.1 K with
  | none => none
  | some A =>
    let F := fastD henv hE hN A f tab
    match twoLits (natHead_ar hN A) (trR (B := B) (chkA F f) hE f) ks Γ hΓ Δ ty,twoLits (natHead_ar hN A) (trR (B := B) (chkA F f) hE f) ks Γ hΓ Δ e with
    | some ⟨(a, b), hb, h⟩, some ⟨(v, w), hw, h'⟩ =>
      match (chkA F f).checkIsType hE hΓ a with
      | .ok ⟨l, ha⟩ =>
        match SlowC.checkShared (chkA F f) hE hΓ v a ⟨l, ha⟩ with
        | .ok ⟨hv⟩ =>
          have ht := h.cv hE hΓ ha
          have hwt := Defeq.defeqDF ht (h'.cv hE hΓ hv).right
          some ⟨(b, w, l), trM_of_two hord hΓ hb ht.right, trM_of_two hord hΓ hw hwt, ht.right, hwt⟩
        | .error _ => none
      | .error _ => none
    | _, _ => none

/-- `termLits` with compact numerals. -/
def termTwo (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ηN : Metalean.Head ζ (.inductive natSig)} (hN : Lit.NatHead B ηN) (f : Nat) (ks : List Nat)
    {n : Nat} (Γ : Ctx ζ lps.length 0 n) (hΓ : E[Γ] ⊢ ok) (Δ : MLCtx ζ lps.length n) (e : Lean.Expr) (K : Arith.OpsK E B := .new opsPar hE) :
    Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t ∧ ∃ T, E[Γ] ⊢ t : T} :=
  match Arith.ar? opsPar hE hN.1 K with
  | none => none
  | some A =>
    let F := fastD henv hE hN A f
    match twoLits (natHead_ar hN A) (trR (B := B) (chkA F f) hE f) ks Γ hΓ Δ e with
    | none => none
    | some ⟨(a, b), hb, h⟩ =>
      match (chkA F f).infer hE hΓ a with
      | .ok ⟨T, ha⟩ => have ht := (h.cv hE hΓ ha).right; some ⟨b, trM_of_two henv.metaOrderOK hΓ hb ht, T, ht⟩
      | .error _ => none

end

/-! ## The choice between variables, compact and unary numerals -/

/-- At the fuel `f`: `lit` is tried on the literals `ks`, then `two` on them, the compact numerals; then `lit []`, the unary numerals, for literals up to
`100 * f` (they are read in a loop, `SlowD.litRead`, so the work is linear in the literal). A value of a literal is needed where a proof computes,
and where a definition that is unfolded has the same literal as the declaration. -/
def orFormsAt {α : Type} (ks : List Nat) (lit two : Nat → List Nat → Option α) (f : Nat) : Option α :=
  match lit f ks with
  | some a => some a
  | none => match two f ks with
    | some a => some a
    | none => match ks with
      | [] => none
      | k :: ks => if (k :: ks).all (· ≤ 100 * f) then lit f List.nil else none

/-- The fuel at which the forms of the literals are tried first. -/
def litFuel : Nat := 25

/-- With literals: the literals as variables at the fuel `litFuel`, then the compact numerals at the fuel `f`, then `orFormsAt` at `litFuel`, then at `f`; without
literals `orFormsAt` once at `f`.

* The variables go first, at the small fuel: most declarations pass there, and Lean's kernel, which evaluates this for `hydropus_theorem`, needs less than 1 s
  for one. For the compact numerals it needs 20 s, since it checks the equations of `Nat.add` and `Nat.mul` for each declaration.
* The compact numerals go before the variables at the fuel `f`. A variable is not equal to the same literal in the type of a constant, and the checker then
  unfolds the operations on it before it says no: `4 <<< k` against `4 <<< 62` counts to `2 ^ 64` and does not end at the fuel 300. At `litFuel` it says no at
  once, for `Char.ofNatAux` in 0.2 s. With compact numerals both sides have a value. -/
def orForms {α : Type} (f : Nat) (ks : List Nat) (lit two : Nat → List Nat → Option α) : Option α :=
  match ks with
  | [] => orFormsAt List.nil lit two f
  | k :: ks =>
    match lit (if litFuel < f then litFuel else f) (k :: ks) with
    | some a => some a
    | none =>
      match two f (k :: ks) with
      | some a => some a
      | none =>
        if litFuel < f then match orFormsAt (k :: ks) lit two litFuel with
          | some a => some a
          | none => orFormsAt (k :: ks) lit two f
        else orFormsAt (k :: ks) lit two f

/-- A closed type. Before `Nat` is declared there is no literal. `K`: the equations of the operations, here and in the functions below. -/
def tyAt (henv : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty : Lean.Expr) (K : Arith.OpsK E B := .new opsPar hE)
    (tab : SlowC.Look E := progLook E P) : Option (TyIn E B lps .nil List.nil ty) :=
  match natHead? B with
  | some ⟨_, hN⟩ => orForms f (bigLits litSmall ty List.nil) (fun f ks => tyLits hE henv.metaOrderOK hN (fastL henv hE hN f K tab) f ks .nil ctxWF_nil List.nil ty)
      fun f ks => tyTwo henv hE hN f ks .nil ctxWF_nil List.nil ty K tab
  | none =>
    match trR (B := B) (lps := lps) (chkD f) hE f .nil ctxWF_nil List.nil ty with
    | some ⟨t, ht⟩ =>
      match (chkD f).checkIsType hE ctxWF_nil t with
      | .ok ⟨l, h⟩ => some ⟨(t, l), ht, h⟩
      | .error _ => none
    | none => none

/-- A closed type and a closed term of this type. -/
def declAt (henv : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty e : Lean.Expr) (K : Arith.OpsK E B := .new opsPar hE)
    (tab : SlowC.Look E := progLook E P) : Option (DeclIn E B lps .nil List.nil ty e) :=
  match natHead? B with
  | some ⟨_, hN⟩ => orForms f (bigLits litSmall e (bigLits litSmall ty List.nil))
      (fun f ks => declLits hE henv.metaOrderOK hN (fastL henv hE hN f K tab) f ks .nil ctxWF_nil List.nil ty e)
      fun f ks => declTwo henv hE hN f ks .nil ctxWF_nil List.nil ty e K tab
  | none =>
    match trR (B := B) (lps := lps) (chkD f) hE f .nil ctxWF_nil List.nil ty,
        trR (B := B) (lps := lps) (chkD f) hE f .nil ctxWF_nil List.nil e with
    | some ⟨t, ht⟩, some ⟨v, hv⟩ =>
      match (chkD f).checkIsType hE ctxWF_nil t with
      | .ok ⟨l, h⟩ =>
        match (chkD f).checkAgainst hE ctxWF_nil v t ⟨l, h⟩ with
        | .ok ⟨hvt⟩ => some ⟨(t, v, l), ht, hv, h, hvt⟩
        | .error _ => none
      | .error _ => none
    | _, _ => none

/-- A closed term with some type. -/
def termAt (henv : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (e : Lean.Expr) (K : Arith.OpsK E B := .new opsPar hE) :
    Option {t : Metalean.Expr ζ 0 0 // TrM E B List.nil .nil List.nil e t ∧ ∃ T, E[.nil] ⊢ t : T} :=
  match natHead? B with
  | some ⟨_, hN⟩ => orForms f (bigLits litSmall e List.nil)
      (fun f ks => termLits (lps := List.nil) hE henv.metaOrderOK hN (fastL henv hE hN f K) f ks .nil ctxWF_nil List.nil e)
      fun f ks => termTwo (lps := List.nil) henv hE hN f ks .nil ctxWF_nil List.nil e K
  | none =>
    match trR (B := B) (lps := List.nil) (chkD f) hE f .nil ctxWF_nil List.nil e with
    | some ⟨t, ht⟩ =>
      match (chkD f).infer hE ctxWF_nil t with
      | .ok ⟨T, h⟩ => some ⟨t, ht, T, h⟩
      | .error _ => none
    | none => none

/-! ## The names of a declaration, looked up once

The name table is a chain of functions, one for each declaration before (`Binds.wk`, `Binds.set`), so a lookup takes as many steps as the program
has declarations. The translation looks up each occurrence of a constant. `tabled` looks up each constant of the declaration once. -/

/-- A binding with the head of `C`. -/
def canonB (C : EraseProof.ProgModel.Canon ζ) : (b : Option (MBinding ζ)) → {b' // b' = b}
  | some (.const η) => ⟨some (.const (C.const η).1), by rw [(C.const η).2]⟩
  | some (.ind η s) => ⟨some (.ind (C.ind η).1 s), by rw [(C.ind η).2]⟩
  | some (.ctor η s c o) => ⟨some (.ctor (C.ind η).1 s c o), by rw [(C.ind η).2]⟩
  | some (.recr η s os) => ⟨some (.recr (C.ind η).1 s os), by rw [(C.ind η).2]⟩
  | some (.quot η k) => ⟨some (.quot η k), rfl⟩
  | none => ⟨none, rfl⟩

/-- `B`, with the results for the names `ns` in a table, and with the heads of `C`: the terms that are translated share them with the values and types that the checker reads. -/
def tabled (B : Binds ζ) (C : EraseProof.ProgModel.Canon ζ) (ns : Array Name) : {B' : Binds ζ // B' = B} :=
  let m : Std.DHashMap Name fun n => {r : Option (MBinding ζ) // r = B n} := ns.foldl (fun m n => m.insert n (canonB C (B n))) ∅
  ⟨fun n => match m.get? n with
    | some r => r.1
    | none => B n, funext fun n => by
      split
      · rename_i r _
        exact r.2
      · rfl⟩

/-- The names whose heads the literals and the operations on them have, which a declaration need not mention. -/
def litNames : Array Name := #[``Nat, ``Nat.zero, ``Nat.succ, ``Bool, ``Nat.add, ``Nat.mul]

/-- `tyAt` with the constants looked up once. -/
def tyAtT (henv : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty : Lean.Expr) (K : Arith.OpsK E B := .new opsPar hE)
    (tab : SlowC.Look E := progLook E P) : Option (TyIn E B lps .nil List.nil ty) :=
  match tabled B (tab.canon) (litNames ++ ty.getUsedConstants) with
  | ⟨_, h⟩ => h ▸ tyAt (h.symm ▸ henv) hE f lps ty (h.symm ▸ K) tab

/-- `declAt` with the constants looked up once. -/
def declAtT (henv : ProgEnv P ζ E B) (hE : EnvWF E) (f : Nat) (lps : List Name) (ty e : Lean.Expr) (K : Arith.OpsK E B := .new opsPar hE)
    (tab : SlowC.Look E := progLook E P) : Option (DeclIn E B lps .nil List.nil ty e) :=
  match tabled B (tab.canon) (litNames ++ ty.getUsedConstants ++ e.getUsedConstants) with
  | ⟨_, h⟩ => h ▸ declAt (h.symm ▸ henv) hE f lps ty e (h.symm ▸ K) tab

/-! The definitions below use `tyAt` and `declAt`, which Lean's kernel evaluates; it evaluates neither `getUsedConstants` nor the hash table. By the
two equations compiled code runs `tyAtT` and `declAtT` in their place. -/

@[csimp] theorem tyAt_eq_tyAtT : @tyAt = @tyAtT := by
  funext ζ E B P henv hE f lps ty K tab
  unfold tyAtT
  generalize tabled B (tab.canon) (litNames ++ ty.getUsedConstants) = x
  obtain ⟨B', h⟩ := x
  subst h
  rfl

@[csimp] theorem declAt_eq_declAtT : @declAt = @declAtT := by
  funext ζ E B P henv hE f lps ty e K tab
  unfold declAtT
  generalize tabled B (tab.canon) (litNames ++ ty.getUsedConstants ++ e.getUsedConstants) = x
  obtain ⟨B', h⟩ := x
  subst h
  rfl

/-! ## The steps -/

/-- An axiom, definition, theorem or opaque at the fuel `f` (`EnvBuild.stepDecl` with `tyAt` and `declAt`), with the equations `K` of the operations. -/
def stepDeclK (g : GEnv P) (K : Arith.OpsK g.E g.B) (ci : ConstantInfo) (f : Nat) : Except String (GEnv (ci :: P)) :=
  match ci with
  | .axiomInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if hu : v.isUnsafe = false then
      match tyAt g.henv g.hwf f v.levelParams v.type K with
      | some ⟨_, ht, hty⟩ =>
        .ok ⟨_, _, _, .«axiom» g.henv (Option.isNone_iff_eq_none.mp hf) hn hu ht, .snoc g.hwf (.«axiom» ⟨_, hty⟩)⟩
      | none => .error s!"axiom {v.name}: type not translated or not typed"
    else .error s!"axiom {v.name}: unsafe"
    else .error s!"axiom {v.name}: level parameters"
    else .error s!"axiom {v.name}: name not fresh"
  | .defnInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if hs : safeB v.safety = true then
    if ha : v.name ∈ v.all then
      match declAt g.henv g.hwf f v.levelParams v.type v.value K with
      | some ⟨_, ht, he, hty, hvt⟩ =>
        .ok ⟨_, _, _, .defn g.henv (Option.isNone_iff_eq_none.mp hf) hn (safe_of_B hs) ha ht he,
          .snoc g.hwf (.def ⟨_, hty⟩ hvt)⟩
      | none => .error s!"definition {v.name}: not translated or not typed"
    else .error s!"definition {v.name}: not in its block"
    else .error s!"definition {v.name}: not safe"
    else .error s!"definition {v.name}: level parameters"
    else .error s!"definition {v.name}: name not fresh"
  | .thmInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if ha : v.all = [v.name] then
    if hc : constsInB (fun c => c != v.name) v.value = true then
      match declAt g.henv g.hwf f v.levelParams v.type v.value K with
      | some ⟨(_, _, l), ht, _, hty, hvt⟩ =>
        if hl : l = .zero then
          have hp := (hl ▸ hty : _)
          .ok ⟨_, _, _, .thm g.henv (Option.isNone_iff_eq_none.mp hf) hn ha
              (constsIn_of_B (fun c h => by simpa using h) hc) ht hp,
            .snoc g.hwf (.«opaque» hvt ⟨_, hty⟩)⟩
        else .error s!"theorem {v.name}: statement not a proposition"
      | none => .error s!"theorem {v.name}: not translated or not typed"
    else .error s!"theorem {v.name}: proof names the theorem"
    else .error s!"theorem {v.name}: all"
    else .error s!"theorem {v.name}: level parameters"
    else .error s!"theorem {v.name}: name not fresh"
  | .opaqueInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if hu : v.isUnsafe = false then
    if ha : v.all = [v.name] then
      match declAt g.henv g.hwf f v.levelParams v.type v.value K with
      | some ⟨_, ht, he, hty, hvt⟩ =>
        .ok ⟨_, _, _, .«opaque» g.henv (Option.isNone_iff_eq_none.mp hf) hn hu ha ht he hvt,
          .snoc g.hwf (.«opaque» hvt ⟨_, hty⟩)⟩
      | none => .error s!"opaque {v.name}: not translated or not typed"
    else .error s!"opaque {v.name}: all"
    else .error s!"opaque {v.name}: unsafe"
    else .error s!"opaque {v.name}: level parameters"
    else .error s!"opaque {v.name}: name not fresh"
  | .quotInfo v => .error s!"quotient {v.name}: not covered"
  | .inductInfo v => .error s!"inductive {v.name}: outside a block"
  | .ctorInfo v => .error s!"constructor {v.name}: outside a block"
  | .recInfo v => .error s!"recursor {v.name}: outside a block"

/-- `stepDeclK` with the equations of the operations by checks in the environment `g`. -/
def stepDeclD (g : GEnv P) (ci : ConstantInfo) (f : Nat) : Except String (GEnv (ci :: P)) := stepDeclK g (.new opsPar g.hwf) ci f

/-! ### Each step adds one entry -/

theorem ext_stepDecl {g : GEnv P} {K : Arith.OpsK g.E g.B} {ci : ConstantInfo} {f : Nat} {g' : GEnv (ci :: P)} (h : stepDeclK g K ci f = .ok g') :
    Arith.Ext g.E g.B g'.E g'.B := by
  unfold stepDeclK at h
  cases ci with
  | axiomInfo v =>
    simp only at h
    repeat' split at h
    all_goals cases h
    rename_i hf _ _ _ _ _ _ _
    exact .mk _ _ (g.henv.set_ext (Option.isNone_iff_eq_none.mp hf) _)
  | defnInfo v =>
    simp only at h
    repeat' split at h
    all_goals cases h
    rename_i hf _ _ _ _ _ _ _ _ _ _
    exact .mk _ _ (g.henv.set_ext (Option.isNone_iff_eq_none.mp hf) _)
  | thmInfo v =>
    simp only at h
    repeat' split at h
    all_goals cases h
    rename_i hf _ _ _ _ _ _ _ _ _ _ _ _ _
    exact .mk _ _ (g.henv.set_ext (Option.isNone_iff_eq_none.mp hf) _)
  | opaqueInfo v =>
    simp only at h
    repeat' split at h
    all_goals cases h
    rename_i hf _ _ _ _ _ _ _ _ _ _
    exact .mk _ _ (g.henv.set_ext (Option.isNone_iff_eq_none.mp hf) _)
  | quotInfo v => cases h
  | inductInfo v => cases h
  | ctorInfo v => cases h
  | recInfo v => cases h

theorem ext_stepBlockW {k : Nat} {g : GEnv P} {name : Name} {ι : IndSig} {I : Inductive g.ζ ι} {lps : List Name}
    {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal} {Rs : Fin ι.nsorts → RecursorVal}
    {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat} {B' : Binds (g.ζ.snoc (.inductive ι))}
    {hB' : BindsExt g.B B' ((IndBlock.decls Is Cs Rs).map (·.name))} {g' : GEnv (IndBlock.decls Is Cs Rs ++ P)}
    (h : stepBlockW k g name I lps Is Cs Rs orders B' hB' = .ok g') : Arith.Ext g.E g.B g'.E g'.B := by
  unfold stepBlockW at h
  simp only at h
  repeat' split at h
  all_goals cases h
  rename_i _ _ _ _ hfr _ _ _ _ _
  exact .mk _ _ (g.henv.ext_ext (fun ci h => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hfr ci h)) hB')

theorem ext_stepBlockM {k : Nat} {g : GEnv P} {ds : List BlockData} {g' : GEnv (declsM ds ++ P)} (h : stepBlockM k g ds = .ok g') :
    Arith.Ext g.E g.B g'.E g'.B := by
  unfold stepBlockM at h
  split at h
  · rename_i g₁ hg
    cases h
    exact ext_stepBlockW hg
  · cases h

theorem ext_stepQuot {k : Nat} {g : GEnv P} {qi ql qm qt : QuotVal} {g'} (h : stepQuot k g qi ql qm qt = .ok g') : Arith.Ext g.E g.B g'.E g'.B := by
  unfold stepQuot at h
  simp only at h
  repeat' split at h
  all_goals cases h
  rename_i _ η _ _ _ hn _ hf _ _ _ _
  refine .mk _ _ (g.henv.ext_ext (decls := [qt, qm, ql, qi].map .quotInfo) (fun ci hci => ?_) fun n hnot => ?_)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hci
    exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hf q hq)
  · rw [List.map_map] at hnot
    change n ∉ [qt, qm, ql, qi].map (·.name) at hnot
    rw [hn] at hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    simp [quotBinds, h1, h2, h3, h4]

/-- An environment with the equations of its operations. -/
abbrev GEnvK (P : List ConstantInfo) : Type := (g : GEnv P) × Arith.OpsK g.E g.B

/-- The result of a step with the equations of its operations: those that are checked already are kept. -/
def withOps {Q : List ConstantInfo} (g : GEnvK P) (r: Except String (GEnv Q)) (h : ∀ {g'}, r = .ok g' → Arith.Ext g.1.E g.1.B g'.E g'.B) :
    Except String (GEnvK Q) :=
  match r with
  | .ok g' => .ok ⟨g', g.2.next opsPar (h rfl) g'.hwf⟩
  | .error e => .error e

/-- The same environment for an equal list of declarations. -/
def GEnvK.cast {Q : List ConstantInfo} (h : P = Q) (g : GEnvK P) : GEnvK Q := ⟨⟨g.1.ζ, g.1.E, g.1.B, h ▸ g.1.henv, g.1.hwf⟩, g.2⟩

/-- **The fold over a program** (`EnvBuild.buildEnv` with `stepDeclK`), each step at the fuels `fs`. The blocks are checked by
`stepBlock` with the work-bounded checker, those of several types by `stepBlockM` (`BlockGenM.lean`). The equations of the operations go along, so each is
checked at most once. -/
def buildEnvK (fs : List Nat) : (fuel : Nat) → (P : List ConstantInfo) → Except String (GEnvK P)
  | _, [] => .ok ⟨⟨_, _, _, .nil, .nil⟩, .new opsPar .nil⟩
  | 0, _ :: _ => .error "fuel"
  | fuel + 1, .recInfo rv :: rest =>
    match hs : splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), hr⟩ =>
      match buildEnvK fs fuel P' with
      | .ok g =>
        if hN : iv.name = ``Nat ∧ cvs.length = 2 then
          match firstOk (fun f => withOps g (stepNat (SlowW.wOff + f) g.1 ⟨iv, cvs, rv⟩ hN.2) ext_stepBlockW) fs with
          | .ok g' =>
            have heq : IndBlock.decls (ι := natSig) (fun _ => iv)
                (fun _ c => ctorAt ⟨iv, cvs, rv⟩ c.val) (fun _ => rv) ++ P' = .recInfo rv :: rest := by
              rw [natDecls_eq ⟨iv, cvs, rv⟩ hN.2, hr]; simp
            .ok (g'.cast heq)
          | .error e => .error e
        else
        match firstOk (fun f => withOps g (stepBlock (SlowW.wOff + f) g.1 ⟨iv, cvs, rv⟩) ext_stepBlockW) fs with
        | .ok g' =>
          have heq : IndBlock.decls (IsOf ⟨iv, cvs, rv⟩) (CsOf ⟨iv, cvs, rv⟩) (RsOf ⟨iv, cvs, rv⟩) ++ P' =
              .recInfo rv :: rest := by rw [decls_eq, hr]; simp
          .ok (g'.cast heq)
        | .error e => .error e
      | .error e => .error e
    | _ =>
      match splitBlock (.recInfo rv :: rest) with
      | some ⟨(ds, P'), hr⟩ =>
        match buildEnvK fs fuel P' with
        | .ok g =>
          match firstOk (fun f => withOps g (stepBlockM (SlowW.wOff + f) g.1 ds) ext_stepBlockM) fs with
          | .ok g' => .ok (g'.cast hr)
          | .error e => .error e
        | .error e => .error e
      | none => .error s!"recursor {rv.name}: not at the head of a block of inductive types"
  | fuel + 1, .quotInfo qi :: .quotInfo ql :: .quotInfo qm :: .quotInfo qt :: P' =>
    match buildEnvK fs fuel P' with
    | .ok g => firstOk (fun f => withOps g (stepQuot (SlowW.wOff + f) g.1 qi ql qm qt) ext_stepQuot) fs
    | .error e => .error e
  | fuel + 1, ci :: P' =>
    match buildEnvK fs fuel P' with
    | .ok g => firstOk (fun f => withOps g (stepDeclK g.1 g.2 ci f) ext_stepDecl) fs
    | .error e => .error e

/-- The environment of `buildEnvK`. -/
def buildEnvD (fs : List Nat) (fuel : Nat) (P : List ConstantInfo) : Except String (GEnv P) :=
  match buildEnvK fs fuel P with
  | .ok g => .ok g.1
  | .error e => .error e

/-- `preDefsCheck` with `declAt`, each pre-definition at the fuels `fs`, with the equations `K` of the operations. -/
def preDefsCheckK (henv : ProgEnv P ζ E B) (hE : EnvWF E) (K : Arith.OpsK E B) (fs : List Nat) (view : EnvView) (cfg : ErasureConfig) :
    (Q : List ConstantInfo) → Except String (PLift (∀ P₁ ci P₀ pre, Q = P₁ ++ ci :: P₀ →
      preDef? view cfg ci = some pre → PreCond E B ci P₀ pre))
  | [] => .ok ⟨fun P₁ _ _ _ h => by cases P₁ <;> cases h⟩
  | ci :: Q =>
    match preDefsCheckK henv hE K fs view cfg Q with
    | .error e => .error e
    | .ok ⟨hQ⟩ =>
      have step (here : ∀ pre, preDef? view cfg ci = some pre → PreCond E B ci Q pre) :
          ∀ P₁ ci' P₀ pre, ci :: Q = P₁ ++ ci' :: P₀ →
            preDef? view cfg ci' = some pre → PreCond E B ci' P₀ pre := by
        intro P₁ ci' P₀ pre heq hpre
        cases P₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact here pre hpre
        | cons x P₁ =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact hQ P₁ ci' P₀ pre heq.2 hpre
      match hp : preDef? view cfg ci with
      | none => .ok ⟨step fun pre h => by rw [hp] at h; cases h⟩
      | some pre =>
        if hc : constsInB (fun c => c == ci.name || (findDecl Q c).isSome) pre = true then
        if ha : constAtB ci.name (ci.levelParams.map .param) pre = true then
          match firstOk (fun f => orErr "not translated or not typed" (declAt henv hE f ci.levelParams ci.type pre K)) fs with
          | .ok ⟨_, ht, hv, _, hvt⟩ => .ok ⟨step fun pre' h => by
              rw [hp] at h; cases h
              exact ⟨constsIn_of_B (fun c h => by simpa using h) hc, constAt_of_B ha, _, _, hv, ht, hvt⟩⟩
          | .error e => .error s!"pre-definition of {ci.name}: {e}"
        else .error s!"pre-definition of {ci.name}: levels"
        else .error s!"pre-definition of {ci.name}: constants"

/-- `preDefsCheckK` with the equations of the operations by checks in this environment. -/
def preDefsCheckD (henv : ProgEnv P ζ E B) (hE : EnvWF E) (fs : List Nat) (view : EnvView) (cfg : ErasureConfig) (Q : List ConstantInfo) :
    Except String (PLift (∀ P₁ ci P₀ pre, Q = P₁ ++ ci :: P₀ → preDef? view cfg ci = some pre → PreCond E B ci P₀ pre)) :=
  preDefsCheckK henv hE (.new opsPar hE) fs view cfg Q

/-! ## Blocks of several functions -/

/-- `P`, cut after the last declaration with a name in `all`. -/
def cutAfter (all : List Name) : List ConstantInfo → List ConstantInfo × List ConstantInfo
  | [] => ([], [])
  | x :: Q => match cutAfter all Q with
    | ([], _) => if all.contains x.name then ([x], Q) else ([], x :: Q)
    | (a :: as, b) => (x :: a :: as, b)

theorem cutAfter_eq (all : List Name) : ∀ P : List ConstantInfo, P = (cutAfter all P).1 ++ (cutAfter all P).2
  | [] => rfl
  | x :: Q => by
    have ih := cutAfter_eq all Q
    unfold cutAfter
    split
    · split <;> rfl
    · rename_i a as b h
      rw [h] at ih
      rw [ih]
      rfl

/-- The name `g` is a definition of `P₁` with the block and the level parameters of `ci` and a compiled pre-definition. -/
def memberB (view : EnvView) (cfg : ErasureConfig) (P₁ : List ConstantInfo) (ci : ConstantInfo) (g : Name) : Bool :=
  match findDecl P₁ g with
  | some (.defnInfo d) => d.all == ci.all && d.levelParams == ci.levelParams && (preDef? view cfg (.defnInfo d)).isSome
  | _ => false

theorem memberB_sound {view : EnvView} {cfg : ErasureConfig} {P₁ : List ConstantInfo} {ci : ConstantInfo} {g : Name}
    (h : memberB view cfg P₁ ci g = true) : ∃ d, findDecl P₁ g = some (.defnInfo d) ∧ d.all = ci.all ∧
      d.levelParams = ci.levelParams ∧ (preDef? view cfg (.defnInfo d)).isSome := by
  unfold memberB at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨d, hd, h.1.1, h.1.2, h.2⟩
  · cases h

/-- Every definition of `P` is alone in its block, or it has a compiled pre-definition and is no recognized `casesOn` and no atom. -/
def blockDefsB (view : EnvView) (cfg : ErasureConfig) (P : List ConstantInfo) : Bool :=
  P.all fun
    | .defnInfo d => d.all == [d.name] || ((preDef? view cfg (.defnInfo d)).isSome &&
        ((evalEnvOf view cfg P).casesOn? d.name).isNone && !(evalEnvOf view cfg P).isAtom d.name)
    | _ => true

theorem blockDefsB_sound {view : EnvView} {cfg : ErasureConfig} {P : List ConstantInfo} (h : blockDefsB view cfg P = true)
    {d : DefinitionVal} (hd : ConstantInfo.defnInfo d ∈ P) : d.all = [d.name] ∨ ((preDef? view cfg (.defnInfo d)).isSome ∧
      (evalEnvOf view cfg P).casesOn? d.name = none ∧ (evalEnvOf view cfg P).isAtom d.name = false) := by
  have h1 := List.all_eq_true.1 h _ hd
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h1
  exact h1.imp id fun h2 => ⟨h2.1.1, h2.1.2, h2.2⟩

/-- The condition `PreDefsB.pre` at one declaration of `P`. -/
def PreCondB (E : Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig) (P : List ConstantInfo) (ci : ConstantInfo) : Prop :=
  ∀ pre, preDef? view cfg ci = some pre → ci.name ∈ ci.all ∧ ci.all.Nodup ∧
    ∃ P₁ P₀, P = P₁ ++ P₀ ∧
      (∀ g ∈ ci.all, ∃ d, findDecl P₁ g = some (.defnInfo d) ∧ d.all = ci.all ∧
        d.levelParams = ci.levelParams ∧ (preDef? view cfg (.defnInfo d)).isSome) ∧
      ConstsIn (fun c => c ∈ ci.all ∨ (findDecl P₀ c).isSome) pre ∧
      (∀ g ∈ ci.all, ConstAt g (ci.levelParams.map .param) pre) ∧
      ∃ p T : Metalean.Expr ζ ci.levelParams.length 0,
        TrM E B ci.levelParams .nil List.nil pre p ∧ TrM E B ci.levelParams .nil List.nil ci.type T ∧ E[.nil] ⊢ p : T

/-- `preDefsCheckD` for a program with blocks of several functions: a pre-definition may mention every function of its block and the
declarations older than the block. -/
def preDefsCheckB (henv : ProgEnv P ζ E B) (hE : EnvWF E) (K : Arith.OpsK E B) (fs : List Nat) (view : EnvView) (cfg : ErasureConfig) :
    (Q : List ConstantInfo) → Except String (PLift (∀ ci ∈ Q, PreCondB E B view cfg P ci))
  | [] => .ok ⟨fun _ h => (nomatch h)⟩
  | ci :: Q =>
    match preDefsCheckB henv hE K fs view cfg Q with
    | .error e => .error e
    | .ok ⟨hQ⟩ =>
      match hp : preDef? view cfg ci with
      | none => .ok ⟨List.forall_mem_cons.2 ⟨fun pre h => (by rw [hp] at h; cases h), hQ⟩⟩
      | some pre =>
        if hs : ci.name ∈ ci.all ∧ ci.all.Nodup then
        if hm : (ci.all.all fun g => memberB view cfg (cutAfter ci.all P).1 ci g) = true then
        if hc : constsInB (fun c => ci.all.contains c || (findDecl (cutAfter ci.all P).2 c).isSome) pre = true then
        if ha : (ci.all.all fun g => constAtB g (ci.levelParams.map .param) pre) = true then
          match firstOk (fun f => orErr "not translated or not typed" (declAt henv hE f ci.levelParams ci.type pre K)) fs with
          | .ok ⟨_, ht, hv, _, hvt⟩ => .ok ⟨List.forall_mem_cons.2 ⟨fun pre' h => by
              rw [hp] at h; cases h
              exact ⟨hs.1, hs.2, _, _, cutAfter_eq ci.all P, fun g hg => memberB_sound (List.all_eq_true.1 hm g hg),
                constsIn_of_B (fun c h => by
                  simp only [Bool.or_eq_true, List.contains_iff_mem] at h
                  exact h) hc,
                fun g hg => constAt_of_B (List.all_eq_true.1 ha g hg), _, _, hv, ht, hvt⟩, hQ⟩⟩
          | .error e => .error s!"pre-definition of {ci.name}: {e}"
        else .error s!"pre-definition of {ci.name}: levels"
        else .error s!"pre-definition of {ci.name}: constants"
        else .error s!"pre-definition of {ci.name}: a member of its block is missing, or has other level parameters or no pre-definition"
        else .error s!"pre-definition of {ci.name}: block"

/-- **The check of `PreDefsB`**: `preDefsCheckD` if every function is alone in its block, else `preDefsCheckB`. -/
def preDefsD (henv : ProgEnv P ζ E B) (hE : EnvWF E) (K : Arith.OpsK E B) (fs : List Nat) (view : EnvView) (cfg : ErasureConfig) :
    Except String (PLift (PreDefsB E B view cfg P)) :=
  if hs : singleBlocksC P = true then
    match preDefsCheckK henv hE K fs view cfg P with
    | .error e => .error e
    | .ok ⟨hpre⟩ => .ok ⟨PreDefsOK.toB ⟨singleBlocks_of_C hs, fun P₁ ci P₀ pre h hp => hpre P₁ ci P₀ pre h hp⟩ henv⟩
  else if hb : blockDefsB view cfg P = true then
    match preDefsCheckB henv hE K fs view cfg P with
    | .error e => .error e
    | .ok ⟨hpre⟩ => .ok ⟨⟨fun _ hd => (blockDefsB_sound hb hd).imp id (·.1),
        fun _ hd => (blockDefsB_sound hb hd).imp (fun h => by rw [h]; rfl) (·.2), hpre⟩⟩
  else .error "a block of several functions: a member has no compiled pre-definition, is a `casesOn`, or is a type or a proof"

/-- **The front's model, generated and checked**, for every list of fuels. -/
def frontGenD (fs : List Nat) (s : FrontSrc) : Except String (FrontOK s) :=
  match buildEnvK fs s.P.length s.P with
  | .error e => .error e
  | .ok ⟨g, K⟩ =>
    if hv : viewNamesB s.view s.names = true then
      match preDefsD g.henv g.hwf K fs s.view s.cfg with
      | .error e => .error e
      | .ok ⟨hpre⟩ =>
        match firstOk (fun f => orErr "main term: not translated or not typed" (termAt g.henv g.hwf f s.e K)) fs with
        | .error e => .error e
        | .ok ⟨t, ht, hty⟩ =>
          .ok ⟨⟨s.P, g.ζ, g.E, g.B, s.view, s.cfg, [], s.e, t⟩, rfl, rfl, rfl, rfl, rfl,
            ⟨g.henv, g.hwf, viewAgrees_of_B hv, hpre, ht, hty⟩⟩
    else .error "view: names"

end EraseProof.MachineEnv.Lazy
