import Middle.Prim.Eq.Stop
import Middle.FrontProg.EnvLit.Basic

/-!
# A conversion checker without proof terms, for the kernel

`SlowF` returns every result with its typing derivation. Lean's kernel then carries the derivations
through each substitution, looks an entry up by `Env.get`, which weakens the entry once for every later
declaration, and weakens a closed value once for every variable of the context. The profile of one
judgement of `Nat.xor` (`ProbeY1.lean`) shows that these are most of its steps.

`Rc` is the same checker on data: terms, contexts, `Option` and `Bool`. Its differences from `SlowF`:

* the entries come from a table (`Tab`); `Tab.std E` is the table of `E`;
* a closed value enters a context by one renaming (`cl`);
* two terms with the same head are compared on their arguments only (`neqS`, which returns the type of the
  left term). That the right arguments have the types of the left ones follows from the uniqueness
  of types and is not checked;
* the constants at the positions `st` are not unfolded, as in `Stop.lean`;
* no rule for quotients.

The soundness is `ChkS.lean`: one theorem, proved once.

Counterpart: Metalean's `Checker/Slow` (rules); Rocq's `kernel/conversion.ml` (comparison by heads).
-/

open Metalean
open EraseProof.ProgModel
open Middle.FrontProg.EnvLit (allFin)

namespace Middle.Prim.Eq.PF

variable {ζ : Sigs} {ℓ : Nat}

/-- The entries of an environment, as functions of the head. -/
structure Tab (ζ : Sigs) where
  dv : ∀ {nl : Nat}, Head ζ (.const .def nl) → Expr ζ nl 0
  ct : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → Expr ζ nl 0
  bl : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Inductive ζ ι

/-- The table of an environment. -/
def Tab.std (E : Env ζ) : Tab ζ :=
  ⟨fun η => (E.get η).defValue, fun η => (E.get η).constType, fun η => (E.get η).block⟩

/-- The table of an environment, with one weakening for each entry (`Env.getImpl`). -/
def Tab.one (E : Env ζ) : Tab ζ :=
  ⟨fun η => (E.getImpl η).defValue, fun η => (E.getImpl η).constType, fun η => (E.getImpl η).block⟩

theorem Tab.one_eq (E : Env ζ) : Tab.one E = Tab.std E := by
  unfold Tab.one Tab.std
  rw [Env.get_eq_getImpl]

/-- A closed term in a context, by one renaming. -/
def cl (e : Expr ζ ℓ 0) {n : Nat} : Expr ζ ℓ n := e.rename fun v => v.elim0

def eqE {n : Nat} (a b : Expr ζ ℓ n) : Bool := exprEqB 1000 a b
def eqR {n : Nat} (a b : Expr ζ ℓ n) : Bool := exprEqRB 1000 a b
def eqL (a b : Level ℓ) : Bool := @decide (a = b) (Level.decEqK a b)

/-- Two tables of levels, pointwise, with the comparison of levels that the kernel evaluates. -/
def lvTab {k k' : Nat} (f : Fin k → Level ℓ) (g : Fin k' → Level ℓ) : Bool :=
  if h : k = k' then allFin k fun i => eqL (f i) (g (Fin.cast h i)) else false

/-- The recursive calls. -/
structure Rc (ζ : Sigs) (ℓ : Nat) where
  whC : {n : Nat} → Expr ζ ℓ n → Option (Expr ζ ℓ n)
  wh : {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Option (Expr ζ ℓ n)
  inf : {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Option (Expr ζ ℓ n)
  ity : {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Option (Expr ζ ℓ n)
  teq : {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Bool
  deq : {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Bool
  neq : {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Option (Expr ζ ℓ n)

/-- No fuel left. -/
def Rc.bot : Rc ζ ℓ :=
  ⟨fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ => false,
    fun _ _ _ _ => false, fun _ _ _ => none⟩

section Step
variable (T : Tab ζ) (st : List Nat) (R : Rc ζ ℓ)

/-! ## Reduction -/

/-- The result of ι at a constructor. -/
def iota? {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n) :
    Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .ctor (ι := ι₂) η₂ s₂ c _ _ fds recFds =>
    if h : hidx η₂ = hidx η then by
      have e : ι₂ = ι := by
        have := (hidx_inj _ _ h).1
        injection this
      subst e
      exact if hs : s₂ = s then some ((T.bl η).iotaRhs η ls l ps ms mins s₂ c fds recFds) else none
    else none
  | _ => none

/-- Weak head reduction by β, ζ, δ, ι. -/
def whCS {n : Nat} : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .app f a =>
    match R.whC f with
    | some (.lam _ b) => R.whC (b.inst a)
    | some f' => some (.app f' a)
    | none => none
  | .const (kind := .def) η ls =>
    if st.contains (hidx η) then some (.const η ls) else R.whC (cl (T.dv η){ls})
  | .recr η s ls l ps ms mins is maj =>
    match R.whC maj with
    | some maj' =>
      match iota? T η s ls l ps ms mins maj' with
      | some e => R.whC e
      | none => some (.recr η s ls l ps ms mins is maj')
    | none => none
  | .letE _ v b => R.whC (b.inst v)
  | e => some e

/-- No reduction at the head is possible. -/
def rigid {n : Nat} : Expr ζ ℓ n → Bool
  | .app f _ => rigid f
  | .recr .. => false
  | .quotLift .. => false
  | .quotInd .. => false
  | _ => true

/-- `t` as a sort. -/
def sortOf? {n : Nat} (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Option (Level ℓ) :=
  match t with
  | .sort l => some l
  | t => match R.wh Γ t with
    | some (.sort l) => some l
    | _ => none

/-- `t` as a function type. -/
def pi? {n : Nat} (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Option (Expr ζ ℓ n × Expr ζ ℓ (n + 1)) :=
  match t with
  | .forallE a b => some (a, b)
  | t => match R.wh Γ t with
    | some (.forallE a b) => some (a, b)
    | _ => none

/-- The sort of a term known to be a type. -/
def srt {n : Nat} (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Option (Level ℓ) :=
  match R.ity Γ t with
  | some u => sortOf? R Γ u
  | none => none

/-- The η-expansion of `e` at a structure type. -/
def etaS? {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (e : Expr ζ ℓ n) :
    Option (Expr ζ ℓ n) :=
  if hc : ι.nctors s = 1 then
    if h : (T.bl η).IsStructure s ⟨0, by omega⟩ then some (h.rebuildTerm η ls ps e) else none
  else none

/-- A major premise of a proposition with one constructor without fields. -/
def kStep {n : Nat} {ι : IndSig} (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Option (Expr ζ ℓ n) :=
  if hc : ι.nctors s = 1 then
    if hf : (ι.ctors s ⟨0, by omega⟩).nfields = 0 then
      if hr : (ι.ctors s ⟨0, by omega⟩).nrecFields = 0 then
        if eqL (T.bl η).level .zero then
          if R.teq Γ (.ind η s ls ps fun i =>
              ((T.bl η).ctors s ⟨0, by omega⟩).targetIndex ls ps (fun f => (f.cast hf).elim0) i)
              (.ind η s ls ps is) then
            some ((T.bl η).iotaRhs η ls l ps ms mins s ⟨0, by omega⟩ (fun f => (f.cast hf).elim0)
              (fun f => (f.cast hr).elim0))
          else none
        else none
      else none
    else none
  else none

/-- One step at a stuck head: K, or the major premise further, with η for structures. -/
def stepS {n : Nat} (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .app f a =>
    if rigid f then none else
    match R.wh Γ f with
    | some f' => if eqR f f' then none else some (.app f' a)
    | none => none
  | .recr η s ls l ps ms mins is maj =>
    match kStep T R Γ η s ls l ps ms mins is with
    | some e => some e
    | none =>
      match R.wh Γ maj with
      | some maj₂ =>
        match (if maj₂ matches .ctor .. then none
          else if eqL (T.bl η).level{ls} .zero then none else etaS? T η s ls ps maj₂) with
        | some maj₃ =>
          -- a stuck projection: η and ι give the term back
          match R.whC (.recr η s ls l ps ms mins is maj₃) with
          | some r => if eqR r (.recr η s ls l ps ms mins is maj) then none
            else some (.recr η s ls l ps ms mins is maj₃)
          | none => none
        | none => if eqR maj maj₂ then none else some (.recr η s ls l ps ms mins is maj₂)
      | none => none
  | _ => none

/-- Weak head normal form. -/
def whS {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) : Option (Expr ζ ℓ n) :=
  match R.whC e with
  | some e₂ =>
    if rigid e₂ then some e₂ else
    match stepS T R Γ e₂ with
    | some e₃ => R.wh Γ e₃
    | none => some e₂
  | none => none

/-! ## Types -/

/-- `e : t`, both sides typed by the checker. -/
def chkS {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e t : Expr ζ ℓ n) : Bool :=
  match R.inf Γ e with
  | some u => R.teq Γ u t
  | none => false

/-- `t` is a type. -/
def isTy {n : Nat} (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Option (Level ℓ) :=
  match R.inf Γ t with
  | some u => sortOf? R Γ u
  | none => none

/-- The type of a term. -/
def infS {n : Nat} (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .var v => some (Γ.get v)
  | .sort l => some (.sort (.succ l))
  | .const η ls => some (cl (T.ct η){ls})
  | .ind η s ls ps is =>
    if allFin _ (fun p => chkS R Γ (ps p) ((T.bl η).paramType ls ps p)) &&
        allFin _ (fun i => chkS R Γ (is i) ((T.bl η).indexType ls s ps is i)) then
      some (.sort (T.bl η).level{ls})
    else none
  | .ctor η s c ls ps fds recFds =>
    if allFin _ (fun p => chkS R Γ (ps p) ((T.bl η).paramType ls ps p)) &&
        (allFin _ (fun f => chkS R Γ (fds f) (((T.bl η).ctors s c).ordinaryFieldExpr ls ps fds f)) &&
        allFin _ (fun f => chkS R Γ (recFds f)
          (((T.bl η).ctors s c).recursiveFieldExpr η ls ps fds f))) then
      some (.ind η s ls ps fun i => ((T.bl η).ctors s c).targetIndex ls ps fds i)
    else none
  | .recr η s ls l ps ms mins is maj =>
    if decide ((T.bl η).RecAllowed l) &&
        (allFin _ (fun p => chkS R Γ (ps p) ((T.bl η).paramType ls ps p)) &&
        (allFin _ (fun t => chkS R Γ (ms t) ((T.bl η).motiveType η ls ps l t)) &&
        (allFin _ (fun t => allFin _ fun c =>
          chkS R Γ (mins t c) ((T.bl η).caseFnType η ls ps ms t c)) &&
        (allFin _ (fun i => chkS R Γ (is i) ((T.bl η).indexType ls s ps is i)) &&
        chkS R Γ maj (.ind η s ls ps is))))) then
      some (Inductive.motiveResult (ms s) is maj)
    else none
  | .app f a =>
    match R.inf Γ f with
    | some tf =>
      match pi? R Γ tf with
      | some (t, t') => if chkS R Γ a t then some (t'.inst a) else none
      | none => none
    | none => none
  | .lam t b =>
    match isTy R Γ t with
    | some _ =>
      match R.inf (Γ.snoc t) b with
      | some tb => some (.forallE t tb)
      | none => none
    | none => none
  | .forallE t t' =>
    match isTy R Γ t with
    | some l =>
      match isTy R (Γ.snoc t) t' with
      | some l₁ => some (.sort (.imax l l₁))
      | none => none
    | none => none
  | .letE t v b =>
    match isTy R Γ t with
    | some _ => if chkS R Γ v t then R.inf Γ (b.inst v) else none
    | none => none
  | _ => none

/-- The type of a term known to have one. -/
def ityS {n : Nat} (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .var v => some (Γ.get v)
  | .sort l => some (.sort (.succ l))
  | .const η ls => some (cl (T.ct η){ls})
  | .ind η _ ls _ _ => some (.sort (T.bl η).level{ls})
  | .ctor η s c ls ps fds _ =>
    some (.ind η s ls ps fun i => ((T.bl η).ctors s c).targetIndex ls ps fds i)
  | .recr _ s _ _ _ ms _ is maj => some (Inductive.motiveResult (ms s) is maj)
  | .app f a =>
    match R.ity Γ f with
    | some tf =>
      match pi? R Γ tf with
      | some (_, t') => some (t'.inst a)
      | none => none
    | none => none
  | .lam t b =>
    match R.ity (Γ.snoc t) b with
    | some tb => some (.forallE t tb)
    | none => none
  | .forallE t t' =>
    match srt R Γ t with
    | some l =>
      match srt R (Γ.snoc t) t' with
      | some l₁ => some (.sort (.imax l l₁))
      | none => none
    | none => none
  | .letE _ v b => R.ity Γ (b.inst v)
  | _ => none

/-! ## Conversion -/

/-- Two terms with the same head, both typed: the type of the left one if the arguments are convertible. -/
def neqS {n : Nat} (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .var v, .var w => if v.val = w.val then some (Γ.get v) else none
  | .sort l, .sort l₁ => if eqL l l₁ then some (.sort (.succ l)) else none
  | .const η ls, .const η₁ ls₁ =>
    if Nat.beq (hidx η) (hidx η₁) && lvTab ls ls₁ then some (cl (T.ct η){ls}) else none
  | .ind (ι := ι) η s ls ps is, .ind (ι := ι₁) η₁ s₁ ls₁ ps₁ is₁ =>
    if h : hidx η₁ = hidx η then by
      have e : ι₁ = ι := by
        have := (hidx_inj _ _ h).1
        injection this
      subst e
      exact if hs : s₁ = s then by
        subst hs
        exact if lvTab ls ls₁ &&
            (allFin _ (fun p => R.deq Γ ((T.bl η).paramType ls ps p) (ps p) (ps₁ p)) &&
            allFin _ (fun i => R.deq Γ ((T.bl η).indexType ls s₁ ps is i) (is i) (is₁ i))) then
          some (.sort (T.bl η).level{ls}) else none
      else none
    else none
  | .ctor (ι := ι) η s c ls ps fds recFds, .ctor (ι := ι₁) η₁ s₁ c₁ ls₁ ps₁ fds₁ recFds₁ =>
    if h : hidx η₁ = hidx η then by
      have e : ι₁ = ι := by
        have := (hidx_inj _ _ h).1
        injection this
      subst e
      exact if hs : s₁ = s then by
        subst hs
        exact if hc : c₁ = c then by
          subst hc
          exact if lvTab ls ls₁ &&
              (allFin _ (fun p => R.deq Γ ((T.bl η).paramType ls ps p) (ps p) (ps₁ p)) &&
              (allFin _ (fun f => R.deq Γ (((T.bl η).ctors s₁ c₁).ordinaryFieldExpr ls ps fds f)
                (fds f) (fds₁ f)) &&
              allFin _ (fun f => R.deq Γ (((T.bl η).ctors s₁ c₁).recursiveFieldExpr η ls ps fds f)
                (recFds f) (recFds₁ f)))) then
            some (.ind η s₁ ls ps fun i => ((T.bl η).ctors s₁ c₁).targetIndex ls ps fds i) else none
        else none
      else none
    else none
  | .recr (ι := ι) η s ls l ps ms mins is maj, .recr (ι := ι₁) η₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁ =>
    if h : hidx η₁ = hidx η then by
      have e : ι₁ = ι := by
        have := (hidx_inj _ _ h).1
        injection this
      subst e
      exact if hs : s₁ = s then by
        subst hs
        exact if eqL l l₁ && (lvTab ls ls₁ &&
            (R.deq Γ (.ind η s₁ ls ps is) maj maj₁ &&
            (allFin _ (fun p => R.deq Γ ((T.bl η).paramType ls ps p) (ps p) (ps₁ p)) &&
            (allFin _ (fun i => R.deq Γ ((T.bl η).indexType ls s₁ ps is i) (is i) (is₁ i)) &&
            (allFin _ (fun t => R.deq Γ ((T.bl η).motiveType η ls ps l t) (ms t) (ms₁ t)) &&
            allFin _ (fun t => allFin _ fun c =>
              R.deq Γ ((T.bl η).caseFnType η ls ps ms t c) (mins t c) (mins₁ t c))))))) then
          some (Inductive.motiveResult (ms s₁) is maj) else none
      else none
    else none
  | .app f a, .app f₁ a₁ =>
    match R.neq Γ f f₁ with
    | some tf =>
      match pi? R Γ tf with
      | some (t, t') => if R.deq Γ t a a₁ then some (t'.inst a) else none
      | none => none
    | none => none
  | .forallE a b, .forallE a₁ b₁ =>
    if R.teq Γ a a₁ && R.teq (Γ.snoc a) b b₁ then ityS T R Γ (.forallE a b) else none
  | _, _ => none

/-- η for functions, the left side a `λ`. -/
def etaF {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e₂ : Expr ζ ℓ n) : Expr ζ ℓ n → Bool
  | .lam a b =>
    match R.ity (Γ.snoc a) b with
    | some tb => R.deq (Γ.snoc a) tb b (match e₂ with
      | .lam _ b₂ => b₂
      | e₂ => .app e₂.wk (.var (Fin.last n)))
    | none => false
  | _ => false

/-- η for structures, the left side a constructor. -/
def etaC {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e₂ : Expr ζ ℓ n) : Expr ζ ℓ n → Bool
  | .ctor η s c ls ps fds recFds =>
    match etaS? T η s ls ps e₂ with
    | some e₃ => (R.neq Γ (.ctor η s c ls ps fds recFds) e₃).isSome
    | none => false
  | _ => false

/-- A structure type without fields. -/
def unitT {n : Nat} (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Bool :=
  match R.wh Γ t with
  | some (.ind (ι := ι) η s _ _ _) =>
    if hc : ι.nctors s = 1 then
      decide ((T.bl η).IsStructure s ⟨0, by omega⟩) &&
        Nat.beq (ι.ctors s ⟨0, by omega⟩).nfields 0
    else false
  | _ => false

/-- Two weak head normal forms at a type that is not a proposition. -/
def cmpS {n : Nat} (Γ : Ctx ζ ℓ 0 n) (t a b : Expr ζ ℓ n) : Bool :=
  (neqS T R Γ a b).isSome || (etaF R Γ b a || (etaF R Γ a b || (etaC T R Γ b a || (etaC T R Γ a b ||
    (unitT T R Γ t || eqR a b)))))

/-- Conversion of two terms of type `t`. -/
def deqS {n : Nat} (Γ : Ctx ζ ℓ 0 n) (t a b : Expr ζ ℓ n) : Bool :=
  eqR a b ||
    match srt R Γ t with
    | none => false
    | some l => eqL l .zero ||
      match R.wh Γ a, R.wh Γ b with
      | some a', some b' => cmpS T R Γ t a' b'
      | _, _ => false

/-- Conversion of two types. -/
def teqS {n : Nat} (Γ : Ctx ζ ℓ 0 n) (t u : Expr ζ ℓ n) : Bool :=
  eqR t u ||
    match R.wh Γ t, R.wh Γ u with
    | some t', some u' => (neqS T R Γ t' u').isSome || eqR t' u'
    | _, _ => false

/-- One level. -/
def stepR : Rc ζ ℓ where
  whC := whCS T st R
  wh := whS T R
  inf := infS T R
  ity := ityS T R
  teq := teqS T R
  deq := deqS T R
  neq := neqS T R

end Step

/-- The checker at fuel `k`. -/
def rc (T : Tab ζ) (st : List Nat) : Nat → Rc ζ ℓ
  | 0 => Rc.bot
  | k + 1 => stepR T st (rc T st k)

/-- The context is well-formed. -/
def okB (R : Rc ζ ℓ) : {n : Nat} → Ctx ζ ℓ 0 n → Bool
  | 0, _ => true
  | _ + 1, .snoc Γ t => okB R Γ && (isTy R Γ t).isSome

/-- `Γ ⊢ e : t`. -/
def tyB (R : Rc ζ ℓ) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e t : Expr ζ ℓ n) : Bool :=
  (isTy R Γ t).isSome && chkS R Γ e t

/-- `Γ ⊢ a ≡ b : t`, both sides checked. -/
def cvB (R : Rc ζ ℓ) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (t a b : Expr ζ ℓ n) : Bool :=
  tyB R Γ a t && (chkS R Γ b t && R.deq Γ t a b)

end Middle.Prim.Eq.PF
