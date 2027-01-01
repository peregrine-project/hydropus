import EraseProof.MachineEnv.SlowC
import EraseProof.MachineEnv.OpsKept

/-!
# Compact numerals, and the operations on `Nat` as steps of the checker

Metalean has no numerals: the literal `k` denotes `natLitM ηN k`, a tower of `k` constructors, and an operation on `Nat` is unfolded. A proof such as
`decide (55296 < 1114112) = true` by `rfl` then takes a number of steps that grows with the number.

* `Ar E B`: the types `Nat` and `Bool` that `B` binds, and operations with their equations (`OpEqAt`).
* `litB A k`: the numeral `k` in base 16, a closed term over `Nat.add` and `Nat.mul` whose size is the number of digits. `litB_cv`: it is equal to the
  tower. There is no bound on `k`.
* `evalA`: the value of a closed term of operations, successors and numerals, with the proof.
* `fast`: these as the built-in functions of the checker (`SlowC.Fast`).
* `ar?`: `Ar` for an environment, by the checks of the operations. An equation is checked when it is first needed.

Counterpart: Lean's kernel (`Nat` literals and `reduce_nat`), Metalean's `Checker/Acceleration`; there the literals are part of the fast checker's syntax.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Metalean (Head ConstKind EnvWF Ctx Sigs Env Defeq)
open EraseProof.ProgModel EraseProof.ProgModel.SlowC
open EraseProof.ProgModel.SlowD (litReadH litReadH_eq litRead_sound)
open EraseProof.ProgModel.SlowW (natLitM_typedL)

namespace EraseProof.MachineEnv.Arith

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ℓ n : Nat}

/-! ## Conversions of applications -/

section
variable {Γ : Ctx ζ ℓ 0 n}

/-- The arguments of a unary function may be replaced. -/
theorem cv_un (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {f a x r : Metalean.Expr ζ ℓ n} (h : Cv E Γ (.app f a) r) (ha : Cv E Γ x a) :
    Cv E Γ (.app f x) r := by
  have ⟨_, h0⟩ := h
  have ⟨_, _, hf, _⟩ := h0.left.app_inv
  exact (cv_app hE hΓ ⟨_, h0.left⟩ ⟨_, hf⟩ ha.symm).symm.trans hE hΓ h

/-- The arguments of a binary function may be replaced. -/
theorem cv_bin (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {f a b x y r : Metalean.Expr ζ ℓ n} (h : Cv E Γ (.app (.app f a) b) r)
    (ha : Cv E Γ x a) (hb : Cv E Γ y b) : Cv E Γ (.app (.app f x) y) r := by
  have ⟨_, h0⟩ := h
  have ⟨_, _, hf, _⟩ := h0.left.app_inv
  exact (cv_app hE hΓ ⟨_, h0.left⟩ (cv_un hE hΓ ⟨_, hf⟩ ha).symm hb.symm).symm.trans hE hΓ h

/-- The successor of a term with a value. -/
theorem cv_succ (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ηN : Head ζ (.inductive natSig)) {x : Metalean.Expr ζ ℓ n} {m : Nat}
    (h : Cv E Γ x (natLitM ηN m)) : Cv E Γ (.ctor ηN 0 1 ![] ![] ![] fun _ => x) (natLitM ηN (m + 1)) := by
  have h1 : E[Γ] ⊢ natLitM ηN (m + 1) : _ := natLitM_typedL ηN (m + 1)
  unfold natLitM at h1 ⊢
  refine (cv_ctor hE hΓ ⟨_, h1⟩ (fun f => f.elim0) fun f => ?_).symm
  obtain rfl : f = 0 := Subsingleton.elim _ _
  exact h.symm

end

/-! ## Operations -/

/-- An operation with its equation. -/
structure BuiltIn (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive natSig)) where
  {kind : ConstKind}
  η : Head ζ (.const kind 0)
  op : NatOp
  /-- The arguments at which the step is made: a power with a large exponent is not computed. -/
  small : List Nat → Bool
  eq : ∀ {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (xs : List Nat), xs.length = op.ar →
    ResEq E B ηN Γ ((Metalean.Expr.const η ![]).appList (xs.map fun x => Metalean.Expr.natLit ηN x)) (op.f xs)

/-- **The operations of an environment**: the types, `Nat.add` and `Nat.mul` for the numerals, and a table by the index of the head. -/
structure Ar (E : Env ζ) (B : Binds ζ) where
  ηN : Head ζ (.inductive natSig)
  hN : B ``Nat = some (.ind ηN 0)
  ηB : Head ζ (.inductive Metalean.Bool.sig)
  hB : B ``Bool = some (.ind ηB 0)
  {kA : ConstKind}
  {kM : ConstKind}
  add : Head ζ (.const kA 0)
  mul : Head ζ (.const kM 0)
  hadd : ∀ {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (a b : Nat),
    Cv E Γ (.app (.app (.const add ![]) (natLitM ηN a)) (natLitM ηN b)) (natLitM ηN (a + b))
  hmul : ∀ {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (a b : Nat),
    Cv E Γ (.app (.app (.const mul ![]) (natLitM ηN a)) (natLitM ηN b)) (natLitM ηN (a * b))
  ops : List (Nat × Thunk (Option (BuiltIn E B ηN)))

variable (A : Ar E B)

/-- The head with the index `i` is an operation. -/
def Ar.isKey (i : Nat) : Bool := A.ops.any (·.1 == i)

/-- The operation at the index `i`, if its equation is checked. -/
def Ar.find (i : Nat) : Option (BuiltIn E B A.ηN) := (A.ops.find? (·.1 == i)).bind (·.2.get)

/-! ## The compact numeral -/

/-- **The numeral `k` in base 16**, over `Nat.add` and `Nat.mul`. Below 16 it is the tower. -/
def litB (k : Nat) : Metalean.Expr ζ ℓ n :=
  if k < 16 then natLitM A.ηN k
  else .app (.app (.const A.add ![]) (.app (.app (.const A.mul ![]) (litB (k / 16))) (natLitM A.ηN 16))) (natLitM A.ηN (k % 16))
termination_by k
decreasing_by omega

/-- **The compact numeral is equal to the tower.** -/
theorem litB_cv (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (k : Nat) : Cv E Γ (litB A k) (natLitM A.ηN k) := by
  have hl : ∀ m, Cv E Γ (natLitM A.ηN m) (natLitM A.ηN m) := fun m => ⟨_, natLitM_typedL A.ηN m⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold litB
    split
    · exact hl k
    · have h1 := cv_bin hE hΓ (A.hmul Γ (k / 16) 16) (ih (k / 16) (by omega)) (hl 16)
      have h2 := cv_bin hE hΓ (A.hadd Γ (k / 16 * 16) (k % 16)) h1 (hl (k % 16))
      rwa [show k / 16 * 16 + k % 16 = k by omega] at h2

theorem litB_subst {m : Nat} (σ : Metalean.Subst ζ ℓ n m) (k : Nat) : (litB A k : Metalean.Expr ζ ℓ n).subst σ = litB A k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 16
    · have e : ∀ {n : Nat}, (litB A k : Metalean.Expr ζ ℓ n) = natLitM A.ηN k := by
        intro n
        unfold litB
        exact ite_eq_left h
      rw [e, e]
      exact natLitM_subst A.ηN k σ
    · have e : ∀ {n : Nat}, (litB A k : Metalean.Expr ζ ℓ n) = .app (.app (.const A.add ![])
          (.app (.app (.const A.mul ![]) (litB A (k / 16))) (natLitM A.ηN 16))) (natLitM A.ηN (k % 16)) := by
        intro n
        rw [litB]
        exact ite_eq_right h
      rw [e, e]
      simp only [Metalean.Expr.subst, natLitM_subst, ih (k / 16) (by omega)]

/-! ## The value of a closed term -/

/-- The term `e` has the value `r`. A `Decidable` result is no value, and `evalA` gives none. -/
def Is (e : Metalean.Expr ζ ℓ n) : NatRes → Prop
  | .nat m => ∀ {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → Cv E Γ e (natLitM A.ηN m)
  | .bool b => ∀ {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → Cv E Γ e (Metalean.Expr.boolLit A.ηB b)
  | .dec _ => True

variable {A}

/-- The result of an operation, for a term that is equal to its application to numerals. -/
theorem is_of_eq {e e' : Metalean.Expr ζ ℓ n} {r : NatRes}
    (h : ∀ {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ {v}, Cv E Γ e' v → Cv E Γ e v) (hr : ∀ Γ : Ctx ζ ℓ 0 n, ResEq E B A.ηN Γ e' r) : Is A e r := by
  cases r with
  | nat m => exact fun {Γ} hΓ => h hΓ ⟨_, by rw [natLitM_eq]; exact hr Γ⟩
  | bool b => exact fun {Γ} hΓ => h hΓ ⟨_, hr Γ A.ηB A.hB⟩
  | dec b => trivial

/-- A result with its proof, and the budget that is left. -/
abbrev Res (A : Ar E B) (e : Metalean.Expr ζ ℓ n) : Type := {r : NatRes // Is A e r} × Nat

/-- **The value of a closed term** of numerals, successors and operations, to the depth `k` and within `b` nodes. -/
def evalA (hE : EnvWF E) : Nat → (e : Metalean.Expr ζ ℓ n) → Nat → Option (Res A e)
  | 0, _, _ => none
  | _ + 1, _, 0 => none
  | k + 1, .ctor (ι := ι) η s c ls ps fds recFds, b + 1 =>
    match h : litReadH A.ηN (.ctor η s c ls ps fds recFds) 0 with
    | some m => some (⟨.nat m, by
        obtain ⟨m', hm, he⟩ := litRead_sound A.ηN _ ((litReadH_eq A.ηN _ 0).symm.trans h)
        rw [Nat.zero_add] at hm
        subst hm
        rw [he]
        exact fun _ => ⟨_, natLitM_typedL A.ηN m⟩⟩, b)
    | none =>
      if hη : headEqI η A.ηN = true ∧ c.val = 1 then
        if hr : 0 < (ι.ctors s c).nrecFields then
          match evalA hE k (recFds ⟨0, hr⟩) b with
          | some (⟨.nat m, hm⟩, b) => some (⟨.nat (m + 1), by
              obtain ⟨hη, hc⟩ := hη
              obtain ⟨hsig, hh⟩ := hidx_inj η A.ηN (beq_iff_eq.1 (headEqI_eq η A.ηN ▸ hη))
              cases hsig
              cases eq_of_heq hh
              obtain rfl : s = 0 := Subsingleton.elim _ _
              obtain rfl : c = 1 := Fin.ext hc
              intro Γ hΓ
              have h1 := cv_succ hE hΓ A.ηN (hm hΓ)
              have e1 : ls = ![] := funext fun i => i.elim0
              have e2 : ps = ![] := funext fun i => i.elim0
              have e3 : fds = ![] := funext fun i => i.elim0
              have e4 : recFds = fun _ => recFds ⟨0, hr⟩ := funext fun i => congrArg recFds (Subsingleton.elim _ _)
              rw [e1, e2, e3, e4]
              exact h1⟩, b)
          | _ => none
        else none
      else none
  | k + 1, .app (.app (.const (kind := kind) (nlevels := nl) η ls) x) y, b + 1 =>
    match A.find (hidx η) with
    | none => none
    | some o =>
      if h : headEqC η o.η = true ∧ o.op.ar = 2 then
        match evalA hE k x b with
        | some (⟨.nat u, hu⟩, b) =>
          match evalA hE k y b with
          | some (⟨.nat v, hv⟩, b) =>
            if o.small [u, v] then some (⟨o.op.f [u, v], by
              obtain ⟨hη, har⟩ := h
              obtain ⟨hsig, hh⟩ := hidx_inj η o.η (beq_iff_eq.1 (headEqC_eq η o.η ▸ hη))
              cases hsig
              cases eq_of_heq hh
              obtain rfl : ls = ![] := funext fun i => i.elim0
              refine is_of_eq (fun {Γ} hΓ {v'} h' => ?_) fun Γ => o.eq Γ ([u, v]) har.symm
              simp only [List.map_cons, List.map_nil, Metalean.Expr.appList_cons, Metalean.Expr.appList_nil, ← natLitM_eq] at h'
              exact cv_bin hE hΓ h' (hu hΓ) (hv hΓ)⟩, b)
            else none
          | _ => none
        | _ => none
      else none
  | k + 1, .app (.const (kind := kind) (nlevels := nl) η ls) x, b + 1 =>
    match A.find (hidx η) with
    | none => none
    | some o =>
      if h : headEqC η o.η = true ∧ o.op.ar = 1 then
        match evalA hE k x b with
        | some (⟨.nat u, hu⟩, b) =>
          if o.small [u] then some (⟨o.op.f [u], by
            obtain ⟨hη, har⟩ := h
            obtain ⟨hsig, hh⟩ := hidx_inj η o.η (beq_iff_eq.1 (headEqC_eq η o.η ▸ hη))
            cases hsig
            cases eq_of_heq hh
            obtain rfl : ls = ![] := funext fun i => i.elim0
            refine is_of_eq (fun {Γ} hΓ {v'} h' => ?_) fun Γ => o.eq Γ ([u]) har.symm
            simp only [List.map_cons, List.map_nil, Metalean.Expr.appList_cons, Metalean.Expr.appList_nil, ← natLitM_eq] at h'
            exact cv_un hE hΓ h' (hu hΓ)⟩, b)
          else none
        | _ => none
      else none
  | _ + 1, _, _ + 1 => none

variable (A)

/-- The depth and the nodes of a term that is evaluated. A numeral of 1000 digits is within these. -/
def evalMax : Nat := 4096

/-- A term with the form of `litB` above 15, by its operations and the first constructor of each digit. -/
def isLitB : Nat → {ℓ n : Nat} → Metalean.Expr ζ ℓ n → Bool
  | 0, _, _, _ => false
  | k + 1, _, _, .app (.app (.const η _) (.app (.app (.const η' _) x) y)) z =>
    headEqC η A.add && headEqC η' A.mul && (y matches .ctor ..) && (z matches .ctor ..) && ((x matches .ctor ..) || isLitB k x)
  | _ + 1, _, _, _ => false

/-- **The type of a compact numeral, in one step**, by its value. The rule for applications needs levels of calls for each digit, so at a small fuel a value with the literal
1114112 had no type, and the checker took the tower. -/
def numTyp (hE : EnvWF E) (e : Metalean.Expr ζ ℓ n) : Option (Typ E e) :=
  if isLitB A evalMax e then
    match evalA (A := A) hE evalMax e evalMax with
    | some (⟨.nat m, h⟩, _) => some ⟨.ind A.ηN 0 ![] ![] ![], fun hΓ => ((h hΓ).symm.at hE hΓ (natLitM_typedL A.ηN m)).right⟩
    | _ => none
  else none

/-- **The operations as built-in functions of the checker**, with the forms `delta` of the definitions and `ctype` of the types of constants. -/
def fast (hE : EnvWF E) (delta : {ℓ n : Nat} → (e : Metalean.Expr ζ ℓ n) → Option (Eqv E e) := fun _ => none)
    (ctype : {ℓ n : Nat} → (e : Metalean.Expr ζ ℓ n) → Option (Typ E e) := fun _ => none) (look : Look E := .plain) : Fast E where
  look := look
  delta := delta
  ctype e := match e with
    | .app .. => numTyp A hE _
    | e => ctype e
  isNum e := isLitB A evalMax e
  isOp e := match e with
    | .app (.app (.const η _) _) _ => A.isKey (hidx η)
    | .app (.const η _) _ => A.isKey (hidx η)
    | _ => false
  value e := match evalA (A := A) hE evalMax e evalMax with
    | some (⟨.nat m, h⟩, _) => some ⟨litB A m, fun hΓ => (h hΓ).trans hE hΓ (litB_cv A hE hΓ m).symm⟩
    | some (⟨.bool b, h⟩, _) => some ⟨Metalean.Expr.boolLit A.ηB b, h⟩
    | _ => none
  head e := match evalA (A := A) hE evalMax e evalMax with
    | some (⟨.nat 0, h⟩, _) => some ⟨natLitM A.ηN 0, h⟩
    | some (⟨.nat (m + 1), h⟩, _) => some ⟨.ctor A.ηN 0 1 ![] ![] ![] fun _ => litB A m, fun hΓ =>
        (h hΓ).trans hE hΓ (cv_succ hE hΓ A.ηN (litB_cv A hE hΓ m)).symm⟩
    | some (⟨.bool b, h⟩, _) => some ⟨Metalean.Expr.boolLit A.ηB b, h⟩
    | _ => none

/-! ## The operations of an environment -/

/-- The constant that `B` binds to `c`, if it has no level parameters. -/
def constHead? (B : Binds ζ) (c : Name) : Option {p : (kind : ConstKind) × Head ζ (.const kind 0) // B c = some (.const p.2)} :=
  match h : B c with
  | some (.const (kind := kind) (nl := nl) η) => if hn : nl = 0 then some ⟨⟨kind, hn ▸ η⟩, by subst hn; rfl⟩ else none
  | _ => none

/-- The inductive type that `B` binds to `Bool`. -/
def boolHead? (B : Binds ζ) : Option {η : Head ζ (.inductive Metalean.Bool.sig) // B ``Bool = some (.ind η 0)} :=
  match h : B ``Bool with
  | some (.ind (ι := ι) η s) =>
    match boolSig? ι with
    | some ⟨hι⟩ => if hs : s.val = 0 then some ⟨hι ▸ η, by subst hι; rw [show s = 0 from Fin.ext hs]⟩ else none
    | none => none
  | _ => none

/-- An exponent, or a distance of a shift, that is computed. -/
def expMax : Nat := 4096

/-- **The operations that `B` binds**, with their equations `K`: by the checks at the parameter `k` in this environment, or kept from an earlier one
(`OpsKept.lean`). Each check runs when the operation is first used. -/
def ar? (k : Nat) (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)} (hN : B ``Nat = some (.ind ηN 0)) (K : OpsK E B := .new k hE) : Option (Ar E B) :=
  match boolHead? B, constHead? B ``Nat.add, constHead? B ``Nat.mul with
  | some ⟨ηB, hB⟩, some ⟨⟨_, ηA⟩, hA⟩, some ⟨⟨_, ηM⟩, hM⟩ =>
    match K.add.get with
    | none => none
    | some ⟨add⟩ =>
      match K.mul.get with
      | none => none
      | some ⟨mul⟩ =>
        let entry {c : Name} {op : NatOp} (t : OpK E B c op) (small : List Nat → Bool := fun _ => true) :
            List (Nat × Thunk (Option (BuiltIn E B ηN))) :=
          match constHead? B c with
          | some ⟨⟨_, η⟩, h⟩ => [(hidx η, Thunk.mk fun _ => t.get.map fun ⟨e⟩ => ⟨η, op, small, fun Γ xs hl => e.at h hN Γ xs hl⟩)]
          | none => []
        let exp : List Nat → Bool := fun xs => xs.getLastD 0 ≤ expMax
        some {
          ηN := ηN, hN := hN, ηB := ηB, hB := hB, add := ηA, mul := ηM
          hadd := fun Γ a b => ⟨_, by simp only [natLitM_eq]; exact add.at hA hN Γ ([a, b]) rfl⟩
          hmul := fun Γ a b => ⟨_, by simp only [natLitM_eq]; exact mul.at hM hN Γ ([a, b]) rfl⟩
          ops := entry K.add ++ entry K.mul ++ entry K.ble ++ entry K.beq ++ entry K.sub ++ entry K.div ++ entry K.mod ++ entry K.pow exp ++
            entry K.shl exp ++ entry K.shr ++ entry K.gcd ++ entry K.land ++ entry K.lor ++ entry K.xor }
  | _, _, _ => none

end EraseProof.MachineEnv.Arith
