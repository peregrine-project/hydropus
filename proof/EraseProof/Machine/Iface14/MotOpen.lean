import EraseProof.Machine.Iface4.NatRecStep

/-!
# A check on open motives

The rule `ErasesMR.natRec` asks the motive's erasure to be `□`. The check `motiveErasableB`
runs the oracle in the empty context, so it holds only at motives without free variables. The motive
of `Nat.brecOn.go` (the definition behind every structural recursion on `Nat`) is
`fun t => PProd (motive t) (Nat.below t)` with `motive` a local. On such a motive the oracle's
answer does not depend on the locals: the body is an application of a constant whose declared type
is a syntactic Π-type of as many binders into a sort, so its inferred type is a sort.

* `piSortB`, `headPiB`, `motOpenB`: the check: a λ whose body is a sort, or a constant applied to as
  many arguments as its type has binders before a sort;
* `isErasable_motOpen`: the oracle answers `true` under every list of locals;
* `motOpenB_instantiate1'`: the check is kept by the instantiation by a free variable;
* `typB`, `motPiB`, `isErasable_motPi`, `motPiB_instantiate1'`: the same for a λ over a Π-type of such
  types, as `fun _ => Nat → Nat`; `motFragB`: `motOpenB` or `motPiB`;
* `motForallB`, `isErasable_motForall`: a λ over any Π-type, for instance one that ends in an application
  of a local. The oracle answers `true` or fails, since it infers a sort for a Π-type or fails; the
  types of the locals only decide between these two;
* `motOKB`: `motiveErasableB`, `motOpenB`, `motPiB` or `motForallB`; `motiveBoxN_of_OK`: `MotiveBoxN` from it.

Counterpart: MetaRocq's `is_erasableb` (`MR E/ErasureFunction.v:894`) on a type former.
-/

open Lean Erasure EraseProof AsmNat

namespace EraseProof.Machine.Iface14

open EraseProof.Machine.Iface4 Steps TravFrame

/-- A syntactic Π-type of `k` binders into a sort. -/
def piSortB : Nat → Lean.Expr → Bool
  | 0, .sort _ => true
  | k + 1, .forallE _ _ b _ => piSortB k b
  | _, _ => false

/-- The head is a constant whose declared type is a Π-type of `k` plus the number of arguments
binders into a sort. -/
def headPiB (decls : List ConstantInfo) : Nat → Lean.Expr → Bool
  | k, .app f _ => headPiB decls (k + 1) f
  | k, .const c us => match findConst decls c with
    | some ci => us.length == ci.levelParams.length && piSortB k ci.type
    | none => false
  | _, _ => false

/-- The number of arguments of an application. -/
def appDepth : Lean.Expr → Nat
  | .app f _ => appDepth f + 1
  | _ => 0

/-- Whether a term is a sort. -/
def isSortB : Lean.Expr → Bool
  | .sort _ => true
  | _ => false

/-- **The check on an open motive**: a λ whose body is a sort, or a constant applied to as many
arguments as its declared type has binders before a sort (at most 1000, below the oracle's fuel). -/
def motOpenB (decls : List ConstantInfo) : Lean.Expr → Bool
  | .lam _ _ b _ => (isSortB b || headPiB decls 0 b) && decide (appDepth b ≤ 1000)
  | _ => false

theorem piSortB_instantiate1' (x : Lean.Expr) : ∀ (k : Nat) (e : Lean.Expr) (d : Nat),
    piSortB k e = true → piSortB k (e.instantiate1' x d) = true
  | 0, .sort _, _, _ => rfl
  | k + 1, .forallE _ _ b _, d, h => by
    simp only [Lean.Expr.instantiate1', piSortB] at h ⊢
    exact piSortB_instantiate1' x k b (d + 1) h

theorem piSortB_instLevels (ps : List Name) (us : List Level) : ∀ (k : Nat) (e : Lean.Expr),
    piSortB k e = true → piSortB k (Pure.instLevels ps us e) = true
  | 0, .sort _, _ => rfl
  | k + 1, .forallE _ _ b _, h => by
    simp only [Pure.instLevels, piSortB] at h ⊢
    exact piSortB_instLevels ps us k b h

/-- **The inferred type of an application under the check** is a Π-type of the missing binders into
a sort, under every list of locals. Counterpart: none. -/
theorem inferType_headPi {cx : Pure.Ctx} {ls : List Local} {Γ : List Lean.Expr} :
    ∀ (e : Lean.Expr) (k f : Nat), headPiB cx.decls k e = true → appDepth e + 1 ≤ f →
      ∃ T, Pure.inferType cx f ls Γ e = .ok T ∧ piSortB k T = true
  | .app g a, k, f, h, hf => by
    simp only [headPiB] at h
    simp only [appDepth] at hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨T, hT, hp⟩ := inferType_headPi (ls := ls) (Γ := Γ) g (k + 1) f h (by omega)
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    match T, hp with
    | .forallE n A b bi, hp =>
      refine ⟨b.instantiate1' a, ?_, piSortB_instantiate1' a k b 0 hp⟩
      rw [Pure.inferType, hT, Steps.ok_bind']
      rfl
  | .const c us, k, f, h, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [headPiB] at h
    split at h
    · rename_i ci hci
      rw [Bool.and_eq_true] at h
      refine ⟨Pure.instLevels ci.levelParams us ci.type, ?_, piSortB_instLevels _ _ k _ h.2⟩
      simp only [Pure.inferType, hci, h.1, ↓reduceIte]
      rfl
    · cases h
  | .bvar _, _, _, h, _ => by simp [headPiB] at h
  | .fvar _, _, _, h, _ => by simp [headPiB] at h
  | .mvar _, _, _, h, _ => by simp [headPiB] at h
  | .sort _, _, _, h, _ => by simp [headPiB] at h
  | .lam .., _, _, h, _ => by simp [headPiB] at h
  | .forallE .., _, _, h, _ => by simp [headPiB] at h
  | .letE .., _, _, h, _ => by simp [headPiB] at h
  | .lit _, _, _, h, _ => by simp [headPiB] at h
  | .mdata .., _, _, h, _ => by simp [headPiB] at h
  | .proj .., _, _, h, _ => by simp [headPiB] at h

/-- **The oracle erases a motive that passes the check, under every list of locals.** Counterpart:
MetaRocq's `is_erasableb` (`MR E/ErasureFunction.v:894`) on a type former. -/
theorem isErasable_motOpen {cx : Pure.Ctx} {ls : List Local} {m : Lean.Expr} (F : Nat)
    (hF : 1004 ≤ F) (h : motOpenB cx.decls m = true) :
    Pure.isErasable cx F ls m = .ok true := by
  obtain ⟨k, rfl⟩ : ∃ k, F = k + 4 := ⟨F - 4, by omega⟩
  match m, h with
  | .lam x A b bi, h =>
    simp only [motOpenB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb, hd⟩ := h
    obtain ⟨u, hu⟩ : ∃ u, Pure.inferType cx (k + 3) ls (List.cons A List.nil) b =
        .ok (.sort u) := by
      rcases hb with hb | hb
      · match b, hb with
        | .sort u, _ => exact ⟨.succ u, rfl⟩
      · obtain ⟨T, hT, hp⟩ := inferType_headPi (ls := ls) (Γ := List.cons A List.nil) b 0 (k + 3) hb (by omega)
        match T, hp with
        | .sort u, _ => exact ⟨u, hT⟩
    have hi : Pure.inferType cx (k + 4) ls List.nil (.lam x A b bi) =
        .ok (.forallE x A (.sort u) bi) := by
      rw [Pure.inferType, hu, Steps.ok_bind']
      rfl
    have ha : Pure.isArity cx (k + 4) ls (.forallE x A (.sort u) bi) = .ok true := by
      simp only [Pure.isArity, Pure.whnf, pure_bind]
      rfl
    unfold Pure.isErasable
    simp only [Erasure.spine, hi, Steps.ok_bind', ha]
    rfl

theorem isSortB_instantiate1' (x : Lean.Expr) (d : Nat) {b : Lean.Expr} (h : isSortB b = true) :
    isSortB (b.instantiate1' x d) = true := by
  match b, h with
  | .sort _, _ => rfl

theorem headPiB_instantiate1' {decls : List ConstantInfo} (x : Lean.Expr) :
    ∀ (e : Lean.Expr) (k d : Nat), headPiB decls k e = true →
      headPiB decls k (e.instantiate1' x d) = true ∧
        appDepth (e.instantiate1' x d) = appDepth e
  | .app f a, k, d, h => by
    simp only [headPiB] at h
    have := headPiB_instantiate1' x f (k + 1) d h
    simp only [Lean.Expr.instantiate1', headPiB, appDepth]
    exact ⟨this.1, by rw [this.2]⟩
  | .const _ _, _, _, h => ⟨h, rfl⟩
  | .bvar _, _, _, h => by simp [headPiB] at h
  | .fvar _, _, _, h => by simp [headPiB] at h
  | .mvar _, _, _, h => by simp [headPiB] at h
  | .sort _, _, _, h => by simp [headPiB] at h
  | .lam .., _, _, h => by simp [headPiB] at h
  | .forallE .., _, _, h => by simp [headPiB] at h
  | .letE .., _, _, h => by simp [headPiB] at h
  | .lit _, _, _, h => by simp [headPiB] at h
  | .mdata .., _, _, h => by simp [headPiB] at h
  | .proj .., _, _, h => by simp [headPiB] at h

/-- The check is kept by instantiation. Counterpart: none. -/
theorem motOpenB_instantiate1' {decls : List ConstantInfo} (x : Lean.Expr) {m : Lean.Expr}
    (d : Nat) (h : motOpenB decls m = true) : motOpenB decls (m.instantiate1' x d) = true := by
  match m, h with
  | .lam _ A b _, h =>
    simp only [motOpenB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Lean.Expr.instantiate1', motOpenB, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    obtain ⟨hb | hb, hd⟩ := h
    · refine ⟨.inl (isSortB_instantiate1' x (d + 1) hb), ?_⟩
      match b, hb with
      | .sort _, _ => exact hd
    · have := headPiB_instantiate1' x b 0 (d + 1) hb
      exact ⟨.inr this.1, by rw [this.2]; exact hd⟩

/-! ## Motives whose body is a function type -/

/-- **The check on a type**: a sort, a constant applied to as many arguments as its declared type has
binders before a sort, or a Π-type of such types. Counterpart: none. -/
def typB (decls : List ConstantInfo) : Lean.Expr → Bool
  | .bvar _ => false
  | .fvar _ => false
  | .mvar _ => false
  | .sort _ => true
  | .const c us => headPiB decls 0 (.const c us)
  | .app f a => headPiB decls 0 (.app f a)
  | .lam .. => false
  | .forallE _ t b _ => typB decls t && typB decls b
  | .letE .. => false
  | .lit _ => false
  | .mdata .. => false
  | .proj .. => false

/-- The fuel with which the oracle infers the type of a type that passes `typB`. -/
def typFuel : Lean.Expr → Nat
  | .forallE _ t b _ => max (typFuel t) (typFuel b) + 1
  | e => appDepth e + 1

/-- **The check on an open motive with a type as its body**: a λ over a type that passes `typB`, for
instance `fun _ => Nat → Nat`, the motive of a loop with an accumulator. -/
def motPiB (decls : List ConstantInfo) : Lean.Expr → Bool
  | .lam _ _ b _ => typB decls b && decide (typFuel b ≤ 1000)
  | _ => false

/-- **The inferred type of a type under the check is a sort**, under every list of locals.
Counterpart: none. -/
theorem inferType_typB {cx : Pure.Ctx} {ls : List Local} :
    ∀ (e : Lean.Expr) (Γ : List Lean.Expr) (f : Nat), typB cx.decls e = true → typFuel e ≤ f →
      ∃ u, Pure.inferType cx f ls Γ e = .ok (.sort u)
  | .sort u, Γ, f, _, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [typFuel, appDepth] at hf; omega⟩
    exact ⟨.succ u, rfl⟩
  | .const c us, Γ, f, h, hf => by
    obtain ⟨T, hT, hp⟩ := inferType_headPi (ls := ls) (Γ := Γ) (.const c us) 0 f h hf
    match T, hp with
    | .sort u, _ => exact ⟨u, hT⟩
  | .app g a, Γ, f, h, hf => by
    obtain ⟨T, hT, hp⟩ := inferType_headPi (ls := ls) (Γ := Γ) (.app g a) 0 f h hf
    match T, hp with
    | .sort u, _ => exact ⟨u, hT⟩
  | .forallE x t b bi, Γ, f, h, hf => by
    simp only [typB, Bool.and_eq_true] at h
    simp only [typFuel] at hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨u, hu⟩ := inferType_typB (ls := ls) t Γ f h.1 (by omega)
    obtain ⟨v, hv⟩ := inferType_typB (ls := ls) b (List.cons t Γ) f h.2 (by omega)
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by
      cases t <;> simp only [typFuel] at hf <;> omega⟩
    refine ⟨.imax u v, ?_⟩
    rw [Pure.inferType, hu, Steps.ok_bind', hv]
    rfl
  | .bvar _, _, _, h, _ => by simp [typB] at h
  | .fvar _, _, _, h, _ => by simp [typB] at h
  | .mvar _, _, _, h, _ => by simp [typB] at h
  | .lam .., _, _, h, _ => by simp [typB] at h
  | .letE .., _, _, h, _ => by simp [typB] at h
  | .lit _, _, _, h, _ => by simp [typB] at h
  | .mdata .., _, _, h, _ => by simp [typB] at h
  | .proj .., _, _, h, _ => by simp [typB] at h

/-- **The oracle erases a λ over a type that passes the check, under every list of locals.**
Counterpart: MetaRocq's `is_erasableb` (`MR E/ErasureFunction.v:894`) on a type former. -/
theorem isErasable_motPi {cx : Pure.Ctx} {ls : List Local} {m : Lean.Expr} (F : Nat)
    (hF : 1004 ≤ F) (h : motPiB cx.decls m = true) :
    Pure.isErasable cx F ls m = .ok true := by
  obtain ⟨k, rfl⟩ : ∃ k, F = k + 4 := ⟨F - 4, by omega⟩
  match m, h with
  | .lam x A b bi, h =>
    simp only [motPiB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨u, hu⟩ := inferType_typB (ls := ls) b (List.cons A List.nil) (k + 3) h.1 (by omega)
    have hi : Pure.inferType cx (k + 4) ls List.nil (.lam x A b bi) =
        .ok (.forallE x A (.sort u) bi) := by
      rw [Pure.inferType, hu, Steps.ok_bind']
      rfl
    have ha : Pure.isArity cx (k + 4) ls (.forallE x A (.sort u) bi) = .ok true := by
      simp only [Pure.isArity, Pure.whnf, pure_bind]
      rfl
    unfold Pure.isErasable
    simp only [Erasure.spine, hi, Steps.ok_bind', ha]
    rfl

/-- The check on a type is kept by instantiation, with the same fuel. Counterpart: none. -/
theorem typB_instantiate1' {decls : List ConstantInfo} (x : Lean.Expr) :
    ∀ (e : Lean.Expr) (d : Nat), typB decls e = true →
      typB decls (e.instantiate1' x d) = true ∧ typFuel (e.instantiate1' x d) = typFuel e
  | .sort _, _, _ => ⟨rfl, rfl⟩
  | .const _ _, _, h => ⟨h, rfl⟩
  | .app f a, d, h => by
    have := headPiB_instantiate1' x (.app f a) 0 d h
    exact ⟨this.1, congrArg (· + 1) this.2⟩
  | .forallE _ t b _, d, h => by
    simp only [typB, Bool.and_eq_true] at h
    have ht := typB_instantiate1' x t d h.1
    have hb := typB_instantiate1' x b (d + 1) h.2
    simp only [Lean.Expr.instantiate1', typB, typFuel, Bool.and_eq_true]
    exact ⟨⟨ht.1, hb.1⟩, by rw [ht.2, hb.2]⟩
  | .bvar _, _, h => by simp [typB] at h
  | .fvar _, _, h => by simp [typB] at h
  | .mvar _, _, h => by simp [typB] at h
  | .lam .., _, h => by simp [typB] at h
  | .letE .., _, h => by simp [typB] at h
  | .lit _, _, h => by simp [typB] at h
  | .mdata .., _, h => by simp [typB] at h
  | .proj .., _, h => by simp [typB] at h

/-- The check on a motive that is a type is kept by instantiation. Counterpart: none. -/
theorem motPiB_instantiate1' {decls : List ConstantInfo} (x : Lean.Expr) {m : Lean.Expr}
    (d : Nat) (h : motPiB decls m = true) : motPiB decls (m.instantiate1' x d) = true := by
  match m, h with
  | .lam _ A b _, h =>
    simp only [motPiB, Bool.and_eq_true, decide_eq_true_eq] at h
    have hb := typB_instantiate1' x b (d + 1) h.1
    simp only [Lean.Expr.instantiate1', motPiB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hb.1, by rw [hb.2]; exact h.2⟩

/-- **The check of the fragment test on a motive**: `motOpenB` or `motPiB`, two checks that are kept
by instantiation and under which the oracle answers `true`. -/
def motFragB (decls : List ConstantInfo) (m : Lean.Expr) : Bool :=
  motOpenB decls m || motPiB decls m

theorem motFragB_instantiate1' {decls : List ConstantInfo} (x : Lean.Expr) {m : Lean.Expr}
    (d : Nat) (h : motFragB decls m = true) : motFragB decls (m.instantiate1' x d) = true := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact Bool.or_eq_true_iff.2 (.inl (motOpenB_instantiate1' x d h))
  · exact Bool.or_eq_true_iff.2 (.inr (motPiB_instantiate1' x d h))

/-! ## Motives over any Π-type -/

/-- **The check on a motive that needs no type of a local**: a λ over a Π-type, for instance
`fun x => (y : α) → h y < x → motive y`, the motive of a recursion on a measure. The Π-type may end in any
term. -/
def motForallB : Lean.Expr → Bool
  | .lam _ _ (.forallE ..) _ => true
  | _ => false

/-- If the inference of the type of a Π-type succeeds, the result is a sort, whatever the locals are.
Counterpart: none. -/
theorem inferType_forallE_sort {cx : Pure.Ctx} {ls : List Local} {Γ : List Lean.Expr} {f : Nat}
    {x : Name} {t b T : Lean.Expr} {bi : BinderInfo}
    (h : Pure.inferType cx f ls Γ (.forallE x t b bi) = .ok T) : ∃ u, T = .sort u := by
  cases f with
  | zero => rw [Pure.inferType] at h; cases h
  | succ f =>
    rw [Pure.inferType] at h
    obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
    split at h
    · obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
      split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h
    · cases h

/-- **The oracle never answers `false` on a λ over a Π-type**, under every list of locals: it answers
`true` or fails. Counterpart: MetaRocq's `is_erasableb` (`MR E/ErasureFunction.v:894`) on a type former. -/
theorem isErasable_motForall {cx : Pure.Ctx} {ls : List Local} {m : Lean.Expr} (F : Nat)
    (hF : 3 ≤ F) (hm : motForallB m = true) : Pure.isErasable cx F ls m ≠ .ok false := by
  obtain ⟨k, rfl⟩ : ∃ k, F = k + 3 := ⟨F - 3, by omega⟩
  match m, hm with
  | .lam x A (.forallE y t b bi') bi, _ =>
    intro h
    unfold Pure.isErasable at h
    simp only [Erasure.spine] at h
    obtain ⟨T, hT, h⟩ := OracleWhnf.ok_of_bind h
    rw [Pure.inferType] at hT
    obtain ⟨S, hS, hT⟩ := OracleWhnf.ok_of_bind hT
    cases hT
    obtain ⟨u, rfl⟩ := inferType_forallE_sort hS
    have ha : Pure.isArity cx (k + 3) ls (.forallE x A (.sort u) bi) = .ok true := by
      simp only [Pure.isArity, Pure.whnf, pure_bind]
      rfl
    rw [ha] at h
    cases h

theorem motForallB_instantiate1' (x : Lean.Expr) {m : Lean.Expr} (d : Nat)
    (h : motForallB m = true) : motForallB (m.instantiate1' x d) = true := by
  match m, h with
  | .lam _ _ (.forallE ..) _, _ => rfl

/-- **The check on a motive**: the check `motiveErasableB` on a closed motive, or one of the checks on an open one. -/
def motOKB (decls : List ConstantInfo) (m : Lean.Expr) : Bool :=
  motiveErasableB decls m || motOpenB decls m || motPiB decls m || motForallB m

theorem motOKB_of_closed {decls : List ConstantInfo} {m : Lean.Expr}
    (h : motiveErasableB decls m = true) : motOKB decls m = true := by
  simp [motOKB, h]

theorem motOKB_of_open {decls : List ConstantInfo} {m : Lean.Expr}
    (h : motOpenB decls m = true) : motOKB decls m = true := by
  simp [motOKB, h]

theorem motOKB_of_frag {decls : List ConstantInfo} {m : Lean.Expr}
    (h : motFragB decls m = true) : motOKB decls m = true := by
  rcases Bool.or_eq_true_iff.1 h with h | h <;> simp [motOKB, h]

theorem motOKB_of_forall {decls : List ConstantInfo} {m : Lean.Expr}
    (h : motForallB m = true) : motOKB decls m = true := by
  simp [motOKB, h]

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`MotiveBoxN` from the check on a motive** (`motiveBoxN_of_B` with open motives).
Counterpart: none. -/
theorem motiveBoxN_of_OK (hcl : ClosedDecls decls) {tc : TravCtx} {j : Nat} {m : Lean.Expr}
    (h : motOKB decls m = true) : MotiveBoxN E B view cfg decls tc (j + 1) m := by
  simp only [motOKB, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h
  · exact motiveBoxN_of_B hcl h
  have hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals m ≠ .ok false := by
    rcases h with h | h | h
    · rw [isErasable_motOpen (cx := ⟨decls⟩) oracleFuel (by decide) h]; nofun
    · rw [isErasable_motPi (cx := ⟨decls⟩) oracleFuel (by decide) h]; nofun
    · exact isErasable_motForall oracleFuel (by decide) h
  intro st ps r st' ps' _ hrun
  cases m <;>
  · rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨-, rfl, -, -⟩ | ⟨hfalse, -⟩
    · rfl
    · exact absurd hfalse hor

end

/-- **A satisfied instance with a free variable**: `fun t : Nat => PProd (p t) (p t)` with `p` free,
in declarations that hold `PProd`'s type; `motiveErasableB` fails on every term with a free variable.
Counterpart: none. -/
theorem motOpenB_pprod (p : FVarId) :
    let u := Level.param `u
    let v := Level.param `v
    let D : List ConstantInfo := List.cons (.axiomInfo
      { name := ``PProd
        levelParams := List.cons `u (List.cons `v List.nil)
        type := .forallE `α (.sort u) (.forallE `β (.sort v) (.sort (.max u v)) .default) .default
        isUnsafe := false }) List.nil
    let m : Lean.Expr := .lam `t (.const ``Nat List.nil)
      (.app (.app (.const ``PProd (List.cons .zero (List.cons .zero List.nil)))
        (.app (.fvar p) (.bvar 0))) (.app (.fvar p) (.bvar 0))) .default
    motOpenB D m = true ∧ motiveErasableB D m = false := by
  refine ⟨rfl, ?_⟩
  simp [motiveErasableB, Iface3.fvarFree]

end EraseProof.Machine.Iface14
