import EraseProof.MachineEnv.Counters
import EraseProof.MachineEnv.EnvTimes
import Std.Data.HashSet

/-!
# What the checker does on one declaration

`traceDecl` checks one declaration of a program by itself: in the environment of the declarations that it mentions, with the theorems by their statements. It does so in each of the forms
of `orForms` (literals as variables, compact numerals), and says for each rule of `conv` how often it runs, its own time, the largest unary numeral that it meets, and how often a pair
of terms comes again after it was found equal. `convT` is `SlowC.conv` with these counters. A comparison that takes `ms` milliseconds gets a line with the two terms.

This is a tool for measurements: no theorem mentions it. All its types are types of Lean itself, so `native_code` can copy it.
-/

open Lean Erasure EraseProof
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowC EraseProof.MachineEnv EraseProof.MachineEnv.Lazy EraseProof.MachineEnv.Lit
open EraseProof.ProgModel.SlowW (RecS M workOf tick)
open EraseProof.ProgModel.SlowD (litEqH? litClashH)
open Metalean (Sigs Env Ctx EnvWF Defeq)

namespace EraseProof.MachineEnv.Trace

/-- The rules with a counter, in the order of the slots. -/
def slots : List String := ["conv", "same term", "literals", "built-in value", "onceC", "whnfC", "nearC", "byValueC", "irrel", "eta", "structC", "unfoldV", "lastC", "evalC",
  "equal again", "typing"]

/-! ## Terms as text -/

/-- The constructors of a unary numeral, at most `m`. -/
def unary {ζ : Sigs} {ℓ : Nat} (m : Nat) : {n : Nat} → Metalean.Expr ζ ℓ n → Nat → Nat
  | _, .ctor (ι := ι) _ s c _ _ _ recFds, acc => if m < acc then acc else
    if h : (ι.ctors s c).nrecFields = 1 then unary m (recFds ⟨0, by omega⟩) (acc + 1) else acc
  | _, _, acc => acc

/-- A short text of a term, to the depth `k`. -/
def pp {ζ : Sigs} {ℓ : Nat} (N : Std.HashMap Nat Name) : Nat → {n : Nat} → Metalean.Expr ζ ℓ n → String
  | 0, _, _ => "…"
  | k + 1, _, e =>
    -- to 300 only: a long numeral is printed at each level around it
    let u := unary 300 e 0
    if u > 4 then (if u > 300 then "#long" else s!"#{u}") else match e with
    | .var i => s!"x{i.val}"
    | .sort _ => "Sort"
    | .const η _ => toString (N.getD (hidx η) `c)
    | .app f a => s!"({pp N k f} {pp N k a})"
    | .lam _ b => s!"(λ {pp N k b})"
    | .forallE t b => s!"({pp N k t} → {pp N k b})"
    | .letE _ v b => s!"(let {pp N k v}; {pp N k b})"
    | .ind η _ _ ps is => s!"{N.getD (hidx η) `i}{(List.ofFn ps).map (pp N k)}{(List.ofFn is).map (pp N k)}"
    | .ctor η _ c _ _ fds recFds => s!"{N.getD (hidx η) `i}.{c.val}{(List.ofFn fds).map (pp N k)}{(List.ofFn recFds).map (pp N k)}"
    | .recr η _ _ _ _ _ _ _ maj => s!"rec[{N.getD (hidx η) `i}]⟨{pp N k maj}⟩"
    | _ => "quot"

/-! ## The counted comparison -/

@[noinline] unsafe def seen : IO.Ref (Std.HashSet (Nat × Nat)) := unsafeBaseIO (IO.mkRef {})

unsafe def againImpl (a b : Unit → Nat) : Bool :=
  match unsafeIO (do
    let p := (a (), b ())
    let old := (← seen.get).contains p
    seen.modify (·.insert p)
    return old) with
  | .ok b => b
  | .error _ => false

/-- The pair was here before. -/
@[implemented_by againImpl] def again (_a _b : Unit → Nat) : Bool := false

unsafe def sayImpl {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (say : String → IO Unit) (ms : Nat) (what : Unit → String) {α : Type} (x : MC E ℓ α) : MC E ℓ α := fun s =>
  match unsafeIO (do
    let t ← threadMs
    let r ← IO.lazyPure fun _ => x s
    let d := (← threadMs) - t
    if ms > 0 && d ≥ ms then
      let (left, good) := match r with | .ok _ s' => (s'.1, "equal") | .error _ s' => (s'.1, "not equal")
      say s!"    {d} ms, {s.1 - left} calls, {good}: {what ()}"
    return r) with
  | .ok r => r
  | .error _ => x s

/-- `x`, with a line if it takes `ms` milliseconds. -/
@[implemented_by sayImpl] def timed {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (_say : String → IO Unit) (_ms : Nat) (_what : Unit → String) {α : Type} (x : MC E ℓ α) : MC E ℓ α := x

/-- `x`, counted in the slot `k`. -/
def cnt {σ ε α : Type} (k : Nat) (x : EStateM ε σ α) : EStateM ε σ α := fun s => Counters.count k fun _ => x s

section
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (N : Std.HashMap Nat Name) (say : String → IO Unit) (ms : Nat)

/-- The evaluator, counted. -/
def evalT (A : Fast E) (hE : EnvWF E) (d : Nat) : ValFn E ℓ := fun hΓ e h s => cnt 13 (evalC A hE d hΓ e h s)

/-- `conv` with counters. -/
def convT (A : Fast E) (R : RecS E ℓ) (hE : EnvWF E) : Nat → Known → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (E[Γ] ⊢ ok) →
    (e₁ e₂ : Metalean.Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e₁ : t) → (∃ t, E[Γ] ⊢ e₂ : t) → MC E ℓ (PLift (Cv E Γ e₁ e₂))
  | 0, _, _, _, _, _, _, _, _ => throw .internal
  | k + 1, K, _, _, hΓ, e₁, e₂, h₁, h₂ => cnt 0 <| timed say ms (fun _ => s!"[{convDepth - k}] {(pp N 9 e₁).take 700}\n        ≟ {(pp N 9 e₂).take 700}") do
    let _ : Look E := A.look
    liftC tick
    if let .ok ⟨heq⟩ := Counters.count 1 fun _ => deqC? e₁ e₂ then return ⟨heq ▸ h₁⟩
    -- in a run for the sizes (`ms = 0`): the constructors of both numerals, which the tests below read, once or more
    if ms = 0 then Counters.add 2 (unary 2000000 e₁ 0 + unary 2000000 e₂ 0) (pure ())
    if let some ⟨heq⟩ := Counters.count 2 fun _ => litEqH? e₁ e₂ then return ⟨heq ▸ h₁⟩
    if Counters.count 2 fun _ => litClashH e₁ e₂ then throw (.reject .notDefEq)
    if distinctCtors (E := E) e₁ e₂ then throw (.reject .notDefEq)
    if A.isOp e₁ || A.isOp e₂ then
      if let some ⟨v₁, c₁⟩ := Counters.count 3 fun _ => A.value e₁ then
        if let some ⟨v₂, c₂⟩ := Counters.count 3 fun _ => A.value e₂ then
          let ⟨hv⟩ ← pureC (deqC? v₁ v₂)
          return ⟨(c₁ hΓ).trans hE hΓ (hv ▸ (c₂ hΓ).symm)⟩
    if sameBinder e₁ e₂ then return ← congr (convT A R hE k {}) hE hΓ e₁ e₂ h₁ h₂
    if again (fun _ => keyOf 6 e₁) (fun _ => keyOf 6 e₂) then cnt 14 (pure ())
    cnt 4 <| knownC e₁ e₂ <| onceC e₁ e₂ <| cnt 0 do
    if sameTop e₁ e₂ then
      if let some h ← attemptC (congr (convT A R hE k {}) hE hΓ e₁ e₂ h₁ h₂) then return h
    let (p₁, ⟨u₁, r₁⟩) := Counters.count 5 fun _ => whnfC (E := E) stepDepth e₁
    let (p₂, ⟨u₂, r₂⟩) := Counters.count 5 fun _ => whnfC (E := E) stepDepth e₂
    if p₁ || p₂ then
      have c₁ := cv_of_red hE hΓ h₁ r₁
      have c₂ := cv_of_red hE hΓ h₂ r₂
      let ⟨h⟩ ← convT A R hE k { K with stuck₁ := K.stuck₁ && !p₁, stuck₂ := K.stuck₂ && !p₂ } hΓ u₁ u₂ c₁.right c₂.right
      return ⟨c₁.trans hE hΓ (h.trans hE hΓ c₂.symm)⟩
    let i := if K.stuck₁ then none else blockHead? (E := E) e₁
    let j := if K.stuck₂ then none else blockHead? (E := E) e₂
    if i.isSome || j.isSome then
      if isClosedData (E := E) e₁ && isClosedData (E := E) e₂ then
        if let some h ← cnt 6 (nearC A (convT A R hE k {}) hE hΓ (i.any fun a => j.all (a ≤ ·)) (j.any fun b => i.all (b ≤ ·)) e₁ e₂ h₁ h₂) then return h
      if let some h ← cnt 7 ((byValueC (convT A R hE k {}) (evalT A hE evalDepth) hE hΓ e₁ e₂ h₁ h₂).run' .nil) then return h
    let now := K.first && (i.isNone || j.isNone)
    let first := K.first && !now
    if now then
      if let some h ← cnt 8 (attemptC (liftC (irrel R hE hΓ e₁ e₂ h₁ h₂))) then return h
      if isExpanded (E := E) e₁ || isExpanded (E := E) e₂ then
        if let some h ← cnt 9 (attemptC (liftC (etaC R hE hΓ e₁ e₂ h₁ h₂))) then return h
    if i.isNone && j.isNone then return ← cnt 12 (lastC (convT A R hE k {}) R hE hΓ K e₁ e₂ h₁ h₂)
    let s₁ ← if i.isNone then pure .none else cnt 10 ((structC A hE hΓ e₁ h₁).run' .nil)
    let s₂ ← if j.isNone then pure .none else cnt 10 ((structC A hE hΓ e₂ h₂).run' .nil)
    let k₁ := K.stuck₁ || s₁ matches .stuck
    let k₂ := K.stuck₂ || s₂ matches .stuck
    if s₁ matches .step .. || s₂ matches .step .. then
      let ⟨u₁, c₁⟩ : {u // Cv E _ e₁ u} := match s₁ with | .step u c => ⟨u, c⟩ | _ => ⟨e₁, h₁⟩
      let ⟨u₂, c₂⟩ : {u // Cv E _ e₂ u} := match s₂ with | .step u c => ⟨u, c⟩ | _ => ⟨e₂, h₂⟩
      let ⟨h⟩ ← convT A R hE k ⟨first, k₁, k₂⟩ hΓ u₁ u₂ c₁.right c₂.right
      return ⟨c₁.trans hE hΓ (h.trans hE hΓ c₂.symm)⟩
    let i := if k₁ then none else i
    let j := if k₂ then none else j
    if i.isNone && j.isNone then
      if first then
        if let some h ← cnt 8 (attemptC (liftC (irrel R hE hΓ e₁ e₂ h₁ h₂))) then return h
      return ← cnt 12 (lastC (convT A R hE k {}) R hE hΓ ⟨false, k₁, k₂⟩ e₁ e₂ h₁ h₂)
    let ⟨u₁, c₁⟩ ← if i.any fun a => j.all (a ≤ ·) then cnt 11 ((unfoldV A (evalT A hE evalDepth) hE hΓ e₁ h₁).run' .nil) else pure ⟨e₁, h₁⟩
    let ⟨u₂, c₂⟩ ← if j.any fun b => i.all (b ≤ ·) then cnt 11 ((unfoldV A (evalT A hE evalDepth) hE hΓ e₂ h₂).run' .nil) else pure ⟨e₂, h₂⟩
    let ⟨h⟩ ← convT A R hE k ⟨first, k₁, k₂⟩ hΓ u₁ u₂ c₁.right c₂.right
    return ⟨c₁.trans hE hΓ (h.trans hE hΓ c₂.symm)⟩

/-- `recSC` with `convT`. -/
def recT (A : Fast E) (W : Nat) : Nat → RecS E ℓ
  | 0 => EraseProof.ProgModel.SlowW.RecS.bot
  | k + 1 =>
    let R : RecS E ℓ := stepC A W fun _ => recT A W k
    { R with
      checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ => do
        let ⟨h⟩ ← runC (convT N say ms A (recT A W k) hE convDepth {} hΓ t t₁ (have ⟨_, h⟩ := ht; ⟨_, h⟩) (have ⟨_, h⟩ := ht₁; ⟨_, h⟩))
        pure ⟨have ⟨_, ht⟩ := ht; .ofDefEq (h.at hE hΓ ht)⟩
      isDefEqTyped := fun hE {_n _Γ} hΓ _ e₁ e₂ he₁ he₂ => do
        let ⟨h⟩ ← runC (convT N say ms A (recT A W k) hE convDepth {} hΓ e₁ e₂ ⟨_, he₁⟩ he₂)
        pure ⟨h.at hE hΓ he₁⟩
      isDefEq := fun hE {_n _Γ} hΓ _ e₁ e₂ he₁ he₂ => do
        let ⟨h⟩ ← runC (convT N say ms A (recT A W k) hE convDepth {} hΓ e₁ e₂ ⟨_, he₁⟩ ⟨_, he₂⟩)
        pure ⟨h.at hE hΓ he₁⟩ }

end

/-! ## One declaration -/

/-- The declarations of the table `m` that `n` mentions, directly or not. -/
partial def visit (m : Std.HashMap Name ConstantInfo) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := m[n]? | return
  let l : List Name := match ci with
    | .inductInfo v => v.all ++ v.ctors ++ v.all.map mkRecName
    | .ctorInfo v => [v.induct]
    | .recInfo v => v.all
    | .quotInfo _ => [``Eq, ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
    | _ => List.nil
  for d in l do visit m d
  for d in ci.type.getUsedConstants do visit m d
  if let some v := ci.value? (allowOpaque := true) then for d in v.getUsedConstants do visit m d

/-- A theorem by its statement. -/
def asStatement : ConstantInfo → ConstantInfo
  | .thmInfo t => .axiomInfo { name := t.name, levelParams := t.levelParams, type := t.type, isUnsafe := false }
  | ci => ci

/-- **One declaration by itself**: `target` of the program `all`, the newest first, with the new value `new?`. For each form of the literals: the check of the value, that of the new value, and
their comparison, with the counters. -/
def traceDecl (say : String → IO Unit) (ms : Nat) (all : List ConstantInfo) (new : List (Name × Lean.Expr)) (target : Name) (forms : List (Bool × Nat)) : IO Unit := do
  let some ci := all.find? (·.name == target) | say s!"no {target}"
  let older := ((all.dropWhile (·.name != target)).drop 1).map asStatement
  let m : Std.HashMap Name ConstantInfo := older.foldl (fun m ci => m.insert ci.name ci) ∅
  let new? := (new.find? (·.1 == target)).map (·.2)
  let v := (ci.value? (allowOpaque := true)).getD (.sort .zero)
  let used := ci.type.getUsedConstants.toList ++ v.getUsedConstants.toList ++ (new?.map (·.getUsedConstants.toList)).getD List.nil
  let ((), names) := ((used ++ [``Eq, ``Quot] ++ opNames).forM (visit m)).run {}
  let P := older.filter fun ci => names.contains ci.name
  let t0 ← threadMs
  let g ← match ← IO.lazyPure fun _ => Lazy.buildEnvK [300, 3000] P.length P with
    | .ok g => pure g
    | .error e => say s!"build: {e.take 300}"; return
  let t1 ← threadMs
  let ks := bigLits litSmall ((new?.getD v)) (bigLits litSmall v (bigLits litSmall ci.type List.nil))
  say s!"## {target}: {P.length} declarations in {t1 - t0} ms; a new value: {new?.isSome}; large literals {ks}"
  let r ← IO.lazyPure fun _ => (stepDeclK g.1 g.2 ci 300).isOk
  say s!"  as in the front at 300, without the new value: {r}, {(← threadMs) - t1} ms"
  let N : Std.HashMap Nat Name := P.foldl (fun m ci => match g.1.B ci.name with
    | some (.const η) => m.insert (hidx η) ci.name
    | some (.ind η _) => m.insert (hidx η) ci.name
    | _ => m) ∅
  let some ⟨_, hN⟩ := natHead? g.1.B | say "Nat"
  let some O := Arith.ar? opsPar g.1.hwf hN.1 g.2 | say "operations"
  for (compact, f) in forms do
    let A : Fast g.1.E := if compact then fastD g.1.henv g.1.hwf hN O f else fastL g.1.henv g.1.hwf hN f g.2
    let ks := if compact then ks else List.nil
    let tr (e : Lean.Expr) := twoLits (natHead_ar hN O) (trR (lps := ci.levelParams) (B := g.1.B) (chkA A f) g.1.hwf f) ks .nil SlowF.ctxWF_nil .nil e
    let some ⟨(a, _), _⟩ ← IO.lazyPure fun _ => tr ci.type | say "  type not translated"
    let some ⟨(b, _), _⟩ ← IO.lazyPure fun _ => tr v | say "  value not translated"
    let R : RecS g.1.E ci.levelParams.length := recT N say ms A (workOf f) f
    discard <| Counters.report slots
    let part (n : String) (x : Unit → Bool) : IO Unit := do
      let t ← threadMs
      let good ← IO.lazyPure fun _ => Counters.count 15 x
      say s!"  {n}, {if compact then "compact" else "unary"} at {f}: {good}, {(← threadMs) - t} ms\n    {← Counters.report slots}"
    let W := workOf f
    match R.checkIsType g.1.hwf SlowF.ctxWF_nil a W with
    | .error _ _ => say "  statement refused"
    | .ok ⟨l, hl⟩ _ =>
      part "value" fun _ => (R.checkAgainst g.1.hwf SlowF.ctxWF_nil b a ⟨l, hl⟩ W) matches .ok ..
      if let some v' := new? then
        let some ⟨(b', _), _⟩ ← IO.lazyPure fun _ => tr v' | say "  new value not translated"
        part "new value" fun _ => (R.checkAgainst g.1.hwf SlowF.ctxWF_nil b' a ⟨l, hl⟩ W) matches .ok ..
        match R.checkAgainst g.1.hwf SlowF.ctxWF_nil b a ⟨l, hl⟩ W, R.checkAgainst g.1.hwf SlowF.ctxWF_nil b' a ⟨l, hl⟩ W with
        | .ok ⟨hb⟩ _, .ok ⟨hb'⟩ _ =>
          discard <| Counters.report slots
          part "old against new" (fun _ => (R.isDefEq g.1.hwf SlowF.ctxWF_nil a b b' hb hb' W) matches .ok ..)
        | _, _ => say "  a value is refused"

end EraseProof.MachineEnv.Trace
