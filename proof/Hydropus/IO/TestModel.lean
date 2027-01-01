import Hydropus.IO.Test

/-!
# Tests: the model returns for the drivers

`Runs` allows a failure of the driver on the model. If the model failed always, `Runs` would say nothing.

* `knotC`: a computable part of the model: the chain of nested runtime calls stops at the depth `c`, and every call of a number kernel fails.
* `runObs_model`, `drive_model`: **a driver that returns on `knotC` returns the same on `model`, for every linked side `L`**. These are theorems.
* The tests run the two drivers on `knotC` to the end, with the result of Lean and no live object. That they return is a computation by compiled
  code (`#eval`) and not a theorem.
-/

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.Loop PureVeir.Proof.Ren
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt)
open Middle.Inline.Big (NumLink tableB)

namespace Hydropus.IO.Test

/-! ## The computable part of the model -/

/-- The oracle that always fails. -/
def failO : CallOracle := fun _ _ _ => .fail none

/-- pure-veir's `Arena.rcGR` at the two allocators of the model. pure-veir marks its own as noncomputable, so the tests have this copy. -/
def rcC (T : MTy → TypeAttr) (fi : Nat) (E c : CallOracle) : CallOracle := fun s a m =>
  if s = sym "pg_dec" then runFuncCFG T c (fi + 6) Free.decFnNLit a m
  else if s = sym "pg_inc" then runFuncCFG T c (fi + 4) incFnLit a m
  else if s = sym "pg_free" then pgFreeModel a m
  else if s = sym "pg_alloc" then pgAlloc a m
  else E s a m

theorem rcC_eq : rcC = Arena.rcGR pgAlloc pgFreeModel := rfl

/-- The same for `Arena.tabR` with a run-time side that fails. -/
def tabC (T : MTy → TypeAttr) (fns : List (ByteArray × Nat × MFunc)) (c : CallOracle) : CallOracle := fun s a m =>
  match fns.find? (fun q => q.1 == s) with
  | some q => runFuncCFG T c q.2.1 q.2.2 a m
  | none => failO s a m

theorem tabC_eq (T : MTy → TypeAttr) : tabC T = Arena.tabR T failO (fun _ g => g) := rfl

/-- `knotP` with the depth `c` in place of the limit, and without number kernels. -/
def knotC (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (c : Nat) : Nat → CallOracle
  | 0 => chainF (rcC T fi failO) c
  | n + 1 => chainF (rcC T fi (tabC T fns (knotC T fi fns c n))) c

theorem failO_le (E : CallOracle) : OFLe failO E := fun _ _ _ => .inl rfl

theorem chain_limF {F : CallOracle → CallOracle} (h : ∀ {c₁ c₂ : CallOracle}, OFLe c₁ c₂ → OFLe (F c₁) (F c₂)) (c : Nat) :
    OFLe (chainF F c) (limF F) := by
  intro s a m
  by_cases e : chainF F c s a m = .fail none
  · exact .inl e
  · exact .inr (limF_eq h e).symm

theorem fle_trans {α : Type} {x y z : Interp α} (h : FLe x y) (h' : FLe y z) : FLe x z := by
  rcases h with h | rfl
  · exact .inl h
  · exact h'

theorem knotC_le (rt : CallOracle) (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (c : Nat) :
    ∀ n, OFLe (knotC T fi fns c n) (RcNumR.knotP rt T fi fns n)
  | 0 => chain_limF (fun h => Arena.rcGR_mono h) c
  | n + 1 => by
    intro s a m
    refine fle_trans (chain_limF (fun h => Arena.rcGR_mono h) c s a m) ?_
    refine Arena.limF_mono (fun h => Arena.rcGR_mono h) (fun h => Arena.rcGR_mono h) (fun d => ?_) s a m
    refine Arena.rcGR_le (Nat.le_refl fi) ?_ d
    intro s a m
    unfold tabC Arena.tabR
    split
    · rename_i q hq
      rw [hq]
      exact Arena.run_mono (knotC_le rt T fi fns c n) (Nat.le_refl _) _ _ _
    · exact .inl rfl

/-! ## The drivers are monotone -/

variable {E E' : CallOracle}

theorem fle_bind {α β : Type} {x y : Interp α} {f g : α → Interp β} (h : FLe x y) (hf : ∀ a, FLe (f a) (g a)) : FLe (x >>= f) (y >>= g) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · match x with
    | .ok a => exact hf a
    | .ub _ => exact .inr rfl
    | .fail _ => exact .inr rfl

theorem call1_fle (h : OFLe E E') (f : ByteArray) (a : Array RuntimeValue) (m : MemoryState) : FLe (call1 E f a m) (call1 E' f a m) :=
  fle_bind (h f a m) fun _ => .inr rfl

theorem retain_fle (h : OFLe E E') (v : RuntimeValue) (m : MemoryState) : FLe (retain E v m) (retain E' v m) := fle_bind (h _ _ m) fun _ => .inr rfl

theorem release_fle (h : OFLe E E') (v : RuntimeValue) (m : MemoryState) : FLe (release E v m) (release E' v m) := fle_bind (h _ _ m) fun _ => .inr rfl

theorem runObs_fle (h : OFLe E E') : ∀ (a : Obs) (m : MemoryState), FLe (runObs E a m) (runObs E' a m)
  | .main, m => call1_fle h _ _ m
  | .num _, _ => .inr rfl
  | .app f x, m => fle_bind (runObs_fle h f m) fun r => fle_bind (runObs_fle h x r.1) fun _ => call1_fle h _ _ _

theorem askNode_fle (h : OFLe E E') (ask t : RuntimeValue) (i : Nat) (m : MemoryState) : FLe (askNode E ask t i m) (askNode E' ask t i m) :=
  fle_bind (retain_fle h _ m) fun _ => fle_bind (retain_fle h _ _) fun _ => fle_bind (call1_fle h _ _ _) fun _ =>
    fle_bind (call1_fle h _ _ _) fun _ => .inr rfl

theorem driveFrom_fle (h : OFLe E E') (k ask : RuntimeValue) : ∀ (rs : List Nat) (t : RuntimeValue) (m : MemoryState),
    FLe (driveFrom E k ask rs t m) (driveFrom E' k ask rs t m) := by
  intro rs
  induction rs with
  | nil =>
    intro t m
    unfold driveFrom
    refine fle_bind (askNode_fle h _ _ _ _) fun a => fle_bind (askNode_fle h _ _ _ _) fun b => ?_
    dsimp only
    split <;> exact fle_bind (release_fle h _ _) fun _ => .inr rfl
  | cons r rs ih =>
    intro t m
    unfold driveFrom
    refine fle_bind (askNode_fle h _ _ _ _) fun a => fle_bind (askNode_fle h _ _ _ _) fun b => ?_
    dsimp only
    split
    · exact fle_bind (release_fle h _ _) fun _ => .inr rfl
    · split
      · exact .inr rfl
      · exact fle_bind (retain_fle h _ _) fun _ => fle_bind (call1_fle h _ _ _) fun _ => fle_bind (call1_fle h _ _ _) fun _ =>
          fle_bind (call1_fle h _ _ _) fun _ => fle_bind (call1_fle h _ _ _) fun _ => fle_bind (ih _ _) fun _ => .inr rfl

theorem drive_fle (h : OFLe E E') (rs : List Nat) (m : MemoryState) : FLe (drive E rs m) (drive E' rs m) :=
  fle_bind (call1_fle h _ _ _) fun _ => fle_bind (retain_fle h _ _) fun _ => fle_bind (retain_fle h _ _) fun _ => fle_bind (call1_fle h _ _ _) fun _ =>
    fle_bind (call1_fle h _ _ _) fun _ => fle_bind (driveFrom_fle h _ _ _ _ _) fun _ => fle_bind (release_fle h _ _) fun _ =>
      fle_bind (release_fle h _ _) fun _ => .inr rfl

theorem fle_ok {α : Type} {x y : Interp α} {a : α} (h : FLe x y) (hx : x = .ok a) : y = .ok a := by
  subst hx
  rcases h with h | h
  · cases h
  · exact h.symm

/-! ## A run of the part is a run of the model -/

/-- The computable part of `IO.model`. `tableF` is `tableB` (`tableF_eq`). -/
def modelC (r : Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) (fi fuel c lv : Nat) : CallOracle :=
  knotC E2E.Tm fi (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableF r ds C))) c lv

variable {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {fi fuel c lv : Nat}

theorem modelC_le (L : NumLink) (F : Nat) : OFLe (modelC r ds C fi fuel c lv) (model r ds C q L F fi fuel lv) := by
  unfold modelC model
  rw [tableF_eq]
  exact knotC_le _ _ _ _ _ _

/-- **A driver of one observation that returns on `modelC` returns the same on the model**, for every linked side. -/
theorem runObs_model {a : Obs} {m : MemoryState} {x : MemoryState × RuntimeValue} (h : runObs (modelC r ds C fi fuel c lv) a m = .ok x)
    (L : NumLink) (F : Nat) : runObs (model r ds C q L F fi fuel lv) a m = .ok x :=
  fle_ok (runObs_fle (modelC_le L F) a m) h

/-- **The same for the driver of a kit.** -/
theorem drive_model {rs : List Nat} {m : MemoryState} {x : MemoryState × List (Nat × Nat) × Option Nat} (h : drive (modelC r ds C fi fuel c lv) rs m = .ok x)
    (L : NumLink) (F : Nat) : drive (model r ds C q L F fi fuel lv) rs m = .ok x :=
  fle_ok (drive_fle (modelC_le L F) rs m) h

/-! ## The runs -/

/-- The memory at the start, `VBuilt.m₀`, with the linked side of the tests, and the model at the bound `b`. -/
def modelOf (n : Name) (b : Nat) : CoreM (VBuilt × CallOracle) := do
  let s ← (sourceOf {} (mkConst n)).run'
  let r : Route := ({} : Config).route
  let .ok ds := kernelPure r.box s.src | throwError "{n}: refused"
  let some (C, q) := r.emitBig ds | throwError "{n}: no module"
  return (q, modelC r ds C b b b b)

#eval show CoreM Unit from do
  let (q, E) ← modelOf ``fTwo 30
  for x in [0, 5, 1000] do
    match runObs E (.app .main (.num x)) (start q) with
    | .ok (m, v) =>
      let live := ((fresh (start q) m).filter (·.live)).length
      unless unbox v = some (fTwo x) && live = 0 do throwError "fTwo at {x}: {repr (unbox v)}"
      IO.println s!"the model of fTwo at {x} returns {repr (unbox v)}, live objects {live}"
    | .ub _ => throwError "undefined behaviour"
    | .fail _ => throwError "the model fails at {x}"

#eval show CoreM Unit from do
  let (q, E) ← modelOf ``progKit 30
  for rs in [List.nil, [3], [3, 0, 0]] do
    match drive E rs (start q) with
    | .ok (m, out) =>
      unless out = (Prog.tree prog).trace rs && (fresh (start q) m).all (!·.live) do throwError "progKit at {rs}: {repr out}"
      IO.println s!"the model of progKit at {rs} returns {repr out}, live objects 0"
    | .ub _ => throwError "undefined behaviour"
    | .fail _ => throwError "the model fails at {rs}"

end Hydropus.IO.Test
