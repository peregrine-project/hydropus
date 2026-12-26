import Middle.M4.Prims
import Middle.LPure.Rel

/-!
# Builtins on first-order values

The simulations of the λpure passes use the value relation `LPure.V`. For builtins that read and
return numbers (`NumPrims`), a builtin call of the source is simulated by the same call on the same
numbers, since `LPure.V` is the identity on numbers. The `Array` and `Int` builtins read and return
constructor objects (the λpure form of the encodings of `Middle.MachineFrag.ArrayInt`), whose
fields hold numbers, constructor objects and the value `□` of pass B (`.pap boxName []`).

* `FOI B v`: `v` is a first-order λpure value: `.erased`, a number, a constructor object of
  first-order fields, or `□` when `B` holds.
* `FOPrims B pr`: every builtin reads and returns first-order values (`NumPrims.fo`: `NumPrims`
  is the case without constructor objects, for every `B`).
* `BoxId pp`: the translation `pp` of partial-application arguments keeps the arguments of `□`.
* `LPure.V.fo_eq`, `LPure.VL.fo_eq`, `LPure.V.fo_refl`: `LPure.V pp J` is the identity on
  first-order values under `BoxId pp`, for every `pp` and `J`: the property of the numbers that the
  passes' builtin case uses.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure

namespace Middle.MachineFrag

open Middle.M4 (Prims NumPrims)

/-- **First-order λpure values**, with `□` (`.pap boxName []`) admitted when `B` holds. -/
inductive FOI (B : Prop) : IVal → Prop
  | erased : FOI B .erased
  | num (n : Nat) : FOI B (.num n)
  | box : B → FOI B (.pap LcnfProof.PassB.boxName List.nil)
  | ctor {i : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} :
      (∀ o ∈ objs, FOI B o) → FOI B (.ctor i objs sc)

/-- **Every builtin reads and returns first-order values.** -/
def FOPrims (B : Prop) (pr : Prims) : Prop :=
  ∀ f ar g, pr f = some (ar, g) → ∀ vs w, g vs = some w → (∀ v ∈ vs, FOI B v) ∧ FOI B w

theorem FOI.mono {B B' : Prop} (h : B → B') {v : IVal} (hv : FOI B v) : FOI B' v := by
  induction hv with
  | erased => exact .erased
  | num n => exact .num n
  | box hb => exact .box (h hb)
  | ctor _ ih => exact .ctor ih

/-- `NumPrims` is the case of numbers. -/
theorem NumPrims.fo {pr : Prims} (h : NumPrims pr) (B : Prop) : FOPrims B pr := by
  intro f ar g hp vs w hg
  obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := h f ar g hp vs w hg
  refine ⟨fun v hv => ?_, .num m⟩
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hv
  exact .num n

/-- The translation of partial-application arguments keeps the (empty) arguments of `□`. -/
def BoxId (pp : LPure.PapR) : Prop := ∀ a, pp LcnfProof.PassB.boxName List.nil a ↔ a = List.nil

theorem boxId_eqP : BoxId LPure.eqP := fun _ => Iff.rfl

end Middle.MachineFrag

namespace Middle.LPure

open Middle.MachineFrag

variable {pp : PapR} {J : JInv}

/-- **`LPure.V` is the identity on first-order values** (source to target). -/
theorem V.fo_eq {v : IVal} (h : FOI (BoxId pp) v) : ∀ {v' : IVal}, V pp J v v' → v' = v := by
  induction h with
  | erased => intro v' hv; cases hv; rfl
  | num n => intro v' hv; cases hv; rfl
  | box hB =>
    intro v' hv
    cases hv with
    | pap hl hp =>
      cases hl
      rw [(hB _).mp hp]
  | @ctor i objs sc hfo ih =>
    intro v' hv
    cases hv with
    | ctor hl =>
      rename_i objs'
      have : objs' = objs := by
        induction objs generalizing objs' with
        | nil => cases hl; rfl
        | cons o os iho =>
          cases hl with
          | cons hx hl' =>
            rw [ih o (by simp) hx, iho (fun x hx' => hfo x (by simp [hx'])) (fun x hx' => ih x (by simp [hx'])) hl']
      rw [this]

theorem VL.fo_eq : ∀ {vs vs' : List IVal}, (∀ v ∈ vs, FOI (BoxId pp) v) → VL pp J vs vs' → vs' = vs
  | List.nil, List.nil, _, .nil => rfl
  | _ :: _, _ :: _, h, .cons hx hl => by
    rw [V.fo_eq (h _ (by simp)) hx, VL.fo_eq (fun v hv => h v (by simp [hv])) hl]

/-- **`LPure.V` relates a first-order value to itself.** -/
theorem V.fo_refl {v : IVal} (h : FOI (BoxId pp) v) : V pp J v v := by
  induction h with
  | erased => exact .erased
  | num n => exact .num n
  | box hB => exact .pap .nil ((hB _).mpr rfl)
  | @ctor i objs sc _ ih =>
    refine .ctor ?_
    clear * - ih
    induction objs with
    | nil => exact .nil
    | cons o os iho => exact .cons (ih o (by simp)) (iho fun x hx => ih x (by simp [hx]))

end Middle.LPure
