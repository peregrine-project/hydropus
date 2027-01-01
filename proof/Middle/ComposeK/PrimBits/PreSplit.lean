import Middle.FrontProg.Closed.FrontCheck

/-!
# The check of the earlier definitions in parts

`preDefsCheck` (`FrontProg/Closed/FrontCheck.lean`) checks every declaration of a program in one run. `preOneB` is its step at one
declaration, `preAtB P i` that step at the declaration `i` of `P`. `preDefsCheck_of_parts`: the check succeeds when every step
does. So the kernel can check the steps in separate theorems.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Closed
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF EraseProof.ProgModel.QEnv
open Metalean (Env EnvWF Sigs)

namespace Middle.Prim.Bits

variable {ζ : Sigs} (k tk : Nat) (E : Env ζ) (B : Binds ζ) (hE : EnvWF E) (view : EnvView) (cfg : ErasureConfig)

/-- The step of `preDefsCheck` at the declaration `ci` with the declarations `Q` before it. -/
def preOneB (ci : ConstantInfo) (Q : List ConstantInfo) : Bool :=
  match preDef? view cfg ci with
  | none => true
  | some pre =>
    constsInB (fun c => c == ci.name || (findDecl Q c).isSome) pre && constAtB ci.name (ci.levelParams.map .param) pre &&
      match trAny E B hE k tk ci.levelParams pre, trAny E B hE k tk ci.levelParams ci.type with
      | some ⟨p, _⟩, some ⟨T, _⟩ => (checkTypedP (SlowW.recSel k) hE ctxWF_nil p T).toBool
      | _, _ => false

/-- The step at the declaration `i` of `P`. -/
def preAtB (P : List ConstantInfo) (i : Nat) : Bool :=
  match P.drop i with
  | [] => true
  | ci :: Q => preOneB k tk E B hE view cfg ci Q

theorem preDefsCheckR_cons {ci : ConstantInfo} {Q : List ConstantInfo}
    (hQ : (preDefsCheckR k tk E B hE view cfg Q).toBool = true) (h : preOneB k tk E B hE view cfg ci Q = true) :
    (preDefsCheckR k tk E B hE view cfg (ci :: Q)).toBool = true := by
  unfold preOneB at h
  unfold preDefsCheckR
  grind [Except.toBool]

theorem preDefsCheckR_of_parts : ∀ {P : List ConstantInfo}, (∀ i < P.length, preAtB k tk E B hE view cfg P i = true) →
    (preDefsCheckR k tk E B hE view cfg P).toBool = true
  | [], _ => rfl
  | _ :: _, h => preDefsCheckR_cons k tk E B hE view cfg
      (preDefsCheckR_of_parts fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) (h 0 (Nat.zero_lt_succ _))

/-- **`preDefsCheck` from its steps**, for a program in which every definition is alone in its block. -/
theorem preDefsCheck_of_parts {P : List ConstantInfo} (hs : singleBlocksC P = true)
    (h : ∀ i < P.length, preAtB k tk E B hE view cfg P i = true) : (preDefsCheck k tk E B hE view cfg P).toBool = true := by
  have h' := preDefsCheckR_of_parts k tk E B hE view cfg h
  unfold preDefsCheck
  rw [dite_eq_left hs]
  revert h'
  cases preDefsCheckR k tk E B hE view cfg P
  · exact id
  · exact fun _ => rfl

end Middle.Prim.Bits
