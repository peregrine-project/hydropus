import Hydropus.IO.CodeRight
import Hydropus.IO.Counted

/-!
# The cost of an observation on λpure, with closures

`RcRet.needCall` of pure-veir counts bytes and gives a closure the price `2^64`, so that no program with a closure has a cost. Here a closure has the
size of its object. The functions are computable; the fuel is that of the evaluation.

* **`CostObs`**: the value of an observation, a bound on the references and a bound on the bytes requested. `CostObs.det`: they do not depend on the fuel.
* `cost_of_pure`: each observation with a number has a cost.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink

namespace Hydropus.IO

/-- The bytes of a closure object with `n` arguments: 24 for the head, 8 for each argument, rounded as the allocator does. -/
def closB (n : Nat) : Nat := RcRet.cell (24 + 8 * n)

/-- The stack frame in which `pg_apply_1` passes the `ar` arguments of a closure that has them all. Its addresses are not used again either. -/
def frameB (ar : Nat) : Nat := RcRet.cell (8 * ar)

/-- What `pg_apply_1` requests when a closure with `u` arguments of `ar` gets `k` more, one at a time: closures, then the frame of the call. -/
def stepsB (ar : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | u, k + 1 => if u + 1 < ar then closB (u + 1) + stepsB ar (u + 1) k else frameB ar

/-- **The bytes of a call of a primitive.** Only primitives have a price. -/
class PrimCost where
  b : Name → List IVal → Nat
  none : ∀ {f}, f ∉ natPrimsC → ∀ vs, b f vs = 0

/-- The price over the kernels for numbers, `RcRet.primB`: a primitive on arrays costs `2^64` there, since no kernel for it is assumed. This is the price in
each statement that names no other one. -/
instance (priority := low) numCost : PrimCost := ⟨RcRet.primB, primB_none⟩

@[simp] theorem numCost_b (f : Name) (vs : List IVal) : @PrimCost.b numCost f vs = RcRet.primB f vs := rfl

section
variable [PrimCost]
-- Extra bytes of a call: none for the source, the object that a reuse function may request for the counted program (`RcRet.Tok.xR`).
variable (xt : Name → List IVal → Nat)

mutual
def bytesCode (P : IProg) : Nat → IEnv → Code .impure → Nat
  | 0, _, _ => 0
  | n + 1, ρ, .let d k => bytesLet P n ρ d.value +
      match evalLet P n ρ d.value with
      | .ok v => bytesCode P n ((d.fvarId, v) :: ρ) k
      | _ => 0
  | n + 1, ρ, .jp d k => bytesCode P n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k
  | n + 1, ρ, .jmp j args =>
      match argVals ρ args, ρ.find? j with
      | .ok vs, some (.jp ρ' ps body) => bytesCode P n (bindParams ρ' ps vs) body
      | _, _ => 0
  | n + 1, ρ, .cases c =>
      match (ρ.find? c.discr).bind tagOf with
      | some t =>
        match altForTag c.alts.toList t with
        | some code => bytesCode P n ρ code
        | none => 0
      | none => 0
  | n + 1, ρ, .uset x i y k _ =>
      match setScalar ρ x y i with
      | .ok ρ' => bytesCode P n ρ' k
      | _ => 0
  | n + 1, ρ, .sset x i off y _ k _ =>
      match setScalar ρ x y (i + off) with
      | .ok ρ' => bytesCode P n ρ' k
      | _ => 0
  | n + 1, ρ, .inc _ _ _ _ k _ => bytesCode P n ρ k
  | n + 1, ρ, .dec _ _ _ _ _ k _ => bytesCode P n ρ k
  | _ + 1, _, _ => 0

def bytesLet (P : IProg) : Nat → IEnv → LetValue .impure → Nat
  | 0, _, _ => 0
  | _ + 1, _, .ctor i _ _ => RcRet.ctorB i
  | _ + 1, _, .pap _ args _ => closB args.size
  | n + 1, ρ, .fvar f args =>
      match argVals ρ args, ρ.find? f with
      | .ok vs, some v => bytesApply P n v vs
      | _, _ => 0
  | n + 1, ρ, .fap f args _ =>
      match argVals ρ args with
      | .ok vs => bytesCall P n f vs
      | _ => 0
  | _ + 1, _, _ => 0

def bytesApply (P : IProg) : Nat → IVal → List IVal → Nat
  | 0, _, _ => 0
  | n + 1, .pap f us, v :: vs =>
      match P.arity? f with
      | some ar => stepsB ar us.length (vs.length + 1) +
          if (us ++ v :: vs).length < ar then 0
          else bytesCall P n f ((us ++ v :: vs).take ar) +
            match callDecl P n f ((us ++ v :: vs).take ar) with
            | .ok r => bytesApply P n r ((us ++ v :: vs).drop ar)
            | _ => 0
      | none => 0
  | _ + 1, _, _ => 0

def bytesCall (P : IProg) : Nat → Name → List IVal → Nat
  | 0, _, _ => 0
  | n + 1, f, vs => xt f vs +
      match P.decl? f with
      | some d =>
        match d.value with
        | .code body => if d.params.size == vs.length then bytesCode P n (bindParams List.nil (declParams d) vs) body else 0
        | .extern _ => 0
      | none => PrimCost.b f vs
end
end

section
variable [PrimCost]

/-- No extra bytes. -/
def noX : Name → List IVal → Nat := fun _ _ => 0

/-- **The cost of an observation**: its value, a bound `R` on the references and a bound `A` on the bytes requested. References are those of
`callDeclS` and `applyValS`, plus two for the closure and the argument that the driver passes. -/
inductive CostObs (P : IProg) : Obs → IVal → Nat → Nat → Prop
  | main {k v b} : callDeclS P k LcnfProof.PassB.mainName List.nil = .ok (v, b) →
      CostObs P .main v (b + 1) (bytesCall noX P k LcnfProof.PassB.mainName List.nil)
  | num {n} : CostObs P (.num n) (.num n) 1 0
  | app {f x vf vx r₁ r₂ a₁ a₂ k v b} : CostObs P f vf r₁ a₁ → CostObs P x vx r₂ a₂ → applyValS P k vf (List.cons vx List.nil) = .ok (v, b) →
      CostObs P (.app f x) v (r₁ + r₂ + b + 2) (a₁ + a₂ + bytesApply noX P k vf (List.cons vx List.nil))

/-- **The bytes do not depend on the fuel**, from a fuel on at which the evaluation returns. -/
theorem bytes_mono (xt : Name → List IVal → Nat) (P : IProg) : ∀ n m, n ≤ m →
    (∀ ρ c r, evalCode P n ρ c = .ok r → bytesCode xt P n ρ c = bytesCode xt P m ρ c) ∧
    (∀ ρ v r, evalLet P n ρ v = .ok r → bytesLet xt P n ρ v = bytesLet xt P m ρ v) ∧
    (∀ v vs r, applyVal P n v vs = .ok r → bytesApply xt P n v vs = bytesApply xt P m v vs) ∧
    (∀ f vs r, callDecl P n f vs = .ok r → bytesCall xt P n f vs = bytesCall xt P m f vs)
  | 0, _, _ => by
    refine ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩
    · rw [evalCode.eq_def] at h; cases h
    · rw [evalLet.eq_def] at h; cases h
    · rw [applyVal.eq_def] at h; cases h
    · rw [callDecl.eq_def] at h; cases h
  | n + 1, m + 1, hnm => by
    have hn : n ≤ m := Nat.le_of_succ_le_succ hnm
    obtain ⟨iC, iL, iA, iD⟩ := bytes_mono xt P n m hn
    refine ⟨fun ρ c r h => ?_, fun ρ v r h => ?_, fun v vs r h => ?_, fun f vs r h => ?_⟩
    · rw [evalCode.eq_def] at h
      cases c <;> simp only at h <;> try (simp only [bytesCode]; done)
      case «let» d k =>
        obtain ⟨v, h1, h2⟩ := bind_ok_inv h
        simp only [bytesCode]
        rw [iL _ _ _ h1, h1, evalLet_mono P h1 (by simp) hn]
        simp only [iC _ _ _ h2]
      case jp d k => simp only [bytesCode]; exact iC _ _ _ h
      case jmp j args =>
        obtain ⟨vs, h1, h2⟩ := bind_ok_inv h
        simp only [bytesCode, h1]
        split at h2
        · rename_i e
          split at h2
          · simp only [e]; exact iC _ _ _ h2
          · cases h2
        · cases h2
      case cases c =>
        simp only [bytesCode]
        split at h
        · rename_i e
          split at h
          · rename_i e'; simp only [e, e']; exact iC _ _ _ h
          · cases h
        · cases h
      case uset =>
        obtain ⟨v, h1, h2⟩ := bind_ok_inv h
        simp only [bytesCode, h1]; exact iC _ _ _ h2
      case sset =>
        obtain ⟨v, h1, h2⟩ := bind_ok_inv h
        simp only [bytesCode, h1]; exact iC _ _ _ h2
      case inc => simp only [bytesCode]; exact iC _ _ _ h
      case dec => simp only [bytesCode]; exact iC _ _ _ h
    · rw [evalLet.eq_def] at h
      cases v <;> simp only at h <;> try (simp only [bytesLet]; done)
      case fvar f args =>
        obtain ⟨vs, h1, h2⟩ := bind_ok_inv h
        simp only [bytesLet, h1]
        split at h2
        · rename_i e
          simp only [e]; exact iA _ _ _ h2
        · cases h2
      case fap f args _ =>
        obtain ⟨vs, h1, h2⟩ := bind_ok_inv h
        simp only [bytesLet, h1]
        exact iD _ _ _ h2
    · rw [applyVal.eq_def] at h
      cases vs with
      | nil => simp only [bytesApply]
      | cons x xs =>
        cases v <;> simp only at h <;> try (simp only [bytesApply]; done)
        case pap f us =>
          simp only [bytesApply]
          split at h
          · rename_i ar e
            simp only [e]
            split at h
            · rename_i h3; rw [ite_eq_left h3, ite_eq_left h3]
            · rename_i h3
              obtain ⟨w, h1, h2⟩ := bind_ok_inv h
              rw [ite_eq_right h3, ite_eq_right h3]
              rw [iD _ _ _ h1, h1, callDecl_mono P h1 (by simp) hn]
              simp only [iA _ _ _ h2]
          · cases h
    · rw [callDecl.eq_def] at h
      simp only at h
      simp only [bytesCall]
      split at h
      · rename_i e
        split at h
        · rename_i e'
          split at h
          · rename_i e''; simp only [e, e']; rw [ite_eq_left e'', ite_eq_left e'', iC _ _ _ h]
          · cases h
        · cases h
      · rename_i e; simp only [e]

theorem bytesCall_det {xt : Name → List IVal → Nat} {P : IProg} {n m : Nat} {f : Name} {vs : List IVal} {v w : IVal}
    (h : callDecl P n f vs = .ok v) (h' : callDecl P m f vs = .ok w) : bytesCall xt P n f vs = bytesCall xt P m f vs := by
  rcases Nat.le_total n m with g | g
  · exact (bytes_mono xt P n m g).2.2.2 _ _ _ h
  · exact ((bytes_mono xt P m n g).2.2.2 _ _ _ h').symm

theorem bytesApply_det {xt : Name → List IVal → Nat} {P : IProg} {n m : Nat} {f : IVal} {vs : List IVal} {v w : IVal}
    (h : applyVal P n f vs = .ok v) (h' : applyVal P m f vs = .ok w) : bytesApply xt P n f vs = bytesApply xt P m f vs := by
  rcases Nat.le_total n m with g | g
  · exact (bytes_mono xt P n m g).2.2.1 _ _ _ h
  · exact ((bytes_mono xt P m n g).2.2.1 _ _ _ h').symm

/-- **The value and the costs of an observation are functions of the program and the observation**: the fuel in `CostObs` does not matter. -/
theorem CostObs.det {P : IProg} {a : Obs} {v v' : IVal} {R R' A A' : Nat} (h : CostObs P a v R A) (h' : CostObs P a v' R' A') :
    v = v' ∧ R = R' ∧ A = A' := by
  induction h generalizing v' R' A' with
  | @main k v b h =>
    cases h' with
    | @main k' _ b' h' =>
      have e1 := (evalS_mono P k (max k k') (Nat.le_max_left _ _)).2.2.1 _ _ _ h
      have e2 := (evalS_mono P k' (max k k') (Nat.le_max_right _ _)).2.2.1 _ _ _ h'
      cases e1.symm.trans e2
      exact ⟨rfl, rfl, bytesCall_det (callDeclS_sound h) (callDeclS_sound h')⟩
  | num => cases h'; exact ⟨rfl, rfl, rfl⟩
  | @app f x vf vx r₁ r₂ a₁ a₂ k v b _ _ h ihf ihx =>
    cases h' with
    | @app _ _ _ _ _ _ _ _ k' _ b' hf hx h' =>
      obtain ⟨rfl, rfl, rfl⟩ := ihf hf
      obtain ⟨rfl, rfl, rfl⟩ := ihx hx
      have e1 := (evalS_mono P k (max k k') (Nat.le_max_left _ _)).2.2.2 _ _ _ h
      have e2 := (evalS_mono P k' (max k k') (Nat.le_max_right _ _)).2.2.2 _ _ _ h'
      cases e1.symm.trans e2
      exact ⟨rfl, rfl, by rw [bytesApply_det ((evalS_sound P k).2.2.2 _ _ _ h) ((evalS_sound P k').2.2.2 _ _ _ h')]⟩

/-- **Each observation of the λpure program that the gate has compared with the counted program has a cost.** The comparison covers every application that
the driver makes (`tot`), so no check speaks of the calls of the driver. -/
theorem cost_of_val {ds dr : List (Decl .impure)} {ss : List Live.Reu.Sk} (S : FSim ds dr ss) (hm : LcnfProof.PassB.mainName ∈ ds.map (·.name))
    {a : Obs} {v : IVal} (h : ValObs (progC ds) a v) : ∃ R A v', CostObs (progC ds) a v R A ∧ RcRlink.VS ds dr ss v v' := by
  induction h with
  | @main k v h =>
    obtain ⟨b, hb⟩ := (tot S k).call _ _ _ _ ⟨.inl hm⟩ .nil h
    obtain ⟨w', h1, -⟩ := (fwd S k).call _ _ _ _ _ ⟨.inl hm⟩ .nil hb
    exact ⟨_, _, w', .main hb, h1⟩
  | num => exact ⟨_, _, _, .num, .num _⟩
  | @app f x vf vx k v _ _ h ihf ihx =>
    obtain ⟨_, _, f', hf, rf⟩ := ihf
    obtain ⟨_, _, x', hx, rx⟩ := ihx
    obtain ⟨b, hb⟩ := (tot S k).app _ _ _ _ _ rf (.cons rx .nil) h
    obtain ⟨w', h1, -⟩ := (fwd S k).app _ _ _ _ _ _ rf (.cons rx .nil) hb
    exact ⟨_, _, w', .app hf hx hb, h1⟩

/-- A number of an observation of the front's program has a cost. -/
theorem cost_of_pure {K : Kd} {ds : Array (Decl .impure)} (hw : E2E.NatW.wcheck ds = true) (hk : Middle.Inline.Tag.rcCheckB K ds = true) {a : Obs}
    {n : Nat} (h : PureNum ds a n) : ∃ R A, CostObs (progC (srcOf ds)) a (.num n) R A := by
  obtain ⟨h1, -, h3⟩ := gate_parts hk
  obtain ⟨R, A, _, hC, -⟩ := cost_of_val (fwdB_sound h3) (srcB_sound h1).2.2.2.1 (valObs_src hw hk h)
  exact ⟨R, A, hC⟩

/-- **The cost, computed**: the value of the observation, the bound on the references and the bound on the bytes; `none` if the fuel is too small. -/
def costOf (P : IProg) (fuel : Nat) : Obs → Option (IVal × Nat × Nat)
  | .main => match callDeclS P fuel LcnfProof.PassB.mainName List.nil with
    | .ok (v, b) => some (v, b + 1, bytesCall noX P fuel LcnfProof.PassB.mainName List.nil)
    | _ => none
  | .num n => some (.num n, 1, 0)
  | .app f x => match costOf P fuel f, costOf P fuel x with
    | some (vf, r₁, a₁), some (vx, r₂, a₂) => match applyValS P fuel vf (List.cons vx List.nil) with
      | .ok (v, b) => some (v, r₁ + r₂ + b + 2, a₁ + a₂ + bytesApply noX P fuel vf (List.cons vx List.nil))
      | _ => none
    | _, _ => none

theorem costOf_sound {P : IProg} {k : Nat} : ∀ {a : Obs} {v : IVal} {R A : Nat}, costOf P k a = some (v, R, A) → CostObs P a v R A
  | .main, v, R, A, h => by
    unfold costOf at h
    split at h
    · rename_i e; cases h; exact .main e
    · cases h
  | .num n, v, R, A, h => by cases h; exact .num
  | .app f x, v, R, A, h => by
    unfold costOf at h
    split at h
    · rename_i e1 e2
      split at h
      · rename_i e3; cases h; exact .app (costOf_sound e1) (costOf_sound e2) e3
      · cases h
    · cases h
end

end Hydropus.IO
