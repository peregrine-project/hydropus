import LcnfProof.KlSim.Subst
import LeanToLambdaBox.Erasure.Collect

/-!
# A decision of equality of λ□ terms

`teq a b = true → a = b` (`teq_sound`). `LBTerm` is a nested inductive for which `DecidableEq` is
not derived; the check `chk` of `ECode` uses `teq` to confirm the syntactic equations of `ECode`
(`t = fsub [(x, s)] t'`) on the terms it computes.
-/

open Lean

namespace LcnfProof.KlSim
open EraseProof

def bnEq : BinderName → BinderName → Bool
  | .named a, .named b => a == b
  | .anon, .anon => true
  | _, _ => false

theorem bnEq_sound : ∀ {a b : BinderName}, bnEq a b = true → a = b
  | .named a, .named b, h => by simp [bnEq] at h; rw [h]
  | .anon, .anon, _ => rfl
  | .named _, .anon, h => by simp [bnEq] at h
  | .anon, .named _, h => by simp [bnEq] at h

def iidEq (i j : InductiveId) : Bool := decide (i.mutualBlockName = j.mutualBlockName) && i.idx == j.idx

theorem iidEq_sound {i j : InductiveId} (h : iidEq i j = true) : i = j := by
  obtain ⟨a, b⟩ := i; obtain ⟨c, d⟩ := j
  simp [iidEq] at h; rw [h.1, h.2]

def projEq (p q : ProjectionInfo) : Bool :=
  iidEq p.indType q.indType && p.paramCount == q.paramCount && p.fieldIdx == q.fieldIdx

theorem projEq_sound {p q : ProjectionInfo} (h : projEq p q = true) : p = q := by
  obtain ⟨a, b, c⟩ := p; obtain ⟨d, e, f⟩ := q
  simp only [projEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [iidEq_sound h.1.1, h.1.2, h.2]

def primEq : PrimVal → PrimVal → Bool
  | ⟨.primInt, a⟩, ⟨.primInt, b⟩ => decide (a = b)

theorem primEq_sound : ∀ {p q : PrimVal}, primEq p q = true → p = q
  | ⟨.primInt, a⟩, ⟨.primInt, b⟩, h => by simp [primEq] at h; rw [h]

mutual
/-- Structural equality of λ□ terms. -/
def teq : LBTerm → LBTerm → Bool
  | .box, .box => true
  | .bvar n, .bvar m => n == m
  | .fvar x, .fvar y => x == y
  | .lambda na b, .lambda nb c => bnEq na nb && teq b c
  | .letIn na b b', .letIn nb c c' => bnEq na nb && teq b c && teq b' c'
  | .app u v, .app u' v' => teq u u' && teq v v'
  | .const k, .const k' => decide (k = k')
  | .construct i n as, .construct i' n' as' => iidEq i i' && n == n' && teqL as as'
  | .case ip d brs, .case ip' d' brs' =>
    iidEq ip.1 ip'.1 && ip.2 == ip'.2 && teq d d' && teqB brs brs'
  | .proj p d, .proj p' d' => projEq p p' && teq d d'
  | .fix ds i, .fix ds' i' => teqD ds ds' && i == i'
  | .prim p, .prim p' => primEq p p'
  | _, _ => false
def teqL : List LBTerm → List LBTerm → Bool
  | [], [] => true
  | a :: as, b :: bs => teq a b && teqL as bs
  | _, _ => false
def teqB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Bool
  | [], [] => true
  | (ns, a) :: as, (ms, b) :: bs => teqN ns ms && teq a b && teqB as bs
  | _, _ => false
def teqD : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Bool
  | [], [] => true
  | ⟨n, a, r⟩ :: as, ⟨m, b, s⟩ :: bs => bnEq n m && teq a b && r == s && teqD as bs
  | _, _ => false
def teqN : List BinderName → List BinderName → Bool
  | [], [] => true
  | a :: as, b :: bs => bnEq a b && teqN as bs
  | _, _ => false
end

theorem teqN_sound : ∀ {as bs : List BinderName}, teqN as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [teqN, Bool.and_eq_true] at h
    rw [bnEq_sound h.1, teqN_sound h.2]
  | [], _ :: _, h => by simp [teqN] at h
  | _ :: _, [], h => by simp [teqN] at h

mutual
theorem teq_sound : ∀ {a b : LBTerm}, teq a b = true → a = b
  | .box, .box, _ => rfl
  | .bvar n, .bvar m, h => by simp [teq] at h; rw [h]
  | .fvar x, .fvar y, h => by simp only [teq] at h; rw [(fv_beq_iff x y).mp h]
  | .lambda na b, .lambda nb c, h => by
    simp only [teq, Bool.and_eq_true] at h; rw [bnEq_sound h.1, teq_sound h.2]
  | .letIn na b b', .letIn nb c c', h => by
    simp only [teq, Bool.and_eq_true] at h; rw [bnEq_sound h.1.1, teq_sound h.1.2, teq_sound h.2]
  | .app u v, .app u' v', h => by
    simp only [teq, Bool.and_eq_true] at h; rw [teq_sound h.1, teq_sound h.2]
  | .const k, .const k', h => by simp [teq] at h; rw [h]
  | .construct i n as, .construct i' n' as', h => by
    simp only [teq, Bool.and_eq_true, beq_iff_eq] at h
    rw [iidEq_sound h.1.1, h.1.2, teqL_sound h.2]
  | .case ip d brs, .case ip' d' brs', h => by
    simp only [teq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have : ip = ip' := Prod.ext (iidEq_sound h1) h2
    rw [this, teq_sound h3, teqB_sound h4]
  | .proj p d, .proj p' d', h => by
    simp only [teq, Bool.and_eq_true] at h; rw [projEq_sound h.1, teq_sound h.2]
  | .fix ds i, .fix ds' i', h => by
    simp only [teq, Bool.and_eq_true, beq_iff_eq] at h; rw [teqD_sound h.1, h.2]
  | .prim p, .prim p', h => by simp only [teq] at h; rw [primEq_sound h]
  | .box, .bvar _, h | .box, .fvar _, h | .box, .lambda .., h | .box, .letIn .., h
  | .box, .app .., h | .box, .const _, h | .box, .construct .., h | .box, .case .., h
  | .box, .proj .., h | .box, .fix .., h | .box, .prim _, h => by simp [teq] at h
  | .bvar _, .box, h | .bvar _, .fvar _, h | .bvar _, .lambda .., h | .bvar _, .letIn .., h
  | .bvar _, .app .., h | .bvar _, .const _, h | .bvar _, .construct .., h | .bvar _, .case .., h
  | .bvar _, .proj .., h | .bvar _, .fix .., h | .bvar _, .prim _, h => by simp [teq] at h
  | .fvar _, .box, h | .fvar _, .bvar _, h | .fvar _, .lambda .., h | .fvar _, .letIn .., h
  | .fvar _, .app .., h | .fvar _, .const _, h | .fvar _, .construct .., h | .fvar _, .case .., h
  | .fvar _, .proj .., h | .fvar _, .fix .., h | .fvar _, .prim _, h => by simp [teq] at h
  | .lambda .., .box, h | .lambda .., .bvar _, h | .lambda .., .fvar _, h | .lambda .., .letIn .., h
  | .lambda .., .app .., h | .lambda .., .const _, h | .lambda .., .construct .., h
  | .lambda .., .case .., h | .lambda .., .proj .., h | .lambda .., .fix .., h
  | .lambda .., .prim _, h => by simp [teq] at h
  | .letIn .., .box, h | .letIn .., .bvar _, h | .letIn .., .fvar _, h | .letIn .., .lambda .., h
  | .letIn .., .app .., h | .letIn .., .const _, h | .letIn .., .construct .., h
  | .letIn .., .case .., h | .letIn .., .proj .., h | .letIn .., .fix .., h
  | .letIn .., .prim _, h => by simp [teq] at h
  | .app .., .box, h | .app .., .bvar _, h | .app .., .fvar _, h | .app .., .lambda .., h
  | .app .., .letIn .., h | .app .., .const _, h | .app .., .construct .., h
  | .app .., .case .., h | .app .., .proj .., h | .app .., .fix .., h
  | .app .., .prim _, h => by simp [teq] at h
  | .const _, .box, h | .const _, .bvar _, h | .const _, .fvar _, h | .const _, .lambda .., h
  | .const _, .letIn .., h | .const _, .app .., h | .const _, .construct .., h
  | .const _, .case .., h | .const _, .proj .., h | .const _, .fix .., h
  | .const _, .prim _, h => by simp [teq] at h
  | .construct .., .box, h | .construct .., .bvar _, h | .construct .., .fvar _, h
  | .construct .., .lambda .., h | .construct .., .letIn .., h | .construct .., .app .., h
  | .construct .., .const _, h | .construct .., .case .., h | .construct .., .proj .., h
  | .construct .., .fix .., h | .construct .., .prim _, h => by simp [teq] at h
  | .case .., .box, h | .case .., .bvar _, h | .case .., .fvar _, h | .case .., .lambda .., h
  | .case .., .letIn .., h | .case .., .app .., h | .case .., .const _, h
  | .case .., .construct .., h | .case .., .proj .., h | .case .., .fix .., h
  | .case .., .prim _, h => by simp [teq] at h
  | .proj .., .box, h | .proj .., .bvar _, h | .proj .., .fvar _, h | .proj .., .lambda .., h
  | .proj .., .letIn .., h | .proj .., .app .., h | .proj .., .const _, h
  | .proj .., .construct .., h | .proj .., .case .., h | .proj .., .fix .., h
  | .proj .., .prim _, h => by simp [teq] at h
  | .fix .., .box, h | .fix .., .bvar _, h | .fix .., .fvar _, h | .fix .., .lambda .., h
  | .fix .., .letIn .., h | .fix .., .app .., h | .fix .., .const _, h
  | .fix .., .construct .., h | .fix .., .case .., h | .fix .., .proj .., h
  | .fix .., .prim _, h => by simp [teq] at h
  | .prim _, .box, h | .prim _, .bvar _, h | .prim _, .fvar _, h | .prim _, .lambda .., h
  | .prim _, .letIn .., h | .prim _, .app .., h | .prim _, .const _, h
  | .prim _, .construct .., h | .prim _, .case .., h | .prim _, .proj .., h
  | .prim _, .fix .., h => by simp [teq] at h
theorem teqL_sound : ∀ {as bs : List LBTerm}, teqL as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [teqL, Bool.and_eq_true] at h; rw [teq_sound h.1, teqL_sound h.2]
  | [], _ :: _, h => by simp [teqL] at h
  | _ :: _, [], h => by simp [teqL] at h
theorem teqB_sound : ∀ {as bs : List (List BinderName × LBTerm)}, teqB as bs = true → as = bs
  | [], [], _ => rfl
  | (ns, a) :: as, (ms, b) :: bs, h => by
    simp only [teqB, Bool.and_eq_true] at h
    rw [teqN_sound h.1.1, teq_sound h.1.2, teqB_sound h.2]
  | [], _ :: _, h => by simp [teqB] at h
  | _ :: _, [], h => by simp [teqB] at h
theorem teqD_sound : ∀ {as bs : List (@FixDef LBTerm)}, teqD as bs = true → as = bs
  | [], [], _ => rfl
  | ⟨n, a, r⟩ :: as, ⟨m, b, s⟩ :: bs, h => by
    simp only [teqD, Bool.and_eq_true, beq_iff_eq] at h
    rw [bnEq_sound h.1.1.1, teq_sound h.1.1.2, h.1.2, teqD_sound h.2]
  | [], _ :: _, h => by simp [teqD] at h
  | _ :: _, [], h => by simp [teqD] at h
end

end LcnfProof.KlSim
