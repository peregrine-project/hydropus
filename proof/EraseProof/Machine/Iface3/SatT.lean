import Pipeline.Spec.StatementsL
import LcnfProof.Pass.NoLimbs

/-!
# Saturation of λ□ terms by argument counts

`WfLB.sat` and `WfLB.satL` ask `satT` (`LcnfProof/PassBN/Sat.lean`): a realised operation is the
head of an application with as many arguments as its arity (or fewer, under a further application
of the result), and every `λ` named `limbs` binds a limb spine. `opsSatT k t` is the λ□ counterpart
of a condition on source terms: every realised operation is applied to at least its arity (`k` arguments pending at the current
position), and every `λ` passes `limbsOK`, as in `satT`.

* `natOps_ar`: the realised operations have arity one or two (kernel).
* `satT_of_opsSatT`: `opsSatT 0 t` implies `satT t` (with `satH` at a head with pending arguments,
  `satL`, `satB`, `satD` for the nested lists).

The other half is `erasesMR_opsSat` (`SatInd.lean`): an erasure (`ErasesMR`) of a source term whose
realised operations are saturated satisfies `opsSatT 0`, under the hypotheses `SatOpen`.

Counterpart: none (λ□ has no realised operations in MetaRocq or CertiRocq).
-/

open Lean EraseProof AsmNat
open LcnfProof.PassB.N

namespace EraseProof.Machine.Iface3

mutual
/-- Every realised operation of the term is applied to at least its arity, `k` arguments pending;
every `λ` passes `limbsOK`. -/
def opsSatT : Nat → LBTerm → Bool
  | k, .app f a => opsSatT (k + 1) f && opsSatT 0 a
  | k, .const c =>
    match natOpOf c with
    | some op => decide (op.ar ≤ k)
    | none => true
  | _, .lambda na b => limbsOK na b && opsSatT 0 b
  | _, .letIn _ b b' => opsSatT 0 b && opsSatT 0 b'
  | _, .construct _ _ args => opsSatTL args
  | _, .case _ d brs => opsSatT 0 d && opsSatTB brs
  | _, .proj _ d => opsSatT 0 d
  | _, .fix defs _ => opsSatTD defs
  | _, .box => true
  | _, .bvar _ => true
  | _, .fvar _ => true
  | _, .prim _ => true
def opsSatTL : List LBTerm → Bool
  | List.nil => true
  | t :: ts => opsSatT 0 t && opsSatTL ts
def opsSatTB : List (List BinderName × LBTerm) → Bool
  | List.nil => true
  | (_, b) :: bs => opsSatT 0 b && opsSatTB bs
def opsSatTD : List (@FixDef LBTerm) → Bool
  | List.nil => true
  | d :: ds => opsSatT 0 d.body && opsSatTD ds
end

/-- The realised operations have arity one or two. -/
theorem natOps_ar_B : natOps.all (fun op => decide (1 ≤ op.ar) && decide (op.ar ≤ 2)) = true := by
  decide +kernel

theorem natOps_ar {c : Kername} {op : NatOp} (h : natOpOf c = some op) : 1 ≤ op.ar ∧ op.ar ≤ 2 := by
  have hm : op ∈ natOps := List.mem_of_find?_eq_some h
  have := List.all_eq_true.mp natOps_ar_B op hm
  simpa using this

theorem limbsOK_of_not_isLimbs {na : BinderName} {b : LBTerm}
    (h : Middle.LBoxNat.isLimbs na = false) : limbsOK na b = true := by
  cases na with
  | anon => rfl
  | named s =>
    simp only [Middle.LBoxNat.isLimbs, beq_eq_false_iff_ne, ne_eq] at h
    simp [limbsOK, h]

theorem opsSatT_app (k : Nat) (f a : LBTerm) :
    opsSatT k (.app f a) = (opsSatT (k + 1) f && opsSatT 0 a) := by
  simp only [opsSatT]

theorem satH_app_of_ne {f a : LBTerm} (hf : ∀ c, f ≠ .const c) :
    satH (.app f a) = (satH f && satT a) := by
  cases f with
  | const c => exact absurd rfl (hf c)
  | _ => simp only [satH]

mutual
/-- **`opsSatT` gives `satT`**, and `satH` at a position with pending arguments. -/
theorem satT_of_opsSatT : ∀ (t : LBTerm), opsSatT 0 t = true → satT t = true
  | .app f a, h => by
    simp only [opsSatT, Bool.and_eq_true] at h
    simp only [satT, Bool.and_eq_true]
    exact ⟨satH_of_opsSatT f 0 h.1 (Or.inl rfl), satT_of_opsSatT a h.2⟩
  | .const c, h => by
    simp only [opsSatT] at h
    simp only [satT]
    split at h
    · rename_i op hop
      have := (natOps_ar hop).1
      simp at h
      omega
    · rename_i hop
      simp [hop]
  | .lambda na b, h => by
    simp only [opsSatT, Bool.and_eq_true] at h
    simp only [satT, Bool.and_eq_true]
    exact ⟨h.1, satT_of_opsSatT b h.2⟩
  | .letIn _ b b', h => by
    simp only [opsSatT, Bool.and_eq_true] at h
    simp only [satT, Bool.and_eq_true]
    exact ⟨satT_of_opsSatT b h.1, satT_of_opsSatT b' h.2⟩
  | .construct _ _ args, h => by
    simp only [opsSatT] at h
    simp only [satT]
    exact satL_of_opsSatTL args h
  | .case _ d brs, h => by
    simp only [opsSatT, Bool.and_eq_true] at h
    simp only [satT, Bool.and_eq_true]
    exact ⟨satT_of_opsSatT d h.1, satB_of_opsSatTB brs h.2⟩
  | .proj _ d, h => by
    simp only [opsSatT] at h
    simp only [satT]
    exact satT_of_opsSatT d h
  | .fix defs _, h => by
    simp only [opsSatT] at h
    simp only [satT]
    exact satD_of_opsSatTD defs h
  | .box, _ => rfl
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .prim _, _ => rfl

/-- `satH` of the head `f` of an application with `k + 1` arguments (a constant head only with
one argument: a binary operation applied to one argument is read by `satH` one level up). -/
theorem satH_of_opsSatT : ∀ (f : LBTerm) (k : Nat), opsSatT (k + 1) f = true →
    (k = 0 ∨ ∀ c, f ≠ .const c) → satH f = true
  | .app f a, k, h, _ => by
    rw [opsSatT_app] at h
    rw [Bool.and_eq_true] at h
    by_cases hc : ∃ c, f = .const c
    · obtain ⟨c, rfl⟩ := hc
      simp only [satH, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      refine ⟨?_, satT_of_opsSatT a h.2⟩
      have h1 := h.1
      simp only [opsSatT] at h1
      split at h1
      · rename_i op hop
        have := natOps_ar hop
        rw [show axAr c = op.ar by simp [axAr, hop]]
        simp at h1
        omega
      · rename_i hop
        exact Or.inl (Or.inl (by simp [hop]))
    · have hne : ∀ c, f ≠ .const c := fun c he => hc ⟨c, he⟩
      rw [satH_app_of_ne hne, Bool.and_eq_true]
      exact ⟨satH_of_opsSatT f (k + 1) h.1 (Or.inr hne), satT_of_opsSatT a h.2⟩
  | .const c, k, h, hk => by
    rcases hk with rfl | hk
    · simp only [opsSatT] at h
      simp only [satH, Bool.or_eq_true, beq_iff_eq]
      split at h
      · rename_i op hop
        have := natOps_ar hop
        rw [show axAr c = op.ar by simp [axAr, hop]]
        simp at h
        omega
      · rename_i hop
        exact Or.inl (by simp [hop])
    · exact absurd rfl (hk c)
  | .lambda na b, _, h, _ => by
    simp only [opsSatT, Bool.and_eq_true] at h
    simp only [satH, Bool.and_eq_true]
    exact ⟨h.1, satT_of_opsSatT b h.2⟩
  | .letIn _ b b', _, h, _ => by
    simp only [opsSatT, Bool.and_eq_true] at h
    simp only [satH, Bool.and_eq_true]
    exact ⟨satT_of_opsSatT b h.1, satT_of_opsSatT b' h.2⟩
  | .construct _ _ args, _, h, _ => by
    simp only [opsSatT] at h
    simp only [satH]
    exact satL_of_opsSatTL args h
  | .case _ d brs, _, h, _ => by
    simp only [opsSatT, Bool.and_eq_true] at h
    simp only [satH, Bool.and_eq_true]
    exact ⟨satT_of_opsSatT d h.1, satB_of_opsSatTB brs h.2⟩
  | .proj _ d, _, h, _ => by
    simp only [opsSatT] at h
    simp only [satH]
    exact satT_of_opsSatT d h
  | .fix defs _, _, h, _ => by
    simp only [opsSatT] at h
    simp only [satH]
    exact satD_of_opsSatTD defs h
  | .box, _, _, _ => rfl
  | .bvar _, _, _, _ => rfl
  | .fvar _, _, _, _ => rfl
  | .prim _, _, _, _ => rfl

theorem satL_of_opsSatTL : ∀ (ts : List LBTerm), opsSatTL ts = true → satL ts = true
  | List.nil, _ => rfl
  | t :: ts, h => by
    simp only [opsSatTL, Bool.and_eq_true] at h
    simp only [satL, Bool.and_eq_true]
    exact ⟨satT_of_opsSatT t h.1, satL_of_opsSatTL ts h.2⟩

theorem satB_of_opsSatTB : ∀ (bs : List (List BinderName × LBTerm)), opsSatTB bs = true →
    satB bs = true
  | List.nil, _ => rfl
  | (_, b) :: bs, h => by
    simp only [opsSatTB, Bool.and_eq_true] at h
    simp only [satB, Bool.and_eq_true]
    exact ⟨satT_of_opsSatT b h.1, satB_of_opsSatTB bs h.2⟩

theorem satD_of_opsSatTD : ∀ (ds : List (@FixDef LBTerm)), opsSatTD ds = true → satD ds = true
  | List.nil, _ => rfl
  | d :: ds, h => by
    simp only [opsSatTD, Bool.and_eq_true] at h
    simp only [satD, Bool.and_eq_true]
    exact ⟨satT_of_opsSatT d.body h.1, satD_of_opsSatTD ds h.2⟩
end

end EraseProof.Machine.Iface3
