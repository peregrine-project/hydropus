import LcnfProof.PassBN.Spec
import LcnfProof.PassB.Check

/-!
# A decision procedure for `W`, for pass B with `Nat` primitives

`wB lenv O v w` checks the relation `W lenv O v w` (`wB_sound`). With the origins that `passBOut`
records, it checks on a concrete program that the λpure value is related to the λ□env value,
closures included.

`tEq` is a Boolean equality on λ□ terms (`tEq_sound`), needed to compare the body of a closure
with the recorded origin of a global (Lean derives no `DecidableEq` for the nested `LBTerm`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

-- The `DecidableEq` instances of `LcnfProof.PassB.Check` (imported) are used.

/-! ## Equality of terms -/

mutual
def tEq : LBTerm → LBTerm → Bool
  | .box, .box => true
  | .bvar i, .bvar j => decide (i = j)
  | .fvar x, .fvar y => decide (x.name = y.name)
  | .lambda n b, .lambda n' b' => decide (n = n') && tEq b b'
  | .letIn n a b, .letIn n' a' b' => decide (n = n') && tEq a a' && tEq b b'
  | .app a b, .app a' b' => tEq a a' && tEq b b'
  | .const k, .const k' => decide (k = k')
  | .construct i c as, .construct i' c' as' => decide (i = i') && decide (c = c') && tEqL as as'
  | .case ip d bs, .case ip' d' bs' => decide (ip = ip') && tEq d d' && tEqB bs bs'
  | .proj p d, .proj p' d' => decide (p = p') && tEq d d'
  | .fix ds i, .fix ds' i' => tEqD ds ds' && decide (i = i')
  | .prim p, .prim p' => decide (p = p')
  | _, _ => false
def tEqL : List LBTerm → List LBTerm → Bool
  | [], [] => true
  | a :: as, b :: bs => tEq a b && tEqL as bs
  | _, _ => false
def tEqB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Bool
  | [], [] => true
  | (n, a) :: as, (n', b) :: bs => decide (n = n') && tEq a b && tEqB as bs
  | _, _ => false
def tEqD : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Bool
  | [], [] => true
  | ⟨n, a, r⟩ :: as, ⟨n', b, r'⟩ :: bs =>
    decide (n = n') && tEq a b && decide (r = r') && tEqD as bs
  | _, _ => false
end

mutual
theorem tEq_sound : ∀ (a b : LBTerm), tEq a b = true → a = b
  | .box, b, h => by cases b <;> simp_all [tEq]
  | .bvar i, b, h => by cases b <;> simp_all [tEq]
  | .fvar ⟨x⟩, b, h => by
    cases b with
    | fvar y => obtain ⟨y⟩ := y; simp only [tEq, decide_eq_true_eq] at h; rw [h]
    | _ => simp [tEq] at h
  | .lambda n x, b, h => by
    cases b <;> simp only [tEq, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, tEq_sound _ _ h2]
  | .letIn n x y, b, h => by
    cases b <;> simp only [tEq, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, tEq_sound _ _ h2, tEq_sound _ _ h3]
  | .app x y, b, h => by
    cases b <;> simp only [tEq, Bool.and_eq_true, reduceCtorEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [tEq_sound _ _ h1, tEq_sound _ _ h2]
  | .const k, b, h => by cases b <;> simp_all [tEq]
  | .construct i c as, b, h => by
    cases b <;> simp only [tEq, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, h2, tEqL_sound _ _ h3]
  | .case ip d bs, b, h => by
    cases b <;> simp only [tEq, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, tEq_sound _ _ h2, tEqB_sound _ _ h3]
  | .proj p d, b, h => by
    cases b <;> simp only [tEq, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, tEq_sound _ _ h2]
  | .fix ds i, b, h => by
    cases b <;> simp only [tEq, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [tEqD_sound _ _ h1, h2]
  | .prim p, b, h => by cases b <;> simp_all [tEq]
theorem tEqL_sound : ∀ (a b : List LBTerm), tEqL a b = true → a = b
  | [], b, h => by cases b <;> simp_all [tEqL]
  | x :: xs, b, h => by
    cases b with
    | nil => simp [tEqL] at h
    | cons y ys =>
      simp only [tEqL, Bool.and_eq_true] at h
      rw [tEq_sound _ _ h.1, tEqL_sound _ _ h.2]
theorem tEqB_sound : ∀ (a b : List (List BinderName × LBTerm)), tEqB a b = true → a = b
  | [], b, h => by cases b <;> simp_all [tEqB]
  | (n, x) :: xs, b, h => by
    cases b with
    | nil => simp [tEqB] at h
    | cons y ys =>
      obtain ⟨n', y⟩ := y
      simp only [tEqB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [h1, tEq_sound _ _ h2, tEqB_sound _ _ h3]
theorem tEqD_sound : ∀ (a b : List (@FixDef LBTerm)), tEqD a b = true → a = b
  | [], b, h => by cases b <;> simp_all [tEqD]
  | ⟨n, x, r⟩ :: xs, b, h => by
    cases b with
    | nil => simp [tEqD] at h
    | cons y ys =>
      obtain ⟨n', y, r'⟩ := y
      simp only [tEqD, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      rw [h1, tEq_sound _ _ h2, h3, tEqD_sound _ _ h4]
end

/-! ## The checker -/

/-- The checked shape of a `CtorInfo` (Lean has no `DecidableEq CtorInfo`). -/
def ctorInfoEq (i j : CtorInfo) : Bool :=
  i.name == j.name && i.cidx == j.cidx && i.size == j.size && i.usize == j.usize &&
    i.ssize == j.ssize

theorem ctorInfoEq_sound {i j : CtorInfo} (h : ctorInfoEq i j = true) : i = j := by
  obtain ⟨n, c, s, u, ss⟩ := i
  obtain ⟨n', c', s', u', ss'⟩ := j
  simp only [ctorInfoEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  subst h1 h2 h3 h4 h5
  rfl

mutual
/-- A decision procedure for `W` (sound: `wB_sound`). -/
def wB (lenv : GlobalDeclarations) (O : Name → Option Origin) : EVal → IVal → Bool
  | .box, .pap f [] => f == boxName
  | .con ind c vs, .ctor i ws [] =>
    match lookupCtor lenv ind c with
    | some (mib, _, cb) =>
      decide (vs.length = mib.npars + cb.nargs) && ctorInfoEq i (ctorInfo ind c vs.length) &&
        wBL lenv O vs ws
    | none => false
  | .con ind c vs, .pap f ws =>
    match lookupCtor lenv ind c with
    | some (mib, _, cb) =>
      decide (vs.length < mib.npars + cb.nargs) && f == ctorWrapName lenv ind c &&
        wBL lenv O vs ws
    | none => false
  | .clos ρ na b, .pap f us =>
    match O f with
    | some (.lam n b') =>
      let fvs := freeAbove ρ.length 1 b
      decide (decV (.clos ρ na b) = none) && decide (n = ρ.length) && tEq b' b && decide (fvs.length = us.length) &&
        wBEnv lenv O ρ 0 (fvs.zip us)
    | _ => false
  | .cfix ρ mfix idx, .pap f us =>
    match O f with
    | some (.fix n mfix' idx') =>
      let fvs := freeAboveD ρ.length mfix.length mfix
      decide (n = ρ.length) && tEqD mfix' mfix && decide (idx' = idx) &&
        decide (fvs.length = us.length) && wBEnv lenv O ρ 0 (fvs.zip us)
    | _ => false
  | v, .num n => decide (decV v = some n)
  | _, _ => false
/-- `wB` pointwise. -/
def wBL (lenv : GlobalDeclarations) (O : Name → Option Origin) : List EVal → List IVal → Bool
  | [], [] => true
  | v :: vs, w :: ws => wB lenv O v w && wBL lenv O vs ws
  | _, _ => false
/-- `wBEnv ρ k req`: for each pair `(i, w)` of `req`, `i - k` is an index of `ρ` whose value is
related to `w` (the indices of `req` are at least `k`). -/
def wBEnv (lenv : GlobalDeclarations) (O : Name → Option Origin) :
    List EVal → Nat → List (Nat × IVal) → Bool
  | [], _, req => req.isEmpty
  | v :: ρ, k, req =>
    (req.all fun (i, w) => decide (k ≤ i) && (i != k || wB lenv O v w)) &&
      wBEnv lenv O ρ (k + 1) (req.filter fun (i, _) => i != k)
end

/-! ## Soundness of the checker -/

theorem forall2_of_env {lenv : GlobalDeclarations} {O : Name → Option Origin} {ρ : List EVal} :
    ∀ (fvs : List Nat) (us : List IVal), fvs.length = us.length →
      (∀ i w, (i, w) ∈ fvs.zip us → ∃ v, ρ[i]? = some v ∧ W lenv O v w) →
      List.Forall₂ (W lenv O) (fvs.map (envAt ρ)) us
  | [], [], _, _ => .nil
  | i :: fvs, u :: us, hl, h => by
    obtain ⟨v, hv, hW⟩ := h i u (by simp)
    have he : envAt ρ i = v := by simp [envAt, List.getD_eq_getElem?_getD, hv]
    refine .cons (he ▸ hW) (forall2_of_env fvs us (by simpa using hl) fun j w hm => h j w ?_)
    simp [hm]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

mutual
theorem wB_sound (lenv : GlobalDeclarations) (O : Name → Option Origin) :
    ∀ (v : EVal) (w : IVal), wB lenv O v w = true → W lenv O v w
  | .box, w, h => by
    cases w with
    | pap f args =>
      cases args with
      | nil => simp only [wB, beq_iff_eq] at h; subst h; exact .box
      | cons _ _ => simp [wB] at h
    | num n => exact .num (by simpa [wB] using h)
    | _ => simp [wB] at h
  | .prim _, w, h => by
    cases w with
    | num n => exact .num (by simpa [wB] using h)
    | _ => simp [wB] at h
  | .con ind c vs, w, h => by
    cases w with
    | ctor i ws sc =>
      cases sc with
      | cons _ _ => simp [wB] at h
      | nil =>
        simp only [wB] at h
        split at h
        · rename_i mib oib cb hl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          rw [ctorInfoEq_sound h2]
          exact .con hl h1 (wBL_sound lenv O vs ws h3)
        · simp at h
    | pap f ws =>
      simp only [wB] at h
      split at h
      · rename_i mib oib cb hl
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        subst h2
        exact .conPart hl h1 (wBL_sound lenv O vs ws h3)
      · simp at h
    | num n => exact .num (by simpa [wB] using h)
    | _ => simp [wB] at h
  | .clos ρ na b, w, h => by
    cases w with
    | pap f us =>
      simp only [wB] at h
      split at h
      · rename_i n b' hO
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
        subst h1
        rw [tEq_sound _ _ h2] at hO
        refine .clos h0 hO (forall2_of_env _ _ h3 fun i w hm => ?_)
        obtain ⟨_, v, hv, hW⟩ := wBEnv_sound lenv O ρ 0 _ h4 i w hm
        exact ⟨v, by simpa using hv, hW⟩
      · simp at h
    | num n => exact .num (by simpa [wB] using h)
    | _ => simp [wB] at h
  | .cfix ρ mfix idx, w, h => by
    cases w with
    | pap f us =>
      simp only [wB] at h
      split at h
      · rename_i n mfix' idx' hO
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
        subst h1 h3
        rw [tEqD_sound _ _ h2] at hO
        refine .cfix hO (forall2_of_env _ _ h4 fun i w hm => ?_)
        obtain ⟨_, v, hv, hW⟩ := wBEnv_sound lenv O ρ 0 _ h5 i w hm
        exact ⟨v, by simpa using hv, hW⟩
      · simp at h
    | num n => exact .num (by simpa [wB] using h)
    | _ => simp [wB] at h
theorem wBL_sound (lenv : GlobalDeclarations) (O : Name → Option Origin) :
    ∀ (vs : List EVal) (ws : List IVal), wBL lenv O vs ws = true → List.Forall₂ (W lenv O) vs ws
  | [], [], _ => .nil
  | v :: vs, w :: ws, h => by
    simp only [wBL, Bool.and_eq_true] at h
    exact .cons (wB_sound lenv O v w h.1) (wBL_sound lenv O vs ws h.2)
  | [], _ :: _, h => by simp [wBL] at h
  | _ :: _, [], h => by simp [wBL] at h
theorem wBEnv_sound (lenv : GlobalDeclarations) (O : Name → Option Origin) :
    ∀ (ρ : List EVal) (k : Nat) (req : List (Nat × IVal)), wBEnv lenv O ρ k req = true →
      ∀ i w, (i, w) ∈ req → k ≤ i ∧ ∃ v, ρ[i - k]? = some v ∧ W lenv O v w
  | [], k, req, h => by
    simp only [wBEnv, List.isEmpty_iff] at h
    subst h
    intro i w hm
    simp at hm
  | v :: ρ, k, req, h => by
    simp only [wBEnv, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro i w hm
    have hi := h1 (i, w) hm
    simp only [decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hi
    obtain ⟨hk, hor⟩ := hi
    refine ⟨hk, ?_⟩
    by_cases hik : i = k
    · subst hik
      have hw : wB lenv O v w = true := by simpa using hor
      exact ⟨v, by simp, wB_sound lenv O v w hw⟩
    · have hm' : (i, w) ∈ req.filter (fun (p : Nat × IVal) => p.1 != k) :=
        List.mem_filter.mpr ⟨hm, by simpa using hik⟩
      obtain ⟨_, v', hv', hW⟩ := wBEnv_sound lenv O ρ (k + 1) _ h2 i w hm'
      refine ⟨v', ?_, hW⟩
      have he : i - k = (i - (k + 1)) + 1 := by omega
      rw [he]
      simpa using hv'
end

end LcnfProof.PassB.N
