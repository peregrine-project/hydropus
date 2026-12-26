import NaturalModel.EraseSim4.TypedOpenS

/-!
# Lifting commutes with the recursor encoding

`lbLift_comm`: lifts at separated positions commute. `lbLift_recApps`: lifting the nested β-form
`recApps`. `epLift_recEnc`: `EpLift` for `recEnc Ep₀ Fr`, from the closedness of
`Ep₀` and the commutation of its constructor encoding with lifting (the encoding
`mkApps (construct …) (□… ++ ws)` has it, `epLift_of_enc`).
-/

namespace NaturalModel.EraseSim4

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real NaturalModel.Asm

mutual
theorem lbLift_comm (n d : Nat) : ∀ (t : LBTerm) (j k : Nat), j ≤ k →
    lbLift n (k + d) (lbLift d j t) = lbLift d j (lbLift n k t)
  | .box, _, _, _ => rfl
  | .bvar i, j, k, h => by
    by_cases h1 : j ≤ i <;> by_cases h2 : k ≤ i
    · have h3 : k + d ≤ i + d := by omega
      have h4 : j ≤ i + n := by omega
      simp only [lbLift, h1, h2, h3, h4, ↓reduceIte]
      congr 1; omega
    · have h3 : ¬ k + d ≤ i + d := by omega
      simp only [lbLift, h1, h2, h3, ↓reduceIte]
    · omega
    · have h3 : ¬ k + d ≤ i := by omega
      simp only [lbLift, h1, h2, h3, ↓reduceIte]
  | .fvar _, _, _, _ => rfl
  | .lambda na b, j, k, h => by
    simp only [lbLift]
    rw [show k + d + 1 = k + 1 + d by omega, lbLift_comm n d b (j + 1) (k + 1) (by omega)]
  | .letIn na b b', j, k, h => by
    simp only [lbLift]
    rw [lbLift_comm n d b j k h, show k + d + 1 = k + 1 + d by omega,
      lbLift_comm n d b' (j + 1) (k + 1) (by omega)]
  | .app f a, j, k, h => by simp only [lbLift, lbLift_comm n d f j k h, lbLift_comm n d a j k h]
  | .const _, _, _, _ => rfl
  | .construct i c args, j, k, h => by simp only [lbLift, lbLiftL_comm n d args j k h]
  | .case ip c brs, j, k, h => by
    simp only [lbLift, lbLift_comm n d c j k h, lbLiftB_comm n d brs j k h]
  | .proj p c, j, k, h => by simp only [lbLift, lbLift_comm n d c j k h]
  | .fix defs i, j, k, h => by
    simp only [lbLift, TargetLift.length_lbLiftD]
    rw [show k + d + defs.length = k + defs.length + d by omega,
      lbLiftD_comm n d defs (j + defs.length) (k + defs.length) (by omega)]
  | .prim _, _, _, _ => rfl
theorem lbLiftL_comm (n d : Nat) : ∀ (as : List LBTerm) (j k : Nat), j ≤ k →
    lbLiftL n (k + d) (lbLiftL d j as) = lbLiftL d j (lbLiftL n k as)
  | [], _, _, _ => rfl
  | a :: as, j, k, h => by simp only [lbLiftL, lbLift_comm n d a j k h, lbLiftL_comm n d as j k h]
theorem lbLiftB_comm (n d : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (j k : Nat), j ≤ k →
    lbLiftB n (k + d) (lbLiftB d j bs) = lbLiftB d j (lbLiftB n k bs)
  | [], _, _, _ => rfl
  | (ns, b) :: bs, j, k, h => by
    simp only [lbLiftB]
    rw [show k + d + ns.length = k + ns.length + d by omega,
      lbLift_comm n d b (j + ns.length) (k + ns.length) (by omega), lbLiftB_comm n d bs j k h]
theorem lbLiftD_comm (n d : Nat) : ∀ (ds : List (@FixDef LBTerm)) (j k : Nat), j ≤ k →
    lbLiftD n (k + d) (lbLiftD d j ds) = lbLiftD d j (lbLiftD n k ds)
  | [], _, _, _ => rfl
  | ⟨nm, b, r⟩ :: ds, j, k, h => by
    simp only [lbLiftD, lbLift_comm n d b j k h, lbLiftD_comm n d ds j k h]
end

theorem lbLift_recApps (k : Nat) : ∀ (es : List LBTerm) (d : Nat) (b : LBTerm),
    lbLift 1 (k + d) (recApps d es b) = recApps d (es.map (lbLift 1 k)) (lbLift 1 (k + d + es.length) b)
  | [], d, b => by simp [recApps]
  | e :: es, d, b => by
    simp only [recApps, lbLift, List.map_cons, List.length_cons]
    rw [show k + d + 1 = k + (d + 1) by omega, lbLift_recApps k es (d + 1) b,
      show k + (d + 1) + es.length = k + d + (es.length + 1) by omega]
    have := lbLift_comm 1 d e 0 k (Nat.zero_le _)
    rw [this]

theorem closedn_recBody (N : Nat) (F : LBTerm) : closedn N (recBody N F) = true := by
  unfold recBody
  split
  · assumption
  · rfl

variable {ζ : Metalean.Sigs}

/-- **`EpLift` for the recursor encoding.** -/
theorem epLift_recEnc {Ep₀ : ErParams ζ}
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    (hc₀ : Ep₀.Closed)
    (hctor : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s c k : Nat)
      (ws : List LBTerm), lbLift 1 k (Ep₀.ctor η s c ws) = Ep₀.ctor η s c (ws.map (lbLift 1 k))) :
    EpLift (recEnc Ep₀ Fr) where
  cst := hc₀.cst
  ctor := hctor
  recr := by
    intro ι η s k ms m
    show lbLift 1 k (recApps 0 ms (.app (recBody ms.length (Fr η s)) (lbLift ms.length 0 m))) =
      recApps 0 (ms.map (lbLift 1 k))
        (.app (recBody (ms.map (lbLift 1 k)).length (Fr η s))
          (lbLift (ms.map (lbLift 1 k)).length 0 (lbLift 1 k m)))
    have h := lbLift_recApps k ms 0 (.app (recBody ms.length (Fr η s)) (lbLift ms.length 0 m))
    rw [Nat.add_zero] at h
    rw [h, List.length_map]
    simp only [lbLift]
    rw [TargetLift.lbLift_closedn 1 _ _ (TargetLift.closedn_mono _ _ _ (closedn_recBody _ _)
      (by omega)), lbLift_comm 1 ms.length m 0 k (Nat.zero_le _)]

/-- The field `ctorLift` of `ErasesSim4HypD` for the constructor encoding shape
`mkApps (construct …) (□… ++ ws)` (as in `epLift_of_enc`). -/
theorem ctorLift_of_enc {Ep₀ : ErParams ζ}
    (I : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → InductiveId)
    (P : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → Nat)
    (hctor : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s c : Nat) (ws : List LBTerm),
      Ep₀.ctor η s c ws = mkApps (.construct (I η s) c List.nil) (List.replicate (P η s) .box ++ ws)) :
    ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s c k : Nat) (ws : List LBTerm),
      lbLift 1 k (Ep₀.ctor η s c ws) = Ep₀.ctor η s c (ws.map (lbLift 1 k)) := by
  intro ι η s c k ws
  rw [hctor, hctor, lbLift_mkApps, List.map_append, List.map_replicate]
  rfl

end NaturalModel.EraseSim4
