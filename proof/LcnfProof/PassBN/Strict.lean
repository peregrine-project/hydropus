import LcnfProof.PassBN.Semantics
import Asm.Nat.Fuel

/-!
# A strict realizer of the `Nat` axioms

`AsmNat.RNat` decodes its arguments with `dec`, which reads every `λ _. bvar 0 d₁ … dₖ` as a number
(any binder, `k ≥ 0`: the identity `λ x. x` is `0`). `PassB.N.EvalEnv` decodes with `decV`, which
reads a closure only when it is a limb spine (`encLit?`: binder `limbs`, `k ≥ 1`), so that a
function is never a number. `RNatS` is `RNat` with the decoding `decS` of `encLit?`:
`LBEvalD RNatS ⊆ LBEvalD RNat` (`LBEvalD.ofStrict`), with the same results where both apply
(`LBEvalD` is deterministic), and `RNatS` agrees with `RNat` on the encodings (`decS_enc`).
-/

open Lean EraseProof LcnfProof.Sim AsmNat

namespace LcnfProof.PassB.N

/-- The strict decoding: a `primInt`, or a limb spine (`encLit?`). -/
def decS : LBTerm → Option Nat
  | .prim ⟨.primInt, b⟩ => some b.toNat
  | .lambda na b => encLit? (.lambda na b)
  | _ => none

/-- The realizer function of an operation with the strict decoding. -/
def gS (op : NatOp) (vs : List LBTerm) : Option LBTerm :=
  if vs.length = op.ar then (vs.mapM decS).map fun xs => (op.f xs).toLB else none

/-- **The strict realizer.** -/
def RNatS : Realizer := fun c =>
  (natOps.find? fun op => toKername op.name == c).map fun op => (op.ar, gS op)

theorem decS_dec {t : LBTerm} {x : Nat} (h : decS t = some x) : dec t = some x := by
  cases t with
  | prim p =>
    obtain ⟨tg, b⟩ := p
    cases tg
    simpa [decS, dec] using h
  | lambda na b =>
    simp only [decS] at h
    cases na with
    | anon => simp [encLit?] at h
    | named s =>
      simp only [encLit?] at h
      split at h
      · split at h
        · rename_i d ds hs
          cases h
          simp [dec, hs]
        · cases h
      · cases h
  | _ => simp [decS] at h

theorem mapM_decS_dec : ∀ {vs : List LBTerm} {xs : List Nat},
    vs.mapM decS = some xs → vs.mapM dec = some xs
  | [], xs, h => h
  | v :: vs, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨x, hx, xs', hxs, rfl⟩ := h
    exact ⟨x, decS_dec hx, xs', mapM_decS_dec hxs, rfl⟩

theorem gS_g {op : NatOp} {vs : List LBTerm} {r : LBTerm} (h : gS op vs = some r) :
    op.g vs = some r := by
  unfold gS at h
  unfold NatOp.g
  split at h
  · rename_i hl
    simp only [hl, ↓reduceIte]
    simp only [Option.map_eq_some_iff] at h ⊢
    obtain ⟨xs, hxs, rfl⟩ := h
    exact ⟨xs, mapM_decS_dec hxs, rfl⟩
  · cases h

theorem RNatS_RNat {c : Kername} {ar : Nat} {g' : List LBTerm → Option LBTerm}
    (h : RNatS c = some (ar, g')) :
    ∃ g, RNat c = some (ar, g) ∧ ∀ vs r, g' vs = some r → g vs = some r := by
  unfold RNatS at h
  unfold RNat
  cases hf : natOps.find? (fun op => toKername op.name == c) with
  | none => rw [hf] at h; cases h
  | some op =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨op.g, rfl, fun _ _ => gS_g⟩

theorem isRAxApp_S {lenv : GlobalDeclarations} {t : LBTerm} :
    AsmNat.isRAxApp RNatS lenv t = AsmNat.isRAxApp RNat lenv t := by
  unfold AsmNat.isRAxApp
  split
  · rename_i c _
    congr 1
    simp only [RNatS, RNat, Option.isSome_map]
  · rfl

/-- **`LBEvalD RNatS` is included in `LBEvalD RNat`.** -/
theorem LBEvalD.ofStrict {fl : WcbvFlags} {lenv : GlobalDeclarations} {t v : LBTerm}
    (h : LBEvalD RNatS fl lenv t v) : LBEvalD RNat fl lenv t v := by
  induction h with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
  | zeta _ _ ih1 ih2 => exact .zeta ih1 ih2
  | iota a _ c d e f _ ih1 ih2 => exact .iota a ih1 c d e f ih2
  | iotaSing a _ c d _ ih1 ih2 => exact .iotaSing a ih1 c d ih2
  | fix a _ _ d _ ih1 ih2 ih3 => exact .fix a ih1 ih2 d ih3
  | fixValue a _ _ d e ih1 ih2 => exact .fixValue a ih1 ih2 d e
  | fix' a _ c _ _ ih1 ih2 ih3 => exact .fix' a ih1 c ih2 ih3
  | delta a b _ ih => exact .delta a b ih
  | proj a _ c d e _ ih1 ih2 => exact .proj a ih1 c d e ih2
  | projProp a _ c ih => exact .projProp a ih c
  | construct a b _ d _ ih1 ih2 => exact .construct a b ih1 d ih2
  | appCong _ b _ ih1 ih2 =>
    refine .appCong ih1 ?_ ih2
    rw [← isRAxApp_S]; exact b
  | prim => exact .prim
  | atom a => exact .atom a
  | axConst a b c =>
    obtain ⟨g, hg, -⟩ := RNatS_RNat b
    exact .axConst a hg c
  | axPartial _ b c d _ ih1 ih2 =>
    obtain ⟨g, hg, -⟩ := RNatS_RNat c
    exact .axPartial ih1 b hg d ih2
  | axFull _ b c d _ f ih1 ih2 =>
    obtain ⟨g, hg, hgg⟩ := RNatS_RNat c
    exact .axFull ih1 b hg d ih2 (hgg _ _ f)

/-- On encodings the strict realizer is the realizer. -/
theorem decS_enc (n : Nat) : decS (enc n) = some n := by
  unfold enc
  split
  · rename_i h
    have : n < 2 ^ 63 := by have := smallMax_eq; omega
    simp only [primN, decS, BitVec.toNat_ofNat]
    exact congrArg some (Nat.mod_eq_of_lt this)
  · rename_i h
    have hne : limbs n ≠ [] := by
      rw [limbs_eq_digits]; exact Nat.digits_ne_nil_iff_ne_zero.mpr (by have := smallMax_eq; omega)
    have hs : spine (mkApps (.bvar 0) ((limbs n).map primN)) = some (limbs n) := by
      rw [spine_mkApps _ _ (fun d hd => limbs_lt hd)]
      simp [spine]
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
    simp only [limbVal, decS, limbBinder, encLit?, ↓reduceIte]
    rw [hs, hds]
    simp only
    rw [← hds, toNat_limbs]

end LcnfProof.PassB.N
