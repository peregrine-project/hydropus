import Middle.Feat.PrimEq.BitGen
import EraseProof.MachineEnv.OpsMore
import EraseProof.MachineEnv.PowShr
import EraseProof.MachineEnv.AddBeq
import EraseProof.MachineEnv.BleOp
import EraseProof.MachineEnv.Ops

/-!
# The equations of the other operations on `Nat`, as leaves

The schemas of `Nat.add`, `beq`, `ble`, `sub`, `mul`, `shiftLeft`, `pow`, `shiftRight`, `div` and `mod`
(`EraseProof/MachineEnv/`) as one table of judgements `natLeaf H i`, `i < 57`, for the checker of `Chk.lean`.
`natOps_of_leaves`: `OpEqAt` at the ten operations from the leaves. The checks of `EraseProof/MachineEnv/`
state the same judgements, but over the 190 declarations of `nL` a kernel run of them takes minutes and up to 24 GB.

Counterpart: Metalean's `Add`, `Beq`, `Ble`, `Sub`, `Mul`, `ShiftLeft`, `Pow`, `ShiftRight`, `Div`, `Mod`.
-/

open Lean Erasure EraseProof AsmNat
open Metalean (Head ConstKind EnvWF Defeq Ctx Sigs Env Expr)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.DivGo

namespace Middle.Prim.Eq.PF

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- The constant without universe parameters that `B` binds `n` to. -/
def ch0 (B : Binds ζ) (n : Name) : Option (CH ζ) :=
  match B n with
  | some (.const (kind := k) (nl := 0) η) => some ⟨k, 0, η, ![]⟩
  | _ => none

theorem ch0_spec {n : Name} {c : CH ζ} (h : ch0 B n = some c) :
    ∃ (k : ConstKind) (η : Head ζ (.const k 0)), c = ⟨k, 0, η, ![]⟩ ∧ B n = some (.const η) := by
  unfold ch0 at h
  split at h
  · rename_i k η hb
    cases h
    exact ⟨k, η, rfl, hb⟩
  · cases h

/-- The atoms of the leaves: those of `Nat.div`, those of `Nat.modCore`, and the operations. -/
structure NH (ζ : Sigs) where
  D : Atoms ζ
  M : Atoms ζ
  add : CH ζ
  beq : CH ζ
  ble : CH ζ
  pred : CH ζ
  sub : CH ζ
  mul : CH ζ
  shl : CH ζ
  pow : CH ζ
  shr : CH ζ
  div : CH ζ
  mod : CH ζ

/-- The atoms at the bindings of `B`. -/
def nh (B : Binds ζ) : Option (NH ζ) :=
  match B ``Nat, B ``Bool with
  | some (.ind (ι := ι) ηN _), some (.ind (ι := ι₂) ηB _) =>
    match natSig? ι, boolSig? ι₂ with
    | some ⟨hN⟩, some ⟨hB⟩ =>
      match ch0 B ``Nat.add, ch0 B ``Nat.beq, ch0 B ``Nat.ble, ch0 B ``Nat.pred, ch0 B ``Nat.sub,
        ch0 B ``Nat.mul, ch0 B ``Nat.shiftLeft, ch0 B ``Nat.pow, ch0 B ``Nat.shiftRight, ch0 B ``Nat.div,
        ch0 B ``Nat.mod, ch0 B ``Nat.modCore, restOf B, ModGo.restOfM B with
      | some add, some beq, some ble, some pred, some sub, some mul, some shl, some pow, some shr,
          some div, some mod, some mc, some R, some Rm =>
        some { D := atomsG ηN hN ηB hB (R.consts div sub ble), M := atomsG ηN hN ηB hB (Rm.consts mc sub ble),
               add, beq, ble, pred, sub, mul, shl, pow, shr, div, mod }
      | _, _, _, _, _, _, _, _, _, _, _, _, _, _ => none
    | _, _ => none
  | _, _ => none

/-- `c a b` -/
def o2 (c : CH ζ) {n : Nat} (a b : Expr ζ 0 n) : Expr ζ 0 n := .app (.app c.e a) b
/-- `c a` -/
def o1 (c : CH ζ) {n : Nat} (a : Expr ζ 0 n) : Expr ζ 0 n := .app c.e a

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- The number of leaves. -/
def nNat : Nat := 57

/-- **The leaves of the ten operations.** -/
def natLeaf (H : NH ζ) (i : Nat) : JD ζ :=
  match i with
  -- `Nat.add`
  | 0 => .cv (Γ1 H.D) H.D.nat (o2 H.add (v 0) H.D.zero) (v 0)
  | 1 => .cv (Γ2 H.D) H.D.nat (o2 H.add (v 0) (H.D.succ (v 1))) (H.D.succ (o2 H.add (v 0) (v 1)))
  -- `Nat.beq`
  | 2 => .cv .nil H.D.bool (o2 H.beq H.D.zero H.D.zero) (H.D.lit true)
  | 3 => .cv (Γ1 H.D) H.D.bool (o2 H.beq H.D.zero (H.D.succ (v 0))) (H.D.lit false)
  | 4 => .cv (Γ1 H.D) H.D.bool (o2 H.beq (H.D.succ (v 0)) H.D.zero) (H.D.lit false)
  | 5 => .cv (Γ2 H.D) H.D.bool (o2 H.beq (H.D.succ (v 0)) (H.D.succ (v 1))) (o2 H.beq (v 0) (v 1))
  -- `Nat.ble`
  | 6 => .cv (Γ1 H.D) H.D.bool (o2 H.ble H.D.zero (v 0)) (H.D.lit true)
  | 7 => .cv (Γ1 H.D) H.D.bool (o2 H.ble (H.D.succ (v 0)) H.D.zero) (H.D.lit false)
  | 8 => .cv (Γ2 H.D) H.D.bool (o2 H.ble (H.D.succ (v 0)) (H.D.succ (v 1))) (o2 H.ble (v 0) (v 1))
  -- `Nat.pred`, `Nat.sub`
  | 9 => .cv .nil H.D.nat (o1 H.pred H.D.zero) H.D.zero
  | 10 => .cv (Γ1 H.D) H.D.nat (o1 H.pred (H.D.succ (v 0))) (v 0)
  | 11 => .ty (Γ1 H.D) (o1 H.pred (v 0)) H.D.nat
  | 12 => .cv (Γ1 H.D) H.D.nat (o2 H.sub (v 0) H.D.zero) (v 0)
  | 13 => .cv (Γ2 H.D) H.D.nat (o2 H.sub (v 0) (H.D.succ (v 1))) (o1 H.pred (o2 H.sub (v 0) (v 1)))
  -- `Nat.mul`
  | 14 => .cv (Γ1 H.D) H.D.nat (o2 H.mul (v 0) H.D.zero) H.D.zero
  | 15 => .cv (Γ2 H.D) H.D.nat (o2 H.mul (v 0) (H.D.succ (v 1))) (o2 H.add (o2 H.mul (v 0) (v 1)) (v 0))
  | 16 => .ty (Γ2 H.D) (o2 H.add (v 0) (v 1)) H.D.nat
  -- `Nat.shiftLeft`
  | 17 => .cv (Γ1 H.D) H.D.nat (o2 H.shl (v 0) H.D.zero) (v 0)
  | 18 => .cv (Γ2 H.D) H.D.nat (o2 H.shl (v 0) (H.D.succ (v 1)))
      (o2 H.shl (o2 H.mul (H.D.succ (H.D.succ H.D.zero)) (v 0)) (v 1))
  | 19 => .ty (Γ2 H.D) (o2 H.shl (v 0) (v 1)) H.D.nat
  -- `Nat.pow`
  | 20 => .cv (Γ1 H.D) H.D.nat (o2 H.pow (v 0) H.D.zero) (H.D.succ H.D.zero)
  | 21 => .cv (Γ2 H.D) H.D.nat (o2 H.pow (v 0) (H.D.succ (v 1))) (o2 H.mul (o2 H.pow (v 0) (v 1)) (v 0))
  | 22 => .ty (Γ2 H.D) (o2 H.mul (v 0) (v 1)) H.D.nat
  -- `Nat.shiftRight`
  | 23 => .cv (Γ1 H.D) H.D.nat (o2 H.shr (v 0) H.D.zero) (v 0)
  | 24 => .cv (Γ2 H.D) H.D.nat (o2 H.shr (v 0) (H.D.succ (v 1)))
      (o2 H.div (o2 H.shr (v 0) (v 1)) (H.D.succ (H.D.succ H.D.zero)))
  | 25 => .ty (Γ2 H.D) (o2 H.div (v 0) (v 1)) H.D.nat
  -- `Nat.div`
  | 26 => .cv (Γ5 H.D) H.D.nat (jUL H.D) (jUR H.D)
  | 27 => .ty (Γ7 H.D) (jCT H.D) H.D.nat
  | 28 => .cv (Γ6 H.D true) H.D.nat (jTL H.D) (jTR H.D)
  | 29 => .cv (Γ6 H.D false) H.D.nat (jFL H.D) H.D.zero
  | 30 => .ty (Γ5g H.D) (jGo H.D) H.D.nat
  | 31 => .ty (Γ6 H.D true) (jFl H.D) (jFlT H.D)
  | 32 => .ty (Γ2 H.D) (jLt H.D) Expr.prop
  | 33 => .ty (Γ3b H.D) (jRefl H.D) Expr.prop
  | 34 => .ty (Γ2 H.D) (jPr H.D) (jPrT H.D)
  | 35 => .cv (Γ1 H.D) H.D.nat (jD0 H.D) H.D.zero
  | 36 => .cv (ΓD H.D) H.D.nat (jD1L H.D) (jD1R H.D)
  | 37 => .ty (Γ1 H.D) (jPz H.D) (jPzT H.D)
  | 38 => .ty (Γ1 H.D) (jLs H.D) (jLsT H.D)
  -- `Nat.mod`
  | 39 => .cv (Γ5 H.M) H.M.nat (jUL H.M) (ModGo.mUR H.M)
  | 40 => .ty (Γ7 H.M) (ModGo.mCT H.M) H.M.nat
  | 41 => .cv (Γ6 H.M true) H.M.nat (ModGo.mTL H.M) (ModGo.mTR H.M)
  | 42 => .cv (Γ6 H.M false) H.M.nat (ModGo.mFL H.M) (v 3)
  | 43 => .ty (Γ5g H.M) (jGo H.M) H.M.nat
  | 44 => .ty (Γ6 H.M true) (jFl H.M) (jFlT H.M)
  | 45 => .ty (Γ2 H.M) (jLt H.M) Expr.prop
  | 46 => .ty (Γ3b H.M) (jRefl H.M) Expr.prop
  | 47 => .ty (Γ2 H.M) (jPr H.M) (jPrT H.M)
  | 48 => .cv (Γ1 H.M) H.M.nat (jD0 H.M) (v 0)
  | 49 => .cv (ΓD H.M) H.M.nat (jD1L H.M) (jD1R H.M)
  | 50 => .ty (Γ1 H.M) (jPz H.M) (jPzT H.M)
  | 51 => .ty (Γ1 H.M) (jLs H.M) (jLsT H.M)
  | 52 => .cv (Γ2 H.M) H.M.nat (ModGo.eUL H.M H.mod) (ModGo.eUR H.M)
  | 53 => .ty (ModGo.ΓM4 H.M) (ModGo.eCT H.M) H.M.nat
  | 54 => .cv (ModGo.ΓM3 H.M true) H.M.nat (ModGo.eTL H.M) (ModGo.eTR H.M)
  | 55 => .cv (ModGo.ΓM3 H.M false) H.M.nat (ModGo.eFL H.M) (H.M.succ (v 0))
  | 56 => .cv (Γ1 H.M) H.M.nat (ModGo.e0L H.M H.mod) H.M.zero
  | _ => .ty .nil H.D.nat (.sort (.succ .zero))

/-- The opaque constants of leaf `i`: the operations that the operation of the leaf is defined from. -/
def natLeafStops (i : Nat) : List Name :=
  if i < 12 then []
  else if i < 14 then [``Nat.pred]
  else if i < 17 then [``Nat.add]
  else if i < 20 then [``Nat.mul]
  else if i < 23 then []
  else if i < 26 then [``Nat.div]
  else if 35 ≤ i ∧ i ≤ 37 then [``Nat.sub, ``Nat.div.go]
  else if 48 ≤ i ∧ i ≤ 50 then [``Nat.sub, ``Nat.modCore.go]
  else if i < 52 then [``Nat.sub, ``Nat.ble]
  else [``Nat.sub, ``Nat.ble, ``Nat.modCore]

/-- The check of leaf `i` over an environment. -/
def natLeafB (T : Tab ζ) (B : Binds ζ) (k i : Nat) : Bool :=
  match nh B with
  | some H => (natLeaf H i).chk (rc T (stopOf B (natLeafStops i)) k)
  | none => false

/-- The equations of the ten operations. -/
structure NatOps (E : Env ζ) (B : Binds ζ) : Prop where
  add : OpEqAt E B ``Nat.add opAdd
  beq : OpEqAt E B ``Nat.beq opBeq
  ble : OpEqAt E B ``Nat.ble opBle
  sub : OpEqAt E B ``Nat.sub opSub
  mul : OpEqAt E B ``Nat.mul opMul
  shl : OpEqAt E B ``Nat.shiftLeft opShiftLeft
  pow : OpEqAt E B ``Nat.pow opPow
  div : OpEqAt E B ``Nat.div opDiv
  shr : OpEqAt E B ``Nat.shiftRight opShiftRight
  mod : OpEqAt E B ``Nat.mod opMod

/-- **The ten equations from the leaves.** -/
theorem natOps_of_leaves {H : NH ζ} (hH : nh B = some H) (h : ∀ i < nNat, (natLeaf H i).Holds E) :
    NatOps E B := by
  unfold nh at hH
  split at hH
  · rename_i ι ηN s ι₂ ηB s₂ hNb hBb
    split at hH
    · rename_i hN hB _ _
      subst hN hB
      have e : s = 0 := Fin.ext (Nat.lt_one_iff.mp s.isLt)
      have e₂ : s₂ = 0 := Fin.ext (Nat.lt_one_iff.mp s₂.isLt)
      subst e e₂
      split at hH
      · rename_i add beq ble pred sub mul shl pow shr div mod mc R Rm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        obtain ⟨k1, η1, rfl, b1⟩ := ch0_spec h1
        obtain ⟨k2, η2, rfl, b2⟩ := ch0_spec h2
        obtain ⟨k3, η3, rfl, b3⟩ := ch0_spec h3
        obtain ⟨k4, η4, rfl, b4⟩ := ch0_spec h4
        obtain ⟨k5, η5, rfl, b5⟩ := ch0_spec h5
        obtain ⟨k6, η6, rfl, b6⟩ := ch0_spec h6
        obtain ⟨k7, η7, rfl, b7⟩ := ch0_spec h7
        obtain ⟨k8, η8, rfl, b8⟩ := ch0_spec h8
        obtain ⟨k9, η9, rfl, b9⟩ := ch0_spec h9
        obtain ⟨k10, η10, rfl, b10⟩ := ch0_spec h10
        obtain ⟨k11, η11, rfl, b11⟩ := ch0_spec h11
        obtain ⟨k12, η12, rfl, b12⟩ := ch0_spec h12
        cases hH
        simp only [atomsG_eq] at h
        have oadd : OpEqAt E B ``Nat.add opAdd :=
          opEqAt_add b1 hNb ⟨(h 0 (by decide)).2, (h 1 (by decide)).2⟩
        have obeq : OpEqAt E B ``Nat.beq opBeq :=
          opEqAt_beq b2 hNb hBb ⟨(h 2 (by decide)).2, (h 3 (by decide)).2, (h 4 (by decide)).2,
            (h 5 (by decide)).2⟩
        have oble : OpEqAt E B ``Nat.ble opBle :=
          opEqAt_ble b3 hNb hBb ⟨(h 6 (by decide)).2, (h 7 (by decide)).2, (h 8 (by decide)).2⟩
        have osub : OpEqAt E B ``Nat.sub opSub :=
          opEqAt_nat b5 hNb rfl (fun _ _ => rfl) (natOpEq_sub (ηP := η4)
            ⟨⟨(h 9 (by decide)).2, (h 10 (by decide)).2, (h 11 (by decide)).2⟩, (h 12 (by decide)).2,
              (h 13 (by decide)).2⟩)
        have omul : OpEqAt E B ``Nat.mul opMul :=
          opEqAt_nat b6 hNb rfl (fun _ _ => rfl) (natOpEq_mul (ηAdd := η1)
            ⟨(h 14 (by decide)).2, (h 15 (by decide)).2, (h 16 (by decide)).2⟩
            (natOpEq_of_opEqAt oadd b1 hNb rfl (fun _ _ => rfl)))
        have oshl : OpEqAt E B ``Nat.shiftLeft opShiftLeft :=
          opEqAt_nat b7 hNb rfl (fun _ _ => rfl) (natOpEq_shl (ηMul := η6)
            ⟨(h 17 (by decide)).2, (h 18 (by decide)).2, (h 19 (by decide)).2⟩
            (natOpEq_of_opEqAt omul b6 hNb rfl (fun _ _ => rfl)))
        have opow : OpEqAt E B ``Nat.pow opPow :=
          opEqAt_nat b8 hNb rfl (fun _ _ => rfl) (natOpEq_pow (ηMul := η6)
            ⟨(h 20 (by decide)).2, (h 21 (by decide)).2, (h 22 (by decide)).2⟩
            (natOpEq_of_opEqAt omul b6 hNb rfl (fun _ _ => rfl)))
        have hsubN := natOpEq_of_opEqAt osub b5 hNb (f := fun a b => a - b) rfl (fun _ _ => rfl)
        have hbleN := boolOpEq_of_opEqAt oble b3 hNb hBb (f := Nat.ble) rfl (fun _ _ => rfl)
        have odiv : OpEqAt E B ``Nat.div opDiv := by
          have hs : DivSchemas (atomsM ηN ηB (R.consts ⟨k10, 0, η10, ![]⟩ ⟨k5, 0, η5, ![]⟩ ⟨k3, 0, η3, ![]⟩)) E :=
            ⟨(h 26 (by decide)).1, (h 27 (by decide)).1, (h 28 (by decide)).1, (h 29 (by decide)).1,
              (h 30 (by decide)).1, (h 36 (by decide)).1, (h 32 (by decide)).1, (h 33 (by decide)).1,
              (h 26 (by decide)).2, (h 27 (by decide)).2, (h 28 (by decide)).2, (h 29 (by decide)).2,
              (h 30 (by decide)).2, (h 31 (by decide)).2, (h 32 (by decide)).2, (h 33 (by decide)).2,
              (h 34 (by decide)).2, (h 35 (by decide)).2, (h 36 (by decide)).2, (h 37 (by decide)).2,
              (h 38 (by decide)).2⟩
          exact opEqAt_nat b10 hNb rfl (fun _ _ => rfl) (NatOpEq.ofClosed fun a b =>
            divEval hs (fun a b => hsubN .nil a b) (fun a b => hbleN .nil a b) a b)
        have oshr : OpEqAt E B ``Nat.shiftRight opShiftRight :=
          opEqAt_nat b9 hNb rfl (fun _ _ => rfl) (natOpEq_shr (ηDiv := η10)
            ⟨(h 23 (by decide)).2, (h 24 (by decide)).2, (h 25 (by decide)).2⟩
            (natOpEq_of_opEqAt odiv b10 hNb rfl (fun _ _ => rfl)))
        have omod : OpEqAt E B ``Nat.mod opMod := by
          have hs : ModGo.ModSchemas
              (atomsM ηN ηB (Rm.consts ⟨k12, 0, η12, ![]⟩ ⟨k5, 0, η5, ![]⟩ ⟨k3, 0, η3, ![]⟩))
              ⟨k11, 0, η11, ![]⟩ E :=
            ⟨(h 39 (by decide)).1, (h 40 (by decide)).1, (h 41 (by decide)).1, (h 42 (by decide)).1,
              (h 43 (by decide)).1, (h 49 (by decide)).1, (h 45 (by decide)).1, (h 46 (by decide)).1,
              (h 53 (by decide)).1, (h 54 (by decide)).1, (h 55 (by decide)).1,
              (h 39 (by decide)).2, (h 40 (by decide)).2, (h 41 (by decide)).2, (h 42 (by decide)).2,
              (h 43 (by decide)).2, (h 44 (by decide)).2, (h 45 (by decide)).2, (h 46 (by decide)).2,
              (h 47 (by decide)).2, (h 48 (by decide)).2, (h 49 (by decide)).2, (h 50 (by decide)).2,
              (h 51 (by decide)).2, (h 52 (by decide)).2, (h 53 (by decide)).2, (h 54 (by decide)).2,
              (h 55 (by decide)).2, (h 56 (by decide)).2⟩
          exact opEqAt_nat b11 hNb rfl (fun _ _ => rfl) (NatOpEq.ofClosed fun a b =>
            ModGo.modEval hs (fun a b => hsubN .nil a b) (fun a b => hbleN .nil a b) a b)
        exact ⟨oadd, obeq, oble, osub, omul, oshl, opow, odiv, oshr, omod⟩
      · cases hH
    · cases hH
  · cases hH

end Middle.Prim.Eq.PF
