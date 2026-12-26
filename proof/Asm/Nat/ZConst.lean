import Asm.Nat.ZR
import Asm.Nat.Laws

open Metalean.OldSet

/-!
# The constants of the `Nat` block at Metalean's syntax

In the ZF presentation `asmZR ρ RNat` (`ZR.lean`), `natZ` is the code of `Nat` (carrier the
numerals, `numeral n` realised by `enc n` only) and `nat2Z` the code of `Nat → Nat → Nat`.
`fun2Z F` is the set-level function of a binary operation `F`.

* `natConst2Z`: the axiom constant of an operation of `RNat`'s table realises `fun2Z F` at
  `nat2Z` (the value half of `AOpenK.const` for a `Nat` axiom).
* `natConst_RJR`: the realizability judgement `RJR` over `asmZR ρ RNat` for the Metalean constant
  `η` of such an operation, under the conditions that the atom valuation interprets `η`'s type by
  `nat2Z` and `η` by `fun2Z F`, and that the erasure parameters erase `η` to the axiom. This is the
  case `AOpenD.const` at `η`.
-/

namespace AsmNat

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem NaturalModel.Asm
open NaturalModel.SetModel.Real
open LcnfProof.Sim (Realizer)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- `numeral`, the von Neumann numerals of the set model. -/
noncomputable abbrev nm (n : Nat) : ZFSet.{u} := NaturalModel.SetModel.numeral.{u} n

/-- **The code of `Nat`** in `asmZR`: the numerals, `numeral n` realised by `enc n`. -/
noncomputable def natZ : ZFSet.{u} :=
  mkCode snat.{u}.1 fun z v => ∃ n, z = nm n ∧ v = enc n

theorem fst_natZ : fst natZ.{u} = snat.{u}.1 := fst_mkCode _ _

theorem nm_mem_snat (n : Nat) : nm.{u} n ∈ snat.{u}.1 :=
  mem_range_self (f := fun i : Nat => NaturalModel.SetModel.numeral.{u} i) n

theorem relZ_natZ {z : ZFSet.{u}} {v : LBTerm} :
    RelZ natZ z v ↔ ∃ n, z = nm n ∧ v = enc n := by
  rw [natZ, relZ_mkCode]
  constructor
  · exact fun h => h.2
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨nm_mem_snat n, n, rfl, rfl⟩

/-- The number of a numeral. -/
noncomputable def decZ (x : ZFSet.{u}) : Nat := Classical.epsilon fun n => nm.{u} n = x

theorem decZ_nm (n : Nat) : decZ (nm.{u} n) = n :=
  NaturalModel.SetModel.numeral_injective
    (Classical.epsilon_spec (p := fun m => nm.{u} m = nm n) ⟨n, rfl⟩)

/-- The set-level function of a binary operation on `ℕ`. -/
noncomputable def fun2Z (F : Nat → Nat → Nat) : ZFSet.{u} :=
  Aczel.lam snat.{u}.1 fun x => Aczel.lam snat.{u}.1 fun y => nm (F (decZ x) (decZ y))

theorem lam_mem_pi' {a : ZFSet.{u}} {fn op : ZFSet.{u} → ZFSet.{u}}
    (hb : ∀ x ∈ a, fn x ∈ op x) : Aczel.lam a fn ∈ Aczel.pi a op :=
  Aczel.lam_mem_pi fun x hx => hb x hx

variable (ρ : RParams) (R : Realizer)

/-- The code of `Nat → Nat` in `asmZR ρ R`. -/
noncomputable def nat1Z : ZFSet.{u} := zpiR ρ R natZ fun _ => natZ

/-- The code of `Nat → Nat → Nat` in `asmZR ρ R`. -/
noncomputable def nat2Z : ZFSet.{u} := zpiR ρ R natZ fun _ => nat1Z ρ R

variable {ρ R}

theorem compFR_of {T z : ZFSet.{u}} {t w : LBTerm} (ht : EvR ρ R t w) (hw : EvR ρ R w w)
    (hcl : closedn 0 w = true) (hr : RelZ T z w) : CompFR ρ R T z t := by
  refine ⟨⟨w, ht⟩, fun w' hw' => ?_⟩
  cases LBEvalD.deterministic hw' ht
  exact ⟨⟨hw, fun v hv => LBEvalD.deterministic hv hw⟩, hcl, hr⟩

/-- **A `Nat` axiom constant realises its set-level function** at `Nat → Nat → Nat` in
`asmZR ρ RNat`. -/
theorem natConst2Z {n : Lean.Name} {F : Nat → Nat → Nat}
    (hR : RNat (_root_.toKername n) = some (2, (op2 n fun x y => .nat (F x y)).g))
    (hl : IsAx ρ.lenv n) :
    RelZ (nat2Z.{u} ρ RNat) (fun2Z F) (natPrim n) ∧ FinalR ρ RNat (natPrim n) ∧
      closedn 0 (natPrim n) = true := by
  have hc : EvR ρ RNat (natPrim n) (mkApps (LBTerm.const (_root_.toKername n)) List.nil) :=
    .axConst hl hR (by omega)
  have hfin : FinalR ρ RNat (natPrim n) := ⟨hc, fun w hw => LBEvalD.deterministic hw hc⟩
  refine ⟨?_, hfin, rfl⟩
  rw [nat2Z, zpiR, relZ_mkCode]
  have hinner : ∀ x ∈ snat.{u}.1,
      Aczel.lam snat.{u}.1 (fun y => nm (F (decZ x) (decZ y))) ∈ fst (nat1Z ρ RNat) := by
    intro x _
    rw [nat1Z, zpiR, fst_mkCode, fst_natZ]
    exact lam_mem_pi' fun y _ => nm_mem_snat _
  refine ⟨?_, hfin, rfl, fun x hx vx _ _ hvx => ?_⟩
  · rw [fst_natZ]
    exact lam_mem_pi' hinner
  obtain ⟨a, rfl, rfl⟩ := relZ_natZ.mp hvx
  rw [fun2Z, Aczel.app_lam (nm_mem_snat a), decZ_nm]
  have hp : EvR ρ RNat (.app (natPrim n) (enc a))
      (mkApps (LBTerm.const (_root_.toKername n)) ([enc a])) :=
    .axPartial (vs := List.nil) hc hl hR (by simp) (enc_evalD _)
  refine compFR_of hp hp (by simp [mkApps, closedn, enc_closed0]) ?_
  rw [nat1Z, zpiR, relZ_mkCode]
  refine ⟨?_, ⟨hp, fun w hw => LBEvalD.deterministic hw hp⟩,
    by simp [mkApps, closedn, enc_closed0], fun y hy vy _ _ hvy => ?_⟩
  · have := hinner (nm a) (nm_mem_snat a)
    rw [decZ_nm, nat1Z, zpiR, fst_mkCode] at this
    exact this
  obtain ⟨b, rfl, rfl⟩ := relZ_natZ.mp hvy
  rw [Aczel.app_lam (nm_mem_snat b), decZ_nm]
  have hf : EvR ρ RNat (.app (mkApps (LBTerm.const (_root_.toKername n)) ([enc a])) (enc b))
      (enc (F a b)) :=
    .axFull (vs := [enc a]) hp hl hR rfl (enc_evalD _)
      (natOp_g_enc (op2 n fun x y => .nat (F x y)) ([a, b]) rfl)
  exact compFR_of hf (enc_evalD _) (enc_closed0 _) (relZ_natZ.mpr ⟨_, rfl, rfl⟩)

/-- **`AOpenD.const` at a `Nat` axiom**: the realizability judgement of `asmZR ρ RNat` for the
Metalean constant `η` of a binary operation of `RNat`'s table, when the atom valuation interprets
its type by `nat2Z` and the constant by `fun2Z F`, and the erasure parameters erase it to the
axiom. -/
theorem natConst_RJR {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {kind : ConstKind}
    {nl : Nat} {η : Head ζ (.const kind nl)} {ls : Fin nl → Level 0} {m : Nat}
    {Γ : Ctx ζ 0 0 m} {T : Expr ζ 0 m} {n : Lean.Name} {F : Nat → Nat → Nat}
    (hR : RNat (_root_.toKername n) = some (2, (op2 n fun x y => .nat (F x y)).g))
    (hl : IsAx ρ.lenv n)
    (hty : ∀ γ, adenR ρ RNat ε γ T = nat2Z ρ RNat)
    (hval : ε (.const η ls) = fun2Z F) (hcst : Ep.cst η = natPrim n) :
    RJR ρ RNat ε Ep Γ (.const η ls) T := by
  intro γ _ σ _
  have her : er Ep (.const η ls : Expr ζ 0 m) = natPrim n := hcst
  have hden : adenR ρ RNat ε γ (.const η ls) = fun2Z F := hval
  rw [hty γ, hden, her, substl_closed σ _ rfl]
  obtain ⟨h1, h2, h3⟩ := natConst2Z (ρ := ρ) hR hl
  exact ⟨⟨_, h2.1⟩, fun w hw => (h2.2 w hw) ▸ ⟨h2, h3, h1⟩⟩

/-! ## Constructors -/

/-- **`ACtor.value` at `Nat.zero`**: the encoding `primN 0` realises `numeral 0` at `natZ`. -/
theorem natZero_Z : CompFR ρ RNat natZ.{u} (nm 0) (natCtorEnc 0 List.nil) := by
  have h0 : natCtorEnc 0 List.nil = enc 0 := (enc_small (by decide)).symm
  rw [h0]
  exact compFR_of (enc_evalD 0) (enc_evalD 0) (enc_closed0 0) (relZ_natZ.mpr ⟨0, rfl, rfl⟩)

/-- **`ACtor.value` at `Nat.succ`**: for a closed final realiser `w` of `x` at `natZ`, the
encoding `Nat.add w 1` realises `numeral (decZ x + 1)`, the successor of `x`. -/
theorem natSucc_Z (hadd : IsAx ρ.lenv ``Nat.add) {x : ZFSet.{u}} {w : LBTerm}
    (hw : RelZ natZ x w) :
    CompFR ρ RNat natZ.{u} (nm (decZ x + 1)) (natCtorEnc 1 ([w])) := by
  obtain ⟨k, rfl, rfl⟩ := relZ_natZ.mp hw
  rw [decZ_nm]
  have h1 : primN 1 = enc 1 := (enc_small (by decide)).symm
  have hev : EvR ρ RNat (natCtorEnc 1 ([enc k])) (enc (k + 1)) := by
    simp only [natCtorEnc, h1]
    exact LBEvalD.ax2 hadd RNat_add (enc_evalD k) (enc_evalD 1) (opAdd_enc k 1)
  exact compFR_of hev (enc_evalD _) (enc_closed0 _) (relZ_natZ.mpr ⟨_, rfl, rfl⟩)

/-! ## The recursor -/

/-- `Nat.rec` on the set level: `recSet z s 0 = z`, `recSet z s (k + 1) = s k (recSet z s k)`,
with `s` a set-level function of two arguments. -/
noncomputable def recSet (z s : ZFSet.{u}) : Nat → ZFSet.{u}
  | 0 => z
  | k + 1 => Aczel.app (Aczel.app s (nm k)) (recSet z s k)

/-- **`ARecr.value` for `Nat`** in `asmZR ρ RNat`: for a motive `Mo` (a family of codes), a
closed final realiser `zv` of `z` at `Mo 0` and a closed final realiser `sv` of `s` at
`Π (x : Nat), Mo x → Mo (x + 1)`, the recursor's term `recT □ zv sv (enc k)` realises
`recSet z s k` at `Mo k`. -/
theorem recT_Z (H : NatEnv ρ) {ℓ : Nat} {Mo : ZFSet.{u} → ZFSet.{u}}
    (hMo : ∀ k, Mo (nm k) ∈ V.{u} ℓ) {z s : ZFSet.{u}} {zv sv : LBTerm}
    (hzv : FinalR ρ RNat zv) (hzc : closedn 0 zv = true) (hz : RelZ (Mo (nm 0)) z zv)
    (hsv : FinalR ρ RNat sv) (hsc : closedn 0 sv = true)
    (hs : RelZ (zpiR ρ RNat natZ fun x => zpiR ρ RNat (Mo x) fun _ => Mo (nm (decZ x + 1))) s sv)
    (k : Nat) :
    CompFR ρ RNat (Mo (nm k)) (recSet z s k) (mkApps recT ([.box, zv, sv, enc k])) := by
  suffices ∀ k, ∃ w, EvR ρ RNat (mkApps recT ([.box, zv, sv, enc k])) w ∧ EvR ρ RNat w w ∧
      closedn 0 w = true ∧ RelZ (Mo (nm k)) (recSet z s k) w by
    obtain ⟨w, h1, h2, h3, h4⟩ := this k
    exact compFR_of h1 h2 h3 h4
  unfold zpiR at hs
  rw [relZ_mkCode] at hs
  obtain ⟨_, _, _, hsapp⟩ := hs
  intro k
  induction k with
  | zero =>
    refine ⟨zv, recT_step H hzv.1 hsv.1 hzc hsc 0 ?_, hzv.1, hzc, hz⟩
    exact H.case_bool (b := true) (H.ev_beq0 0 (enc_evalD 0)) rfl hzv.1
  | succ m ih =>
    obtain ⟨wm, hm, hwm, hcm, hrm⟩ := ih
    have hfm : FinalR ρ RNat wm := ⟨hwm, fun v hv => LBEvalD.deterministic hv hwm⟩
    have C1 := hsapp (nm m) (by rw [fst_natZ]; exact nm_mem_snat m) (enc m)
      ⟨enc_evalD m, fun v hv => enc_evalD_inv hv⟩ (enc_closed0 m) (relZ_natZ.mpr ⟨m, rfl, rfl⟩)
    obtain ⟨⟨w1, hw1⟩, hall1⟩ := C1
    obtain ⟨hf1, hc1, hr1⟩ := hall1 w1 hw1
    beta_reduce at hr1
    rw [relZ_mkCode] at hr1
    obtain ⟨_, _, _, h2app⟩ := hr1
    have C2 := h2app (recSet z s m) (mem_of_relZ (hMo m) hrm) wm hfm hcm hrm
    obtain ⟨⟨w, hw⟩, hall2⟩ := C2
    obtain ⟨hfw, hcw, hrw⟩ := hall2 w hw
    rw [decZ_nm] at hrw
    refine ⟨w, recT_step H hzv.1 hsv.1 hzc hsc (m + 1) ?_, hfw.1, hcw, hrw⟩
    refine H.case_bool (b := false) (H.ev_beq0 (m + 1) (enc_evalD _)) rfl ?_
    have hsub := H.ev_sub1 (m + 1) (enc_evalD _)
    rw [Nat.add_sub_cancel] at hsub
    refine .zeta hsub ?_
    have : csubst (enc m) 0 (.app (.app sv (.bvar 0)) (mkApps recT ([.box, zv, sv, .bvar 0]))) =
        .app (.app sv (enc m)) (mkApps recT ([.box, zv, sv, enc m])) := by
      simp [csubst, mkApps, csubst_of_closed hzc, csubst_of_closed hsc,
        csubst_of_closed recT_closed]
    rw [this]
    exact LBEvalD.app_vals hw1 hm hf1.1 hwm hw

end AsmNat
