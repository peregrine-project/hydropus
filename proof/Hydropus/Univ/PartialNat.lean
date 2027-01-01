import Hydropus.Univ.PartialHead
import Hydropus.Univ.PartialBody
import NaturalModel.Er.Gen.MachAll

/-!
# Numbers and the operations on them, over the judgements in the bound

* `vnum_inj`: different numerals have different values in the models with finitely many universes.
* `nat_canonJ`: a realizer of an element of `Nat` is a numeral.
* `AddJ`, `MulJ`, `MinusJ`, `CmpJ`: **the equations of `Nat.add`, `Nat.mul`, `Nat.sub`, and of `Nat.beq` and `Nat.ble`, with variables, in the bound**.
  They are one check for each environment.
* `AddJ.value` and so on: then the operation has its value at all numerals `i`, `j`, by induction in the model.
* `comp_opJ`: a function on numbers whose values at numerals are those of an operation is realised by the constant of this operation.
* **`OpJ.comp`: an operation with its judgements is realised by its constant.**
-/

set_option autoImplicit false
set_option Elab.async false

universe u v w

open Metalean

partial_transport NaturalModel.E4.Gen.den_mN NaturalModel.Struct3.SK.NT.Num

partial_source NaturalModel.Tower.CompareNat skip WC decode_NC treeVal_num ctx_append_zero with
  "open NaturalModel.Struct3 (snd decode_of_typ ν0 AsmStruct RealizerAlg asmTower asmTowerStruct)\n" =>
    "open _root_.NaturalModel.Struct3 (ν0 RealizerAlg)\nopen NaturalModel.Struct3 (AsmStruct)\nopen Pm.NaturalModel.Struct3 Pm.NaturalModel.Struct3.AsmTower\n"
  "  block_level_of_pre BlockOK" => "  BlockOK" "NaturalModel.Struct3.SK.block_level_of_pre" => "_root_.NaturalModel.Struct3.SK.block_level_of_pre"
  "(Num natLitM_zero natLitM_succ natLit_typed)" => "(Num)\nopen _root_.NaturalModel.Struct3.SK.NT (natLitM_zero natLitM_succ)"
  "open NaturalModel.Struct3.NatK (caseFnType_zeroG caseFnType_succG motiveType_G)\n" => ""
  "envWF_of_snoc hE₀" => "_root_.Metalean.StructSemantics.envWF_of_snoc hE₀"
  "inductiveWF_of_snoc hE₀" => "_root_.Metalean.StructSemantics.inductiveWF_of_snoc hE₀"
  "(hm : StrictMono κ)" => "(hm : Monotone κ)"
  "(HS : HeadSound E (asmTower κ hm hi hΛ P) H ν0)" => "(hne : ∀ k, vnum H η k ≠ none)"
  "include hlev hsA hHc hE HS hn in" => "include hlev hsA hHc hne in" "include hE HS hn in" => "include hne hn in"
  "  have hne : ∀ k, vnum H η k ≠ none := fun k h0 => by" => "  have _ : ∀ k, vnum H η k ≠ none := fun k h0 => hne k h0 /-"
  "    simp at hy\n  intro k" => "-/\n  intro k"
  "E H η)\n    {k k' : ℕ}" => "E H η Fin.elim0)\n    {k k' : ℕ}"
  "(HS₀ us) (hlev us) pv x\n  have hHc : ∀ s c us pv fv rv, H.ctor (Head.here.map pre.sigs) s c us pv fv rv =\n      NaturalModel.Struct3.SK.Block.ctorVal E₀ (asmTower κ hm hi hΛ P) H₀ I₀ us pv\n        (asmSmallKK hm hi hΛ P W) s" =>
    "(Subsingleton.elim Fin.elim0 us ▸ HS₀) (hlev us) pv x\n  have hHc : ∀ s c us pv fv rv, H.ctor (Head.here.map pre.sigs) s c us pv fv rv =\n      NaturalModel.Struct3.SK.Block.ctorVal E₀ (asmTower κ hm hi hΛ P) H₀ I₀ us pv\n        (asmSmallKK hm hi hΛ P W) s"
  "hHc hE HS hn k" => "hHc hne k"
  "variable {V : ℕ → Λ → Prop}\n" => "end tower\nend NaturalModel.Tower.Cmp\n#exit\n"

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.E4 Pm.NaturalModel.Struct3.SK Pm.NaturalModel.Tower.Cmp
open _root_.NaturalModel.Struct3 (Val ν0 kleene CompR compR_val compR_mono compR_fwd)
open _root_.NaturalModel.SetModel.Real (RParams Ev)
open _root_.NaturalModel.E4 (zpat Names)
open _root_.NaturalModel.E4.Gen (NatNames numG AllowG ctorTerm DeclaredBlock)
open _root_.NaturalModel.E4.Gen.Mach (cN cNN cN_get cNN_get mN_eq mS_eq mZ_eq OpValU numP resU)
open _root_.NaturalModel.Tower.Cmp (natArr natArr_subst)
open _root_.NaturalModel.Struct3.SK.NT (natLitM_zero natLitM_succ)
open EraseProof (natLitM mkApps)
open EraseProof.Test.NVL (nSig nBlock mN mZ mS mN_typed)

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive nSig)}

/-- The type of the functions from `k` numbers to the closed type `T`. -/
def arrT (η : Head ζ (.inductive nSig)) (T : (n : ℕ) → Expr ζ 0 n) : ℕ → (n : ℕ) → Expr ζ 0 n
  | 0, n => T n
  | k + 1, n => .forallE (mN η) (arrT η T k (n + 1))

/-- `T` is a closed type in the universe 1, by judgements of `J`. -/
structure ClTy (J : Judg ζ) (T : (n : ℕ) → Expr ζ 0 n) : Prop where
  subst : ∀ {n n' : ℕ} (σ : Subst ζ 0 n n'), (T n).subst σ = T n'
  ty : ∃ l : Level 0, l.eval ν0 = 1 ∧ ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n}, J Γ (T n) (T n) (.sort l)

/-! ## The judgements of the numerals -/

section dg
variable {G : ℕ → Prop} {W : Insts ζ} (hn : (E.get η).block = nBlock) (h1 : G 1) (hW : ∀ us, W.ind η us)
include hn h1 hW

theorem dg_ind {n : ℕ} {Γ : Ctx ζ 0 0 n} (ls : Fin 0 → Level 0) (ps is : Fin 0 → Expr ζ 0 n) :
    DG E G W ν0 Γ (.ind η 0 ls ps is) (.ind η 0 ls ps is) (.sort (.succ .zero)) := by
  have h := DefeqP.indDF (E := E) (P := TopOK G W ν0) (Γ := Γ) (η := η) (s := 0) (ls := ls) (ps₁ := ps) (ps₂ := ps) (is₁ := is) (is₂ := is)
    (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) ⟨hW _, hW _, by rw [hn]; exact h1⟩
  rw [hn] at h; simpa using h

theorem dg_mN {n : ℕ} {Γ : Ctx ζ 0 0 n} : DG E G W ν0 Γ (mN η) (mN η) (.sort (.succ .zero)) := dg_ind hn h1 hW _ _ _

/-- **The numerals have their type in the bound.** -/
theorem dg_lit {n : ℕ} {Γ : Ctx ζ 0 0 n} : ∀ k, DG E G W ν0 Γ (natLitM η k) (natLitM η k) (mN η)
  | 0 => by
    have h := DefeqP.ctorDF (E := E) (P := TopOK G W ν0) (Γ := Γ) (η := η) (s := 0) (c := 0) (ls := Fin.elim0) (ps₁ := Fin.elim0)
      (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0) (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
      (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := fun f => Fin.elim0 f) (fun p => Fin.elim0 p) (fun f => Fin.elim0 f)
      (fun f => Fin.elim0 f) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f)
      (by have := dg_ind (Γ := Γ) hn h1 hW Fin.elim0 Fin.elim0 (((E.get η).block.ctors 0 0).targetIndex Fin.elim0 Fin.elim0 Fin.elim0)
          rw [hn] at this ⊢; simpa using this) ⟨hW _, hW _, hW _⟩
    rw [natLitM_zero]
    convert h using 2 <;> first | rfl | (simp only [mN]; congr 1; funext i; exact i.elim0)
  | k + 1 => by
    have h := DefeqP.ctorDF (E := E) (P := TopOK G W ν0) (Γ := Γ) (η := η) (s := 0) (c := 1) (ls := Fin.elim0) (ps₁ := Fin.elim0)
      (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0) (recFds₁ := ![natLitM η k]) (recFds₂ := ![natLitM η k])
      (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := ![.succ .zero]) (fun p => Fin.elim0 p) (fun f => Fin.elim0 f)
      (fun f => by
        rw [hn]; fin_cases f
        convert dg_lit k using 1 <;> try rfl
        show Expr.ind η 0 _ _ _ = mN η
        simp only [mN]; congr 1; funext i; exact i.elim0) (fun f => Fin.elim0 f)
      (fun f => by
        rw [hn]; fin_cases f
        convert dg_ind (Γ := Γ) hn h1 hW Fin.elim0 Fin.elim0 Fin.elim0 using 2 <;>
          first | rfl | (show Expr.ind η 0 _ _ _ = _; congr 1; funext i; exact i.elim0))
      (by have := dg_ind (Γ := Γ) hn h1 hW Fin.elim0 Fin.elim0 (((E.get η).block.ctors 0 1).targetIndex Fin.elim0 Fin.elim0 Fin.elim0)
          rw [hn] at this ⊢; simpa using this) ⟨hW _, hW _, hW _⟩
    rw [natLitM_succ]
    convert h using 2 <;> first | rfl | (simp only [mN]; congr 1; funext i; exact i.elim0)

theorem clTy_mN : ClTy (DG E G W ν0) fun _ => mN η := ⟨_root_.NaturalModel.E4.Gen.Mach.mN_subst, .succ .zero, by simp, dg_mN hn h1 hW⟩

/-- The type of the functions on `k` numbers. -/
theorem ClTy.arr {T : (n : ℕ) → Expr ζ 0 n} (hT : ClTy (DG E G W ν0) T) : ∀ k : ℕ, ClTy (DG E G W ν0) (arrT η T k)
  | 0 => hT
  | k + 1 => by
    obtain ⟨hs, l, hl, h⟩ := ClTy.arr hT k
    have e : (Level.imax (.succ .zero) l).eval ν0 = 1 := by rw [Level.eval_imax, hl]; simp [Nat.imax]
    exact ⟨fun σ => by rw [arrT, arrT, Expr.subst, _root_.NaturalModel.E4.Gen.Mach.mN_subst, hs],
      _, e, .forallEDF (dg_mN hn h1 hW) h h ⟨trivial, trivial, by show G _; rw [e]; exact h1⟩⟩

end dg

/-! ## The values -/

section val
variable {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)} {J : Judg ζ} (hE : EnvWF E) (HJ : JSound E H J)
  (hn : (E.get η).block = nBlock) (hN1 : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n}, J Γ (mN η) (mN η) (.sort (.succ .zero)))
  (hlit : ∀ k, J .nil (natLitM η k) (natLitM η k) (mN η))
include HJ

include hlit in
theorem mem_vnum (k : ℕ) : M.Mem (vnum H η k) (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) := by
  have h := (HJ.snd (hlit k) .nil Fin.elim0 trivial).2
  rwa [den_lit] at h

include hN1 hlit in
theorem vnum_ne (k : ℕ) : vnum H η k ≠ none := fun h0 => by
  obtain ⟨y, hy⟩ := mem_vnum HJ hlit k
  rw [h0, M.enc_ne_zero (by rw [HJ.decode .nil (γ := Fin.elim0) trivial hN1]; simp)] at hy
  cases hy

omit HJ in
include hn hN1 in
/-- **A realizer of an element of `Nat` is the numeral of this element.** -/
theorem nat_canonJ {N : Names ζ} {A : AllowG ζ} (HL : HeadJ E H S J N A) (hA : A.cas η (zpat Fin.elim0)) (hN : NatNames N η) :
    ∀ (s : ℕ) (w : LBTerm) (o : M.Obj), sizeOf w ≤ s → Val ρ w →
      S.RelO (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) o w → ∃ k, w = numG N η k ∧ o = vnum H η k := by
  intro s
  induction s with
  | zero => intro w o hs; cases w <;> simp at hs
  | succ s ih =>
    intro w o hs hv hr
    obtain ⟨c, tps, ws, rs, fv, rv, htl, rfl, hγ, ho, -, -, hrs⟩ := HL.caseInv (Γ := .nil) (γ := Fin.elim0) .nil trivial η 0 Fin.elim0 Fin.elim0
      Fin.elim0 (.succ .zero) hA hN1 (by simp) o w hv hr
    have hc : c = (0 : Fin 2) ∨ c = (1 : Fin 2) := by
      have : c.val < 2 := c.isLt
      rcases (by omega : c.val = 0 ∨ c.val = 1) with h | h
      · exact .inl (Fin.ext h)
      · exact .inr (Fin.ext h)
    rcases hc with rfl | rfl
    · refine ⟨0, ?_, ho.trans (den_ctor0 _ _ _ _)⟩
      obtain rfl : tps = List.nil := List.length_eq_zero_iff.1 (htl.trans hN.z.1)
      show ctorTerm (N.ctor η 0 0) _ _ = _
      unfold ctorTerm; rw [hN.z.2]; rfl
    · obtain rfl : tps = List.nil := List.length_eq_zero_iff.1 (htl.trans hN.s.1)
      have e : ctorTerm (N.ctor η 0 1) List.nil (List.ofFn ws ++ List.ofFn rs) =
          .app (.construct (N.ctor η 0 1).ind (N.ctor η 0 1).tag List.nil) (rs (0 : Fin 1)) := by unfold ctorTerm; rw [hN.s.2]; rfl
      -- the recursive field is an element of `Nat`
      have hm : M.Mem (rv (0 : Fin 1)) (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) := by
        rw [hn] at hγ
        have key : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {o o' : M.Obj} (T : Expr ζ 0 n), o = o' → T = mN η →
            M.Mem o (M.decode (den E M H ν0 Γ T γ)) → M.Mem o' (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) := by
          rintro n Γ γ o _ _ rfl rfl h; rwa [den_mN] at h
        exact key _ (Fin.append_right _ rv 0) (_root_.NaturalModel.Tower.Cmp.ind_mN _ _ _) hγ.2
      obtain ⟨hv', A, hr'⟩ := hrs (0 : Fin 1)
      rw [ty_unique (S.relO_mem hr') hm] at hr'
      obtain ⟨k, h1, h2⟩ := ih _ _ (by
        have hs' := (Nat.le_of_eq (congrArg sizeOf e).symm).trans hs
        simp only [LBTerm.app.sizeOf_spec] at hs'
        omega) hv' hr'
      refine ⟨k + 1, e.trans (by rw [h1]; rfl), ho.trans (den_ctor1 _ _ _ _ ?_)⟩
      rw [← h2]
      unfold CtorSig.fieldRecursive
      rw [den_var, Fin.append_right]

end val
/-! ## The operations -/

/-- **The two equations of `Nat.add` with variables, in `J`**: `x + 0 ≡ x` and `x + (y + 1) ≡ (x + y) + 1`, and the type of the constant. -/
structure AddJ (J : Judg ζ) (η : Head ζ (.inductive nSig)) {kind : ConstKind} (ηOp : Head ζ (.const kind 0)) : Prop where
  type : J .nil (.const ηOp Fin.elim0) (.const ηOp Fin.elim0) (natArr η 2)
  base : J (cN η) (Expr.op₂ ηOp (.var 0) (Expr.zero η)) (.var 0) (Expr.nat η)
  step : J (cNN η) (Expr.op₂ ηOp (.var 0) (Expr.succ η (.var 1))) (Expr.succ η (Expr.op₂ ηOp (.var 0) (.var 1))) (Expr.nat η)

/-- The equations of `Nat.mul`: `x * 0 ≡ 0` and `x * (y + 1) ≡ x * y + x`. -/
structure MulJ (J : Judg ζ) (η : Head ζ (.inductive nSig)) {k k' : ConstKind} (ηA : Head ζ (.const k' 0)) (ηOp : Head ζ (.const k 0)) : Prop where
  add : AddJ J η ηA
  type : J .nil (.const ηOp Fin.elim0) (.const ηOp Fin.elim0) (natArr η 2)
  base : J (cN η) (Expr.op₂ ηOp (.var 0) (Expr.zero η)) (Expr.zero η) (Expr.nat η)
  step : J (cNN η) (Expr.op₂ ηOp (.var 0) (Expr.succ η (.var 1))) (Expr.op₂ ηA (Expr.op₂ ηOp (.var 0) (.var 1)) (.var 0)) (Expr.nat η)

/-- The equations of `Nat.sub`, by those of `Nat.pred`: `x - 0 ≡ x` and `x - (y + 1) ≡ pred (x - y)`. -/
structure MinusJ (J : Judg ζ) (η : Head ζ (.inductive nSig)) {k k' : ConstKind} (ηP : Head ζ (.const k' 0)) (ηOp : Head ζ (.const k 0)) : Prop where
  pred0 : J .nil (Expr.op₁ ηP (Expr.zero η)) (Expr.zero η) (Expr.nat η)
  predS : J (cN η) (Expr.op₁ ηP (Expr.succ η (.var 0))) (.var 0) (Expr.nat η)
  type : J .nil (.const ηOp Fin.elim0) (.const ηOp Fin.elim0) (natArr η 2)
  base : J (cN η) (Expr.op₂ ηOp (.var 0) (Expr.zero η)) (.var 0) (Expr.nat η)
  step : J (cNN η) (Expr.op₂ ηOp (.var 0) (Expr.succ η (.var 1))) (Expr.op₁ ηP (Expr.op₂ ηOp (.var 0) (.var 1))) (Expr.nat η)

/-- The equations of `Nat.beq` (`b = false`) and of `Nat.ble` (`b = true`): `b` is the value at 0 and `y + 1`. The type `Bool` has the head `β`. -/
structure CmpJ (J : Judg ζ) (η : Head ζ (.inductive nSig)) (β : Head ζ (.inductive Metalean.Bool.sig)) (b : Bool) {kind : ConstKind}
    (ηOp : Head ζ (.const kind 0)) : Prop where
  type : J .nil (.const ηOp Fin.elim0) (.const ηOp Fin.elim0) (.forallE (Expr.nat η) (.forallE (Expr.nat η) (Expr.bool β)))
  lit : ∀ a, J .nil (Expr.boolLit β a) (Expr.boolLit β a) (Expr.bool β)
  zz : J .nil (Expr.op₂ ηOp (Expr.zero η) (Expr.zero η)) (Expr.boolLit β true) (Expr.bool β)
  zs : J (cN η) (Expr.op₂ ηOp (Expr.zero η) (Expr.succ η (.var 0))) (Expr.boolLit β b) (Expr.bool β)
  sz : J (cN η) (Expr.op₂ ηOp (Expr.succ η (.var 0)) (Expr.zero η)) (Expr.boolLit β false) (Expr.bool β)
  ss : J (cNN η) (Expr.op₂ ηOp (Expr.succ η (.var 0)) (Expr.succ η (.var 1))) (Expr.op₂ ηOp (.var 0) (.var 1)) (Expr.bool β)

/-- The function with the equations of `CmpJ`. -/
def cmpF (b : Bool) : ℕ → ℕ → Bool
  | 0, 0 => true
  | 0, _ + 1 => b
  | _ + 1, 0 => false
  | i + 1, j + 1 => cmpF b i j

theorem cmpF_beq : ∀ i j, cmpF false i j = (i == j)
  | 0, 0 | 0, _ + 1 | _ + 1, 0 => by simp [cmpF]
  | i + 1, j + 1 => by simp [cmpF, cmpF_beq i j]

theorem cmpF_ble : ∀ i j, cmpF true i j = Nat.ble i j
  | 0, 0 | 0, _ + 1 | _ + 1, 0 => rfl
  | i + 1, j + 1 => cmpF_ble i j

section value
variable {M : StructModel.{u}} {H : HeadSem ζ M} {J : Judg ζ} (HJ : JSound E H J) (hn : (E.get η).block = nBlock)
  (hlit : ∀ k, J .nil (natLitM η k) (natLitM η k) (mN η))

/-- The value of a constant without levels. -/
local notation "V[" θ "]" => den E M H ν0 Ctx.nil (Expr.const θ Fin.elim0) Fin.elim0
/-- One number, and two numbers, as values of variables. -/
local notation "γ₁[" i "]" => (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (vnum H η i) : Fin 1 → M.Obj)
local notation "γ₂[" i ", " j "]" => (Fin.snoc (α := fun _ => M.Obj) γ₁[i] (vnum H η j) : Fin 2 → M.Obj)

theorem den_op₁ {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {kind : ConstKind} (θ : Head ζ (.const kind 0)) (a : Expr ζ 0 n) :
    den E M H ν0 Γ (Expr.op₁ θ a) γ = M.app V[θ] (den E M H ν0 Γ a γ) := by
  rw [Expr.op₁, den_app, den_const, den_const, Subsingleton.elim ![] Fin.elim0]

theorem den_op₂ {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {kind : ConstKind} (θ : Head ζ (.const kind 0)) (a b : Expr ζ 0 n) :
    den E M H ν0 Γ (Expr.op₂ θ a b) γ = M.app (M.app V[θ] (den E M H ν0 Γ a γ)) (den E M H ν0 Γ b γ) := by
  show den E M H ν0 Γ (.app (.app (.const θ ![]) a) b) γ = _
  rw [den_app, den_app, den_const, den_const, Subsingleton.elim ![] Fin.elim0]

theorem den_zero {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} : den E M H ν0 Γ (Expr.zero η) γ = vnum H η 0 := by
  rw [← mZ_eq, ← natLitM_zero, den_lit]

theorem den_succ {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {a : Expr ζ 0 n} {k : ℕ} (h : den E M H ν0 Γ a γ = vnum H η k) :
    den E M H ν0 Γ (Expr.succ η a) γ = vnum H η (k + 1) := by
  rw [← mS_eq, mS]; exact den_ctor1 _ _ _ _ h

theorem den_v1 (i : ℕ) : den E M H ν0 (cN η) (.var 0) γ₁[i] = vnum H η i := by rw [den_var]; rfl
theorem den_v2 (i j : ℕ) : den E M H ν0 (cNN η) (.var 0) γ₂[i, j] = vnum H η i := by rw [den_var]; rfl
theorem den_v2' (i j : ℕ) : den E M H ν0 (cNN η) (.var 1) γ₂[i, j] = vnum H η j := by rw [den_var]; rfl

include HJ hn hlit

omit hn in
theorem mem_nat {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} (k : ℕ) : M.Mem (vnum H η k) (M.decode (den E M H ν0 Γ (Expr.nat η) γ)) := by
  rw [← mN_eq, den_mN]; exact mem_vnum HJ hlit k

/-- An equation with one variable, at a number. -/
theorem eqn₁ {a b t : Expr ζ 0 1} (h : J (cN η) a b t) (i : ℕ) : den E M H ν0 (cN η) a γ₁[i] = den E M H ν0 (cN η) b γ₁[i] :=
  (HJ.snd h ((show E[(.nil : Ctx ζ 0 0 0)] ⊢ ok from .nil).snoc ⟨_, by rw [← mN_eq]; exact mN_typed hn⟩) _
    (ctxVal_init.2 ⟨trivial, mem_nat HJ hlit i⟩)).1

/-- An equation with two variables, at two numbers. -/
theorem eqn₂ {a b t : Expr ζ 0 2} (h : J (cNN η) a b t) (i j : ℕ) : den E M H ν0 (cNN η) a γ₂[i, j] = den E M H ν0 (cNN η) b γ₂[i, j] :=
  (HJ.snd h (((show E[(.nil : Ctx ζ 0 0 0)] ⊢ ok from .nil).snoc ⟨_, by rw [← mN_eq]; exact mN_typed hn⟩).snoc
      ⟨_, by rw [← mN_eq]; exact mN_typed hn⟩) _
    (ctxVal_init.2 ⟨ctxVal_init.2 ⟨trivial, mem_nat HJ hlit i⟩, mem_nat HJ hlit j⟩)).1

/-- **`Nat.add` has the value `i + j` at the numerals `i` and `j`**: from the two equations with variables, by induction on `j` in the model. -/
theorem AddJ.value {kind : ConstKind} {θ : Head ζ (.const kind 0)} (h : AddJ J η θ) (i : ℕ) :
    ∀ j : ℕ, M.app (M.app V[θ] (vnum H η i)) (vnum H η j) = vnum H η (i + j)
  | 0 => by have e := eqn₁ HJ hn hlit h.base i; rwa [den_op₂, den_v1, den_zero] at e
  | j + 1 => by
    have e := eqn₂ HJ hn hlit h.step i j
    rwa [den_op₂, den_v2, den_succ (den_v2' i j), den_succ (k := i + j) (by rw [den_op₂, den_v2, den_v2', h.value i j])] at e

theorem MulJ.value {k k' : ConstKind} {θA : Head ζ (.const k' 0)} {θ : Head ζ (.const k 0)} (h : MulJ J η θA θ) (i : ℕ) :
    ∀ j : ℕ, M.app (M.app V[θ] (vnum H η i)) (vnum H η j) = vnum H η (i * j)
  | 0 => by have e := eqn₁ HJ hn hlit h.base i; rwa [den_op₂, den_v1, den_zero] at e
  | j + 1 => by
    have e := eqn₂ HJ hn hlit h.step i j
    rwa [den_op₂, den_v2, den_succ (den_v2' i j), den_op₂, den_op₂, den_v2, den_v2', h.value i j, h.add.value HJ hn hlit] at e

theorem MinusJ.value {k k' : ConstKind} {θP : Head ζ (.const k' 0)} {θ : Head ζ (.const k 0)} (h : MinusJ J η θP θ) (i : ℕ) :
    ∀ j : ℕ, M.app (M.app V[θ] (vnum H η i)) (vnum H η j) = vnum H η (i - j)
  | 0 => by have e := eqn₁ HJ hn hlit h.base i; rwa [den_op₂, den_v1, den_zero] at e
  | j + 1 => by
    have hp : ∀ k, M.app V[θP] (vnum H η k) = vnum H η (k - 1)
      | 0 => by have e := (HJ.snd h.pred0 .nil Fin.elim0 trivial).1; rwa [den_op₁, den_zero] at e
      | k + 1 => by have e := eqn₁ HJ hn hlit h.predS k; rwa [den_op₁, den_succ (den_v1 k), den_v1] at e
    have e := eqn₂ HJ hn hlit h.step i j
    rwa [den_op₂, den_v2, den_succ (den_v2' i j), den_op₁, den_op₂, den_v2, den_v2', h.value i j, hp] at e

omit HJ hn hlit in
theorem den_boolLit {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} (β : Head ζ (.inductive Metalean.Bool.sig)) (b : Bool) :
    den E M H ν0 Γ (Expr.boolLit β b) γ = den E M H ν0 .nil (Expr.boolLit β b) Fin.elim0 := by
  cases b <;>
  · simp only [Expr.boolLit, den_ctor]
    congr 1 <;> funext i <;> exact (show Fin 0 from i).elim0

theorem CmpJ.value {β : Head ζ (.inductive Metalean.Bool.sig)} {b : Bool} {kind : ConstKind} {θ : Head ζ (.const kind 0)} (h : CmpJ J η β b θ) :
    ∀ i j : ℕ, M.app (M.app V[θ] (vnum H η i)) (vnum H η j) = den E M H ν0 .nil (Expr.boolLit β (cmpF b i j)) Fin.elim0
  | 0, 0 => by have e := (HJ.snd h.zz .nil Fin.elim0 trivial).1; rwa [den_op₂, den_zero] at e
  | 0, j + 1 => by have e := eqn₁ HJ hn hlit h.zs j; rwa [den_op₂, den_zero, den_succ (den_v1 j), den_boolLit] at e
  | i + 1, 0 => by have e := eqn₁ HJ hn hlit h.sz i; rwa [den_op₂, den_zero, den_succ (den_v1 i), den_boolLit] at e
  | i + 1, j + 1 => by
    have e := eqn₂ HJ hn hlit h.ss i j
    rwa [den_op₂, den_succ (den_v2 i j), den_succ (den_v2' i j), den_op₂, den_v2, den_v2', h.value i j] at e

end value

/-! ## The constant of an operation -/

section lits
variable {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)} {G : ℕ → Prop} {W : Insts ζ} (hE : EnvWF E)
  (HJ : JSound E H (DG E G W ν0)) (hn : (E.get η).block = nBlock) (h1 : G 1) (hW : ∀ us, W.ind η us)

include hn h1 hW in
/-- The numerals are realised by the emitted numerals. -/
theorem real_lit {N : Names ζ} {A : AllowG ζ} (HL : HeadJ E H S (DG E G W ν0) N A) (hC : ∀ p, A.ctor η p) (hN : NatNames N η)
    (hv : ∀ k, Val ρ (numG N η k)) : ∀ k, S.RelO (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) (vnum H η k) (numG N η k)
  | 0 => by
    have h := HL.ctor (Γ := .nil) (γ := Fin.elim0) .nil trivial η 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (mN η) .nil Fin.elim0 Fin.elim0
      (hC _) (by have := dg_lit (Γ := (.nil : Ctx ζ 0 0 0)) hn h1 hW 0; rwa [natLitM_zero] at this) hN.z.1.symm (by simp) (fun f => f.elim0)
      (fun f => f.elim0)
    rw [den_ctor0] at h
    unfold ctorTerm at h; erw [hN.z.2] at h; exact h
  | k + 1 => by
    have h := HL.ctor (Γ := .nil) (γ := Fin.elim0) .nil trivial η 0 1 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => natLitM η k) (mN η) .nil Fin.elim0
      (fun _ => numG N η k) (hC _) (by
        have := dg_lit (Γ := (.nil : Ctx ζ 0 0 0)) hn h1 hW (k + 1)
        rw [natLitM_succ, mS] at this
        convert this using 2 <;> (funext f; obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl)) hN.s.1.symm (by simp)
      (fun f => f.elim0) (fun f => ⟨hv k, _, by rw [den_lit]; exact real_lit HL hC hN hv k⟩)
    rw [den_ctor1 (k := k) _ _ _ _ (den_lit k)] at h
    unfold ctorTerm at h; erw [hN.s.2] at h; exact h

/-- What the operations with a result in `Bool` need: the names of the constructors in λ□, their declaration, and the level of the type. -/
structure BoolOK (E : Env ζ) (L : GlobalDeclarations) (N : Names ζ) (β : Head ζ (.inductive Metalean.Bool.sig)) : Prop where
  names : ∀ b : Bool, N.ctor β 0 (if b then 1 else 0) = ⟨AsmNat.boolInd, if b then 1 else 0, 0, .nil⟩
  decl : DeclaredBlock L N β true
  lev : ((E.get β).block.level.inst (Fin.elim0 : Fin 0 → Level 0)).eval ν0 = 1

/-- The constructors of `Bool` are realised by the emitted ones. -/
theorem real_bool {N : Names ζ} {A : AllowG ζ} {J : Judg ζ} (HL : HeadJ E H S J N A) {L : GlobalDeclarations}
    {β : Head ζ (.inductive Metalean.Bool.sig)} (hB : BoolOK E L N β) (hC : ∀ p, A.ctor β p)
    (hl : ∀ a, J .nil (Expr.boolLit β a) (Expr.boolLit β a) (Expr.bool β)) (b : Bool) :
    S.RelO (M.decode (den E M H ν0 .nil (Expr.bool β) Fin.elim0)) (den E M H ν0 .nil (Expr.boolLit β b) Fin.elim0) (AsmNat.boolT b) := by
  have hN := hB.names b
  cases b
  · have h := HL.ctor (Γ := .nil) (γ := Fin.elim0) .nil trivial β 0 0 ![] ![] ![] ![] (Expr.bool β) .nil Fin.elim0 Fin.elim0 (hC _) (hl false)
      (congrArg _root_.NaturalModel.E4.CtorName.npars hN).symm (by simp) (fun f => f.elim0) (fun f => f.elim0)
    unfold ctorTerm at h; erw [hN] at h; exact h
  · have h := HL.ctor (Γ := .nil) (γ := Fin.elim0) .nil trivial β 0 1 ![] ![] ![] ![] (Expr.bool β) .nil Fin.elim0 Fin.elim0 (hC _) (hl true)
      (congrArg _root_.NaturalModel.E4.CtorName.npars hN).symm (by simp) (fun f => f.elim0) (fun f => f.elim0)
    unfold ctorTerm at h; erw [hN] at h; exact h

/-- `Bool` is a closed type of the universe 1. -/
theorem clTy_bool (h1 : G 1) {L : GlobalDeclarations} {N : Names ζ} {β : Head ζ (.inductive Metalean.Bool.sig)} (hB : BoolOK E L N β)
    (hW : ∀ us, W.ind β us) : ClTy (DG E G W ν0) fun _ => Expr.bool β :=
  ⟨fun σ => by simp only [Expr.bool, Expr.subst]; congr 1 <;> (funext i; exact i.elim0), _, hB.lev, fun {n Γ} => by
    have h := DefeqP.indDF (E := E) (P := TopOK G W ν0) (Γ := Γ) (η := β) (s := 0) (ls := Fin.elim0) (ps₁ := ![]) (ps₂ := ![]) (is₁ := ![])
      (is₂ := ![]) (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) ⟨hW _, hW _, by have := h1; rw [← hB.lev] at this; exact this⟩
    convert h using 1 <;> (simp only [Expr.bool]; congr 1)⟩

include hE in
/-- The value of a closed type, in each context. -/
theorem ClTy.den {T : (n : ℕ) → Expr ζ 0 n} (hT : ClTy (DG E G W ν0) T) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (γ : Fin n → M.Obj) :
    den E M H ν0 Γ (T n) γ = den E M H ν0 .nil (T 0) Fin.elim0 := by
  obtain ⟨hs, l, -, h⟩ := hT
  have := den_subst (M := M) (H := H) (ν := ν0) hE (Γ := .nil) .nil hΓ (σ := (Fin.elim0 : Fin 0 → Expr ζ 0 n)) (fun v => v.elim0) h.defeq γ
  rw [hs] at this
  exact this.trans (congrArg _ (funext fun v => v.elim0))

include hE HJ hn h1 hW

/-- **The constant of an operation realises a function on numbers with the values of the operation at the numerals**, for results in the type `T`. -/
theorem comp_opJ {T : (n : ℕ) → Expr ζ 0 n} (hT₀ : ClTy (DG E G W ν0) T) {N : Names ζ} {A : AllowG ζ} (HL : HeadJ E H S (DG E G W ν0) N A)
    (hA : A.cas η (zpat Fin.elim0)) (hN : NatNames N η) (hnum : ∀ k, numG N η k = numP k) {c : Kername} {op : AsmNat.NatOp} (hc : OpValU ρ c op) :
    ∀ (k : ℕ) (o : M.Obj) (xs : List ℕ), xs.length + k = op.ar → M.Mem o (M.decode (den E M H ν0 .nil (arrT η T k 0) Fin.elim0)) →
      (∀ ys : List ℕ, ys.length = k →
        S.RelO (M.decode (den E M H ν0 .nil (T 0) Fin.elim0)) (ys.foldl (fun o y => M.app o (vnum H η y)) o) (resU (op.f (xs ++ ys)))) →
      Comp S (M.decode (den E M H ν0 .nil (arrT η T k 0) Fin.elim0)) o (mkApps (.const c) (xs.map numP))
  | 0, o, xs, hl, ho, hr => by
    have hr := hr .nil rfl
    have hv := hc.full xs (by simpa using hl)
    have hvv := ρ.sys.idem hv
    rw [List.append_nil] at hr
    refine compR_fwd (fun r' hr' => ?_) (compR_val ρ ⟨⟨hvv, fun w hw => Ev.det hw hvv⟩, _root_.NaturalModel.E4.Gen.Mach.resU_closed _⟩ hr)
    obtain rfl := Ev.det hr' hvv
    exact hv
  | k + 1, o, xs, hl, ho, hr => by
    have hk := hT₀.arr hn h1 hW k
    obtain ⟨l, hl1, hT⟩ := hk.ty
    have hN1 := dg_mN (Γ := (.nil : Ctx ζ 0 0 0)) hn h1 hW
    have hΓ : E[(Ctx.nil : Ctx ζ 0 0 0).snoc (mN η)] ⊢ ok := (show E[(.nil : Ctx ζ 0 0 0)] ⊢ ok from .nil).snoc ⟨_, hN1.defeq⟩
    have hl0 : l.eval ν0 ≠ 0 := by rw [hl1]; exact one_ne_zero
    have hv := hc.part xs (by omega)
    rw [show arrT η T (k + 1) 0 = .forallE (mN η) (arrT η T k 1) from rfl, den_forallE_eq hE hΓ (hT (Γ := _)).defeq, M.decode_tyVal] at ho ⊢
    obtain ⟨y, rfl⟩ := ho
    refine compR_val ρ hv (S.relO_enc.2 ((S.rel_pi _ _ hl0 y _).2 ⟨hv, fun x vx hvx hx => ?_⟩))
    obtain ⟨a, rfl, ha⟩ := nat_canonJ hn (dg_mN hn h1 hW) HL hA hN _ _ _ (Nat.le_refl _) hvx (S.relO_enc.2 hx)
    have happ := M.app_enc _ hl0 _ (M.piEquiv _ _ y) x
    rw [show M.piElt _ _ _ (M.piEquiv _ _ y) = y from (M.piEquiv _ _).symm_apply_apply y] at happ
    have hd := HJ.decode hΓ (ctxVal_snoc (E := E) (H := H) (ν := ν0) (Γ := .nil) (γ := Fin.elim0) trivial x) (hT (Γ := (Ctx.nil : Ctx ζ 0 0 0).snoc (mN η)))
    have IH := comp_opJ hT₀ HL hA hN hnum hc k (M.app (M.enc _ y) (vnum H η a)) (xs ++ [a]) (by simp; omega)
      (by rw [← hk.den hE hΓ (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ x)), hd, ← ha, happ]; exact ⟨_, rfl⟩)
      fun ys hys => by
        have h := hr (a :: ys) (by simp [hys])
        rw [List.append_assoc]; exact h
    rw [List.map_append, List.map_cons, List.map_nil, LcnfProof.Sim.mkApps_snoc, ← ha, happ,
      ← hk.den hE hΓ (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ x)), hd] at IH
    rw [hnum a]
    exact compR_mono ρ (fun w hw => S.relO_enc.1 hw) IH

omit hE HJ hn h1 hW in
/-- **The judgements for the operation `c`** with the constant `θ`. -/
inductive OpJ (E : Env ζ) (J : Judg ζ) (L : GlobalDeclarations) (N : Names ζ) (η : Head ζ (.inductive nSig)) {kind : ConstKind}
    (θ : Head ζ (.const kind 0)) : Lean.Name → Prop
  | add : AddJ J η θ → OpJ E J L N η θ ``Nat.add
  | mul {k : ConstKind} (θA : Head ζ (.const k 0)) : MulJ J η θA θ → OpJ E J L N η θ ``Nat.mul
  | sub {k : ConstKind} (θP : Head ζ (.const k 0)) : MinusJ J η θP θ → OpJ E J L N η θ ``Nat.sub
  | beq (β : Head ζ (.inductive Metalean.Bool.sig)) : BoolOK E L N β → CmpJ J η β false θ → OpJ E J L N η θ ``Nat.beq
  | ble (β : Head ζ (.inductive Metalean.Bool.sig)) : BoolOK E L N β → CmpJ J η β true θ → OpJ E J L N η θ ``Nat.ble

/-- **An operation with its judgements is realised by its constant.** -/
theorem OpJ.comp {N : Names ζ} {A : AllowG ζ} (HL : HeadJ E H S (DG E G W ν0) N A) (hA : A.cas η (zpat Fin.elim0)) (hC : ∀ p, A.ctor η p)
    (hN : NatNames N η) (hnum : ∀ k, numG N η k = numP k) (hV : ∀ k, Val ρ (numP k)) {L : GlobalDeclarations}
    (hCB : ∀ {β : Head ζ (.inductive Metalean.Bool.sig)}, DeclaredBlock L N β true → ∀ p, A.ctor β p)
    {c : Lean.Name} (hc : ∀ op, LcnfProof.PassB.N.natOpOf (toKername c) = some op → 0 < op.ar → OpValU ρ (toKername c) op) {kind : ConstKind}
    {θ : Head ζ (.const kind 0)} (h : OpJ E (DG E G W ν0) L N η θ c) :
    ∃ A, Comp S A (den E M H ν0 .nil (.const θ Fin.elim0) Fin.elim0) (.const (toKername c)) := by
  have hlit := fun k => dg_lit (E := E) (G := G) (W := W) (Γ := .nil) hn h1 hW k
  -- a result that is a number
  have nat : ∀ {op : AsmNat.NatOp} {f : ℕ → ℕ → ℕ}, OpValU ρ (toKername c) op → op.ar = 2 → (∀ x y, op.f [x, y] = .nat (f x y)) →
      DG E G W ν0 .nil (.const θ Fin.elim0) (.const θ Fin.elim0) (natArr η 2) →
      (∀ x y, M.app (M.app (den E M H ν0 .nil (.const θ Fin.elim0) Fin.elim0) (vnum H η x)) (vnum H η y) = vnum H η (f x y)) →
      ∃ A, Comp S A (den E M H ν0 .nil (.const θ Fin.elim0) Fin.elim0) (.const (toKername c)) := fun {op f} hop har hf ht hv =>
    ⟨_, comp_opJ hE HJ hn h1 hW (clTy_mN hn h1 hW) HL hA hN hnum hop 2 _ .nil (by simp [har]) (HJ.snd ht .nil Fin.elim0 trivial).2 fun ys hys => by
      match ys, hys with
      | [x, y], _ =>
        rw [List.nil_append, hf]
        have := real_lit hn h1 hW HL hC hN (fun k => hnum k ▸ hV k) (f x y)
        rw [hnum, ← hv] at this; exact this⟩
  -- a result in `Bool`
  have bool : ∀ {op : AsmNat.NatOp} {b : Bool} {β : Head ζ (.inductive Metalean.Bool.sig)}, OpValU ρ (toKername c) op → op.ar = 2 →
      (∀ x y, op.f [x, y] = .bool (cmpF b x y)) → BoolOK E L N β → CmpJ (DG E G W ν0) η β b θ →
      ∃ A, Comp S A (den E M H ν0 .nil (.const θ Fin.elim0) Fin.elim0) (.const (toKername c)) := fun {op b β} hop har hf hB h => by
    have hWβ : ∀ us, W.ind β us := fun us => (funext fun i => i.elim0 : _ = us) ▸ (h.lit true).jp.2.2
    have ht := h.type
    rw [← mN_eq, ← mN_eq] at ht
    refine ⟨_, comp_opJ hE HJ hn h1 hW (clTy_bool h1 hB hWβ) HL hA hN hnum hop 2 _ .nil (by simp [har]) (HJ.snd ht .nil Fin.elim0 trivial).2 fun ys hys => ?_⟩
    match ys, hys with
    | [x, y], _ =>
      rw [List.nil_append, hf]
      have := real_bool HL hB (hCB hB.decl) h.lit (cmpF b x y)
      rw [← h.value HJ hn hlit] at this; exact this
  cases h with
  | add h => exact nat (hc AsmNat.opAdd rfl (by decide)) rfl (fun _ _ => rfl) h.type fun x y => h.value HJ hn hlit x y
  | mul θA h => exact nat (hc AsmNat.opMul rfl (by decide)) rfl (fun _ _ => rfl) h.type fun x y => h.value HJ hn hlit x y
  | sub θP h => exact nat (hc AsmNat.opSub rfl (by decide)) rfl (fun _ _ => rfl) h.type fun x y => h.value HJ hn hlit x y
  | beq β hB h => exact bool (hc AsmNat.opBeq rfl (by decide)) rfl (fun x y => congrArg AsmNat.NatRes.bool (cmpF_beq x y).symm) hB h
  | ble β hB h => exact bool (hc AsmNat.opBle rfl (by decide)) rfl (fun x y => congrArg AsmNat.NatRes.bool (cmpF_ble x y).symm) hB h

end lits

end Pm.NaturalModel.E4.Gen
