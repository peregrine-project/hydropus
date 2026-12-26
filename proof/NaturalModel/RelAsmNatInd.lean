import NaturalModel.RelAsmEnum
import NaturalModel.HRelAsmQuot
import Metalean.Checker.Acceleration.Literal

open Metalean.OldSet

/-!
# `Nat` as an inductive block in the model of relational assemblies

`natBlock`: Metalean's `Nat` (`Nat.sig`: constructors `zero` and `succ` with one recursive
field). Its relational W-type is the identity relation on the numerals (`natRel`); the witness of
the recursor is built by recursion on the numeral from the witnesses of the minor premises
(`natRecR`).

* `AsmNatAtoms ε η enc`: the atoms of an assembly model (carrier `natSet`, realizer `enc n` of
  `n`, `succ` as `succZ`, the recursor as `natRecZ`).
* `RelNatAtoms εR η`: the relational atoms (`natRel`, the witness `∅` of the constructors,
  `natRecR` for the recursor).
* `natRecR_mem`: the relational recursor on numerals (typing on both sides and relatedness of
  the recursor values), by induction on the numeral.
* `nat_minors_key`: its hypotheses from the minor premises of `Nat.rec` (two eliminations at
  `∀`, `rwitH_forallE_app`).
* `relAsmIndRulesS_nat`: the relational rules of the block (`ind`, `ctor`, `recr`, `iota`,
  `etaStruct`) for `relAsmH rp₁ rp₂`, with possibly different realizers on the two sides.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel NaturalModel.ZSem NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

def natZeroCtor (s : Fin 1) : Ctor ζ Nat.sig s Nat.zero.sig where
  ordinary f := ![] f
  recursive f := ![] f
  targetIndices i := ![] i

def natSuccCtor (s : Fin 1) : Ctor ζ Nat.sig s Nat.succ.sig where
  ordinary f := ![] f
  recursive
    | ⟨0, _⟩ => ⟨.nil, fun i => ![] i⟩
  targetIndices i := ![] i

@[simp] theorem natSuccCtor_recursive (s : Fin 1) :
    (natSuccCtor (ζ := ζ) s).recursive 0 = ⟨.nil, fun i => ![] i⟩ := rfl

/-- `Nat` as a Metalean inductive block. -/
@[reducible] def natBlock : Inductive ζ Nat.sig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors
    | s, ⟨0, _⟩ => natZeroCtor s
    | s, ⟨1, _⟩ => natSuccCtor s

theorem snoc_natAdd0 {α : Type*} {n : Nat} (γ : Fin n → α) (x : α) :
    Fin.snoc (α := fun _ => α) γ x (Fin.natAdd n (0 : Fin 1)) = x := by
  have : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
  rw [this, Fin.snoc_last]

theorem snoc_snoc_natAdd {α : Type*} {n : Nat} (γ : Fin n → α) (x y : α) (i : Fin 1) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) γ x) y (Fin.natAdd n i.castSucc) = x := by
  obtain rfl := Fin.eq_zero i
  have : Fin.natAdd n (0 : Fin 1).castSucc = (Fin.last n).castSucc := Fin.ext (by simp)
  rw [this, Fin.snoc_castSucc, Fin.snoc_last]

theorem snoc_snoc_natAdd0 {α : Type*} {n : Nat} (γ : Fin n → α) (x y : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) γ x) y (Fin.natAdd n (0 : Fin 2)) = x :=
  snoc_snoc_natAdd γ x y 0

/-- Unfolding of the telescopes of `natBlock`. -/
syntax "natsimp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| natsimp $[$loc]?) => `(tactic| simp! [Inductive.caseFnType, Inductive.caseTele,
      Inductive.caseType, Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary,
      CtorSig.caseRecursive, Ctor.targetIndex, natZeroCtor, natSuccCtor, Ctor.fieldTele,
      Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
      Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams,
      RecField.instantiatedType, Ctor.ihType, RecField.ihType, Ctx.pi,
      RecField.instantiatedIndices, RecField.instantiatedTelescope, Ctor.ihTypeWith,
      CtorSig.fieldOrdinary, CtorSig.fieldRecursive, zden, zden_wk, Fin.snoc_last,
      snoc_natAdd0, snoc_snoc_natAdd, snoc_snoc_natAdd0] $[$loc]?)

/-! ## The atoms -/

/-- The carrier of `Nat`: the numerals. -/
noncomputable def natSet : ZFSet.{u} := range fun n : ℕ => SetModel.numeral.{u} n

theorem numeral_mem_natSet (n : ℕ) : SetModel.numeral.{u} n ∈ natSet.{u} := mem_range.mpr ⟨n, rfl⟩

theorem mem_natSet {z : ZFSet.{u}} : z ∈ natSet.{u} ↔ ∃ n : ℕ, SetModel.numeral n = z := mem_range

theorem natSet_mem_sort : natSet.{u} ∈ S_ 1 := by
  have : Countable (Shrink.{u} ℕ) := Countable.of_equiv _ (equivShrink _)
  exact range_mem_type (lt_of_le_of_lt Cardinal.mk_le_aleph0
    (Cardinal.inaccessible_isInaccessible.{u} 0).aleph0_lt) fun n => SetModel.numeral_mem_type 0 _

open Classical in
/-- Decoding of numerals. -/
noncomputable def natOf (z : ZFSet.{u}) : ℕ :=
  if h : ∃ n : ℕ, SetModel.numeral.{u} n = z then Classical.choose h else 0

theorem natOf_numeral (n : ℕ) : natOf (SetModel.numeral.{u} n) = n := by
  have h : ∃ m : ℕ, SetModel.numeral.{u} m = SetModel.numeral n := ⟨n, rfl⟩
  rw [natOf, dite_eq_left_of_eq_true (eq_true h)]
  exact SetModel.numeral_injective (Classical.choose_spec h)

/-- The successor on codes. -/
noncomputable def succZ (z : ZFSet.{u}) : ZFSet.{u} := SetModel.numeral (natOf z + 1)

/-- The recursor on numerals, with minor premises `m0` (zero) and `m1` (successor, applied to the
predecessor and the recursive value). -/
noncomputable def natRecZ (m0 m1 : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => m0
  | n + 1 => Aczel.app (Aczel.app m1 (SetModel.numeral n)) (natRecZ m0 m1 n)

/-- The assembly of `Nat` with realizer `enc n` for `n`. -/
noncomputable def natCode (enc : ℕ → LBTerm) : ZFSet.{u} :=
  mkCode natSet fun z v => ∃ n : ℕ, z = SetModel.numeral n ∧ v = enc n

theorem natCode_mem (enc : ℕ → LBTerm) : natCode.{u} enc ∈ V.{u} 1 := mkCode_mem natSet_mem_sort _

open Classical in
/-- The identity relation on `Nat`. -/
noncomputable def natRel : ZFSet.{u} :=
  Aczel.lam natSet fun x => Aczel.lam natSet fun y => if x = y then {∅} else ∅

open Classical in
theorem natRel_app {x y : ZFSet.{u}} (hx : x ∈ natSet) (hy : y ∈ natSet) :
    Aczel.app (Aczel.app natRel.{u} x) y = if x = y then {∅} else ∅ := by
  rw [natRel, Aczel.app_lam hx, Aczel.app_lam hy]

theorem natRel_mem : natRel.{u} ∈ SetModel.relSet 1 natSet natSet := by
  classical
  refine aczel_lam_mem_pi fun _ _ => aczel_lam_mem_pi fun _ _ => ?_
  split_ifs
  · exact singleton_mem_type empty_mem_type
  · exact empty_mem_type

/-- The relational recursor on numerals: the witness at `n` from the witnesses of the minor
premises (triples `T0`, `T1`: two denotations and a witness). -/
noncomputable def natRecR (T0 T1 : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => snd T0
  | n + 1 => Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (snd T1)
      (SetModel.numeral n)) (SetModel.numeral n)) ∅) (natRecZ (fst (fst T0)) (fst (fst T1)) n))
      (natRecZ (snd (fst T0)) (snd (fst T1)) n)) (natRecR T0 T1 n)

/-- The atoms of a `Nat` head in an assembly model. -/
structure AsmNatAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Nat.sig))
    (enc : ℕ → LBTerm) : Prop where
  ind : ∀ s ls vps vis, ε (.ind η s ls vps vis) = natCode enc
  zero : ∀ s ls vps vfds vrec, ε (.ctor η s 0 ls vps vfds vrec) = SetModel.numeral 0
  succ : ∀ s ls vps vfds vrec, ε (.ctor η s 1 ls vps vfds vrec) = succZ (vrec ⟨0, Nat.zero_lt_one⟩)
  recr : ∀ s ls l vps vms vmins vis (n : ℕ),
    ε (.recr η s ls l vps vms vmins vis (SetModel.numeral n)) = natRecZ (vmins s 0) (vmins s 1) n

/-- The relational atoms of a `Nat` head. -/
structure RelNatAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Nat.sig)) : Prop where
  ind : ∀ s ls ps is, εR (.ind η s ls ps is) = natRel
  ctor : ∀ s c ls ps fds recs, εR (.ctor η s c ls ps fds recs) = ∅
  recr : ∀ s ls l ps ms mins is maj (n : ℕ), fst (fst maj) = SetModel.numeral n →
    εR (.recr η s ls l ps ms mins is maj) = natRecR (mins s 0) (mins s 1) n

theorem car_app_forallE {rp : RParams} {ε : Atom ζ 0 → ZFSet.{u}} {n : Nat}
    {γ : Fin n → ZFSet.{u}} {A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} {f x : ZFSet.{u}}
    (hf : f ∈ (asmZ rp).car (zden (asmZ rp) ε ![] γ (.forallE A B)))
    (hx : x ∈ (asmZ rp).car (zden (asmZ rp) ε ![] γ A)) :
    Aczel.app f x ∈ (asmZ rp).car (zden (asmZ rp) ε ![] (Fin.snoc γ x) B) := by
  change f ∈ fst (zpi rp _ _) at hf
  rw [zpi, fst_mkCode] at hf
  exact aczel_app_mem_pi' hf hx

/-- **The relational recursor on numerals**: the
recursor values have the motive's type on both sides, and `natRecR` relates them, given the
typing and the relatedness of the minor premises. -/
theorem natRecR_mem {M₁ M₂ W m0₁ m1₁ m0₂ m1₂ w0 w1 : ZFSet.{u}}
    (h0₁ : m0₁ ∈ fst (Aczel.app M₁ (SetModel.numeral 0)))
    (h0₂ : m0₂ ∈ fst (Aczel.app M₂ (SetModel.numeral 0)))
    (h0R : w0 ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app W (SetModel.numeral 0))
      (SetModel.numeral 0)) ∅) m0₁) m0₂)
    (h1₁ : ∀ n y, y ∈ fst (Aczel.app M₁ (SetModel.numeral n)) →
      Aczel.app (Aczel.app m1₁ (SetModel.numeral n)) y ∈ fst (Aczel.app M₁ (SetModel.numeral (n + 1))))
    (h1₂ : ∀ n y, y ∈ fst (Aczel.app M₂ (SetModel.numeral n)) →
      Aczel.app (Aczel.app m1₂ (SetModel.numeral n)) y ∈ fst (Aczel.app M₂ (SetModel.numeral (n + 1))))
    (h1R : ∀ n y₁ y₂ w, y₁ ∈ fst (Aczel.app M₁ (SetModel.numeral n)) →
      y₂ ∈ fst (Aczel.app M₂ (SetModel.numeral n)) →
      w ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app W (SetModel.numeral n))
        (SetModel.numeral n)) ∅) y₁) y₂ →
      Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app w1 (SetModel.numeral n))
        (SetModel.numeral n)) ∅) y₁) y₂) w ∈
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app W (SetModel.numeral (n + 1)))
          (SetModel.numeral (n + 1))) ∅) (Aczel.app (Aczel.app m1₁ (SetModel.numeral n)) y₁))
          (Aczel.app (Aczel.app m1₂ (SetModel.numeral n)) y₂)) :
    ∀ n, natRecZ m0₁ m1₁ n ∈ fst (Aczel.app M₁ (SetModel.numeral n)) ∧
      natRecZ m0₂ m1₂ n ∈ fst (Aczel.app M₂ (SetModel.numeral n)) ∧
      natRecR (pair (pair m0₁ m0₂) w0) (pair (pair m1₁ m1₂) w1) n ∈
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app W (SetModel.numeral n))
          (SetModel.numeral n)) ∅) (natRecZ m0₁ m1₁ n)) (natRecZ m0₂ m1₂ n)
  | 0 => ⟨h0₁, h0₂, by simpa only [natRecR, natRecZ, snd_pair] using h0R⟩
  | n + 1 => by
    obtain ⟨i₁, i₂, iR⟩ := natRecR_mem h0₁ h0₂ h0R h1₁ h1₂ h1R n
    refine ⟨h1₁ n _ i₁, h1₂ n _ i₂, ?_⟩
    simp only [natRecR, natRecZ, fst_pair, snd_pair]
    exact h1R n _ _ _ i₁ i₂ iR

variable {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}}
  {η : Head ζ (.inductive Nat.sig)} {enc₁ enc₂ : ℕ → LBTerm}

/-- The minor premises of `Nat.rec` give the relational recursor at every numeral. -/
theorem nat_minors_key (S₁ : AsmNatAtoms ε₁ η enc₁) (S₂ : AsmNatAtoms ε₂ η enc₂)
    (R : RelNatAtoms εR η) {ls : Fin 0 → Level 0} {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
    {ps₁ : Fin Nat.sig.nparams → Expr ζ 0 n} {ms₁ : Fin Nat.sig.nsorts → Expr ζ 0 n}
    {mins₁ mins₂ : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Expr ζ 0 n}
    (hmins : ∀ s c, HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ s c) (mins₂ s c)
      ((natBlock (ζ := ζ)).caseFnType η ls ps₁ ms₁ s c)) :
    ∀ m, natRecZ (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 0)) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1)) m ∈
        fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (SetModel.numeral m)) ∧
      natRecZ (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 0)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) m ∈
        fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (SetModel.numeral m)) ∧
      natRecR (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 0)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 0)))
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 0)))
        (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)))
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 1))) m ∈
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 0)) (SetModel.numeral m))
          (SetModel.numeral m)) ∅)
          (natRecZ (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 0)) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1)) m))
          (natRecZ (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 0)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) m) := by
    have hm0R := (hmins 0 0).1.2
    have hm0t₁ := (hmins 0 0).2.1.mem
    have hm0t₂ := (hmins 0 0).2.2.mem
    have hm1t₁ : zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1) ∈
        (asmZ rp₁).car (zden (asmZ rp₁) ε₁ ![] γ₁ (.forallE _ _)) := (hmins 0 1).2.1.mem
    have hm1t₂ : zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1) ∈
        (asmZ rp₂).car (zden (asmZ rp₂) ε₂ ![] γ₂ (.forallE _ _)) := (hmins 0 1).2.2.mem
    have hm1R : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 1) ∈
        witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE _ _) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1))
          (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) := (hmins 0 1).1.2
    simp! [witH, Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
      Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
      Ctor.targetIndex, natZeroCtor, natSuccCtor, Ctor.fieldTele, Ctor.ihTele,
      Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux, Ctx.ofTypes,
      Expr.apps_last, CtorSig.fieldParams, RecField.instantiatedType, Ctor.ihType,
      RecField.ihType, Ctx.pi, RecField.instantiatedIndices, RecField.instantiatedTelescope,
      Ctor.ihTypeWith, CtorSig.fieldOrdinary, CtorSig.fieldRecursive, S₁.zero, S₂.zero,
      R.ctor] at hm0R hm0t₁ hm0t₂
    have h1₁ : ∀ k y, y ∈ fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (SetModel.numeral k)) →
        Aczel.app (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1)) (SetModel.numeral k)) y ∈
          fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (SetModel.numeral (k + 1))) := by
      intro k y hy
      have a := car_app_forallE hm1t₁ (x := SetModel.numeral k) (by
        natsimp
        change _ ∈ fst (ε₁ _)
        rw [S₁.ind, natCode, fst_mkCode]
        exact numeral_mem_natSet k)
      have b := car_app_forallE a (x := y) (by natsimp; simpa using hy)
      natsimp at b
      simpa [S₁.succ, succZ, natOf_numeral] using b
    have h1₂ : ∀ k y, y ∈ fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (SetModel.numeral k)) →
        Aczel.app (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) (SetModel.numeral k)) y ∈
          fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (SetModel.numeral (k + 1))) := by
      intro k y hy
      have a := car_app_forallE hm1t₂ (x := SetModel.numeral k) (by
        natsimp
        change _ ∈ fst (ε₂ _)
        rw [S₂.ind, natCode, fst_mkCode]
        exact numeral_mem_natSet k)
      have b := car_app_forallE a (x := y) (by natsimp; simpa using hy)
      natsimp at b
      simpa [S₂.succ, succZ, natOf_numeral] using b
    have h1R : ∀ k y₁ y₂ w, y₁ ∈ fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (SetModel.numeral k)) →
        y₂ ∈ fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (SetModel.numeral k)) →
        w ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 0)) (SetModel.numeral k))
          (SetModel.numeral k)) ∅) y₁) y₂ →
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 1)) (SetModel.numeral k))
          (SetModel.numeral k)) ∅) y₁) y₂) w ∈
          Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
            (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 0)) (SetModel.numeral (k + 1)))
            (SetModel.numeral (k + 1))) ∅)
            (Aczel.app (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1)) (SetModel.numeral k)) y₁))
            (Aczel.app (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) (SetModel.numeral k)) y₂) := by
      intro k y₁ y₂ w hy₁ hy₂ hw
      have k1 := rwitH_forallE_app hm1t₁ hm1t₂ hm1R (a₁ := SetModel.numeral k)
        (a₂ := SetModel.numeral k) (w := ∅)
        (by natsimp; change _ ∈ fst (ε₁ _); rw [S₁.ind, natCode, fst_mkCode]; exact numeral_mem_natSet k)
        (by natsimp; change _ ∈ fst (ε₂ _); rw [S₂.ind, natCode, fst_mkCode]; exact numeral_mem_natSet k)
        (by
          natsimp
          simp only [witH, tmH, R.ind]
          rw [natRel_app (numeral_mem_natSet k) (numeral_mem_natSet k), if_pos rfl]
          exact mem_singleton.mpr rfl)
      have a₁ := car_app_forallE hm1t₁ (x := SetModel.numeral k)
        (by natsimp; change _ ∈ fst (ε₁ _); rw [S₁.ind, natCode, fst_mkCode]; exact numeral_mem_natSet k)
      have a₂ := car_app_forallE hm1t₂ (x := SetModel.numeral k)
        (by natsimp; change _ ∈ fst (ε₂ _); rw [S₂.ind, natCode, fst_mkCode]; exact numeral_mem_natSet k)
      have k2 := rwitH_forallE_app a₁ a₂ k1 (a₁ := y₁) (a₂ := y₂) (w := w)
        (by natsimp; exact hy₁) (by natsimp; exact hy₂)
        (by natsimp; simpa [witH, tmH, tmH_wk, zden, snoc_natAdd0] using hw)
      natsimp at k2
      simp only [witH, tmH, tmH_wk, zden, S₁.succ, S₂.succ, R.ctor] at k2
      natsimp at k2
      rw [tmH_wk, tmH_wk] at k2; simpa [succZ, natOf_numeral] using k2
    exact natRecR_mem hm0t₁ hm0t₂ hm0R h1₁ h1₂ h1R

theorem relAsmIndRulesS_nat (S₁ : AsmNatAtoms ε₁ η enc₁) (S₂ : AsmNatAtoms ε₂ η enc₂)
    (R : RelNatAtoms εR η) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR (natBlock (ζ := ζ)) η ls where
  ind := by
    intro n γ₁ γ₂ ρ s ps₁ ps₂ is₁ is₂ hps his
    refine ⟨by simp only [tmH, R.ind], ?_⟩
    simp only [witH, tmH, zden, S₁.ind, S₂.ind, R.ind]
    rw [show Level.eval ![] (InstLevel.inst ls (Level.succ Level.zero : Level 0)) = 1 from rfl,
      relAsmH_app_uR (natCode_mem _) (natCode_mem _)]
    simp only [natCode, fst_mkCode]
    exact natRel_mem
  ctor := by
    intro n γ₁ γ₂ ρ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    refine ⟨by simp only [tmH, R.ctor], ?_⟩
    match c with
    | ⟨0, _⟩ =>
      have e₁ := S₁.zero 0 ls (fun p => zden (asmZ rp₁) ε₁ ![] γ₁ (ps₁ p))
        (fun f => zden (asmZ rp₁) ε₁ ![] γ₁ (fds₁ f)) (fun f => zden (asmZ rp₁) ε₁ ![] γ₁ (recFds₁ f))
      have e₂ := S₂.zero 0 ls (fun p => zden (asmZ rp₂) ε₂ ![] γ₂ (ps₁ p))
        (fun f => zden (asmZ rp₂) ε₂ ![] γ₂ (fds₁ f)) (fun f => zden (asmZ rp₂) ε₂ ![] γ₂ (recFds₁ f))
      simp only [witH, tmH, zden, R.ind, R.ctor]
      erw [e₁, e₂, natRel_app (numeral_mem_natSet 0) (numeral_mem_natSet 0), if_pos rfl]
      exact mem_singleton.mpr rfl
    | ⟨1, _⟩ =>
      have hr := (hrec ⟨0, Nat.zero_lt_one⟩)
      have hr1 := hr.2.1.mem
      have hr2 := hr.2.2.mem
      have hrR := hr.1.2
      simp! [RecField.instantiatedType, RecField.instantiatedIndices,
        RecField.instantiatedTelescope, Ctx.pi, natSuccCtor, S₁.ind, S₂.ind, R.ind, natCode,
        fst_mkCode, witH, tmH] at hr1 hr2 hrR
      change _ ∈ fst (mkCode _ _) at hr1 hr2
      rw [fst_mkCode] at hr1 hr2
      rw [natRel_app hr1 hr2] at hrR
      split_ifs at hrR with he
      swap
      · exact absurd hrR (notMem_empty _)
      have e₁ := S₁.succ 0 ls (fun p => zden (asmZ rp₁) ε₁ ![] γ₁ (ps₁ p))
        (fun f => zden (asmZ rp₁) ε₁ ![] γ₁ (fds₁ f)) (fun f => zden (asmZ rp₁) ε₁ ![] γ₁ (recFds₁ f))
      have e₂ := S₂.succ 0 ls (fun p => zden (asmZ rp₂) ε₂ ![] γ₂ (ps₁ p))
        (fun f => zden (asmZ rp₂) ε₂ ![] γ₂ (fds₁ f)) (fun f => zden (asmZ rp₂) ε₂ ![] γ₂ (recFds₁ f))
      simp only [witH, tmH, zden, R.ind, R.ctor]
      erw [e₁, e₂]
      have he' : zden (asmZ rp₁) ε₁ ![] γ₁ (recFds₁ ⟨0, Nat.zero_lt_one⟩) =
          zden (asmZ rp₂) ε₂ ![] γ₂ (recFds₁ ⟨0, Nat.zero_lt_one⟩) := he
      simp only [succZ]
      rw [natRel_app (numeral_mem_natSet _) (numeral_mem_natSet _), he', if_pos rfl]
      exact mem_singleton.mpr rfl
  recr := by
    intro n γ₁ γ₂ ρ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    obtain rfl := Fin.eq_zero s
    have hj1 := hmaj.2.1.mem
    have hj2 := hmaj.2.2.mem
    change zden _ ε₁ ![] γ₁ maj₁ ∈ fst (ε₁ _) at hj1
    change zden _ ε₂ ![] γ₂ maj₁ ∈ fst (ε₂ _) at hj2
    rw [S₁.ind, natCode, fst_mkCode] at hj1
    rw [S₂.ind, natCode, fst_mkCode] at hj2
    obtain ⟨m, hm⟩ := mem_natSet.mp hj1
    have hj := hmaj.1.2
    simp only [witH, tmH, R.ind] at hj
    rw [natRel_app hj1 hj2] at hj
    split_ifs at hj with he
    swap
    · exact absurd hj (notMem_empty _)
    have hR0 : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₁ = ∅ := mem_singleton.mp hj
    have h1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₁ = SetModel.numeral m := hm.symm
    have h2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₁ = SetModel.numeral m := he.symm.trans h1
    have e₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₂ = SetModel.numeral m :=
      hmaj.2.1.eq.symm.trans h1
    obtain ⟨-, -, key⟩ := nat_minors_key S₁ S₂ R hmins m
    refine ⟨?_, ?_⟩
    · simp only [tmH]
      rw [R.recr _ _ _ _ _ _ _ _ m (by simp only [fst_pair]; exact h1),
        R.recr _ _ _ _ _ _ _ _ m (by simp only [fst_pair]; exact e₁)]
      simp only [(hmins 0 0).1.1, (hmins 0 0).2.1.eq, (hmins 0 0).2.2.eq, (hmins 0 1).1.1,
        (hmins 0 1).2.1.eq, (hmins 0 1).2.2.eq]
    · simp only [witH, tmH]
      rw [R.recr _ _ _ _ _ _ _ _ m (by simp only [fst_pair]; exact h1)]
      natsimp
      simp only [h1, h2, hR0, S₁.recr, S₂.recr]
      exact key
  iota := by
    intro n γ₁ γ₂ ρ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    obtain rfl := Fin.eq_zero s
    have key := nat_minors_key S₁ S₂ R hmins
    match c with
    | ⟨0, _⟩ =>
      obtain ⟨-, -, k0⟩ := key 0
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH]
        rw [R.recr _ _ _ _ _ _ _ _ 0 (by simp only [fst_pair, zden]; erw [S₁.zero])]
        natsimp
      · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
        rw [R.recr _ _ _ _ _ _ _ _ 0 (by simp only [fst_pair, zden]; erw [S₁.zero])]
        natsimp
        simp only [S₁.zero, S₂.zero, R.ctor]
        erw [S₁.recr 0 ls l _ _ _ _ 0, S₂.recr 0 ls l _ _ _ _ 0]
        simp only [natRecR, natRecZ, snd_pair] at k0
        exact k0
    | ⟨1, _⟩ =>
      have hr := hrec ⟨0, Nat.zero_lt_one⟩
      have hr1 := hr.2.1.mem
      have hr2 := hr.2.2.mem
      have hrR := hr.1.2
      simp! [RecField.instantiatedType, RecField.instantiatedIndices,
        RecField.instantiatedTelescope, Ctx.pi, natSuccCtor, S₁.ind, S₂.ind, R.ind, natCode,
        fst_mkCode, witH, tmH] at hr1 hr2 hrR
      change _ ∈ fst (mkCode _ _) at hr1 hr2
      rw [fst_mkCode] at hr1 hr2
      rw [natRel_app hr1 hr2] at hrR
      split_ifs at hrR with he
      swap
      · exact absurd hrR (notMem_empty _)
      have hR0 := mem_singleton.mp hrR
      obtain ⟨k, hk⟩ := mem_natSet.mp hr1
      have hk2 := he.symm.trans hk.symm
      obtain ⟨-, -, kk⟩ := key (k + 1)
      have hk₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (recFds ⟨0, Nat.zero_lt_one⟩) =
          SetModel.numeral k := hk.symm
      have hk₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (recFds ⟨0, Nat.zero_lt_one⟩) =
          SetModel.numeral k := hk2
      have hkR : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (recFds ⟨0, Nat.zero_lt_one⟩) = ∅ := hR0
      have hc₁ : ∀ vps vfds, ε₁ (.ctor η 0 1 ls vps vfds
          (fun x => zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (recFds x))) = SetModel.numeral (k + 1) := by
        intro vps vfds
        erw [S₁.succ]
        rw [succZ, hk₁, natOf_numeral]
      have hc₂ : ∀ vps vfds, ε₂ (.ctor η 0 1 ls vps vfds
          (fun x => zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (recFds x))) = SetModel.numeral (k + 1) := by
        intro vps vfds
        erw [S₂.succ]
        rw [succZ, hk₂, natOf_numeral]
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH]
        natsimp
        rw [R.recr _ _ _ _ _ _ _ _ (k + 1) (by simp only [fst_pair]; exact hc₁ _ _)]
        simp! [Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH, Ctx.lam, Expr.applyBound,
          natSuccCtor_recursive]
        natsimp
        rw [R.recr _ _ _ _ _ _ _ _ k (by simp only [fst_pair]; exact hk₁)]
        erw [hk₁, hk₂, hkR, S₁.recr, S₂.recr]
      · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
        natsimp
        rw [R.recr _ _ _ _ _ _ _ _ (k + 1) (by simp only [fst_pair]; exact hc₁ _ _)]
        rw [hc₁, hc₂, R.ctor, S₁.recr, S₂.recr]
        exact kk
  etaStruct := by
    intro n γ₁ γ₂ ρ s c ps is maj h hps hmaj
    have e := congrArg Fin.val ((h.ctor_unique ⟨0, Nat.zero_lt_two⟩).trans (h.ctor_unique ⟨1, Nat.one_lt_two⟩).symm)
    exact absurd e (by simp)

end NaturalModel.Asm
