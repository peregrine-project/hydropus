import NaturalModel.RelAsmFib

open Metalean.OldSet

/-!
# A mutual block: `Even`/`Odd` in the model of relational assemblies

`eoBlock`: the mutual block with two sorts `Even` (sort `0`) and `Odd` (sort `1`) and
constructors `zeroE : Even`, `succE : Odd → Even`, `succO : Even → Odd`. The recursive fields
target the other sort, so the recursor of either sort takes both motives and all three minor
premises. It is the first block with more than one sort treated here.

The carriers are the even and the odd numerals (`eoSet 0`, `eoSet 1`), the constructors act as
`0` and the successor, and the relational W-types are the identity relations (`eoRel`). The
recursor (`eoRecZ`) and its relational counterpart (`eoRecR`) are defined by recursion on the
numeral, choosing the minor premise by parity; `eoRecR_mem` proves typing and relatedness by a
simultaneous induction over the two sorts.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel NaturalModel.ZSem NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-! ## The block -/

@[reducible] def eoZeroSig : CtorSig 2 where
  nfields := 0
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

@[reducible] def eoSuccSig (t : Fin 2) : CtorSig 2 where
  nfields := 0
  nrecFields := 1
  recursiveArity _ := 0
  recursiveTarget _ := t

@[reducible] def eoSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 2
  nindices _ := 0
  nctors
    | 0 => 2
    | 1 => 1
  ctors
    | 0, 0 => eoZeroSig
    | 0, 1 => eoSuccSig 1
    | 1, 0 => eoSuccSig 0

def eoZeroCtor : Ctor ζ eoSig 0 eoZeroSig where
  ordinary f := ![] f
  recursive f := ![] f
  targetIndices i := ![] i

def eoSuccCtor (s t : Fin 2) : Ctor ζ eoSig s (eoSuccSig t) where
  ordinary f := ![] f
  recursive _ := ⟨.nil, fun i => ![] i⟩
  targetIndices i := ![] i

@[simp] theorem eoSuccCtor_recursive (s t : Fin 2) (f : Fin 1) :
    (eoSuccCtor (ζ := ζ) s t).recursive f = ⟨.nil, fun i => ![] i⟩ := rfl

/-- `mutual inductive Even | zeroE | succE (o : Odd), Odd | succO (e : Even)`. -/
@[reducible] def eoBlock : Inductive ζ eoSig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors
    | 0, 0 => eoZeroCtor
    | 0, 1 => eoSuccCtor 0 1
    | 1, 0 => eoSuccCtor 1 0

/-! ## Carriers, relations, recursors -/

/-- The numerals of parity `p`. -/
noncomputable def eoSet (p : Fin 2) : ZFSet.{u} :=
  range fun k : ℕ => SetModel.numeral.{u} (2 * k + p.val)

theorem mem_eoSet {p : Fin 2} {z : ZFSet.{u}} :
    z ∈ eoSet p ↔ ∃ m : ℕ, m % 2 = p.val ∧ SetModel.numeral m = z := by
  rw [eoSet, mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨2 * k + p.val, by omega, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m / 2, by congr 1; omega⟩

theorem numeral_mem_eoSet {p : Fin 2} {m : ℕ} (h : m % 2 = p.val) :
    SetModel.numeral.{u} m ∈ eoSet p := mem_eoSet.mpr ⟨m, h, rfl⟩

theorem eoSet_mem_sort (p : Fin 2) : eoSet.{u} p ∈ S_ 1 := by
  have : Countable (Shrink.{u} ℕ) := Countable.of_equiv _ (equivShrink _)
  exact range_mem_type (lt_of_le_of_lt Cardinal.mk_le_aleph0
    (Cardinal.inaccessible_isInaccessible.{u} 0).aleph0_lt) fun n => SetModel.numeral_mem_type 0 _

/-- The assembly of the sort `p`, with realizer `enc m` for the numeral `m`. -/
noncomputable def eoCode (p : Fin 2) (enc : ℕ → LBTerm) : ZFSet.{u} :=
  mkCode (eoSet p) fun z v => ∃ m : ℕ, z = SetModel.numeral m ∧ v = enc m

theorem eoCode_mem (p : Fin 2) (enc : ℕ → LBTerm) : eoCode.{u} p enc ∈ V.{u} 1 :=
  mkCode_mem (eoSet_mem_sort p) _

open Classical in
/-- The identity relation on the sort `p`. -/
noncomputable def eoRel (p : Fin 2) : ZFSet.{u} :=
  Aczel.lam (eoSet p) fun x => Aczel.lam (eoSet p) fun y => if x = y then {∅} else ∅

open Classical in
theorem eoRel_app {p : Fin 2} {x y : ZFSet.{u}} (hx : x ∈ eoSet p) (hy : y ∈ eoSet p) :
    Aczel.app (Aczel.app (eoRel.{u} p) x) y = if x = y then {∅} else ∅ := by
  rw [eoRel, Aczel.app_lam hx, Aczel.app_lam hy]

theorem eoRel_mem (p : Fin 2) : eoRel.{u} p ∈ SetModel.relSet 1 (eoSet p) (eoSet p) := by
  classical
  refine aczel_lam_mem_pi fun _ _ => aczel_lam_mem_pi fun _ _ => ?_
  split_ifs
  · exact singleton_mem_type empty_mem_type
  · exact empty_mem_type

theorem eoRel_refl {p : Fin 2} {m : ℕ} (h : m % 2 = p.val) :
    (∅ : ZFSet.{u}) ∈ Aczel.app (Aczel.app (eoRel.{u} p) (SetModel.numeral m)) (SetModel.numeral m) := by
  classical
  rw [eoRel_app (numeral_mem_eoSet h) (numeral_mem_eoSet h), if_pos rfl]
  exact mem_singleton.mpr rfl

/-- The recursor of the block on numerals, with the minor premises `m00` (`zeroE`), `m01`
(`succE`, applied to an odd predecessor) and `m10` (`succO`, applied to an even predecessor). -/
noncomputable def eoRecZ (m00 m01 m10 : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => m00
  | m + 1 => Aczel.app (Aczel.app (if m % 2 = 0 then m10 else m01) (SetModel.numeral m))
      (eoRecZ m00 m01 m10 m)

/-- The relational recursor, from the triples of the minor premises. -/
noncomputable def eoRecR (T00 T01 T10 : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => snd T00
  | m + 1 => Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
      (snd (if m % 2 = 0 then T10 else T01)) (SetModel.numeral m)) (SetModel.numeral m)) ∅)
      (eoRecZ (fst (fst T00)) (fst (fst T01)) (fst (fst T10)) m))
      (eoRecZ (snd (fst T00)) (snd (fst T01)) (snd (fst T10)) m)) (eoRecR T00 T01 T10 m)

/-- The value condition of the recursor at the numeral `m` for the motive values `M₁`, `M₂` and
the relational motive `W`. -/
def EORec (M₁ M₂ W : ZFSet.{u}) (r₁ r₂ rR : ℕ → ZFSet.{u}) (m : ℕ) : Prop :=
  r₁ m ∈ fst (Aczel.app M₁ (SetModel.numeral m)) ∧ r₂ m ∈ fst (Aczel.app M₂ (SetModel.numeral m)) ∧
    rR m ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app W (SetModel.numeral m))
      (SetModel.numeral m)) ∅) (r₁ m)) (r₂ m)

/-- **The relational recursor of the mutual block**: typing and relatedness at every numeral, at
the motive of its parity, by a simultaneous induction over the two sorts. -/
theorem eoRecR_mem {E₁ E₂ WE O₁ O₂ WO m00₁ m01₁ m10₁ m00₂ m01₂ m10₂ w00 w01 w10 : ZFSet.{u}}
    (h0₁ : m00₁ ∈ fst (Aczel.app E₁ (SetModel.numeral 0)))
    (h0₂ : m00₂ ∈ fst (Aczel.app E₂ (SetModel.numeral 0)))
    (h0R : w00 ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app WE (SetModel.numeral 0))
      (SetModel.numeral 0)) ∅) m00₁) m00₂)
    (hE : ∀ m, m % 2 = 1 → ∀ y₁ y₂ w, y₁ ∈ fst (Aczel.app O₁ (SetModel.numeral m)) →
      y₂ ∈ fst (Aczel.app O₂ (SetModel.numeral m)) →
      w ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app WO (SetModel.numeral m))
        (SetModel.numeral m)) ∅) y₁) y₂ →
      Aczel.app (Aczel.app m01₁ (SetModel.numeral m)) y₁ ∈
          fst (Aczel.app E₁ (SetModel.numeral (m + 1))) ∧
        Aczel.app (Aczel.app m01₂ (SetModel.numeral m)) y₂ ∈
          fst (Aczel.app E₂ (SetModel.numeral (m + 1))) ∧
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app w01 (SetModel.numeral m))
          (SetModel.numeral m)) ∅) y₁) y₂) w ∈
          Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app WE (SetModel.numeral (m + 1)))
            (SetModel.numeral (m + 1))) ∅) (Aczel.app (Aczel.app m01₁ (SetModel.numeral m)) y₁))
            (Aczel.app (Aczel.app m01₂ (SetModel.numeral m)) y₂))
    (hO : ∀ m, m % 2 = 0 → ∀ y₁ y₂ w, y₁ ∈ fst (Aczel.app E₁ (SetModel.numeral m)) →
      y₂ ∈ fst (Aczel.app E₂ (SetModel.numeral m)) →
      w ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app WE (SetModel.numeral m))
        (SetModel.numeral m)) ∅) y₁) y₂ →
      Aczel.app (Aczel.app m10₁ (SetModel.numeral m)) y₁ ∈
          fst (Aczel.app O₁ (SetModel.numeral (m + 1))) ∧
        Aczel.app (Aczel.app m10₂ (SetModel.numeral m)) y₂ ∈
          fst (Aczel.app O₂ (SetModel.numeral (m + 1))) ∧
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app w10 (SetModel.numeral m))
          (SetModel.numeral m)) ∅) y₁) y₂) w ∈
          Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app WO (SetModel.numeral (m + 1)))
            (SetModel.numeral (m + 1))) ∅) (Aczel.app (Aczel.app m10₁ (SetModel.numeral m)) y₁))
            (Aczel.app (Aczel.app m10₂ (SetModel.numeral m)) y₂)) :
    ∀ k, EORec E₁ E₂ WE (eoRecZ m00₁ m01₁ m10₁) (eoRecZ m00₂ m01₂ m10₂)
        (eoRecR (pair (pair m00₁ m00₂) w00) (pair (pair m01₁ m01₂) w01) (pair (pair m10₁ m10₂) w10))
        (2 * k) ∧
      EORec O₁ O₂ WO (eoRecZ m00₁ m01₁ m10₁) (eoRecZ m00₂ m01₂ m10₂)
        (eoRecR (pair (pair m00₁ m00₂) w00) (pair (pair m01₁ m01₂) w01) (pair (pair m10₁ m10₂) w10))
        (2 * k + 1) := by
  have stepO : ∀ m, m % 2 = 0 →
      EORec E₁ E₂ WE (eoRecZ m00₁ m01₁ m10₁) (eoRecZ m00₂ m01₂ m10₂)
        (eoRecR (pair (pair m00₁ m00₂) w00) (pair (pair m01₁ m01₂) w01) (pair (pair m10₁ m10₂) w10)) m →
      EORec O₁ O₂ WO (eoRecZ m00₁ m01₁ m10₁) (eoRecZ m00₂ m01₂ m10₂)
        (eoRecR (pair (pair m00₁ m00₂) w00) (pair (pair m01₁ m01₂) w01) (pair (pair m10₁ m10₂) w10))
        (m + 1) := by
    intro m hm ⟨i₁, i₂, iR⟩
    have := hO m hm _ _ _ i₁ i₂ iR
    simpa only [EORec, eoRecZ, eoRecR, hm, if_true, fst_pair, snd_pair] using this
  have stepE : ∀ m, m % 2 = 1 →
      EORec O₁ O₂ WO (eoRecZ m00₁ m01₁ m10₁) (eoRecZ m00₂ m01₂ m10₂)
        (eoRecR (pair (pair m00₁ m00₂) w00) (pair (pair m01₁ m01₂) w01) (pair (pair m10₁ m10₂) w10)) m →
      EORec E₁ E₂ WE (eoRecZ m00₁ m01₁ m10₁) (eoRecZ m00₂ m01₂ m10₂)
        (eoRecR (pair (pair m00₁ m00₂) w00) (pair (pair m01₁ m01₂) w01) (pair (pair m10₁ m10₂) w10))
        (m + 1) := by
    intro m hm ⟨i₁, i₂, iR⟩
    have := hE m hm _ _ _ i₁ i₂ iR
    have hm' : ¬ (m % 2 = 0) := by omega
    simpa only [EORec, eoRecZ, eoRecR, hm', if_false, fst_pair, snd_pair] using this
  intro k
  induction k with
  | zero =>
    have q0 : EORec E₁ E₂ WE (eoRecZ m00₁ m01₁ m10₁) (eoRecZ m00₂ m01₂ m10₂)
        (eoRecR (pair (pair m00₁ m00₂) w00) (pair (pair m01₁ m01₂) w01) (pair (pair m10₁ m10₂) w10))
        0 := ⟨h0₁, h0₂, by simpa only [eoRecR, eoRecZ, snd_pair] using h0R⟩
    exact ⟨q0, stepO 0 rfl q0⟩
  | succ k ih =>
    have q : EORec E₁ E₂ WE (eoRecZ m00₁ m01₁ m10₁) (eoRecZ m00₂ m01₂ m10₂)
        (eoRecR (pair (pair m00₁ m00₂) w00) (pair (pair m01₁ m01₂) w01) (pair (pair m10₁ m10₂) w10))
        (2 * (k + 1)) := by
      have := stepE (2 * k + 1) (by omega) ih.2
      rwa [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at this
    refine ⟨q, ?_⟩
    exact stepO (2 * (k + 1)) (by omega) q

/-- Unfolding of the telescopes of `eoBlock`. -/
syntax "eosimp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| eosimp $[$loc]?) => `(tactic| simp! [Inductive.caseFnType, Inductive.caseTele,
      Inductive.caseType, Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary,
      CtorSig.caseRecursive, Ctor.targetIndex, eoZeroCtor, eoSuccCtor, Ctor.fieldTele,
      Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
      Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams,
      RecField.instantiatedType, Ctor.ihType, RecField.ihType, Ctx.pi,
      RecField.instantiatedIndices, RecField.instantiatedTelescope, Ctor.ihTypeWith,
      CtorSig.fieldOrdinary, CtorSig.fieldRecursive, zden, zden_wk, Fin.snoc_last,
      snoc_natAdd0, snoc_snoc_natAdd, snoc_snoc_natAdd0, eoSuccCtor_recursive] $[$loc]?)

/-! ## The atoms -/

/-- The atoms of an `Even`/`Odd` head in an assembly model. -/
structure AsmEOAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive eoSig))
    (enc : ℕ → LBTerm) : Prop where
  ind : ∀ s ls vps vis, ε (.ind η s ls vps vis) = eoCode s enc
  zero : ∀ (h : 0 < eoSig.nctors 0) ls vps vfds vrec,
    ε (.ctor η 0 ⟨0, h⟩ ls vps vfds vrec) = SetModel.numeral 0
  succE : ∀ (h : 1 < eoSig.nctors 0) ls vps vfds vrec,
    ε (.ctor η 0 ⟨1, h⟩ ls vps vfds vrec) = succZ (vrec ⟨0, Nat.zero_lt_one⟩)
  succO : ∀ (h : 0 < eoSig.nctors 1) ls vps vfds vrec,
    ε (.ctor η 1 ⟨0, h⟩ ls vps vfds vrec) = succZ (vrec ⟨0, Nat.zero_lt_one⟩)
  recr : ∀ s ls l vps vms vmins vis (m : ℕ),
    ε (.recr η s ls l vps vms vmins vis (SetModel.numeral m)) =
      eoRecZ (vmins 0 ⟨0, by decide⟩) (vmins 0 ⟨1, by decide⟩) (vmins 1 ⟨0, by decide⟩) m

/-- The relational atoms of an `Even`/`Odd` head. -/
structure RelEOAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive eoSig)) : Prop where
  ind : ∀ s ls ps is, εR (.ind η s ls ps is) = eoRel s
  ctor : ∀ s c ls ps fds recs, εR (.ctor η s c ls ps fds recs) = ∅
  recr : ∀ s ls l ps ms mins is maj (m : ℕ), fst (fst maj) = SetModel.numeral m →
    εR (.recr η s ls l ps ms mins is maj) =
      eoRecR (mins 0 ⟨0, by decide⟩) (mins 0 ⟨1, by decide⟩) (mins 1 ⟨0, by decide⟩) m

variable {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}}
  {η : Head ζ (.inductive eoSig)} {enc₁ enc₂ : ℕ → LBTerm}

theorem succZ_numeral (m : ℕ) : succZ (SetModel.numeral.{u} m) = SetModel.numeral (m + 1) := by
  rw [succZ, natOf_numeral]

/-- The minor premise succE (sort 0, constructor 1, recursive field in sort 1) at a numeral of
parity 1. -/
theorem eo_succE_key (S₁ : AsmEOAtoms ε₁ η enc₁) (S₂ : AsmEOAtoms ε₂ η enc₂)
    (R : RelEOAtoms εR η) {ls : Fin 0 → Level 0} {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
    {ps₁ : Fin eoSig.nparams → Expr ζ 0 n} {ms₁ : Fin eoSig.nsorts → Expr ζ 0 n} {m₁ m₂ : Expr ζ 0 n}
    (hm : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ m₁ m₂
      ((eoBlock (ζ := ζ)).caseFnType η ls ps₁ ms₁ 0 ⟨1, by decide⟩)) :
    ∀ m, m % 2 = 1 → ∀ y₁ y₂ w, y₁ ∈ fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 1)) (SetModel.numeral m)) →
      y₂ ∈ fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 1)) (SetModel.numeral m)) →
      w ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
        (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 1)) (SetModel.numeral m))
        (SetModel.numeral m)) ∅) y₁) y₂ →
      Aczel.app (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ m₁) (SetModel.numeral m)) y₁ ∈
          fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (SetModel.numeral (m + 1))) ∧
        Aczel.app (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ m₁) (SetModel.numeral m)) y₂ ∈
          fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (SetModel.numeral (m + 1))) ∧
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ m₁) (SetModel.numeral m))
          (SetModel.numeral m)) ∅) y₁) y₂) w ∈
          Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
            (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 0)) (SetModel.numeral (m + 1)))
            (SetModel.numeral (m + 1))) ∅)
            (Aczel.app (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ m₁) (SetModel.numeral m)) y₁))
            (Aczel.app (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ m₁) (SetModel.numeral m)) y₂) := by
  intro m hpar y₁ y₂ w hy₁ hy₂ hw
  have hm1t₁ : zden (asmZ rp₁) ε₁ ![] γ₁ m₁ ∈
      (asmZ rp₁).car (zden (asmZ rp₁) ε₁ ![] γ₁ (.forallE _ _)) := hm.2.1.mem
  have hm1t₂ : zden (asmZ rp₂) ε₂ ![] γ₂ m₁ ∈
      (asmZ rp₂).car (zden (asmZ rp₂) ε₂ ![] γ₂ (.forallE _ _)) := hm.2.2.mem
  have hm1R : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ m₁ ∈
      witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE _ _) (zden (asmZ rp₁) ε₁ ![] γ₁ m₁)
        (zden (asmZ rp₂) ε₂ ![] γ₂ m₁) := hm.1.2
  have c₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 1 ls vps vfds vrec) = succZ (vrec ⟨0, Nat.zero_lt_one⟩) :=
    fun vps vfds vrec => S₁.succE (by decide) ls vps vfds vrec
  have c₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 1 ls vps vfds vrec) = succZ (vrec ⟨0, Nat.zero_lt_one⟩) :=
    fun vps vfds vrec => S₂.succE (by decide) ls vps vfds vrec
  have k1 := rwitH_forallE_app hm1t₁ hm1t₂ hm1R (a₁ := SetModel.numeral m)
    (a₂ := SetModel.numeral m) (w := ∅)
    (by eosimp; change _ ∈ fst (ε₁ _); rw [S₁.ind, eoCode, fst_mkCode]; exact numeral_mem_eoSet hpar)
    (by eosimp; change _ ∈ fst (ε₂ _); rw [S₂.ind, eoCode, fst_mkCode]; exact numeral_mem_eoSet hpar)
    (by
      eosimp
      simp only [witH, tmH, R.ind]
      exact eoRel_refl hpar)
  have a₁ := car_app_forallE hm1t₁ (x := SetModel.numeral m)
    (by eosimp; change _ ∈ fst (ε₁ _); rw [S₁.ind, eoCode, fst_mkCode]; exact numeral_mem_eoSet hpar)
  have a₂ := car_app_forallE hm1t₂ (x := SetModel.numeral m)
    (by eosimp; change _ ∈ fst (ε₂ _); rw [S₂.ind, eoCode, fst_mkCode]; exact numeral_mem_eoSet hpar)
  have b₁ := car_app_forallE a₁ (x := y₁) (by eosimp; simpa using hy₁)
  have b₂ := car_app_forallE a₂ (x := y₂) (by eosimp; simpa using hy₂)
  have k2 := rwitH_forallE_app a₁ a₂ k1 (a₁ := y₁) (a₂ := y₂) (w := w)
    (by eosimp; exact hy₁) (by eosimp; exact hy₂)
    (by eosimp; simpa [witH, tmH, tmH_wk, zden, snoc_natAdd0] using hw)
  eosimp at b₁ b₂ k2
  simp only [witH, tmH, tmH_wk, zden, c₁, c₂, R.ctor] at b₁ b₂ k2
  eosimp at b₁ b₂ k2
  simp only [succZ_numeral] at b₁ b₂ k2
  simp only [tmH_wk] at k2 ⊢; exact ⟨b₁, b₂, k2⟩

/-- The minor premise succO (sort 1, constructor 0, recursive field in sort 0) at a numeral of
parity 0. -/
theorem eo_succO_key (S₁ : AsmEOAtoms ε₁ η enc₁) (S₂ : AsmEOAtoms ε₂ η enc₂)
    (R : RelEOAtoms εR η) {ls : Fin 0 → Level 0} {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
    {ps₁ : Fin eoSig.nparams → Expr ζ 0 n} {ms₁ : Fin eoSig.nsorts → Expr ζ 0 n} {m₁ m₂ : Expr ζ 0 n}
    (hm : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ m₁ m₂
      ((eoBlock (ζ := ζ)).caseFnType η ls ps₁ ms₁ 1 ⟨0, by decide⟩)) :
    ∀ m, m % 2 = 0 → ∀ y₁ y₂ w, y₁ ∈ fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (SetModel.numeral m)) →
      y₂ ∈ fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (SetModel.numeral m)) →
      w ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
        (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 0)) (SetModel.numeral m))
        (SetModel.numeral m)) ∅) y₁) y₂ →
      Aczel.app (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ m₁) (SetModel.numeral m)) y₁ ∈
          fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 1)) (SetModel.numeral (m + 1))) ∧
        Aczel.app (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ m₁) (SetModel.numeral m)) y₂ ∈
          fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 1)) (SetModel.numeral (m + 1))) ∧
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ m₁) (SetModel.numeral m))
          (SetModel.numeral m)) ∅) y₁) y₂) w ∈
          Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
            (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 1)) (SetModel.numeral (m + 1)))
            (SetModel.numeral (m + 1))) ∅)
            (Aczel.app (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ m₁) (SetModel.numeral m)) y₁))
            (Aczel.app (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ m₁) (SetModel.numeral m)) y₂) := by
  intro m hpar y₁ y₂ w hy₁ hy₂ hw
  have hm1t₁ : zden (asmZ rp₁) ε₁ ![] γ₁ m₁ ∈
      (asmZ rp₁).car (zden (asmZ rp₁) ε₁ ![] γ₁ (.forallE _ _)) := hm.2.1.mem
  have hm1t₂ : zden (asmZ rp₂) ε₂ ![] γ₂ m₁ ∈
      (asmZ rp₂).car (zden (asmZ rp₂) ε₂ ![] γ₂ (.forallE _ _)) := hm.2.2.mem
  have hm1R : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ m₁ ∈
      witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE _ _) (zden (asmZ rp₁) ε₁ ![] γ₁ m₁)
        (zden (asmZ rp₂) ε₂ ![] γ₂ m₁) := hm.1.2
  have c₁ : ∀ vps vfds vrec, ε₁ (.ctor η 1 0 ls vps vfds vrec) = succZ (vrec ⟨0, Nat.zero_lt_one⟩) :=
    fun vps vfds vrec => S₁.succO (by decide) ls vps vfds vrec
  have c₂ : ∀ vps vfds vrec, ε₂ (.ctor η 1 0 ls vps vfds vrec) = succZ (vrec ⟨0, Nat.zero_lt_one⟩) :=
    fun vps vfds vrec => S₂.succO (by decide) ls vps vfds vrec
  have k1 := rwitH_forallE_app hm1t₁ hm1t₂ hm1R (a₁ := SetModel.numeral m)
    (a₂ := SetModel.numeral m) (w := ∅)
    (by eosimp; change _ ∈ fst (ε₁ _); rw [S₁.ind, eoCode, fst_mkCode]; exact numeral_mem_eoSet hpar)
    (by eosimp; change _ ∈ fst (ε₂ _); rw [S₂.ind, eoCode, fst_mkCode]; exact numeral_mem_eoSet hpar)
    (by
      eosimp
      simp only [witH, tmH, R.ind]
      exact eoRel_refl hpar)
  have a₁ := car_app_forallE hm1t₁ (x := SetModel.numeral m)
    (by eosimp; change _ ∈ fst (ε₁ _); rw [S₁.ind, eoCode, fst_mkCode]; exact numeral_mem_eoSet hpar)
  have a₂ := car_app_forallE hm1t₂ (x := SetModel.numeral m)
    (by eosimp; change _ ∈ fst (ε₂ _); rw [S₂.ind, eoCode, fst_mkCode]; exact numeral_mem_eoSet hpar)
  have b₁ := car_app_forallE a₁ (x := y₁) (by eosimp; simpa using hy₁)
  have b₂ := car_app_forallE a₂ (x := y₂) (by eosimp; simpa using hy₂)
  have k2 := rwitH_forallE_app a₁ a₂ k1 (a₁ := y₁) (a₂ := y₂) (w := w)
    (by eosimp; exact hy₁) (by eosimp; exact hy₂)
    (by eosimp; simpa [witH, tmH, tmH_wk, zden, snoc_natAdd0] using hw)
  eosimp at b₁ b₂ k2
  simp only [witH, tmH, tmH_wk, zden, c₁, c₂, R.ctor] at b₁ b₂ k2
  eosimp at b₁ b₂ k2
  simp only [succZ_numeral] at b₁ b₂ k2
  simp only [tmH_wk] at k2 ⊢; exact ⟨b₁, b₂, k2⟩


/-- The minor premises of the recursor give typing and relatedness at every numeral, at the
motive of its parity. -/
theorem eo_minors_key (S₁ : AsmEOAtoms ε₁ η enc₁) (S₂ : AsmEOAtoms ε₂ η enc₂)
    (R : RelEOAtoms εR η) {ls : Fin 0 → Level 0} {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
    {ps₁ : Fin eoSig.nparams → Expr ζ 0 n} {ms₁ : Fin eoSig.nsorts → Expr ζ 0 n}
    {mins₁ mins₂ : (s : Fin eoSig.nsorts) → Fin (eoSig.nctors s) → Expr ζ 0 n}
    (hmins : ∀ s c, HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ s c) (mins₂ s c)
      ((eoBlock (ζ := ζ)).caseFnType η ls ps₁ ms₁ s c)) (k : ℕ) :
    EORec (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0))
        (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 0))
        (eoRecZ (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨0, by decide⟩))
          (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨1, by decide⟩)) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 1 ⟨0, by decide⟩)))
        (eoRecZ (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨0, by decide⟩))
          (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨1, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 1 ⟨0, by decide⟩)))
        (eoRecR
          (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨0, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨0, by decide⟩)))
            (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 ⟨0, by decide⟩)))
          (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨1, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨1, by decide⟩)))
            (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 ⟨1, by decide⟩)))
          (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 1 ⟨0, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 1 ⟨0, by decide⟩)))
            (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 1 ⟨0, by decide⟩)))) (2 * k) ∧
      EORec (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 1)) (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 1))
        (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 1))
        (eoRecZ (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨0, by decide⟩))
          (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨1, by decide⟩)) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 1 ⟨0, by decide⟩)))
        (eoRecZ (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨0, by decide⟩))
          (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨1, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 1 ⟨0, by decide⟩)))
        (eoRecR
          (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨0, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨0, by decide⟩)))
            (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 ⟨0, by decide⟩)))
          (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨1, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨1, by decide⟩)))
            (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 ⟨1, by decide⟩)))
          (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 1 ⟨0, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 1 ⟨0, by decide⟩)))
            (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 1 ⟨0, by decide⟩)))) (2 * k + 1) := by
  have hm0R := (hmins 0 ⟨0, by decide⟩).1.2
  have hm0t₁ := (hmins 0 ⟨0, by decide⟩).2.1.mem
  have hm0t₂ := (hmins 0 ⟨0, by decide⟩).2.2.mem
  have z₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 0 ls vps vfds vrec) = SetModel.numeral 0 :=
    fun vps vfds vrec => S₁.zero (by decide) ls vps vfds vrec
  have z₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 0 ls vps vfds vrec) = SetModel.numeral 0 :=
    fun vps vfds vrec => S₂.zero (by decide) ls vps vfds vrec
  eosimp at hm0R hm0t₁ hm0t₂
  simp only [witH, tmH] at hm0R
  eosimp at hm0R
  simp only [z₁, z₂, R.ctor] at hm0R hm0t₁ hm0t₂
  exact eoRecR_mem hm0t₁ hm0t₂ hm0R (eo_succE_key S₁ S₂ R (hmins 0 ⟨1, by decide⟩))
    (eo_succO_key S₁ S₂ R (hmins 1 ⟨0, by decide⟩)) k

theorem relAsmIndRulesS_eo (S₁ : AsmEOAtoms ε₁ η enc₁) (S₂ : AsmEOAtoms ε₂ η enc₂)
    (R : RelEOAtoms εR η) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR (eoBlock (ζ := ζ)) η ls where
  ind := by
    intro n γ₁ γ₂ ρ s ps₁ ps₂ is₁ is₂ hps his
    refine ⟨by simp only [tmH, R.ind], ?_⟩
    simp only [witH, tmH, zden, S₁.ind, S₂.ind, R.ind]
    rw [show Level.eval ![] (InstLevel.inst ls (Level.succ Level.zero : Level 0)) = 1 from rfl,
      relAsmH_app_uR (eoCode_mem _ _) (eoCode_mem _ _)]
    simp only [eoCode, fst_mkCode]
    exact eoRel_mem s
  ctor := by
    intro n γ₁ γ₂ ρ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    refine ⟨by simp only [tmH, R.ctor], ?_⟩
    match s, c with
    | 0, ⟨0, h⟩ =>
      simp only [witH, tmH, zden, R.ind, R.ctor, S₁.zero, S₂.zero]
      exact eoRel_refl (p := 0) (m := 0) rfl
    | 0, ⟨1, h⟩ =>
      have hr := hrec ⟨0, Nat.zero_lt_one⟩
      have hr1 := hr.2.1.mem
      have hr2 := hr.2.2.mem
      have hrR := hr.1.2
      simp! [RecField.instantiatedType, RecField.instantiatedIndices,
        RecField.instantiatedTelescope, Ctx.pi, eoSuccCtor, S₁.ind, S₂.ind, R.ind, eoCode,
        fst_mkCode, witH, tmH] at hr1 hr2 hrR
      change _ ∈ fst (mkCode _ _) at hr1 hr2
      rw [fst_mkCode] at hr1 hr2
      rw [eoRel_app hr1 hr2] at hrR
      split_ifs at hrR with he
      swap
      · exact absurd hrR (notMem_empty _)
      obtain ⟨m, hm, hm'⟩ := mem_eoSet.mp hr1
      simp only [witH, tmH, zden, R.ind, R.ctor, S₁.succE, S₂.succE]
      have he' : zden (asmZ rp₁) ε₁ ![] γ₁ (recFds₁ ⟨0, Nat.zero_lt_one⟩) =
          zden (asmZ rp₂) ε₂ ![] γ₂ (recFds₁ ⟨0, Nat.zero_lt_one⟩) := he
      have hm'' : zden (asmZ rp₁) ε₁ ![] γ₁ (recFds₁ ⟨0, Nat.zero_lt_one⟩) = SetModel.numeral m :=
        hm'.symm
      erw [← he', hm'', succZ_numeral]
      exact eoRel_refl (by simp at hm; omega)
    | 1, ⟨0, h⟩ =>
      have hr := hrec ⟨0, Nat.zero_lt_one⟩
      have hr1 := hr.2.1.mem
      have hr2 := hr.2.2.mem
      have hrR := hr.1.2
      simp! [RecField.instantiatedType, RecField.instantiatedIndices,
        RecField.instantiatedTelescope, Ctx.pi, eoSuccCtor, S₁.ind, S₂.ind, R.ind, eoCode,
        fst_mkCode, witH, tmH] at hr1 hr2 hrR
      change _ ∈ fst (mkCode _ _) at hr1 hr2
      rw [fst_mkCode] at hr1 hr2
      rw [eoRel_app hr1 hr2] at hrR
      split_ifs at hrR with he
      swap
      · exact absurd hrR (notMem_empty _)
      obtain ⟨m, hm, hm'⟩ := mem_eoSet.mp hr1
      simp only [witH, tmH, zden, R.ind, R.ctor, S₁.succO, S₂.succO]
      have he' : zden (asmZ rp₁) ε₁ ![] γ₁ (recFds₁ ⟨0, Nat.zero_lt_one⟩) =
          zden (asmZ rp₂) ε₂ ![] γ₂ (recFds₁ ⟨0, Nat.zero_lt_one⟩) := he
      have hm'' : zden (asmZ rp₁) ε₁ ![] γ₁ (recFds₁ ⟨0, Nat.zero_lt_one⟩) = SetModel.numeral m :=
        hm'.symm
      erw [← he', hm'', succZ_numeral]
      exact eoRel_refl (by simp at hm; omega)
  recr := by
    intro n γ₁ γ₂ ρ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    have hj1 := hmaj.2.1.mem
    have hj2 := hmaj.2.2.mem
    change zden _ ε₁ ![] γ₁ maj₁ ∈ fst (ε₁ _) at hj1
    change zden _ ε₂ ![] γ₂ maj₁ ∈ fst (ε₂ _) at hj2
    rw [S₁.ind, eoCode, fst_mkCode] at hj1
    rw [S₂.ind, eoCode, fst_mkCode] at hj2
    obtain ⟨m, hm, hm'⟩ := mem_eoSet.mp hj1
    have hj := hmaj.1.2
    simp only [witH, tmH, R.ind] at hj
    rw [eoRel_app hj1 hj2] at hj
    split_ifs at hj with he
    swap
    · exact absurd hj (notMem_empty _)
    have hR0 : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₁ = ∅ := mem_singleton.mp hj
    have h1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₁ = SetModel.numeral m := hm'.symm
    have h2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₁ = SetModel.numeral m := he.symm.trans h1
    have e₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₂ = SetModel.numeral m :=
      hmaj.2.1.eq.symm.trans h1
    obtain ⟨kE, kO⟩ := eo_minors_key S₁ S₂ R hmins (m / 2)
    have keyT : ∀ t : Fin 2, m % 2 = t.val → EORec (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ t)) (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ t))
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ t))
          (eoRecZ (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨0, by decide⟩))
            (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨1, by decide⟩)) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 1 ⟨0, by decide⟩)))
          (eoRecZ (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨0, by decide⟩))
            (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨1, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 1 ⟨0, by decide⟩)))
          (eoRecR
            (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨0, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨0, by decide⟩)))
              (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 ⟨0, by decide⟩)))
            (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 ⟨1, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 ⟨1, by decide⟩)))
              (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 ⟨1, by decide⟩)))
            (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 1 ⟨0, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 1 ⟨0, by decide⟩)))
              (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 1 ⟨0, by decide⟩)))) m := by
      intro t ht
      match t, ht with
      | 0, ht =>
        have hm2 : m = 2 * (m / 2) := by simp at ht; omega
        rw [hm2]
        exact kE
      | 1, ht =>
        have hm2 : m = 2 * (m / 2) + 1 := by simp at ht; omega
        rw [hm2]
        exact kO
    obtain ⟨-, -, key⟩ := keyT s hm
    refine ⟨?_, ?_⟩
    · simp only [tmH]
      rw [R.recr _ _ _ _ _ _ _ _ m (by simp only [fst_pair]; exact h1),
        R.recr _ _ _ _ _ _ _ _ m (by simp only [fst_pair]; exact e₁)]
      simp only [(hmins 0 ⟨0, by decide⟩).1.1, (hmins 0 ⟨0, by decide⟩).2.1.eq,
        (hmins 0 ⟨0, by decide⟩).2.2.eq, (hmins 0 ⟨1, by decide⟩).1.1,
        (hmins 0 ⟨1, by decide⟩).2.1.eq, (hmins 0 ⟨1, by decide⟩).2.2.eq,
        (hmins 1 ⟨0, by decide⟩).1.1, (hmins 1 ⟨0, by decide⟩).2.1.eq,
        (hmins 1 ⟨0, by decide⟩).2.2.eq]
    · simp only [witH, tmH]
      rw [R.recr _ _ _ _ _ _ _ _ m (by simp only [fst_pair]; exact h1)]
      eosimp
      simp only [h1, h2, hR0, S₁.recr, S₂.recr]
      exact key
  iota := by
    intro n γ₁ γ₂ ρ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    have keyT : ∀ (m : ℕ) (t : Fin 2), m % 2 = t.val → EORec (zden (asmZ rp₁) ε₁ ![] γ₁ (ms t)) (zden (asmZ rp₂) ε₂ ![] γ₂ (ms t))
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms t))
          (eoRecZ (zden (asmZ rp₁) ε₁ ![] γ₁ (mins 0 ⟨0, by decide⟩))
            (zden (asmZ rp₁) ε₁ ![] γ₁ (mins 0 ⟨1, by decide⟩)) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins 1 ⟨0, by decide⟩)))
          (eoRecZ (zden (asmZ rp₂) ε₂ ![] γ₂ (mins 0 ⟨0, by decide⟩))
            (zden (asmZ rp₂) ε₂ ![] γ₂ (mins 0 ⟨1, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins 1 ⟨0, by decide⟩)))
          (eoRecR
            (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins 0 ⟨0, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins 0 ⟨0, by decide⟩)))
              (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins 0 ⟨0, by decide⟩)))
            (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins 0 ⟨1, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins 0 ⟨1, by decide⟩)))
              (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins 0 ⟨1, by decide⟩)))
            (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins 1 ⟨0, by decide⟩)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins 1 ⟨0, by decide⟩)))
              (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins 1 ⟨0, by decide⟩)))) m := by
      intro m t ht
      obtain ⟨kE, kO⟩ := eo_minors_key S₁ S₂ R hmins (m / 2)
      match t, ht with
      | 0, ht =>
        have hm2 : m = 2 * (m / 2) := by simp at ht; omega
        rw [hm2]
        exact kE
      | 1, ht =>
        have hm2 : m = 2 * (m / 2) + 1 := by simp at ht; omega
        rw [hm2]
        exact kO
    match s, c with
    | 0, ⟨0, h⟩ =>
      obtain ⟨-, -, k0⟩ := keyT 0 0 rfl
      have z₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 0 ls vps vfds vrec) = SetModel.numeral 0 :=
        fun vps vfds vrec => S₁.zero (by decide) ls vps vfds vrec
      have z₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 0 ls vps vfds vrec) = SetModel.numeral 0 :=
        fun vps vfds vrec => S₂.zero (by decide) ls vps vfds vrec
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH]
        rw [R.recr _ _ _ _ _ _ _ _ 0 (by simp only [fst_pair, zden]; exact S₁.zero _ _ _ _ _)]
        eosimp
      · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
        rw [R.recr _ _ _ _ _ _ _ _ 0 (by simp only [fst_pair, zden]; exact S₁.zero _ _ _ _ _)]
        eosimp
        simp only [z₁, z₂, R.ctor]
        erw [S₁.recr 0 ls l _ _ _ _ 0, S₂.recr 0 ls l _ _ _ _ 0]
        simp only [EORec, eoRecR, eoRecZ, snd_pair] at k0
        exact k0
    | 0, ⟨1, h⟩ =>
      have hr := hrec ⟨0, Nat.zero_lt_one⟩
      have hr1 := hr.2.1.mem
      have hr2 := hr.2.2.mem
      have hrR := hr.1.2
      simp! [RecField.instantiatedType, RecField.instantiatedIndices,
        RecField.instantiatedTelescope, Ctx.pi, eoSuccCtor, S₁.ind, S₂.ind, R.ind, eoCode,
        fst_mkCode, witH, tmH] at hr1 hr2 hrR
      change _ ∈ fst (mkCode _ _) at hr1 hr2
      rw [fst_mkCode] at hr1 hr2
      rw [eoRel_app hr1 hr2] at hrR
      split_ifs at hrR with he
      swap
      · exact absurd hrR (notMem_empty _)
      have hR0 := mem_singleton.mp hrR
      obtain ⟨k, hkp, hk⟩ := mem_eoSet.mp hr1
      have hkp' : k % 2 = 1 := by simpa using hkp
      have hk2 := he.symm.trans hk.symm
      obtain ⟨-, -, kk⟩ := keyT (k + 1) 0 (by simp; omega)
      have hk₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (recFds ⟨0, Nat.zero_lt_one⟩) =
          SetModel.numeral k := hk.symm
      have hk₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (recFds ⟨0, Nat.zero_lt_one⟩) =
          SetModel.numeral k := hk2
      have hkR : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (recFds ⟨0, Nat.zero_lt_one⟩) = ∅ := hR0
      have hc₁ : ∀ vps vfds, ε₁ (.ctor η 0 1 ls vps vfds
          (fun x => zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (recFds x))) = SetModel.numeral (k + 1) := by
        intro vps vfds
        erw [S₁.succE]
        rw [hk₁, succZ_numeral]
      have hc₂ : ∀ vps vfds, ε₂ (.ctor η 0 1 ls vps vfds
          (fun x => zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (recFds x))) = SetModel.numeral (k + 1) := by
        intro vps vfds
        erw [S₂.succE]
        rw [hk₂, succZ_numeral]
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH]
        rw [R.recr _ _ _ _ _ _ _ _ (k + 1) (by simp only [fst_pair]; exact hc₁ _ _)]
        unfold Inductive.iotaIHs RecField.iotaIH
        simp! [Ctx.lam, Expr.applyBound, eoSuccCtor_recursive]
        eosimp
        rw [R.recr _ _ _ _ _ _ _ _ k (by simp only [fst_pair]; exact hk₁)]
        erw [hk₁, hk₂, hkR, S₁.recr, S₂.recr]
        simp only [eoRecR, eoRecZ, hkp', fst_pair, snd_pair, one_ne_zero, ↓reduceIte]
        rfl
      · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
        eosimp
        rw [R.recr _ _ _ _ _ _ _ _ (k + 1) (by simp only [fst_pair]; exact hc₁ _ _)]
        rw [hc₁, hc₂, R.ctor, S₁.recr, S₂.recr]
        exact kk
    | 1, ⟨0, h⟩ =>
      have hr := hrec ⟨0, Nat.zero_lt_one⟩
      have hr1 := hr.2.1.mem
      have hr2 := hr.2.2.mem
      have hrR := hr.1.2
      simp! [RecField.instantiatedType, RecField.instantiatedIndices,
        RecField.instantiatedTelescope, Ctx.pi, eoSuccCtor, S₁.ind, S₂.ind, R.ind, eoCode,
        fst_mkCode, witH, tmH] at hr1 hr2 hrR
      change _ ∈ fst (mkCode _ _) at hr1 hr2
      rw [fst_mkCode] at hr1 hr2
      rw [eoRel_app hr1 hr2] at hrR
      split_ifs at hrR with he
      swap
      · exact absurd hrR (notMem_empty _)
      have hR0 := mem_singleton.mp hrR
      obtain ⟨k, hkp, hk⟩ := mem_eoSet.mp hr1
      have hkp' : k % 2 = 0 := by simpa using hkp
      have hk2 := he.symm.trans hk.symm
      obtain ⟨-, -, kk⟩ := keyT (k + 1) 1 (by simp; omega)
      have hk₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (recFds ⟨0, Nat.zero_lt_one⟩) =
          SetModel.numeral k := hk.symm
      have hk₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (recFds ⟨0, Nat.zero_lt_one⟩) =
          SetModel.numeral k := hk2
      have hkR : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (recFds ⟨0, Nat.zero_lt_one⟩) = ∅ := hR0
      have hc₁ : ∀ vps vfds, ε₁ (.ctor η 1 0 ls vps vfds
          (fun x => zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (recFds x))) = SetModel.numeral (k + 1) := by
        intro vps vfds
        erw [S₁.succO]
        rw [hk₁, succZ_numeral]
      have hc₂ : ∀ vps vfds, ε₂ (.ctor η 1 0 ls vps vfds
          (fun x => zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (recFds x))) = SetModel.numeral (k + 1) := by
        intro vps vfds
        erw [S₂.succO]
        rw [hk₂, succZ_numeral]
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH]
        rw [R.recr _ _ _ _ _ _ _ _ (k + 1) (by simp only [fst_pair]; exact hc₁ _ _)]
        unfold Inductive.iotaIHs RecField.iotaIH
        simp! [Ctx.lam, Expr.applyBound, eoSuccCtor_recursive]
        eosimp
        rw [R.recr _ _ _ _ _ _ _ _ k (by simp only [fst_pair]; exact hk₁)]
        erw [hk₁, hk₂, hkR, S₁.recr, S₂.recr]
        simp only [eoRecR, eoRecZ, hkp', fst_pair, snd_pair, one_ne_zero, ↓reduceIte]
        rfl
      · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
        eosimp
        rw [R.recr _ _ _ _ _ _ _ _ (k + 1) (by simp only [fst_pair]; exact hc₁ _ _)]
        rw [hc₁, hc₂, R.ctor, S₁.recr, S₂.recr]
        exact kk
  etaStruct := by
    intro n γ₁ γ₂ ρ s c ps is maj h hps hmaj
    have e := (h.sort_unique 0).trans (h.sort_unique 1).symm
    exact absurd e (by decide)

end NaturalModel.Asm
