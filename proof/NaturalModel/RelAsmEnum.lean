import NaturalModel.HRelAsmEq

open Metalean.OldSet

/-!
# Enumeration blocks in the model of relational assemblies

`enumBlock k`: an inductive type in `Type` with one sort, no parameters, no indices and `k`
constructors without fields (`Bool` for `k = 2`, `Unit` for `k = 1`). Its relational W-type is
the identity relation on the first `k` numerals (`finRel`).

* `AsmEnumAtoms ε η enc`: the atoms of an assembly model (the carrier `finSet k`, the realizer
  `enc c` of the `c`-th constructor, the recursor selecting the minor premise of the major's
  constructor), as `AsmEqAtoms` for `Eq`.
* `RelEnumAtoms εR η`: the relational atoms (`finRel k`, the witness `∅` of each constructor, the
  witness of the selected minor premise for the recursor).
* `relAsmIndRulesS_enum`: the relational rules of the block (`ind`, `ctor`, `recr`, `iota`,
  `etaStruct`) for `relAsmH rp₁ rp₂`, with possibly different realizers `enc₁`, `enc₂` on the two
  sides.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel NaturalModel.ZSem NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- The signature of an enumeration with `k` constructors. -/
@[reducible] def enumSig (k : Nat) : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := k
  ctors _ _ := Eq.ctorSig

def enumCtor {ζ : Sigs} {k : Nat} (s : Fin 1) : Ctor ζ (enumSig k) s Eq.ctorSig where
  ordinary f := ![] f
  recursive f := ![] f
  targetIndices i := ![] i

/-- The enumeration block with `k` constructors (in `Type`). -/
@[reducible] def enumBlock {ζ : Sigs} (k : Nat) : Inductive ζ (enumSig k) where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors s _ := enumCtor s

variable {ζ : Sigs} {k : Nat}

/-! ## The atoms -/

/-- The carrier of an enumeration: the first `k` numerals. -/
noncomputable def finSet (k : Nat) : ZFSet.{u} := range fun i : Fin k => SetModel.numeral.{u} i.1

theorem numeral_mem_finSet (c : Fin k) : SetModel.numeral.{u} c.1 ∈ finSet.{u} k :=
  mem_range.mpr ⟨c, rfl⟩

theorem mem_finSet {z : ZFSet.{u}} : z ∈ finSet.{u} k ↔ ∃ c : Fin k, SetModel.numeral c.1 = z := mem_range

theorem finSet_mem_sort : finSet.{u} k ∈ S_ 1 :=
  (sfin.{u} k).2

/-- The assembly of an enumeration, with realizer `enc c` for the `c`-th constructor. -/
noncomputable def enumCode (k : Nat) (enc : Fin k → LBTerm) : ZFSet.{u} :=
  mkCode (finSet k) fun z v => ∃ c : Fin k, z = SetModel.numeral c.1 ∧ v = enc c

theorem enumCode_mem (enc : Fin k → LBTerm) : enumCode.{u} k enc ∈ V.{u} 1 :=
  mkCode_mem finSet_mem_sort _

open Classical in
/-- The identity relation on an enumeration. -/
noncomputable def finRel (k : Nat) : ZFSet.{u} :=
  Aczel.lam (finSet k) fun x => Aczel.lam (finSet k) fun y => if x = y then {∅} else ∅

open Classical in
theorem finRel_app {x y : ZFSet.{u}} (hx : x ∈ finSet k) (hy : y ∈ finSet k) :
    Aczel.app (Aczel.app (finRel.{u} k) x) y = if x = y then {∅} else ∅ := by
  classical
  rw [finRel, Aczel.app_lam hx, Aczel.app_lam hy]

theorem finRel_mem : finRel.{u} k ∈ SetModel.relSet 1 (finSet k) (finSet k) := by
  classical
  refine aczel_lam_mem_pi fun _ _ => aczel_lam_mem_pi fun _ _ => ?_
  split_ifs
  · exact singleton_mem_type empty_mem_type
  · exact empty_mem_type

/-- The atoms of an enumeration head in an assembly model. -/
structure AsmEnumAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive (enumSig k)))
    (enc : Fin k → LBTerm) : Prop where
  ind : ∀ s ls vps vis, ε (.ind η s ls vps vis) = enumCode k enc
  ctor : ∀ s c ls vps vfds vrec, ε (.ctor η s c ls vps vfds vrec) = SetModel.numeral c.1
  recr : ∀ s ls l vps vms vmins vis (c : Fin k),
    ε (.recr η s ls l vps vms vmins vis (SetModel.numeral c.1)) = vmins s c

/-- The relational atoms of an enumeration head: the identity relation, the witness `∅` of the
constructors, and the witness of the selected minor premise for the recursor. -/
structure RelEnumAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive (enumSig k))) :
    Prop where
  ind : ∀ s ls ps is, εR (.ind η s ls ps is) = finRel k
  ctor : ∀ s c ls ps fds recs, εR (.ctor η s c ls ps fds recs) = ∅
  recr : ∀ s ls l ps ms mins is maj (c : Fin k), fst (fst maj) = SetModel.numeral c.1 →
    εR (.recr η s ls l ps ms mins is maj) = snd (mins s c)

variable {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}}
  {η : Head ζ (.inductive (enumSig k))} {enc₁ enc₂ : Fin k → LBTerm}

theorem relAsmIndRulesS_enum (S₁ : AsmEnumAtoms ε₁ η enc₁) (S₂ : AsmEnumAtoms ε₂ η enc₂)
    (R : RelEnumAtoms εR η) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR (enumBlock (ζ := ζ) k) η ls where
  ind := by
    intro n γ₁ γ₂ ρ s ps₁ ps₂ is₁ is₂ hps his
    refine ⟨by simp only [tmH, R.ind], ?_⟩
    simp only [witH, tmH, zden, S₁.ind, S₂.ind, R.ind]
    rw [show Level.eval ![] (InstLevel.inst ls (Level.succ Level.zero : Level 0)) = 1 from rfl,
      relAsmH_app_uR (enumCode_mem _) (enumCode_mem _)]
    simp only [enumCode, fst_mkCode]
    exact finRel_mem
  ctor := by
    intro n γ₁ γ₂ ρ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    refine ⟨by simp only [tmH, R.ctor], ?_⟩
    simp only [witH, tmH, zden, R.ind, R.ctor, S₁.ctor, S₂.ctor]
    rw [finRel_app (numeral_mem_finSet c) (numeral_mem_finSet c), if_pos rfl]
    exact mem_singleton.mpr rfl
  recr := by
    intro n γ₁ γ₂ ρ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    obtain rfl := Fin.eq_zero s
    have hj1 := hmaj.2.1.mem
    have hj2 := hmaj.2.2.mem
    change zden _ ε₁ ![] γ₁ maj₁ ∈ fst (ε₁ _) at hj1
    change zden _ ε₂ ![] γ₂ maj₁ ∈ fst (ε₂ _) at hj2
    rw [S₁.ind, enumCode, fst_mkCode] at hj1
    rw [S₂.ind, enumCode, fst_mkCode] at hj2
    obtain ⟨c, hc⟩ := mem_finSet.mp hj1
    have hj := hmaj.1.2
    simp only [witH, tmH, R.ind] at hj
    rw [finRel_app hj1 hj2] at hj
    split_ifs at hj with he
    swap
    · exact absurd hj (notMem_empty _)
    have hR0 : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₁ = ∅ := mem_singleton.mp hj
    have e₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₂ = zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₁ :=
      hmaj.2.1.eq.symm
    have e₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₂ = zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₁ :=
      hmaj.2.2.eq.symm
    have h1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₁ = SetModel.numeral c.1 := hc.symm
    have h2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₁ = SetModel.numeral c.1 := he.symm.trans h1
    refine ⟨?_, ?_⟩
    · simp only [tmH]
      rw [R.recr _ _ _ _ _ _ _ _ c (by simp only [fst_pair]; exact hc.symm),
        R.recr _ _ _ _ _ _ _ _ c (by simp only [fst_pair]; rw [e₁]; exact hc.symm)]
      simp only [snd_pair]
      exact (hmins 0 c).1.1
    · have hm := (hmins 0 c).1.2
      simp! [witH, Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
        Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
        Ctor.targetIndex, enumCtor, Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele,
        Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last,
        CtorSig.fieldParams, S₁.ctor, S₂.ctor, R.ctor] at hm
      simp! [witH, Inductive.motiveResult, Expr.apps_last]
      rw [R.recr _ _ _ _ _ _ _ _ c (by simp only [fst_pair]; exact hc.symm)]
      simp only [h1, h2, hR0, snd_pair, S₁.recr, S₂.recr]
      exact hm
  iota := by
    intro n γ₁ γ₂ ρ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    obtain rfl := Fin.eq_zero s
    have hm := (hmins 0 c).1.2
    simp! [witH, Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
      Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
      Ctor.targetIndex, enumCtor, Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele,
      Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last,
      CtorSig.fieldParams, S₁.ctor, S₂.ctor, R.ctor] at hm
    refine ⟨?_, ?_⟩
    · simp! [Inductive.iotaLhs, Inductive.iotaRhs]
      rw [R.recr _ _ _ _ _ _ _ _ c (by simp only [fst_pair, zden, S₁.ctor])]
      simp only [snd_pair]
    · simp! [witH, Inductive.iotaLhs, Inductive.iotaType, Inductive.motiveResult, Expr.apps_last,
        S₁.recr, S₂.recr, S₁.ctor, S₂.ctor, R.ctor, Ctor.targetIndex, enumCtor]
      rw [R.recr _ _ _ _ _ _ _ _ c (by simp only [fst_pair, zden, S₁.ctor])]
      simp only [snd_pair]
      exact hm
  etaStruct := by
    intro n γ₁ γ₂ ρ s c ps is maj h hps hmaj
    obtain rfl := Fin.eq_zero s
    have hj1 := hmaj.2.1.mem
    have hj2 := hmaj.2.2.mem
    change zden _ ε₁ ![] γ₁ maj ∈ fst (ε₁ _) at hj1
    change zden _ ε₂ ![] γ₂ maj ∈ fst (ε₂ _) at hj2
    rw [S₁.ind, enumCode, fst_mkCode] at hj1
    rw [S₂.ind, enumCode, fst_mkCode] at hj2
    have hj := hmaj.1.2
    simp only [witH, tmH, R.ind] at hj
    rw [finRel_app hj1 hj2] at hj
    split_ifs at hj with he
    swap
    · exact absurd hj (notMem_empty _)
    have hR0 : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj = ∅ := mem_singleton.mp hj
    refine ⟨?_, ?_⟩
    · simp only [Inductive.IsStructure.rebuildTerm, tmH, R.ctor, hR0]
    · simp only [Inductive.IsStructure.rebuildTerm, witH, tmH, zden, R.ctor, R.ind, S₁.ctor, S₂.ctor]
      rw [finRel_app (numeral_mem_finSet c) (numeral_mem_finSet c), if_pos rfl]
      exact mem_singleton.mpr rfl

end NaturalModel.Asm
