import NaturalModel.RelAsmNatInd

open Metalean.OldSet

/-!
# `Option` as an inductive block in the model of relational assemblies

`optBlock`: `Option (α : Type)` (one parameter, constructors `none` and `some` with one ordinary
field of type `α`). Its relational W-type is the lifting of the relation of the parameter
(`optRel`): `none` is related to `none` (witness `∅`), `some x₁` to `some x₂` by the witnesses of
the relation of `α` at `x₁`, `x₂`. Unlike the identity relations of `enumBlock` and `natBlock`,
the witnesses are proof-relevant data from the parameter.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel NaturalModel.ZSem NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-! ## The block -/

@[reducible] def optSomeSig : CtorSig 1 where
  nfields := 1
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

@[reducible] def optSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _
    | 0 => Eq.ctorSig
    | 1 => optSomeSig

def optNoneCtor (s : Fin 1) : Ctor ζ optSig s Eq.ctorSig where
  ordinary f := ![] f
  recursive f := ![] f
  targetIndices i := ![] i

def optSomeCtor (s : Fin 1) : Ctor ζ optSig s optSomeSig where
  ordinary
    | ⟨0, _⟩ => ⟨.var 0, .succ .zero⟩
  recursive f := ![] f
  targetIndices i := ![] i

/-- `Option (α : Type)`. -/
@[reducible] def optBlock : Inductive ζ optSig where
  params := .snoc .nil (.sort (.succ .zero))
  indices _ := .nil
  level := .succ .zero
  ctors
    | s, ⟨0, _⟩ => optNoneCtor s
    | s, ⟨1, _⟩ => optSomeCtor s

theorem snoc_natAdd0' {α : Type*} {n : Nat} (γ : Fin n → α) (x : α) (h : 0 < 1) :
    Fin.snoc (α := fun _ => α) γ x (Fin.natAdd n ⟨0, h⟩) = x := snoc_natAdd0 γ x

/-- Unfolding of the telescopes of `optBlock`. -/
syntax "optsimp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| optsimp $[$loc]?) => `(tactic| simp! [Inductive.caseFnType, Inductive.caseTele,
      Inductive.caseType, Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary,
      CtorSig.caseRecursive, Ctor.targetIndex, optNoneCtor, optSomeCtor, Ctor.fieldTele,
      Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
      Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams,
      RecField.instantiatedType, Ctor.ihType, RecField.ihType, Ctx.pi,
      RecField.instantiatedIndices, RecField.instantiatedTelescope, Ctor.ihTypeWith,
      CtorSig.fieldOrdinary, CtorSig.fieldRecursive, Inductive.paramType, zden, zden_wk,
      Fin.snoc_last, snoc_natAdd0, snoc_natAdd0'] $[$loc]?)

/-! ## Carriers and relations -/

noncomputable def noneZ : ZFSet.{u} := pair ∅ ∅
noncomputable def someZ (x : ZFSet.{u}) : ZFSet.{u} := pair {∅} x

theorem someZ_ne_noneZ (x : ZFSet.{u}) : someZ x ≠ noneZ := by
  intro h
  have e := (pair_inj.mp h).1
  have h2 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.mpr rfl
  rw [e] at h2
  exact notMem_empty _ h2

theorem someZ_inj {x y : ZFSet.{u}} (h : someZ x = someZ y) : x = y := (pair_inj.mp h).2

/-- The carrier of `Option C`. -/
noncomputable def optSet (C : ZFSet.{u}) : ZFSet.{u} := insert noneZ (image someZ C)

theorem noneZ_mem (C : ZFSet.{u}) : noneZ ∈ optSet C := mem_insert _ _

theorem someZ_mem {C x : ZFSet.{u}} (h : x ∈ C) : someZ x ∈ optSet C :=
  mem_insert_of_mem _ (mem_image.mpr ⟨x, h, rfl⟩)

theorem mem_optSet {C o : ZFSet.{u}} : o ∈ optSet C ↔ o = noneZ ∨ ∃ x ∈ C, o = someZ x := by
  rw [optSet, mem_insert_iff, mem_image]
  exact or_congr_right ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩

theorem optSet_mem_sort {C : ZFSet.{u}} (h : C ∈ S_ 1) : optSet C ∈ S_ 1 := by
  have h' : C ∈ U_ 0 := h
  show insert noneZ (image someZ C) ∈ U_ 0
  have hn : noneZ.{u} ∈ U_ 0 := pair_mem_type empty_mem_type empty_mem_type
  have hi : image someZ C ∈ U_ 0 := image_mem_type h' fun x hx =>
    pair_mem_type (singleton_mem_type empty_mem_type) (mem_type_of_mem h' hx)
  rw [show insert noneZ (image someZ C) = {noneZ} ∪ image someZ C by
    ext z; simp [mem_insert_iff, mem_union]]
  exact union_mem_type (singleton_mem_type hn) hi

/-- The assembly of `Option A`, with realizers `cn` of `none` and `cs w` of `some x` for a
realizer `w` of `x`. -/
noncomputable def optCode (cn : LBTerm) (cs : LBTerm → LBTerm) (A : ZFSet.{u}) : ZFSet.{u} :=
  mkCode (optSet (fst A)) fun o v => (o = noneZ ∧ v = cn) ∨ ∃ x w, o = someZ x ∧ RelZ A x w ∧ v = cs w

theorem optCode_mem (cn : LBTerm) (cs : LBTerm → LBTerm) {A : ZFSet.{u}} (h : A ∈ V.{u} 1) :
    optCode cn cs A ∈ V.{u} 1 :=
  mkCode_mem (optSet_mem_sort (fst_mem_of_mem_V h)) _

open Classical in
/-- **The relational `Option`**: the lifting of the relation `RA` between `C₁` and `C₂`. -/
noncomputable def optRel (C₁ C₂ RA : ZFSet.{u}) : ZFSet.{u} :=
  Aczel.lam (optSet C₁) fun o₁ => Aczel.lam (optSet C₂) fun o₂ =>
    if o₁ = noneZ ∧ o₂ = noneZ then {∅}
    else if o₁ ≠ noneZ ∧ o₂ ≠ noneZ then Aczel.app (Aczel.app RA (snd o₁)) (snd o₂)
    else ∅

open Classical in
theorem optRel_app {C₁ C₂ RA o₁ o₂ : ZFSet.{u}} (h₁ : o₁ ∈ optSet C₁) (h₂ : o₂ ∈ optSet C₂) :
    Aczel.app (Aczel.app (optRel C₁ C₂ RA) o₁) o₂ =
      if o₁ = noneZ ∧ o₂ = noneZ then {∅}
      else if o₁ ≠ noneZ ∧ o₂ ≠ noneZ then Aczel.app (Aczel.app RA (snd o₁)) (snd o₂)
      else ∅ := by
  rw [optRel, Aczel.app_lam h₁, Aczel.app_lam h₂]

theorem optRel_none {C₁ C₂ RA : ZFSet.{u}} :
    Aczel.app (Aczel.app (optRel C₁ C₂ RA) noneZ) noneZ = {∅} := by
  classical
  rw [optRel_app (noneZ_mem _) (noneZ_mem _), if_pos ⟨rfl, rfl⟩]

theorem optRel_some {C₁ C₂ RA x₁ x₂ : ZFSet.{u}} (h₁ : x₁ ∈ C₁) (h₂ : x₂ ∈ C₂) :
    Aczel.app (Aczel.app (optRel C₁ C₂ RA) (someZ x₁)) (someZ x₂) =
      Aczel.app (Aczel.app RA x₁) x₂ := by
  classical
  rw [optRel_app (someZ_mem h₁) (someZ_mem h₂), if_neg (fun h => someZ_ne_noneZ _ h.1),
    if_pos ⟨someZ_ne_noneZ _, someZ_ne_noneZ _⟩, someZ, someZ, snd_pair, snd_pair]

theorem optRel_mixed₁ {C₁ C₂ RA x₂ : ZFSet.{u}} (h₂ : x₂ ∈ C₂) :
    Aczel.app (Aczel.app (optRel C₁ C₂ RA) noneZ) (someZ x₂) = ∅ := by
  classical
  rw [optRel_app (noneZ_mem _) (someZ_mem h₂), if_neg (fun h => someZ_ne_noneZ _ h.2),
    if_neg (fun h => h.1 rfl)]

theorem optRel_mixed₂ {C₁ C₂ RA x₁ : ZFSet.{u}} (h₁ : x₁ ∈ C₁) :
    Aczel.app (Aczel.app (optRel C₁ C₂ RA) (someZ x₁)) noneZ = ∅ := by
  classical
  rw [optRel_app (someZ_mem h₁) (noneZ_mem _), if_neg (fun h => someZ_ne_noneZ _ h.1),
    if_neg (fun h => h.2 rfl)]

theorem optRel_mem {C₁ C₂ RA : ZFSet.{u}} (hR : RA ∈ SetModel.relSet 1 C₁ C₂) :
    optRel C₁ C₂ RA ∈ SetModel.relSet 1 (optSet C₁) (optSet C₂) := by
  classical
  refine aczel_lam_mem_pi fun o₁ h₁ => aczel_lam_mem_pi fun o₂ h₂ => ?_
  split_ifs with ha hb
  · exact singleton_mem_type empty_mem_type
  · obtain ⟨hn₁, hn₂⟩ := hb
    rcases mem_optSet.mp h₁ with e₁ | ⟨x₁, hx₁, rfl⟩
    · exact absurd e₁ hn₁
    rcases mem_optSet.mp h₂ with e₂ | ⟨x₂, hx₂, rfl⟩
    · exact absurd e₂ hn₂
    rw [someZ, someZ, snd_pair, snd_pair]
    unfold SetModel.relSet at hR
    have k₁ : Aczel.app RA x₁ ∈ Aczel.pi C₂ fun _ => S_ 1 := aczel_app_mem_pi hR hx₁
    exact aczel_app_mem_pi k₁ hx₂
  · exact empty_mem_type

/-! ## The atoms -/

/-- The atoms of an `Option` head in an assembly model. -/
structure AsmOptAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive optSig)) (cn : LBTerm)
    (cs : LBTerm → LBTerm) : Prop where
  ind : ∀ s ls vps vis, ε (.ind η s ls vps vis) = optCode cn cs (vps ⟨0, Nat.zero_lt_one⟩)
  none : ∀ s (h : 0 < optSig.nctors s) ls vps vfds vrec, ε (.ctor η s ⟨0, h⟩ ls vps vfds vrec) = noneZ
  some : ∀ s (h : 1 < optSig.nctors s) ls vps vfds vrec,
    ε (.ctor η s ⟨1, h⟩ ls vps vfds vrec) = someZ (vfds ⟨0, Nat.zero_lt_one⟩)
  recrNone : ∀ s ls l vps vms vmins vis, ε (.recr η s ls l vps vms vmins vis noneZ) = vmins s 0
  recrSome : ∀ s ls l vps vms vmins vis x,
    ε (.recr η s ls l vps vms vmins vis (someZ x)) = Aczel.app (vmins s 1) x

/-- The relational atoms of an `Option` head (arguments are triples `((x₁, x₂), xR)`). -/
structure RelOptAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive optSig)) : Prop where
  ind : ∀ s ls ps is, εR (.ind η s ls ps is) =
    optRel (fst (fst (fst (ps ⟨0, Nat.zero_lt_one⟩)))) (fst (snd (fst (ps ⟨0, Nat.zero_lt_one⟩))))
      (snd (ps ⟨0, Nat.zero_lt_one⟩))
  none : ∀ s (h : 0 < optSig.nctors s) ls ps fds recs, εR (.ctor η s ⟨0, h⟩ ls ps fds recs) = ∅
  some : ∀ s (h : 1 < optSig.nctors s) ls ps fds recs,
    εR (.ctor η s ⟨1, h⟩ ls ps fds recs) = snd (fds ⟨0, Nat.zero_lt_one⟩)
  recrNone : ∀ s ls l ps ms mins is maj, fst (fst maj) = noneZ →
    εR (.recr η s ls l ps ms mins is maj) = snd (mins s 0)
  recrSome : ∀ s ls l ps ms mins is maj x₁ x₂, fst (fst maj) = someZ x₁ → snd (fst maj) = someZ x₂ →
    εR (.recr η s ls l ps ms mins is maj) =
      Aczel.app (Aczel.app (Aczel.app (snd (mins s 1)) x₁) x₂) (snd maj)

variable {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}}
  {η : Head ζ (.inductive optSig)} {cn₁ cn₂ : LBTerm} {cs₁ cs₂ : LBTerm → LBTerm}

theorem relAsmIndRulesS_opt (S₁ : AsmOptAtoms ε₁ η cn₁ cs₁) (S₂ : AsmOptAtoms ε₂ η cn₂ cs₂)
    (R : RelOptAtoms εR η) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR (optBlock (ζ := ζ)) η ls where
  ind := by
    intro n γ₁ γ₂ ρ s ps₁ ps₂ is₁ is₂ hps his
    have hp := hps ⟨0, Nat.zero_lt_one⟩
    have hA₁ := hp.2.1.mem
    have hA₂ := hp.2.2.mem
    have hAR := hp.1.2
    simp! [Inductive.paramType] at hA₁ hA₂ hAR
    have hV₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ ⟨0, Nat.zero_lt_one⟩) ∈ V.{u} 1 := by
      change _ ∈ fst (zsort 1) at hA₁
      rwa [zsort, fst_mkCode] at hA₁
    have hV₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ ⟨0, Nat.zero_lt_one⟩) ∈ V.{u} 1 := by
      change _ ∈ fst (zsort 1) at hA₂
      rwa [zsort, fst_mkCode] at hA₂
    rw [witH_sort (relAsmH rp₁ rp₂) _ _ _ γ₁ γ₂ ρ (.succ .zero) hA₁ hA₂] at hAR
    change _ ∈ SetModel.relSet 1 (fst _) (fst _) at hAR
    refine ⟨?_, ?_⟩
    · simp only [tmH, R.ind, fst_pair, snd_pair, hp.1.1, hp.2.1.eq, hp.2.2.eq]
    · simp only [witH, tmH, zden, S₁.ind, S₂.ind, R.ind, fst_pair, snd_pair]
      rw [show Level.eval ![] (InstLevel.inst ls (Level.succ Level.zero : Level 0)) = 1 from rfl,
        relAsmH_app_uR (optCode_mem _ _ hV₁) (optCode_mem _ _ hV₂)]
      simp only [optCode, fst_mkCode]
      exact optRel_mem hAR
  ctor := by
    intro n γ₁ γ₂ ρ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    match c with
    | ⟨0, _⟩ =>
      refine ⟨by simp only [tmH, R.none], ?_⟩
      simp only [witH, tmH, zden, R.ind, R.none, S₁.none, S₂.none, optRel_none]
      exact mem_singleton.mpr rfl
    | ⟨1, _⟩ =>
      have hf := hfds ⟨0, Nat.zero_lt_one⟩
      have hx₁ := hf.2.1.mem
      have hx₂ := hf.2.2.mem
      have hxR := hf.1.2
      simp! [optSomeCtor] at hx₁ hx₂ hxR
      refine ⟨?_, ?_⟩
      · simp only [tmH, R.some, snd_pair]
        exact hf.1.1
      · simp only [witH, tmH, zden, R.ind, R.some, S₁.some, S₂.some, fst_pair, snd_pair]
        erw [optRel_some hx₁ hx₂]
        exact hxR
  recr := by
    intro n γ₁ γ₂ ρ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    obtain rfl := Fin.eq_zero s
    have hp := hps ⟨0, Nat.zero_lt_one⟩
    have hA₁ := hp.2.1.mem
    have hA₂ := hp.2.2.mem
    simp! [Inductive.paramType] at hA₁ hA₂
    have hj1 := hmaj.2.1.mem
    have hj2 := hmaj.2.2.mem
    change zden _ ε₁ ![] γ₁ maj₁ ∈ fst (ε₁ _) at hj1
    change zden _ ε₂ ![] γ₂ maj₁ ∈ fst (ε₂ _) at hj2
    rw [S₁.ind, optCode, fst_mkCode] at hj1
    rw [S₂.ind, optCode, fst_mkCode] at hj2
    have hj := hmaj.1.2
    simp only [witH, tmH, R.ind, fst_pair, snd_pair] at hj
    have e₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₂ = zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₁ :=
      hmaj.2.1.eq.symm
    have e₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₂ = zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₁ :=
      hmaj.2.2.eq.symm
    have eR : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₂ = tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₁ :=
      hmaj.1.1.symm
    rcases mem_optSet.mp hj1 with h1 | ⟨x₁, hx₁, h1⟩ <;>
      rcases mem_optSet.mp hj2 with h2 | ⟨x₂, hx₂, h2⟩
    · -- none, none
      rw [h1, h2, optRel_none] at hj
      have hR0 := mem_singleton.mp hj
      have hm := (hmins 0 0).1.2
      have n₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 0 ls vps vfds vrec) = noneZ :=
        fun vps vfds vrec => S₁.none 0 (by decide) ls vps vfds vrec
      have n₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 0 ls vps vfds vrec) = noneZ :=
        fun vps vfds vrec => S₂.none 0 (by decide) ls vps vfds vrec
      have nR : ∀ ps fds recs, εR (.ctor η 0 0 ls ps fds recs) = ∅ :=
        fun ps fds recs => R.none 0 (by decide) ls ps fds recs
      optsimp at hm
      simp only [witH, tmH] at hm
      optsimp at hm
      simp only [n₁, n₂, nR] at hm
      refine ⟨?_, ?_⟩
      · simp only [tmH]
        rw [R.recrNone _ _ _ _ _ _ _ _ (by simp only [fst_pair]; exact h1),
          R.recrNone _ _ _ _ _ _ _ _ (by simp only [fst_pair]; rw [e₁]; exact h1)]
        simp only [snd_pair]
        exact (hmins 0 0).1.1
      · simp only [witH, tmH]
        rw [R.recrNone _ _ _ _ _ _ _ _ (by simp only [fst_pair]; exact h1)]
        optsimp
        simp only [h1, h2, hR0, S₁.recrNone, S₂.recrNone]
        exact hm
    · -- none, some: impossible
      rw [h1, h2, optRel_mixed₁ hx₂] at hj
      exact absurd hj (notMem_empty _)
    · -- some, none: impossible
      rw [h1, h2, optRel_mixed₂ hx₁] at hj
      exact absurd hj (notMem_empty _)
    · -- some, some
      rw [h1, h2, optRel_some hx₁ hx₂] at hj
      have hm1t₁ : zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1) ∈
          (asmZ rp₁).car (zden (asmZ rp₁) ε₁ ![] γ₁ (.forallE _ _)) := (hmins 0 1).2.1.mem
      have hm1t₂ : zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1) ∈
          (asmZ rp₂).car (zden (asmZ rp₂) ε₂ ![] γ₂ (.forallE _ _)) := (hmins 0 1).2.2.mem
      have hm1R : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 1) ∈
          witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE _ _) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1))
            (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) := (hmins 0 1).1.2
      have k := rwitH_forallE_app hm1t₁ hm1t₂ hm1R (a₁ := x₁) (a₂ := x₂)
        (w := tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₁) (by optsimp; exact hx₁)
        (by optsimp; exact hx₂) (by optsimp; simp only [witH]; exact hj)
      have s₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 1 ls vps vfds vrec) = someZ (vfds ⟨0, Nat.zero_lt_one⟩) :=
        fun vps vfds vrec => S₁.some 0 (by decide) ls vps vfds vrec
      have s₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 1 ls vps vfds vrec) = someZ (vfds ⟨0, Nat.zero_lt_one⟩) :=
        fun vps vfds vrec => S₂.some 0 (by decide) ls vps vfds vrec
      have sR : ∀ ps fds recs, εR (.ctor η 0 1 ls ps fds recs) = snd (fds ⟨0, Nat.zero_lt_one⟩) :=
        fun ps fds recs => R.some 0 (by decide) ls ps fds recs
      optsimp at k
      simp only [witH, tmH, tmH_wk] at k
      optsimp at k
      simp only [s₁, s₂, sR, snd_pair] at k
      simp only [snoc_natAdd0'] at k
      refine ⟨?_, ?_⟩
      · simp only [tmH]
        rw [R.recrSome _ _ _ _ _ _ _ _ x₁ x₂ (by simp only [fst_pair]; exact h1)
            (by simp only [fst_pair, snd_pair]; exact h2),
          R.recrSome _ _ _ _ _ _ _ _ x₁ x₂ (by simp only [fst_pair]; rw [e₁]; exact h1)
            (by simp only [fst_pair, snd_pair]; rw [e₂]; exact h2)]
        simp only [snd_pair, eR, (hmins 0 1).1.1]
      · simp only [witH, tmH]
        rw [R.recrSome _ _ _ _ _ _ _ _ x₁ x₂ (by simp only [fst_pair]; exact h1)
            (by simp only [fst_pair, snd_pair]; exact h2)]
        optsimp
        simp only [h1, h2, S₁.recrSome, S₂.recrSome]
        rw [tmH_wk] at k; exact k
  iota := by
    intro n γ₁ γ₂ ρ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    obtain rfl := Fin.eq_zero s
    match c with
    | ⟨0, _⟩ =>
      have hm := (hmins 0 0).1.2
      have n₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 0 ls vps vfds vrec) = noneZ :=
        fun vps vfds vrec => S₁.none 0 (by decide) ls vps vfds vrec
      have n₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 0 ls vps vfds vrec) = noneZ :=
        fun vps vfds vrec => S₂.none 0 (by decide) ls vps vfds vrec
      have nR : ∀ ps fds recs, εR (.ctor η 0 0 ls ps fds recs) = ∅ :=
        fun ps fds recs => R.none 0 (by decide) ls ps fds recs
      optsimp at hm
      simp only [witH, tmH] at hm
      optsimp at hm
      simp only [n₁, n₂, nR] at hm
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH]
        rw [R.recrNone _ _ _ _ _ _ _ _ (by simp only [fst_pair, zden, S₁.none])]
        optsimp
      · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
        rw [R.recrNone _ _ _ _ _ _ _ _ (by simp only [fst_pair, zden, S₁.none])]
        optsimp
        simp only [n₁, n₂, nR, S₁.recrNone, S₂.recrNone]
        exact hm
    | ⟨1, _⟩ =>
      have hf := hfds ⟨0, Nat.zero_lt_one⟩
      have hx₁ := hf.2.1.mem
      have hx₂ := hf.2.2.mem
      have hxR := hf.1.2
      simp! [optSomeCtor] at hx₁ hx₂ hxR
      have hm1t₁ : zden (asmZ rp₁) ε₁ ![] γ₁ (mins 0 1) ∈
          (asmZ rp₁).car (zden (asmZ rp₁) ε₁ ![] γ₁ (.forallE _ _)) := (hmins 0 1).2.1.mem
      have hm1t₂ : zden (asmZ rp₂) ε₂ ![] γ₂ (mins 0 1) ∈
          (asmZ rp₂).car (zden (asmZ rp₂) ε₂ ![] γ₂ (.forallE _ _)) := (hmins 0 1).2.2.mem
      have hm1R : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins 0 1) ∈
          witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE _ _) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins 0 1))
            (zden (asmZ rp₂) ε₂ ![] γ₂ (mins 0 1)) := (hmins 0 1).1.2
      have k := rwitH_forallE_app hm1t₁ hm1t₂ hm1R
        (a₁ := zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds 0))
        (a₂ := zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds 0))
        (w := tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (fds 0)) (by optsimp; exact hx₁)
        (by optsimp; exact hx₂) (by optsimp; exact hxR)
      have s₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 1 ls vps vfds vrec) = someZ (vfds ⟨0, Nat.zero_lt_one⟩) :=
        fun vps vfds vrec => S₁.some 0 (by decide) ls vps vfds vrec
      have s₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 1 ls vps vfds vrec) = someZ (vfds ⟨0, Nat.zero_lt_one⟩) :=
        fun vps vfds vrec => S₂.some 0 (by decide) ls vps vfds vrec
      have sR : ∀ ps fds recs, εR (.ctor η 0 1 ls ps fds recs) = snd (fds ⟨0, Nat.zero_lt_one⟩) :=
        fun ps fds recs => R.some 0 (by decide) ls ps fds recs
      optsimp at k
      simp only [witH, tmH, tmH_wk] at k
      optsimp at k
      simp only [s₁, s₂, sR, snd_pair] at k
      simp only [snoc_natAdd0'] at k
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH]
        rw [R.recrSome _ _ _ _ _ _ _ _ (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds 0))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds 0))
          (by simp only [fst_pair, zden, S₁.some]; rfl) (by simp only [fst_pair, snd_pair, zden, S₂.some]; rfl)]
        optsimp
        simp only [sR, snd_pair]
        rfl
      · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
        rw [R.recrSome _ _ _ _ _ _ _ _ (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds 0))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds 0))
          (by simp only [fst_pair, zden, S₁.some]; rfl) (by simp only [fst_pair, snd_pair, zden, S₂.some]; rfl)]
        optsimp
        simp only [s₁, s₂, sR, snd_pair, S₁.recrSome, S₂.recrSome]
        rw [tmH_wk] at k; exact k
  etaStruct := by
    intro n γ₁ γ₂ ρ s c ps is maj h hps hmaj
    have e := congrArg Fin.val ((h.ctor_unique ⟨0, Nat.zero_lt_two⟩).trans (h.ctor_unique ⟨1, Nat.one_lt_two⟩).symm)
    exact absurd e (by simp)

end NaturalModel.Asm
