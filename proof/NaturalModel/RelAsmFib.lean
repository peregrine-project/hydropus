import NaturalModel.RelAsmProd

open Metalean.OldSet

/-!
# An indexed family: `Fiber` in the model of relational assemblies

`fibBlock`: `Fiber (α β : Type) (f : α → β) : β → Type` with the constructor
`mk : (a : α) → Fiber f (f a)` (three parameters, one index, one ordinary field, the target index
computed from the field). It is the first indexed block other than `Eq` treated here.

The carrier of `Fiber f b` is the fibre `{a ∈ α | f a = b}`. The relational `Fiber` at related
indices `b₁ ~ b₂` (witness `wb`) relates `a₁` to `a₂` by the witnesses `wa` of `a₁ ~ a₂` that are
sent to `wb` by the relational denotation `fR` of `f`: `fR a₁ a₂ wa = wb`. The relation thus
depends on the index witness, as for `Eq`, and on the parameter witnesses, as for `Option`.

`etaStruct` is vacuous: a block with an index is not a structure.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel NaturalModel.ZSem NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-! ## The block -/

@[reducible] def fibMkSig : CtorSig 1 where
  nfields := 1
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

@[reducible] def fibSig : IndSig where
  nlevels := 0
  nparams := 3
  nsorts := 1
  nindices _ := 1
  nctors _ := 1
  ctors _ _ := fibMkSig

def fibMkCtor (s : Fin 1) : Ctor ζ fibSig s fibMkSig where
  ordinary
    | ⟨0, _⟩ => ⟨.var 0, .succ .zero⟩
  recursive f := ![] f
  targetIndices _ := .app (.var 2) (.var 3)

/-- `Fiber (α β : Type) (f : α → β) : β → Type`. -/
@[reducible] def fibBlock : Inductive ζ fibSig where
  params := .snoc (.snoc (.snoc .nil (.sort (.succ .zero))) (.sort (.succ .zero)))
    (.forallE (.var 0) (.var 1))
  indices _ := .snoc .nil (.var 1)
  level := .succ .zero
  ctors s _ := fibMkCtor s

theorem fin_append_two {α : Type*} (a : Fin 3 → α) (b : Fin 1 → α) : Fin.append a b 2 = a 2 :=
  Fin.append_left a b 2

theorem fin_append_three {α : Type*} (a : Fin 3 → α) (b : Fin 1 → α) : Fin.append a b 3 = b 0 :=
  Fin.append_right a b 0

/-- Unfolding of the telescopes of `fibBlock`. -/
syntax "fibsimp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| fibsimp $[$loc]?) => `(tactic| simp! [Inductive.caseFnType, Inductive.caseTele,
      Inductive.caseType, Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary,
      CtorSig.caseRecursive, Ctor.targetIndex, fibMkCtor, Ctor.fieldTele,
      Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
      Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams,
      RecField.instantiatedType, Ctor.ihType, RecField.ihType, Ctx.pi,
      RecField.instantiatedIndices, RecField.instantiatedTelescope, Ctor.ihTypeWith,
      CtorSig.fieldOrdinary, CtorSig.fieldRecursive, Inductive.paramType, zden, zden_wk,
      Fin.snoc_last, snoc_natAdd0, snoc_natAdd0', Tele.foldr, Ctx.substN, fin_append_two,
      fin_append_three] $[$loc]?)

/-! ## Carriers and relations -/

/-- The fibre of `f` over `b`, as a subset of `A`. -/
noncomputable def fibSet (A f b : ZFSet.{u}) : ZFSet.{u} := A.sep fun a => Aczel.app f a = b

theorem mem_fibSet {A f b a : ZFSet.{u}} : a ∈ fibSet A f b ↔ a ∈ A ∧ Aczel.app f a = b := by
  rw [fibSet, mem_sep]

/-- The assembly of `Fiber f b`: the fibre, with the realizers of `A`. -/
noncomputable def fibCode (A f b : ZFSet.{u}) : ZFSet.{u} :=
  mkCode (fibSet (fst A) f b) fun a v => RelZ A a v

theorem fibCode_mem {A : ZFSet.{u}} (f b : ZFSet.{u}) (hA : A ∈ V.{u} 1) :
    fibCode A f b ∈ V.{u} 1 := by
  refine mkCode_mem ?_ _
  have h : fst A ∈ U_ 0 := fst_mem_of_mem_V hA
  exact sep_mem_type h

/-- **The relational `Fiber`** over related indices `b₁ ~ b₂` with witness `wb`: the witnesses
`wa` of `a₁ ~ a₂` (in `RA`) that the relational denotation `fR` of `f` sends to `wb`. -/
noncomputable def fibRel (A₁ A₂ f₁ f₂ RA fR b₁ b₂ wb : ZFSet.{u}) : ZFSet.{u} :=
  Aczel.lam (fibSet A₁ f₁ b₁) fun a₁ => Aczel.lam (fibSet A₂ f₂ b₂) fun a₂ =>
    (Aczel.app (Aczel.app RA a₁) a₂).sep fun wa =>
      Aczel.app (Aczel.app (Aczel.app fR a₁) a₂) wa = wb

theorem fibRel_app {A₁ A₂ f₁ f₂ RA fR b₁ b₂ wb a₁ a₂ : ZFSet.{u}} (h₁ : a₁ ∈ fibSet A₁ f₁ b₁)
    (h₂ : a₂ ∈ fibSet A₂ f₂ b₂) :
    Aczel.app (Aczel.app (fibRel A₁ A₂ f₁ f₂ RA fR b₁ b₂ wb) a₁) a₂ =
      (Aczel.app (Aczel.app RA a₁) a₂).sep fun wa =>
        Aczel.app (Aczel.app (Aczel.app fR a₁) a₂) wa = wb := by
  rw [fibRel, Aczel.app_lam h₁, Aczel.app_lam h₂]

theorem fibRel_mem {A₁ A₂ f₁ f₂ RA fR b₁ b₂ wb : ZFSet.{u}} (hA : RA ∈ SetModel.relSet 1 A₁ A₂) :
    fibRel A₁ A₂ f₁ f₂ RA fR b₁ b₂ wb ∈ SetModel.relSet 1 (fibSet A₁ f₁ b₁) (fibSet A₂ f₂ b₂) := by
  unfold SetModel.relSet at hA
  refine aczel_lam_mem_pi fun a₁ h₁ => aczel_lam_mem_pi fun a₂ h₂ => ?_
  have k₀ : Aczel.app RA a₁ ∈ Aczel.pi A₂ fun _ => S_ 1 :=
    aczel_app_mem_pi hA (mem_fibSet.mp h₁).1
  have k : Aczel.app (Aczel.app RA a₁) a₂ ∈ S_ 1 := aczel_app_mem_pi k₀ (mem_fibSet.mp h₂).1
  exact sep_mem_type k

/-! ## The atoms -/

/-- The atoms of a `Fiber` head in an assembly model. -/
structure AsmFibAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive fibSig)) : Prop where
  ind : ∀ s ls vps vis, ε (.ind η s ls vps vis) = fibCode (vps 0) (vps 2) (vis 0)
  ctor : ∀ s c ls vps vfds vrec, ε (.ctor η s c ls vps vfds vrec) = vfds 0
  recr : ∀ s ls l vps vms vmins vis vmaj,
    ε (.recr η s ls l vps vms vmins vis vmaj) = Aczel.app (vmins s 0) vmaj

/-- The relational atoms of a `Fiber` head (arguments are triples `((x₁, x₂), xR)`). -/
structure RelFibAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive fibSig)) : Prop where
  ind : ∀ s ls ps is, εR (.ind η s ls ps is) =
    fibRel (fst (fst (fst (ps 0)))) (fst (snd (fst (ps 0)))) (fst (fst (ps 2))) (snd (fst (ps 2)))
      (snd (ps 0)) (snd (ps 2)) (fst (fst (is 0))) (snd (fst (is 0))) (snd (is 0))
  ctor : ∀ s c ls ps fds recs, εR (.ctor η s c ls ps fds recs) = snd (fds 0)
  recr : ∀ s ls l ps ms mins is maj, εR (.recr η s ls l ps ms mins is maj) =
    Aczel.app (Aczel.app (Aczel.app (snd (mins s 0)) (fst (fst maj))) (snd (fst maj))) (snd maj)

variable {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive fibSig)}

theorem relAsmIndRulesS_fib (S₁ : AsmFibAtoms ε₁ η) (S₂ : AsmFibAtoms ε₂ η)
    (R : RelFibAtoms εR η) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR (fibBlock (ζ := ζ)) η ls where
  ind := by
    intro n γ₁ γ₂ ρ s ps₁ ps₂ is₁ is₂ hps his
    obtain rfl := Fin.eq_zero s
    have hp := hps 0
    have hA₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ 0) ∈
        (relAsmH rp₁ rp₂).Z₁.car (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (.sort (.succ .zero))) :=
      hp.2.1.mem
    have hA₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ 0) ∈
        (relAsmH rp₁ rp₂).Z₂.car (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (.sort (.succ .zero))) :=
      hp.2.2.mem
    have hAR : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ 0) ∈
        witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.sort (.succ .zero))
          (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ 0))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ 0)) := hp.1.2
    have hV₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ 0) ∈ V.{u} 1 := by
      change _ ∈ fst (zsort 1) at hA₁
      rwa [zsort, fst_mkCode] at hA₁
    have hV₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ 0) ∈ V.{u} 1 := by
      change _ ∈ fst (zsort 1) at hA₂
      rwa [zsort, fst_mkCode] at hA₂
    rw [witH_sort (relAsmH rp₁ rp₂) _ _ _ γ₁ γ₂ ρ (.succ .zero) hA₁ hA₂] at hAR
    change _ ∈ SetModel.relSet 1 (fst _) (fst _) at hAR
    refine ⟨?_, ?_⟩
    · have e1 : (fun p => ZFSet.pair (ZFSet.pair (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ p))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ p))) (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p))) =
          (fun p => ZFSet.pair (ZFSet.pair (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₂ p))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₂ p))) (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₂ p))) := by
        funext p; rw [(hps p).1.1, (hps p).2.1.eq, (hps p).2.2.eq]
      have e2 : (fun i => ZFSet.pair (ZFSet.pair (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (is₁ i))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (is₁ i))) (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (is₁ i))) =
          (fun i => ZFSet.pair (ZFSet.pair (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (is₂ i))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (is₂ i))) (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (is₂ i))) := by
        funext i; rw [(his i).1.1, (his i).2.1.eq, (his i).2.2.eq]
      simp only [tmH, e1, e2]
    · simp only [witH, tmH, zden, S₁.ind, S₂.ind, R.ind, fst_pair, snd_pair]
      rw [show Level.eval ![] (InstLevel.inst ls (Level.succ Level.zero : Level 0)) = 1 from rfl,
        relAsmH_app_uR (fibCode_mem _ _ hV₁) (fibCode_mem _ _ hV₂)]
      simp only [fibCode, fst_mkCode]
      exact fibRel_mem hAR
  ctor := by
    intro n γ₁ γ₂ ρ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    have hf := hfds 0
    have hx₁ := hf.2.1.mem
    have hx₂ := hf.2.2.mem
    have hxR := hf.1.2
    simp! [fibMkCtor] at hx₁ hx₂ hxR
    refine ⟨?_, ?_⟩
    · simp only [tmH, R.ctor, snd_pair]
      exact hf.1.1
    · simp only [witH, tmH, zden, R.ind, R.ctor, S₁.ctor, S₂.ctor, fst_pair, snd_pair]
      fibsimp
      erw [fibRel_app (mem_fibSet.mpr ⟨hx₁, rfl⟩) (mem_fibSet.mpr ⟨hx₂, rfl⟩)]
      exact mem_sep.mpr ⟨hxR, rfl⟩
  recr := by
    intro n γ₁ γ₂ ρ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    obtain rfl := Fin.eq_zero s
    have hj1 := hmaj.2.1.mem
    have hj2 := hmaj.2.2.mem
    change zden _ ε₁ ![] γ₁ maj₁ ∈ fst (ε₁ _) at hj1
    change zden _ ε₂ ![] γ₂ maj₁ ∈ fst (ε₂ _) at hj2
    rw [S₁.ind, fibCode, fst_mkCode] at hj1
    rw [S₂.ind, fibCode, fst_mkCode] at hj2
    have hj := hmaj.1.2
    simp only [witH, tmH, R.ind, fst_pair, snd_pair] at hj
    rw [fibRel_app hj1 hj2, mem_sep] at hj
    obtain ⟨hwa, hwb⟩ := hj
    obtain ⟨ha₁, hb₁⟩ := mem_fibSet.mp hj1
    obtain ⟨ha₂, hb₂⟩ := mem_fibSet.mp hj2
    have hm1t₁ : zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 0) ∈
        (asmZ rp₁).car (zden (asmZ rp₁) ε₁ ![] γ₁ (.forallE _ _)) := (hmins 0 0).2.1.mem
    have hm1t₂ : zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 0) ∈
        (asmZ rp₂).car (zden (asmZ rp₂) ε₂ ![] γ₂ (.forallE _ _)) := (hmins 0 0).2.2.mem
    have hm1R : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 0) ∈
        witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE _ _) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 0))
          (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 0)) := (hmins 0 0).1.2
    have k := rwitH_forallE_app hm1t₁ hm1t₂ hm1R
      (a₁ := zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₁) (a₂ := zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₁)
      (w := tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₁) (by fibsimp; exact ha₁)
      (by fibsimp; exact ha₂) (by fibsimp; simp only [witH]; exact hwa)
    fibsimp at k
    simp only [witH, tmH, tmH_wk] at k
    fibsimp at k
    simp only [S₁.ctor, S₂.ctor, R.ctor, snd_pair, snoc_natAdd0] at k
    have e₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₂ = zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₁ :=
      hmaj.2.1.eq.symm
    have e₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₂ = zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₁ :=
      hmaj.2.2.eq.symm
    have eR : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₂ = tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₁ :=
      hmaj.1.1.symm
    refine ⟨?_, ?_⟩
    · simp only [tmH, R.recr, fst_pair, snd_pair, e₁, e₂, eR, (hmins 0 0).1.1]
    · simp only [witH, tmH, R.recr, fst_pair, snd_pair]
      fibsimp
      simp only [S₁.recr, S₂.recr]
      rw [← hb₁, ← hb₂, ← hwb]
      simp only [tmH_wk] at k ⊢; exact k
  iota := by
    intro n γ₁ γ₂ ρ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    have hf := hfds 0
    have hx₁ := hf.2.1.mem
    have hx₂ := hf.2.2.mem
    have hxR := hf.1.2
    simp! [fibMkCtor] at hx₁ hx₂ hxR
    have hm1t₁ : zden (asmZ rp₁) ε₁ ![] γ₁ (mins 0 0) ∈
        (asmZ rp₁).car (zden (asmZ rp₁) ε₁ ![] γ₁ (.forallE _ _)) := (hmins 0 0).2.1.mem
    have hm1t₂ : zden (asmZ rp₂) ε₂ ![] γ₂ (mins 0 0) ∈
        (asmZ rp₂).car (zden (asmZ rp₂) ε₂ ![] γ₂ (.forallE _ _)) := (hmins 0 0).2.2.mem
    have hm1R : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins 0 0) ∈
        witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE _ _) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins 0 0))
          (zden (asmZ rp₂) ε₂ ![] γ₂ (mins 0 0)) := (hmins 0 0).1.2
    have k := rwitH_forallE_app hm1t₁ hm1t₂ hm1R
      (a₁ := zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds 0))
      (a₂ := zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds 0))
      (w := tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (fds 0)) (by fibsimp; exact hx₁)
      (by fibsimp; exact hx₂) (by fibsimp; simp only [witH]; exact hxR)
    fibsimp at k
    simp only [witH, tmH, tmH_wk] at k
    fibsimp at k
    simp only [S₁.ctor, S₂.ctor, R.ctor, snd_pair, snoc_natAdd0] at k
    refine ⟨?_, ?_⟩
    · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH, R.recr, R.ctor, S₁.ctor, S₂.ctor,
        fst_pair, snd_pair, zden]
      fibsimp
    · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
      fibsimp
      simp only [S₁.recr, S₂.recr, S₁.ctor, S₂.ctor, R.ctor, R.recr, fst_pair, snd_pair]
      simp only [tmH_wk] at k ⊢; exact k
  etaStruct := by
    intro n γ₁ γ₂ ρ s c ps is maj h
    exact (h.no_indices.false (0 : Fin 1)).elim

end NaturalModel.Asm
