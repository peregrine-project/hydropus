import NaturalModel.RelAsmList

open Metalean.OldSet

/-!
# `Prod` as an inductive block in the model of relational assemblies

`prodBlock`: `Prod (α β : Type)` (two parameters, one constructor `pair` with two ordinary fields
of types `α` and `β`). The block is a structure in Metalean's sense (`Inductive.IsStructure`), so
unlike the earlier blocks (`enumBlock`, `natBlock`, `optBlock`, `listBlock`) the rule `etaStruct`
is not vacuous: the rebuilt pair of the two projections (which are recursors) has the denotations
and the relational denotation of the major premise.

The relational `Prod` (`prodRel`) is the product of the relations of the parameters: the
witnesses of `(a₁, b₁) ~ (a₂, b₂)` are the pairs of a witness of `a₁ ~ a₂` and a witness of
`b₁ ~ b₂`.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel NaturalModel.ZSem NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-! ## The block -/

@[reducible] def prodPairSig : CtorSig 1 where
  nfields := 2
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

@[reducible] def prodSig : IndSig where
  nlevels := 0
  nparams := 2
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := prodPairSig

def prodPairCtor (s : Fin 1) : Ctor ζ prodSig s prodPairSig where
  ordinary
    | ⟨0, _⟩ => ⟨.var 0, .succ .zero⟩
    | ⟨1, _⟩ => ⟨.var 1, .succ .zero⟩
  recursive f := ![] f
  targetIndices i := ![] i

/-- `Prod (α β : Type)`. -/
@[reducible] def prodBlock : Inductive ζ prodSig where
  params := .snoc (.snoc .nil (.sort (.succ .zero))) (.sort (.succ .zero))
  indices _ := .nil
  level := .succ .zero
  ctors s _ := prodPairCtor s

theorem snoc2_a {α : Type*} {n : Nat} (γ : Fin n → α) (a b : α) (h : 0 < 2) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) γ a) b (Fin.natAdd n ⟨0, h⟩) = a := by
  have : (Fin.natAdd n ⟨0, h⟩ : Fin (n + 2)) = (Fin.last n).castSucc := Fin.ext (by simp)
  rw [this, Fin.snoc_castSucc, Fin.snoc_last]

theorem snoc2_b {α : Type*} {n : Nat} (γ : Fin n → α) (a b : α) (h : 1 < 2) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) γ a) b (Fin.natAdd n ⟨1, h⟩) = b := by
  have : (Fin.natAdd n ⟨1, h⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by simp)
  rw [this, Fin.snoc_last]

theorem snoc2_a' {α : Type*} {n : Nat} (γ : Fin n → α) (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) γ a) b (Fin.natAdd n (0 : Fin 2)) = a :=
  snoc2_a γ a b Nat.zero_lt_two

theorem snoc2_b' {α : Type*} {n : Nat} (γ : Fin n → α) (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) γ a) b (Fin.natAdd n (1 : Fin 2)) = b :=
  snoc2_b γ a b Nat.one_lt_two

theorem subst_lift_one {n : Nat} (σ : Fin 2 → Expr ζ 0 n) :
    Subst.lift σ 1 = (σ ⟨1, Nat.one_lt_two⟩).wk := by
  simp [Subst.lift]

/-- Unfolding of the telescopes of `prodBlock`. -/
syntax "prodsimp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| prodsimp $[$loc]?) => `(tactic| simp! [Inductive.caseFnType, Inductive.caseTele,
      Inductive.caseType, Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary,
      CtorSig.caseRecursive, Ctor.targetIndex, prodPairCtor, Ctor.fieldTele,
      Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
      Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams,
      RecField.instantiatedType, Ctor.ihType, RecField.ihType, Ctx.pi,
      RecField.instantiatedIndices, RecField.instantiatedTelescope, Ctor.ihTypeWith,
      CtorSig.fieldOrdinary, CtorSig.fieldRecursive, Inductive.paramType, zden, zden_wk,
      Fin.snoc_last, snoc_natAdd0, snoc_natAdd0', Tele.foldr, Ctx.substN, snoc2_a, snoc2_b,
      subst_lift_one, Ctx.ofEntries, Ctor.ordinaryTeleAux] $[$loc]?)

/-! ## Carriers and relations -/

/-- The assembly of `A × B`, with realizers `cp wa wb` of `(a, b)` for realizers `wa` of `a` and
`wb` of `b`. -/
noncomputable def prodCode (cp : LBTerm → LBTerm → LBTerm) (A B : ZFSet.{u}) : ZFSet.{u} :=
  mkCode (prod (fst A) (fst B)) fun p v =>
    ∃ x y wx wy, p = pair x y ∧ RelZ A x wx ∧ RelZ B y wy ∧ v = cp wx wy

theorem prodCode_mem (cp : LBTerm → LBTerm → LBTerm) {A B : ZFSet.{u}} (hA : A ∈ V.{u} 1)
    (hB : B ∈ V.{u} 1) : prodCode cp A B ∈ V.{u} 1 := by
  refine mkCode_mem ?_ _
  have h₁ : fst A ∈ U_ 0 := fst_mem_of_mem_V hA
  have h₂ : fst B ∈ U_ 0 := fst_mem_of_mem_V hB
  exact prod_mem_type h₁ h₂

/-- **The relational `Prod`**: the product of the relations `RA` (between `A₁`, `A₂`) and `RB`
(between `B₁`, `B₂`). -/
noncomputable def prodRel (A₁ B₁ A₂ B₂ RA RB : ZFSet.{u}) : ZFSet.{u} :=
  Aczel.lam (prod A₁ B₁) fun p₁ => Aczel.lam (prod A₂ B₂) fun p₂ =>
    prod (Aczel.app (Aczel.app RA (fst p₁)) (fst p₂)) (Aczel.app (Aczel.app RB (snd p₁)) (snd p₂))

theorem prodRel_app {A₁ B₁ A₂ B₂ RA RB a₁ b₁ a₂ b₂ : ZFSet.{u}} (ha₁ : a₁ ∈ A₁) (hb₁ : b₁ ∈ B₁)
    (ha₂ : a₂ ∈ A₂) (hb₂ : b₂ ∈ B₂) :
    Aczel.app (Aczel.app (prodRel A₁ B₁ A₂ B₂ RA RB) (pair a₁ b₁)) (pair a₂ b₂) =
      prod (Aczel.app (Aczel.app RA a₁) a₂) (Aczel.app (Aczel.app RB b₁) b₂) := by
  rw [prodRel, Aczel.app_lam (pair_mem_prod.mpr ⟨ha₁, hb₁⟩),
    Aczel.app_lam (pair_mem_prod.mpr ⟨ha₂, hb₂⟩), fst_pair, fst_pair, snd_pair, snd_pair]

theorem prodRel_mem {A₁ B₁ A₂ B₂ RA RB : ZFSet.{u}} (hA : RA ∈ SetModel.relSet 1 A₁ A₂)
    (hB : RB ∈ SetModel.relSet 1 B₁ B₂) :
    prodRel A₁ B₁ A₂ B₂ RA RB ∈ SetModel.relSet 1 (prod A₁ B₁) (prod A₂ B₂) := by
  unfold SetModel.relSet at hA hB
  refine aczel_lam_mem_pi fun p₁ h₁ => aczel_lam_mem_pi fun p₂ h₂ => ?_
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_prod.mp h₁
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_prod.mp h₂
  simp only [fst_pair, snd_pair]
  have kA₀ : Aczel.app RA a₁ ∈ Aczel.pi A₂ fun _ => S_ 1 := aczel_app_mem_pi hA ha₁
  have kA : Aczel.app (Aczel.app RA a₁) a₂ ∈ S_ 1 := aczel_app_mem_pi kA₀ ha₂
  have kB₀ : Aczel.app RB b₁ ∈ Aczel.pi B₂ fun _ => S_ 1 := aczel_app_mem_pi hB hb₁
  have kB : Aczel.app (Aczel.app RB b₁) b₂ ∈ S_ 1 := aczel_app_mem_pi kB₀ hb₂
  exact prod_mem_type kA kB

/-! ## The atoms -/

/-- The atoms of a `Prod` head in an assembly model. -/
structure AsmProdAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive prodSig))
    (cp : LBTerm → LBTerm → LBTerm) : Prop where
  ind : ∀ s ls vps vis, ε (.ind η s ls vps vis) =
    prodCode cp (vps ⟨0, Nat.zero_lt_two⟩) (vps ⟨1, Nat.one_lt_two⟩)
  ctor : ∀ s c ls vps vfds vrec, ε (.ctor η s c ls vps vfds vrec) =
    pair (vfds ⟨0, Nat.zero_lt_two⟩) (vfds ⟨1, Nat.one_lt_two⟩)
  recr : ∀ s ls l vps vms vmins vis x y,
    ε (.recr η s ls l vps vms vmins vis (pair x y)) = Aczel.app (Aczel.app (vmins s 0) x) y

/-- The relational atoms of a `Prod` head (arguments are triples `((x₁, x₂), xR)`). -/
structure RelProdAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive prodSig)) : Prop where
  ind : ∀ s ls ps is, εR (.ind η s ls ps is) =
    prodRel (fst (fst (fst (ps ⟨0, Nat.zero_lt_two⟩)))) (fst (fst (fst (ps ⟨1, Nat.one_lt_two⟩))))
      (fst (snd (fst (ps ⟨0, Nat.zero_lt_two⟩)))) (fst (snd (fst (ps ⟨1, Nat.one_lt_two⟩))))
      (snd (ps ⟨0, Nat.zero_lt_two⟩)) (snd (ps ⟨1, Nat.one_lt_two⟩))
  ctor : ∀ s c ls ps fds recs, εR (.ctor η s c ls ps fds recs) =
    pair (snd (fds ⟨0, Nat.zero_lt_two⟩)) (snd (fds ⟨1, Nat.one_lt_two⟩))
  recr : ∀ s ls l ps ms mins is maj a₁ b₁ a₂ b₂, fst (fst maj) = pair a₁ b₁ →
    snd (fst maj) = pair a₂ b₂ → εR (.recr η s ls l ps ms mins is maj) =
      Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (snd (mins s 0)) a₁) a₂)
        (fst (snd maj))) b₁) b₂) (snd (snd maj))

variable {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}}
  {η : Head ζ (.inductive prodSig)} {cp₁ cp₂ : LBTerm → LBTerm → LBTerm}

/-- The minor premise of `Prod.rec` at related components. -/
theorem prod_minor_key (S₁ : AsmProdAtoms ε₁ η cp₁) (S₂ : AsmProdAtoms ε₂ η cp₂)
    (R : RelProdAtoms εR η) {ls : Fin 0 → Level 0} {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
    {ps₁ : Fin prodSig.nparams → Expr ζ 0 n} {ms₁ : Fin prodSig.nsorts → Expr ζ 0 n}
    {m₁ m₂ : Expr ζ 0 n}
    (hm : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ m₁ m₂
      ((prodBlock (ζ := ζ)).caseFnType η ls ps₁ ms₁ 0 0))
    {a₁ a₂ wa b₁ b₂ wb : ZFSet.{u}}
    (ha₁ : a₁ ∈ fst (zden (asmZ rp₁) ε₁ ![] γ₁ (ps₁ ⟨0, Nat.zero_lt_two⟩)))
    (ha₂ : a₂ ∈ fst (zden (asmZ rp₂) ε₂ ![] γ₂ (ps₁ ⟨0, Nat.zero_lt_two⟩)))
    (hwa : wa ∈ Aczel.app (Aczel.app (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ ⟨0, Nat.zero_lt_two⟩)) a₁) a₂)
    (hb₁ : b₁ ∈ fst (zden (asmZ rp₁) ε₁ ![] γ₁ (ps₁ ⟨1, Nat.one_lt_two⟩)))
    (hb₂ : b₂ ∈ fst (zden (asmZ rp₂) ε₂ ![] γ₂ (ps₁ ⟨1, Nat.one_lt_two⟩)))
    (hwb : wb ∈ Aczel.app (Aczel.app (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ ⟨1, Nat.one_lt_two⟩)) b₁) b₂) :
    Aczel.app (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ m₁) a₁) b₁ ∈
        fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (pair a₁ b₁)) ∧
      Aczel.app (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ m₁) a₂) b₂ ∈
        fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (pair a₂ b₂)) ∧
      Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
        (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ m₁) a₁) a₂) wa) b₁) b₂) wb ∈
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 0)) (pair a₁ b₁)) (pair a₂ b₂)) (pair wa wb))
          (Aczel.app (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ m₁) a₁) b₁))
          (Aczel.app (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ m₁) a₂) b₂) := by
  have hm1t₁ : zden (asmZ rp₁) ε₁ ![] γ₁ m₁ ∈
      (asmZ rp₁).car (zden (asmZ rp₁) ε₁ ![] γ₁ (.forallE _ _)) := hm.2.1.mem
  have hm1t₂ : zden (asmZ rp₂) ε₂ ![] γ₂ m₁ ∈
      (asmZ rp₂).car (zden (asmZ rp₂) ε₂ ![] γ₂ (.forallE _ _)) := hm.2.2.mem
  have hm1R : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ m₁ ∈
      witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE _ _) (zden (asmZ rp₁) ε₁ ![] γ₁ m₁)
        (zden (asmZ rp₂) ε₂ ![] γ₂ m₁) := hm.1.2
  have c₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 0 ls vps vfds vrec) =
      pair (vfds ⟨0, Nat.zero_lt_two⟩) (vfds ⟨1, Nat.one_lt_two⟩) :=
    fun vps vfds vrec => S₁.ctor 0 0 ls vps vfds vrec
  have c₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 0 ls vps vfds vrec) =
      pair (vfds ⟨0, Nat.zero_lt_two⟩) (vfds ⟨1, Nat.one_lt_two⟩) :=
    fun vps vfds vrec => S₂.ctor 0 0 ls vps vfds vrec
  have cR : ∀ ps fds recs, εR (.ctor η 0 0 ls ps fds recs) =
      pair (snd (fds ⟨0, Nat.zero_lt_two⟩)) (snd (fds ⟨1, Nat.one_lt_two⟩)) :=
    fun ps fds recs => R.ctor 0 0 ls ps fds recs
  have k1 := rwitH_forallE_app hm1t₁ hm1t₂ hm1R (a₁ := a₁) (a₂ := a₂) (w := wa)
    (by prodsimp; exact ha₁) (by prodsimp; exact ha₂) (by prodsimp; simp only [witH]; exact hwa)
  have x₁ := car_app_forallE hm1t₁ (x := a₁) (by prodsimp; exact ha₁)
  have x₂ := car_app_forallE hm1t₂ (x := a₂) (by prodsimp; exact ha₂)
  have k2 := rwitH_forallE_app x₁ x₂ k1 (a₁ := b₁) (a₂ := b₂) (w := wb)
    (by prodsimp; exact hb₁) (by prodsimp; exact hb₂)
    (by prodsimp; simp only [witH, tmH_wk]; exact hwb)
  have y₁ := car_app_forallE x₁ (x := b₁) (by prodsimp; exact hb₁)
  have y₂ := car_app_forallE x₂ (x := b₂) (by prodsimp; exact hb₂)
  prodsimp at y₁ y₂ k2
  simp only [witH, tmH, tmH_wk] at k2
  prodsimp at k2
  simp only [c₁, c₂, cR, snd_pair, snoc2_a, snoc2_b] at y₁ y₂ k2
  rw [tmH_wk, tmH_wk] at k2; exact ⟨y₁, y₂, k2⟩

theorem relAsmIndRulesS_prod (S₁ : AsmProdAtoms ε₁ η cp₁) (S₂ : AsmProdAtoms ε₂ η cp₂)
    (R : RelProdAtoms εR η) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR (prodBlock (ζ := ζ)) η ls where
  ind := by
    intro n γ₁ γ₂ ρ s ps₁ ps₂ is₁ is₂ hps his
    have hp := hps ⟨0, Nat.zero_lt_two⟩
    have hq := hps ⟨1, Nat.one_lt_two⟩
    have hA₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ ⟨0, Nat.zero_lt_two⟩) ∈
        (relAsmH rp₁ rp₂).Z₁.car (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (.sort (.succ .zero))) :=
      hp.2.1.mem
    have hA₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ ⟨0, Nat.zero_lt_two⟩) ∈
        (relAsmH rp₁ rp₂).Z₂.car (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (.sort (.succ .zero))) :=
      hp.2.2.mem
    have hB₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ ⟨1, Nat.one_lt_two⟩) ∈
        (relAsmH rp₁ rp₂).Z₁.car (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (.sort (.succ .zero))) :=
      hq.2.1.mem
    have hB₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ ⟨1, Nat.one_lt_two⟩) ∈
        (relAsmH rp₁ rp₂).Z₂.car (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (.sort (.succ .zero))) :=
      hq.2.2.mem
    have hAR : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ ⟨0, Nat.zero_lt_two⟩) ∈
        witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.sort (.succ .zero))
          (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ ⟨0, Nat.zero_lt_two⟩))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ ⟨0, Nat.zero_lt_two⟩)) := hp.1.2
    have hBR : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ ⟨1, Nat.one_lt_two⟩) ∈
        witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.sort (.succ .zero))
          (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ ⟨1, Nat.one_lt_two⟩))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ ⟨1, Nat.one_lt_two⟩)) := hq.1.2
    have hV₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ ⟨0, Nat.zero_lt_two⟩) ∈ V.{u} 1 := by
      change _ ∈ fst (zsort 1) at hA₁
      rwa [zsort, fst_mkCode] at hA₁
    have hV₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ ⟨0, Nat.zero_lt_two⟩) ∈ V.{u} 1 := by
      change _ ∈ fst (zsort 1) at hA₂
      rwa [zsort, fst_mkCode] at hA₂
    have hW₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ ⟨1, Nat.one_lt_two⟩) ∈ V.{u} 1 := by
      change _ ∈ fst (zsort 1) at hB₁
      rwa [zsort, fst_mkCode] at hB₁
    have hW₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ ⟨1, Nat.one_lt_two⟩) ∈ V.{u} 1 := by
      change _ ∈ fst (zsort 1) at hB₂
      rwa [zsort, fst_mkCode] at hB₂
    rw [witH_sort (relAsmH rp₁ rp₂) _ _ _ γ₁ γ₂ ρ (.succ .zero) hA₁ hA₂] at hAR
    rw [witH_sort (relAsmH rp₁ rp₂) _ _ _ γ₁ γ₂ ρ (.succ .zero) hB₁ hB₂] at hBR
    change _ ∈ SetModel.relSet 1 (fst _) (fst _) at hAR hBR
    refine ⟨?_, ?_⟩
    · simp only [tmH, R.ind, fst_pair, snd_pair, hp.1.1, hp.2.1.eq, hp.2.2.eq, hq.1.1, hq.2.1.eq,
        hq.2.2.eq]
    · simp only [witH, tmH, zden, S₁.ind, S₂.ind, R.ind, fst_pair, snd_pair]
      rw [show Level.eval ![] (InstLevel.inst ls (Level.succ Level.zero : Level 0)) = 1 from rfl,
        relAsmH_app_uR (prodCode_mem _ hV₁ hW₁) (prodCode_mem _ hV₂ hW₂)]
      simp only [prodCode, fst_mkCode]
      exact prodRel_mem hAR hBR
  ctor := by
    intro n γ₁ γ₂ ρ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    have hf := hfds ⟨0, Nat.zero_lt_two⟩
    have hg := hfds ⟨1, Nat.one_lt_two⟩
    have hx₁ := hf.2.1.mem
    have hx₂ := hf.2.2.mem
    have hxR := hf.1.2
    have hy₁ := hg.2.1.mem
    have hy₂ := hg.2.2.mem
    have hyR := hg.1.2
    simp! [prodPairCtor] at hx₁ hx₂ hxR hy₁ hy₂ hyR
    refine ⟨?_, ?_⟩
    · simp only [tmH, R.ctor, snd_pair]
      rw [hf.1.1, hg.1.1]
    · simp only [witH, tmH, zden, R.ind, R.ctor, S₁.ctor, S₂.ctor, fst_pair, snd_pair]
      erw [prodRel_app hx₁ hy₁ hx₂ hy₂]
      exact pair_mem_prod.mpr ⟨hxR, hyR⟩
  recr := by
    intro n γ₁ γ₂ ρ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    obtain rfl := Fin.eq_zero s
    have hj1 := hmaj.2.1.mem
    have hj2 := hmaj.2.2.mem
    change zden _ ε₁ ![] γ₁ maj₁ ∈ fst (ε₁ _) at hj1
    change zden _ ε₂ ![] γ₂ maj₁ ∈ fst (ε₂ _) at hj2
    rw [S₁.ind, prodCode, fst_mkCode] at hj1
    rw [S₂.ind, prodCode, fst_mkCode] at hj2
    obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := mem_prod.mp hj1
    obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := mem_prod.mp hj2
    have hj := hmaj.1.2
    simp only [witH, tmH, R.ind, fst_pair, snd_pair] at hj
    rw [h1, h2, prodRel_app ha₁ hb₁ ha₂ hb₂] at hj
    obtain ⟨wa, hwa, wb, hwb, hw⟩ := mem_prod.mp hj
    have e₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₂ = zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₁ :=
      hmaj.2.1.eq.symm
    have e₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₂ = zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₁ :=
      hmaj.2.2.eq.symm
    have eR : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₂ = tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj₁ :=
      hmaj.1.1.symm
    obtain ⟨-, -, key⟩ := prod_minor_key S₁ S₂ R (hmins 0 0) ha₁ ha₂ hwa hb₁ hb₂ hwb
    refine ⟨?_, ?_⟩
    · simp only [tmH]
      rw [R.recr _ _ _ _ _ _ _ _ a₁ b₁ a₂ b₂ (by simp only [fst_pair]; exact h1)
          (by simp only [fst_pair, snd_pair]; exact h2),
        R.recr _ _ _ _ _ _ _ _ a₁ b₁ a₂ b₂ (by simp only [fst_pair]; rw [e₁]; exact h1)
          (by simp only [fst_pair, snd_pair]; rw [e₂]; exact h2)]
      simp only [snd_pair, eR, (hmins 0 0).1.1]
    · simp only [witH, tmH]
      rw [R.recr _ _ _ _ _ _ _ _ a₁ b₁ a₂ b₂ (by simp only [fst_pair]; exact h1)
          (by simp only [fst_pair, snd_pair]; exact h2)]
      prodsimp
      simp only [h1, h2, hw, fst_pair, snd_pair, S₁.recr, S₂.recr]
      exact key
  iota := by
    intro n γ₁ γ₂ ρ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    have hf := hfds ⟨0, Nat.zero_lt_two⟩
    have hg := hfds ⟨1, Nat.one_lt_two⟩
    have hx₁ := hf.2.1.mem
    have hx₂ := hf.2.2.mem
    have hxR := hf.1.2
    have hy₁ := hg.2.1.mem
    have hy₂ := hg.2.2.mem
    have hyR := hg.1.2
    simp! [prodPairCtor] at hx₁ hx₂ hxR hy₁ hy₂ hyR
    obtain ⟨-, -, k⟩ := prod_minor_key S₁ S₂ R (hmins 0 0) hx₁ hx₂ hxR hy₁ hy₂ hyR
    refine ⟨?_, ?_⟩
    · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH]
      rw [R.recr _ _ _ _ _ _ _ _ (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds ⟨0, Nat.zero_lt_two⟩))
        (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds ⟨1, Nat.one_lt_two⟩))
        (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds ⟨0, Nat.zero_lt_two⟩))
        (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds ⟨1, Nat.one_lt_two⟩))
        (by simp only [fst_pair, zden, S₁.ctor]) (by simp only [fst_pair, snd_pair, zden, S₂.ctor])]
      prodsimp
      simp only [R.ctor, fst_pair, snd_pair]
      rfl
    · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
      rw [R.recr _ _ _ _ _ _ _ _ (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds ⟨0, Nat.zero_lt_two⟩))
        (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds ⟨1, Nat.one_lt_two⟩))
        (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds ⟨0, Nat.zero_lt_two⟩))
        (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds ⟨1, Nat.one_lt_two⟩))
        (by simp only [fst_pair, zden, S₁.ctor]) (by simp only [fst_pair, snd_pair, zden, S₂.ctor])]
      prodsimp
      simp only [S₁.ctor, S₂.ctor, R.ctor, fst_pair, snd_pair, S₁.recr, S₂.recr]
      exact k
  etaStruct := by
    intro n γ₁ γ₂ ρ s c ps is maj h hps hmaj
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    have hj1 := hmaj.2.1.mem
    have hj2 := hmaj.2.2.mem
    change zden _ ε₁ ![] γ₁ maj ∈ fst (ε₁ _) at hj1
    change zden _ ε₂ ![] γ₂ maj ∈ fst (ε₂ _) at hj2
    rw [S₁.ind, prodCode, fst_mkCode] at hj1
    rw [S₂.ind, prodCode, fst_mkCode] at hj2
    obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := mem_prod.mp hj1
    obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := mem_prod.mp hj2
    have hj := hmaj.1.2
    simp only [witH, tmH, R.ind, fst_pair, snd_pair] at hj
    rw [h1, h2, prodRel_app ha₁ hb₁ ha₂ hb₂] at hj
    obtain ⟨wa, hwa, wb, hwb, hw⟩ := mem_prod.mp hj
    have ha₁' : a₁ ∈ (relAsmH rp₁ rp₂).Z₁.car (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps 0)) := ha₁
    have hb₁' : b₁ ∈ (relAsmH rp₁ rp₂).Z₁.car (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps 1)) := hb₁
    have ha₂' : a₂ ∈ (relAsmH rp₁ rp₂).Z₂.car (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps 0)) := ha₂
    have hb₂' : b₂ ∈ (relAsmH rp₁ rp₂).Z₂.car (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps 1)) := hb₂
    have hwa' : wa ∈ Aczel.app (Aczel.app (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps 0)) a₁) a₂ := hwa
    have hwb' : wb ∈ Aczel.app (Aczel.app (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps 1)) b₁) b₂ := hwb
    have P0₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (h.projTerm η ls ps ⟨0, Nat.zero_lt_two⟩ maj) = a₁ := by
      rw [Inductive.IsStructure.projTerm, Inductive.IsStructure.projection]
      simp only [zden]
      rw [h1, S₁.recr]
      prodsimp
      simp only [Metalean.Ctor.ordinaryTeleAux, Metalean.Ctx.ofEntries]; prodsimp
      rw [Aczel.app_lam ha₁', Aczel.app_lam hb₁', snoc2_a']
    have P1₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (h.projTerm η ls ps ⟨1, Nat.one_lt_two⟩ maj) = b₁ := by
      rw [Inductive.IsStructure.projTerm, Inductive.IsStructure.projection]
      simp only [zden]
      rw [h1, S₁.recr]
      prodsimp
      simp only [Metalean.Ctor.ordinaryTeleAux, Metalean.Ctx.ofEntries]; prodsimp
      rw [Aczel.app_lam ha₁', Aczel.app_lam hb₁', snoc2_b']
    have P0₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (h.projTerm η ls ps ⟨0, Nat.zero_lt_two⟩ maj) = a₂ := by
      rw [Inductive.IsStructure.projTerm, Inductive.IsStructure.projection]
      simp only [zden]
      rw [h2, S₂.recr]
      prodsimp
      simp only [Metalean.Ctor.ordinaryTeleAux, Metalean.Ctx.ofEntries]; prodsimp
      rw [Aczel.app_lam ha₂', Aczel.app_lam hb₂', snoc2_a']
    have P1₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (h.projTerm η ls ps ⟨1, Nat.one_lt_two⟩ maj) = b₂ := by
      rw [Inductive.IsStructure.projTerm, Inductive.IsStructure.projection]
      simp only [zden]
      rw [h2, S₂.recr]
      prodsimp
      simp only [Metalean.Ctor.ordinaryTeleAux, Metalean.Ctx.ofEntries]; prodsimp
      rw [Aczel.app_lam ha₂', Aczel.app_lam hb₂', snoc2_b']
    have PR0 : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (h.projTerm η ls ps ⟨0, Nat.zero_lt_two⟩ maj) = wa := by
      rw [Inductive.IsStructure.projTerm, Inductive.IsStructure.projection]
      simp only [tmH]
      rw [R.recr _ _ _ _ _ _ _ _ a₁ b₁ a₂ b₂ (by simp only [fst_pair]; exact h1)
        (by simp only [fst_pair, snd_pair]; exact h2)]
      simp only [snd_pair, hw, fst_pair]
      prodsimp
      simp only [Metalean.Ctor.ordinaryTeleAux, Metalean.Ctx.ofEntries]; prodsimp
      try simp only [tmH_wk]
      rw [Aczel.app_lam ha₁', Aczel.app_lam ha₂', Aczel.app_lam hwa', Aczel.app_lam hb₁',
        Aczel.app_lam hb₂', Aczel.app_lam hwb', snoc2_a']
    have PR1 : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (h.projTerm η ls ps ⟨1, Nat.one_lt_two⟩ maj) = wb := by
      rw [Inductive.IsStructure.projTerm, Inductive.IsStructure.projection]
      simp only [tmH]
      rw [R.recr _ _ _ _ _ _ _ _ a₁ b₁ a₂ b₂ (by simp only [fst_pair]; exact h1)
        (by simp only [fst_pair, snd_pair]; exact h2)]
      simp only [snd_pair, hw, fst_pair]
      prodsimp
      simp only [Metalean.Ctor.ordinaryTeleAux, Metalean.Ctx.ofEntries]; prodsimp
      try simp only [tmH_wk]
      rw [Aczel.app_lam ha₁', Aczel.app_lam ha₂', Aczel.app_lam hwa', Aczel.app_lam hb₁',
        Aczel.app_lam hb₂', Aczel.app_lam hwb', snoc2_b']
    have T : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (h.rebuildTerm η ls ps maj) =
        tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ maj := by
      rw [Inductive.IsStructure.rebuildTerm]
      simp only [tmH, R.ctor, snd_pair]
      rw [PR0, PR1, hw]
    have Z1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (h.rebuildTerm η ls ps maj) =
        zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj := by
      rw [Inductive.IsStructure.rebuildTerm]
      simp only [zden, S₁.ctor]
      rw [P0₁, P1₁, h1]
    have Z2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (h.rebuildTerm η ls ps maj) =
        zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj := by
      rw [Inductive.IsStructure.rebuildTerm]
      simp only [zden, S₂.ctor]
      rw [P0₂, P1₂, h2]
    refine ⟨T, ?_⟩
    rw [T, Z1, Z2]
    exact hmaj.1.2

end NaturalModel.Asm
