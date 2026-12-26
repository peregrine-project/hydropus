import NaturalModel.Norm.Norm2Main

/-!
# `[Unit]` for Metalean's weak-head reduction and for `WHRedX`

Over `unitEnv` (one block: `Unit`, the enumeration with one constructor, in `Type`, a structure),
with `x : Unit`, `Unit.rec (fun _ => Type) Prop x ≡ Unit.rec (fun _ => Type) Prop Unit.unit`
(`recU_defeq`: `recrDF`, with `x ≡ Unit.unit` by `etaStruct`), and the right side reduces to
`Prop` by ι.

* **Metalean's `WHRed`** has no structure η: the left side is an irreducible neutral
  (`recU_var_irred`). A relation built on `WHRed` whose universe case requires the
  condition `NeCompatW` (comparable weak-head normal forms) fails on the two sides
  (`not_neCompatW_recU`). Its fundamental lemma therefore fails at `recU_defeq`, over `[Unit]`,
  an NF-A environment. `TyB2` is built on `WHRedX`.
* **`WHRedX`** (`Norm2WhnfX.lean`) η-expands the neutral major of a recursor of a structure:
  the left side reduces to the right side, both reduce to `Prop` (`recU_var_redX`), and the
  conclusion of the fundamental lemma at `recU_defeq` holds for `TyB2` (`fund_recU`).
-/

namespace NaturalModel.Norm

open Metalean Relation NaturalModel.Asm NaturalModel.Can

/-- The signatures of `unitEnv`. -/
abbrev ζU : Sigs := Sigs.nil.snoc (.inductive (enumSig 1))

/-- `[Unit]`. -/
def unitEnv : Env ζU := Env.nil.snoc (.inductive (enumBlock 1))

/-- The head of `Unit`. -/
abbrev ηU : Head ζU (.inductive (enumSig 1)) := .here

theorem unitEnv_block : (unitEnv.get ηU).block = enumBlock 1 := by
  show ((Entry.inductive _).map _).block = _
  rw [Entry.block_map]
  simp only [Entry.block, Inductive.map]
  unfold enumBlock
  congr 1
  funext s c
  simp only [Ctor.map, enumCtor]
  congr 1 <;> funext i <;> exact i.elim0

theorem unit_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (enumBlock 1 : Inductive ζ (enumSig 1)) where
  params := .nil
  indices _ := .nil
  ctors _ _ := {
    ordinary f := Fin.elim0 f
    recursive f := Fin.elim0 f
    targetIndices i := Fin.elim0 i
  }

theorem unitEnv_wf : EnvWF unitEnv := .snoc .nil (.inductive (unit_wf _))

theorem unitEnv_nfa : NFAEnv unitEnv :=
  .enum (by decide) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => .inr fun _ => le_rfl⟩
    .nil

/-- `Unit` is a structure. -/
theorem unit_structure : (unitEnv.get ηU).block.IsStructure 0 0 := by
  rw [unitEnv_block]
  exact ⟨fun s => Fin.eq_zero s, fun c => Fin.eq_zero c, ⟨fun i => i.elim0⟩, ⟨fun i => i.elim0⟩,
    .inr (by decide +kernel)⟩

/-! ## Terms and typings -/

theorem fin0_eq' {α : Sort _} (f g : Fin 0 → α) : f = g := funext fun i => i.elim0

/-- `Unit`. -/
def unitTy {n : Nat} : Expr ζU 0 n :=
  .ind ηU 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

/-- `Unit.unit`. -/
def unitC {n : Nat} : Expr ζU 0 n :=
  .ctor ηU 0 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

/-- The motive `fun _ : Unit => Type`. -/
def motU {n : Nat} : Expr ζU 0 n := .lam unitTy (.sort (.succ .zero))

/-- `Unit.rec (motive := fun _ => Type) Prop maj`. -/
def recU {n : Nat} (maj : Expr ζU 0 n) : Expr ζU 0 n :=
  .recr ηU 0 (fun i => i.elim0) (.succ (.succ .zero)) (fun i => i.elim0) (fun _ => motU)
    (fun _ _ => .sort .zero) (fun i => i.elim0) maj

variable {n : Nat} {Γ : Ctx ζU 0 0 n}

theorem ty_unit : unitEnv[Γ] ⊢ unitTy : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := unitEnv) (Γ := Γ) (η := ηU) (s := 0) (ls := fun i => i.elim0)
    (ps₁ := fun i => i.elim0) (ps₂ := fun i => i.elim0) (is₁ := fun i => i.elim0)
    (is₂ := fun i => i.elim0) (fun p => p.elim0) (fun i => i.elim0)
  rw [unitEnv_block] at h
  exact h

theorem ty_unitC : unitEnv[Γ] ⊢ unitC : unitTy := by
  have h := Defeq.ctorDF (E := unitEnv) (Γ := Γ) (η := ηU) (s := 0) (c := 0)
    (ls := fun i => i.elim0) (ps₁ := fun i => i.elim0) (ps₂ := fun i => i.elim0)
    (fds₁ := fun i => i.elim0) (fds₂ := fun i => i.elim0) (recFds₁ := fun i => i.elim0)
    (recFds₂ := fun i => i.elim0) (fieldLevels := fun i => i.elim0)
    (recFieldLevels := fun i => i.elim0)
    (fun p => p.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
    (by rw [fin0_eq' (((unitEnv.get ηU).block.ctors 0 0).targetIndex _ _ _) (fun i => i.elim0),
          unitEnv_block]; exact ty_unit)
  rw [fin0_eq' (((unitEnv.get ηU).block.ctors 0 0).targetIndex _ _ _) (fun i => i.elim0)] at h
  exact h

theorem ty_motU : unitEnv[Γ] ⊢ motU : .forallE unitTy (.sort (.succ (.succ .zero))) :=
  .lamDF ty_unit .sortDF .sortDF .sortDF .sortDF

@[simp] theorem unitTy_wk : (unitTy : Expr ζU 0 n).wk = unitTy := by
  simp [unitTy, Expr.wk]
  exact fin0_eq' _ _

theorem recAllowedU :
    (unitEnv.get ηU).block.RecAllowed (.succ (.succ .zero) : Level 0) := by
  rw [unitEnv_block]
  exact Or.inl (Or.inr le_rfl)

theorem ty_motUType : unitEnv[Γ] ⊢ motU : (unitEnv.get ηU).block.motiveType ηU
    (fun i => i.elim0) (fun i => i.elim0) (.succ (.succ .zero)) 0 := by
  rw [unitEnv_block]
  simp! [Inductive.motiveType, Inductive.motiveTele, Inductive.indexTele]
  convert ty_motU (Γ := Γ) using 3
  unfold unitTy
  congr 1
  exact fin0_eq' _ _

@[simp] theorem unitTy_inst (e : Expr ζU 0 n) : (unitTy : Expr ζU 0 (n + 1)).inst e = unitTy := by
  simp [unitTy, Expr.inst]
  exact fin0_eq' _ _

/-- `(fun _ : Unit => Type) e ≡ Type`. -/
theorem beta_motU {e : Expr ζU 0 n} (he : unitEnv[Γ] ⊢ e : unitTy) :
    unitEnv[Γ] ⊢ .app motU e ≡ .sort (.succ .zero) : .sort (.succ (.succ .zero)) := by
  have h := Defeq.beta (E := unitEnv) (Γ := Γ) (t := unitTy) (e' := .sort (.succ .zero))
    (t' := .sort (.succ (.succ .zero))) (e := e) ty_unit .sortDF .sortDF he .sortDF
    (by simpa [Expr.inst] using (Defeq.sortDF : unitEnv[Γ] ⊢ .sort (.succ .zero) :
      .sort (.succ (.succ .zero))))
  simpa [Expr.inst, motU] using h

theorem ty_minU (c : Fin 1) : unitEnv[Γ] ⊢ .sort .zero : (unitEnv.get ηU).block.caseFnType ηU
    (fun i => i.elim0) (fun i => i.elim0) (fun _ => motU) 0 c := by
  rw [unitEnv_block]
  simp! [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
    CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive, Ctor.targetIndex,
    Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
    Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams]
  have hc := Fin.eq_zero c
  subst hc
  convert Defeq.defeqDF (Defeq.symm (beta_motU (ty_unitC (Γ := Γ))))
    (Defeq.sortDF (l := .zero)) using 2
  · rfl
  · congr 1 <;> exact fin0_eq' _ _

/-! ## The derivation -/

/-- The context `x : Unit`. -/
abbrev ΓU : Ctx ζU 0 0 1 := (Ctx.nil : Ctx ζU 0 0 0).snoc unitTy

theorem ty_x : unitEnv[ΓU] ⊢ .var 0 : unitTy := by
  have h := Defeq.var (E := unitEnv) (Γ := ΓU) (v := 0) (l := .succ .zero)
    (by simp [Ctx.get]; exact ty_unit)
  simpa [Ctx.get] using h

theorem rebuild_x : unit_structure.rebuildTerm ηU (fun i => i.elim0) (fun i => i.elim0)
    (.var 0 : Expr ζU 0 1) = unitC := by
  simp only [Inductive.IsStructure.rebuildTerm, unitC]
  congr 1
  exact fin0_eq' _ _

/-- `x ≡ Unit.unit` (η for structures). -/
theorem x_eq_unit : unitEnv[ΓU] ⊢ .var 0 ≡ unitC : unitTy := by
  have hreb : unitEnv[ΓU] ⊢ unit_structure.rebuildTerm ηU (fun i => i.elim0) (fun i => i.elim0)
      (.var 0) : unitTy := by
    rw [rebuild_x]; exact ty_unitC
  have h := Defeq.etaStruct (E := unitEnv) (Γ := ΓU) unit_structure (fun p => p.elim0) ty_x hreb
  rw [rebuild_x] at h
  exact h.symm

theorem ty_appMot {a₁ a₂ : Expr ζU 0 n} (ha : unitEnv[Γ] ⊢ a₁ ≡ a₂ : unitTy) :
    unitEnv[Γ] ⊢ .app motU a₁ ≡ .app motU a₂ : .sort (.succ (.succ .zero)) :=
  Defeq.appDF (t' := .sort (.succ (.succ .zero))) ty_unit .sortDF ty_motU ha .sortDF

/-- `Unit.rec (fun _ => Type) Prop x ≡ Unit.rec (fun _ => Type) Prop Unit.unit`. -/
theorem recU_defeq : unitEnv[ΓU] ⊢ recU (.var 0) ≡ recU unitC : .app motU (.var 0) := by
  have h := Defeq.recrDF (E := unitEnv) (Γ := ΓU) (η := ηU) (s := 0) (ls := fun i => i.elim0)
    (l := .succ (.succ .zero)) (ps₁ := fun i => i.elim0) (ps₂ := fun i => i.elim0)
    (ms₁ := fun _ => motU) (ms₂ := fun _ => motU)
    (mins₁ := fun _ _ => .sort .zero) (mins₂ := fun _ _ => .sort .zero)
    (is₁ := fun i => i.elim0) (is₂ := fun i => i.elim0) (maj₁ := .var 0) (maj₂ := unitC)
    recAllowedU (fun p => p.elim0) (fun s => (Fin.eq_zero s) ▸ ty_motUType)
    (fun s c => by have hs := Fin.eq_zero s; subst hs; exact ty_minU c) (fun i => i.elim0)
    x_eq_unit (by simp [Inductive.motiveResult, Expr.apps]; exact ty_appMot x_eq_unit)
  simpa [Inductive.motiveResult, Expr.apps, recU] using h

/-- ι: `Unit.rec (fun _ => Type) Prop Unit.unit ⤳ Prop`. -/
theorem recU_unit_red : unitEnv ⊢ recU (unitC : Expr ζU 0 n) ⤳* .sort .zero := by
  have h : unitEnv ⊢ recU (unitC : Expr ζU 0 n) ⤳ _ := .iota
  rw [Inductive.iotaRhs] at h
  simp [Expr.apps] at h
  exact .single h

/-- ι for `WHRedX`. -/
theorem recU_unit_redX : unitEnv ⊢ recU (unitC : Expr ζU 0 n) ⤳ₓ* .sort .zero := by
  have h : unitEnv ⊢ recU (unitC : Expr ζU 0 n) ⤳ₓ _ := .iota
  rw [Inductive.iotaRhs] at h
  simp [Expr.apps] at h
  exact .single h

/-! ## The refutation for Metalean's weak-head reduction -/

/-- A universe condition over Metalean's weak-head reduction `WHRed`
(neutrals `IsNe2`, normal forms `Whnf2`, spines `NeEq2`): the weak-head normal forms exist and,
when one is neutral, have comparable spines. -/
def NeCompatW {ζ : Sigs} (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n) : Prop :=
  ∃ w w', E ⊢ A ⤳* w ∧ Whnf2 w ∧ E ⊢ A' ⤳* w' ∧ Whnf2 w' ∧
    (IsNe2 w ∨ IsNe2 w' → NeEq2 E Γ w w')

/-- Over Metalean's weak-head reduction, `Unit.rec (fun _ => Type) Prop x` is irreducible. -/
theorem recU_var_irred (y : Expr ζU 0 1) : ¬ unitEnv ⊢ recU (.var 0) ⤳ y :=
  (IsNe2.recr _ _ _ _ _ _ _ _ (.var 0)).irred

/-- **The refutation, for Metalean's weak-head reduction.** The two sides of `recU_defeq`
(`Unit.rec (fun _ => Type) Prop x` and `Unit.rec (fun _ => Type) Prop Unit.unit`, `≡` at a type
that reduces to `Type`) do not satisfy the universe condition `NeCompatW`: the left side is an
irreducible neutral, the right side reduces to `Prop`. A relation over `WHRed` that relates
two types at a universe only under `NeCompatW` therefore does not satisfy the fundamental lemma
at `recU_defeq`, over `[Unit]`, an NF-A environment. -/
theorem not_neCompatW_recU : ¬ NeCompatW unitEnv ΓU (recU (.var 0)) (recU unitC) := by
  rintro ⟨w, w', h1, h2, h3, h4, h5⟩
  have hne : Whnf2 (recU (.var 0) : Expr ζU 0 1) := .ne (.recr _ _ _ _ _ _ _ _ (.var 0))
  have e1 := WhNf2.det hne h2 .refl h1
  have e2 := WhNf2.det (.sort _) h4 recU_unit_red h3
  subst e1 e2
  have := (h5 (Or.inl (.recr _ _ _ _ _ _ _ _ (.var 0)))).isNe2.2
  cases this

/-! ## The relation over `WHRedX`

With the η-rule (`WHRedX.eta`), `Unit.rec (fun _ => Type) Prop x` reduces to
`Unit.rec (fun _ => Type) Prop Unit.unit` and then, by ι, to `Prop`. The two sides of
`recU_defeq` have the same weak-head normal form, and the conclusion of the fundamental lemma at
`recU_defeq` holds for `TyB2` (`fund_recU`). -/

/-- `Unit.rec (fun _ => Type) Prop x ⤳ₓ Unit.rec (fun _ => Type) Prop Unit.unit ⤳ₓ Prop`. -/
theorem recU_var_redX : unitEnv ⊢ recU (.var 0 : Expr ζU 0 1) ⤳ₓ* .sort .zero := by
  have h : unitEnv ⊢ recU (.var 0 : Expr ζU 0 1) ⤳ₓ recU unitC := by
    have := WHRedX.eta (E := unitEnv) (η := ηU) (s := 0) (c := 0) unit_structure
      (ls := fun i => i.elim0) (l := .succ (.succ .zero)) (ps := fun i => i.elim0)
      (ms := fun _ => motU) (mins := fun _ _ => .sort .zero) (is := fun i => i.elim0)
      (maj := (.var 0 : Expr ζU 0 1)) (fun h => by cases h.2)
      (fun ⟨_, _, _, _, _, h⟩ => by cases h)
    rw [rebuild_x] at this
    exact this
  exact (ReflTransGen.single h).trans recU_unit_redX

/-- **The conclusion of the fundamental lemma at `recU_defeq` holds for `TyB2`**: at the type
`(fun _ => Type) x`, which reduces to `Type`, the two sides are related (both reduce to
`Prop`). -/
theorem fund_recU : ∃ (K : Nat) (P : Expr ζU 0 1 → Expr ζU 0 1 → Prop),
    TyB2 unitEnv K ΓU (.app motU (.var 0)) P ∧ P (recU (.var 0)) (recU unitC) := by
  have hE := unitEnv_wf
  have hΓ : unitEnv[ΓU] ⊢ ok := .snoc .nil ⟨_, ty_unit⟩
  have hbeta := beta_motU (Γ := ΓU) ty_x
  have d : unitEnv[ΓU] ⊢ recU (.var 0) ≡ recU unitC : .sort (.succ .zero) :=
    Defeq.defeqDF hbeta recU_defeq
  have hred : unitEnv ⊢ (.app motU (.var 0) : Expr ζU 0 1) ⤳ₓ* .sort (.succ .zero) := by
    refine .single ?_
    have := WHRedX.beta (E := unitEnv) (t := (unitTy : Expr ζU 0 1)) (e' := .sort (.succ .zero))
      (a := .var 0)
    simpa [Expr.inst, motU] using this
  refine ⟨lev (.succ .zero) + 1, _, TyB2.headTy hE hΓ (tyB2_sort (.succ .zero)
    (Nat.lt_succ_self _)) hbeta.left hred, d, ?_, ?_⟩
  · have hu := UnivB2.head hE (univB2_sort (E := unitEnv) (Δ := ΓU) .zero)
      recU_unit_redX d.right
    exact UnivB2.head hE hu.symm recU_var_redX d.left
  · exact ⟨_, _, recU_var_redX, .sort _, recU_unit_redX, .sort _,
      fun h => by rcases h with h | h <;> cases h⟩

/-- The universe relation of `Type` at the type `(fun _ => Type) x`. -/
theorem tyB2_appMotU : TyB2 unitEnv (lev (.succ .zero) + 1) ΓU (.app motU (.var 0))
    (fun A A' => unitEnv[ΓU] ⊢ A ≡ A' : .sort (.succ .zero) ∧
      UnivB2 unitEnv (.succ .zero) ΓU A A' ∧ NeCompat2 unitEnv ΓU A A') := by
  have hΓ : unitEnv[ΓU] ⊢ ok := .snoc .nil ⟨_, ty_unit⟩
  have hred : unitEnv ⊢ (.app motU (.var 0) : Expr ζU 0 1) ⤳ₓ* .sort (.succ .zero) := by
    refine .single ?_
    have := WHRedX.beta (E := unitEnv) (t := (unitTy : Expr ζU 0 1)) (e' := .sort (.succ .zero))
      (a := .var 0)
    simpa [Expr.inst, motU] using this
  exact TyB2.headTy unitEnv_wf hΓ (tyB2_sort (.succ .zero) (Nat.lt_succ_self _))
    (beta_motU (Γ := ΓU) ty_x).left hred

/-- **`reify` and `uniq` at `Unit.rec (fun _ => Type) Prop x`** over `[Unit]` (an `EtaCover`
environment with a structure): the element is related to itself at its type, and has the normal
form `Prop` (`reify`'s hypotheses and conclusion); `Prop` is a normal form at that type, related
to itself (`uniq`'s hypotheses, and its conclusion). -/
theorem normNFASteps_unit_instances :
    -- `reify`: hypotheses and conclusion
    (TyB2 unitEnv (lev (.succ .zero) + 1) ΓU (.app motU (.var 0))
        (fun A A' => unitEnv[ΓU] ⊢ A ≡ A' : .sort (.succ .zero) ∧
          UnivB2 unitEnv (.succ .zero) ΓU A A' ∧ NeCompat2 unitEnv ΓU A A') ∧
      (unitEnv[ΓU] ⊢ recU (.var 0) ≡ recU (.var 0) : .sort (.succ .zero) ∧
        UnivB2 unitEnv (.succ .zero) ΓU (recU (.var 0)) (recU (.var 0)) ∧
        NeCompat2 unitEnv ΓU (recU (.var 0)) (recU (.var 0))) ∧
      ∃ v, Nf unitEnv ΓU v (.app motU (.var 0)) ∧
        unitEnv[ΓU] ⊢ recU (.var 0) ≡ v : .app motU (.var 0)) ∧
    -- `uniq`: hypotheses and conclusion
    (Nf unitEnv ΓU (.sort .zero) (.app motU (.var 0)) ∧
      (unitEnv[ΓU] ⊢ (.sort .zero : Expr ζU 0 1) ≡ .sort .zero : .sort (.succ .zero) ∧
        UnivB2 unitEnv (.succ .zero) ΓU (.sort .zero) (.sort .zero) ∧
        NeCompat2 unitEnv ΓU (.sort .zero) (.sort .zero)) ∧
      (.sort .zero : Expr ζU 0 1) = .sort .zero) := by
  have hΓ : unitEnv[ΓU] ⊢ ok := .snoc .nil ⟨_, ty_unit⟩
  have hbeta := beta_motU (Γ := ΓU) ty_x
  have hnf : Nf unitEnv ΓU (.sort .zero) (.app motU (.var 0)) := .conv (.sort .zero) hbeta.symm
  have hd : unitEnv[ΓU] ⊢ recU (.var 0) ≡ .sort .zero : .app motU (.var 0) :=
    WHRedXS.defeq unitEnv_wf hΓ recU_var_redX recU_defeq.left
  have hdT := Defeq.defeqDF hbeta hd
  have hU : UnivB2 unitEnv (.succ .zero) ΓU (.sort .zero) (.sort .zero) := univB2_sort .zero
  have hUr := UnivB2.head unitEnv_wf hU recU_var_redX hdT.left
  have hC : NeCompat2 unitEnv ΓU (recU (.var 0)) (recU (.var 0)) :=
    ⟨_, _, recU_var_redX, .sort _, recU_var_redX, .sort _,
      fun h => by rcases h with h | h <;> cases h⟩
  exact ⟨⟨tyB2_appMotU, ⟨hdT.left, UnivB2.head unitEnv_wf hUr.symm recU_var_redX hdT.left, hC⟩,
    _, hnf, hd⟩, hnf, ⟨.sortDF, hU, ⟨_, _, .refl, .sort _, .refl, .sort _,
      fun h => by rcases h with h | h <;> cases h⟩⟩, rfl⟩

/-- `[Unit]` is `EtaCover`: its one block is a structure. -/
theorem etaCover_unitEnv : EtaCover unitEnv := by
  intro ι η s c _ _
  cases η with
  | here =>
    have hs := Fin.eq_zero s
    subst hs
    have hc := Fin.eq_zero c
    subst hc
    exact unit_structure
  | there η => cases η

/-- `[Unit]` is not `EtaFree`. -/
theorem not_etaFree_unitEnv : ¬ EtaFree unitEnv := fun h => (h ηU 0 0).1 unit_structure

end NaturalModel.Norm
