import Hydropus.Univ.PartialAsmModel
import Hydropus.Univ.PartialFund
import NaturalModel.Er.Gen.Blocks

/-!
# Trees with realizers, over the judgements in the bound

* `DefeqP.ctor_inv`, `.ind_inv`, `.quotMk_inv`, `.quotLift_inv`: the arguments of a node have derivations in the bound, if the node has one;
* `WG`: the relation of a tree by the emitted constructors, copied to the tower of finitely many universes;
* `caseInvG`: a realizer of an element of a block of positive level is an emitted constructor on realizers of fields. The parameters are sound
  by a premise, and the realizers of the fields have some semantic type, as in `HeadJ`.
-/

set_option autoImplicit false
set_option Elab.async false

universe u w

open Metalean

/-! ## Inversion of derivations in the bound -/

namespace Pm.Metalean.StructSemantics.DefeqP

variable {ζ : Sigs} {E : Env ζ} {ℓ : ℕ} {P : {n : ℕ} → Expr ζ ℓ n → Prop}

theorem jp {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n} (h : DefeqP E P Γ a b t) : JP P a b t := by cases h <;> assumption

theorem left {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n} (h : DefeqP E P Γ a b t) : DefeqP E P Γ a a t :=
  .trans h (.symm h ⟨h.jp.2.1, h.jp.1, h.jp.2.2⟩) ⟨h.jp.1, h.jp.1, h.jp.2.2⟩

local macro "rigid " h:Lean.Parser.Tactic.elimTarget : tactic => `(tactic|
  rcases $h with hside | hside <;> first | (cases hside; done) | solve_by_elim [Or.inl, Or.inr])

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}

/-- **The arguments of a constructor have their judgements in the bound.** -/
theorem ctor_inv {c : Fin (ι.nctors s)} {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} {e₁ e₂ t : Expr ζ ℓ n}
    (he : e₁ = .ctor η s c ls ps fds recFds ∨ e₂ = .ctor η s c ls ps fds recFds) (h : DefeqP E P Γ e₁ e₂ t) :
    ∃ (ps₁ : Fin ι.nparams → Expr ζ ℓ n) (fds₁ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) (recFds₁ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n),
      (∀ p, DefeqP E P Γ (ps₁ p) (ps p) ((E.get η).block.paramType ls ps₁ p)) ∧
      (∀ f, DefeqP E P Γ (fds₁ f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) ∧
      ∀ f, DefeqP E P Γ (recFds₁ f) (recFds f)
        ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) := by
  induction h with
  | ctorDF hps hf hr =>
    rcases he with he | he <;> cases he
    · exact ⟨_, _, _, fun p => (hps p).left, fun f => (hf f).left, fun f => (hr f).left⟩
    · exact ⟨_, _, _, hps, hf, hr⟩
  | _ => rigid he

/-- **The parameters of a type former have their judgements in the bound.** -/
theorem ind_inv {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {e₁ e₂ t : Expr ζ ℓ n}
    (he : e₁ = .ind η s ls ps is ∨ e₂ = .ind η s ls ps is) (h : DefeqP E P Γ e₁ e₂ t) :
    ∃ ps₁ : Fin ι.nparams → Expr ζ ℓ n, ∀ p, DefeqP E P Γ (ps₁ p) (ps p) ((E.get η).block.paramType ls ps₁ p) := by
  induction h with
  | indDF hps =>
    rcases he with he | he <;> cases he
    · exact ⟨_, fun p => (hps p).left⟩
    · exact ⟨_, hps⟩
  | _ => rigid he

/-- The arguments of `Quot.mk` have their judgements in the bound. -/
theorem quotMk_inv {η : Head ζ .quot} {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {l : Level ℓ} {α r a e₁ e₂ t : Expr ζ ℓ n}
    (he : e₁ = .quotMk η l α r a ∨ e₂ = .quotMk η l α r a) (h : DefeqP E P Γ e₁ e₂ t) :
    ∃ α₁ r₁ a₁ : Expr ζ ℓ n, DefeqP E P Γ α₁ α (.sort l) ∧ DefeqP E P Γ r₁ r (Quot.relType α₁) ∧ DefeqP E P Γ a₁ a α₁ := by
  induction h with
  | quotMkDF hα hr ha => exact he.elim (by rintro ⟨⟩; exact ⟨_, _, _, hα.left, hr.left, ha.left⟩) (by rintro ⟨⟩; exact ⟨_, _, _, hα, hr, ha⟩)
  | _ => rigid he

/-- The arguments of `Quot.lift` have their judgements in the bound. -/
theorem quotLift_inv {η : Head ζ .quot} {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ : Level ℓ} {α r β f k a e₁ e₂ t : Expr ζ ℓ n}
    (he : e₁ = .quotLift η l₁ l₂ α r β f k a ∨ e₂ = .quotLift η l₁ l₂ α r β f k a) (h : DefeqP E P Γ e₁ e₂ t) :
    ∃ α₁ r₁ β₁ f₁ k₁ a₁ : Expr ζ ℓ n, DefeqP E P Γ α₁ α (.sort l₁) ∧ DefeqP E P Γ r₁ r (Quot.relType α₁) ∧ DefeqP E P Γ β₁ β (.sort l₂) ∧
      DefeqP E P Γ f₁ f (.forallE α₁ β₁.wk) ∧ DefeqP E P Γ k₁ k (Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁) ∧
      DefeqP E P Γ a₁ a (.quot η l₁ α₁ r₁) := by
  induction h with
  | quotLiftDF hα hr hβ hf hh ha =>
    exact he.elim (by rintro ⟨⟩; exact ⟨_, _, _, _, _, _, hα.left, hr.left, hβ.left, hf.left, hh.left, ha.left⟩)
      (by rintro ⟨⟩; exact ⟨_, _, _, _, _, _, hα, hr, hβ, hf, hh, ha⟩)
  | _ => rigid he

end Pm.Metalean.StructSemantics.DefeqP

/-! ## The relation of the trees -/

partial_transport NaturalModel.Struct3.SK.den_fieldType NaturalModel.Struct3.SK.piRelL_mono
  NaturalModel.Struct3.SK.relTeleC_ofTypes NaturalModel.Struct3.SK.ctxVal_of_relTeleC NaturalModel.E4.Gen.wk2

partial_source NaturalModel.Struct3.SK.GenRecPDecode skip decode_ihEntry with

/-- The small types with the relation `T` on the trees. -/
noncomputable abbrev Pm.NaturalModel.Struct3.SK.SKX {κ : ℕ → Cardinal.{u}} (hm : Monotone κ) (hi : ∀ n, (κ n).IsInaccessible)
    {ρ : _root_.NaturalModel.SetModel.Real.RParams} (T : Pm.NaturalModel.Struct3.SK.TreeRelK (Pm.NaturalModel.Struct3.SK.MR hm hi ρ) LBTerm) :
    Pm.NaturalModel.Struct3.SK.SmallModelK (Pm.NaturalModel.Struct3.SK.MR hm hi ρ) := Pm.NaturalModel.Struct3.SK.KR hm hi ρ T

partial_source NaturalModel.Er.Gen.Blocks skip NameFam NameFam.at NameFam.at_prefix NameFam.at_map IndG decode_recArgG relO_ctorG
    blockLaws_of_models with
  "open NaturalModel.Struct3.BlockKB (MR SR)\n" => ""
  "open NaturalModel.Struct3.SK.GP (SKX)\n" => "open _root_.NaturalModel.E4 (CtorName)\nopen _root_.NaturalModel.E4.Gen (NameFam ctorTerm fieldNode fieldIndex wkN_var)\n"
  "open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)\n" => "open _root_.NaturalModel.Struct3 (Val ν0 kleene CompR compR_val)\n"
  "(hm : StrictMono κ)" => "(hm : Monotone κ)"
  "  split_ifs at hne ⊢ with h1\n" => "  rw [dite_eq_left hs] at hne ⊢\n  split_ifs at hne ⊢ with h1\n"
  " (HS : HeadSound E (MR hm hi ρ) H ν0)\n" => "\n"
  "\n  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi ρ) H₀ ν)\ninclude hE HS hX hE₀ HS₀" => "\ninclude hE hX hE₀"
  "omit hX HS hE hE₀ HS₀ in" => "omit hX hE hE₀ in"
  "    (o : (MR hm hi ρ).Obj) (w : LBTerm)\n" =>
    "    (HS₀ : BlockSnd E₀ (MR hm hi ρ) H₀ I fun i => (ls i).eval ν0)\n    (ihps : ∀ p, Sound E (MR hm hi ρ) H ν0 Γ (ps p) (ps p) ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))\n    (o : (MR hm hi ρ).Obj) (w : LBTerm)\n"
  "  have ihps : ∀ p, Sound E (MR hm hi ρ) H ν0 Γ (ps p) (ps p)\n      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) := fun p γ hγ =>\n    snd hE HS hΓ (hps p) hγ\n" => ""
  "(HS₀ _)" => "HS₀"
  "SK.inductiveWF_of_snoc" => "_root_.Metalean.StructSemantics.inductiveWF_of_snoc"
  "SK.Block.fieldTele_ok" => "_root_.NaturalModel.Struct3.SK.Block.fieldTele_ok"
  "(∀ f T, E[Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele\n            (Head.here.map pre.sigs) ls ps] ⊢ (ι.ctors si c).fieldOrdinary f : T → Val ρ (ws f) ∧\n        (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0\n          (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele\n            (Head.here.map pre.sigs) ls ps) T (Fin.append (Fin.append γ fv) rv))) (fv f) (ws f)) ∧\n      (∀ f T, E[Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele\n            (Head.here.map pre.sigs) ls ps] ⊢ (ι.ctors si c).fieldRecursive f : T → Val ρ (rs f) ∧\n        (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0\n          (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele\n            (Head.here.map pre.sigs) ls ps) T (Fin.append (Fin.append γ fv) rv))) (rv f) (rs f))" =>
    "(∀ f, Val ρ (ws f) ∧ ∃ A, (SR hm hi ρ).RelO A (fv f) (ws f)) ∧ ∀ f, Val ρ (rs f) ∧ ∃ A, (SR hm hi ρ).RelO A (rv f) (rs f)"
  "?_, fun i => ?_, fun f T hT => ⟨(hws f).1, ?_⟩,\n    fun f T hT => ⟨(hrs f).1, ?_⟩⟩" =>
    "?_, fun i => ?_, fun f => ⟨(hws f).1, _, (hws f).2⟩, fun f => ⟨(hrs f).1, _, hrel f⟩⟩"
  "    exact (congrFun htgt i).symm.trans h.symm\n" => "    exact (congrFun htgt i).symm.trans h.symm\n\nend block\n\nend NaturalModel.E4.Gen\n\n#exit\n"
