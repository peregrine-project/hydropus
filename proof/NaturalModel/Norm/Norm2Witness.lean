import NaturalModel.Norm.Norm2Ctor
import MetaleanExt.Compat.Typing.Inversion
import MetaleanExt.Compat.Typing.Inductive
import CaseTrees.Rec.ListRec
import CaseTrees.Indexed.TestHead
import NaturalModel.RelAsmEnum

/-!
# Witnesses of the relation at inductive types

The inductive case of `TyB2` at concrete blocks, each with related
elements:

* `tyB2_bool`: `Bool` (the enumeration block with two constructors), with `true` related to
  itself and not to `false` (`boolRel_true`, `boolRel_true_false`);
* `tyB2_listNat`: `List Nat`, whose field `head : α` is related by the relation of `Nat` at the
  parameter; `[0]` is related to itself (`listNatRel_cons`);
* `tyB2_vecNat`: `Vec Nat i`, an indexed family in `Type` (`CaseTrees.Indexed.TestHead`'s
  `vecBlock`: index `Nat`, constructor `cons` with fields `n : Nat`, `a : α` and the tail at
  index `n`).

Normal forms of two kinds of neutrals of `Syntax.lean`:

* `nf_eta`: at a structure type, the η-expansion of a value whose projections are normal is
  normal and `≡` the value (the fields of the constructor are the projections, `Ne.proj` for a
  neutral);
* `nf_recrP`: a large elimination on a proof of a proposition without structure constructor is
  `≡` the recursor on the marker of the proposition, a neutral (`Ne.recrP`).
-/

namespace NaturalModel.Norm

open Metalean CaseTrees.Indexed.NatBlock CaseTrees.Rec

variable {ζ : Sigs} {E : Env ζ}

/-! ## `Bool` -/

section Bool
open NaturalModel.Asm

variable {ηB : Head ζ (.inductive (enumSig 2))}

/-- `Bool`, `true` and `false`. -/
def boolT : Expr ζ 0 n := .ind ηB 0 Fin.elim0 Fin.elim0 Fin.elim0
def trueT : Expr ζ 0 n := .ctor ηB 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
def falseT : Expr ζ 0 n := .ctor ηB 0 1 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0

theorem enum2_not_structure (s : Fin 1) (c : Fin 2) :
    ¬ (enumBlock 2 : Inductive ζ (enumSig 2)).IsStructure s c := by
  intro h
  have := congrArg Fin.val ((h.ctor_unique 0).trans (h.ctor_unique 1).symm)
  simp at this

theorem boolT_typed {n : Nat} {Γ : Ctx ζ 0 0 n} :
    E[Γ] ⊢ boolT (ηB := ηB) : .sort (E.get ηB).block.level{(Fin.elim0 : Fin 0 → Level 0)} :=
  Defeq.indDF (fun p => p.elim0) (fun i => i.elim0)

/-- **`Bool` is reducible.** -/
theorem tyB2_bool (hb : (E.get ηB).block = enumBlock 2) {n : Nat} (Γ : Ctx ζ 0 0 n) (K : Nat) :
    TyB2 E K Γ (boolT (ηB := ηB)) fun t t' => E[Γ] ⊢ t ≡ t' : boolT (ηB := ηB) ∧
      IndEl E Γ ηB Fin.elim0 (fun _ _ _ _ _ _ => False) 0 t t' :=
  tyB2_fieldless Γ K (fun _ _ => rfl) (fun s c => by rw [hb]; exact enum2_not_structure s c)
    (by rw [hb]; simp) boolT_typed

theorem boolRel_true {n : Nat} {Γ : Ctx ζ 0 0 n} :
    IndEl E Γ ηB Fin.elim0 (fun _ _ _ _ _ _ => False) 0 (trueT (ηB := ηB))
      (trueT (ηB := ηB)) :=
  .ctor (c := 0) .refl .refl (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
    fun f => f.elim0

/-- `true` and `false` are not related. -/
theorem boolRel_true_false {n : Nat} {Γ : Ctx ζ 0 0 n} :
    ¬ IndEl E Γ ηB Fin.elim0 (fun _ _ _ _ _ _ => False) 0 (trueT (ηB := ηB))
      (falseT (ηB := ηB)) := by
  intro h
  cases h with
  | ctor h1 h2 _ _ _ _ =>
    have e1 := WhNfX.det (.ctor _ _ _ _ _ _ _) (.ctor _ _ _ _ _ _ _) .refl h1
    have e2 := WhNfX.det (.ctor _ _ _ _ _ _ _) (.ctor _ _ _ _ _ _ _) .refl h2
    cases e1
    cases e2
  | ne h =>
    obtain ⟨e, e', h1, _, h3⟩ := h
    have := WhNfX.det (.ctor _ _ _ _ _ _ _) (.ne h3.isNe.1) .refl h1
    subst this
    cases h3.isNe.1

end Bool

/-! ## `List Nat` -/

section List

variable {ηN : Head ζ (.inductive natSig)} {ηL : Head ζ (.inductive listSig)}

theorem list_not_structure (s : Fin 1) (c : Fin 2) :
    ¬ (listBlock : Inductive ζ listSig).IsStructure s c := by
  intro h
  have := congrArg Fin.val ((h.ctor_unique 0).trans (h.ctor_unique 1).symm)
  simp at this

/-- The field type of `cons` is the parameter. -/
theorem list_fieldTy (hb : (E.get ηL).block = listBlock) {m : Nat} (ps : Fin 1 → Expr ζ 0 m)
    (s : Fin 1) (h : 1 < 2) (fds : Fin (listSig.ctors s ⟨1, h⟩).nfields → Expr ζ 0 m)
    (f : Fin (listSig.ctors s ⟨1, h⟩).nfields) :
    fieldTy E ηL s ⟨1, h⟩ Fin.elim0 ps fds f = ps 0 := by
  simp only [fieldTy, hb]
  rfl

/-- **`List Nat` is reducible**, with the relation of `Nat` at the field `head`. -/
theorem tyB2_listNat (hbN : (E.get ηN).block = natBlock) (hb : (E.get ηL).block = listBlock)
    {n : Nat} (Γ : Ctx ζ 0 0 n) (K : Nat) :
    TyB2 E K Γ (listT ηL (natT ηN)) fun t t' => E[Γ] ⊢ t ≡ t' : listT ηL (natT ηN) ∧
      IndEl E Γ ηL Fin.elim0 (fun _ _ _ _ => NatRel E ηN Γ) 0 t t' := by
  rw [TyB2_eq]
  refine .ind (ps := ![natT ηN]) (is := Fin.elim0) (fun Θ _ _ _ _ _ => NatRel E ηN Θ)
    (fun s c => by rw [hb]; exact list_not_structure s c) (by rw [hb]; simp) ?_
    (show E ⊢ listT ηL (natT ηN) ⤳ₓ* .ind ηL 0 Fin.elim0 ![natT ηN] Fin.elim0 from .refl)
    (fun Θ ρ _ s c f fds _ => ?_) (fun _ _ _ _ _ _ _ _ _ => fun _ _ => Iff.rfl)
    fun _ _ => Iff.rfl
  · have h := listT_typed (E := E) (Γ := Γ) hb (natT_typed hbN)
    rw [hb]
    exact h
  · match c with
    | ⟨0, _⟩ => exact f.elim0
    | ⟨1, h⟩ =>
      rw [list_fieldTy hb _ s h]
      have e : Norm.ren ρ (![natT ηN] 0) = natT ηN := natT_subst _
      rw [e]
      have := tyB2_nat (E := E) hbN Θ K
      rwa [TyB2_eq] at this

/-- `[0]` is related to itself at `List Nat`. -/
theorem listNatRel_cons (hbN : (E.get ηN).block = natBlock) (hb : (E.get ηL).block = listBlock)
    {n : Nat} (Γ : Ctx ζ 0 0 n) :
    IndEl E Γ ηL Fin.elim0 (fun _ _ _ _ => NatRel E ηN Γ) 0
      (consT ηL (natT ηN) (zeroT ηN) (nilT ηL (natT ηN)))
      (consT ηL (natT ηN) (zeroT ηN) (nilT ηL (natT ηN))) := by
  refine .ctor (c := 1) .refl .refl (fun f => ?_) (fun f => ?_) (fun f => ?_) fun f => ?_
  · match f with
    | ⟨0, _⟩ => exact natRel_zero hbN Γ
  · match f with
    | ⟨0, _⟩ => exact natRel_zero hbN Γ
  · match f with
    | ⟨0, _⟩ => exact ⟨_, nilT_typed hb (natT_typed hbN)⟩
  · match f with
    | ⟨0, _⟩ =>
      exact .ctor (c := 0) .refl .refl (fun f => f.elim0) (fun f => f.elim0)
        (fun f => f.elim0) fun f => f.elim0

end List

/-! ## An indexed family: `Vec Nat i` -/

section Vec
open CaseTrees.Indexed.TestHead

variable {ηN : Head ζ (.inductive natSig)} {ηV : Head ζ (.inductive vecSig)}

theorem vec_not_structure (s : Fin 1) (c : Fin 2) :
    ¬ (vecBlock ηN : Inductive ζ vecSig).IsStructure s c := by
  intro h
  have := congrArg Fin.val ((h.ctor_unique 0).trans (h.ctor_unique 1).symm)
  simp at this

/-- **`Vec Nat i` is reducible** (an indexed family in `Type`), with the relation of `Nat` at
both fields of `cons` (the index `n : Nat` and the element `a : α`). -/
theorem tyB2_vecNat (hbN : (E.get ηN).block = natBlock) (hbV : (E.get ηV).block = vecBlock ηN)
    {n : Nat} (Γ : Ctx ζ 0 0 n) (K : Nat) {i : Expr ζ 0 n} (hi : E[Γ] ⊢ i : natT ηN) :
    TyB2 E K Γ (vecT ηV (natT ηN) i) fun t t' => E[Γ] ⊢ t ≡ t' : vecT ηV (natT ηN) i ∧
      IndEl E Γ ηV Fin.elim0 (fun _ _ _ _ => NatRel E ηN Γ) 0 t t' := by
  rw [TyB2_eq]
  refine .ind (ps := ![natT ηN]) (is := ![i]) (fun Θ _ _ _ _ _ => NatRel E ηN Θ)
    (fun s c => by rw [hbV]; exact vec_not_structure s c) (by rw [hbV]; simp) ?_
    (show E ⊢ vecT ηV (natT ηN) i ⤳ₓ* .ind ηV 0 Fin.elim0 ![natT ηN] ![i] from .refl)
    (fun Θ ρ _ s c f fds _ => ?_) (fun _ _ _ _ _ _ _ _ _ => fun _ _ => Iff.rfl)
    fun _ _ => Iff.rfl
  · have h := vecT_typed (E := E) (Γ := Γ) hbV (natT_typed hbN) hi
    rw [hbV]
    exact h
  · have hN := tyB2_nat (E := E) hbN Θ K
    rw [TyB2_eq] at hN
    match c with
    | ⟨0, _⟩ => exact f.elim0
    | ⟨1, h1⟩ =>
      match f with
      | ⟨0, h0⟩ =>
        have e : fieldTy E ηV s ⟨1, h1⟩ Fin.elim0 (fun p => Norm.ren ρ (![natT ηN] p)) fds
            ⟨0, h0⟩ = natT ηN := by
          simp only [fieldTy, hbV]
          rw [CaseTrees.Indexed.TestTyped.natT_instL, CaseTrees.Indexed.NatBlock.natT_subst]
        exact e ▸ hN
      | ⟨1, h0⟩ =>
        have e : fieldTy E ηV s ⟨1, h1⟩ Fin.elim0 (fun p => Norm.ren ρ (![natT ηN] p)) fds
            ⟨1, h0⟩ = natT ηN := by
          simp only [fieldTy, hbV]
          exact CaseTrees.Indexed.NatBlock.natT_subst _
        exact e ▸ hN

end Vec

/-! ## η for structures: the normal form of a neutral of structure type -/

/-- **The η-expansion of a structure value is its normal form** when its projections are normal
at the field types (for a neutral `x`, the projections are the neutrals `Ne.proj`): the
constructor of the projections is normal (`Nf.ctor`) and `≡ x` (`etaStruct`). This is the
reification at a structure type that the normal forms require. -/
theorem nf_eta (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hs : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {is : Fin (ι.nindices s) → Expr ζ 0 n} {x : Expr ζ 0 n}
    (hl : (E.get η).block.level{ls} ≠ .zero)
    (hpsN : ∀ p, Nf E Γ (ps p) ((E.get η).block.paramType ls ps p))
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hx : E[Γ] ⊢ x : .ind η s ls ps is)
    (hfds : ∀ f, Nf E Γ (hs.projTerm η ls ps f x)
      (fieldTy E η s c ls ps (fun g => hs.projTerm η ls ps g x) f)) :
    Nf E Γ (hs.rebuildTerm η ls ps x) (.ind η s ls ps is) ∧
      E[Γ] ⊢ x ≡ hs.rebuildTerm η ls ps x : .ind η s ls ps is := by
  have his : is = hs.indices := hs.indices_eq is
  subst his
  have hreb := hs.rebuildTerm_hasType (hE.entryWF η).block hs.indices hΓ hps hx
  refine ⟨?_, (Defeq.etaStruct hs hps hx hreb).symm⟩
  have h := Nf.ctor (E := E) (Γ := Γ) (η := η) (s := s) (c := c) (ls := ls) (ps := ps)
    (fds := fun f => hs.projTerm η ls ps f x) (recFds := hs.recursive) hl hpsN hfds
    (fun f => hs.no_recursive.elim f)
  rw [show ((E.get η).block.ctors s c).targetIndex ls ps (fun f => hs.projTerm η ls ps f x) =
    hs.indices from hs.indices_eq _] at h
  exact h

/-! ## Large elimination of a proposition without structure constructor -/

/-- **The normal form of a large elimination on a proof** (a proposition without structure
constructor, such as `False`, with a motive of level other than `0`): the recursor on the
marker of the proposition is a neutral (`Ne.recrP`) and `≡` the recursor on the proof (proof
irrelevance of the major). -/
theorem nf_recrP (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {h T : Expr ζ 0 n}
    (hns : ∀ c, ¬ (E.get η).block.IsStructure s c) (h0 : (E.get η).block.level{ls} = .zero)
    (hl : l ≠ .zero) (hpsN : ∀ p, Nf E Γ (ps p) ((E.get η).block.paramType ls ps p))
    (hmsN : ∀ s', Nf E Γ (ms s') ((E.get η).block.motiveType η ls ps l s'))
    (hminsN : ∀ s' c, Nf E Γ (mins s' c) ((E.get η).block.caseFnType η ls ps ms s' c))
    (hisN : ∀ i, Nf E Γ (is i) ((E.get η).block.indexType ls s ps is i))
    (ht : E[Γ] ⊢ .recr η s ls l ps ms mins is h : T) :
    Ne E Γ (.recr η s ls l ps ms mins is (marker E Γ (.ind η s ls ps is)))
        (Inductive.motiveResult (ms s) is (marker E Γ (.ind η s ls ps is))) ∧
      E[Γ] ⊢ .recr η s ls l ps ms mins is h ≡
        .recr η s ls l ps ms mins is (marker E Γ (.ind η s ls ps is)) : T := by
  obtain ⟨ps₁, ms₁, mins₁, is₁, maj₁, hal, hps, hms, hmins, his, hmaj, hres, hT⟩ :=
    Defeq.recr_inv ht
  have hB := (hE.entryWF η).block
  have hind : E[Γ] ⊢ .ind η s ls ps₁ is₁ ≡ .ind η s ls ps is :
      .sort (E.get η).block.level{ls} := Defeq.indDF hps his
  have hh : E[Γ] ⊢ h : .ind η s ls ps is := (TypeEq.ofDefEq hind).conv hmaj.right
  have hprop : E[Γ] ⊢ .ind η s ls ps is : .prop := by
    have := hind.right
    rwa [h0] at this
  have hirr : E[Γ] ⊢ h ≡ marker E Γ (.ind η s ls ps is) : .ind η s ls ps is :=
    .proofIrrel hprop hh (marker_typed hh)
  refine ⟨Ne.recrP hns h0 hl hpsN hmsN hminsN hisN hh, ?_⟩
  have hmaj' : E[Γ] ⊢ maj₁ ≡ marker E Γ (.ind η s ls ps is) : .ind η s ls ps₁ is₁ :=
    hmaj.trans ((TypeEq.ofDefEq hind).symm.conv hirr)
  have hres' := hB.motiveResult_congr hΓ hps hms his hmaj'
  have d1 := Defeq.recrDF hal hps hms hmins his hmaj hres
  have d2 := Defeq.recrDF hal hps hms hmins his hmaj' hres'
  exact hT.symm.conv (d1.symm.trans d2)

end NaturalModel.Norm
