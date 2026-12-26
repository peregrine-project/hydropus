import MetaleanExt.Compat.Level.Kernel
import NaturalModel.CanEnvI
import NaturalModel.CanVec
import NaturalModel.RelAsmProd

/-!
# The fragment NF-A of Metalean's theory

NF-A is the theory of Metalean's judgement `Defeq` at closed levels (`ℓ = 0`) over an
environment `E` with `NFAEnv E`. `NFAEnv` is the class `DEQI` of the glued model without the two
entries through which Metalean's judgement admits large elimination of an indexed proposition
(`Eq` blocks, and quotients, whose entry names an `Eq` head), with opaque constants (neutral).

* Kept from `DEQI`: definitions, enumeration blocks, `FBlock`s, `GBlock`s, `PBlockW`s
  (propositions without indices and recursive fields; large elimination of the subsingletons
  among them, such as `True` and `And`), `IBlock`s (indexed families in `Type`).
* Added: opaque constants (`Entry.opaque`); `partial` definitions enter Metalean as opaque
  constants.
* Excluded: axioms; `Eq` (Metalean's `RecAllowed` gives large elimination to every
  subsingleton block, so an environment containing `Eq` has large elimination of `Eq`);
  quotients (a quotient entry needs an `Eq` head); `HEq`, `Acc` and every propositional family
  with indices (not in `DEQI`).

`nfAB` is a Boolean check on Metalean environments, sound for `NFAEnv` (`nfAB_sound`), complete
for definitions, opaque constants and the blocks without indices and ordinary fields whose
recursive fields have arity `0` and whose level is `1` or which have at most one constructor
per sort (`Nat`, `Bool`, `Unit`, `True`, `False`, enumerations).
-/

namespace NaturalModel.Norm

open Metalean NaturalModel.Can CaseTrees.Indexed.NatBlock CaseTrees.Rec

/-! ## The class -/

/-- Environments of NF-A. -/
inductive NFAEnv : {ζ : Sigs} → Env ζ → Prop
  | nil : NFAEnv .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : NFAEnv E → NFAEnv (E.snoc (.def t e))
  | opaque {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t : Expr ζ ℓ 0} : NFAEnv E → NFAEnv (E.snoc (.opaque t))
  | enum {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hEn : EnumBlock I) : NFAEnv E → NFAEnv (E.snoc (.inductive I))
  | fblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hF : FBlock I) (hside : SideOKI E I) : NFAEnv E → NFAEnv (E.snoc (.inductive I))
  | gblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hG : GBlock I) (hside : SideOKI E I) : NFAEnv E → NFAEnv (E.snoc (.inductive I))
  | pblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hP : PBlockW I) : NFAEnv E → NFAEnv (E.snoc (.inductive I))
  | iblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hI : IBlock I) (hidx : HasIdx ι) (hside : SideOKI E I) :
      NFAEnv E → NFAEnv (E.snoc (.inductive I))

/-- The entry is an opaque constant. -/
def Entry.isOpaque {ζ : Sigs} : {sig : Sig} → Entry ζ sig → Bool
  | _, .opaque _ => true
  | _, _ => false

/-- No entry is an opaque constant. -/
def OpaqueFree : {ζ : Sigs} → Env ζ → Prop
  | _, .nil => True
  | _, .snoc E e => OpaqueFree E ∧ Entry.isOpaque e = false

/-- An `NFAEnv` environment without opaque constants is a `DEQI` environment. -/
theorem NFAEnv.toDEQI {ζ : Sigs} {E : Env ζ} (h : NFAEnv E) (ho : OpaqueFree E) : DEQI E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def (ih ho.1)
  | «opaque» _ _ => exact absurd ho.2 (by simp [Entry.isOpaque])
  | enum hne hEn _ ih => exact .enum hne hEn (ih ho.1)
  | fblock hne hF hs _ ih => exact .fblock hne hF hs (ih ho.1)
  | gblock hne hG hs _ ih => exact .gblock hne hG hs (ih ho.1)
  | pblock hne hP _ ih => exact .pblock hne hP (ih ho.1)
  | iblock hne hI hidx hs _ ih => exact .iblock hne hI hidx hs (ih ho.1)

/-! ## The Boolean check -/

/-- A block without indices, ordinary fields and recursive fields of positive arity, whose level
is `1` (a `Nat`-like block) or, without recursive fields, which is an enumeration (level `1`, or
at most one constructor per sort). -/
def blockB {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Bool :=
  decide (∀ s, ι.nindices s = 0) && decide (∀ s c, (ι.ctors s c).nfields = 0) &&
    ((decide (∀ s c, (ι.ctors s c).nrecFields = 0) &&
        (decide (I.level = Level.one) || decide (∀ s, ι.nctors s ≤ 1))) ||
      (decide (∀ s c f, (ι.ctors s c).recursiveArity f = 0) && decide (I.level = Level.one)))

/-- The entry check of `nfAB`. -/
def entryB {ζ : Sigs} : {sig : Sig} → Entry ζ sig → Bool
  | _, .def _ _ => true
  | _, .opaque _ => true
  | _, .axiom _ => false
  | _, .quot _ => false
  | _, .inductive I => blockB I

/-- The Boolean check of NF-A on an environment. -/
def nfAB : {ζ : Sigs} → Env ζ → Bool
  | _, .nil => true
  | _, .snoc E e => nfAB E && entryB e

/-- The first entry (index from the start) rejected by `nfAB`, with its kind. -/
def nfAWhy : {ζ : Sigs} → Env ζ → Option (Nat × String)
  | _, .nil => none
  | _, .snoc E e =>
    match nfAWhy E with
    | some r => some r
    | none =>
      if entryB e then none else
      some (envLen E, match e with
        | .axiom _ => "an axiom"
        | .quot _ => "a quotient (its Eq head has large elimination)"
        | .inductive _ => "a block outside the decided part of NF-A (indices, fields, or Eq)"
        | _ => "")
where
  envLen : {ζ : Sigs} → Env ζ → Nat
    | _, .nil => 0
    | _, .snoc E _ => envLen E + 1

theorem level_one_eval {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} (h : I.level = Level.one)
    (ls : Fin ι.nlevels → Level 0) : I.level{ls}.eval ![] ≠ 0 := by
  rw [h]
  simp [Level.one]

theorem eq_sig_of_noIdx {ι : IndSig} (h : ∀ s, ι.nindices s = 0) : ι ≠ Eq.sig := by
  rintro rfl
  exact absurd (h 0) (by decide)

/-- The blocks accepted by `blockB` are enumeration blocks or `FBlock`s without fields. -/
theorem blockB_sound {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}
    (h : blockB I = true) (hE : NFAEnv E) : NFAEnv (E.snoc (.inductive I)) := by
  simp only [blockB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hidx, hnf⟩, ⟨hnr, hl⟩ | ⟨har, hl⟩⟩ := h
  · exact .enum (eq_sig_of_noIdx hidx)
      { noIdx := hidx, noFields := hnf, noRec := hnr,
        large := fun ls => hl.elim (fun h => .inl (level_one_eval h ls)) .inr } hE
  · refine .fblock (eq_sig_of_noIdx hidx)
      { noIdx := hidx, arity0 := har, large := level_one_eval hl,
        fieldInd := fun s c f => absurd (f.isLt.trans_eq (hnf s c)) (Nat.not_lt_zero _) }
      (fun s c f => absurd (f.isLt.trans_eq (hnf s c)) (Nat.not_lt_zero _)) hE

/-- **Soundness of `nfAB`.** -/
theorem nfAB_sound {ζ : Sigs} {E : Env ζ} (h : nfAB E = true) : NFAEnv E := by
  induction E with
  | nil => exact .nil
  | snoc E e ih =>
    simp only [nfAB, Bool.and_eq_true] at h
    have hE := ih h.1
    cases e with
    | «axiom» t => simp [entryB] at h
    | «opaque» t => exact .opaque hE
    | «def» t e => exact .def hE
    | «inductive» I => exact blockB_sound h.2 hE
    | quot η => simp [entryB] at h

/-! ## Non-vacuity -/

/-- The environment of the `Nat` block. -/
abbrev natEnv : Env (Sigs.nil.snoc (.inductive natSig)) :=
  Env.nil.snoc (.inductive natBlock)

theorem nfAEnv_nat : NFAEnv natEnv :=
  .fblock natSig_ne_eq natBlock_fblock (natBlock_sideOKI _) .nil

/-- `nfAB` decides the `Nat` environment. -/
theorem nfAB_natEnv : nfAB natEnv = true := by decide +kernel

theorem prodBlock_gblock {ζ : Sigs} : GBlock (NaturalModel.Asm.prodBlock : Inductive ζ NaturalModel.Asm.prodSig) where
  noIdx _ := rfl
  arity0 _ _ f := f.elim0
  large _ := by simp
  fieldKind _ c f := by
    obtain ⟨_ | _ | _, hf⟩ := f
    · exact .inl ⟨0, .succ .zero, rfl, rfl, fun _ => le_refl _⟩
    · exact .inl ⟨1, .succ .zero, rfl, rfl, fun _ => le_refl _⟩
    · exact absurd hf (by show ¬ (_ + 2 < 2); omega)

theorem prodBlock_sideOKI {ζ : Sigs} (E : Env ζ) :
    SideOKI E (NaturalModel.Asm.prodBlock : Inductive ζ NaturalModel.Asm.prodSig) := by
  intro s c f ι' η' s' ls' ps' is' hty
  obtain ⟨_ | _ | _, hf⟩ := f
  · cases hty
  · cases hty
  · exact absurd hf (by show ¬ (_ + 2 < 2); omega)

theorem prodSig_ne_eq : NaturalModel.Asm.prodSig ≠ Eq.sig :=
  eq_sig_of_noIdx fun _ => rfl

theorem listBlock_sideOKI {ζ : Sigs} (E : Env ζ) : SideOKI E (listBlock : Inductive ζ listSig) := by
  intro s c f ι' η' s' ls' ps' is' hty
  rcases c with ⟨_ | _ | _, hc⟩
  · exact absurd f.isLt (by show ¬ (f.val < 0); omega)
  · cases hty
  · exact absurd hc (by show ¬ (_ + 2 < 2); omega)

theorem listSig_ne_eq' : listSig ≠ Eq.sig :=
  fun h => absurd (congrArg IndSig.nparams h) (by decide)

/-- `Prod` is a structure. -/
theorem prodBlock_isStructure {ζ : Sigs} :
    (NaturalModel.Asm.prodBlock : Inductive ζ NaturalModel.Asm.prodSig).IsStructure 0 0 where
  sort_unique s := Subsingleton.elim _ _
  ctor_unique c := Subsingleton.elim _ _
  no_indices := ⟨fun i => i.elim0⟩
  no_recursive := ⟨fun f => f.elim0⟩
  largeElim := .inr (by simp [Level.one])

/-- `Nat`, the polymorphic block `List`, and the structure `Prod`. -/
abbrev natListProdEnv :=
  ((Env.nil.snoc (.inductive natBlock)).snoc (.inductive listBlock)).snoc
    (.inductive NaturalModel.Asm.prodBlock)

theorem nfAEnv_natListProd : NFAEnv natListProdEnv :=
  .gblock prodSig_ne_eq prodBlock_gblock (prodBlock_sideOKI _)
    (.gblock listSig_ne_eq' listBlock_gblock (listBlock_sideOKI _) nfAEnv_nat)

theorem deqi_natListProd : DEQI natListProdEnv :=
  nfAEnv_natListProd.toDEQI ⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩

end NaturalModel.Norm
