import NaturalModel.CanDEQG
import NaturalModel.AsmEnc

open Metalean.OldSet

/-!
# The glued interpretation of enumeration blocks

An enumeration block: no indices, constructors without fields, and either a level that is never
`0` or at most one constructor per sort (`Bool`, `Unit`, `Empty`, `True`, `False`, finite
enumerations, their mutual blocks). Its sort `s` denotes the glued code of the
set of numerals `0, …, nctors s - 1` (`ecar`), the constructor `c` the numeral `c`, the recursor
the minor premise selected by the numeral (`esel`). The relation of the code is `EnumRel`, the
glued relation `GRel` of the block without fields, stated without reference to the atoms.

* `CanEnumAtoms`: the atoms of a head (in a prefix) are these.
* `zindRules_enum`: Metalean's rules for the block in the glued model (`ZIndValR`: formation,
  constructors, recursor, ι, η for structures).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- An enumeration block. -/
structure EnumBlock {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop where
  noIdx : ∀ s, ι.nindices s = 0
  noFields : ∀ s c, (ι.ctors s c).nfields = 0
  noRec : ∀ s c, (ι.ctors s c).nrecFields = 0
  /-- Not propositional, or every sort has at most one constructor (`True`, `False`). -/
  large : ∀ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] ≠ 0 ∨ ∀ s, ι.nctors s ≤ 1

variable {ι : IndSig}

/-- The carrier of a sort of an enumeration block: the numerals of its constructors. -/
noncomputable def ecar (s : Fin ι.nsorts) : ZFSet.{u} :=
  Lam.sep fun z => ∃ c : Fin (ι.nctors s), z = SetModel.numeral c.val

theorem mem_ecar {s : Fin ι.nsorts} {z : ZFSet.{u}} :
    z ∈ ecar s ↔ ∃ c : Fin (ι.nctors s), z = SetModel.numeral c.val := by
  unfold ecar
  rw [mem_sep]
  constructor
  · exact fun h => h.2
  · rintro ⟨c, rfl⟩
    exact ⟨mem_range.mpr ⟨c.val, rfl⟩, c, rfl⟩

theorem numeral_mem_ecar (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (SetModel.numeral c.val : ZFSet.{u}) ∈ ecar s :=
  mem_ecar.mpr ⟨c, rfl⟩

theorem ecar_mem (s : Fin ι.nsorts) (k : Nat) : ecar.{u} s ∈ U_ k :=
  sep_mem_type (Lam_mem_type k)

open Classical in
/-- The recursor of an enumeration block: the minor premise selected by the numeral. -/
noncomputable def esel (s : Fin ι.nsorts) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    (vmaj : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ c : Fin (ι.nctors s), vmaj = SetModel.numeral c.val then vmins s h.choose else ∅

theorem esel_numeral (s : Fin ι.nsorts) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    (c : Fin (ι.nctors s)) : esel s vmins (SetModel.numeral c.val) = vmins s c := by
  have h : ∃ c' : Fin (ι.nctors s), (SetModel.numeral c.val : ZFSet.{u}) = SetModel.numeral c'.val := ⟨c, rfl⟩
  unfold esel
  rw [dif_pos h]
  have e : h.choose = c := Fin.ext (SetModel.numeral_injective h.choose_spec).symm
  rw [e]

variable {ζ : Sigs} (E : Env ζ)

/-- The relation of a sort of an enumeration block (the glued relation without fields). -/
def EnumRel (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (s : Fin ι.nsorts)
    (z : ZFSet.{u}) (r : CR ζ) : Prop :=
  ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
    (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0) (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
    E[.nil] ⊢ r.2 : r.1 ∧
    E[.nil] ⊢ r.1 ≡ .ind ηr s ls ps₀ (((E.get ηr).block.ctors s c).targetIndex ls ps₀ fds₀) typ ∧
    E[.nil] ⊢ r.2 ≡ .ctor ηr s c ls ps₀ fds₀ rfds₀ : r.1 ∧ z = SetModel.numeral c.val

theorem sat_EnumRel (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (s : Fin ι.nsorts) :
    SatP.{u} E (EnumRel E ηr ls s) := by
  rintro x T t ⟨c, ps₀, fds₀, rfds₀, hty, hT, ht, hz⟩
  refine ⟨hty, fun T' t' hTT' htt' => ?_⟩
  exact ⟨c, ps₀, fds₀, rfds₀, TypeEq.conv hTT' htt'.right, hTT'.symm.trans hT,
    TypeEq.conv hTT' (htt'.symm.trans ht), hz⟩

/-- The code of a sort of an enumeration block. -/
noncomputable def enumCode (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (s : Fin ι.nsorts) : ZFSet.{u} :=
  mkCodeC (ecar s) (EnumRel E ηr ls s)

/-- **The atoms of an enumeration head** `η` of a prefix, with image `ηr` in `E`. -/
structure CanEnumAtoms {ζ₁ : Sigs} (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) (η : Head ζ₁ (.inductive ι))
    (ηr : Head ζ (.inductive ι)) : Prop where
  ind : ∀ s ls vps vis, ε₁ (.ind η s ls vps vis) = enumCode E ηr ls s
  ctor : ∀ s c ls vps vfds vrec, ε₁ (.ctor η s c ls vps vfds vrec) = SetModel.numeral c.val
  recr : ∀ s ls l vps vms vmins vis vmaj, ε₁ (.recr η s ls l vps vms vmins vis vmaj) = esel s vmins vmaj

/-- A `∀` over a telescope of length `0`, in any ZF-presented model. -/
theorem zpi_mem_zero {Z : ZModel.{u}} {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {a k : Nat}
    (Δ : Ctx ζ₁ 0 a (a + k)) (hk : k = 0) (B : Expr ζ₁ 0 (a + k))
    (δ : Fin a → ZFSet.{u}) (vs : Fin k → ZFSet.{u}) {f : ZFSet.{u}}
    (hf : f ∈ fst (zden Z ε₁ ![] δ (Ctx.pi B Δ))) :
    f ∈ fst (zden Z ε₁ ![] (Fin.append δ vs) B) := by
  subst hk
  have h := Tele.heq_nil Δ (le_refl _)
  have e0 : Δ = .nil := eq_of_heq h
  subst e0
  have e : (Fin.append δ vs : Fin (a + 0) → ZFSet.{u}) = δ := funext fun v => Fin.append_left δ vs v
  rw [e]
  exact hf

section Rules

variable {E} {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive ι)}
  {ηr : Head ζ (.inductive ι)} (A : CanEnumAtoms E ε₁ η ηr) (hEn : EnumBlock (E₁.get η).block)
  (ls : Fin ι.nlevels → Level 0)
include A hEn

/-- A minor premise of an enumeration block lies in the motive at the constructor value. -/
theorem enum_minor_mem {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {vm : ZFSet.{u}}
    (h : vm ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c))) :
    vm ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms s)) (SetModel.numeral c.val)) := by
  rw [caseFnType_eq_pi3] at h
  have v1 : Fin (ι.ctors s c).nfields → ZFSet.{u} := fun _ => ∅
  have v2 : Fin (ι.ctors s c).nrecFields → ZFSet.{u} := fun _ => ∅
  have h1 := zpi_mem_zero _ (hEn.noFields s c) _ δ (fun _ => ∅) h
  have h2 := zpi_mem_zero _ (hEn.noRec s c) _ _ (fun _ => ∅) h1
  have h3 := zpi_mem_zero _ (hEn.noRec s c) _ _ (fun _ => ∅) h2
  rw [zden_caseTypeX, A.ctor, Aczel.apps_of_zero (hEn.noIdx s)] at h3
  exact h3

/-- **The rules of an enumeration block in the glued model.** -/
theorem zindValR_enum : ZIndValR (canZ E) ε₁ ![] (E₁.get η).block η ls where
  ind := by
    intro s vps vis _ _
    show ε₁ _ ∈ fst (csort E _)
    rw [A.ind, csort, fst_mkCodeC]
    rcases Nat.eq_zero_or_eq_succ_pred ((E₁.get η).block.level{ls}.eval ![]) with h0 | hk
    · rw [h0]
      have h1 : ∀ s, ι.nctors s ≤ 1 := (hEn.large ls).resolve_left (by rw [h0]; exact fun h => h rfl)
      refine mkCodeC_mem E ?_ (sat_EnumRel E ηr ls s)
      show ecar s ∈ truth
      refine mem_powerset.mpr fun z hz => ?_
      obtain ⟨c, rfl⟩ := mem_ecar.mp hz
      have hc : c.val = 0 := by have := c.isLt; have := h1 s; omega
      rw [hc]
      exact proof_mem_verum
    · rw [hk]
      exact mkCodeC_mem E (ecar_mem s _) (sat_EnumRel E ηr ls s)
  ctor := by
    intro s c vps vfds vrec _ _ _
    show ε₁ _ ∈ fst (ε₁ _)
    rw [A.ctor, A.ind, enumCode, fst_mkCodeC]
    exact numeral_mem_ecar s c
  recr := by
    intro s l vps vms vmins vis vmaj _ _ _ hmins _ hmaj
    change vmaj ∈ fst (ε₁ _) at hmaj
    rw [A.ind, enumCode, fst_mkCodeC, mem_ecar] at hmaj
    obtain ⟨c, rfl⟩ := hmaj
    show ε₁ _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((rm ι s s).apps (ri ι s))) _)
    rw [A.recr, esel_numeral, zden_apps', Aczel.apps_of_zero (hEn.noIdx s), rm_zden, rj_zden]
    have := enum_minor_mem A hEn ls _ _ _ s c (hmins s c)
    rwa [rm_zden] at this
  iota := by
    intro s c l vps vms vmins vfds vrec _ _ _ hmins _ _
    have hval : zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        ((E₁.get η).block.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        vmins (mi s c) := by
      show ε₁ (.recr η s ls l _ _ _ _ (ε₁ (.ctor η s c ls _ _ _))) = _
      rw [A.ctor, A.recr, esel_numeral, qmn_zden]
    refine ⟨?_, ?_⟩
    · rw [hval]
      unfold Inductive.iotaRhs
      rw [zden_apps', zden_apps', zden_apps', Aczel.apps_of_zero (hEn.noRec s c),
        Aczel.apps_of_zero (hEn.noRec s c), Aczel.apps_of_zero (hEn.noFields s c), qmn_zden]
    · rw [hval]
      show _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((qm ι s c s).apps _)) (ε₁ (.ctor η s c ls _ _ _)))
      rw [zden_apps', Aczel.apps_of_zero (hEn.noIdx s), qm_zden, A.ctor]
      have := enum_minor_mem A hEn ls _ _ _ s c (hmins s c)
      rwa [qm_zden] at this
  etaStruct := by
    intro n γ s c ps is maj h _ hmaj
    have hm := hmaj.mem
    change zden (canZ E) ε₁ ![] γ maj ∈ fst (ε₁ _) at hm
    rw [A.ind, enumCode, fst_mkCodeC, mem_ecar] at hm
    obtain ⟨c', hc'⟩ := hm
    have e : c' = c := h.ctor_unique c'
    subst e
    have hval : zden (canZ E) ε₁ ![] γ (h.rebuildTerm η ls ps maj) = SetModel.numeral c'.val := by
      show ε₁ (.ctor η s c' ls _ _ _) = _
      rw [A.ctor]
    refine ⟨by rw [hval, hc'], ?_⟩
    rw [hval]
    show _ ∈ fst (ε₁ _)
    rw [A.ind, enumCode, fst_mkCodeC]
    exact numeral_mem_ecar s c'

theorem zindRules_enum : ZIndRules (canZ E) ε₁ ![] (E₁.get η).block η ls :=
  (zindValR_iff_rules _ η ls).mp (zindValR_enum A hEn ls)

end Rules

end NaturalModel.Can
