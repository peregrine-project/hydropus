import NaturalModel.RelAsmOpt

open Metalean.OldSet

/-!
# `List` as an inductive block in the model of relational assemblies

`listBlock`: `List (α : Type)` (one parameter, constructors `nil` and `cons` with an ordinary
field of type `α` and a recursive field). Its relational W-type (`listRel`) relates two lists of
the same length whose elements are pairwise related by the relation of the parameter; a witness
is the list of the element witnesses (`listRelW`, nested pairs). The witness of the recursor is
built by recursion on the two lists (`listRecR`), from the witnesses of the minor premises.
This combines the parameter of `optBlock` with the recursion of `natBlock`.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel NaturalModel.ZSem NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-! ## Lists of sets -/

/-- The code of a list of sets. -/
noncomputable def listZ : List ZFSet.{u} → ZFSet.{u}
  | [] => pair ∅ ∅
  | x :: l => pair {∅} (pair x (listZ l))

/-- `cons` on codes. -/
noncomputable def consZ (x z : ZFSet.{u}) : ZFSet.{u} := pair {∅} (pair x z)

theorem listZ_cons (x : ZFSet.{u}) (l : List ZFSet.{u}) : listZ (x :: l) = consZ x (listZ l) := rfl

theorem empty_ne_singleton : (∅ : ZFSet.{u}) ≠ {∅} := by
  intro e
  have h2 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.mpr rfl
  rw [← e] at h2
  exact notMem_empty _ h2

theorem listZ_inj : ∀ {l m : List ZFSet.{u}}, listZ l = listZ m → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => absurd (pair_inj.mp h).1 empty_ne_singleton
  | _ :: _, [], h => absurd (pair_inj.mp h).1.symm empty_ne_singleton
  | x :: l, y :: m, h => by
    have h' := (pair_inj.mp (pair_inj.mp h).2)
    rw [h'.1, listZ_inj h'.2]

/-- The lists of length `n` over `C`. -/
noncomputable def lenSet (C : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => {listZ []}
  | n + 1 => image (fun p => pair {∅} p) (prod C (lenSet C n))

/-- The carrier of `List C`. -/
noncomputable def listSet (C : ZFSet.{u}) : ZFSet.{u} := ⋃₀ range (lenSet C)

theorem mem_lenSet {C z : ZFSet.{u}} : ∀ {n : ℕ}, z ∈ lenSet C n ↔
    ∃ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ C) ∧ l.length = n ∧ z = listZ l
  | 0 => by
    rw [lenSet, mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], by simp, rfl, rfl⟩
    · rintro ⟨l, -, hl, rfl⟩
      rw [List.length_eq_zero_iff.mp hl]
  | n + 1 => by
    rw [lenSet, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
      obtain ⟨l, hl, hlen, rfl⟩ := mem_lenSet.mp hy
      refine ⟨x :: l, ?_, by simp [hlen], rfl⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hx
      · exact hl a ha
    · rintro ⟨l, hl, hlen, rfl⟩
      cases l with
      | nil => simp at hlen
      | cons x l =>
        refine ⟨pair x (listZ l), pair_mem_prod.mpr ⟨hl x (List.mem_cons_self ..), ?_⟩, rfl⟩
        exact mem_lenSet.mpr ⟨l, fun a ha => hl a (List.mem_cons_of_mem _ ha), by simpa using hlen,
          rfl⟩

theorem mem_listSet {C z : ZFSet.{u}} :
    z ∈ listSet C ↔ ∃ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ C) ∧ z = listZ l := by
  rw [listSet, mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨n, rfl⟩ := mem_range.mp hy
    obtain ⟨l, hl, -, rfl⟩ := mem_lenSet.mp hz
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨lenSet C l.length, mem_range.mpr ⟨_, rfl⟩, mem_lenSet.mpr ⟨l, hl, rfl, rfl⟩⟩

theorem listZ_mem_listSet {C : ZFSet.{u}} {l : List ZFSet.{u}} (hl : ∀ x ∈ l, x ∈ C) :
    listZ l ∈ listSet C := mem_listSet.mpr ⟨l, hl, rfl⟩

theorem lenSet_mem_type {C : ZFSet.{u}} (h : C ∈ U_ 0) : ∀ n, lenSet C n ∈ U_ 0
  | 0 => singleton_mem_type (pair_mem_type empty_mem_type empty_mem_type)
  | n + 1 => image_mem_type (prod_mem_type h (lenSet_mem_type h n)) fun p hp =>
      pair_mem_type (singleton_mem_type empty_mem_type)
        (mem_type_of_mem (prod_mem_type h (lenSet_mem_type h n)) hp)

theorem listSet_mem_sort {C : ZFSet.{u}} (h : C ∈ S_ 1) : listSet C ∈ S_ 1 := by
  have h' : C ∈ U_ 0 := h
  have : Countable (Shrink.{u} ℕ) := Countable.of_equiv _ (equivShrink _)
  show ⋃₀ range (lenSet C) ∈ U_ 0
  exact sUnion_mem_type (range_mem_type (lt_of_le_of_lt Cardinal.mk_le_aleph0
    (Cardinal.inaccessible_isInaccessible.{u} 0).aleph0_lt) fun n => lenSet_mem_type h' n)

open Classical in
/-- Decoding of list codes. -/
noncomputable def listOf (z : ZFSet.{u}) : List ZFSet.{u} :=
  if h : ∃ l, listZ l = z then Classical.choose h else []

theorem listOf_listZ (l : List ZFSet.{u}) : listOf (listZ l) = l := by
  have h : ∃ m, listZ m = listZ l := ⟨l, rfl⟩
  rw [listOf, dite_eq_left_of_eq_true (eq_true h)]
  exact listZ_inj (Classical.choose_spec h)

/-! ## The relational `List` -/

/-- The witnesses of the relational `List` at two lists: nested pairs of element witnesses. -/
noncomputable def listRelW (RA : ZFSet.{u}) : List ZFSet.{u} → List ZFSet.{u} → ZFSet.{u}
  | [], [] => {∅}
  | x :: l, y :: m => prod (Aczel.app (Aczel.app RA x) y) (listRelW RA l m)
  | _, _ => ∅

/-- **The relational `List`**: the lifting of the relation `RA` between `C₁` and `C₂`. -/
noncomputable def listRel (C₁ C₂ RA : ZFSet.{u}) : ZFSet.{u} :=
  Aczel.lam (listSet C₁) fun z₁ => Aczel.lam (listSet C₂) fun z₂ =>
    listRelW RA (listOf z₁) (listOf z₂)

theorem listRel_app {C₁ C₂ RA : ZFSet.{u}} {l₁ l₂ : List ZFSet.{u}} (h₁ : ∀ x ∈ l₁, x ∈ C₁)
    (h₂ : ∀ x ∈ l₂, x ∈ C₂) :
    Aczel.app (Aczel.app (listRel C₁ C₂ RA) (listZ l₁)) (listZ l₂) = listRelW RA l₁ l₂ := by
  rw [listRel, Aczel.app_lam (listZ_mem_listSet h₁), Aczel.app_lam (listZ_mem_listSet h₂),
    listOf_listZ, listOf_listZ]

theorem listRelW_mem_type {C₁ C₂ RA : ZFSet.{u}} (hR : RA ∈ SetModel.relSet 1 C₁ C₂) :
    ∀ (l₁ l₂ : List ZFSet.{u}), (∀ x ∈ l₁, x ∈ C₁) → (∀ x ∈ l₂, x ∈ C₂) →
      listRelW RA l₁ l₂ ∈ U_ 0
  | [], [], _, _ => singleton_mem_type empty_mem_type
  | [], _ :: _, _, _ => empty_mem_type
  | _ :: _, [], _, _ => empty_mem_type
  | x :: l, y :: m, h₁, h₂ => by
    unfold SetModel.relSet at hR
    have k₁ : Aczel.app RA x ∈ Aczel.pi C₂ fun _ => S_ 1 :=
      aczel_app_mem_pi hR (h₁ x (List.mem_cons_self ..))
    have k₂ : Aczel.app (Aczel.app RA x) y ∈ S_ 1 := aczel_app_mem_pi k₁ (h₂ y (List.mem_cons_self ..))
    exact prod_mem_type k₂ (listRelW_mem_type hR l m (fun a ha => h₁ a (List.mem_cons_of_mem _ ha))
      (fun a ha => h₂ a (List.mem_cons_of_mem _ ha)))

theorem listRel_mem {C₁ C₂ RA : ZFSet.{u}} (hR : RA ∈ SetModel.relSet 1 C₁ C₂) :
    listRel C₁ C₂ RA ∈ SetModel.relSet 1 (listSet C₁) (listSet C₂) := by
  refine aczel_lam_mem_pi fun z₁ h₁ => aczel_lam_mem_pi fun z₂ h₂ => ?_
  obtain ⟨l₁, hl₁, rfl⟩ := mem_listSet.mp h₁
  obtain ⟨l₂, hl₂, rfl⟩ := mem_listSet.mp h₂
  rw [listOf_listZ, listOf_listZ]
  exact listRelW_mem_type hR l₁ l₂ hl₁ hl₂

/-! ## The block -/

@[reducible] def listConsSig : CtorSig 1 where
  nfields := 1
  nrecFields := 1
  recursiveArity := ![0]
  recursiveTarget := ![0]

@[reducible] def listSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _
    | 0 => Eq.ctorSig
    | 1 => listConsSig

def listNilCtor (s : Fin 1) : Ctor ζ listSig s Eq.ctorSig where
  ordinary f := ![] f
  recursive f := ![] f
  targetIndices i := ![] i

def listConsCtor (s : Fin 1) : Ctor ζ listSig s listConsSig where
  ordinary
    | ⟨0, _⟩ => ⟨.var 0, .succ .zero⟩
  recursive
    | ⟨0, _⟩ => ⟨.nil, fun i => ![] i⟩
  targetIndices i := ![] i

@[simp] theorem listConsCtor_recursive (s : Fin 1) :
    (listConsCtor (ζ := ζ) s).recursive 0 = ⟨.nil, fun i => ![] i⟩ := rfl

/-- `List (α : Type)`. -/
@[reducible] def listBlock : Inductive ζ listSig where
  params := .snoc .nil (.sort (.succ .zero))
  indices _ := .nil
  level := .succ .zero
  ctors
    | s, ⟨0, _⟩ => listNilCtor s
    | s, ⟨1, _⟩ => listConsCtor s

theorem snoc3_a {α : Type*} {n : Nat} (γ : Fin n → α) (a b c : α) (i : Fin 1) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) γ a) b) c
      (Fin.natAdd n i.castSucc.castSucc) = a := by
  obtain rfl := Fin.eq_zero i
  have : Fin.natAdd n (0 : Fin 1).castSucc.castSucc = (Fin.last n).castSucc.castSucc :=
    Fin.ext (by simp)
  rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem snoc3_b {α : Type*} {n : Nat} (γ : Fin n → α) (a b c : α) (i : Fin 1) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) γ a) b) c
      (Fin.natAdd (n + 1) i.castSucc) = b := by
  obtain rfl := Fin.eq_zero i
  have : Fin.natAdd (n + 1) (0 : Fin 1).castSucc = (Fin.last (n + 1)).castSucc := Fin.ext (by simp)
  rw [this, Fin.snoc_castSucc, Fin.snoc_last]

/-- Unfolding of the telescopes of `listBlock`. -/
syntax "listsimp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| listsimp $[$loc]?) => `(tactic| simp! [Inductive.caseFnType, Inductive.caseTele,
      Inductive.caseType, Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary,
      CtorSig.caseRecursive, Ctor.targetIndex, listNilCtor, listConsCtor, Ctor.fieldTele,
      Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
      Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams,
      RecField.instantiatedType, Ctor.ihType, RecField.ihType, Ctx.pi,
      RecField.instantiatedIndices, RecField.instantiatedTelescope, Ctor.ihTypeWith,
      CtorSig.fieldOrdinary, CtorSig.fieldRecursive, Inductive.paramType, zden, zden_wk,
      Fin.snoc_last, snoc_natAdd0, snoc_natAdd0', listConsCtor_recursive, Tele.foldr, Ctx.substN] $[$loc]?)

/-! ## The atoms -/

/-- The realizers of a list: `cn` for `nil`, `cc wx wl` for `cons x l`. -/
def listReal (cn : LBTerm) (cc : LBTerm → LBTerm → LBTerm) (A : ZFSet.{u}) :
    List ZFSet.{u} → LBTerm → Prop
  | [], v => v = cn
  | x :: l, v => ∃ wx wl, RelZ A x wx ∧ listReal cn cc A l wl ∧ v = cc wx wl

/-- The assembly of `List A`. -/
noncomputable def listCode (cn : LBTerm) (cc : LBTerm → LBTerm → LBTerm) (A : ZFSet.{u}) :
    ZFSet.{u} :=
  mkCode (listSet (fst A)) fun z v => listReal cn cc A (listOf z) v

theorem listCode_mem (cn : LBTerm) (cc : LBTerm → LBTerm → LBTerm) {A : ZFSet.{u}}
    (h : A ∈ V.{u} 1) : listCode cn cc A ∈ V.{u} 1 :=
  mkCode_mem (listSet_mem_sort (fst_mem_of_mem_V h)) _

/-- The recursor on lists. -/
noncomputable def listRecZ (m0 m1 : ZFSet.{u}) : List ZFSet.{u} → ZFSet.{u}
  | [] => m0
  | x :: l => Aczel.app (Aczel.app (Aczel.app m1 x) (listZ l)) (listRecZ m0 m1 l)

/-- The relational recursor on lists, from the triples `T0`, `T1` of the minor premises and a
witness of the relatedness of the two lists. -/
noncomputable def listRecR (T0 T1 : ZFSet.{u}) : List ZFSet.{u} → List ZFSet.{u} → ZFSet.{u} →
    ZFSet.{u}
  | [], [], _ => snd T0
  | x :: l, y :: m, w =>
    Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
      (Aczel.app (snd T1) x) y) (fst w)) (listZ l)) (listZ m)) (snd w))
      (listRecZ (fst (fst T0)) (fst (fst T1)) l)) (listRecZ (snd (fst T0)) (snd (fst T1)) m))
      (listRecR T0 T1 l m (snd w))
  | _, _, _ => ∅

/-- The atoms of a `List` head in an assembly model. -/
structure AsmListAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive listSig)) (cn : LBTerm)
    (cc : LBTerm → LBTerm → LBTerm) : Prop where
  ind : ∀ s ls vps vis, ε (.ind η s ls vps vis) = listCode cn cc (vps ⟨0, Nat.zero_lt_one⟩)
  nil : ∀ s (h : 0 < listSig.nctors s) ls vps vfds vrec, ε (.ctor η s ⟨0, h⟩ ls vps vfds vrec) = listZ []
  cons : ∀ s (h : 1 < listSig.nctors s) ls vps vfds vrec,
    ε (.ctor η s ⟨1, h⟩ ls vps vfds vrec) = consZ (vfds ⟨0, Nat.zero_lt_one⟩) (vrec ⟨0, Nat.zero_lt_one⟩)
  recr : ∀ s ls l vps vms vmins vis (lst : List ZFSet.{u}),
    ε (.recr η s ls l vps vms vmins vis (listZ lst)) = listRecZ (vmins s 0) (vmins s 1) lst

/-- The relational atoms of a `List` head. -/
structure RelListAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive listSig)) : Prop where
  ind : ∀ s ls ps is, εR (.ind η s ls ps is) =
    listRel (fst (fst (fst (ps ⟨0, Nat.zero_lt_one⟩)))) (fst (snd (fst (ps ⟨0, Nat.zero_lt_one⟩))))
      (snd (ps ⟨0, Nat.zero_lt_one⟩))
  nil : ∀ s (h : 0 < listSig.nctors s) ls ps fds recs, εR (.ctor η s ⟨0, h⟩ ls ps fds recs) = ∅
  cons : ∀ s (h : 1 < listSig.nctors s) ls ps fds recs,
    εR (.ctor η s ⟨1, h⟩ ls ps fds recs) =
      pair (snd (fds ⟨0, Nat.zero_lt_one⟩)) (snd (recs ⟨0, Nat.zero_lt_one⟩))
  recr : ∀ s ls l ps ms mins is maj (l₁ l₂ : List ZFSet.{u}), fst (fst maj) = listZ l₁ →
    snd (fst maj) = listZ l₂ → εR (.recr η s ls l ps ms mins is maj) =
      listRecR (mins s 0) (mins s 1) l₁ l₂ (snd maj)

/-- **The relational recursor on lists**: typing of the recursor values on both sides and
relatedness, by induction on the lists, from the typing and relatedness of the minor
premises. -/
theorem listRecR_mem {C₁ C₂ RA M₁ M₂ W m0₁ m1₁ m0₂ m1₂ w0 w1 : ZFSet.{u}}
    (h0₁ : m0₁ ∈ fst (Aczel.app M₁ (listZ [])))
    (h0₂ : m0₂ ∈ fst (Aczel.app M₂ (listZ [])))
    (h0R : w0 ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app W (listZ [])) (listZ [])) ∅)
      m0₁) m0₂)
    (h1₁ : ∀ x ∈ C₁, ∀ l : List ZFSet.{u}, (∀ a ∈ l, a ∈ C₁) → ∀ y,
      y ∈ fst (Aczel.app M₁ (listZ l)) →
      Aczel.app (Aczel.app (Aczel.app m1₁ x) (listZ l)) y ∈ fst (Aczel.app M₁ (listZ (x :: l))))
    (h1₂ : ∀ x ∈ C₂, ∀ l : List ZFSet.{u}, (∀ a ∈ l, a ∈ C₂) → ∀ y,
      y ∈ fst (Aczel.app M₂ (listZ l)) →
      Aczel.app (Aczel.app (Aczel.app m1₂ x) (listZ l)) y ∈ fst (Aczel.app M₂ (listZ (x :: l))))
    (h1R : ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, ∀ r ∈ Aczel.app (Aczel.app RA x₁) x₂,
      ∀ l₁ l₂ : List ZFSet.{u}, (∀ a ∈ l₁, a ∈ C₁) → (∀ a ∈ l₂, a ∈ C₂) →
      ∀ s ∈ listRelW RA l₁ l₂, ∀ y₁ y₂ w, y₁ ∈ fst (Aczel.app M₁ (listZ l₁)) →
      y₂ ∈ fst (Aczel.app M₂ (listZ l₂)) →
      w ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app W (listZ l₁)) (listZ l₂)) s) y₁) y₂ →
      Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
        (Aczel.app w1 x₁) x₂) r) (listZ l₁)) (listZ l₂)) s) y₁) y₂) w ∈
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app W (listZ (x₁ :: l₁)))
          (listZ (x₂ :: l₂))) (pair r s))
          (Aczel.app (Aczel.app (Aczel.app m1₁ x₁) (listZ l₁)) y₁))
          (Aczel.app (Aczel.app (Aczel.app m1₂ x₂) (listZ l₂)) y₂)) :
    ∀ (l₁ l₂ : List ZFSet.{u}) (w : ZFSet.{u}), (∀ a ∈ l₁, a ∈ C₁) → (∀ a ∈ l₂, a ∈ C₂) →
      w ∈ listRelW RA l₁ l₂ →
      listRecZ m0₁ m1₁ l₁ ∈ fst (Aczel.app M₁ (listZ l₁)) ∧
      listRecZ m0₂ m1₂ l₂ ∈ fst (Aczel.app M₂ (listZ l₂)) ∧
      listRecR (pair (pair m0₁ m0₂) w0) (pair (pair m1₁ m1₂) w1) l₁ l₂ w ∈
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app W (listZ l₁)) (listZ l₂)) w)
          (listRecZ m0₁ m1₁ l₁)) (listRecZ m0₂ m1₂ l₂)
  | [], [], w, _, _, hw => by
    obtain rfl := mem_singleton.mp hw
    exact ⟨h0₁, h0₂, by simpa only [listRecR, listRecZ, snd_pair] using h0R⟩
  | [], _ :: _, _, _, _, hw => absurd hw (notMem_empty _)
  | _ :: _, [], _, _, _, hw => absurd hw (notMem_empty _)
  | x₁ :: l₁, x₂ :: l₂, w, hl₁, hl₂, hw => by
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_prod.mp hw
    have hl₁' : ∀ a ∈ l₁, a ∈ C₁ := fun a ha => hl₁ a (List.mem_cons_of_mem _ ha)
    have hl₂' : ∀ a ∈ l₂, a ∈ C₂ := fun a ha => hl₂ a (List.mem_cons_of_mem _ ha)
    obtain ⟨i₁, i₂, iR⟩ := listRecR_mem h0₁ h0₂ h0R h1₁ h1₂ h1R l₁ l₂ s hl₁' hl₂' hs
    refine ⟨h1₁ x₁ (hl₁ x₁ (List.mem_cons_self ..)) l₁ hl₁' _ i₁,
      h1₂ x₂ (hl₂ x₂ (List.mem_cons_self ..)) l₂ hl₂' _ i₂, ?_⟩
    simp only [listRecR, listRecZ, fst_pair, snd_pair]
    exact h1R x₁ (hl₁ x₁ (List.mem_cons_self ..)) x₂ (hl₂ x₂ (List.mem_cons_self ..)) r hr l₁ l₂
      hl₁' hl₂' s hs _ _ _ i₁ i₂ iR

variable {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}}
  {η : Head ζ (.inductive listSig)} {cn₁ cn₂ : LBTerm} {cc₁ cc₂ : LBTerm → LBTerm → LBTerm}

/-- The minor premises of `List.rec` give the relational recursor on lists. -/
theorem list_minors_key (S₁ : AsmListAtoms ε₁ η cn₁ cc₁) (S₂ : AsmListAtoms ε₂ η cn₂ cc₂)
    (R : RelListAtoms εR η) {ls : Fin 0 → Level 0} {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
    {ps₁ : Fin listSig.nparams → Expr ζ 0 n} {ms₁ : Fin listSig.nsorts → Expr ζ 0 n}
    {mins₁ mins₂ : (s : Fin listSig.nsorts) → Fin (listSig.nctors s) → Expr ζ 0 n}
    (hmins : ∀ s c, HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ s c) (mins₂ s c)
      ((listBlock (ζ := ζ)).caseFnType η ls ps₁ ms₁ s c)) :
    ∀ (l₁ l₂ : List ZFSet.{u}) (w : ZFSet.{u}),
      (∀ a ∈ l₁, a ∈ fst (zden (asmZ rp₁) ε₁ ![] γ₁ (ps₁ 0))) →
      (∀ a ∈ l₂, a ∈ fst (zden (asmZ rp₂) ε₂ ![] γ₂ (ps₁ 0))) →
      w ∈ listRelW (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ 0)) l₁ l₂ →
      listRecZ (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 0)) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1)) l₁ ∈
        fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (listZ l₁)) ∧
      listRecZ (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 0)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) l₂ ∈
        fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (listZ l₂)) ∧
      listRecR (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 0)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 0)))
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 0)))
        (pair (pair (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)))
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 1))) l₁ l₂ w ∈
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 0)) (listZ l₁)) (listZ l₂)) w)
          (listRecZ (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 0)) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1)) l₁))
          (listRecZ (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 0)) (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) l₂) := by
  have hm0R := (hmins 0 0).1.2
  have hm0t₁ := (hmins 0 0).2.1.mem
  have hm0t₂ := (hmins 0 0).2.2.mem
  have n₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 0 ls vps vfds vrec) = listZ [] :=
    fun vps vfds vrec => S₁.nil 0 (by decide) ls vps vfds vrec
  have n₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 0 ls vps vfds vrec) = listZ [] :=
    fun vps vfds vrec => S₂.nil 0 (by decide) ls vps vfds vrec
  have nR : ∀ ps fds recs, εR (.ctor η 0 0 ls ps fds recs) = ∅ :=
    fun ps fds recs => R.nil 0 (by decide) ls ps fds recs
  listsimp at hm0R hm0t₁ hm0t₂
  simp only [witH, tmH] at hm0R
  listsimp at hm0R
  simp only [n₁, n₂, nR] at hm0R hm0t₁ hm0t₂
  have hm1t₁ : zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1) ∈
      (asmZ rp₁).car (zden (asmZ rp₁) ε₁ ![] γ₁ (.forallE _ _)) := (hmins 0 1).2.1.mem
  have h1₁ : ∀ x ∈ fst (zden (asmZ rp₁) ε₁ ![] γ₁ (ps₁ 0)), ∀ l : List ZFSet.{u},
      (∀ a ∈ l, a ∈ fst (zden (asmZ rp₁) ε₁ ![] γ₁ (ps₁ 0))) → ∀ y,
      y ∈ fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (listZ l)) →
      Aczel.app (Aczel.app (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1)) x) (listZ l)) y ∈
        fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (listZ (x :: l))) := by
    intro x hx l hl y hy
    have a := car_app_forallE hm1t₁ (x := x) (by listsimp; exact hx)
    have b := car_app_forallE a (x := listZ l) (by
      listsimp
      change _ ∈ fst (ε₁ _)
      rw [S₁.ind, listCode, fst_mkCode]
      exact listZ_mem_listSet hl)
    have c := car_app_forallE b (x := y) (by listsimp; exact hy)
    have c₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 1 ls vps vfds vrec) =
        consZ (vfds ⟨0, Nat.zero_lt_one⟩) (vrec ⟨0, Nat.zero_lt_one⟩) :=
      fun vps vfds vrec => S₁.cons 0 (by decide) ls vps vfds vrec
    listsimp at c
    simp only [c₁, snoc3_a, snoc3_b] at c
    rw [listZ_cons]
    exact c
  have hm1t₂ : zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1) ∈
      (asmZ rp₂).car (zden (asmZ rp₂) ε₂ ![] γ₂ (.forallE _ _)) := (hmins 0 1).2.2.mem
  have hm1R : tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 1) ∈
      witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE _ _) (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1))
        (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) := (hmins 0 1).1.2
  have c₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 1 ls vps vfds vrec) =
      consZ (vfds ⟨0, Nat.zero_lt_one⟩) (vrec ⟨0, Nat.zero_lt_one⟩) :=
    fun vps vfds vrec => S₁.cons 0 (by decide) ls vps vfds vrec
  have c₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 1 ls vps vfds vrec) =
      consZ (vfds ⟨0, Nat.zero_lt_one⟩) (vrec ⟨0, Nat.zero_lt_one⟩) :=
    fun vps vfds vrec => S₂.cons 0 (by decide) ls vps vfds vrec
  have cR : ∀ ps fds recs, εR (.ctor η 0 1 ls ps fds recs) =
      pair (snd (fds ⟨0, Nat.zero_lt_one⟩)) (snd (recs ⟨0, Nat.zero_lt_one⟩)) :=
    fun ps fds recs => R.cons 0 (by decide) ls ps fds recs
  have h1₂ : ∀ x ∈ fst (zden (asmZ rp₂) ε₂ ![] γ₂ (ps₁ 0)), ∀ l : List ZFSet.{u},
      (∀ a ∈ l, a ∈ fst (zden (asmZ rp₂) ε₂ ![] γ₂ (ps₁ 0))) → ∀ y,
      y ∈ fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (listZ l)) →
      Aczel.app (Aczel.app (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) x) (listZ l)) y ∈
        fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (listZ (x :: l))) := by
    intro x hx l hl y hy
    have a := car_app_forallE hm1t₂ (x := x) (by listsimp; exact hx)
    have b := car_app_forallE a (x := listZ l) (by
      listsimp
      change _ ∈ fst (ε₂ _)
      rw [S₂.ind, listCode, fst_mkCode]
      exact listZ_mem_listSet hl)
    have c := car_app_forallE b (x := y) (by listsimp; exact hy)
    listsimp at c
    simp only [c₂, snoc3_a, snoc3_b] at c
    rw [listZ_cons]
    exact c
  have h1R : ∀ x₁ ∈ fst (zden (asmZ rp₁) ε₁ ![] γ₁ (ps₁ 0)), ∀ x₂ ∈ fst (zden (asmZ rp₂) ε₂ ![] γ₂ (ps₁ 0)),
      ∀ r ∈ Aczel.app (Aczel.app (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ 0)) x₁) x₂,
      ∀ l₁ l₂ : List ZFSet.{u}, (∀ a ∈ l₁, a ∈ fst (zden (asmZ rp₁) ε₁ ![] γ₁ (ps₁ 0))) →
      (∀ a ∈ l₂, a ∈ fst (zden (asmZ rp₂) ε₂ ![] γ₂ (ps₁ 0))) →
      ∀ s ∈ listRelW (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ 0)) l₁ l₂, ∀ y₁ y₂ w,
      y₁ ∈ fst (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (ms₁ 0)) (listZ l₁)) →
      y₂ ∈ fst (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (ms₁ 0)) (listZ l₂)) →
      w ∈ Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
        (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 0)) (listZ l₁)) (listZ l₂)) s) y₁) y₂ →
      Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
        (Aczel.app (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ 0 1)) x₁) x₂) r) (listZ l₁))
        (listZ l₂)) s) y₁) y₂) w ∈
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ 0)) (listZ (x₁ :: l₁)))
          (listZ (x₂ :: l₂))) (pair r s))
          (Aczel.app (Aczel.app (Aczel.app (zden (asmZ rp₁) ε₁ ![] γ₁ (mins₁ 0 1)) x₁) (listZ l₁)) y₁))
          (Aczel.app (Aczel.app (Aczel.app (zden (asmZ rp₂) ε₂ ![] γ₂ (mins₁ 0 1)) x₂) (listZ l₂)) y₂) := by
    intro x₁ hx₁ x₂ hx₂ r hr l₁ l₂ hl₁ hl₂ s hs y₁ y₂ w hy₁ hy₂ hw
    have k1 := rwitH_forallE_app hm1t₁ hm1t₂ hm1R (a₁ := x₁) (a₂ := x₂) (w := r)
      (by listsimp; exact hx₁) (by listsimp; exact hx₂) (by listsimp; simp only [witH]; exact hr)
    have a₁ := car_app_forallE hm1t₁ (x := x₁) (by listsimp; exact hx₁)
    have a₂ := car_app_forallE hm1t₂ (x := x₂) (by listsimp; exact hx₂)
    have k2 := rwitH_forallE_app a₁ a₂ k1 (a₁ := listZ l₁) (a₂ := listZ l₂) (w := s)
      (by
        listsimp
        change _ ∈ fst (ε₁ _)
        rw [S₁.ind, listCode, fst_mkCode]
        exact listZ_mem_listSet (fun a ha => by simp only [zden_wk]; exact hl₁ a ha))
      (by
        listsimp
        change _ ∈ fst (ε₂ _)
        rw [S₂.ind, listCode, fst_mkCode]
        exact listZ_mem_listSet (fun a ha => by simp only [zden_wk]; exact hl₂ a ha))
      (by
        listsimp
        simp only [witH, tmH, R.ind, fst_pair, snd_pair, zden_wk, tmH_wk]
        have e := listRel_app (RA := tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ 0)) hl₁ hl₂
        exact (congrArg (s ∈ ·) e).mpr hs)
    have b₁ := car_app_forallE a₁ (x := listZ l₁) (by
        listsimp
        change _ ∈ fst (ε₁ _)
        rw [S₁.ind, listCode, fst_mkCode]
        exact listZ_mem_listSet (fun a ha => by simp only [zden_wk]; exact hl₁ a ha))
    have b₂ := car_app_forallE a₂ (x := listZ l₂) (by
        listsimp
        change _ ∈ fst (ε₂ _)
        rw [S₂.ind, listCode, fst_mkCode]
        exact listZ_mem_listSet (fun a ha => by simp only [zden_wk]; exact hl₂ a ha))
    have k3 := rwitH_forallE_app b₁ b₂ k2 (a₁ := y₁) (a₂ := y₂) (w := w)
      (by listsimp; exact hy₁) (by listsimp; exact hy₂)
      (by simp only [witH]; listsimp; simp only [tmH_wk]; exact hw)
    listsimp at k3
    simp only [witH, tmH, tmH_wk, zden] at k3
    listsimp at k3
    simp only [c₁, c₂, cR, snoc3_a, snoc3_b, snd_pair] at k3
    rw [tmH_wk, tmH_wk, tmH_wk] at k3
    exact k3
  exact listRecR_mem hm0t₁ hm0t₂ hm0R h1₁ h1₂ h1R

theorem relAsmIndRulesS_list (S₁ : AsmListAtoms ε₁ η cn₁ cc₁) (S₂ : AsmListAtoms ε₂ η cn₂ cc₂)
    (R : RelListAtoms εR η) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR (listBlock (ζ := ζ)) η ls where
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
        relAsmH_app_uR (listCode_mem _ _ hV₁) (listCode_mem _ _ hV₂)]
      simp only [listCode, fst_mkCode]
      exact listRel_mem hAR
  ctor := by
    intro n γ₁ γ₂ ρ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    match c with
    | ⟨0, _⟩ =>
      refine ⟨by simp only [tmH, R.nil], ?_⟩
      simp only [witH, tmH, zden, R.ind, R.nil, S₁.nil, S₂.nil]
      erw [listRel_app (C₁ := fst _) (C₂ := fst _) (l₁ := []) (l₂ := []) (by simp) (by simp)]
      exact mem_singleton.mpr rfl
    | ⟨1, _⟩ =>
      have hf := hfds ⟨0, Nat.zero_lt_one⟩
      have hx₁ := hf.2.1.mem
      have hx₂ := hf.2.2.mem
      have hxR := hf.1.2
      simp! [listConsCtor] at hx₁ hx₂ hxR
      have hr := hrec ⟨0, Nat.zero_lt_one⟩
      have hr1 := hr.2.1.mem
      have hr2 := hr.2.2.mem
      have hrR := hr.1.2
      simp! [RecField.instantiatedType, RecField.instantiatedIndices,
        RecField.instantiatedTelescope, Ctx.pi, listConsCtor, S₁.ind, S₂.ind, R.ind, listCode,
        fst_mkCode, witH, tmH] at hr1 hr2 hrR
      change _ ∈ fst (mkCode _ _) at hr1 hr2
      rw [fst_mkCode] at hr1 hr2
      obtain ⟨l₁, hl₁, e₁⟩ := mem_listSet.mp hr1
      obtain ⟨l₂, hl₂, e₂⟩ := mem_listSet.mp hr2
      refine ⟨?_, ?_⟩
      · simp only [tmH, R.cons, snd_pair]
        rw [hf.1.1, hr.1.1]
      · simp only [witH, tmH, zden, R.ind, R.cons, S₁.cons, S₂.cons, fst_pair, snd_pair]
        have e₁' : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (recFds₁ ⟨0, Nat.zero_lt_one⟩) = listZ l₁ := e₁
        have e₂' : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (recFds₁ ⟨0, Nat.zero_lt_one⟩) = listZ l₂ := e₂
        rw [e₁, e₂, listRel_app hl₁ hl₂] at hrR
        rw [e₁', e₂', ← listZ_cons, ← listZ_cons]
        have hx₁' : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds₁ ⟨0, Nat.zero_lt_one⟩) ∈
            fst (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ ⟨0, Nat.zero_lt_one⟩)) := hx₁
        have hx₂' : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds₁ ⟨0, Nat.zero_lt_one⟩) ∈
            fst (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ ⟨0, Nat.zero_lt_one⟩)) := hx₂
        rw [listRel_app (fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hx₁'
            · exact hl₁ a ha)
          (fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hx₂'
            · exact hl₂ a ha)]
        simp only [listRelW]
        exact pair_mem_prod.mpr ⟨hxR, hrR⟩
  recr := by
    intro n γ₁ γ₂ ρ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    obtain rfl := Fin.eq_zero s
    have hj1 := hmaj.2.1.mem
    have hj2 := hmaj.2.2.mem
    change zden _ ε₁ ![] γ₁ maj₁ ∈ fst (ε₁ _) at hj1
    change zden _ ε₂ ![] γ₂ maj₁ ∈ fst (ε₂ _) at hj2
    rw [S₁.ind, listCode, fst_mkCode] at hj1
    rw [S₂.ind, listCode, fst_mkCode] at hj2
    obtain ⟨l₁, hl₁, e₁⟩ := mem_listSet.mp hj1
    obtain ⟨l₂, hl₂, e₂⟩ := mem_listSet.mp hj2
    have hj := hmaj.1.2
    simp only [witH, tmH, R.ind, fst_pair, snd_pair] at hj
    rw [e₁, e₂, listRel_app hl₁ hl₂] at hj
    have h1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₁ = listZ l₁ := e₁
    have h2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₁ = listZ l₂ := e₂
    have f₁ : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ maj₂ = listZ l₁ := hmaj.2.1.eq.symm.trans h1
    have f₂ : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ maj₂ = listZ l₂ := hmaj.2.2.eq.symm.trans h2
    obtain ⟨-, -, key⟩ := list_minors_key S₁ S₂ R hmins l₁ l₂ _ hl₁ hl₂ hj
    refine ⟨?_, ?_⟩
    · simp only [tmH]
      rw [R.recr _ _ _ _ _ _ _ _ l₁ l₂ (by simp only [fst_pair]; exact h1)
          (by simp only [fst_pair, snd_pair]; exact h2),
        R.recr _ _ _ _ _ _ _ _ l₁ l₂ (by simp only [fst_pair]; exact f₁)
          (by simp only [fst_pair, snd_pair]; exact f₂)]
      simp only [(hmins 0 0).1.1, (hmins 0 0).2.1.eq, (hmins 0 0).2.2.eq, (hmins 0 1).1.1,
        (hmins 0 1).2.1.eq, (hmins 0 1).2.2.eq, snd_pair, hmaj.1.1]
    · simp only [witH, tmH]
      rw [R.recr _ _ _ _ _ _ _ _ l₁ l₂ (by simp only [fst_pair]; exact h1)
          (by simp only [fst_pair, snd_pair]; exact h2)]
      listsimp
      simp only [h1, h2, snd_pair, S₁.recr, S₂.recr]
      exact key
  iota := by
    intro n γ₁ γ₂ ρ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    obtain rfl := Fin.eq_zero s
    have key := list_minors_key S₁ S₂ R hmins
    have n₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 0 ls vps vfds vrec) = listZ [] :=
      fun vps vfds vrec => S₁.nil 0 (by decide) ls vps vfds vrec
    have n₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 0 ls vps vfds vrec) = listZ [] :=
      fun vps vfds vrec => S₂.nil 0 (by decide) ls vps vfds vrec
    have nR : ∀ ps fds recs, εR (.ctor η 0 0 ls ps fds recs) = ∅ :=
      fun ps fds recs => R.nil 0 (by decide) ls ps fds recs
    have c₁ : ∀ vps vfds vrec, ε₁ (.ctor η 0 1 ls vps vfds vrec) =
        consZ (vfds ⟨0, Nat.zero_lt_one⟩) (vrec ⟨0, Nat.zero_lt_one⟩) :=
      fun vps vfds vrec => S₁.cons 0 (by decide) ls vps vfds vrec
    have c₂ : ∀ vps vfds vrec, ε₂ (.ctor η 0 1 ls vps vfds vrec) =
        consZ (vfds ⟨0, Nat.zero_lt_one⟩) (vrec ⟨0, Nat.zero_lt_one⟩) :=
      fun vps vfds vrec => S₂.cons 0 (by decide) ls vps vfds vrec
    have cR : ∀ ps fds recs, εR (.ctor η 0 1 ls ps fds recs) =
        pair (snd (fds ⟨0, Nat.zero_lt_one⟩)) (snd (recs ⟨0, Nat.zero_lt_one⟩)) :=
      fun ps fds recs => R.cons 0 (by decide) ls ps fds recs
    match c with
    | ⟨0, _⟩ =>
      obtain ⟨-, -, k0⟩ := key List.nil List.nil ∅ (by simp) (by simp) (mem_singleton.mpr rfl)
      simp only [listRecR, listRecZ, snd_pair] at k0
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH]
        rw [R.recr _ _ _ _ _ _ _ _ List.nil List.nil (by simp only [fst_pair, zden]; exact S₁.nil _ _ _ _ _ _)
          (by simp only [fst_pair, snd_pair, zden]; exact S₂.nil _ _ _ _ _ _)]
        listsimp
      · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
        rw [R.recr _ _ _ _ _ _ _ _ List.nil List.nil (by simp only [fst_pair, zden]; exact S₁.nil _ _ _ _ _ _)
          (by simp only [fst_pair, snd_pair, zden]; exact S₂.nil _ _ _ _ _ _)]
        listsimp
        simp only [n₁, n₂, nR]
        erw [S₁.recr 0 ls l _ _ _ _ List.nil, S₂.recr 0 ls l _ _ _ _ List.nil]
        simp only [listRecZ]
        exact k0
    | ⟨1, h1⟩ =>
      have hf := hfds ⟨0, Nat.zero_lt_one⟩
      have hx₁ := hf.2.1.mem
      have hx₂ := hf.2.2.mem
      have hxR := hf.1.2
      simp! [listConsCtor] at hx₁ hx₂ hxR
      have hr := hrec ⟨0, Nat.zero_lt_one⟩
      have hr1 := hr.2.1.mem
      have hr2 := hr.2.2.mem
      have hrR := hr.1.2
      simp! [RecField.instantiatedType, RecField.instantiatedIndices,
        RecField.instantiatedTelescope, Ctx.pi, listConsCtor, S₁.ind, S₂.ind, R.ind, listCode,
        fst_mkCode, witH, tmH] at hr1 hr2 hrR
      change _ ∈ fst (mkCode _ _) at hr1 hr2
      rw [fst_mkCode] at hr1 hr2
      obtain ⟨l₁, hl₁, e₁⟩ := mem_listSet.mp hr1
      obtain ⟨l₂, hl₂, e₂⟩ := mem_listSet.mp hr2
      rw [e₁, e₂, listRel_app hl₁ hl₂] at hrR
      have e₁' : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (recFds ⟨0, Nat.zero_lt_one⟩) = listZ l₁ := e₁
      have e₂' : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (recFds ⟨0, Nat.zero_lt_one⟩) = listZ l₂ := e₂
      have hx₁' : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds ⟨0, Nat.zero_lt_one⟩) ∈
          fst (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps ⟨0, Nat.zero_lt_one⟩)) := hx₁
      have hx₂' : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds ⟨0, Nat.zero_lt_one⟩) ∈
          fst (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps ⟨0, Nat.zero_lt_one⟩)) := hx₂
      have hm₁ : ∀ a ∈ zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds ⟨0, Nat.zero_lt_one⟩) :: l₁,
          a ∈ fst (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps ⟨0, Nat.zero_lt_one⟩)) := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hx₁'
        · exact hl₁ a ha
      have hm₂ : ∀ a ∈ zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds ⟨0, Nat.zero_lt_one⟩) :: l₂,
          a ∈ fst (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps ⟨0, Nat.zero_lt_one⟩)) := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hx₂'
        · exact hl₂ a ha
      obtain ⟨-, -, kk⟩ := key _ _ _ hm₁ hm₂ (pair_mem_prod.mpr ⟨hxR, hrR⟩)
      have hc₁ : ∀ vps, ε₁ (.ctor η 0 1 ls vps
          (fun x => zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds x))
          (fun x => zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (recFds x))) =
          listZ (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (fds ⟨0, Nat.zero_lt_one⟩) :: l₁) := by
        intro vps
        rw [c₁, e₁', listZ_cons]
      have hc₂ : ∀ vps, ε₂ (.ctor η 0 1 ls vps
          (fun x => zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds x))
          (fun x => zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (recFds x))) =
          listZ (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (fds ⟨0, Nat.zero_lt_one⟩) :: l₂) := by
        intro vps
        rw [c₂, e₂', listZ_cons]
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs, tmH]
        listsimp
        rw [R.recr _ _ _ _ _ _ _ _ _ _ (by simp only [fst_pair]; exact hc₁ _)
          (by simp only [fst_pair, snd_pair]; exact hc₂ _)]
        simp! [Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH, Ctx.lam, Expr.applyBound,
          listConsCtor_recursive]
        listsimp
        rw [R.recr _ _ _ _ _ _ _ _ l₁ l₂ (by simp only [fst_pair]; exact e₁')
          (by simp only [fst_pair, snd_pair]; exact e₂')]
        simp only [listRecR, cR, fst_pair, snd_pair]
        erw [e₁', e₂', S₁.recr, S₂.recr]
        rfl
      · simp only [witH, tmH, Inductive.iotaLhs, Inductive.iotaType]
        listsimp
        rw [R.recr _ _ _ _ _ _ _ _ _ _ (by simp only [fst_pair]; exact hc₁ _)
          (by simp only [fst_pair, snd_pair]; exact hc₂ _)]
        rw [hc₁, hc₂, cR, S₁.recr, S₂.recr]
        simp only [snd_pair]
        exact kk
  etaStruct := by
    intro n γ₁ γ₂ ρ s c ps is maj h hps hmaj
    have e := congrArg Fin.val ((h.ctor_unique ⟨0, Nat.zero_lt_two⟩).trans (h.ctor_unique ⟨1, Nat.one_lt_two⟩).symm)
    exact absurd e (by simp)

end NaturalModel.Asm
