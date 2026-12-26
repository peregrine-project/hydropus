import NaturalModel.AsmElim
import NaturalModel.AsmCtorLB
import MetaleanExt.Compat.OldSet.SetSemantics.Inductive.Recursion
import MetaleanExt.Compat.OldSet.SetSemantics.Inductive.Universe

open Metalean.OldSet

/-!
# Finitary inductive blocks in the assembly model: the semantic core

The carrier of an inductive block is Metalean's W-set `indSet` of constructor codes, taken over the
*carriers* of the assembly denotations (the domains of the ordinary fields are `fst` of the
assembly codes of the field types). Recursive fields have arity `0` (the erasure fragment of
#erase, `recShapeInFragment`): a recursive field is a single element of the block at a key.

* `FCode`: the constructor codes with recursive fields of arity `0`; `FCode.toCode` is the
  Metalean `CtorCode` with an empty telescope for every recursive field.
* `IRel`: the realizer relation of the W-set, an inductive predicate: an entry
  `entryValue (tagOf s c) vargs` is realised by `ctorV s c (ws ++ ws')` when `ws` realise the
  ordinary fields (relation `FR`) and `ws'` realise the recursive fields (`IRel`).
* `irel_mem`: realised values lie in the fibre of the W-set.
* `ifix_realises_fold`: a λ□ fixpoint whose one-step unfolding computes the fold at a realised
  constructor value, given realizers at the recursive fields, computes the fold at every realised
  value (the analogue of `afix_realises_fold` for `IRel`).
* `applyMinor_arity0`: Metalean's step of the recursor at a constructor with recursive fields of
  arity `0`, at a level `≠ 0`: the minor applied to the ordinary fields, the recursive fields and
  the values of the recursion at the recursive fields.
-/

namespace NaturalModel.Asm.IndW

open ZFSet NaturalModel.SetModel EraseProof Metalean
open NaturalModel.SetModel.Real (RParams Ev Final fix_app fix_app_inv)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Constructor codes whose recursive fields have arity `0`. -/
structure FCode (n : Nat) : Type (u + 1) where
  nfields : Nat
  nrecFields : Nat
  ordinary : SemTele.{u} n (n + nfields)
  recIndex : Fin nrecFields → Dom.{u} (n + nfields)
  target : Dom.{u} (n + nfields)

namespace FCode

variable {n : Nat}

/-- The Metalean code: every recursive field has the empty telescope. -/
noncomputable def toCode (code : FCode.{u} n) : CtorCode.{u} n where
  nfields := code.nfields
  nrecFields := code.nrecFields
  ordinary := code.ordinary
  recursive f := ⟨0, .nil, code.recIndex f⟩
  target := code.target

@[simp] theorem toCode_nfields (code : FCode.{u} n) : code.toCode.nfields = code.nfields := rfl
@[simp] theorem toCode_nrecFields (code : FCode.{u} n) :
    code.toCode.nrecFields = code.nrecFields := rfl
@[simp] theorem toCode_ordinary (code : FCode.{u} n) : code.toCode.ordinary = code.ordinary := rfl

/-- A recursive field of arity `0` is an element of the fibre of the block at its index. -/
theorem recFieldSet_nil (index : Dom.{u} n) (block : ZFSet.{u}) (γ : Slots.{u} n) :
    recFieldSet (Tele.nil : SemTele n n) index block γ = fibreOp block (index γ) := rfl

/-- Membership in the argument set of a code with recursive fields of arity `0`. -/
theorem mem_argSet (code : FCode.{u} n) {block vargs : ZFSet.{u}} {γ : Slots.{u} n} :
    vargs ∈ code.toCode.argSet block γ ↔
      Reachable (· = γ) code.ordinary (code.ordinary.values γ vargs) ∧
      (∀ f, tupleValues code.nrecFields (code.ordinary.tail vargs) f ∈
        fibreOp block (code.recIndex f (code.ordinary.values γ vargs))) ∧
      tuple (tupleValues code.nrecFields (code.ordinary.tail vargs)) = code.ordinary.tail vargs ∧
      code.ordinary.pack (code.ordinary.values γ vargs) (code.ordinary.tail vargs) = vargs := by
  unfold CtorCode.argSet
  rw [SemTele.mem_sigma, mem_tupleSet]
  simp only [toCode, recFieldSet_nil]
  tauto

end FCode

variable {n m : Nat} {nctors : Fin m → Nat}

/-- The Metalean codes of a family of `FCode`s. -/
noncomputable def codesOf (codes : (s : Fin m) → Fin (nctors s) → FCode.{u} n) :
    (s : Fin m) → Fin (nctors s) → CtorCode.{u} n :=
  fun s c => (codes s c).toCode

section Rel

variable (codes : (s : Fin m) → Fin (nctors s) → FCode.{u} n)
  (FR : (s : Fin m) → (c : Fin (nctors s)) → Slots.{u} (n + (codes s c).nfields) →
    Fin (codes s c).nfields → LBTerm → Prop)
  (ctorV : (s : Fin m) → Fin (nctors s) → List LBTerm → LBTerm)
  (γ : Slots.{u} n) (block : ZFSet.{u})

/-- **The realizer relation of the W-set.** An entry value is realised by the encoding of its
constructor applied to realizers of the ordinary fields and of the recursive fields. -/
inductive IRel : ZFSet.{u} → LBTerm → Prop
  | mk (s : Fin m) (c : Fin (nctors s)) (vargs : ZFSet.{u})
      (hargs : vargs ∈ (codes s c).toCode.argSet block γ)
      (ws : Fin (codes s c).nfields → LBTerm) (ws' : Fin (codes s c).nrecFields → LBTerm)
      (hws : ∀ f, FR s c ((codes s c).ordinary.values γ vargs) f (ws f))
      (hws' : ∀ f, IRel (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f)
        (ws' f)) :
      IRel (entryValue (tagOf s c) vargs) (ctorV s c (List.ofFn ws ++ List.ofFn ws'))

/-- A realised value is an entry value of the block at the target key of its constructor. -/
theorem irel_mem {z : ZFSet.{u}} {v : LBTerm} (h : IRel codes FR ctorV γ block z v) :
    ∃ s c, ∃ vargs ∈ (codes s c).toCode.argSet block γ,
      z = entryValue (tagOf s c) vargs ∧
      pair ((codes s c).toCode.targetIndex γ vargs) z ∈
        indOp (codesOf codes) γ block := by
  cases h with
  | mk s c vargs hargs ws ws' _ _ =>
    exact ⟨s, c, vargs, hargs, rfl, mem_indOp.mpr ⟨s, c, vargs, hargs, by rw [entry_eq]; rfl⟩⟩

end Rel

section Fix

variable (ρ : RParams)
  (codes : (s : Fin m) → Fin (nctors s) → FCode.{u} n)
  (FR : (s : Fin m) → (c : Fin (nctors s)) → Slots.{u} (n + (codes s c).nfields) →
    Fin (codes s c).nfields → LBTerm → Prop)
  (ctorV : (s : Fin m) → Fin (nctors s) → List LBTerm → LBTerm)
  (γ : Slots.{u} n) (block : ZFSet.{u})

/-- **Recursion on realised values.** -/
theorem irel_rec (t : LBTerm → LBTerm) (F : ZFSet.{u} → LBTerm → Prop)
    (step : ∀ (s : Fin m) (c : Fin (nctors s)) (vargs : ZFSet.{u}),
      vargs ∈ (codes s c).toCode.argSet block γ →
      ∀ (ws : Fin (codes s c).nfields → LBTerm) (ws' : Fin (codes s c).nrecFields → LBTerm),
      (∀ f, FR s c ((codes s c).ordinary.values γ vargs) f (ws f)) →
      (∀ f, IRel codes FR ctorV γ block
        (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f) (ws' f)) →
      (∀ f, (∃ r, Ev ρ (t (ws' f)) r) ∧ ∀ r, Ev ρ (t (ws' f)) r →
        F (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f) r) →
      (∃ r, Ev ρ (t (ctorV s c (List.ofFn ws ++ List.ofFn ws'))) r) ∧
        ∀ r, Ev ρ (t (ctorV s c (List.ofFn ws ++ List.ofFn ws'))) r →
          F (entryValue (tagOf s c) vargs) r) :
    ∀ z v, IRel codes FR ctorV γ block z v → (∃ r, Ev ρ (t v) r) ∧ ∀ r, Ev ρ (t v) r → F z r := by
  intro z v h
  induction h with
  | mk s c vargs hargs ws ws' hws hws' ih => exact step s c vargs hargs ws ws' hws hws' ih

/-- The obligation of the case body `fn` of the fixpoint: at a realised constructor value, given
that the fixpoint `rec` computes the fold at the recursive fields, `fn` computes the fold. -/
def IMinor (rec fn : LBTerm) (F : ZFSet.{u} → LBTerm → Prop) : Prop :=
  ∀ (s : Fin m) (c : Fin (nctors s)) (vargs : ZFSet.{u}),
    vargs ∈ (codes s c).toCode.argSet block γ →
    ∀ (ws : Fin (codes s c).nfields → LBTerm) (ws' : Fin (codes s c).nrecFields → LBTerm),
    (∀ f, FR s c ((codes s c).ordinary.values γ vargs) f (ws f)) →
    (∀ f, IRel codes FR ctorV γ block
      (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f) (ws' f)) →
    (∀ f, (∃ r, Ev ρ (.app rec (ws' f)) r) ∧ ∀ r, Ev ρ (.app rec (ws' f)) r →
      F (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f) r) →
    (∃ av, Ev ρ (ctorV s c (List.ofFn ws ++ List.ofFn ws')) av) ∧
    ∀ av, Ev ρ (ctorV s c (List.ofFn ws ++ List.ofFn ws')) av →
      (∃ r, Ev ρ (.app fn av) r) ∧ ∀ r, Ev ρ (.app fn av) r → F (entryValue (tagOf s c) vargs) r

/-- **The erased fixpoint realises the fold** on the W-set. -/
theorem ifix_realises_fold {mfix : List (@FixDef LBTerm)} {idx : Nat} {fn : LBTerm}
    (hg : ρ.fl.with_guarded_fix = true) (hu : cunfoldFix mfix idx = some (0, fn))
    (F : ZFSet.{u} → LBTerm → Prop)
    (hmin : IMinor ρ codes FR ctorV γ block (.fix mfix idx) fn F) :
    ∀ z v, IRel codes FR ctorV γ block z v →
      (∃ r, Ev ρ (.app (.fix mfix idx) v) r) ∧ ∀ r, Ev ρ (.app (.fix mfix idx) v) r → F z r := by
  refine irel_rec ρ codes FR ctorV γ block (fun v => .app (.fix mfix idx) v) F ?_
  intro s c vargs hargs ws ws' hws hws' ih
  obtain ⟨⟨av, hav⟩, hall⟩ := hmin s c vargs hargs ws ws' hws hws' ih
  obtain ⟨⟨r, hr⟩, _⟩ := hall av hav
  refine ⟨⟨r, fix_app ρ hg hu hav hr⟩, fun r' h' => ?_⟩
  obtain ⟨av', hav', hr'⟩ := fix_app_inv ρ hg hu h'
  exact (hall av' hav').2 r' hr'

end Fix

section Codes

variable (codes : (s : Fin m) → Fin (nctors s) → FCode.{u} n)
  (FR : (s : Fin m) → (c : Fin (nctors s)) → Slots.{u} (n + (codes s c).nfields) →
    Fin (codes s c).nfields → LBTerm → Prop)
  (ctorV : (s : Fin m) → Fin (nctors s) → List LBTerm → LBTerm)
  (bound : ZFSet.{u}) (lv : Nat) (γ : Slots.{u} n)

/-- The W-set of the block at the parameters `γ`. -/
noncomputable def block : ZFSet.{u} := indSet (codesOf codes) bound γ

/-- **The assembly code of a sort of the block** at the key `key` (a level `≠ 0`): carrier the
fibre of the W-set, relation `IRel`. -/
noncomputable def indCode (key : ZFSet.{u}) : ZFSet.{u} :=
  mkCode (fibreOp (block codes bound γ) key) (IRel codes FR ctorV γ (block codes bound γ))

theorem relZ_indCode {key z : ZFSet.{u}} {v : LBTerm} :
    RelZ (indCode codes FR ctorV bound γ key) z v ↔
      z ∈ fibreOp (block codes bound γ) key ∧ IRel codes FR ctorV γ (block codes bound γ) z v :=
  relZ_mkCode

@[simp] theorem fst_indCode (key : ZFSet.{u}) :
    fst (indCode codes FR ctorV bound γ key) = fibreOp (block codes bound γ) key := fst_mkCode _ _

/-- The argument tuple of a constructor applied to field values. -/
noncomputable def ctorArgs (s : Fin m) (c : Fin (nctors s)) (vfds : Slots.{u} (codes s c).nfields)
    (vrec : Slots.{u} (codes s c).nrecFields) : ZFSet.{u} :=
  (codes s c).toCode.pack (block codes bound γ) lv γ vfds vrec

/-- The value of a constructor applied to field values (a level `≠ 0`). -/
noncomputable def ctorVal (s : Fin m) (c : Fin (nctors s)) (vfds : Slots.{u} (codes s c).nfields)
    (vrec : Slots.{u} (codes s c).nrecFields) : ZFSet.{u} :=
  entryValue (tagOf s c) (ctorArgs codes bound lv γ s c vfds vrec)

variable {codes bound lv γ}

theorem typedRecFieldSet_nil {a : Nat} {index : Dom.{u} a} {blk : ZFSet.{u}} (hlv : lv ≠ 0) (δ : Slots.{u} a) :
    typedRecFieldSet (Tele.nil : SemTele a a) index blk lv δ = fibreOp blk (index δ) := by
  show propSet lv (fibreOp blk (index δ)) = _
  simp [propSet, hlv]

theorem recoverRecField_nil {a : Nat} {index : Dom.{u} a} {blk : ZFSet.{u}} (hlv : lv ≠ 0) (δ : Slots.{u} a)
    (x : ZFSet.{u}) : recoverRecField (Tele.nil : SemTele a a) index blk lv δ x = x := by
  show propGet lv (fibreOp blk (index δ)) x = x
  exact propGet_of_ne_zero hlv _ _

/-- The constructor arguments lie in the argument set, with the expected field values. -/
theorem ctorArgs_mem (hlv : lv ≠ 0) (s : Fin m) (c : Fin (nctors s))
    {vfds : Slots.{u} (codes s c).nfields} {vrec : Slots.{u} (codes s c).nrecFields}
    (hfds : Reachable (· = γ) (codes s c).ordinary (Fin.append γ vfds))
    (hrec : ∀ f, vrec f ∈ fibreOp (block codes bound γ) ((codes s c).recIndex f (Fin.append γ vfds))) :
    ctorArgs codes bound lv γ s c vfds vrec ∈ (codes s c).toCode.argSet (block codes bound γ) γ ∧
      (codes s c).ordinary.values γ (ctorArgs codes bound lv γ s c vfds vrec) = Fin.append γ vfds ∧
      tupleValues (codes s c).nrecFields
        ((codes s c).ordinary.tail (ctorArgs codes bound lv γ s c vfds vrec)) = vrec := by
  refine ⟨(codes s c).toCode.pack_mem hfds fun f => ?_, (codes s c).toCode.values_pack _ _ _ _ _, ?_⟩
  · show vrec f ∈ propSet lv (fibreOp (block codes bound γ) ((codes s c).recIndex f (Fin.append γ vfds)))
    rw [propSet, if_neg hlv]
    exact hrec f
  · unfold ctorArgs CtorCode.pack
    erw [SemTele.tail_pack, tupleValues_tuple]
    funext f
    exact propGet_of_ne_zero hlv _ _

/-- **The value relation of a constructor**: the constructor value lies in the sort at the target
key of the constructor, realised by the encoding of the constructor applied to realizers of the
fields. -/
theorem relZ_ctorVal (hlv : lv ≠ 0)
    (hmaps : Set.MapsTo (indOp (codesOf codes) γ) (Set.Iic bound) (Set.Iic bound))
    (s : Fin m) (c : Fin (nctors s))
    {vfds : Slots.{u} (codes s c).nfields} {vrec : Slots.{u} (codes s c).nrecFields}
    (hfds : Reachable (· = γ) (codes s c).ordinary (Fin.append γ vfds))
    (ws : Fin (codes s c).nfields → LBTerm) (ws' : Fin (codes s c).nrecFields → LBTerm)
    (hws : ∀ f, FR s c (Fin.append γ vfds) f (ws f))
    (hws' : ∀ f, RelZ (indCode codes FR ctorV bound γ ((codes s c).recIndex f (Fin.append γ vfds)))
      (vrec f) (ws' f)) :
    RelZ (indCode codes FR ctorV bound γ ((codes s c).target (Fin.append γ vfds)))
      (ctorVal codes bound lv γ s c vfds vrec) (ctorV s c (List.ofFn ws ++ List.ofFn ws')) := by
  have hrec : ∀ f, vrec f ∈ fibreOp (block codes bound γ)
      ((codes s c).recIndex f (Fin.append γ vfds)) := fun f => ((relZ_indCode _ _ _ _ _).mp (hws' f)).1
  obtain ⟨hargs, hvals, htup⟩ := ctorArgs_mem hlv s c hfds hrec
  refine (relZ_indCode _ _ _ _ _).mpr ⟨?_, ?_⟩
  · have h := entry_mem_indSet hmaps (codes := codesOf codes) (s := s) (c := c) hargs
    have e : (codesOf codes s c).targetIndex γ (ctorArgs codes bound lv γ s c vfds vrec) =
        (codes s c).target (Fin.append γ vfds) := by
      show (codes s c).target ((codes s c).ordinary.values γ _) = _
      rw [hvals]
    rw [e] at h
    exact entryValue_mem_fibre h
  · refine IRel.mk s c _ hargs ws ws' (fun f => ?_) (fun f => ?_)
    · rw [hvals]; exact hws f
    · rw [htup]; exact ((relZ_indCode _ _ _ _ _).mp (hws' f)).2

end Codes

section Rec

variable (codes : (s : Fin m) → Fin (nctors s) → FCode.{u} n)
  (bound motive : ZFSet.{u}) (lv : Nat) (minors : (s : Fin m) → Fin (nctors s) → ZFSet.{u})
  (γ : Slots.{u} n)

/-- The recursor at the level of values: Metalean's recursion graph on the W-set, applied to an
entry `pair key value`. -/
noncomputable def recVal (z : ZFSet.{u}) : ZFSet.{u} :=
  app (recGraph (codesOf codes) bound motive lv minors γ) z

variable {codes bound motive lv minors γ}

/-- **The step of the recursor at arity `0`**: the minor premise applied to the ordinary fields,
the recursive fields, and the graph at the recursive fields. -/
theorem applyMinor_arity0 (hlv : lv ≠ 0) (graph : ZFSet.{u}) (s : Fin m) (c : Fin (nctors s))
    (minor vargs : ZFSet.{u}) :
    (codes s c).toCode.applyMinor lv graph γ minor vargs =
      Aczel.apps (Aczel.apps (SemTele.app (codes s c).ordinary
          ((codes s c).ordinary.values γ vargs) minor)
        (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs)))
        (fun f => app graph (pair ((codes s c).recIndex f ((codes s c).ordinary.values γ vargs))
          (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f))) := by
  show Aczel.apps (Aczel.apps _ fun f => propVal lv _) _ = _
  simp only [propVal_of_ne_zero hlv]
  rfl

/-- **ι at the level of values** for recursive fields of arity `0`. -/
theorem recVal_iota (hlv : lv ≠ 0)
    (hmaps : Set.MapsTo (indOp (codesOf codes) γ) (Set.Iic bound) (Set.Iic bound))
    (hstep : StepSound (codesOf codes) (indSet (codesOf codes) bound γ) motive lv minors γ)
    {s : Fin m} {c : Fin (nctors s)} {vargs : ZFSet.{u}}
    (hargs : vargs ∈ (codes s c).toCode.argSet (block codes bound γ) γ) :
    recVal codes bound motive lv minors γ
        (pair ((codes s c).target ((codes s c).ordinary.values γ vargs))
          (entryValue (tagOf s c) vargs)) =
      Aczel.apps (Aczel.apps (SemTele.app (codes s c).ordinary
          ((codes s c).ordinary.values γ vargs) (minors s c))
        (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs)))
        (fun f => recVal codes bound motive lv minors γ
          (pair ((codes s c).recIndex f ((codes s c).ordinary.values γ vargs))
            (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f))) := by
  have h := recGraph_iota (level := lv) (motive := motive) (minors := minors) hmaps hstep
    (codes := codesOf codes) (s := s) (c := c) hargs
  rw [entry_eq] at h
  unfold recVal
  rw [← applyMinor_arity0 hlv]
  exact h

end Rec

section RecG

variable (codes : (s : Fin m) → Fin (nctors s) → FCode.{u} n)
  (minors : (s : Fin m) → Fin (nctors s) → ZFSet.{u}) (γ : Slots.{u} n) (blk : ZFSet.{u})

/-- The step of the recursor at a constructor value: the minor applied to the ordinary fields, the
recursive fields and the results `rs` at the recursive fields. -/
noncomputable def stepVal (s : Fin m) (c : Fin (nctors s)) (vargs : ZFSet.{u})
    (rs : Fin (codes s c).nrecFields → ZFSet.{u}) : ZFSet.{u} :=
  Aczel.apps (Aczel.apps (SemTele.app (codes s c).ordinary ((codes s c).ordinary.values γ vargs)
      (minors s c)) (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs))) rs

/-- **The graph of the recursor** on the values of the W-set (no typing of the minors). -/
inductive RecG : ZFSet.{u} → ZFSet.{u} → Prop
  | mk (s : Fin m) (c : Fin (nctors s)) (vargs : ZFSet.{u})
      (hargs : vargs ∈ (codes s c).toCode.argSet blk γ)
      (rs : Fin (codes s c).nrecFields → ZFSet.{u})
      (hrs : ∀ f, RecG (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f) (rs f)) :
      RecG (entryValue (tagOf s c) vargs) (stepVal codes minors γ s c vargs rs)

theorem entryValue_inj {s₁ s₂ : Fin m} {c₁ : Fin (nctors s₁)} {c₂ : Fin (nctors s₂)}
    {a₁ a₂ : ZFSet.{u}} (h : entryValue (tagOf s₁ c₁) a₁ = entryValue (tagOf s₂ c₂) a₂) :
    (⟨s₁, c₁⟩ : (s : Fin m) × Fin (nctors s)) = ⟨s₂, c₂⟩ ∧ a₁ = a₂ := by
  obtain ⟨h1, h2⟩ := pair_inj.mp h
  exact ⟨tagOf_injective (numeral_injective h1), h2⟩

variable {codes minors γ blk}

theorem recG_inv {z r : ZFSet.{u}} (h : RecG codes minors γ blk z r) :
    ∃ (s : Fin m) (c : Fin (nctors s)) (vargs : ZFSet.{u}) (rs : Fin (codes s c).nrecFields → ZFSet.{u}),
      (∀ f, RecG codes minors γ blk
        (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f) (rs f)) ∧
      z = entryValue (tagOf s c) vargs ∧ r = stepVal codes minors γ s c vargs rs := by
  cases h with
  | mk s c vargs _ rs hrs => exact ⟨s, c, vargs, rs, hrs, rfl, rfl⟩

/-- The graph is functional. -/
theorem recG_unique {z r₁ r₂ : ZFSet.{u}} (h₁ : RecG codes minors γ blk z r₁)
    (h₂ : RecG codes minors γ blk z r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | mk s c vargs hargs rs hrs ih =>
    obtain ⟨s', c', vargs', rs', hrs', hz, rfl⟩ := recG_inv h₂
    obtain ⟨hsc, rfl⟩ := entryValue_inj hz
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj hsc
    cases eq_of_heq hc
    have : rs = rs' := funext fun f => ih f (hrs' f)
    rw [this]

end RecG

section RecF

variable (codes : (s : Fin m) → Fin (nctors s) → FCode.{u} n)
  (minors : (s : Fin m) → Fin (nctors s) → ZFSet.{u}) (bound : ZFSet.{u}) (γ : Slots.{u} n)

/-- **The recursor at the level of values**: the value of the graph. -/
noncomputable def recF (z : ZFSet.{u}) : ZFSet.{u} :=
  Classical.epsilon fun r => RecG codes minors γ (block codes bound γ) z r

variable {codes minors bound γ}

/-- **The graph is total on the W-set.** -/
theorem recG_total (hmaps : Set.MapsTo (indOp (codesOf codes) γ) (Set.Iic bound) (Set.Iic bound)) :
    ∀ e ∈ block codes bound γ, ∃ r, RecG codes minors γ (block codes bound γ) (snd e) r := by
  intro e he
  let X := (block codes bound γ).sep fun e => ∃ r, RecG codes minors γ (block codes bound γ) (snd e) r
  have hsub : block codes bound γ ⊆ X := by
    refine lfp_le_of_inter hmaps (fun _ _ h => indOp_mono h) fun e' he' => ?_
    have he'' := (mem_inter.mp he').1
    obtain ⟨s, c, vargs, hargs, rfl⟩ := mem_indOp.mp he''
    have hXsub : X ⊆ block codes bound γ := fun _ h => (mem_sep.mp h).1
    have hargs' : vargs ∈ (codes s c).toCode.argSet (block codes bound γ) γ :=
      CtorCode.argSet_mono hXsub _ γ hargs
    refine mem_sep.mpr ⟨entry_mem_indSet hmaps hargs', ?_⟩
    have hf := ((codes s c).mem_argSet.mp hargs).2.1
    have hr : ∀ f, ∃ r, RecG codes minors γ (block codes bound γ)
        (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f) r := fun f => by
      have := (mem_sep.mp (mem_fibre.mp (hf f))).2
      rwa [snd_pair] at this
    choose rs hrs using hr
    refine ⟨stepVal codes minors γ s c vargs rs, ?_⟩
    rw [entry_eq, snd_pair]
    exact RecG.mk s c vargs hargs' rs hrs
  exact (mem_sep.mp (hsub he)).2

theorem recG_recF (hmaps : Set.MapsTo (indOp (codesOf codes) γ) (Set.Iic bound) (Set.Iic bound))
    {key z : ZFSet.{u}} (hz : z ∈ fibreOp (block codes bound γ) key) :
    RecG codes minors γ (block codes bound γ) z (recF codes minors bound γ z) := by
  obtain ⟨r, hr⟩ := recG_total (minors := minors) hmaps _ (mem_fibre.mp hz)
  rw [snd_pair] at hr
  exact Classical.epsilon_spec ⟨r, hr⟩

/-- **ι at the level of values**, with no hypothesis on the minors. -/
theorem recF_iota (hmaps : Set.MapsTo (indOp (codesOf codes) γ) (Set.Iic bound) (Set.Iic bound))
    {s : Fin m} {c : Fin (nctors s)} {vargs : ZFSet.{u}}
    (hargs : vargs ∈ (codes s c).toCode.argSet (block codes bound γ) γ) :
    recF codes minors bound γ (entryValue (tagOf s c) vargs) =
      stepVal codes minors γ s c vargs (fun f => recF codes minors bound γ
        (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f)) := by
  have hf := ((codes s c).mem_argSet.mp hargs).2.1
  have h := RecG.mk (minors := minors) s c vargs hargs _ fun f => recG_recF hmaps (hf f)
  have hz : entryValue (tagOf s c) vargs ∈ fibreOp (block codes bound γ)
      ((codes s c).toCode.targetIndex γ vargs) := entryValue_mem_fibre (entry_mem_indSet hmaps hargs)
  exact recG_unique (recG_recF hmaps hz) h

/-- **Induction on the W-set** through the graph of the recursor: a property of the values that
holds at a constructor value whenever it holds at its recursive fields holds everywhere. -/
theorem recG_ind (P : ZFSet.{u} → ZFSet.{u} → Prop)
    (step : ∀ (s : Fin m) (c : Fin (nctors s)) (vargs : ZFSet.{u}),
      vargs ∈ (codes s c).toCode.argSet (block codes bound γ) γ →
      ∀ rs : Fin (codes s c).nrecFields → ZFSet.{u},
      (∀ f, P (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f) (rs f)) →
      P (entryValue (tagOf s c) vargs) (stepVal codes minors γ s c vargs rs)) :
    ∀ z r, RecG codes minors γ (block codes bound γ) z r → P z r := by
  intro z r h
  induction h with
  | mk s c vargs hargs rs _ ih => exact step s c vargs hargs rs ih

end RecF

section CtorOfArgs

variable {codes : (s : Fin m) → Fin (nctors s) → FCode.{u} n} {bound : ZFSet.{u}} {lv : Nat}
  {γ : Slots.{u} n}

/-- An entry value of the W-set is the constructor value of its fields. -/
theorem ctorVal_of_args (hlv : lv ≠ 0) {s : Fin m} {c : Fin (nctors s)} {vargs : ZFSet.{u}}
    (hargs : vargs ∈ (codes s c).toCode.argSet (block codes bound γ) γ) :
    ctorVal codes bound lv γ s c (fun f => (codes s c).ordinary.values γ vargs (Fin.natAdd n f))
      (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs)) =
      entryValue (tagOf s c) vargs := by
  obtain ⟨_, _, htup, hpack⟩ := (codes s c).mem_argSet.mp hargs
  unfold ctorVal ctorArgs CtorCode.pack
  congr 1
  have hrec : (fun f => recoverRecField ((codes s c).toCode.recursive f).tele
      ((codes s c).toCode.recursive f).index (block codes bound γ) lv
      (Fin.append γ fun f => (codes s c).ordinary.values γ vargs (Fin.natAdd n f))
      (tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) f)) =
      tupleValues (codes s c).nrecFields ((codes s c).ordinary.tail vargs) :=
    funext fun f => propGet_of_ne_zero hlv _ _
  erw [hrec, htup, ← SemTele.values_eq_append]
  exact hpack

end CtorOfArgs

end NaturalModel.Asm.IndW
