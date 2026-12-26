import EraseProof.Core.Route6.Card4G
import EraseProof.Core.Route6.Card3R

/-!
# A constructor without recursive fields, read from the Lean declarations

For the inhabitant of a field whose type is an inductive type all of whose constructors have
fields (the `indF` case of `LeanFieldInh`), the constructor chosen must have no recursive field in
Metalean's block, and the block no indices. `CtorNoRecL` is the Lean-side condition: the
inductive is alone in its block, has no indices, and the minor premise of the constructor at
position `k` in the shape that `recShape` reads from the inductive's recursor has no induction
hypothesis. `ctorNoRec_of_lean`: under it, at the bindings of the inductive and of its
constructor, the block has no indices, the constructor has no recursive field, and its Lean type
has its parameters and fields as leading binders (`CasesWhred.ProgEnv.block`,
the recursor's induction hypotheses as determined by the block, `IndBlock.ctorType`). Counterpart: none in MetaRocq.
-/

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- The number of fields of the constructor named `c` in `P` (`0` when `c` is not a constructor
of `P`). -/
def ctorNumFields (P : List ConstantInfo) (c : Name) : Nat :=
  match findDecl P c with
  | some (.ctorInfo cv) => cv.numFields
  | _ => 0

/-- **The Lean-side condition for a constructor without recursive fields**: the inductive `iv` is
alone in its block and has no indices, its constructors are in `P`, and the minor premise of its
constructor at position `k` in the shape of its recursor has no induction hypothesis. -/
def CtorNoRecL (P : List ConstantInfo) (iv : InductiveVal) (k : Nat) : Prop :=
  iv.all = [iv.name] ∧ iv.numIndices = 0 ∧
    (∀ c ∈ iv.ctors, ∃ cv, findDecl P c = some (.ctorInfo cv)) ∧
    ∃ (rv : RecursorVal) (motives : List (List Name)) (minors : List RecMinor) (mi : RecMinor),
      findDecl P (mkRecName iv.name) = some (.recInfo rv) ∧
      recShape rv.numParams rv.numMotives rv.type (iv.ctors.map (ctorNumFields P)) =
        some (motives, minors) ∧
      minors[k]? = some mi ∧ mi.ihs = []

/-- A `List.ofFn` over a one-element index type, flattened, is its only entry. -/
theorem ofFn_flatten_one {α : Type} {n : Nat} (f : Fin n → List α) (s : Fin n) (h : n = 1) :
    (List.ofFn f).flatten = f s := by
  subst h
  have hs : s = 0 := Subsingleton.elim _ _
  subst hs
  simp [List.ofFn_succ]

/-- **`CtorNoRecL` at the bindings**: the block has no indices, the constructor at position `k`
has no recursive field, and its Lean type has `numParams + numFields` leading binders. -/
theorem ctorNoRec_of_lean (henv : ProgEnv P ζ E B) {I : Name} {iv : InductiveVal}
    (hI : findDecl P I = some (.inductInfo iv)) {k : Nat} (hL : CtorNoRecL P iv k) {cn : Name}
    (hcn : iv.ctors[k]? = some cn) {cv : ConstructorVal}
    (hcv : findDecl P cn = some (.ctorInfo cv))
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {order : List Nat} (hB : B I = some (.ind η s)) (hBc : B cn = some (.ctor η s c order))
    (hcidx : cv.cidx = c.val) :
    (∀ s₁, ι.nindices s₁ = 0) ∧ (ι.ctors s c).nrecFields = 0 ∧
      ∃ body, peelForalls (cv.numParams + cv.numFields) cv.type = some body := by
  obtain ⟨lps, Is, Cs, Rs, orders, hb⟩ := CasesWhred.ProgEnv.block henv η
  obtain ⟨⟨ζ₀, E₀, B₀, η₀, hIB⟩, -, hfd, hrec, hindB, -⟩ := hb
  have hn : I = (Is s).name := hindB _ _ hB
  have hmemI : ConstantInfo.inductInfo (Is s) ∈ IndBlock.decls Is Cs Rs := by
    simp [IndBlock.decls, List.mem_ofFn]
  have hivs : iv = Is s := by
    have h1 := hfd _ hmemI
    have h2 : (ConstantInfo.inductInfo (Is s)).name = I := hn.symm
    rw [h2, hI] at h1
    injection h1 with h1
    injection h1
  subst hivs
  obtain ⟨hall, hni, -, rv, motives, minors, mi, hrv, hsh, hmi, hihs⟩ := hL
  have hns : ι.nsorts = 1 := by
    have h1 := congrArg List.length (hIB.ind s).2.2.1
    rw [hall, List.length_ofFn] at h1
    simpa using h1.symm
  have hone : ∀ t : Fin ι.nsorts, t = s := fun t =>
    Fin.ext (by have := t.isLt; have := s.isLt; omega)
  -- the constructor at position `k` is `Cs s c`
  have hmemC : ∀ c', ConstantInfo.ctorInfo (Cs s c') ∈ IndBlock.decls Is Cs Rs := fun c' => by
    simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
    exact .inl (.inr ⟨_, ⟨s, rfl⟩, List.mem_ofFn.mpr ⟨c', rfl⟩⟩)
  have hfC : ∀ c', findDecl P (Cs s c').name = some (.ctorInfo (Cs s c')) := fun c' =>
    hfd _ (hmemC c')
  have hctors := (hIB.ind s).2.2.2.2.2.1
  have hkc : ∃ c' : Fin (ι.nctors s), c'.val = k ∧ cn = (Cs s c').name := by
    rw [hctors, List.getElem?_ofFn] at hcn
    split at hcn
    · rename_i hk
      exact ⟨⟨k, hk⟩, rfl, by simpa using hcn.symm⟩
    · cases hcn
  obtain ⟨c', hc'k, hcn'⟩ := hkc
  have hcvC : cv = Cs s c' := by
    have h1 := hfC c'
    rw [← hcn', hcv] at h1
    injection h1 with h1
    injection h1
  subst hcvC
  have hcc : c' = c := Fin.ext (by rw [← hcidx, (hIB.ctor s c').2.2.2.1])
  subst hcc
  refine ⟨fun s₁ => by rw [hone s₁, ← (hIB.ind s).2.2.2.2.1]; exact hni, ?_, ?_⟩
  · -- the recursor of the block
    have hmemR : ConstantInfo.recInfo (Rs s) ∈ IndBlock.decls Is Cs Rs := by
      simp [IndBlock.decls, List.mem_ofFn]
    have hrvR : rv = Rs s := by
      have h1 := hfd _ hmemR
      have h2 : (ConstantInfo.recInfo (Rs s)).name = mkRecName (Is s).name := (hIB.recr s).1
      rw [h2, hrv] at h1
      injection h1 with h1
      injection h1
    subst hrvR
    obtain ⟨motives', mins, hsh', hcl⟩ := recIHs_lean_of_indBlock hIB s
    have hlist : (List.ofFn fun t => List.ofFn (Cs t)).flatten.map (·.numFields) =
        (Is s).ctors.map (ctorNumFields P) := by
      rw [ofFn_flatten_one (fun t => List.ofFn (Cs t)) s hns, hctors, List.map_ofFn,
        List.map_ofFn]
      refine congrArg List.ofFn (funext fun c' => ?_)
      simp only [Function.comp_apply, ctorNumFields, hfC c']
    rw [hlist, hsh] at hsh'
    injection hsh' with hsh'
    injection hsh' with _ hmins
    subst hmins
    have h1 := hcl s c'
    have hoff : ((List.ofFn fun t => ι.nctors t).take s.val).sum = 0 := by
      have : s.val = 0 := by have := s.isLt; omega
      rw [this]; rfl
    rw [hoff, Nat.zero_add, hc'k, hmi, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      hihs] at h1
    have h2 := congrArg List.length h1.2
    simpa using h2.symm
  · obtain ⟨body, idx, hpeel, -, -⟩ := hIB.ctorType s c'
    exact ⟨body, by rw [(hIB.ctor s c').2.2.2.2.1]; exact hpeel⟩

end Middle.Feat.BrecOn
