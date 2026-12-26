import EraseProof.Partial.EtaSatB10
import EraseProof.Source.ProofSound

/-!
# The table's constructor orders are Metalean orders

Every field order the table binds to a constructor is `MetaOrderOK` (Lean's ordinary fields in
order, then its recursive fields in order, a permutation of `range`): by induction on `ProgEnv`,
from the block's `IndBlock.ctor` (`ctorOrder_metaOK10`); such an order is the identity when the
constructor has only ordinary or only recursive fields (`metaOrder_id_of_pure10`,
`ctorOrder_id_of_pure10`).

Counterpart: none (Metalean's field orders).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

/-- **The table's constructor orders are `MetaOrderOK`.** -/
theorem ctorOrder_metaOK10 {P : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ}
    {B : Binds ζ} (henv : ProgEnv P ζ E B) :
    ∀ (c : Name) {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields := by
  induction henv with
  | nil => intro c ι η s k o h; cases h
  | «axiom» _ _ _ _ _ ih | defn _ _ _ _ _ _ _ ih | thm _ _ _ _ _ _ _ ih
  | «opaque» _ _ _ _ _ _ _ _ ih =>
    intro c ι η s k o h
    simp only [Binds.set] at h
    split at h
    · cases h
    · simp only [Binds.wk, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, hw⟩ := h
      cases b with
      | const => cases hw
      | ind => cases hw
      | ctor η' s' k' o' =>
        simp only [MBinding.wk] at hw
        cases hw
        exact ih c η' s k o hb
      | recr => cases hw
      | quot => cases hw
  | @induct _ _ _ _ ι₀ _ B' _ Is Cs Rs orders _ hnd _ _ hext hblk _ ih =>
    intro c ι η s k o h
    by_cases hc : c ∈ (IndBlock.decls Is Cs Rs).map (·.name)
    · obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hc
      rcases IndBlock.mem_decls hci with ⟨s', hs'⟩ | ⟨s', k', hs'⟩ | ⟨s', hs'⟩ <;> subst hs'
      · change B' (Rs s').name = _ at h
        rw [(hblk.recr s').2.1] at h; cases h
      · change B' (Cs s' k').name = _ at h
        rw [(hblk.ctor s' k').1] at h
        cases h
        exact (hblk.ctor s' k').2.2.2.2.2.2.2
      · change B' (Is s').name = _ at h
        rw [(hblk.ind s').1] at h; cases h
    · rw [hext c hc] at h
      simp only [Binds.wk, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, hw⟩ := h
      cases b with
      | const => cases hw
      | ind => cases hw
      | ctor η' s' k' o' =>
        simp only [MBinding.wk] at hw
        cases hw
        exact ih c η' s k o hb
      | recr => cases hw
      | quot => cases hw
  | quot _ _ hnames _ _ hext hq ih =>
    intro c ι η s k o h
    by_cases hc : c ∈ [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
    · rw [← hnames] at hc
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hc
      rw [(hq q hqm).1] at h
      cases h
    · rw [← hnames] at hc
      rw [hext c hc] at h
      simp only [Binds.wk, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, hw⟩ := h
      cases b with
      | const => cases hw
      | ind => cases hw
      | ctor η' s' k' o' =>
        simp only [MBinding.wk] at hw
        cases hw
        exact ih c η' s k o hb
      | recr => cases hw
      | quot => cases hw


/-- **The table's recursor orders are `MetaOrderOK`.** -/
theorem recrOrder_metaOK10 {P : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ}
    {B : Binds ζ} (henv : ProgEnv P ζ E B) :
    ∀ (c : Name) {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (os : List (List (List Nat))), B c = some (.recr η s os) →
      ∀ (t : Fin ι.nsorts) (k : Fin (ι.nctors t)) (o : List Nat),
        (os[t.val]?.bind (·[k.val]?)) = some o →
        MetaOrderOK o (ι.ctors t k).nfields (ι.ctors t k).nrecFields := by
  induction henv with
  | nil => intro c ι η s os h; cases h
  | «axiom» _ _ _ _ _ ih | defn _ _ _ _ _ _ _ ih | thm _ _ _ _ _ _ _ ih
  | «opaque» _ _ _ _ _ _ _ _ ih =>
    intro c ι η s os h
    simp only [Binds.set] at h
    split at h
    · cases h
    · simp only [Binds.wk, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, hw⟩ := h
      cases b with
      | const => cases hw
      | ind => cases hw
      | ctor => cases hw
      | recr η' s' os' =>
        simp only [MBinding.wk] at hw
        cases hw
        exact ih c η' s os hb
      | quot => cases hw
  | @induct _ _ _ _ ι₀ _ B' _ Is Cs Rs orders _ hnd _ _ hext hblk _ ih =>
    intro c ι η s os h
    by_cases hc : c ∈ (IndBlock.decls Is Cs Rs).map (·.name)
    · obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hc
      rcases IndBlock.mem_decls hci with ⟨s', hs'⟩ | ⟨s', k', hs'⟩ | ⟨s', hs'⟩ <;> subst hs'
      · change B' (Rs s').name = _ at h
        rw [(hblk.recr s').2.1] at h
        cases h
        intro t k o ho
        simp only [List.getElem?_ofFn, Option.bind] at ho
        simp at ho
        subst ho
        exact (hblk.ctor t k).2.2.2.2.2.2.2
      · change B' (Cs s' k').name = _ at h
        rw [(hblk.ctor s' k').1] at h; cases h
      · change B' (Is s').name = _ at h
        rw [(hblk.ind s').1] at h; cases h
    · rw [hext c hc] at h
      simp only [Binds.wk, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, hw⟩ := h
      cases b with
      | const => cases hw
      | ind => cases hw
      | ctor => cases hw
      | recr η' s' os' =>
        simp only [MBinding.wk] at hw
        cases hw
        exact ih c η' s os hb
      | quot => cases hw
  | quot _ _ hnames _ _ hext hq ih =>
    intro c ι η s os h
    by_cases hc : c ∈ [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
    · rw [← hnames] at hc
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hc
      rw [(hq q hqm).1] at h
      cases h
    · rw [← hnames] at hc
      rw [hext c hc] at h
      simp only [Binds.wk, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, hw⟩ := h
      cases b with
      | const => cases hw
      | ind => cases hw
      | ctor => cases hw
      | recr η' s' os' =>
        simp only [MBinding.wk] at hw
        cases hw
        exact ih c η' s os hb
      | quot => cases hw

/-- **A Metalean order of a constructor with only ordinary or only recursive fields is the
identity**: a sorted permutation of `range` is `range`. -/
theorem metaOrder_id_of_pure10 {o : List Nat} {nf nr : Nat} (h : MetaOrderOK o nf nr)
    (hpure : nf = 0 ∨ nr = 0) : o = List.range (nf + nr) := by
  obtain ⟨ords, recs, rfl, hlo, hlr, hpo, hpr, hperm⟩ := h
  have hsorted : ∀ l : List Nat, l.Pairwise (· < ·) → l.Perm (List.range (nf + nr)) →
      l = List.range (nf + nr) := fun l hl hp =>
    List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl a))
      hl List.pairwise_lt_range hp
  rcases hpure with h0 | h0
  · obtain rfl : ords = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hsorted _ hpr (by simpa using hperm)
  · obtain rfl : recs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [List.append_nil] at hperm ⊢
    exact hsorted _ hpo hperm

/-- **The table binds identity orders to its constructors with only ordinary or only recursive
fields.** -/
theorem ctorOrder_id_of_pure10 {P : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ}
    {B : Binds ζ} (henv : ProgEnv P ζ E B) (c : Name) {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (k : Fin (ι.nctors s)) (o : List Nat) (hb : B c = some (.ctor η s k o))
    (hpure : (ι.ctors s k).nfields = 0 ∨ (ι.ctors s k).nrecFields = 0) :
    o = List.range ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) :=
  metaOrder_id_of_pure10 (ctorOrder_metaOK10 henv c η s k o hb) hpure

end EraseProof.Partial
