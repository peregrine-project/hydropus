import LeanToLambdaBox.Basic
import Mathlib.Data.W.Basic
import Mathlib.SetTheory.Cardinal.Regular

/-!
# λ□ terms are countable

`encT : LBTerm → W` is an injective encoding into the W-type `W` of finitely branching trees with
nodes labelled by `ℕ × ℕ` (a tag and the number of children), which is `Encodable` (Mathlib's
`WType` instance). Hence `LBTerm` is countable (`countable_LBTerm`), and its cardinality is below
every inaccessible (`lift_mk_LBTerm_lt`): this discharges the size hypothesis `hΛ` of the
assembly tower.
-/

namespace NaturalModel.Struct3.LBCount

open Lean

universe u

/-- The arities of the encoding trees. -/
abbrev Ar : ℕ × ℕ → Type := fun p => Fin p.2

/-- Finitely branching trees with `ℕ × ℕ` labels. -/
abbrev W : Type := WType Ar

/-- A node with a tag and a list of children. -/
def node (t : ℕ) (cs : List W) : W := WType.mk (t, cs.length) fun i => cs.get i

theorem node_inj {t t' : ℕ} {cs cs' : List W} (h : node t cs = node t' cs') :
    t = t' ∧ cs = cs' := by
  unfold node at h
  obtain ⟨h1, h2⟩ := WType.mk.inj h
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, hl⟩ := h1
  refine ⟨rfl, List.ext_get hl fun n h₁ h₂ => ?_⟩
  have key : ∀ (m : ℕ) (e : cs.length = m) (f : Fin m → W),
      HEq (fun i : Fin cs.length => cs.get i) f → ∀ (k : ℕ) (hk : k < m),
        f ⟨k, hk⟩ = cs.get ⟨k, e ▸ hk⟩ := by
    intro m e f hf
    subst e
    intro k hk
    rw [← eq_of_heq hf]
  exact (key _ hl _ h2 n h₂).symm

theorem node_eq {t t' : ℕ} {cs cs' : List W} : node t cs = node t' cs' ↔ t = t' ∧ cs = cs' :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- Natural numbers. -/
def encN (n : ℕ) : W := node n []

theorem encN_inj {n m : ℕ} (h : encN n = encN m) : n = m := (node_inj h).1

/-- Strings. -/
def encS (s : String) : W := node 0 (s.toList.map fun c => encN c.toNat)

theorem encS_inj {s s' : String} (h : encS s = encS s') : s = s' := by
  have h1 := (node_inj h).2
  have h2 : s.toList = s'.toList := by
    refine List.map_injective_iff.2 (fun c d hcd => ?_) h1
    exact Char.ext (UInt32.toNat_inj.1 (encN_inj hcd))
  exact String.toList_injective h2

/-- Names. -/
def encName : Name → W
  | .anonymous => node 0 []
  | .str p s => node 1 [encName p, encS s]
  | .num p n => node 2 [encName p, encN n]

theorem encName_inj : ∀ {a b : Name}, encName a = encName b → a = b
  | .anonymous, .anonymous, _ => rfl
  | .str p s, .str p' s', h => by
    simp only [encName, node_eq, List.cons.injEq, and_true, true_and] at h
    rw [encName_inj h.1, encS_inj h.2]
  | .num p n, .num p' n', h => by
    simp only [encName, node_eq, List.cons.injEq, and_true, true_and] at h
    rw [encName_inj h.1, encN_inj h.2]
  | .anonymous, .str .., h | .anonymous, .num .., h | .str .., .anonymous, h
  | .str .., .num .., h | .num .., .anonymous, h | .num .., .str .., h => by
    simp [encName, node_eq] at h

theorem map_inj {α : Type} {f : α → W} (hf : ∀ {a b}, f a = f b → a = b) {l l' : List α}
    (h : l.map f = l'.map f) : l = l' :=
  List.map_injective_iff.2 (fun _ _ e => hf e) h

/-- Module paths. -/
def encMP : ModPath → W
  | .MPfile dp => node 0 [node 0 (dp.map encS)]
  | .MPdot mp id => node 1 [encMP mp, encS id]

theorem encMP_inj : ∀ {a b : ModPath}, encMP a = encMP b → a = b
  | .MPfile dp, .MPfile dp', h => by
    simp only [encMP, node_eq, List.cons.injEq, and_true, true_and] at h
    rw [map_inj encS_inj h]
  | .MPdot mp id, .MPdot mp' id', h => by
    simp only [encMP, node_eq, List.cons.injEq, and_true, true_and] at h
    rw [encMP_inj h.1, encS_inj h.2]
  | .MPfile .., .MPdot .., h | .MPdot .., .MPfile .., h => by simp [encMP, node_eq] at h

def encKN (k : Kername) : W := node 0 [encMP k.mp, encS k.id]

theorem encKN_inj {a b : Kername} (h : encKN a = encKN b) : a = b := by
  obtain ⟨mp, id⟩ := a
  obtain ⟨mp', id'⟩ := b
  simp only [encKN, node_eq, List.cons.injEq, and_true, true_and] at h
  rw [encMP_inj h.1, encS_inj h.2]

def encBN : BinderName → W
  | .named s => node 0 [encS s]
  | .anon => node 1 []

theorem encBN_inj : ∀ {a b : BinderName}, encBN a = encBN b → a = b
  | .named s, .named s', h => by
    simp only [encBN, node_eq, List.cons.injEq, and_true, true_and] at h
    rw [encS_inj h]
  | .anon, .anon, _ => rfl
  | .named _, .anon, h | .anon, .named _, h => by simp [encBN, node_eq] at h

def encII (i : InductiveId) : W := node 0 [encKN i.mutualBlockName, encN i.idx]

theorem encII_inj {a b : InductiveId} (h : encII a = encII b) : a = b := by
  obtain ⟨k, n⟩ := a
  obtain ⟨k', n'⟩ := b
  simp only [encII, node_eq, List.cons.injEq, and_true, true_and] at h
  rw [encKN_inj h.1, encN_inj h.2]

def encPI (p : ProjectionInfo) : W := node 0 [encII p.indType, encN p.paramCount, encN p.fieldIdx]

theorem encPI_inj {a b : ProjectionInfo} (h : encPI a = encPI b) : a = b := by
  obtain ⟨i, n, m⟩ := a
  obtain ⟨i', n', m'⟩ := b
  simp only [encPI, node_eq, List.cons.injEq, and_true, true_and] at h
  rw [encII_inj h.1, encN_inj h.2.1, encN_inj h.2.2]

def encPV : PrimVal → W
  | ⟨.primInt, v⟩ => encN v.toNat

theorem encPV_inj : ∀ {a b : PrimVal}, encPV a = encPV b → a = b
  | ⟨.primInt, v⟩, ⟨.primInt, v'⟩, h => by
    have := encN_inj h
    rw [BitVec.toNat_inj.1 this]

mutual
/-- **The encoding of λ□ terms.** -/
def encT : LBTerm → W
  | .box => node 0 []
  | .bvar n => node 1 [encN n]
  | .fvar x => node 2 [encName x.name]
  | .lambda na b => node 3 [encBN na, encT b]
  | .letIn na b c => node 4 [encBN na, encT b, encT c]
  | .app a b => node 5 [encT a, encT b]
  | .const k => node 6 [encKN k]
  | .construct i n args => node 7 [encII i, encN n, node 0 (encL args)]
  | .case p d brs => node 8 [encII p.1, encN p.2, encT d, node 0 (encB brs)]
  | .proj p d => node 9 [encPI p, encT d]
  | .fix defs i => node 10 [node 0 (encD defs), encN i]
  | .prim p => node 11 [encPV p]
def encL : List LBTerm → List W
  | [] => []
  | t :: ts => encT t :: encL ts
def encB : List (List BinderName × LBTerm) → List W
  | [] => []
  | (bns, t) :: rest => node 0 [node 0 (bns.map encBN), encT t] :: encB rest
def encD : List (@FixDef LBTerm) → List W
  | [] => []
  | ⟨na, b, k⟩ :: rest => node 0 [encBN na, encT b, encN k] :: encD rest
end

mutual
theorem encT_inj : ∀ {a b : LBTerm}, encT a = encT b → a = b
  | .box, b, h => by cases b <;> simp [encT, node_eq] at h ⊢
  | .bvar n, b, h => by
    cases b <;> simp [encT, node_eq] at h ⊢
    exact encN_inj h
  | .fvar x, b, h => by
    cases b <;> simp [encT, node_eq] at h ⊢
    rename_i x'
    cases x; cases x'
    simp only [FVarId.mk.injEq]
    exact encName_inj h
  | .lambda na t, b, h => by
    cases b <;> simp [encT, node_eq] at h ⊢
    exact ⟨encBN_inj h.1, encT_inj h.2⟩
  | .letIn na t u, b, h => by
    cases b <;> simp [encT, node_eq] at h ⊢
    exact ⟨encBN_inj h.1, encT_inj h.2.1, encT_inj h.2.2⟩
  | .app t u, b, h => by
    cases b <;> simp [encT, node_eq] at h ⊢
    exact ⟨encT_inj h.1, encT_inj h.2⟩
  | .const k, b, h => by
    cases b <;> simp [encT, node_eq] at h ⊢
    exact encKN_inj h
  | .construct i n args, b, h => by
    cases b <;> simp [encT, node_eq] at h ⊢
    exact ⟨encII_inj h.1, encN_inj h.2.1, encL_inj h.2.2⟩
  | .case p d brs, b, h => by
    cases b with
    | case p' d' brs' =>
      simp only [encT, node_eq, List.cons.injEq, and_true, true_and] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hp : p = p' := Prod.ext (encII_inj h1) (encN_inj h2)
      rw [hp, encT_inj h3, encB_inj h4]
    | _ => simp [encT, node_eq] at h
  | .proj p d, b, h => by
    cases b <;> simp [encT, node_eq] at h ⊢
    exact ⟨encPI_inj h.1, encT_inj h.2⟩
  | .fix defs i, b, h => by
    cases b <;> simp [encT, node_eq] at h ⊢
    exact ⟨encD_inj h.1, encN_inj h.2⟩
  | .prim p, b, h => by
    cases b <;> simp [encT, node_eq] at h ⊢
    exact encPV_inj h
theorem encL_inj : ∀ {a b : List LBTerm}, encL a = encL b → a = b
  | [], [], _ => rfl
  | t :: ts, t' :: ts', h => by
    simp only [encL, List.cons.injEq] at h
    rw [encT_inj h.1, encL_inj h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [encL] at h
theorem encB_inj : ∀ {a b : List (List BinderName × LBTerm)}, encB a = encB b → a = b
  | [], [], _ => rfl
  | (bns, t) :: rest, (bns', t') :: rest', h => by
    simp only [encB, List.cons.injEq, node_eq, and_true, true_and] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [map_inj encBN_inj h1, encT_inj h2, encB_inj h3]
  | [], _ :: _, h | _ :: _, [], h => by simp [encB] at h
theorem encD_inj : ∀ {a b : List (@FixDef LBTerm)}, encD a = encD b → a = b
  | [], [], _ => rfl
  | ⟨na, t, k⟩ :: rest, ⟨na', t', k'⟩ :: rest', h => by
    simp only [encD, List.cons.injEq, node_eq, and_true, true_and] at h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    rw [encBN_inj h1, encT_inj h2, encN_inj h3, encD_inj h4]
  | [], _ :: _, h | _ :: _, [], h => by simp [encD] at h
end

/-- **λ□ terms are countable.** -/
theorem countable_LBTerm : Countable LBTerm :=
  Function.Injective.countable (f := encT) fun _ _ h => encT_inj h

open Cardinal in
/-- **The size hypothesis of the assembly tower holds**: λ□ terms have fewer elements than every
inaccessible. -/
theorem lift_mk_LBTerm_lt {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) : lift.{u} #LBTerm < κ := by
  have := countable_LBTerm
  refine lt_of_le_of_lt ?_ hκ.aleph0_lt
  rw [← lift_aleph0.{u, 0}]
  exact lift_le.2 (mk_le_aleph0)

end NaturalModel.Struct3.LBCount
