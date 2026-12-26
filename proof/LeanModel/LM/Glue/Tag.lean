import LM.Tagged

/-!
# Codes that record their construction

`LM/Tagged.lean` gives every `LeanModel` a `StructModel` with the same elements whose codes record
their `Π`-construction. The relation between two models of `Rel2.lean` is defined by recursion on
codes, so a code must record more: whether it is a universe, a `Π`-type or a quotient, with its data.
`ctagged M` is `M.tagged` with the tags

* `base`: propositions and inductive types;
* `univ`: universes;
* `pi l₁ l₂ A B tA tB`: `Π`-types;
* `quot l A r tA`: quotients.

The construction is that of `LM/Tagged.lean`: the tags bounded by `k` inject into an indexed W-type
with small shapes and positions.
-/

namespace LM.Glue

open Metalean Metalean.StructSemantics LM LM.LeanModel

universe w

variable (M : LeanModel.{w})

/-- The constructions of codes of `M`. -/
inductive CTag : Type w
  | base : CTag
  | univ : CTag
  | pi (l₁ l₂ : Nat) (A : M.U l₁) (B : M.El A → M.U l₂) (tA : CTag) (tB : M.El A → CTag) : CTag
  | quot (l : Nat) (A : M.U l) (r : M.El A → M.El A → Prop) (tA : CTag) : CTag

variable {M}

/-- The levels of a tag are bounded by `k`. -/
def CTag.Bnd (k : Nat) : CTag M → Prop
  | .base => True
  | .univ => True
  | .pi l₁ l₂ _ _ tA tB => l₁ ≤ k ∧ l₂ ≤ k ∧ tA.Bnd k ∧ ∀ a, (tB a).Bnd k
  | .quot l _ _ tA => l ≤ k ∧ tA.Bnd k

theorem CTag.Bnd.mono {k k' : Nat} (h : k ≤ k') : ∀ {t : CTag M}, t.Bnd k → t.Bnd k'
  | .base, _ => trivial
  | .univ, _ => trivial
  | .pi _ _ _ _ _ _, ⟨h1, h2, hA, hB⟩ =>
    ⟨le_trans h1 h, le_trans h2 h, CTag.Bnd.mono h hA, fun a => CTag.Bnd.mono h (hB a)⟩
  | .quot _ _ _ _, ⟨h1, hA⟩ => ⟨le_trans h1 h, CTag.Bnd.mono h hA⟩

variable (M)

/-- The tags at level `k`: bounded by `k`, and `base` at level `0`. -/
def CTagAt (k : Nat) : Type w := {t : CTag M // t.Bnd k ∧ (k = 0 → t = .base)}

/-- The `base` tag at every level. -/
def CTagAt.base (k : Nat) : CTagAt M k := ⟨.base, trivial, fun _ => rfl⟩

/-- The `univ` tag at every positive level. -/
def CTagAt.univ (k : Nat) : CTagAt M (k + 1) := ⟨.univ, trivial, fun h => absurd h (Nat.succ_ne_zero k)⟩

theorem ctagAt_zero_subsingleton : Subsingleton (CTagAt M 0) :=
  ⟨fun a b => Subtype.ext ((a.2.2 rfl).trans (b.2.2 rfl).symm)⟩

/-! ## Smallness of tags -/

/-- The data of a quotient node bounded by `k`; the relation is given by its codes in `Ω`. -/
def QShape (k : Nat) : Type w :=
  Σ (l : ULift.{w} (Fin (k + 1))), Σ (A : M.U l.down), M.El A → M.El A → M.U 0

theorem small_qShape (k : Nat) : M.Small k (QShape M k) :=
  M.small_sigma (M.small_fin k (k + 1)) fun l =>
    M.small_sigma (small_U M (Nat.le_of_lt_succ l.down.2)) fun A =>
      M.small_pi (M.small_el (le_trans (Nat.le_of_lt_succ l.down.2) (Nat.le_succ k)) A) fun _ =>
        M.small_pi (M.small_el (le_trans (Nat.le_of_lt_succ l.down.2) (Nat.le_succ k)) A) fun _ =>
          small_U M (Nat.zero_le k)

/-- The family of shapes over the four constructors. -/
def ShFam (k : Nat) : ULift.{w} (Fin 4) → Type w
  | ⟨0⟩ => PUnit
  | ⟨1⟩ => PUnit
  | ⟨2⟩ => PiShape M k
  | ⟨3⟩ => QShape M k

/-- The shapes of the nodes bounded by `k`. -/
abbrev Sh (k : Nat) : Type w := Σ i, ShFam M k i

theorem small_sh (k : Nat) : M.Small k (Sh M k) := by
  refine M.small_sigma (M.small_fin k 4) fun i => ?_
  rcases i with ⟨i⟩
  match i with
  | 0 => exact M.small_punit k
  | 1 => exact M.small_punit k
  | 2 => exact small_piShape M k
  | 3 => exact small_qShape M k

/-- The positions of a node. -/
def ShPos (k : Nat) : Sh M k → Type w
  | ⟨⟨0⟩, _⟩ => PEmpty
  | ⟨⟨1⟩, _⟩ => PEmpty
  | ⟨⟨2⟩, s⟩ => Option (M.El (show PiShape M k from s).2.1)
  | ⟨⟨3⟩, _⟩ => PUnit

theorem small_shPos (k : Nat) (s : Sh M k) : M.Small k (ShPos M k s) := by
  obtain ⟨⟨i⟩, s⟩ := s
  match i, s with
  | 0, _ => exact small_pempty M k
  | 1, _ => exact small_pempty M k
  | 2, s =>
    exact small_option M (M.small_el (le_trans (Nat.le_of_lt_succ (show PiShape M k from s).1.down.1.2)
      (Nat.le_succ k)) (show PiShape M k from s).2.1)
  | 3, _ => exact M.small_punit k

/-- The tree type into which the tags bounded by `k` inject. -/
abbrev CTagW (k : Nat) : Type w :=
  IW (X := PUnit.{w + 1}) (fun _ => Sh M k) (fun _ s => ShPos M k s)
    (fun _ _ _ => PUnit.unit) PUnit.unit

/-- The injection of the tags bounded by `k` into `CTagW k`. -/
def ctoW (k : Nat) : (t : CTag M) → t.Bnd k → CTagW M k
  | .base, _ => .sup PUnit.unit ⟨⟨0⟩, PUnit.unit⟩ PEmpty.elim
  | .univ, _ => .sup PUnit.unit ⟨⟨1⟩, PUnit.unit⟩ PEmpty.elim
  | .pi l₁ l₂ A B tA tB, h =>
    .sup PUnit.unit ⟨⟨2⟩, (⟨⟨(⟨l₁, Nat.lt_succ_of_le h.1⟩, ⟨l₂, Nat.lt_succ_of_le h.2.1⟩)⟩, A, B⟩ :
        PiShape M k)⟩
      fun p => match p with
        | none => ctoW k tA h.2.2.1
        | some a => ctoW k (tB a) (h.2.2.2 a)
  | .quot l A r tA, h =>
    .sup PUnit.unit ⟨⟨3⟩, (⟨⟨⟨l, Nat.lt_succ_of_le h.1⟩⟩, A, fun a b => M.propCode (r a b)⟩ :
        QShape M k)⟩ fun _ => ctoW k tA h.2

/-- The constructor at the root. -/
def root (k : Nat) : CTagW M k → Fin 4
  | .sup _ s _ => s.1.down

/-- The number of the constructor of a tag. -/
def CTag.num : CTag M → Fin 4
  | .base => 0
  | .univ => 1
  | .pi _ _ _ _ _ _ => 2
  | .quot _ _ _ _ => 3

theorem root_ctoW (k : Nat) (t : CTag M) (h : t.Bnd k) : root M k (ctoW M k t h) = t.num := by
  cases t <;> simp only [ctoW] <;> rfl

/-- Equal images have the same constructor. -/
theorem num_eq (k : Nat) {t t' : CTag M} {ht : t.Bnd k} {ht' : t'.Bnd k}
    (h : ctoW M k t ht = ctoW M k t' ht') : t.num = t'.num := by
  rw [← root_ctoW M k t ht, h, root_ctoW]

theorem ctoW_injective (k : Nat) :
    ∀ (t : CTag M) (ht : t.Bnd k) (t' : CTag M) (ht' : t'.Bnd k), ctoW M k t ht = ctoW M k t' ht' →
      t = t'
  | .base, _, .base, _, _ => rfl
  | .univ, _, .univ, _, _ => rfl
  | .base, _, .univ, _, h => absurd (show (0 : Fin 4) = 1 from num_eq M k h) (by decide)
  | .univ, _, .base, _, h => absurd (show (1 : Fin 4) = 0 from num_eq M k h) (by decide)
  | .base, _, .pi _ _ _ _ _ _, _, h =>
    absurd (show (0 : Fin 4) = 2 from num_eq M k h) (by decide)
  | .univ, _, .pi _ _ _ _ _ _, _, h =>
    absurd (show (1 : Fin 4) = 2 from num_eq M k h) (by decide)
  | .base, _, .quot _ _ _ _, _, h =>
    absurd (show (0 : Fin 4) = 3 from num_eq M k h) (by decide)
  | .univ, _, .quot _ _ _ _, _, h =>
    absurd (show (1 : Fin 4) = 3 from num_eq M k h) (by decide)
  | .pi _ _ _ _ _ _, _, .base, _, h =>
    absurd (show (2 : Fin 4) = 0 from num_eq M k h) (by decide)
  | .pi _ _ _ _ _ _, _, .univ, _, h =>
    absurd (show (2 : Fin 4) = 1 from num_eq M k h) (by decide)
  | .quot _ _ _ _, _, .base, _, h =>
    absurd (show (3 : Fin 4) = 0 from num_eq M k h) (by decide)
  | .quot _ _ _ _, _, .univ, _, h =>
    absurd (show (3 : Fin 4) = 1 from num_eq M k h) (by decide)
  | .pi _ _ _ _ _ _, _, .quot _ _ _ _, _, h =>
    absurd (show (2 : Fin 4) = 3 from num_eq M k h) (by decide)
  | .quot _ _ _ _, _, .pi _ _ _ _ _ _, _, h =>
    absurd (show (3 : Fin 4) = 2 from num_eq M k h) (by decide)
  | .pi l₁ l₂ A B tA tB, hb, .pi l₁' l₂' A' B' tA' tB', hb', h => by
    simp only [ctoW] at h
    injection h with _ hs hf
    have hs' := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    have e1 : l₁ = l₁' := congrArg (fun s : PiShape M k => s.1.down.1.val) hs'
    have e2 : l₂ = l₂' := congrArg (fun s : PiShape M k => s.1.down.2.val) hs'
    subst e1 e2
    have hs2 := (Sigma.mk.inj_iff.mp hs').2
    obtain ⟨rfl, hB⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hs2)
    obtain rfl := eq_of_heq hB
    have hf' := eq_of_heq hf
    have eA : tA = tA' := ctoW_injective k tA hb.2.2.1 tA' hb'.2.2.1 (congrFun hf' none)
    have eB : tB = tB' := funext fun a =>
      ctoW_injective k (tB a) (hb.2.2.2 a) (tB' a) (hb'.2.2.2 a) (congrFun hf' (some a))
    rw [eA, eB]
  | .quot l A r tA, hb, .quot l' A' r' tA', hb', h => by
    simp only [ctoW] at h
    injection h with _ hs hf
    have hs' := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    have e1 : l = l' := congrArg (fun s : QShape M k => s.1.down.val) hs'
    subst e1
    have hs2 := (Sigma.mk.inj_iff.mp hs').2
    obtain ⟨rfl, hB⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hs2)
    have er : r = r' := funext fun a => funext fun b => by
      have e : M.propCode (r a b) = M.propCode (r' a b) := congrFun (congrFun (eq_of_heq hB) a) b
      rw [← M.propCode_iff (r a b), e, M.propCode_iff]
    subst er
    have hf' : (fun _ : PUnit => ctoW M k tA hb.2) = fun _ => ctoW M k tA' hb'.2 := hf
    rw [ctoW_injective k tA hb.2 tA' hb'.2 (congrFun hf' PUnit.unit)]

theorem small_ctagAt (k : Nat) : M.Small k (CTagAt M k) :=
  M.small_ofInjective (fun t => ctoW M k t.1 t.2.1)
    (fun a b h => Subtype.ext (ctoW_injective M k a.1 a.2.1 b.1 b.2.1 h))
    (M.small_iw (fun _ => small_sh M k) (fun _ s => small_shPos M k s) PUnit.unit)

/-! ## The model -/

/-- The codes with their construction. -/
abbrev CU (ℓ : Nat) : Type w := M.U ℓ × CTagAt M ℓ

theorem small_CU (k : Nat) : M.Small k (CU M k) := by
  have e : CU M k ≃ Σ (_ : M.U k), CTagAt M k :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.1, p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact M.small_of_equiv e (M.small_sigma (small_U M le_rfl) fun _ => small_ctagAt M k)

open Classical in
/-- The tag of a `Π`-code. -/
noncomputable def cpiTag {l₁ l₂ : Nat} (A : CU M l₁) (B : M.El A.1 → CU M l₂) :
    CTagAt M (Nat.imax l₁ l₂) :=
  if h : l₂ = 0 then CTagAt.base M _ else
    ⟨.pi l₁ l₂ A.1 (fun a => (B a).1) A.2.1 (fun a => (B a).2.1),
      ⟨imax_le_left h, imax_le_right l₁ l₂, A.2.2.1.mono (imax_le_left h),
        fun a => (B a).2.2.1.mono (imax_le_right l₁ l₂)⟩,
      fun h0 => absurd h0 (ModelCore.imax_ne_zero h)⟩

theorem cpiTag_val {l₁ l₂ : Nat} (h : l₂ ≠ 0) (A : CU M l₁) (B : M.El A.1 → CU M l₂) :
    (cpiTag M A B).1 = .pi l₁ l₂ A.1 (fun a => (B a).1) A.2.1 (fun a => (B a).2.1) := by
  simp [cpiTag, h]

/-- **The model with constructions**: the codes of `M` with a record of their construction. -/
noncomputable def ctagged : StructModel.{w} where
  U := CU M
  El A := M.El A.1
  univ k := (M.code (small_CU M k), CTagAt.univ M k)
  univEquiv k := M.codeEquiv (small_CU M k)
  pi A B := (M.pi A.1 fun a => (B a).1, cpiTag M A B)
  piEquiv A B := M.piEquiv A.1 _
  prop_subsingleton p := M.prop_subsingleton p.1
  propEquiv :=
    { toFun := fun p => M.omega p.1
      invFun := fun q => (M.omega.symm q, CTagAt.base M 0)
      left_inv := fun p => Prod.ext (M.omega.symm_apply_apply p.1)
        ((ctagAt_zero_subsingleton M).elim _ _)
      right_inv := fun q => M.omega.apply_symm_apply q }
  prop_nonempty_iff p := M.omega_spec p.1
  pi_inj := by
    rintro ⟨l₁, l₂, ⟨A, tA⟩, B⟩ ⟨l₁', l₂', ⟨A', tA'⟩, B'⟩ h₁ h₂ e
    have et : (cpiTag M (A, tA) B).1 = (cpiTag M (A', tA') B').1 :=
      congrArg (fun p : Σ n, CU M n => (p.2.2.1 : CTag M)) e
    rw [cpiTag_val M h₁, cpiTag_val M h₂] at et
    simp only [CTag.pi.injEq] at et
    obtain ⟨rfl, rfl, hA, hB, htA, htB⟩ := et
    obtain rfl := eq_of_heq hA
    obtain rfl : tA = tA' := Subtype.ext htA
    have eB : B = B' := funext fun a => Prod.ext (congrFun (eq_of_heq hB) a)
      (Subtype.ext (congrFun (eq_of_heq htB) a))
    subst eB
    rfl

/-- The universe chain of `M`. -/
noncomputable def ctaggedSmall : SmallModel (ctagged M) where
  Small := M.Small
  el h A := M.small_el h A.1
  ofInjective := M.small_ofInjective
  sigma := M.small_sigma
  punit := M.small_punit
  fin := M.small_fin
  iw := M.small_iw
  code h := (M.code h, CTagAt.base M _)
  codeEquiv h := M.codeEquiv h

/-- The quotients of `M`, with the tag `quot`. -/
noncomputable def ctaggedQuot : QuotModel (ctagged M) where
  quot A r := (M.quot A.1 fun a b => M.propCode (r a b), CTagAt.base M _)
  quotEquiv A r := (M.quotEquiv A.1 _).trans (Equiv.cast (congrArg Quot (M.rel_omega r)))
  quotM {ℓ} A r := (M.quotCodeM A.1 r, ⟨.quot ℓ A.1 r A.2.1,
    ⟨le_max_right 1 ℓ, A.2.2.1.mono (le_max_right 1 ℓ)⟩, fun h => absurd h (by omega)⟩)
  quotEquivM A r := M.quotCodeME A.1 r

/-- The rules of blocks for the recursor values of the chain (Metalean's proofs). -/
theorem blockRulesCT : BlockRules (ctaggedSmall M) (recrVal (ctaggedSmall M)) :=
  blockRules_of_etaIota _ (etaIotaOpen_of_iota _ (iotaOpen_of_indep _ (recIndep _)))

/-- The interpretation of inductive blocks. -/
noncomputable def blocksCT : IndInterp (ctagged M) :=
  blockInterp (ctaggedSmall M) (recrVal _) (blockRulesCT M)

theorem blocksCT_classical : ClassicalInterp (blocksCT M) :=
  blockInterp_classical _ _ (blockRulesCT M)

end LM.Glue
