import NaturalModel.HRelStruct.BlockWitness

/-!
# The relational rules of a `Nat` block

A block of signature `Nat.sig` at a level `≠ 0`. The relation of the type relates two values
exactly when they are the values of the same numeral in the two models (`natRelH`, canonical
witness `∅`); the constructors have the witness `∅`; the recursor's witness at the `k`-th numeral
is `natRecW k`, defined by recursion on `k` (the minor premise of `succ` applied to the predecessor
and to the recursor at it, with their witnesses; `NatHeadH`).

Hypotheses on the models, besides Metalean's `HeadSound`: `NatValid` in each model (injective
numerals, members of the type, the recursor's equations at `zero` and `succ`;
`natValid_of_blockOK` at Metalean's block interpretation), `HLawsS`, `DataFull M`, and the level of
the block is not `0`.

`natRecW_spec`: the invariant of the recursor's witness (by induction on the numeral; at a motive
into `Prop` the witness is `∅` and the admissibility of the motive's relation, `nat_motive_app`,
places it). `hindRulesAt_nat`: the five rules. The syntax of the block (`nat_caseFnType_succ`,
`nat_iotaRhs_succ`, `nat_motiveType`) rests on the empty telescopes of the block
(`tele_self_eq_nil`, `nat_recField`, `nat_indices`).
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

universe u

theorem tele_le {T : Nat → Type u} {a b : Nat} (t : Tele T a b) : a ≤ b := by
  induction t with
  | nil => exact le_rfl
  | snoc _ _ ih => omega

theorem tele_self_eq_nil {T : Nat → Type u} {a : Nat} (t : Tele T a a) : t = .nil := by
  cases t with
  | nil => rfl
  | snoc t' _ => exact absurd (tele_le t') (by omega)

/-- The recursive field of `succ` in a block of signature `Nat.sig`: no binders, no indices. -/
theorem nat_recField {η : Head ζ (.inductive Nat.sig)} :
    ((E.get η).block.ctors 0 1).recursive 0 = ⟨.nil, fun i => i.elim0⟩ := by
  rcases h : ((E.get η).block.ctors 0 1).recursive 0 with ⟨tele, idx⟩
  rw [tele_self_eq_nil tele]
  congr
  funext i
  exact i.elim0

/-- The index telescope of a block of signature `Nat.sig` is empty. -/
theorem nat_indices {η : Head ζ (.inductive Nat.sig)} : (E.get η).block.indices 0 = .nil :=
  tele_self_eq_nil _

theorem nat_caseFnType_succ {η : Head ζ (.inductive Nat.sig)} {n : Nat} {ls : Fin 0 → Level ℓ}
    (ps : Fin 0 → Expr ζ ℓ n) (ms : Fin 1 → Expr ζ ℓ n) :
    ∃ (T₀ : Expr ζ ℓ n) (T₁ : Expr ζ ℓ (n + 1)) (m : Expr ζ ℓ (n + 2))
      (P : Fin 0 → Expr ζ ℓ (n + 2)) (F : Fin 0 → Expr ζ ℓ (n + 2)) (R : Fin 1 → Expr ζ ℓ (n + 2)),
      (E.get η).block.caseFnType η ls ps ms 0 1 =
        .forallE T₀ (.forallE T₁ (.app m (.ctor η 0 1 ls P F R))) ∧
      (∃ P₀ I₀, T₀ = .ind η 0 ls P₀ I₀) ∧ T₁ = .app (ms 0).wk (.var ⟨n, by omega⟩) ∧
      m = (ms 0).wk.wk ∧ R 0 = .var ⟨n, by omega⟩ := by
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp! [nat_recField, RecField.instantiatedType, RecField.instantiatedTelescope]
    constructor <;> funext i <;> exact i.elim0
  · simp! [Ctor.ihType, Ctor.ihTypeWith, nat_recField, RecField.ihType,
      RecField.instantiatedTelescope, CtorSig.fieldRecursive]
    rfl
  · simp!
  · simp [CtorSig.caseRecursive, CtorSig.fieldRecursive]
    rfl

theorem nat_caseFnType_zero {η : Head ζ (.inductive Nat.sig)} {n : Nat} {ls : Fin 0 → Level ℓ}
    (ps : Fin 0 → Expr ζ ℓ n) (ms : Fin 1 → Expr ζ ℓ n) :
    ∃ (P : Fin 0 → Expr ζ ℓ n) (F : Fin 0 → Expr ζ ℓ n) (R : Fin 0 → Expr ζ ℓ n),
      (E.get η).block.caseFnType η ls ps ms 0 0 = .app (ms 0) (.ctor η 0 0 ls P F R) :=
  ⟨_, _, _, rfl⟩

theorem nat_iotaRhs_succ {η : Head ζ (.inductive Nat.sig)} {n : Nat}
    {ls : Fin 0 → Level ℓ} {u : Level ℓ} (ps : Fin 0 → Expr ζ ℓ n) (ms : Fin 1 → Expr ζ ℓ n)
    (mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Expr ζ ℓ n)
    (fds : Fin (Nat.sig.ctors 0 1).nfields → Expr ζ ℓ n)
    (recFds : Fin (Nat.sig.ctors 0 1).nrecFields → Expr ζ ℓ n) :
    ∃ (P : Fin 0 → Expr ζ ℓ n) (I : Fin 0 → Expr ζ ℓ n),
    (E.get η).block.iotaRhs η ls u ps ms mins 0 1 fds recFds =
      .app (.app (mins 0 1) (recFds 0)) (.recr η 0 ls u P ms mins I (recFds 0)) := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
  simp! [Inductive.iotaRhs, Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH, nat_recField,
    RecField.instantiatedTelescope, RecField.instantiatedIndices, Expr.apps, Fin.foldl_succ]
  constructor <;> funext i <;> exact i.elim0

theorem nat_motiveType {η : Head ζ (.inductive Nat.sig)} {n : Nat}
    {ls : Fin 0 → Level ℓ} {l : Level ℓ} (ps : Fin 0 → Expr ζ ℓ n) :
    ∃ (P : Fin 0 → Expr ζ ℓ n) (I : Fin 0 → Expr ζ ℓ n),
    (E.get η).block.motiveType η ls ps l 0 = .forallE (.ind η 0 ls P I) (.sort l) := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
  simp! [Inductive.motiveType, Inductive.motiveTele, Inductive.indexTele, nat_indices]
  constructor <;> funext i <;> exact i.elim0

/-! ## Numerals and the relational heads -/

universe w

variable {M : HModelS.{w}} {H₁ : HeadSem ζ M.M₁} {H₂ : HeadSem ζ M.M₂} {HR : HeadSemH ζ M}
  {ν : Param ℓ → Nat}

/-- The value of `succ` at a value (in one model). -/
noncomputable def natSucc {N : StructModel.{w}} (H : HeadSem ζ N) (η : Head ζ (.inductive Nat.sig))
    (us : Fin 0 → Nat) (x : N.Obj) : N.Obj :=
  H.ctor η 0 1 us (fun _ => none) (fun _ => none) (fun _ => x)

/-- The numerals (in one model). -/
noncomputable def natNum {N : StructModel.{w}} (H : HeadSem ζ N) (η : Head ζ (.inductive Nat.sig))
    (us : Fin 0 → Nat) : Nat → N.Obj
  | 0 => H.ctor η 0 0 us (fun _ => none) (fun _ => none) (fun _ => none)
  | k + 1 => natSucc H η us (natNum H η us k)

theorem natCtor_zero_eq {N : StructModel.{w}} (H : HeadSem ζ N) (η : Head ζ (.inductive Nat.sig))
    (us : Fin 0 → Nat) (ps : Fin 0 → N.Obj) (fds : Fin (Nat.sig.ctors 0 0).nfields → N.Obj)
    (recFds : Fin (Nat.sig.ctors 0 0).nrecFields → N.Obj) :
    H.ctor η 0 0 us ps fds recFds = natNum H η us 0 := by
  have e₁ : ps = fun _ => none := funext fun i => i.elim0
  have e₂ : fds = fun _ => none := funext fun i => i.elim0
  have e₃ : recFds = fun _ => none := funext fun i => i.elim0
  rw [e₁, e₂, e₃]
  rfl

theorem natCtor_succ_eq {N : StructModel.{w}} (H : HeadSem ζ N) (η : Head ζ (.inductive Nat.sig))
    (us : Fin 0 → Nat) (ps : Fin 0 → N.Obj) (fds : Fin (Nat.sig.ctors 0 1).nfields → N.Obj)
    (recFds : Fin (Nat.sig.ctors 0 1).nrecFields → N.Obj) :
    H.ctor η 0 1 us ps fds recFds = natSucc H η us (recFds 0) := by
  have e₁ : ps = fun _ => none := funext fun i => i.elim0
  have e₂ : fds = fun _ => none := funext fun i => i.elim0
  have e₃ : recFds = fun _ => recFds 0 := funext fun i => by
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by simpa using hi
    rfl
  rw [e₁, e₂, e₃]
  rfl

/-- The semantic hypotheses on one model: injective numerals, members of the `Nat` type, and the
recursor's equations at the numerals (the semantic `ι` rules). -/
structure NatValid {N : StructModel.{w}} (H : HeadSem ζ N) (η : Head ζ (.inductive Nat.sig)) :
    Prop where
  inj : ∀ us k k', natNum H η us k = natNum H η us k' → k = k'
  mem : ∀ us ps is k, N.Mem (natNum H η us k) (N.decode (H.ind η 0 us ps is))
  recZero : ∀ us l ps ms mins is, H.recr η 0 us l ps ms mins is (natNum H η us 0) = mins 0 0
  recSucc : ∀ us l ps ms mins is k, H.recr η 0 us l ps ms mins is (natNum H η us (k + 1)) =
    N.app (N.app (mins 0 1) (natNum H η us k)) (H.recr η 0 us l ps ms mins is (natNum H η us k))

open Classical in
/-- The relation of a `Nat` type: the values of the same numeral. -/
noncomputable def natRelH (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁) (H₂ : HeadSem ζ M.M₂)
    (η : Head ζ (.inductive Nat.sig)) (us : Fin 0 → Nat) (ps : Fin 0 → Trip M)
    (is : Fin 0 → Trip M) : ZFSet.{w} :=
  Aczel.lam (M.D₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))))
    fun a₁ => Aczel.lam (M.D₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1)
      (fun i => (is i).2.1)))) fun a₂ =>
        if ∃ k : Nat,
          M.d₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))) a₁ =
              natNum H₁ η us k ∧
            M.d₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1) (fun i => (is i).2.1))) a₂ =
              natNum H₂ η us k
        then {∅} else ∅

/-- The recursor's value at a numeral in the first model. -/
noncomputable abbrev natRv₁ (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁) (η : Head ζ (.inductive Nat.sig))
    (us : Fin 0 → Nat) (l : Nat) (ps : Fin 0 → Trip M) (ms : Fin 1 → Trip M)
    (mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Trip M) (is : Fin 0 → Trip M)
    (k : Nat) : M.M₁.Obj :=
  H₁.recr η 0 us l (fun p => (ps p).1) (fun t => (ms t).1) (fun t c => (mins t c).1)
    (fun i => (is i).1) (natNum H₁ η us k)

/-- The recursor's value at a numeral in the second model. -/
noncomputable abbrev natRv₂ (M : HModelS.{w}) (H₂ : HeadSem ζ M.M₂) (η : Head ζ (.inductive Nat.sig))
    (us : Fin 0 → Nat) (l : Nat) (ps : Fin 0 → Trip M) (ms : Fin 1 → Trip M)
    (mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Trip M) (is : Fin 0 → Trip M)
    (k : Nat) : M.M₂.Obj :=
  H₂.recr η 0 us l (fun p => (ps p).2.1) (fun t => (ms t).2.1) (fun t c => (mins t c).2.1)
    (fun i => (is i).2.1) (natNum H₂ η us k)

/-- The witness of the recursor at a numeral, by recursion on the numeral: the minor premise of
`succ` applied to the predecessor and the recursor at it, with their witnesses. -/
noncomputable def natRecW (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁) (H₂ : HeadSem ζ M.M₂)
    (η : Head ζ (.inductive Nat.sig)) (us : Fin 0 → Nat) (l : Nat) (ps : Fin 0 → Trip M)
    (ms : Fin 1 → Trip M) (mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Trip M)
    (is : Fin 0 → Trip M) : Nat → ZFSet.{w}
  | 0 => (mins 0 0).2.2
  | k + 1 =>
    Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (mins 0 1).2.2
      (M.code₁ (natNum H₁ η us k))) (M.code₂ (natNum H₂ η us k))) ∅)
      (M.code₁ (natRv₁ M H₁ η us l ps ms mins is k)))
      (M.code₂ (natRv₂ M H₂ η us l ps ms mins is k)))
      (natRecW M H₁ H₂ η us l ps ms mins is k)

open Classical in
/-- The witness of the recursor: `natRecW` at the numeral of the major premise's values. -/
noncomputable def natRecH (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁) (H₂ : HeadSem ζ M.M₂)
    (η : Head ζ (.inductive Nat.sig)) (us : Fin 0 → Nat) (l : Nat) (ps : Fin 0 → Trip M)
    (ms : Fin 1 → Trip M) (mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Trip M)
    (is : Fin 0 → Trip M) (maj : Trip M) : ZFSet.{w} :=
  if h : ∃ k : Nat, maj.1 = natNum H₁ η us k ∧ maj.2.1 = natNum H₂ η us k
  then natRecW M H₁ H₂ η us l ps ms mins is h.choose else ∅

variable (M H₁ H₂ HR) in
/-- The relational head semantics at a `Nat` head. -/
structure NatHeadH (η : Head ζ (.inductive Nat.sig)) : Prop where
  ind : ∀ us ps is, HR.ind η 0 us ps is = natRelH M H₁ H₂ η us ps is
  ctor : ∀ c us ps fds recFds, HR.ctor η 0 c us ps fds recFds = ∅
  recr : ∀ us l ps ms mins is maj, HR.recr η 0 us l ps ms mins is maj =
    natRecH M H₁ H₂ η us l ps ms mins is maj

/-- The witnesses of the relational `Nat` at two members. -/
theorem witAt_natRelH {η : Head ζ (.inductive Nat.sig)} {us : Fin 0 → Nat}
    {ps : Fin 0 → Trip M} {is : Fin 0 → Trip M} {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj}
    (h₁ : M.M₁.Mem x₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))))
    (h₂ : M.M₂.Mem x₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1) (fun i => (is i).2.1)))) :
    open Classical in
    M.witAt (natRelH M H₁ H₂ η us ps is) x₁ x₂ =
      if ∃ k : Nat, x₁ = natNum H₁ η us k ∧ x₂ = natNum H₂ η us k then {∅} else ∅ := by
  rw [natRelH, HModelS.witAt_lam _ _ _ _ _ _ (code_mem_codesOf h₁) (code_mem_codesOf h₂),
    M.d₁_code h₁, M.d₂_code h₂]

theorem nat_recType {η : Head ζ (.inductive Nat.sig)} {n : Nat} {ls : Fin 0 → Level ℓ}
    (ps : Fin 0 → Expr ζ ℓ n) (σ : Fin (0 + 0) → Expr ζ ℓ n) :
    ∃ (P : Fin 0 → Expr ζ ℓ n) (I : Fin 0 → Expr ζ ℓ n),
      (((E.get η).block.ctors 0 1).recursive 0).instantiatedType η ls ps σ = .ind η 0 ls P I := by
  rw [nat_recField]
  refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
  simp! [RecField.instantiatedType, RecField.instantiatedTelescope]
  constructor <;> funext i <;> exact i.elim0

theorem nat_iotaRhs_zero {η : Head ζ (.inductive Nat.sig)} {n : Nat}
    {ls : Fin 0 → Level ℓ} {u : Level ℓ} (ps : Fin 0 → Expr ζ ℓ n) (ms : Fin 1 → Expr ζ ℓ n)
    (mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Expr ζ ℓ n)
    (fds : Fin (Nat.sig.ctors 0 0).nfields → Expr ζ ℓ n)
    (recFds : Fin (Nat.sig.ctors 0 0).nrecFields → Expr ζ ℓ n) :
    (E.get η).block.iotaRhs η ls u ps ms mins 0 0 fds recFds = mins 0 0 := by
  simp! [Inductive.iotaRhs, Inductive.iotaIHs, Ctor.iotaIH, Expr.apps]

/-- The recursor's witness at the values of a numeral. -/
theorem natRecH_eq {η : Head ζ (.inductive Nat.sig)} (hV₁ : NatValid H₁ η) {us : Fin 0 → Nat}
    {l : Nat} {ps : Fin 0 → Trip M} {ms : Fin 1 → Trip M}
    {mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Trip M} {is : Fin 0 → Trip M}
    {maj : Trip M} {k : Nat} (h1 : maj.1 = natNum H₁ η us k) (h2 : maj.2.1 = natNum H₂ η us k) :
    natRecH M H₁ H₂ η us l ps ms mins is maj = natRecW M H₁ H₂ η us l ps ms mins is k := by
  unfold natRecH
  split
  · next h => rw [hV₁.inj _ _ _ (h.choose_spec.1.symm.trans h1)]
  · next h => exact absurd ⟨k, h1, h2⟩ h

theorem snoc_at_n {α : Type _} {n : Nat} (γ : Fin n → α) (x : α) (h : n < n + 1) :
    Fin.snoc (α := fun _ => α) γ x ⟨n, h⟩ = x := by
  simp [Fin.snoc]

theorem snoc2_at_n {α : Type _} {n : Nat} (γ : Fin n → α) (x y : α) (h : n < n + 2) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) γ x) y ⟨n, h⟩ = x := by
  show Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) γ x) y (Fin.castSucc (Fin.last n)) = x
  rw [Fin.snoc_castSucc, Fin.snoc_last]

theorem prop_wit_eq_empty (L : HLawsS M) {K : Nat} (hK : K = 0) {p₁ : M.M₁.U K} {p₂ : M.M₂.U K}
    {R : ZFSet.{w}} (hR : R ∈ M.U K p₁ p₂) {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj} {z : ZFSet.{w}}
    (hz : z ∈ M.witAt R x₁ x₂) : z = ∅ := by
  subst hK
  exact L.prop _ _ _ hR _ _ _ hz

theorem level_of_mem_univ {N : StructModel.{w}} {x : N.Obj} {K : Nat}
    (h : N.Mem x ⟨K + 1, N.univ K⟩) : (N.decode x).1 = K := by
  obtain ⟨c, rfl⟩ := N.mem_univ_iff.1 h
  rw [N.decode_tyVal]

/-! ## The rules -/

section Rules

variable {η : Head ζ (.inductive Nat.sig)} (hE : EnvWF E) (HS₁ : HeadSound E M.M₁ H₁ ν)
  (HS₂ : HeadSound E M.M₂ H₂ ν) (hR : NatHeadH M H₁ H₂ HR η)

include hE HS₁ HS₂ hR in
/-- Formation. -/
theorem natRule_ind (hD : DataFull M)
    (hL : ∀ ls : Fin 0 → Level ℓ, ((E.get η).block.level{ls}).eval ν ≠ 0) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {s : Fin Nat.sig.nsorts} {ls : Fin Nat.sig.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin Nat.sig.nparams → Expr ζ ℓ n} {is₁ is₂ : Fin (Nat.sig.nindices s) → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (his : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) :
    HSound E M H₁ H₂ HR ν Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂)
      (.sort (E.get η).block.level{ls}) := by
  classical
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sI₁ := sound_aux hE HS₁ (Defeq.indDF hps his) hΓ γ₁ hγ₁
  have sI₂ := sound_aux hE HS₂ (Defeq.indDF hps his) hΓ γ₂ hγ₂
  refine ⟨?_, ?_⟩
  · rw [denH_ind, denH_ind]
    congr 1
    · funext p
      exact p.elim0
    · funext i
      exact i.elim0
  · have hlev := hL ls
    have m₁ := sI₁.2
    have m₂ := sI₂.2
    rw [den_sort] at m₁ m₂
    have d₁ := decode_of_mem_sortVal m₁
    have d₂ := decode_of_mem_sortVal m₂
    rw [decode_sortVal] at m₁ m₂
    rw [denH_sort, HModelS.witAt_uR _ _ m₁ m₂, denH_ind, hR.ind]
    rw [den_ind] at d₁ d₂
    revert d₁ d₂
    generalize ((E.get η).block.level{ls}).eval ν = k at hlev ⊢
    intro d₁ d₂
    rw [natRelH, d₁, d₂, den_ind, den_ind]
    exact hD k hlev _ _ _ fun _ _ => ite_mem_truth _

include hE HS₁ HS₂ hR in
/-- The constructors. -/
theorem natRule_ctor {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Nat.sig.nsorts}
    {c : Fin (Nat.sig.nctors s)} {ls : Fin Nat.sig.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin Nat.sig.nparams → Expr ζ ℓ n}
    {fds₁ fds₂ : Fin (Nat.sig.ctors s c).nfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (Nat.sig.ctors s c).nrecFields → Expr ζ ℓ n}
    {fieldLevels : Fin (Nat.sig.ctors s c).nfields → Level ℓ}
    {recFieldLevels : Fin (Nat.sig.ctors s c).nrecFields → Level ℓ} (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hfds : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))
    (hrec : ∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁))
    (hfl : ∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f))
    (hrl : ∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f :
        .sort (recFieldLevels f))
    (htg : E[Γ] ⊢ .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
      .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
        .sort (E.get η).block.level{ls})
    (ihrecs : ∀ f, HSound E M H₁ H₂ HR ν Γ (recFds₁ f) (recFds₂ f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
        (Fin.append ps₁ fds₁))) :
    HSound E M H₁ H₂ HR ν Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  classical
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sC₁ := sound_aux hE HS₁ (Defeq.ctorDF hps hfds hrec hfl hrl htg) hΓ γ₁ hγ₁
  have sC₂ := sound_aux hE HS₂ (Defeq.ctorDF hps hfds hrec hfl hrl htg) hΓ γ₂ hγ₂
  refine ⟨by rw [denH_ctor, denH_ctor, hR.ctor, hR.ctor], ?_⟩
  have m₁ := sC₁.2
  have m₂ := sC₂.2
  rw [den_ind] at m₁ m₂
  rw [denH_ctor, hR.ctor, denH_ind, hR.ind, witAt_natRelH m₁ m₂]
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl
  · rw [den_ctor, den_ctor, natCtor_zero_eq, natCtor_zero_eq]
    have h : ∃ k : Nat, natNum H₁ η (fun i => (ls i).eval ν) 0 = natNum H₁ η (fun i => (ls i).eval ν) k ∧
        natNum H₂ η (fun i => (ls i).eval ν) 0 = natNum H₂ η (fun i => (ls i).eval ν) k :=
      ⟨0, rfl, rfl⟩
    simp only [h, ↓reduceIte]
    exact ZFSet.mem_singleton.2 rfl
  · -- the recursive field: related numerals
    obtain ⟨P, I, hty⟩ := nat_recType (E := E) (η := η) (ls := ls) ps₁ (Fin.append ps₁ fds₁)
    have hr := hrec 0
    have ihr := ihrecs 0
    rw [hty] at hr ihr
    have mr₁ := (sound_aux hE HS₁ hr hΓ γ₁ hγ₁).2
    have mr₂ := (sound_aux hE HS₂ hr hΓ γ₂ hγ₂).2
    rw [den_ind] at mr₁ mr₂
    have wr := (ihr γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
    rw [denH_ind, hR.ind, witAt_natRelH mr₁ mr₂] at wr
    have hk : ∃ k : Nat, den E M.M₁ H₁ ν Γ (recFds₁ 0) γ₁ = natNum H₁ η (fun i => (ls i).eval ν) k ∧
        den E M.M₂ H₂ ν Γ (recFds₁ 0) γ₂ = natNum H₂ η (fun i => (ls i).eval ν) k := by
      by_contra hne
      simp only [hne, ↓reduceIte] at wr
      exact ZFSet.notMem_empty _ wr
    obtain ⟨k, e₁, e₂⟩ := hk
    rw [den_ctor, den_ctor, natCtor_succ_eq, natCtor_succ_eq, e₁, e₂]
    have h : ∃ k' : Nat,
        natSucc H₁ η (fun i => (ls i).eval ν) (natNum H₁ η (fun i => (ls i).eval ν) k) =
          natNum H₁ η (fun i => (ls i).eval ν) k' ∧
        natSucc H₂ η (fun i => (ls i).eval ν) (natNum H₂ η (fun i => (ls i).eval ν) k) =
          natNum H₂ η (fun i => (ls i).eval ν) k' :=
      ⟨k + 1, rfl, rfl⟩
    simp only [h, ↓reduceIte]
    exact ZFSet.mem_singleton.2 rfl

include hE HS₁ HS₂ hR in
/-- The motive at related numerals: a type of level `l` in each model, and an admissible relation
between them. -/
theorem nat_motive_app (hV₁ : NatValid H₁ η) (hV₂ : NatValid H₂ η) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ls : Fin 0 → Level ℓ} {l : Level ℓ} {P I : Fin 0 → Expr ζ ℓ n}
    {m₁ m₂ : Expr ζ ℓ n} (hm : E[Γ] ⊢ m₁ ≡ m₂ : .forallE (.ind η 0 ls P I) (.sort l))
    (ihm : HSound E M H₁ H₂ HR ν Γ m₁ m₂ (.forallE (.ind η 0 ls P I) (.sort l)))
    {γ₁ : Fin n → M.M₁.Obj} {γ₂ : Fin n → M.M₂.Obj} {ρ : Fin n → ZFSet.{w}}
    (hγ₁ : CtxVal E M.M₁ H₁ ν Γ γ₁) (hγ₂ : CtxVal E M.M₂ H₂ ν Γ γ₂)
    (hρ : HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ) (k : Nat) :
    M.M₁.Mem (M.M₁.app (den E M.M₁ H₁ ν Γ m₁ γ₁) (natNum H₁ η (fun i => (ls i).eval ν) k)) (M.univ₁ (l.eval ν)) ∧
    M.M₂.Mem (M.M₂.app (den E M.M₂ H₂ ν Γ m₁ γ₂) (natNum H₂ η (fun i => (ls i).eval ν) k)) (M.univ₂ (l.eval ν)) ∧
    Aczel.app (Aczel.app (Aczel.app (denH E M H₁ H₂ HR ν Γ m₁ γ₁ γ₂ ρ)
        (M.code₁ (natNum H₁ η (fun i => (ls i).eval ν) k))) (M.code₂ (natNum H₂ η (fun i => (ls i).eval ν) k))) ∅ ∈
      M.U (l.eval ν) (M.M₁.decodeAt _ (M.M₁.app (den E M.M₁ H₁ ν Γ m₁ γ₁) (natNum H₁ η (fun i => (ls i).eval ν) k)))
        (M.M₂.decodeAt _ (M.M₂.app (den E M.M₂ H₂ ν Γ m₁ γ₂) (natNum H₂ η (fun i => (ls i).eval ν) k))) := by
  classical
  obtain ⟨k0, hk0⟩ := Defeq.regular hm.left
  obtain ⟨l₁, l₂, hNat, hsort, -⟩ := Defeq.forallE_ty_inv hk0
  have hΓN := hΓ.snoc ⟨_, hNat⟩
  have sm₁ := (sound_aux hE HS₁ hm.left hΓ γ₁ hγ₁).2
  have sm₂ := (sound_aux hE HS₂ hm.left hΓ γ₂ hγ₂).2
  have nm₁ : M.M₁.Mem (natNum H₁ η (fun i => (ls i).eval ν) k) (M.M₁.decode (den E M.M₁ H₁ ν Γ (.ind η 0 ls P I) γ₁)) := by
    rw [den_ind]; exact hV₁.mem _ _ _ k
  have nm₂ : M.M₂.Mem (natNum H₂ η (fun i => (ls i).eval ν) k) (M.M₂.decode (den E M.M₂ H₂ ν Γ (.ind η 0 ls P I) γ₂)) := by
    rw [den_ind]; exact hV₂.mem _ _ _ k
  have a₁ := mem_app_of_mem hE HS₁ hΓN hsort hγ₁ sm₁ nm₁
  have a₂ := mem_app_of_mem hE HS₂ hΓN hsort hγ₂ sm₂ nm₂
  rw [den_sort, decode_sortVal] at a₁ a₂
  refine ⟨a₁, a₂, ?_⟩
  have hr : ∅ ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (.ind η 0 ls P I) γ₁ γ₂ ρ) (natNum H₁ η (fun i => (ls i).eval ν) k)
      (natNum H₂ η (fun i => (ls i).eval ν) k) := by
    have nm₁' := nm₁
    have nm₂' := nm₂
    rw [den_ind] at nm₁' nm₂'
    rw [denH_ind, hR.ind, witAt_natRelH nm₁' nm₂']
    have h : ∃ k' : Nat, natNum H₁ η (fun i => (ls i).eval ν) k = natNum H₁ η (fun i => (ls i).eval ν) k' ∧
        natNum H₂ η (fun i => (ls i).eval ν) k = natNum H₂ η (fun i => (ls i).eval ν) k' := ⟨k, rfl, rfl⟩
    simp only [h, ↓reduceIte]
    exact ZFSet.mem_singleton.2 rfl
  have hγ₁' := ctxVal_init.2 ⟨hγ₁, nm₁⟩
  have hl₂ : l₂.eval ν ≠ 0 := by
    have d := decode_level hE HS₁ hΓN hsort hγ₁'
    rw [den_sort, decode_sortVal] at d
    have d' : l.eval ν + 1 = l₂.eval ν := d
    omega
  have w := (wit_step hE hΓ hNat hsort sm₁ sm₂ (ihm γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2 nm₁ nm₂ hr).2.1 hl₂
  rw [denH_sort, HModelS.witAt_uR _ _ a₁ a₂] at w
  exact w

include hE HS₁ HS₂ hR in
/-- The invariant of the recursor's witness: at the `k`-th numeral, the recursor's values are
members of the motive's values and are related by `natRecW k`. -/
theorem natRecW_spec (L : HLawsS M) (hV₁ : NatValid H₁ η) (hV₂ : NatValid H₂ η) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {ls : Fin 0 → Level ℓ} {l : Level ℓ}
    {ps₁ : Fin 0 → Expr ζ ℓ n} {ms₁ ms₂ : Fin 1 → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Expr ζ ℓ n}
    {is₁ : Fin 0 → Expr ζ ℓ n}
    (hms : ∀ t, E[Γ] ⊢ ms₁ t ≡ ms₂ t : (E.get η).block.motiveType η ls ps₁ l t)
    (hmins : ∀ t c, E[Γ] ⊢ mins₁ t c ≡ mins₂ t c : (E.get η).block.caseFnType η ls ps₁ ms₁ t c)
    (ihms : ∀ t, HSound E M H₁ H₂ HR ν Γ (ms₁ t) (ms₂ t) ((E.get η).block.motiveType η ls ps₁ l t))
    (ihmins : ∀ t c, HSound E M H₁ H₂ HR ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c))
    {γ₁ : Fin n → M.M₁.Obj} {γ₂ : Fin n → M.M₂.Obj} {ρ : Fin n → ZFSet.{w}}
    (hγ₁ : CtxVal E M.M₁ H₁ ν Γ γ₁) (hγ₂ : CtxVal E M.M₂ H₂ ν Γ γ₂)
    (hρ : HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ) (k : Nat) :
    M.M₁.Mem (natRv₁ M H₁ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)
      (M.M₁.decode (M.M₁.app (den E M.M₁ H₁ ν Γ (ms₁ 0) γ₁) (natNum H₁ η (fun i => (ls i).eval ν) k))) ∧
    M.M₂.Mem (natRv₂ M H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)
      (M.M₂.decode (M.M₂.app (den E M.M₂ H₂ ν Γ (ms₁ 0) γ₂) (natNum H₂ η (fun i => (ls i).eval ν) k))) ∧
    natRecW M H₁ H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k ∈
      M.witAt (Aczel.app (Aczel.app (Aczel.app (denH E M H₁ H₂ HR ν Γ (ms₁ 0) γ₁ γ₂ ρ)
          (M.code₁ (natNum H₁ η (fun i => (ls i).eval ν) k))) (M.code₂ (natNum H₂ η (fun i => (ls i).eval ν) k))) ∅)
        (natRv₁ M H₁ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k) (natRv₂ M H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k) := by
  classical
  obtain ⟨P₀, I₀, hmt⟩ := nat_motiveType (E := E) (η := η) (ls := ls) (l := l) ps₁
  have hms0 := hms 0
  rw [hmt] at hms0
  have ihms0 := ihms 0
  rw [hmt] at ihms0
  have hm0 := hms0.left
  induction k with
  | zero =>
    obtain ⟨P, F, R, hcf⟩ := nat_caseFnType_zero (E := E) (η := η) (ls := ls) ps₁ ms₁
    have hmin := (ihmins 0 0 γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
    have sm₁ := (sound_aux hE HS₁ (hmins 0 0).left hΓ γ₁ hγ₁).2
    have sm₂ := (sound_aux hE HS₂ (hmins 0 0).left hΓ γ₂ hγ₂).2
    rw [hcf] at hmin sm₁ sm₂
    rw [den_app, den_ctor, natCtor_zero_eq] at sm₁ sm₂
    rw [denH_app, den_ctor, den_ctor, natCtor_zero_eq, natCtor_zero_eq, denH_ctor, hR.ctor]
      at hmin
    have r₁ : natRv₁ M H₁ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) 0 = den E M.M₁ H₁ ν Γ (mins₁ 0 0) γ₁ :=
      hV₁.recZero _ _ _ _ _ _
    have r₂ : natRv₂ M H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) 0 = den E M.M₂ H₂ ν Γ (mins₁ 0 0) γ₂ :=
      hV₂.recZero _ _ _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [r₁]; exact sm₁
    · rw [r₂]; exact sm₂
    · rw [r₁, r₂]; exact hmin
  | succ k ih =>
    obtain ⟨ih₁, ih₂, ihw⟩ := ih
    obtain ⟨T₀, T₁, m, P, F, R, hcf, ⟨P₀', I₀', e₀⟩, e₁, em, eR⟩ :=
      nat_caseFnType_succ (E := E) (η := η) (ls := ls) ps₁ ms₁
    subst e₀ e₁ em
    have hmin := (ihmins 0 1 γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
    have smin₁ := (sound_aux hE HS₁ (hmins 0 1).left hΓ γ₁ hγ₁).2
    have smin₂ := (sound_aux hE HS₂ (hmins 0 1).left hΓ γ₂ hγ₂).2
    have tmin := (hmins 0 1).left
    rw [hcf] at hmin smin₁ smin₂ tmin
    obtain ⟨k0, hk⟩ := Defeq.regular tmin
    obtain ⟨l₁, l₂, hT₀, hB₀, -⟩ := Defeq.forallE_ty_inv hk
    obtain ⟨l₃, l₄, hT₁, hbody, -⟩ := Defeq.forallE_ty_inv hB₀
    have hΓ₀ := hΓ.snoc ⟨_, hT₀⟩
    have hΓ₁ := hΓ₀.snoc ⟨_, hT₁⟩
    -- the predecessor: a member of `Nat`, related by `∅`
    have nm₁ : M.M₁.Mem (natNum H₁ η (fun i => (ls i).eval ν) k)
        (M.M₁.decode (den E M.M₁ H₁ ν Γ (.ind η 0 ls P₀' I₀') γ₁)) := by
      rw [den_ind]; exact hV₁.mem _ _ _ k
    have nm₂ : M.M₂.Mem (natNum H₂ η (fun i => (ls i).eval ν) k)
        (M.M₂.decode (den E M.M₂ H₂ ν Γ (.ind η 0 ls P₀' I₀') γ₂)) := by
      rw [den_ind]; exact hV₂.mem _ _ _ k
    have r₀ : ∅ ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (.ind η 0 ls P₀' I₀') γ₁ γ₂ ρ)
        (natNum H₁ η (fun i => (ls i).eval ν) k) (natNum H₂ η (fun i => (ls i).eval ν) k) := by
      have nm₁' := nm₁
      have nm₂' := nm₂
      rw [den_ind] at nm₁' nm₂'
      rw [denH_ind, hR.ind, witAt_natRelH nm₁' nm₂']
      have h : ∃ k' : Nat, natNum H₁ η (fun i => (ls i).eval ν) k = natNum H₁ η (fun i => (ls i).eval ν) k' ∧
          natNum H₂ η (fun i => (ls i).eval ν) k = natNum H₂ η (fun i => (ls i).eval ν) k' := ⟨k, rfl, rfl⟩
      simp only [h, ↓reduceIte]
      exact ZFSet.mem_singleton.2 rfl
    obtain ⟨⟨z₁, hz₁⟩, hne₁, hzero₁⟩ := wit_step hE hΓ hT₀ hB₀ smin₁ smin₂ hmin nm₁ nm₂ r₀
    have hγ₁' := ctxVal_init.2 ⟨hγ₁, nm₁⟩
    have hγ₂' := ctxVal_init.2 ⟨hγ₂, nm₂⟩
    -- the type of the induction hypothesis: the motive at the predecessor
    have hm0' := Defeq.wk (Expr.ind η 0 ls P₀' I₀') hm0
    have dT₁ : den E M.M₁ H₁ ν (Γ.snoc (.ind η 0 ls P₀' I₀')) (.app (ms₁ 0).wk (.var ⟨n, by omega⟩))
        (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ (natNum H₁ η (fun i => (ls i).eval ν) k)) =
        M.M₁.app (den E M.M₁ H₁ ν Γ (ms₁ 0) γ₁) (natNum H₁ η (fun i => (ls i).eval ν) k) := by
      rw [den_app, den_wk hE hΓ ⟨_, hT₀⟩ hm0, den_var, snoc_at_n]
    have dT₂ : den E M.M₂ H₂ ν (Γ.snoc (.ind η 0 ls P₀' I₀')) (.app (ms₁ 0).wk (.var ⟨n, by omega⟩))
        (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ (natNum H₂ η (fun i => (ls i).eval ν) k)) =
        M.M₂.app (den E M.M₂ H₂ ν Γ (ms₁ 0) γ₂) (natNum H₂ η (fun i => (ls i).eval ν) k) := by
      rw [den_app, den_wk hE hΓ ⟨_, hT₀⟩ hm0, den_var, snoc_at_n]
    have dHT : denH E M H₁ H₂ HR ν (Γ.snoc (.ind η 0 ls P₀' I₀')) (.app (ms₁ 0).wk (.var ⟨n, by omega⟩))
        (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ (natNum H₁ η (fun i => (ls i).eval ν) k))
        (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ (natNum H₂ η (fun i => (ls i).eval ν) k))
        (Fin.snoc (α := fun _ => ZFSet.{w}) ρ ∅) =
        Aczel.app (Aczel.app (Aczel.app (denH E M H₁ H₂ HR ν Γ (ms₁ 0) γ₁ γ₂ ρ)
          (M.code₁ (natNum H₁ η (fun i => (ls i).eval ν) k))) (M.code₂ (natNum H₂ η (fun i => (ls i).eval ν) k))) ∅ := by
      rw [denH_app, denH_wk hE hΓ ⟨_, hT₀⟩ hm0, den_var, den_var, denH_var, snoc_at_n, snoc_at_n,
        snoc_at_n]
    have hx₁ : M.M₁.Mem (natRv₁ M H₁ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)
        (M.M₁.decode (den E M.M₁ H₁ ν (Γ.snoc (.ind η 0 ls P₀' I₀'))
          (.app (ms₁ 0).wk (.var ⟨n, by omega⟩))
          (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ (natNum H₁ η (fun i => (ls i).eval ν) k)))) := by
      rw [dT₁]; exact ih₁
    have hx₂ : M.M₂.Mem (natRv₂ M H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)
        (M.M₂.decode (den E M.M₂ H₂ ν (Γ.snoc (.ind η 0 ls P₀' I₀'))
          (.app (ms₁ 0).wk (.var ⟨n, by omega⟩))
          (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ (natNum H₂ η (fun i => (ls i).eval ν) k)))) := by
      rw [dT₂]; exact ih₂
    have hr₁ : natRecW M H₁ H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k ∈
        M.witAt (denH E M H₁ H₂ HR ν (Γ.snoc (.ind η 0 ls P₀' I₀'))
          (.app (ms₁ 0).wk (.var ⟨n, by omega⟩))
          (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ (natNum H₁ η (fun i => (ls i).eval ν) k))
          (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ (natNum H₂ η (fun i => (ls i).eval ν) k))
          (Fin.snoc (α := fun _ => ZFSet.{w}) ρ ∅))
        (natRv₁ M H₁ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k) (natRv₂ M H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k) := by
      rw [dHT]; exact ihw
    have sf₁ := mem_app_of_mem hE HS₁ hΓ₀ hB₀ hγ₁ smin₁ nm₁
    have sf₂ := mem_app_of_mem hE HS₂ hΓ₀ hB₀ hγ₂ smin₂ nm₂
    -- the body at the predecessor and the recursor: the motive at the successor
    have dB₁ : den E M.M₁ H₁ ν ((Γ.snoc (.ind η 0 ls P₀' I₀')).snoc (.app (ms₁ 0).wk (.var ⟨n, by omega⟩))) (.app (ms₁ 0).wk.wk (.ctor η 0 1 ls P F R)) (Fin.snoc (α := fun _ => M.M₁.Obj) (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ (natNum H₁ η (fun i => (ls i).eval ν) k)) (natRv₁ M H₁ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)) =
        M.M₁.app (den E M.M₁ H₁ ν Γ (ms₁ 0) γ₁) (natNum H₁ η (fun i => (ls i).eval ν) (k + 1)) := by
      rw [den_app, den_ctor, natCtor_succ_eq, eR, den_var, snoc2_at_n,
        den_wk hE hΓ₀ ⟨_, hT₁⟩ hm0', den_wk hE hΓ ⟨_, hT₀⟩ hm0]
      rfl
    have dB₂ : den E M.M₂ H₂ ν ((Γ.snoc (.ind η 0 ls P₀' I₀')).snoc (.app (ms₁ 0).wk (.var ⟨n, by omega⟩))) (.app (ms₁ 0).wk.wk (.ctor η 0 1 ls P F R)) (Fin.snoc (α := fun _ => M.M₂.Obj) (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ (natNum H₂ η (fun i => (ls i).eval ν) k)) (natRv₂ M H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)) =
        M.M₂.app (den E M.M₂ H₂ ν Γ (ms₁ 0) γ₂) (natNum H₂ η (fun i => (ls i).eval ν) (k + 1)) := by
      rw [den_app, den_ctor, natCtor_succ_eq, eR, den_var, snoc2_at_n,
        den_wk hE hΓ₀ ⟨_, hT₁⟩ hm0', den_wk hE hΓ ⟨_, hT₀⟩ hm0]
      rfl
    have dHB : denH E M H₁ H₂ HR ν ((Γ.snoc (.ind η 0 ls P₀' I₀')).snoc (.app (ms₁ 0).wk (.var ⟨n, by omega⟩))) (.app (ms₁ 0).wk.wk (.ctor η 0 1 ls P F R)) (Fin.snoc (α := fun _ => M.M₁.Obj) (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ (natNum H₁ η (fun i => (ls i).eval ν) k)) (natRv₁ M H₁ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)) (Fin.snoc (α := fun _ => M.M₂.Obj) (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ (natNum H₂ η (fun i => (ls i).eval ν) k)) (natRv₂ M H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)) (Fin.snoc (α := fun _ => ZFSet.{w}) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ ∅) (natRecW M H₁ H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)) =
        Aczel.app (Aczel.app (Aczel.app (denH E M H₁ H₂ HR ν Γ (ms₁ 0) γ₁ γ₂ ρ)
          (M.code₁ (natNum H₁ η (fun i => (ls i).eval ν) (k + 1)))) (M.code₂ (natNum H₂ η (fun i => (ls i).eval ν) (k + 1)))) ∅ := by
      rw [denH_app, den_ctor, den_ctor, natCtor_succ_eq, natCtor_succ_eq, eR, den_var, den_var,
        snoc2_at_n, snoc2_at_n, denH_ctor, hR.ctor, denH_wk hE hΓ₀ ⟨_, hT₁⟩ hm0',
        denH_wk hE hΓ ⟨_, hT₀⟩ hm0]
      rfl
    -- the recursor at the successor
    have rs₁ : natRv₁ M H₁ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) (k + 1) = M.M₁.app (M.M₁.app (den E M.M₁ H₁ ν Γ (mins₁ 0 1) γ₁)
        (natNum H₁ η (fun i => (ls i).eval ν) k)) (natRv₁ M H₁ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k) := hV₁.recSucc _ _ _ _ _ _ k
    have rs₂ : natRv₂ M H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) (k + 1) = M.M₂.app (M.M₂.app (den E M.M₂ H₂ ν Γ (mins₁ 0 1) γ₂)
        (natNum H₂ η (fun i => (ls i).eval ν) k)) (natRv₂ M H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k) := hV₂.recSucc _ _ _ _ _ _ k
    have mem₁ := mem_app_of_mem hE HS₁ hΓ₁ hbody hγ₁' sf₁ hx₁
    have mem₂ := mem_app_of_mem hE HS₂ hΓ₁ hbody hγ₂' sf₂ hx₂
    rw [dB₁] at mem₁
    rw [dB₂] at mem₂
    -- the levels
    have hγ₁'' := ctxVal_init.2 ⟨hγ₁', hx₁⟩
    have L4 := decode_level hE HS₁ hΓ₁ hbody hγ₁''
    rw [dB₁] at L4
    obtain ⟨ma₁, -, adm⟩ := nat_motive_app hE HS₁ HS₂ hR hV₁ hV₂ hΓ hms0 ihms0 hγ₁ hγ₂ hρ (k + 1)
    have Lm := level_of_mem_univ ma₁
    have e4l : l₄.eval ν = l.eval ν := by rw [← L4, Lm]
    have L2 := decode_level hE HS₁ hΓ₀ hB₀ hγ₁'
    have LF := decode_level_forallE (N := M.M₁) (HN := H₁) (ν := ν) hE hΓ₁ hbody
      (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ (natNum H₁ η (fun i => (ls i).eval ν) k))
    refine ⟨?_, ?_, ?_⟩
    · rw [rs₁]; exact mem₁
    · rw [rs₂]; exact mem₂
    rw [rs₁, rs₂]
    show Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app
      (denH E M H₁ H₂ HR ν Γ (mins₁ 0 1) γ₁ γ₂ ρ)
      (M.code₁ (natNum H₁ η (fun i => (ls i).eval ν) k))) (M.code₂ (natNum H₂ η (fun i => (ls i).eval ν) k))) ∅)
      (M.code₁ (natRv₁ M H₁ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)))
      (M.code₂ (natRv₂ M H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k)))
      (natRecW M H₁ H₂ η (fun i => (ls i).eval ν) (l.eval ν) (fun p => trip E M H₁ H₂ ν Γ (ps₁ p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ p) γ₁ γ₂ ρ)) (fun t => trip E M H₁ H₂ ν Γ (ms₁ t) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ms₁ t) γ₁ γ₂ ρ)) (fun t c => trip E M H₁ H₂ ν Γ (mins₁ t c) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (mins₁ t c) γ₁ γ₂ ρ)) (fun i => trip E M H₁ H₂ ν Γ (is₁ i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ i) γ₁ γ₂ ρ)) k) ∈ _
    by_cases h4 : l₄.eval ν = 0
    · have h2 : l₂.eval ν = 0 := by rw [← L2, LF]; exact imax_eq_zero_iff.2 h4
      have hl : l.eval ν = 0 := by rw [← e4l]; exact h4
      rw [hzero₁ h2]
      simp only [Aczel.app_empty]
      obtain ⟨⟨z₂, hz₂⟩, -, -⟩ := wit_step hE hΓ₀ hT₁ hbody sf₁ sf₂ hz₁ hx₁ hx₂ hr₁
      rw [dHB] at hz₂
      have h0 := prop_wit_eq_empty L hl adm hz₂
      rwa [h0] at hz₂
    · have h2 : l₂.eval ν ≠ 0 := fun h => h4 (imax_eq_zero_iff.1 (by rw [← LF, L2]; exact h))
      obtain ⟨-, hne₂, -⟩ := wit_step hE hΓ₀ hT₁ hbody sf₁ sf₂ (hne₁ h2) hx₁ hx₂ hr₁
      have h := hne₂ h4
      rw [dHB] at h
      exact h

include hE HS₁ HS₂ hR in
/-- The recursor: its witness is `natRecW` at the numeral of the major premise. -/
theorem natRule_recr (L : HLawsS M) (hV₁ : NatValid H₁ η) (hV₂ : NatValid H₂ η)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Nat.sig.nsorts} {ls : Fin Nat.sig.nlevels → Level ℓ}
    {l : Level ℓ} {ps₁ ps₂ : Fin Nat.sig.nparams → Expr ζ ℓ n}
    {ms₁ ms₂ : Fin Nat.sig.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Expr ζ ℓ n}
    {is₁ is₂ : Fin (Nat.sig.nindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hms : ∀ t, E[Γ] ⊢ ms₁ t ≡ ms₂ t : (E.get η).block.motiveType η ls ps₁ l t)
    (hmins : ∀ t c, E[Γ] ⊢ mins₁ t c ≡ mins₂ t c : (E.get η).block.caseFnType η ls ps₁ ms₁ t c)
    (hmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁)
    (ihms : ∀ t, HSound E M H₁ H₂ HR ν Γ (ms₁ t) (ms₂ t) ((E.get η).block.motiveType η ls ps₁ l t))
    (ihmins : ∀ t c, HSound E M H₁ H₂ HR ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c))
    (ihmaj : HSound E M H₁ H₂ HR ν Γ maj₁ maj₂ (.ind η s ls ps₁ is₁)) :
    HSound E M H₁ H₂ HR ν Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  classical
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sM₁ := sound_aux hE HS₁ hmaj hΓ γ₁ hγ₁
  have sM₂ := sound_aux hE HS₂ hmaj hΓ γ₂ hγ₂
  refine ⟨?_, ?_⟩
  · rw [denH_recr, denH_recr]
    congr 1
    · funext p
      exact p.elim0
    · funext t
      simp only [trip]
      rw [(sound_aux hE HS₁ (hms t) hΓ γ₁ hγ₁).1, (sound_aux hE HS₂ (hms t) hΓ γ₂ hγ₂).1,
        (ihms t γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1]
    · funext t c
      simp only [trip]
      rw [(sound_aux hE HS₁ (hmins t c) hΓ γ₁ hγ₁).1, (sound_aux hE HS₂ (hmins t c) hΓ γ₂ hγ₂).1,
        (ihmins t c γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1]
    · funext i
      exact i.elim0
    · simp only [trip]
      rw [sM₁.1, sM₂.1, (ihmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1]
  -- the major premise: the values of a numeral, with the witness `∅`
  have mm₁ := sM₁.2
  have mm₂ := sM₂.2
  rw [den_ind] at mm₁ mm₂
  have wm := (ihmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  rw [denH_ind, hR.ind, witAt_natRelH mm₁ mm₂] at wm
  have hc : ∃ k : Nat, den E M.M₁ H₁ ν Γ maj₁ γ₁ = natNum H₁ η (fun i => (ls i).eval ν) k ∧
      den E M.M₂ H₂ ν Γ maj₁ γ₂ = natNum H₂ η (fun i => (ls i).eval ν) k := by
    by_contra hne
    simp only [hne, ↓reduceIte] at wm
    exact ZFSet.notMem_empty _ wm
  simp only [hc, ↓reduceIte] at wm
  have hw : denH E M H₁ H₂ HR ν Γ maj₁ γ₁ γ₂ ρ = ∅ := ZFSet.mem_singleton.1 wm
  obtain ⟨k, e₁, e₂⟩ := hc
  rw [denH_recr, hR.recr, natRecH_eq hV₁ e₁ e₂]
  obtain ⟨-, -, key⟩ := natRecW_spec hE HS₁ HS₂ hR L hV₁ hV₂ hΓ hms hmins ihms ihmins hγ₁ hγ₂ hρ k
  have r₁ : den E M.M₁ H₁ ν Γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁) γ₁ =
      H₁.recr η 0 (fun i => (ls i).eval ν) (l.eval ν) (fun p => den E M.M₁ H₁ ν Γ (ps₁ p) γ₁)
        (fun t => den E M.M₁ H₁ ν Γ (ms₁ t) γ₁) (fun t c => den E M.M₁ H₁ ν Γ (mins₁ t c) γ₁)
        (fun i => den E M.M₁ H₁ ν Γ (is₁ i) γ₁) (natNum H₁ η (fun i => (ls i).eval ν) k) := by
    rw [den_recr, e₁]
  have r₂ : den E M.M₂ H₂ ν Γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁) γ₂ =
      H₂.recr η 0 (fun i => (ls i).eval ν) (l.eval ν) (fun p => den E M.M₂ H₂ ν Γ (ps₁ p) γ₂)
        (fun t => den E M.M₂ H₂ ν Γ (ms₁ t) γ₂) (fun t c => den E M.M₂ H₂ ν Γ (mins₁ t c) γ₂)
        (fun i => den E M.M₂ H₂ ν Γ (is₁ i) γ₂) (natNum H₂ η (fun i => (ls i).eval ν) k) := by
    rw [den_recr, e₂]
  rw [r₁, r₂]
  convert key using 2
  show denH E M H₁ H₂ HR ν Γ (.app (ms₁ 0) maj₁) γ₁ γ₂ ρ = _
  rw [denH_app, hw, e₁, e₂]

include hE HS₁ HS₂ hR in
/-- `ι`. -/
theorem natRule_iota (hV₁ : NatValid H₁ η) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {s : Fin Nat.sig.nsorts}
    {c : Fin (Nat.sig.nctors s)} {ls : Fin Nat.sig.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin Nat.sig.nparams → Expr ζ ℓ n} {ms : Fin Nat.sig.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Expr ζ ℓ n}
    {fds : Fin (Nat.sig.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (Nat.sig.ctors s c).nrecFields → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hra : (E.get η).block.LargeElim)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t)
    (hmins : ∀ t c, E[Γ] ⊢ mins t c : (E.get η).block.caseFnType η ls ps ms t c)
    (hfds : ∀ f, E[Γ] ⊢ fds f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))
    (hrec : ∀ f, E[Γ] ⊢ recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))
    (hty : E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort u)
    (hl : E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds)
    (hr : E[Γ] ⊢ (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds)
    (ihrecs : ∀ f, HSound E M H₁ H₂ HR ν Γ (recFds f) (recFds f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)))
    (ihr : HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds)) :
    HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) := by
  classical
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hd := Defeq.iota hra hps hms hmins hfds hrec hty hl hr
  have s₁ := sound_aux hE HS₁ hd hΓ γ₁ hγ₁
  have s₂ := sound_aux hE HS₂ hd hΓ γ₂ hγ₂
  have heqH : denH E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins 0 c fds recFds)
      γ₁ γ₂ ρ = denH E M H₁ H₂ HR ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins 0 c fds recFds)
      γ₁ γ₂ ρ := by
    show denH E M H₁ H₂ HR ν Γ (.recr η 0 ls u ps ms mins _ (.ctor η 0 c ls ps fds recFds)) γ₁ γ₂ ρ
      = _
    rw [denH_recr, hR.recr]
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hc with rfl | rfl
    · rw [nat_iotaRhs_zero, natRecH_eq hV₁ (k := 0) (by simp only [den_ctor, natCtor_zero_eq])
        (by simp only [den_ctor, natCtor_zero_eq])]
      rfl
    · -- the recursive field: a numeral
      obtain ⟨P', I', hty'⟩ := nat_recType (E := E) (η := η) (ls := ls) ps (Fin.append ps fds)
      have hr0 := hrec 0
      have ihr0 := ihrecs 0
      rw [hty'] at hr0 ihr0
      have mr₁ := (sound_aux hE HS₁ hr0 hΓ γ₁ hγ₁).2
      have mr₂ := (sound_aux hE HS₂ hr0 hΓ γ₂ hγ₂).2
      rw [den_ind] at mr₁ mr₂
      have wr := (ihr0 γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
      rw [denH_ind, hR.ind, witAt_natRelH mr₁ mr₂] at wr
      have hk : ∃ k : Nat, den E M.M₁ H₁ ν Γ (recFds 0) γ₁ = natNum H₁ η (fun i => (ls i).eval ν) k ∧
          den E M.M₂ H₂ ν Γ (recFds 0) γ₂ = natNum H₂ η (fun i => (ls i).eval ν) k := by
        by_contra hne
        simp only [hne, ↓reduceIte] at wr
        exact ZFSet.notMem_empty _ wr
      simp only [hk, ↓reduceIte] at wr
      have hw : denH E M H₁ H₂ HR ν Γ (recFds 0) γ₁ γ₂ ρ = ∅ := ZFSet.mem_singleton.1 wr
      obtain ⟨k, e₁, e₂⟩ := hk
      rw [natRecH_eq hV₁ (k := k + 1)
        (by simp only [den_ctor, natCtor_succ_eq, e₁]; rfl)
        (by simp only [den_ctor, natCtor_succ_eq, e₂]; rfl)]
      obtain ⟨P, I, hrhs⟩ := nat_iotaRhs_succ (E := E) (η := η) (ls := ls) (u := u) ps ms mins fds
        recFds
      rw [hrhs, denH_app, denH_app, den_recr, den_recr, denH_recr, hR.recr,
        natRecH_eq hV₁ (k := k) e₁ e₂,
        hw, e₁, e₂]
      have eP : (fun p => trip E M H₁ H₂ ν Γ (P p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (P p) γ₁ γ₂ ρ)) =
          (fun p => trip E M H₁ H₂ ν Γ (ps p) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps p) γ₁ γ₂ ρ)) :=
        funext fun p => p.elim0
      have eI : (fun i => trip E M H₁ H₂ ν Γ (I i) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (I i) γ₁ γ₂ ρ)) =
          (fun i => trip E M H₁ H₂ ν Γ (((E.get η).block.ctors 0 1).targetIndex ls ps fds i) γ₁ γ₂
            (denH E M H₁ H₂ HR ν Γ (((E.get η).block.ctors 0 1).targetIndex ls ps fds i)
              γ₁ γ₂ ρ)) :=
        funext fun i => i.elim0
      have eP₁ : (fun p => den E M.M₁ H₁ ν Γ (P p) γ₁) = (fun p => den E M.M₁ H₁ ν Γ (ps p) γ₁) :=
        funext fun p => p.elim0
      have eP₂ : (fun p => den E M.M₂ H₂ ν Γ (P p) γ₂) = (fun p => den E M.M₂ H₂ ν Γ (ps p) γ₂) :=
        funext fun p => p.elim0
      have eI₁ : (fun i => den E M.M₁ H₁ ν Γ (I i) γ₁) = (fun i => den E M.M₁ H₁ ν Γ
          (((E.get η).block.ctors 0 1).targetIndex ls ps fds i) γ₁) := funext fun i => i.elim0
      have eI₂ : (fun i => den E M.M₂ H₂ ν Γ (I i) γ₂) = (fun i => den E M.M₂ H₂ ν Γ
          (((E.get η).block.ctors 0 1).targetIndex ls ps fds i) γ₂) := funext fun i => i.elim0
      rw [eP, eI, eP₁, eP₂, eI₁, eI₂]
      rfl
  refine ⟨heqH, ?_⟩
  rw [heqH, s₁.1, s₂.1]
  exact (ihr γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

end Rules

/-- **The relational rules of a `Nat` block** (`Nat`). -/
theorem hindRulesAt_nat {η : Head ζ (.inductive Nat.sig)} (hE : EnvWF E)
    (HS₁ : HeadSound E M.M₁ H₁ ν) (HS₂ : HeadSound E M.M₂ H₂ ν) (hR : NatHeadH M H₁ H₂ HR η)
    (L : HLawsS M) (hD : DataFull M)
    (hL : ∀ ls : Fin 0 → Level ℓ, ((E.get η).block.level{ls}).eval ν ≠ 0)
    (hV₁ : NatValid H₁ η) (hV₂ : NatValid H₂ η) :
    HIndRulesAt E M H₁ H₂ HR ν η where
  ind hΓ hps his _ _ := natRule_ind hE HS₁ HS₂ hR hD hL hΓ hps his
  ctor hΓ hps hfds hrec hfl hrl htg _ _ ihrecs _ :=
    natRule_ctor hE HS₁ HS₂ hR hΓ hps hfds hrec hfl hrl htg ihrecs
  recr hΓ _ _ hms hmins _ hmaj _ _ ihms ihmins _ ihmaj _ :=
    natRule_recr hE HS₁ HS₂ hR L hV₁ hV₂ hΓ hms hmins hmaj ihms ihmins ihmaj
  etaStruct := by
    intro n Γ s c ls ps is maj h
    exact absurd ((h.ctor_unique ⟨0, by show (0 : Nat) < 2; omega⟩).trans
      (h.ctor_unique ⟨1, by show (1 : Nat) < 2; omega⟩).symm) (by simp)
  iota hΓ hra hps hms hmins hfds hrec hty hl hr _ _ _ _ ihrecs _ ihr :=
    natRule_iota hE HS₁ HS₂ hR hV₁ hΓ hra hps hms hmins hfds hrec hty hl hr ihrecs ihr

end NaturalModel.HRelStruct
