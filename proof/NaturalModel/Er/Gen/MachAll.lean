import NaturalModel.Er.Gen.MachOpsK

/-!
# The number does not depend on the environment

`KernelNat P e n` speaks of one environment of the declarations `P`. Here it is all of them that are standard (`StdEnv`): the
conclusion of the class theorem is `KernelNatStd`, and two standard environments never give two numbers for one term
(`std_unique`).

The run of the emitted program, its decoding and the checks do not read the environment, with one exception: `youngB` compares the
ages of two constants. The ages are the positions in `P` (`youngB_eq`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof AsmNat
open Metalean (EnvWF Defeq Env Sigs Ctx Head ConstKind)
open EraseProof.ProgModel.Gen
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Tower.Cmp (AxOK axOK_classical towerModels_of_axOK)

universe u

variable {ζ : Sigs}

/-! ## The ages of the constants are the positions in the program -/

/-- The age of a constant that is not part of a block. -/
def posC (B : Binds ζ) (c : Name) : Option ℕ :=
  match B c with
  | some (.const η) => some (headPos η)
  | _ => none

/-- The declaration is an axiom, a definition, a theorem or an opaque constant. -/
def isConstD : ConstantInfo → Bool
  | .axiomInfo _ => true
  | .defnInfo _ => true
  | .thmInfo _ => true
  | .opaqueInfo _ => true
  | .quotInfo _ => false
  | .inductInfo _ => false
  | .ctorInfo _ => false
  | .recInfo _ => false

/-- The position of the first declaration `c`, if it is a constant. -/
def posP : List ConstantInfo → Name → Option ℕ
  | .nil, _ => none
  | ci :: P, c => if ci.name = c then (if isConstD ci then some 0 else none) else (posP P c).map (· + 1)

/-- Two partial positions that order the names in the same way. -/
def SameOrd (f g : Name → Option ℕ) : Prop :=
  (∀ c, (f c).isSome = (g c).isSome) ∧ ∀ c d a b a' b', f c = some a → f d = some b → g c = some a' → g d = some b' →
    (a < b ↔ a' < b')

theorem posC_wk {sig : Metalean.Sig} {B : Binds ζ} {B' : Binds (ζ.snoc sig)} {c : Name} (h : B' c = B.wk c) :
    posC B' c = (posC B c).map (· + 1) := by
  unfold posC
  rw [h]
  unfold Binds.wk
  cases B c with
  | none => rfl
  | some b => cases b <;> rfl

/-- One new constant. -/
theorem SameOrd.one {f g f' g' : Name → Option ℕ} (h : SameOrd f g) (n : Name) (hf : f' n = some 0) (hg : g' n = some 0)
    (hf' : ∀ c, c ≠ n → f' c = (f c).map (· + 1)) (hg' : ∀ c, c ≠ n → g' c = (g c).map (· + 1)) : SameOrd f' g' := by
  refine ⟨fun c => ?_, fun c d a b a' b' h1 h2 h3 h4 => ?_⟩
  · by_cases hc : c = n
    · subst hc; rw [hf, hg]
    · rw [hf' c hc, hg' c hc, Option.isSome_map, Option.isSome_map, h.1 c]
  · by_cases hc : c = n <;> by_cases hd : d = n
    · subst hc; subst hd
      rw [hf] at h1 h2; rw [hg] at h3 h4
      cases h1; cases h2; cases h3; cases h4
      exact Iff.rfl
    · subst hc
      rw [hf] at h1; rw [hg] at h3
      rw [hf' d hd] at h2; rw [hg' d hd] at h4
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h2
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h4
      cases h1; cases h3
      exact ⟨fun _ => Nat.succ_pos _, fun _ => Nat.succ_pos _⟩
    · subst hd
      rw [hf] at h2; rw [hg] at h4
      cases h2; cases h4
      exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
    · rw [hf' c hc] at h1; rw [hf' d hd] at h2; rw [hg' c hc] at h3; rw [hg' d hd] at h4
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h2
      obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h3
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h4
      have := h.2 c d x y x' y' hx hy hx' hy'
      omega

/-- One new block, of `k` declarations. -/
theorem SameOrd.block {f g f' g' : Name → Option ℕ} (h : SameOrd f g) (ns : List Name) (k : ℕ)
    (hf : ∀ c ∈ ns, f' c = none) (hg : ∀ c ∈ ns, g' c = none)
    (hf' : ∀ c, c ∉ ns → f' c = (f c).map (· + 1)) (hg' : ∀ c, c ∉ ns → g' c = (g c).map (· + k)) : SameOrd f' g' := by
  refine ⟨fun c => ?_, fun c d a b a' b' h1 h2 h3 h4 => ?_⟩
  · by_cases hc : c ∈ ns
    · rw [hf c hc, hg c hc]
    · rw [hf' c hc, hg' c hc, Option.isSome_map, Option.isSome_map, h.1 c]
  · have hc : c ∉ ns := fun hc => by rw [hf c hc] at h1; cases h1
    have hd : d ∉ ns := fun hd => by rw [hf d hd] at h2; cases h2
    rw [hf' c hc] at h1; rw [hf' d hd] at h2; rw [hg' c hc] at h3; rw [hg' d hd] at h4
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h3
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h4
    have := h.2 c d x y x' y' hx hy hx' hy'
    omega

/-- A block of declarations that are not constants, in front of a program. -/
theorem posP_append {D P : List ConstantInfo} (hD : ∀ ci ∈ D, isConstD ci = false) (c : Name) :
    (c ∈ D.map (·.name) → posP (D ++ P) c = none) ∧
      (c ∉ D.map (·.name) → posP (D ++ P) c = (posP P c).map (· + D.length)) := by
  induction D with
  | nil => exact ⟨fun h => by simp at h, fun _ => by simp⟩
  | cons x D ih =>
    obtain ⟨i1, i2⟩ := ih fun ci h => hD ci (List.mem_cons_of_mem _ h)
    have hx := hD x List.mem_cons_self
    constructor
    · intro h
      by_cases hn : x.name = c
      · simp [posP, hn, hx]
      · have : c ∈ D.map (·.name) := by
          rcases List.mem_cons.1 h with h | h
          · exact absurd h.symm hn
          · exact h
        simp [posP, hn, i1 this]
    · intro h
      have hn : x.name ≠ c := fun e => h (e ▸ List.mem_cons_self)
      have h' : c ∉ D.map (·.name) := fun hc => h (List.mem_cons_of_mem _ hc)
      show (if x.name = c then _ else (posP (D ++ P) c).map (· + 1)) = _
      rw [ite_eq_right hn, i2 h', Option.map_map]
      congr 1

/-- **The ages of the constants of an environment of `P` are their positions in `P`.** -/
theorem sameOrd {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (h : ProgEnv P ζ E B) : SameOrd (posC B) (posP P) := by
  induction h with
  | nil => exact ⟨fun _ => rfl, fun _ _ _ _ _ _ h => by cases h⟩
  | @«axiom» _ _ _ _ v _ _ _ _ _ _ ih | @defn _ _ _ _ v _ _ _ _ _ _ _ _ _ ih
  | @thm _ _ _ _ v _ _ _ _ _ _ _ _ ih | @«opaque» _ _ _ _ v _ _ _ _ _ _ _ _ _ _ ih =>
    refine ih.one v.name (by simp [posC, Binds.set, headPos]) ?_ (fun c hc => posC_wk (by simp [Binds.set, hc])) fun c hc => ?_
    · show (if v.name = v.name then _ else _) = _
      rw [ite_eq_left rfl]; rfl
    · show (if v.name = c then _ else _) = _
      rw [ite_eq_right (Ne.symm hc)]
  | @induct _ _ _ _ _ _ B' _ Is Cs Rs _ _ _ _ _ hext hblk _ ih =>
    have hD : ∀ ci ∈ IndBlock.decls Is Cs Rs, isConstD ci = false := fun ci hci => by
      rcases IndBlock.mem_decls hci with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    refine ih.block ((IndBlock.decls Is Cs Rs).map (·.name)) (IndBlock.decls Is Cs Rs).length (fun c hc => ?_)
      (fun c hc => (posP_append hD c).1 hc) (fun c hc => posC_wk (hext c hc)) fun c hc => (posP_append hD c).2 hc
    obtain ⟨ci, hci, rfl⟩ := List.mem_map.1 hc
    rcases IndBlock.mem_decls hci with ⟨s, rfl⟩ | ⟨s, k, rfl⟩ | ⟨s, rfl⟩
    · have := (hblk.recr s).2.1
      unfold posC; rw [show (ConstantInfo.recInfo (Rs s)).name = (Rs s).name from rfl, this]
    · have := (hblk.ctor s k).1
      unfold posC; rw [show (ConstantInfo.ctorInfo (Cs s k)).name = (Cs s k).name from rfl, this]
    · have := (hblk.ind s).1
      unfold posC; rw [show (ConstantInfo.inductInfo (Is s)).name = (Is s).name from rfl, this]
  | @quot _ _ _ _ _ qs B' _ _ _ _ _ hext hq ih =>
    have hD : ∀ ci ∈ qs.reverse.map ConstantInfo.quotInfo, isConstD ci = false := fun ci hci => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hci; rfl
    have hm : ∀ c, c ∈ (qs.reverse.map ConstantInfo.quotInfo).map (·.name) ↔ c ∈ qs.map (·.name) := fun c => by
      rw [quot_names_reverse, List.mem_reverse]
    refine ih.block (qs.map (·.name)) (qs.reverse.map ConstantInfo.quotInfo).length (fun c hc => ?_)
      (fun c hc => (posP_append hD c).1 ((hm c).2 hc)) (fun c hc => posC_wk (hext c hc))
      fun c hc => (posP_append hD c).2 fun h => hc ((hm c).1 h)
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hc
    unfold posC; rw [(hq q hq').1]

theorem youngB_pos (B : Binds ζ) (c : Name) :
    youngB B c = match posC B c, posC B ``Nat.add with
      | some a, some b => decide (a < b)
      | _, _ => false := by
  unfold youngB posC
  cases B c with
  | none => rfl
  | some x => cases B ``Nat.add with
    | none => cases x <;> rfl
    | some y => cases x <;> cases y <;> rfl

/-- The check of the ages gives the same answer in every environment of `P`. -/
theorem youngB_eq {ζ' : Sigs} {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {E' : Env ζ'} {B' : Binds ζ'}
    (h : ProgEnv P ζ E B) (h' : ProgEnv P ζ' E' B') : youngB B = youngB B' := by
  have key : ∀ {ζ₀ : Sigs} {E₀ : Env ζ₀} {B₀ : Binds ζ₀}, ProgEnv P ζ₀ E₀ B₀ → ∀ c,
      youngB B₀ c = match posP P c, posP P ``Nat.add with
        | some a, some b => decide (a < b)
        | _, _ => false := by
    intro ζ₀ E₀ B₀ h₀ c
    obtain ⟨s, o⟩ := sameOrd h₀
    have s1 := s c
    have s2 := s ``Nat.add
    have o := o c ``Nat.add
    rw [youngB_pos]
    revert s1 s2 o
    generalize posC B₀ c = x
    generalize posC B₀ ``Nat.add = y
    generalize posP P c = x'
    generalize posP P ``Nat.add = y'
    intro s1 s2 o
    cases x <;> cases x' <;> cases y <;> cases y' <;>
      first
      | rfl
      | exact absurd s1 Bool.false_ne_true
      | exact absurd s1.symm Bool.false_ne_true
      | exact absurd s2 Bool.false_ne_true
      | exact absurd s2.symm Bool.false_ne_true
      | exact decide_eq_decide.2 (o _ _ _ _ rfl rfl rfl rfl)
  funext c
  rw [key h c, key h' c]

/-! ## The standard environments -/

/-- **A standard environment of the program `P`**: it is well-typed, `Nat` and `Eq` are the types of Lean, each axiom is justified
(`AxOK`): it is one of `Quot.sound`, `propext`, `Classical.choice`, or its type has an element in an extension by such axioms. The kernel
computes the operations on `Nat`. So the environment can have axioms that are not classical, but no false one: it has a set model. The
types of the axioms count up to conversion (`AxExt.conv`), and the blocks `Iff` and `Nonempty` do not have to be literally those of the
classical environment. `Eq` and `Nat` do (`eq`, `block`), but this is no restriction: both hold in every well-typed
environment of a program that declares `Quot` and `Nat : Type` (`stdEnv_of` in `StdOf.lean`). The conditions `ax` and `ops` are not
derived from `prog` and `wf`. -/
structure StdEnv (P : List ConstantInfo) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) : Prop where
  prog : ProgEnv P ζ E B
  wf : EnvWF E
  eq : EqOK E B
  ax : AxOK E
  nat : B ``Nat = some (.ind ηN 0)
  block : (E.get ηN).block = nBlock
  ops : OpsSound E B

/-- The numeral `j` is equal to the closed term `e : Nat` in the environment, by computation or by a proof of the equation. -/
def EqNum (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (e : Lean.Expr) (j : ℕ) : Prop :=
  ∃ t : Metalean.Expr ζ 0 0, TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧
    (E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN ∨ ProvEq E ηN t j)

/-- **`n` is the number of the closed term `e : Nat` in every standard environment of `P`.**

* `typed`: there is a standard environment in which `e` has the type `Nat`;
* `uniq`: in every standard environment each numeral that is equal to `e`, by computation or by a proof, is `n`;
* `model`: every standard environment has a set model in which `e` has the value `n`.

`typed` and `uniq` alone hold for every `n` if no numeral is equal to `e`. `model` does not need a numeral that is equal to `e`, but
it speaks of one model for each environment: it says that `e = n` cannot be refuted, not that it has a proof. That a numeral is equal
to `e` is `HasNum` (`MachNum.lean`), which is computed. -/
structure KernelNatStd (P : List ConstantInfo) (e : Lean.Expr) (n : ℕ) : Prop where
  typed : ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
    StdEnv P E B ηN ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN
  uniq : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN → ∀ j : ℕ, EqNum E B ηN e j → j = n
  model : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
    ∀ {t : Metalean.Expr ζ 0 0}, TrM E B .nil .nil .nil e t → E[.nil] ⊢ t : mN ηN →
      ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, N.val t = N.val (natLitM ηN n)

/-- `KernelNatStd` is stronger than `KernelNat`. -/
theorem KernelNatStd.toKernelNat {P : List ConstantInfo} {e : Lean.Expr} {n : ℕ} (h : KernelNatStd.{u} P e n) :
    KernelNat P e n := by
  obtain ⟨⟨ζ, E, B, ηN, t, S, h1, h2⟩, h3, -⟩ := h
  exact ⟨ζ, E, B, ηN, t, S.prog, S.wf, S.nat, h1, h2, fun j hj => h3 S j ⟨t, h1, h2, .inl hj⟩,
    fun j hj => h3 S j ⟨t, h1, h2, .inr hj⟩⟩

/-- **Two standard environments do not give two numbers for one term.** -/
theorem KernelNatStd.unique {P : List ConstantInfo} {e : Lean.Expr} {n : ℕ} (h : KernelNatStd.{u} P e n)
    {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {B₁ : Binds ζ₁} {η₁ : Head ζ₁ (.inductive nSig)} {E₂ : Env ζ₂} {B₂ : Binds ζ₂}
    {η₂ : Head ζ₂ (.inductive nSig)} (S₁ : StdEnv P E₁ B₁ η₁) (S₂ : StdEnv P E₂ B₂ η₂) {i j : ℕ}
    (hi : EqNum E₁ B₁ η₁ e i) (hj : EqNum E₂ B₂ η₂ e j) : i = j :=
  (h.uniq S₁ i hi).trans (h.uniq S₂ j hj).symm

/-! ## The class -/

/-- **The number of a program of the class is the number of its main term in every standard environment.** -/
theorem runs_of_acceptAllM_std {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {chk : ∀ {P : List ConstantInfo}, GEnv P → Bool}
    (hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsSound g.E g.B)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations}
    {tb : LBTerm} (h : acceptAllM chk k P view cfg e = .ok (lenv, tb)) :
    (∃ decls, runM view cfg e = some (decls, lenv, tb)) ∧ ∃ n : ℕ, EvM lenv tb (enc n) ∧ KernelNatStd.{u} P e n := by
  unfold acceptAllM at h
  split at h
  · cases h
  rename_i g _
  split at h
  · cases h
  rename_i p _
  split at h
  case isFalse => cases h
  rename_i hQ
  split at h
  case isFalse => cases h
  rename_i hct
  split at h
  case isFalse => cases h
  rename_i had
  split at h
  case isFalse => cases h
  rename_i hck
  split at h
  · cases h
  rename_i q _
  split at h
  · cases h
  rename_i o _
  simp only [Except.ok.injEq] at h
  obtain ⟨o, ho⟩ := o
  subst h
  obtain ⟨decls, ds, lu, ub, S₀, sws, hrun, hsub, EU, hub, hcl, h3, h4, h5⟩ := ho
  have S : StdEnv P g.E g.B q.1.1 := ⟨g.henv, g.hwf, eqOK_of_B hQ, axOK_classical.of_forall p.1 p.2, q.2.1, q.2.2.1, hchk g hck⟩
  have key : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
      ∀ {t : Metalean.Expr ζ 0 0}, TrM E B .nil .nil .nil e t → E[.nil] ⊢ t : mN ηN →
      ∃ n : ℕ, EvM lenv tb (enc n) ∧
        (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ (∀ j : ℕ, ProvEq E ηN t j → j = n) ∧
          ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, N.val t = N.val (natLitM ηN n) := by
    intro ζ E B ηN S' t ht hty
    have had' : (B ``Nat.add).isSome = true := by
      have hmem := g.henv.bound (c := ``Nat.add) (by intro h0; rw [h0] at had; cases had)
      cases hf : findDecl P ``Nat.add with
      | none => exact absurd hmem (not_mem_of_findDecl_none hf)
      | some ci =>
        obtain ⟨b, hb, -⟩ := S'.prog.lookup S'.wf hf
        rw [hb]; rfl
    exact program_value_model hm hi EU S'.prog S'.wf S'.eq (towerModels_of_axOK hm hi S'.ax S'.wf) S'.nat S'.block hct S'.ops had' hsub h3 h4 ht hty hub hcl
      (youngB_eq g.henv S'.prog ▸ h5)
  obtain ⟨n, hn, -⟩ := key S q.2.2.2.1 q.2.2.2.2
  refine ⟨⟨decls, hrun⟩, n, hn, ⟨g.ζ, g.E, g.B, q.1.1, q.1.2, S, q.2.2.2.1, q.2.2.2.2⟩, fun {ζ E B ηN} S' j hj => ?_,
    fun {ζ E B ηN} S' {t} ht hty => ?_⟩
  · obtain ⟨t, ht, hty, hj⟩ := hj
    obtain ⟨n', hn', h6, h7, -⟩ := key S' ht hty
    obtain rfl : n' = n := enc_injective (AsmNat.LBEvalD.deterministic hn'.toD hn.toD)
    exact hj.elim (h6 j) (h7 j)
  · obtain ⟨n', hn', -, -, h8⟩ := key S' ht hty
    obtain rfl : n' = n := enc_injective (AsmNat.LBEvalD.deterministic hn'.toD hn.toD)
    exact h8

/-- `runs_of_inClassK` with every standard environment. -/
theorem runs_of_inClassK_std {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {chk : ∀ {P : List ConstantInfo}, GEnv P → Bool}
    (hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsK g.E g.B)
    {k : Nat} {ns : List Name} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} (h : inClassK chk k ns view cfg e = true) :
    ∃ (lenv : GlobalDeclarations) (tb : LBTerm),
      (∃ decls inl, collectDepsMachine view cfg e = .ok decls ∧ erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl)) ∧
      ∃ n : ℕ, EvM lenv tb (enc n) ∧ KernelNatStd.{u} (classP view ns) e n := by
  unfold inClassK at h
  split at h
  · rename_i q hq
    obtain ⟨⟨decls, hr⟩, h2⟩ := runs_of_acceptAllM_std hm hi (fun g hg => opsChk_snd (hchk g) hg) hq
    obtain ⟨h8, inl, h9⟩ := runM_ok hr
    exact ⟨q.1, q.2, ⟨decls, inl, h8, h9⟩, h2⟩
  · cases h

end NaturalModel.E4.Gen.Mach
