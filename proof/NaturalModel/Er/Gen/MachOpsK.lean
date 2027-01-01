import NaturalModel.Er.Gen.MachProg
import Pipeline.Spec.MachineA
import MetaleanExt.Compat.Checker.Acceleration.Operations

/-!
# The facts on the operations from the kernel's equations

`OpsSound` (`MachProg.lean`) from `OpsK`: the equations on literals (`KernelOpsDefeq`), the comparisons (`DecK`), and the two equations
of `Nat.add` (`AddEqns`). These are the conclusions of the check `kernelOpsB`. The types of the operations are compared here (`opTyB`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof AsmNat
open Metalean (EnvWF Defeq Env Sigs Ctx Head ConstKind Subst)
open EraseProof.Test.NVL (nSig nBlock mN mS mZ)
open Pipeline.Spec (kernelOp? kernelOps KernelOpsDefeq)
open EraseProof.Machine (decApp decV decProp decPf boolE)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen

variable {ζ : Sigs}

/-! ## `a + 1 ≡ Nat.succ a` -/

/-- The context of one number. -/
abbrev cN (ηN : Head ζ (.inductive Metalean.Nat.sig)) : Ctx ζ 0 0 1 := Ctx.nil.snoc (Metalean.Expr.nat ηN)
/-- The context of two numbers. -/
abbrev cNN (ηN : Head ζ (.inductive Metalean.Nat.sig)) : Ctx ζ 0 0 2 := (cN ηN).snoc (Metalean.Expr.nat ηN)

/-- The two equations of `Nat.add` (`AddSchemas` of `EraseProof/MachineEnv/AddBeq.lean`, stated here since that module depends on
another package). -/
structure AddEqns (E : Env ζ) (ηN : Head ζ (.inductive Metalean.Nat.sig)) {kind : ConstKind} (ηOp : Head ζ (.const kind 0)) :
    Prop where
  base : E[cN ηN] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.zero ηN) ≡ .var 0 : Metalean.Expr.nat ηN
  step : E[cNN ηN] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.succ ηN (.var 1)) ≡
      Metalean.Expr.succ ηN (Metalean.Expr.op₂ ηOp (.var 0) (.var 1)) : Metalean.Expr.nat ηN

theorem mN_eq {ηN : Head ζ (.inductive nSig)} {ℓ n : Nat} : (mN ηN : Metalean.Expr ζ ℓ n) = Metalean.Expr.nat ηN := by
  simp only [mN, Metalean.Expr.nat]; congr 1

theorem mS_eq {ηN : Head ζ (.inductive nSig)} {ℓ n : Nat} (a : Metalean.Expr ζ ℓ n) : mS ηN a = Metalean.Expr.succ ηN a := by
  simp only [mS, Metalean.Expr.succ]; congr 1

theorem mZ_eq {ηN : Head ζ (.inductive nSig)} {ℓ n : Nat} : (mZ ηN : Metalean.Expr ζ ℓ n) = Metalean.Expr.zero ηN := by
  simp only [mZ, Metalean.Expr.zero]; congr 1

theorem mN_subst {ηN : Head ζ (.inductive nSig)} {ℓ n m : Nat} (σ : Subst ζ ℓ n m) : (mN ηN).subst σ = mN ηN := by
  simp only [mN, Metalean.Expr.subst]; congr 1 <;> (funext i; exact i.elim0)

theorem mZ_subst {ηN : Head ζ (.inductive nSig)} {ℓ n m : Nat} (σ : Subst ζ ℓ n m) : (mZ ηN).subst σ = mZ ηN := by
  simp only [mZ, Metalean.Expr.subst]; congr 1 <;> (funext i; exact i.elim0)

theorem mS_subst {ηN : Head ζ (.inductive nSig)} {ℓ n m : Nat} (σ : Subst ζ ℓ n m) (a : Metalean.Expr ζ ℓ n) :
    (mS ηN a).subst σ = mS ηN (a.subst σ) := by
  simp only [mS, Metalean.Expr.subst]; congr 1 <;> funext i
  · exact i.elim0
  · exact i.elim0
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

theorem mN_wk {ηN : Head ζ (.inductive nSig)} {ℓ n : Nat} : (mN ηN : Metalean.Expr ζ ℓ n).wk = mN ηN := by
  simp only [mN, Metalean.Expr.wk, Metalean.Expr.wkFrom, Metalean.Expr.rename]
  congr 1 <;> (funext i; exact i.elim0)

theorem cN_get {ηN : Head ζ (.inductive nSig)} (v : Fin 1) : Ctx.get v (cN ηN) = mN ηN := by
  rw [cN, ← mN_eq]
  fin_cases v
  exact mN_wk

theorem cNN_get {ηN : Head ζ (.inductive nSig)} (v : Fin 2) : Ctx.get v (cNN ηN) = mN ηN := by
  rw [cNN, cN, ← mN_eq, ← mN_eq]
  fin_cases v
  · exact (congrArg Metalean.Expr.wk mN_wk).trans mN_wk
  · exact mN_wk

theorem addFact_of_eqns {E : Env ζ} {ηN : Head ζ (.inductive nSig)} (hn : (E.get ηN).block = nBlock) {kind : ConstKind}
    {η : Head ζ (.const kind 0)} (h : AddEqns E ηN η) : AddFact E ηN η := by
  intro n Γ ls a hΓ ha
  obtain rfl : ls = ![] := funext fun i => i.elim0
  have hZ : E[Γ] ⊢ mZ ηN : mN ηN := EraseProof.Test.NVL.mZ_typed hn
  have h1 : E[Γ] ⊢ (![a] : Subst ζ 0 1 n) ⊣ cN ηN := by
    intro v
    rw [cN_get, mN_subst]
    fin_cases v
    exact ha
  have h2 : E[Γ] ⊢ (![a, mZ ηN] : Subst ζ 0 2 n) ⊣ cNN ηN := by
    intro v
    rw [cNN_get, mN_subst]
    fin_cases v
    · exact ha
    · exact hZ
  have e1 := h.base.substitution h1
  have e2 := h.step.substitution h2
  rw [← mN_eq, mN_subst] at e1 e2
  rw [← mZ_eq] at e1
  rw [← mS_eq, ← mS_eq, mS_subst] at e2
  have e1' : E[Γ] ⊢ .app (.app (.const η ![]) a) (mZ ηN) ≡ a : mN ηN := by
    simpa [Metalean.Expr.subst, mZ_subst] using e1
  have e2' : E[Γ] ⊢ .app (.app (.const η ![]) a) (mS ηN (mZ ηN)) ≡ mS ηN (.app (.app (.const η ![]) a) (mZ ηN)) : mN ηN := by
    simpa [Metalean.Expr.subst, mS_subst] using e2
  rw [NaturalModel.Struct3.SK.NT.natLitM_succ, NaturalModel.Struct3.SK.NT.natLitM_zero]
  exact e2'.trans (NaturalModel.Struct3.SK.VN.mS_congr hn e1')

/-! ## The types of the operations -/

/-- The type is that of a function on `k` numbers. -/
def natArB (ηN : Head ζ (.inductive nSig)) : (k : Nat) → {ℓ n : Nat} → Metalean.Expr ζ ℓ n → Bool
  | 0, _, _, _ => true
  | k + 1, _, _, .forallE A D => EnvEq.eqE A (mN ηN) && natArB ηN k D
  | _ + 1, _, _, _ => false

/-- The type is that of a function on `k` numbers, as a proposition. -/
def NatAr (ηN : Head ζ (.inductive nSig)) : (k : Nat) → {ℓ n : Nat} → Metalean.Expr ζ ℓ n → Prop
  | 0, _, _, _ => True
  | k + 1, ℓ, n, T => ∃ D : Metalean.Expr ζ ℓ (n + 1), T = .forallE (mN ηN) D ∧ NatAr ηN k D

theorem natArB_snd {ηN : Head ζ (.inductive nSig)} : ∀ {k ℓ n : Nat} {T : Metalean.Expr ζ ℓ n}, natArB ηN k T = true → NatAr ηN k T
  | 0, _, _, _, _ => trivial
  | k + 1, _, _, T, h => by
    cases T with
    | forallE A D =>
      simp only [natArB, Bool.and_eq_true] at h
      obtain rfl := EnvEq.eqE_sound h.1
      exact ⟨D, rfl, natArB_snd h.2⟩
    | _ => simp [natArB] at h

theorem NatAr.subst {ηN : Head ζ (.inductive nSig)} : ∀ {k ℓ n m : Nat} {T : Metalean.Expr ζ ℓ n} (σ : Subst ζ ℓ n m),
    NatAr ηN k T → NatAr ηN k (T.subst σ)
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, _, _, _, _, σ, ⟨D, h, hD⟩ => by
    subst h
    exact ⟨D.subst σ.lift, by simp [mN_subst], hD.subst _⟩

/-- Every operation of the table that is bound is a function on numbers, without levels. -/
def opTyB (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) : Bool :=
  kernelOps.all fun op => match B op.name with
    | some (.const (nl := nl) η) => nl == 0 && natArB ηN op.ar (E.get η).constType
    | _ => true

theorem app_lits {E : Env ζ} {ηN : Head ζ (.inductive nSig)} (hn : (E.get ηN).block = nBlock) :
    ∀ (xs : List Nat) (f T : Metalean.Expr ζ 0 0), E[.nil] ⊢ f : T → NatAr ηN xs.length T →
      ∃ U, E[.nil] ⊢ f.appList (xs.map (natLitM ηN)) : U
  | .nil, f, T, hf, _ => ⟨T, hf⟩
  | x :: xs, f, T, hf, h => by
    obtain ⟨D, rfl, hD⟩ := h
    exact app_lits hn xs (.app f (natLitM ηN x)) _ (.app hf (NaturalModel.Struct3.SK.NT.natLit_typed hn x)) (hD.subst _)

/-! ## The operations -/

/-- The comparison `c` on literals is its value in the constructor form, and the two other arguments are erasable. -/
structure DecK (E : Env ζ) (B : Binds ζ) (c : Name) : Prop where
  defeq : ∀ {op : NatOp} {x y : Nat} {b : Bool} {t T : Metalean.Expr ζ 0 0}, kernelOp? c = some op →
    op.f (x :: y :: .nil) = .dec b → TrM E B .nil .nil .nil (decApp c (.lit (.natVal x)) (.lit (.natVal y))) t → E[.nil] ⊢ t : T →
    ∃ t', TrM E B .nil .nil .nil (decV c x y b) t' ∧ E[.nil] ⊢ t ≡ t' : T
  prop : ∀ x y : Nat,
    ErasableS E B .nil .nil .nil (decProp c (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y)))
  pf : ∀ x y : Nat, ErasableS E B .nil .nil .nil (decPf c (.lit (.natVal x)) (.lit (.natVal y)))

/-- **What the check `kernelOpsB` says**, in terms that do not depend on the other package. -/
structure OpsK (E : Env ζ) (B : Binds ζ) : Prop where
  eqs : KernelOpsDefeq E B .nil
  dec : ∀ c ∈ decOps', ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), B c = some (.const η) → DecK E B c
  add : ∀ ηN : Head ζ (.inductive nSig), B ``Nat = some (.ind ηN 0) → B ``Nat.add ≠ none →
    ∃ (kind : ConstKind) (η : Head ζ (.const kind 0)), B ``Nat.add = some (.const η) ∧ AddEqns E ηN η

/-- The translation of an application to literals, of any number: the linked kernels have up to five arguments. -/
theorem trM_lits {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}
    (L : ∀ k, TrM E B .nil .nil .nil (.lit (.natVal k)) (natLitM ηN k : Metalean.Expr ζ 0 0)) :
    ∀ (xs : List Nat) (f : Lean.Expr) (t : Metalean.Expr ζ 0 0), ¬ SpecialHead B f → TrM E B .nil .nil .nil f t →
      TrM E B .nil .nil .nil (mkAppN f (xs.map fun x => Lean.Expr.lit (.natVal x)).toArray) (t.appList (xs.map (natLitM ηN)))
  | .nil, _, _, _, h => h
  | x :: xs, f, t, hns, h => by
    have e : mkAppN f ((x :: xs).map fun x => Lean.Expr.lit (.natVal x)).toArray =
        mkAppN (.app f (.lit (.natVal x))) (xs.map fun x => Lean.Expr.lit (.natVal x)).toArray := by simp [mkAppN]; rfl
    rw [e]
    exact trM_lits L xs (.app f (.lit (.natVal x))) _ (fun h => hns h) (.app hns h (L x))

theorem decOps_ar {c : Name} (h : c ∈ decOps') {op : NatOp} (hop : kernelOp? c = some op) : op.ar = 2 := by
  simp only [decOps', List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · have h1 : kernelOp? ``Nat.decEq = some opDecEq := rfl
    cases h1.symm.trans hop; rfl
  · have h1 : kernelOp? ``Nat.decLt = some opDecLt := rfl
    cases h1.symm.trans hop; rfl
  · have h1 : kernelOp? ``Nat.decLe = some opDecLe := rfl
    cases h1.symm.trans hop; rfl

/-- **The facts on the operations.** -/
theorem opsSound_of_K {E : Env ζ} {B : Binds ζ} (hE : EnvWF E) {ηN : Head ζ (.inductive nSig)}
    (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock) {o₀ o₁ : List Nat}
    (h0 : B ``Nat.zero = some (.ctor ηN 0 0 o₀)) (h1 : B ``Nat.succ = some (.ctor ηN 0 1 o₁)) (hty : opTyB E B ηN = true)
    (h : OpsK E B) : OpsSound E B where
  add ηN' hN' hne := by
    rw [hNat] at hN'
    cases hN'
    obtain ⟨kind, η, hB, hA⟩ := h.add ηN hNat hne
    exact ⟨kind, η, hB, addFact_of_eqns hn hA⟩
  ops c op hop := by
    intro kind nl η ls hB ηN' hN' xs hxs
    rw [hNat] at hN'
    cases hN'
    obtain ⟨hmem, rfl⟩ := kernelOp_mem hop
    have hT := List.all_eq_true.1 hty op hmem
    rw [hB] at hT
    simp only [Bool.and_eq_true, beq_iff_eq] at hT
    obtain ⟨rfl, hT⟩ := hT
    -- the application is typed
    obtain ⟨u, hu⟩ := (hE.entryWF η).type
    have hTls : E[.nil] ⊢ (E.get η).constType{ls} : .sort (u{ls}) := by simpa using hu.instLevel ls
    have hc : E[.nil] ⊢ .const η ls : (E.get η).constType{ls}.wkClosed :=
      .constDF (by simpa using hTls.wkClosed (Γ := .nil))
    have hT' : NatAr ηN xs.length ((E.get η).constType{ls}.wkClosed (n := 0)) := by
      have e : (E.get η).constType{ls} = (E.get η).constType := by
        conv_rhs => rw [← Metalean.Expr.instL_param (E.get η).constType]
        congr 1
        funext i; exact i.elim0
      rw [e, hxs]
      exact natArB_snd hT
    obtain ⟨U, hU⟩ := app_lits hn xs _ _ hc hT'
    -- its translation
    have hns : ¬ SpecialHead B (.const op.name .nil) := by
      rintro ⟨c', us', b, h1, h2, h3⟩
      cases h1
      rw [hB] at h2
      cases h2
      cases h3
    have hcs : TrM E B .nil .nil .nil (.const op.name .nil) (.const η ls) := by
      obtain ⟨ls₀, hls₀⟩ : ∃ ls₀, TrLevels (.nil : List Name) .nil 0 = some ls₀ := ⟨_, rfl⟩
      obtain rfl : ls₀ = ls := funext fun i => i.elim0
      exact .const hB hls₀
    have L : ∀ k, TrM E B .nil .nil .nil (.lit (.natVal k)) (natLitM ηN k : Metalean.Expr ζ 0 0) := fun k => .lit hNat h0 h1
    have htr : TrM E B .nil .nil .nil (mkAppN (.const op.name .nil) (xs.map fun x => Lean.Expr.lit (.natVal x)).toArray)
        ((Metalean.Expr.const η ls).appList (xs.map (natLitM ηN))) := trM_lits L xs _ _ hns hcs
    have hin := kernelOp_res op hmem xs hxs
    cases hr : op.f xs with
    | nat n =>
      obtain ⟨t', ht', he⟩ := h.eqs hop hxs (by rw [hr]; rfl) htr hU
      exact ⟨U, t', he, ht'⟩
    | bool b =>
      obtain ⟨t', ht', he⟩ := h.eqs hop hxs (by rw [hr]; rfl) htr hU
      exact ⟨U, t', he, ht'⟩
    | dec b =>
      rw [hr] at hin
      have hd := h.dec _ hin η hB
      match xs, hxs.trans (decOps_ar hin hop) with
      | x :: y :: .nil, _ =>
        obtain ⟨t', ht', he⟩ := hd.defeq hop hr htr hU
        exact ⟨U, t', he, _, _, ht', hd.prop x y, hd.pf x y⟩

/-! ## The class with a check that gives `OpsK` -/

universe u

/-- The types of the operations, the constructors of `Nat`, and the check `chk` of the equations. -/
def opsChk (chk : ∀ {P : List ConstantInfo}, EraseProof.ProgModel.Gen.GEnv P → Bool) {P : List ConstantInfo}
    (g : EraseProof.ProgModel.Gen.GEnv P) : Bool :=
  match natHeadE? g.E g.B with
  | some ⟨η, _⟩ => natCtorsB P && opTyB g.E g.B η && chk g
  | none => false

theorem opsChk_snd {chk : ∀ {P : List ConstantInfo}, EraseProof.ProgModel.Gen.GEnv P → Bool} {P : List ConstantInfo}
    {g : EraseProof.ProgModel.Gen.GEnv P} (hchk : chk g = true → OpsK g.E g.B) (h : opsChk chk g = true) :
    OpsSound g.E g.B := by
  unfold opsChk at h
  split at h
  · rename_i η hη _
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨o₀, h0⟩, o₁, h1⟩ := natCtorsB_snd g.henv hη.1 h.1.1
    exact opsSound_of_K g.hwf hη.1 hη.2 h0 h1 h.1.2 (hchk h.2)
  · cases h

/-- **The class of programs**: `acceptAllM` with the check `opsChk`. -/
def acceptK (chk : ∀ {P : List ConstantInfo}, EraseProof.ProgModel.Gen.GEnv P → Bool) (k : Nat) (P : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Except String (GlobalDeclarations × LBTerm) :=
  acceptAllM (opsChk chk) k P view cfg e

/-- **A program of the class has a value at the settings of the command**, and it is the numeral that the kernel gives to the main
term. `hchk`: the check `chk` gives the kernel's equations of the operations on `Nat`. -/
theorem value_of_acceptK {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {chk : ∀ {P : List ConstantInfo}, EraseProof.ProgModel.Gen.GEnv P → Bool}
    (hchk : ∀ {P : List ConstantInfo} (g : EraseProof.ProgModel.Gen.GEnv P), chk g = true → OpsK g.E g.B)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations}
    {tb : LBTerm} (h : acceptK chk k P view cfg e = .ok (lenv, tb)) :
    (∃ decls, runM view cfg e = some (decls, lenv, tb)) ∧
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
      ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧
      ∃ n : ℕ, EvM lenv tb (enc n) ∧
        (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n :=
  value_of_acceptAllM hm hi (fun g hg => opsChk_snd (hchk g) hg) h

/-- **`n` is the number of the closed term `e : Nat` in the program `P`**: `P` has a well-typed environment in which `e` has the type
`Nat`, and every numeral that is equal to `e` there, by computation or by a proof of the equation, is `n`. -/
def KernelNat (P : List ConstantInfo) (e : Lean.Expr) (n : Nat) : Prop :=
  ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
    ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n

/-- The two functions of the front that `runM` runs. -/
theorem runM_ok {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {decls : List ConstantInfo} {lenv : GlobalDeclarations}
    {tb : LBTerm} (h : runM view cfg e = some (decls, lenv, tb)) :
    collectDepsMachine view cfg e = .ok decls ∧ ∃ inl, erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl) := by
  unfold runM at h
  split at h
  · rename_i decls' h1
    split at h
    · rename_i lenv' tb' inl h2
      cases h
      exact ⟨h1, inl, h2⟩
    · cases h
  · cases h

/-- **`value_of_acceptK` in the form that the theorem of the compiler uses.** -/
theorem runs_of_acceptK {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {chk : ∀ {P : List ConstantInfo}, EraseProof.ProgModel.Gen.GEnv P → Bool}
    (hchk : ∀ {P : List ConstantInfo} (g : EraseProof.ProgModel.Gen.GEnv P), chk g = true → OpsK g.E g.B)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations}
    {tb : LBTerm} (h : acceptK chk k P view cfg e = .ok (lenv, tb)) :
    (∃ decls inl, collectDepsMachine view cfg e = .ok decls ∧ erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl)) ∧
      ∃ n : ℕ, EvM lenv tb (enc n) ∧ KernelNat P e n := by
  obtain ⟨⟨decls, hr⟩, ζ, E, B, ηN, t, h1, h2, h3, h4, h5, n, hn, h6, h7⟩ := value_of_acceptK hm hi hchk h
  obtain ⟨h8, inl, h9⟩ := runM_ok hr
  exact ⟨⟨decls, inl, h8, h9⟩, n, hn, ζ, E, B, ηN, t, h1, h2, h3, h4, h5, h6, h7⟩

/-- The declarations of the view at the names `ns`, the newest first, as declarations of the model (`modelDecl`: only the levels of
`Quot` and the data on mutual blocks change). -/
def classP (view : EnvView) (ns : List Name) : List ConstantInfo := (ns.filterMap view.find?).map modelDecl

/-- **The class of the theorem of the compiler**, computed from the source: `acceptK` at the declarations of the view. -/
def inClassK (chk : ∀ {P : List ConstantInfo}, EraseProof.ProgModel.Gen.GEnv P → Bool) (k : Nat) (ns : List Name)
    (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match acceptK chk k (classP view ns) view cfg e with
  | .ok _ => true
  | .error _ => false

/-- `runs_of_acceptK` for the class. -/
theorem runs_of_inClassK {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {chk : ∀ {P : List ConstantInfo}, EraseProof.ProgModel.Gen.GEnv P → Bool}
    (hchk : ∀ {P : List ConstantInfo} (g : EraseProof.ProgModel.Gen.GEnv P), chk g = true → OpsK g.E g.B)
    {k : Nat} {ns : List Name} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} (h : inClassK chk k ns view cfg e = true) :
    ∃ (lenv : GlobalDeclarations) (tb : LBTerm),
      (∃ decls inl, collectDepsMachine view cfg e = .ok decls ∧ erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl)) ∧
      ∃ n : ℕ, EvM lenv tb (enc n) ∧ KernelNat (classP view ns) e n := by
  unfold inClassK at h
  split at h
  · rename_i q hq
    exact ⟨q.1, q.2, runs_of_acceptK hm hi hchk hq⟩
  · cases h

end NaturalModel.E4.Gen.Mach
