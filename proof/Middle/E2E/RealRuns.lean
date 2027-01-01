import NaturalModel.Er.Gen.KleeneNat
import LcnfProof.ProgModel.SrcEvalConv
import Middle.Feat.WF.Det

/-!
# From runs of the source to the Lean function that the source is

`RunsTo P c f`: the constant `c : Nat → Nat` of the program `P` is a definition, and the source semantics takes `c k` to the numeral `f k`, for each
`k`. The model and its environment do not occur in it. For a definition without recursion on the argument it is a computation with a free number `k`
(`RunsTo.of_eval`); for recursion on the argument it is an induction on `k` (`RealRunsRec.lean`).

* `conv_of_run`: a run of the source gives an equation in each environment of the program.
* `denotes_of_runs`: `RunsTo` gives the premise `Denotes` of the end theorem.
-/

set_option autoImplicit false

namespace KleeneReal
universe u
open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq EraseProof.ProgModel.Gen
open Metalean (EnvWF Env Sigs Head Defeq)
open EraseProof.Test.NVL (nSig nBlock mN mN_typed)

/-- `v` is a numeral of the source with the value `m`. -/
inductive IsNum : Lean.Expr → ℕ → Prop
  | lit (k : ℕ) : IsNum (.lit (.natVal k)) k
  | zero : IsNum (.const ``Nat.zero .nil) 0
  | succ {v : Lean.Expr} {m : ℕ} : IsNum v m → IsNum (.app (.const ``Nat.succ .nil) v) (m + 1)

theorem IsNum.noProj {v : Lean.Expr} {m : ℕ} (h : IsNum v m) : Middle.Feat.WF.noProjB v = true := by
  induction h with
  | lit k => rfl
  | zero => rfl
  | succ _ ih => simpa [Middle.Feat.WF.noProjB] using ih

/-- The source semantics that unfolds all definitions. -/
def srcEnv (P : List ConstantInfo) : EvalEnv := ⟨P, fun _ => false, fun _ => none⟩

/-- **The source semantics takes `e` to `v`**, for each conversion premise `C` of the rule for compiled pre-definitions. So the run does not use this
rule. -/
def Runs (P : List ConstantInfo) (e v : Lean.Expr) : Prop := ∀ C : Lean.Expr → Lean.Expr → Prop, SrcEval (srcEnv P) C e v

/-- A run of the evaluator. -/
theorem Runs.of_eval {P : List ConstantInfo} {n : ℕ} {e v : Lean.Expr} (h : evalRC (srcEnv P) (fun _ _ _ => false) n e = some v) : Runs P e v :=
  fun _ => evalRC_sound _ _ _ (fun _ _ _ _ _ _ h => by cases h) n _ _ h

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- The translation of a numeral. -/
theorem IsNum.tr {η : Head ζ (.inductive natSig)} {o₀ o₁ : List Nat} (hB : B ``Nat = some (.ind η 0)) (h₀ : B ``Nat.zero = some (.ctor η 0 0 o₀))
    (h₁ : B ``Nat.succ = some (.ctor η 0 1 o₁)) (ho₀ : o₀ = .nil) (ho : o₁ = 0 :: .nil) {v : Lean.Expr} {m : ℕ} (h : IsNum v m) :
    TrM E B .nil .nil .nil v (natLitM η m) := by
  have hls : TrLevels .nil .nil 0 = some Fin.elim0 := by
    simp only [TrLevels, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, List.length_nil, ↓reduceDIte, Option.some.injEq]
    funext x; exact x.elim0
  subst ho₀ ho
  induction h with
  | lit k => exact .lit hB h₀ h₁
  | zero =>
    have hz : natLitM η 0 = ((Metalean.Expr.ctor η 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0).appList .nil : Metalean.Expr ζ 0 0) := by
      simp only [natLitM, Metalean.Expr.appList]
      congr 1
    rw [hz]
    exact TrM.special (as := .nil) (as' := .nil) h₀ rfl rfl (fun _ _ _ h => nomatch h)
      (SatTr.ctorSat (ι := natSig) (η := η) (s := 0) (c := 0) Fin.elim0 .nil .nil Fin.elim0 Fin.elim0 hls rfl rfl fun o => o.elim0)
  | @succ v m _ ih =>
    have hs : natLitM η (m + 1) = ((Metalean.Expr.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0 ![natLitM η m]).appList .nil : Metalean.Expr ζ 0 0) := by
      simp only [natLitM, Metalean.Expr.appList]
      congr 1
    rw [hs]
    refine TrM.special (as := v :: .nil) (as' := natLitM η m :: .nil) h₁ rfl rfl ?_
      (SatTr.ctorSat (ι := natSig) (η := η) (s := 0) (c := 1) Fin.elim0 (natLitM η m :: .nil) .nil Fin.elim0 ![natLitM η m] hls rfl rfl
        fun o => ⟨0, natLitM η m, ?_⟩)
    · intro j a a' h1 h2
      rcases j with _ | j <;> simp at h1 h2
      subst h1 h2
      exact ih
    · obtain ⟨o, ho'⟩ := o
      obtain rfl : o = 0 := by change o < 0 + 1 at ho'; omega
      exact ⟨rfl, rfl, CasesWhred.append_elim0 _ _⟩

/-- The names of `Nat.zero` and `Nat.succ` in the environment, from the declarations. -/
theorem nat_names (henv : ProgEnv P ζ E B) {η : Head ζ (.inductive natSig)} (hB : B ``Nat = some (.ind η 0)) {cz cs : ConstructorVal}
    (hz : findDecl P ``Nat.zero = some (.ctorInfo cz)) (hs : findDecl P ``Nat.succ = some (.ctorInfo cs))
    (iz : cz.induct = ``Nat) (is : cs.induct = ``Nat) (kz : cz.cidx = 0) (ks : cs.cidx = 1) :
    B ``Nat.zero = some (.ctor η 0 0 .nil) ∧ B ``Nat.succ = some (.ctor η 0 1 (0 :: .nil)) := by
  constructor
  · obtain ⟨ι, η', s, c, o, h1, h2, -, -, h3, h4⟩ := henv.lookup_ctor hz
    rw [iz, hB] at h4
    cases h4
    obtain ⟨c, hc⟩ := c
    obtain rfl : c = 0 := h2.symm.trans kz
    obtain ⟨ords, recs, rfl, -, -, -, -, hp⟩ := h3
    rw [h1, List.perm_nil.1 hp]; rfl
  · obtain ⟨ι, η', s, c, o, h1, h2, -, -, h3, h4⟩ := henv.lookup_ctor hs
    rw [is, hB] at h4
    cases h4
    obtain ⟨c, hc⟩ := c
    obtain rfl : c = 1 := h2.symm.trans ks
    obtain ⟨ords, recs, rfl, -, -, -, -, hp⟩ := h3
    rw [h1, List.perm_singleton.1 hp]; rfl

/-- **A run of the source on the numeral `k` gives an equation** in each environment `E` of the program, for each translation `t` of the constant. -/
theorem conv_of_run (henv : ProgEnv P ζ E B) (hE : EnvWF E) {η : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind η 0))
    (hn : (E.get η).block = nBlock) (hP : SubEnv P P) {cz cs : ConstructorVal}
    (hz : findDecl P ``Nat.zero = some (.ctorInfo cz)) (hs : findDecl P ``Nat.succ = some (.ctorInfo cs))
    (iz : cz.induct = ``Nat) (is : cs.induct = ``Nat) (kz : cz.cidx = 0) (ks : cs.cidx = 1)
    {c : Name} {d : DefinitionVal} (hc : findDecl P c = some (.defnInfo d)) {m k : ℕ} {v : Lean.Expr}
    (hrun : Runs P (.app (.const c .nil) (.lit (.natVal k))) v) (hv : IsNum v m)
    {t : Metalean.Expr ζ 0 0} (ht : TrM E B .nil .nil .nil (.const c .nil) t) (hty : E[.nil] ⊢ t : .forallE (mN η) (mN η).wk) :
    E[.nil] ⊢ .app t (natLitM η k) ≡ natLitM η m : mN η := by
  obtain ⟨b0, b1⟩ := nat_names henv hNat hz hs iz is kz ks
  obtain ⟨ηc, hB, -⟩ := henv.lookup_def hc
  have hns : ¬ SpecialHead B (.const c .nil) := by
    rintro ⟨c', us, b, h1, h2, h3⟩
    cases h1
    rw [hB] at h2; cases h2; cases h3
  have hlit := (IsNum.lit k).tr (E := E) hNat b0 b1 rfl rfl
  have ha : TrM E B .nil .nil .nil (.app (.const c .nil) (.lit (.natVal k))) (.app t (natLitM η k)) := .app hns ht hlit
  have hw : (mN η : Metalean.Expr ζ 0 0).wk = mN η := by
    show Metalean.Expr.ind η 0 _ _ _ = Metalean.Expr.ind η 0 _ _ _
    congr 1 <;> funext i <;> exact i.elim0
  have hi : (mN η : Metalean.Expr ζ 0 1).inst (natLitM η k) = mN η := by
    show Metalean.Expr.ind η 0 _ _ _ = Metalean.Expr.ind η 0 _ _ _
    congr 1 <;> funext i <;> exact i.elim0
  rw [hw] at hty
  have hT : E[.nil] ⊢ .app t (natLitM η k) : mN η := by
    have hl := NaturalModel.Struct3.SK.NT.natLit_typed (E := E) (ℓ := 0) (Γ := .nil) hn k
    have hB' : E[Metalean.Ctx.nil.snoc (mN η)] ⊢ (mN η : Metalean.Expr ζ 0 1) : .sort (.succ .zero) := mN_typed hn
    have h := Defeq.appDF (mN_typed hn) hB' hty hl (hB'.inst_congr hl)
    rwa [hi] at h
  have hev : SrcEval (srcEnv P) (SrcConv E B .nil) _ v := hrun _
  obtain ⟨t', h1, h2⟩ := (SrcDefeq.sound_of henv hE hP (SrcProof.proofSound henv hE hP) hev).1 ha hT
  rw [Middle.Feat.WF.TrM.det hv.noProj h1 (hv.tr hNat b0 b1 rfl rfl)] at h2
  exact h2

theorem subEnv_self (h : ProgEnv P ζ E B) : SubEnv P P := fun _ hci => CasesWhred.findDecl_of_nodup h.fresh hci

/-- The constructor `n` of `Nat` has the number `j`. -/
def natCtorB (P : List ConstantInfo) (n : Name) (j : ℕ) : Bool := match findDecl P n with
  | some (.ctorInfo c) => c.induct == ``Nat && c.cidx == j
  | _ => false

theorem natCtorB_ok {n : Name} {j : ℕ} (h : natCtorB P n j = true) :
    ∃ c, findDecl P n = some (.ctorInfo c) ∧ c.induct = ``Nat ∧ c.cidx = j := by
  unfold natCtorB at h
  split at h
  · rename_i c hc
    rw [Bool.and_eq_true] at h
    exact ⟨c, hc, eq_of_beq h.1, eq_of_beq h.2⟩
  · cases h

/-- `c` is a definition. -/
def defnB (P : List ConstantInfo) (c : Name) : Bool := match findDecl P c with
  | some (.defnInfo _) => true
  | _ => false

theorem defnB_ok {c : Name} (h : defnB P c = true) : ∃ d, findDecl P c = some (.defnInfo d) := by
  unfold defnB at h
  split at h
  · rename_i d hd; exact ⟨d, hd⟩
  · cases h

/-- The computed part of `RunsTo`: the constructors of `Nat`, and `c` is a definition. -/
def runsB (P : List ConstantInfo) (c : Name) : Bool := natCtorB P ``Nat.zero 0 && natCtorB P ``Nat.succ 1 && defnB P c

/-- **The constant `c` of the program computes the Lean function `f`**: the source semantics takes `c k` to the numeral `f k`, for each `k`. -/
structure RunsTo (P : List ConstantInfo) (c : Name) (f : ℕ → ℕ) : Prop where
  check : runsB P c = true
  run : ∀ k, ∃ v, Runs P (.app (.const c .nil) (.lit (.natVal k))) v ∧ IsNum v (f k)

/-- `RunsTo` from runs of the evaluator, by a computation with a free number. -/
theorem RunsTo.of_eval {c : Name} {f : ℕ → ℕ} (h : runsB P c = true) (n : ℕ → ℕ) (v : ℕ → Lean.Expr)
    (hr : ∀ k, evalRC (srcEnv P) (fun _ _ _ => false) (n k) (.app (.const c .nil) (.lit (.natVal k))) = some (v k))
    (hv : ∀ k, IsNum (v k) (f k)) : RunsTo P c f := ⟨h, fun k => ⟨v k, .of_eval (hr k), hv k⟩⟩

/-- **Runs of the source give `Denotes`**, in the form of the premise of `code_of_denotes`. -/
theorem denotes_of_runs {c : Name} {f : ℕ → ℕ} (h : RunsTo P c f) (i : InductiveId) :
    ∀ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (η : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0), ProgEnv P ζ E B → EnvWF E →
      B ``Nat = some (.ind η 0) → (E.get η).block = nBlock → TrM E B .nil .nil .nil (.const c .nil) t →
      E[.nil] ⊢ t : tm (fun _ : Unit => mN η) NTy.fn → Denotes.{u} E (fun _ : Unit => natData η i) NTy.fn f t := by
  intro ζ E B η t henv hE hNat hn ht hty
  have hc := h.check
  unfold runsB at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨cz, z1, z2, z3⟩ := natCtorB_ok hc.1.1
  obtain ⟨cs, s1, s2, s3⟩ := natCtorB_ok hc.1.2
  obtain ⟨d, hc⟩ := defnB_ok hc.2
  choose v hv hv' using h.run
  show Denotes.{u} E (fun _ : Unit => natData η i) (.arr (.data ()) (.data ())) f t
  exact Denotes.fo hE (fun _ => mN_typed hn) hty fun k => Denotes.data hE
    (conv_of_run henv hE hNat hn (subEnv_self henv) z1 s1 z2 s2 z3 s3 hc (hv k) (hv' k) ht hty)

end KleeneReal
