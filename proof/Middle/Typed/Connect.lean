import Middle.Typed.Typing
import Middle.Typed.LamEnv

/-!
# The connecting lemma: `erS` against the source's evaluation

The models compile a Metalean term by `erS` (`NaturalModel/Struct3/Erase.lean`), the front compiles the
Lean term. Both are related to the evaluation of the Lean term:

* `Rel ρ σ C A v w`: the value `v` of the source and the λ□ value `w` are related at the simple type `A`:
  the same numeral at `Nat`, the same truth value at `Bool`, related results at related arguments at
  `A → B`;
* `connect`: **a typed translation `t` of a term `e` of the fragment: `e` evaluates to `v`, `erS t`
  evaluates to `w`, and `v`, `w` are related**. Termination of both is proved, none is assumed;
* `connect_nat`: at `Nat`, the two evaluate to the same number, and `erS t` to no other value.

The oracle is any correct one (`OracleOK`). The λ□ environment `ρ` is any with `LamOK` (`LamEnv.lean`).
`EpOK` states what the erasure of the heads must do on `Nat`, `Bool` and on the definitions; `EpEnv.lean`
constructs one for every environment.

Counterpart: CertiRocq's `erase_correct` relates an erased term to the evaluation of its source; here two
erasures of one source are related through its evaluation.
-/

open Lean Erasure EraseProof EraseProof.Machine
open EraseProof.Partial hiding substl_app substl_lambda
open Pipeline Pipeline.Spec AsmNat
open EraseProof.Machine.Iface15 (natM)
open Metalean (Defeq TypeEq EnvWF CtxWF Head Level)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app substl_lambda
  substl_bvar substl1 csubst_substl1 evalHyps_holds)
open NaturalModel.Struct3 (ProofOracle OracleOK erS erS_var erS_app erS_lam boxIf boxIf_of_not erS_closed ν0)
open NaturalModel.Struct3.NatI (iidN recHN fixN fnN)
open EraseProof.Test.NV1 (iidB)
open LM.Glue (lbNum lbNum_inj)

namespace Middle.Typed

variable {fb : Bool} {ρ : RParams}

/-! ## The relation -/

section
variable (ρ) (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop)

/-- **Related values of a simple type.** -/
def Rel : STy → Lean.Expr → LBTerm → Prop
  | .nat, v, w => ∃ n, v = .lit (.natVal n) ∧ w = lbNum n
  | .bool, v, w => fb = true ∧ ∃ b, BoolVal σ C b v ∧ w = lbBool b
  | .arr A B, v, w => ClosedE6 v ∧ closedn 0 w = true ∧ Ev ρ w w ∧ ∃ n T b bi, v = .lam n T b bi ∧
      ∀ a a', Rel A a a' → ∃ r r', Rel B r r' ∧ SrcEvalMA σ C (b.instantiate1' a) r ∧
        Ev ρ (.app w a') r'

variable {ρ σ C}

theorem Rel.closed : ∀ {A : STy} {v : Lean.Expr} {w : LBTerm}, Rel (fb := fb) ρ σ C A v w → ClosedE6 v
  | .nat, _, _, ⟨_, h, _⟩ => h ▸ closedE6_lit _
  | .bool, _, _, ⟨_, _, h, _⟩ => h.closed
  | .arr _ _, _, _, h => h.1

theorem Rel.tclosed : ∀ {A : STy} {v : Lean.Expr} {w : LBTerm}, Rel (fb := fb) ρ σ C A v w →
    closedn 0 w = true
  | .nat, _, _, ⟨n, _, h⟩ => h ▸ lbNum_closed n
  | .bool, _, _, ⟨_, _, _, h⟩ => h ▸ rfl
  | .arr _ _, _, _, h => h.2.1

theorem Rel.tself (hL : LamOK fb ρ) : ∀ {A : STy} {v : Lean.Expr} {w : LBTerm},
    Rel (fb := fb) ρ σ C A v w → Ev ρ w w
  | .nat, _, _, ⟨n, _, h⟩ => h ▸ hL.num n
  | .bool, _, _, ⟨hb, b, _, h⟩ => h ▸ hL.bool hb b
  | .arr _ _, _, _, h => h.2.2.1

theorem Rel.final (hL : LamOK fb ρ) {A : STy} {v : Lean.Expr} {w : LBTerm}
    (h : Rel (fb := fb) ρ σ C A v w) : Final ρ w :=
  ⟨h.tself hL, fun _ hw => NaturalModel.SetModel.Real.Ev.det hw (h.tself hL)⟩

theorem Rel.self : ∀ {A : STy} {v : Lean.Expr} {w : LBTerm}, Rel (fb := fb) ρ σ C A v w →
    SrcEvalMA σ C v v
  | .nat, _, _, ⟨_, h, _⟩ => h ▸ .lit
  | .bool, _, _, ⟨_, _, h, _⟩ => h.2.1
  | .arr _ _, _, _, ⟨_, _, _, _, _, _, _, h, _⟩ => h ▸ .atom trivial

/-- A function value has no constant head. -/
theorem Rel.head {A B : STy} {v : Lean.Expr} {w : LBTerm} (h : Rel (fb := fb) ρ σ C (.arr A B) v w) :
    ∀ c us, v.getAppFn ≠ .const c us := by
  obtain ⟨_, _, _, _, _, _, _, h, _⟩ := h
  intro c us
  subst h
  simp [Lean.Expr.getAppFn]

theorem Rel.noShort : ∀ {A : STy} {v : Lean.Expr} {w : LBTerm}, Rel (fb := fb) ρ σ C A v w →
    NoShort σ v
  | .nat, _, _, ⟨_, h, _⟩ => noShort_of fun _ _ => by subst h; simp [Lean.Expr.getAppFn]
  | .bool, _, _, ⟨_, _, h, _⟩ => h.2.2
  | .arr _ _, _, _, h => noShort_of (Rel.head h)

theorem Rel.not_short {A B : STy} {v a : Lean.Expr} {w : LBTerm}
    (h : Rel (fb := fb) ρ σ C (.arr A B) v w) : ¬ ShortSpine σ (.app v a) := by
  rintro ⟨c, us, _, hf, -⟩
  exact h.head c us (by simpa [Lean.Expr.getAppFn] using hf)

/-- Related environments. -/
inductive REnv (fb : Bool) (ρ : RParams) (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) :
    List STy → List Lean.Expr → List LBTerm → Prop
  | nil : REnv fb ρ σ C List.nil List.nil List.nil
  | cons {Θ γ δ A v w} : Rel (fb := fb) ρ σ C A v w → REnv fb ρ σ C Θ γ δ →
      REnv fb ρ σ C (A :: Θ) (v :: γ) (w :: δ)

theorem REnv.facts {Θ : List STy} {γ : List Lean.Expr} {δ : List LBTerm} (h : REnv fb ρ σ C Θ γ δ) :
    Θ.length = γ.length ∧ Θ.length = δ.length ∧ (∀ y ∈ γ, ClosedE6 y) ∧
      (∀ y ∈ γ, NoShort σ y) ∧ ∀ y ∈ δ, closedn 0 y = true := by
  induction h with
  | nil => exact ⟨rfl, rfl, by simp, by simp, by simp⟩
  | cons h _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    exact ⟨by simp [h1], by simp [h2], List.forall_mem_cons.2 ⟨h.closed, h3⟩,
      List.forall_mem_cons.2 ⟨h.noShort, h4⟩, List.forall_mem_cons.2 ⟨h.tclosed, h5⟩⟩

theorem REnv.get {Θ : List STy} {γ : List Lean.Expr} {δ : List LBTerm} (h : REnv fb ρ σ C Θ γ δ) :
    ∀ {i : Nat} {A : STy}, Θ[i]? = some A →
      ∃ v w, γ[i]? = some v ∧ δ[i]? = some w ∧ Rel (fb := fb) ρ σ C A v w := by
  induction h with
  | nil => intro i A h; simp at h
  | cons h _ ih =>
    intro i A hi
    match i with
    | 0 => simp at hi; subst hi; exact ⟨_, _, rfl, rfl, h⟩
    | i + 1 => exact ih (by simpa using hi)

/-! ## The recursor -/

/-- **The two recursors on a numeral**, by induction on it. -/
theorem rel_natRec (hL : LamOK fb ρ) (hR : NatRecOK σ) {us : List Lean.Level} {M zv sv : Lean.Expr}
    {zw sw : LBTerm} {A : STy} (hz : Rel (fb := fb) ρ σ C A zv zw)
    (hs : Rel (fb := fb) ρ σ C (.arr .nat (.arr A A)) sv sw) :
    ∀ (n : Nat) {z s m : Lean.Expr}, SrcEvalMA σ C z zv → SrcEvalMA σ C s sv →
      SrcEvalMA σ C m (.lit (.natVal n)) →
      ∃ r r', Rel (fb := fb) ρ σ C A r r' ∧
        SrcEvalMA σ C (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) m) r ∧
        Ev ρ (.app (fnN zw sw) (lbNum n)) r' := by
  intro n
  induction n with
  | zero =>
    intro z s m ez es em
    exact ⟨zv, zw, hz, (natRec_steps hR ez es).1 hz.self em,
      hL.fnN_zero hz.tclosed hs.tclosed (hz.final hL)⟩
  | succ n ih =>
    intro z s m ez es em
    obtain ⟨w, w', hw, ew, ew'⟩ := ih (m := .lit (.natVal n)) hz.self hs.self .lit
    obtain ⟨-, -, -, x1, T1, b1, i1, hsv, hb1⟩ := id hs
    obtain ⟨g, g', hg, eg, eg'⟩ := hb1 (.lit (.natVal n)) (lbNum n) ⟨n, rfl, rfl⟩
    obtain ⟨-, -, -, x2, T2, b2, i2, hgv, hb2⟩ := id hg
    obtain ⟨r, r', hr, er, er'⟩ := hb2 w w' hw
    refine ⟨r, r', hr, ?_, ?_⟩
    · have e1 : SrcEvalMA σ C (.app sv (.lit (.natVal n))) g :=
        .beta hs.not_short (show SrcEvalMA σ C sv (.lam x1 T1 b1 i1) by rw [← hsv]; exact hs.self)
          .lit eg
      have e2 : SrcEvalMA σ C (.app (.app sv (.lit (.natVal n))) w) r := by
        refine .beta ?_ (show SrcEvalMA σ C _ (.lam x2 T2 b2 i2) by rw [← hgv]; exact e1) hw.self er
        rintro ⟨c, vs, _, hf, -⟩
        exact hs.head c vs (by simpa [Lean.Expr.getAppFn] using hf)
      exact (natRec_steps hR ez es).2 n w r em ew e2
    · refine hL.fnN_succ hz.tclosed hs.tclosed (hL.numF n) (lbNum_closed n) ?_
      exact (evalHyps_holds.appSplit _ _ _).2 ⟨g', w', eg',
        hL.fixN_app hz.tclosed hs.tclosed (.atom rfl) (hL.num n) ew', er'⟩

end

/-! ## The erasure of the heads and the oracle -/

section
variable {ζ : Metalean.Sigs}

/-- **What the erasure of the heads does** on the blocks of `Nat` and `Bool` and on the definitions without
universe parameters. -/
structure EpOK (E : Metalean.Env ζ) (Ep : ErParams ζ) (pf : ProofOracle ζ) (ηs : Heads ζ) : Prop where
  closed : Ep.Closed
  ctor : ∀ s c args, Ep.ctor ηs.N s c args = mkApps (.construct iidN c List.nil) args
  recr : ∀ s ms m, Ep.recr ηs.N s ms m = mkApps recHN (ms ++ m :: List.nil)
  bctor : ∀ s c args, Ep.ctor ηs.B s c args = mkApps (.construct iidB c List.nil) args
  brecr : ∀ s ms m, Ep.recr ηs.B s ms m = .case (iidB, 0) m (ms.map fun x => (List.nil, x))
  cst : ∀ {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0), nl = 0 →
    Ep.cst η = erS Ep pf .nil (E.get η).defValue{ls}

/-- The types `Nat` and `Bool` are not propositions. -/
def LevOK (E : Metalean.Env ζ) (ηs : Heads ζ) : Prop :=
  Level.eval ν0 ((E.get ηs.N).block.level{(![] : Fin 0 → Level 0)} : Level 0) ≠ 0 ∧
    Level.eval ν0 ((E.get ηs.B).block.level{(![] : Fin 0 → Level 0)} : Level 0) ≠ 0

variable {E : Metalean.Env ζ} {ηs : Heads ζ}

/-- A simple type is a type of a sort other than `Prop`. -/
theorem tyM_sort (hlev : LevOK E ηs) :
    ∀ (A : STy) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n},
      ∃ l : Level 0, Defeq E Γ (tyM ηs A) (tyM ηs A) (.sort l) ∧ l.eval ν0 ≠ 0
  | .nat, _, _ => ⟨_, .indDF (fun p => p.elim0) (fun i => i.elim0), hlev.1⟩
  | .bool, _, _ => ⟨_, .indDF (fun p => p.elim0) (fun i => i.elim0), hlev.2⟩
  | .arr A B, _, Γ => by
    obtain ⟨l1, h1, -⟩ := tyM_sort hlev A (Γ := Γ)
    obtain ⟨l2, h2, h3⟩ := tyM_sort hlev B (Γ := Γ.snoc (tyM ηs A))
    refine ⟨_, .forallEDF h1 h2 h2, ?_⟩
    rw [Metalean.Level.eval_imax]
    intro h
    by_contra
    have := by simpa [Nat.imax] using h
    exact h3 (this h3).2

/-- **A correct oracle answers `false` on the terms of a simple type.** -/
theorem pf_false {pf : ProofOracle ζ} (hpf : OracleOK E pf) (hlev : LevOK E ηs)
    {A : STy} {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} (hΓ : CtxWF E Γ) {t : Metalean.Expr ζ 0 n}
    (ht : Defeq E Γ t t (tyM ηs A)) : pf Γ t = false := by
  obtain ⟨l, hl, h0⟩ := tyM_sort (E := E) hlev A (Γ := Γ)
  cases h : pf Γ t
  · rfl
  · exact absurd ((hpf Γ _ _ _ hΓ ht hl).1 h) h0

/-- The erasure of a numeral is the λ□ numeral. -/
theorem erS_num {Ep : ErParams ζ} {pf : ProofOracle ζ} (hEp : EpOK E Ep pf ηs) (hpf : OracleOK E pf)
    (hlev : LevOK E ηs) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} (hΓ : CtxWF E Γ) :
    ∀ k, erS Ep pf Γ (natLitM ηs.N k) = lbNum k := by
  have hp : ∀ k, pf Γ (natLitM ηs.N k) = false := fun k =>
    pf_false (A := .nat) hpf hlev hΓ (OracleInfer.natLitM_typed (lps := List.nil) ηs.N k)
  intro k
  induction k with
  | zero =>
    have h := hp 0
    rw [natLitM] at h ⊢
    rw [erS, boxIf_of_not h, hEp.ctor]
    rfl
  | succ k ih =>
    have h := hp (k + 1)
    rw [natLitM] at h ⊢
    rw [erS, boxIf_of_not h, hEp.ctor]
    show LBTerm.app (.construct iidN 1 List.nil) (erS Ep pf Γ (natLitM ηs.N k)) = _
    rw [ih]
    rfl

end

/-! ## The connecting lemma -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {ηs : Heads ζ}
  {Ep : ErParams ζ} {pf : ProofOracle ζ}

/-- **The connecting lemma.** For a typed translation `t` of a term `e` of the fragment and related
environments, `e` and `erS t` evaluate, to related values. -/
theorem connect (hL : LamOK fb ρ) (hE : EnvWF E) (hB : NatB B ηs) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) (hR : NatRecOK σ) (hBD : BoolDecl σ) (hpf : OracleOK E pf)
    (hEp : EpOK E Ep pf ηs) (hlev : LevOK E ηs)
    {Θ : List STy} {e : Lean.Expr} {A : STy} (h : CTyped fb σ Θ e A) :
    ∀ {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {Δ : MLCtx ζ (List.nil : List Name).length n}
      {t X : Metalean.Expr ζ 0 n} {γ : List Lean.Expr} {δ : List LBTerm},
      CtxOK (lps := List.nil) ηs Θ Γ Δ → CtxWF E Γ → TrM E B (List.nil : List Name) Γ Δ e t →
      Defeq E Γ t t X → REnv fb ρ σ C Θ γ δ →
      ∃ v w, Rel (fb := fb) ρ σ C A v w ∧ SrcEvalMA σ C (instL γ e) v ∧
        Ev ρ (substl δ (erS Ep pf Γ t)) w := by
  induction h with
  | bvar hi =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (ctyped_typed (fb := fb) hE hB henv hsub (.bvar hi) hΔ hΓ ht hX)
    obtain ⟨v, rfl, hv, -⟩ := hΔ.find.2 hi (CasesWhred.trM_bvar_inv ht)
    obtain ⟨x, y, hx, hy, hR⟩ := hγ.get hi
    have hn := hΔ.find.1
    have hlt := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨hj, hy'⟩ := List.getElem?_eq_some_iff.1 hy
    refine ⟨x, y, hR, by rw [instL_bvar hγ.facts.2.2.1 hx]; exact hR.self, ?_⟩
    have hvi : n - 1 - v.val = _ := (congrArg (n - 1 - ·) hv).trans (Nat.sub_sub_self (by omega))
    rw [erS_var, boxIf_of_not hp, hvi, substl_bvar δ _ hγ.facts.2.2.2.2 hj, hy']
    exact hR.tself hL
  | @lam Θ m T b bi A B hT hb ih =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (ctyped_typed hE hB henv hsub (.lam hT hb) hΔ hΓ ht hX)
    obtain ⟨T', b', rfl, hT', hb'⟩ := EraseProof.Steps.trM_lam_inv ht
    obtain rfl := trM_rdTy hB hT hT'
    obtain ⟨Y, hd, hY, -⟩ := hX.lam_inv
    obtain ⟨g1, g2, g3, g4, g5⟩ := hγ.facts
    have hcl : ClosedE6 (instL γ (.lam m T b bi)) := by
      refine lbnd_closed (lbnd_instL γ _ (fun x hx => ClosedE6.lbnd (g3 x hx) 0) ?_)
      have := (CTyped.lam (n := m) (bi := bi) hT hb).toS.lbnd
      rwa [g1] at this
    have hl : instL γ (.lam m T b bi) = .lam m (instL γ T) (instLd 1 γ b) bi := instLd_lam γ T b
    have htc : closedn 0 (substl δ (erS Ep pf Γ (.lam (tyM ηs A) b'))) = true := by
      refine TargetLift.closedn_substl δ _ 0 g5 ?_
      rw [Nat.zero_add, ← g2, hΔ.find.1]
      exact erS_closed hEp.closed Γ _
    rw [erS_lam, boxIf_of_not hp, substl_lambda] at htc ⊢
    refine ⟨_, _, ⟨hcl, htc, .atom rfl, m, _, _, bi, hl, fun a a' ha => ?_⟩, by rw [hl]; exact .atom trivial,
      .atom rfl⟩
    obtain ⟨r, r', hr, er, er'⟩ := ih (.cons _ hΔ) (hΓ.snoc hd) hb' hY (.cons ha hγ)
    refine ⟨r, r', hr, by rw [inst_instLd_one g3 ha.closed]; exact er, ?_⟩
    refine NaturalModel.SetModel.Real.Ev.beta (.atom rfl) (ha.tself hL) ?_
    rw [csubst_substl1 ha.tclosed δ _ g5]
    exact er'
  | app hs hf ha ih1 ih2 =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (ctyped_typed hE hB henv hsub (.app hs hf ha) hΔ hΓ ht hX)
    obtain ⟨f', a', rfl, hf', ha'⟩ := trM_app_ctyped hB henv hsub hf ht
    obtain ⟨Y, Z, hY, hY', -⟩ := hX.app_inv
    obtain ⟨g, g', hg, eg, eg'⟩ := ih1 hΔ hΓ hf' hY hγ
    obtain ⟨x, x', hx, ex, ex'⟩ := ih2 hΔ hΓ ha' hY' hγ
    obtain ⟨-, -, -, m, T, b, bi, rfl, hb⟩ := hg
    obtain ⟨r, r', hr, er, er'⟩ := hb x x' hx
    have hs' := not_short_instL hγ.facts.2.2.1 hγ.facts.2.2.2.1 hs
    rw [instL_app] at hs' ⊢
    refine ⟨r, r', hr, .beta hs' eg ex er, ?_⟩
    rw [erS_app, boxIf_of_not hp, substl_app]
    exact (evalHyps_holds.appSplit _ _ _).2 ⟨g', x', eg', ex', er'⟩
  | @lit Θ k =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    obtain ⟨η', hB', rfl⟩ := CasesWhred.trM_lit_inv ht
    rw [hB.ind] at hB'
    cases hB'
    refine ⟨_, _, ⟨k, rfl, rfl⟩, by rw [instL_lit]; exact .lit, ?_⟩
    rw [erS_num hEp hpf hlev hΓ, substl_closed _ _ (lbNum_closed k)]
    exact hL.num k
  | zero =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    obtain rfl := trM_zero_inv hB ht
    refine ⟨_, _, ⟨0, rfl, rfl⟩, by rw [instL_const7]; exact .natZero, ?_⟩
    rw [erS_num hEp hpf hlev hΓ, substl_closed _ _ (lbNum_closed 0)]
    exact hL.num 0
  | succ ha ih =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (ctyped_typed hE hB henv hsub (.succ ha) hΔ hΓ ht hX)
    obtain ⟨a', rfl, ha'⟩ := trM_succ_inv hB ht
    obtain ⟨_, _, _, -, -, hr, -⟩ := hX.ctor_inv
    obtain ⟨_, _, ⟨k, rfl, rfl⟩, ea, ea'⟩ := ih hΔ hΓ ha' (hr (0 : Fin 1)).right hγ
    refine ⟨_, _, ⟨k + 1, rfl, rfl⟩, by rw [instL_app, instL_const7]; exact .natSucc ea, ?_⟩
    rw [erS, boxIf_of_not hp, hEp.ctor]
    show Ev ρ (substl δ (LBTerm.app (.construct iidN 1 List.nil) (erS Ep pf Γ a'))) _
    rw [substl_app, substl_closed _ _ rfl]
    exact hL.c1 ea'
  | natRec hT hC hz hs hm ih1 ih2 ih3 =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (ctyped_typed hE hB henv hsub (.natRec hT hC hz hs hm) hΔ hΓ ht hX)
    obtain ⟨ls, l, ps, ms, mins, is, m', rfl, hM, hz', hs', hm'⟩ := trM_natRec_inv hB ht
    obtain ⟨_, _, _, _, _, -, -, -, hmi, -, hmaj, -, -⟩ := hX.recr_inv
    obtain ⟨zv, zw, rz, ez, ez'⟩ := ih1 hΔ hΓ hz' (hmi 0 (0 : Fin 2)).right hγ
    obtain ⟨sv, sw, rs, es, es'⟩ := ih2 hΔ hΓ hs' (hmi 0 (1 : Fin 2)).right hγ
    obtain ⟨_, _, ⟨k, rfl, rfl⟩, em, em'⟩ := ih3 hΔ hΓ hm' hmaj.right hγ
    obtain ⟨r, r', hr, er, er'⟩ := rel_natRec hL hR rz rs k ez es em
    refine ⟨r, r', hr, by simp only [instL_app, instL_const7]; exact er, ?_⟩
    rw [erS, boxIf_of_not hp, hEp.recr]
    show Ev ρ (substl δ (LBTerm.app (.app (.app recHN (erS Ep pf Γ (mins 0 0)))
      (erS Ep pf Γ (mins 0 1))) (erS Ep pf Γ m'))) _
    rw [substl_app, substl_app, substl_app, substl_closed _ _ (rfl : closedn 0 recHN = true)]
    exact hL.fixN_app rz.tclosed rs.tclosed (hL.head rz.tclosed rs.tclosed ez' es') em' er'
  | @bool Θ us b hb =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (ctyped_typed hE hB henv hsub (.bool b hb) hΔ hΓ ht hX)
    obtain ⟨ls, ps, fds, rs, rfl⟩ := trM_boolCtor_inv hB b ht
    refine ⟨_, _, ⟨hb, b, boolVal hBD b us, rfl⟩, by rw [instL_const7]; exact (boolVal hBD b us).2.1, ?_⟩
    rw [erS, boxIf_of_not hp, hEp.bctor]
    have e : mkApps (.construct iidB (bIx b).val List.nil)
        ((List.ofFn fun f => erS Ep pf Γ (fds f)) ++ List.ofFn fun f => erS Ep pf Γ (rs f)) = lbBool b := by
      cases b <;> rfl
    refine Eq.mpr (congrArg (fun x => Ev ρ (substl δ x) (lbBool b)) e) ?_
    rw [substl_closed _ _ rfl]
    exact hL.bool hb b
  | boolRec hb h0 hT hC hf hs hm ih1 ih2 ih3 =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ
      (ctyped_typed hE hB henv hsub (.boolRec hb h0 hT hC hf hs hm) hΔ hΓ ht hX)
    obtain ⟨ls, l, ps, ms, mins, is, m', rfl, hM, hf', hs', hm'⟩ :=
      trM_boolRec_inv (boolRec_bound hB henv hsub h0) ht
    obtain ⟨_, _, _, _, _, -, -, -, hmi, -, hmaj, -, -⟩ := hX.recr_inv
    obtain ⟨fv, fw, rf, ef, ef'⟩ := ih1 hΔ hΓ hf' (hmi 0 (0 : Fin 2)).right hγ
    obtain ⟨sv, sw, rs, es, es'⟩ := ih2 hΔ hΓ hs' (hmi 0 (1 : Fin 2)).right hγ
    obtain ⟨mv, _, ⟨-, b, hbv, rfl⟩, em, em'⟩ := ih3 hΔ hΓ hm' hmaj.right hγ
    refine ⟨match b with | false => fv | true => sv, match b with | false => fw | true => sw, ?_, ?_, ?_⟩
    · cases b
      · exact rf
      · exact rs
    · simp only [instL_app, instL_const7]
      have := fun us M => boolRec_step h0 hBD (us := us) (M := M) ef es rf.self rs.self hbv em
      cases b <;> exact this _ _
    · rw [erS, boxIf_of_not hp, hEp.brecr]
      show Ev ρ (substl δ (caseB (erS Ep pf Γ m') (erS Ep pf Γ (mins 0 0)) (erS Ep pf Γ (mins 0 1)))) _
      rw [substl_caseB]
      refine hL.case hb b em' ?_
      cases b
      · exact ef'
      · exact es'
  | delta hk hu hlp hb ih =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (ctyped_typed hE hB henv hsub (.delta hk hu hlp hb) hΔ hΓ ht hX)
    obtain ⟨nl, η, ls, hnl, rfl, hbt, hred⟩ := trM_delta_inv henv hsub hu ht
    obtain ⟨u, hty⟩ := (hE.entryWF η).constType (Γ := .nil) ls
    have hd := hred.defeq hE .nil (.constDF hty)
    obtain ⟨v, w, hr, ev, ev'⟩ := ih .nil .nil hbt hd.right .nil
    refine ⟨v, w, hr, by rw [instL_const7]; exact .delta hk hu ev, ?_⟩
    rw [erS, boxIf_of_not hp, substl_closed _ _ (hEp.closed.cst η), hEp.cst η ls (by rw [hnl, hlp]; rfl)]
    exact ev'

/-- **At the type `Nat`**: a closed term of the fragment whose translation has the type `Nat` evaluates
to a number `n`, and its erasure by `erS` evaluates to `n` and to nothing else. -/
theorem connect_nat (hL : LamOK fb ρ) (hE : EnvWF E) (hB : NatB B ηs) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) (hR : NatRecOK σ) (hBD : BoolDecl σ) (hpf : OracleOK E pf)
    (hEp : EpOK E Ep pf ηs) (hlev : LevOK E ηs)
    {e : Lean.Expr} {A : STy} (h : CTyped fb σ List.nil e A) {t : Metalean.Expr ζ 0 0}
    (ht : TrM E B (List.nil : List Name) .nil List.nil e t) (hX : Defeq E .nil t t (natM ηs.N)) :
    ∃ n, SrcEvalMA σ C e (.lit (.natVal n)) ∧ ∀ w, Ev ρ (erS Ep pf .nil t) w ↔ w = lbNum n := by
  obtain rfl := ctyped_nat (lps := List.nil) hE hB henv hsub h ht hX
  obtain ⟨_, _, ⟨n, rfl, rfl⟩, h1, h2⟩ :=
    connect (C := C) hL hE hB henv hsub hR hBD hpf hEp hlev h .nil .nil ht hX .nil
  exact ⟨n, h1, fun w => ⟨fun hw => NaturalModel.SetModel.Real.Ev.det hw h2, fun e => e ▸ h2⟩⟩

end

end Middle.Typed
