import Middle.Feat.PrimEq.Leaf
import Middle.Feat.PrimEq.ChkS

/-!
# `Nat.bitwise f` on literals, for every closed `f`, from the leaves

`JD.Holds E`: the judgement of a leaf. `goEvalV`: from the leaves and the values of `mod`, `div`, `add`,
`beq`, the fuel induction of `WellFounded.Nat.fix.go` at the functional of `Nat.bitwise`, for a closed term
`fT : Bool → Bool → Bool` with the truth table `f`. `bitEvalV`: `Nat.bitwise fT a b` is the literal
`Nat.bitwise f a b`. The proofs follow `BitFix.goEvalB`, with the substitution at `f` and at the recursive
call in addition.

Counterpart: Metalean `NatFix`, `Bitwise.lean`.
-/

open Lean Erasure EraseProof AsmNat
open Metalean (Head ConstKind EnvWF Defeq CtxWF Ctx Sigs Env Expr Subst)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.DivGo (CH CH.e CH.subst_e chOf s0 ext_mk_last ext_mk_lt)
open EraseProof.MachineEnv.GcdFix EraseProof.MachineEnv.BitFix

namespace Middle.Prim.Eq.PF

variable {ζ : Sigs} {E : Env ζ}

/-- The judgement of a leaf. -/
def JD.Holds (E : Env ζ) : JD ζ → Prop
  | .ty Γ e t => (E[Γ] ⊢ ok) ∧ E[Γ] ⊢ e : t
  | .cv Γ t a b => (E[Γ] ⊢ ok) ∧ E[Γ] ⊢ a ≡ b : t

/-- **A check of a leaf gives its judgement.** -/
theorem JD.sound (hE : EnvWF E) {st : List Nat} {k : Nat} {j : JD ζ}
    (h : j.chk (rc (Tab.std E) st k) = true) : j.Holds E := by
  match j, h with
  | .ty Γ e t, h =>
    simp only [JD.chk, Bool.and_eq_true] at h
    have ho := okB_sound (rc_sound hE st k) h.1
    exact ⟨ho, tyB_sound (rc_sound hE st k) ho h.2⟩
  | .cv Γ t a b, h =>
    simp only [JD.chk, Bool.and_eq_true] at h
    have ho := okB_sound (rc_sound hE st k) h.1
    exact ⟨ho, cvB_sound (rc_sound hE st k) ho h.2⟩

/-- A closed term as `f`: its type and its truth table. -/
structure FTab (E : Env ζ) (ηB : Head ζ (.inductive Metalean.Bool.sig)) (fT : Expr ζ 0 0)
    (f : Bool → Bool → Bool) : Prop where
  ty : E[Ctx.nil] ⊢ fT : .forallE (Expr.bool ηB) (.forallE (Expr.bool ηB) (Expr.bool ηB))
  lit : ∀ p q : Bool, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢
    .app (.app fT (Expr.boolLit ηB p)) (Expr.boolLit ηB q) ≡ Expr.boolLit ηB (f p q) : Expr.bool ηB

/-- The values of the operations that the leaves keep opaque. -/
structure OpVals (E : Env ζ) (ηN : Head ζ (.inductive Metalean.Nat.sig))
    (ηB : Head ζ (.inductive Metalean.Bool.sig)) (Q : GParts ζ) (P : BParts ζ) : Prop where
  mod : ∀ a b, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢
    modT (gM ηN ηB Q) (Expr.natLit ηN a) (Expr.natLit ηN b) ≡ Expr.natLit ηN (a % b) : Expr.nat ηN
  div : ∀ a b, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢
    divT (bxM P) (Expr.natLit ηN a) (Expr.natLit ηN b) ≡ Expr.natLit ηN (a / b) : Expr.nat ηN
  add : ∀ a b, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢
    addT (bxM P) (Expr.natLit ηN a) (Expr.natLit ηN b) ≡ Expr.natLit ηN (a + b) : Expr.nat ηN
  beq : ∀ a b, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢
    beqT (gM ηN ηB Q) (Expr.natLit ηN a) (Expr.natLit ηN b) ≡ Expr.boolLit ηB (a == b) : Expr.bool ηB

section Eval
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
  {Q : GParts ζ} {P : BParts ζ} {goC bw : CH ζ} {α μ hf : Expr ζ 0 0} {Fo : Expr ζ 0 1}

/-- The parts at Metalean's `Nat` and `Bool`. -/
def lpM (ηN : Head ζ (.inductive Metalean.Nat.sig)) (ηB : Head ζ (.inductive Metalean.Bool.sig))
    (Q : GParts ζ) (P : BParts ζ) (goC bw : CH ζ) (α μ hf : Expr ζ 0 0) (Fo : Expr ζ 0 1) : LParts ζ :=
  { A := gM ηN ηB Q, X := bxM P, goC, α, μ, hf, Fo, bw }

local notation "Gₘ" => gM ηN ηB Q
local notation "Xₘ" => bxM P
local notation "Lₘ" => lpM ηN ηB Q P goC bw α μ hf Fo
local notation "nl" => Expr.natLit ηN

theorem lpM_A : (Lₘ).A = Gₘ := rfl
theorem lpM_X : (Lₘ).X = Xₘ := rfl
theorem lpM_goC : (Lₘ).goC = goC := rfl
theorem lpM_α : (Lₘ).α = α := rfl
theorem lpM_μ : (Lₘ).μ = μ := rfl
theorem lpM_hf : (Lₘ).hf = hf := rfl
theorem lpM_bw : (Lₘ).bw = bw := rfl
theorem lpM_XvfT {n : Nat} : ((Lₘ).Xv.fT : Expr ζ 0 n) = fV := rfl
theorem lpM_Xvdeq {n : Nat} : ((Lₘ).Xv.deqN : Expr ζ 0 n) = (Xₘ).deqN := rfl

theorem fV_subst {n m : Nat} (σ : Subst ζ 0 (n + 1) m) :
    (fV : Expr ζ 0 (n + 1)).subst σ = σ ⟨0, by omega⟩ := by
  simp only [fV, Nat.zero_lt_succ, dite_true, Expr.subst]

theorem lpM_FoV_subst {n m : Nat} (σ : Subst ζ 0 (n + 1) m) :
    (FoV (Lₘ) : Expr ζ 0 (n + 1)).subst σ = Fo.subst fun _ => σ ⟨0, by omega⟩ := by
  simp only [FoV, Expr.subst_subst]
  rfl

/-- The simp set that pushes a closed substitution through the leaves; `iteT` stays folded. -/
syntax "subst_normV" (Lean.Parser.Tactic.location)? : tactic

/-- `iteT` with its atoms; for the lemma below. -/
theorem iteT_subst {n m : Nat} (σ : Subst ζ 0 n m) (q' : Expr ζ 0 (n + 1)) (q : Expr ζ 0 n)
    (a b : Expr ζ 0 (n + 1)) :
    (iteT (Lₘ) q' q a b).subst σ =
      iteT (Lₘ) (q'.subst σ.lift) (q.subst σ) (a.subst σ.lift) (b.subst σ.lift) := by
  simp only [iteT, lpM_A, caseT, reflT, ap2, GcdFix.decT, rdecT, Expr.subst, gM_nat, gM_bool, gM_lit,
    gM_eqB, gM_refl, gM_cases, gM_dec, gM_rdec, gM_deqB, Subst.lift, Fin.last, Nat.lt_irrefl, dite_false]

macro_rules
  | `(tactic| subst_normV $[$loc]?) => `(tactic| simp (disch := decide) only [ap2, ltT, beqT, modT,
    gcdT, reflT, prET, eagerT, goT, fp1T, fp2T, bgp1T, GcdFix.decT, rdecT, caseT, eagerCase, oneT, twoT,
    divT, addT, fapp, decNT, condT, iteT_subst,
    lpM_FoV_subst, fV_subst, lpM_A, lpM_X, lpM_goC, lpM_α, lpM_μ, lpM_hf, lpM_bw, lpM_XvfT, lpM_Xvdeq,
    goF, recTy, funTy, bbb, rhoR, stA, stB, stC,
    Expr.subst, gM_nat, gM_zero, gM_succ, gM_bool, gM_lit, gM_eqN, gM_eqB, gM_pmk, gM_lt, gM_go,
    gM_fp1, gM_fp2, gM_gcd, gM_eager, gM_beq, gM_mod, gM_refl, gM_prE, gM_gp1, gM_cases, gM_dec,
    gM_rdec, gM_deqB, bx_div, bx_add, bx_deqN, bx_fT, CH.subst_e, lift0_subst, Subst.lift, ext_mk_last,
    ext_mk_lt, Expr.wk_subst_extend,
    Fin.castSucc_mk, Fin.last, Nat.reduceLT, Nat.reduceAdd, Nat.zero_add, Nat.lt_irrefl, dite_true,
    dite_false, Nat.lt_add_one] $[$loc]?)

variable {fT : Expr ζ 0 0} {f : Bool → Bool → Bool}

theorem lit_wk (b : Bool) : ((Gₘ).lit b : Expr ζ 0 0).wk = (Gₘ).lit b := by
  rw [Expr.wk, Expr.wkFrom_eq_subst, gM_lit]

theorem zero_wk : ((nl 0) : Expr ζ 0 0).wk = (Gₘ).zero := by
  rw [Expr.wk, Expr.wkFrom_eq_subst]
  exact gM_zero (Q := Q) (ηB := ηB) _ ηN

theorem flit_wk (p q : Bool) : (Expr.app (.app fT ((Gₘ).lit p)) ((Gₘ).lit q)).wk =
    Expr.app (.app fT.wk ((Gₘ).lit p)) ((Gₘ).lit q) := by
  rw [← lit_wk (ηN := ηN) (Q := Q) p, ← lit_wk (ηN := ηN) (Q := Q) q]
  rfl

theorem nl_ty (c : Nat) : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ nl c : (Gₘ).nat := Metalean.Expr.natLit_typed ηN c

/-- `if f p q then a else b` on literals. -/
theorem iteEval (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) (hF : FTab E ηB fT f) (p q : Bool) (a b : Nat) :
    E[Ctx.nil] ⊢ iteT (Lₘ) (.app (.app fT.wk ((Gₘ).lit p)) ((Gₘ).lit q))
        (.app (.app fT ((Gₘ).lit p)) ((Gₘ).lit q)) (nl a).wk (nl b).wk ≡
      nl (cond (f p q) a b) : (Gₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Gₘ).nat := nl_ty
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have hσ : E[Ctx.nil] ⊢
      ((s0.extend (.app (.app fT ((Gₘ).lit p)) ((Gₘ).lit q))).extend (nl a)).extend (nl b) ≡
      ((s0.extend ((Gₘ).lit (f p q))).extend (nl a)).extend (nl b) ⊣ Δqab (Lₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
      Metalean.SubstEq.nil))
    all_goals subst_normV
    all_goals first | exact hl _ | exact hF.lit p q
  have c1 := Defeq.substitution_congr h13.1 hσ h13.2
  have hσ2 : E[Ctx.nil] ⊢ (s0.extend (nl a)).extend (nl b) ≡ (s0.extend (nl a)).extend (nl b) ⊣
      Γ2 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normV
    all_goals exact hl _
  subst_normV at c1
  rw [flit_wk (ηN := ηN) (Q := Q), lit_wk (ηN := ηN) (Q := Q)] at c1
  refine c1.trans ?_
  cases f p q with
  | true =>
    have c2 := Defeq.substitution_congr h14.1 hσ2 h14.2
    subst_normV at c2
    exact c2
  | false =>
    have c2 := Defeq.substitution_congr h15.1 hσ2 h15.2
    subst_normV at c2
    exact c2

theorem iteEval0 (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) (hF : FTab E ηB fT f) (p q : Bool) (a : Nat) :
    E[Ctx.nil] ⊢ iteT (Lₘ) (.app (.app fT.wk ((Gₘ).lit p)) ((Gₘ).lit q))
        (.app (.app fT ((Gₘ).lit p)) ((Gₘ).lit q)) (nl a).wk (Gₘ).zero ≡
      nl (cond (f p q) a 0) : (Gₘ).nat := by
  have := iteEval h hF p q a 0
  rwa [zero_wk (Q := Q) (ηB := ηB)] at this

/-- `Bool.Reflects` at a decided proposition: the type of a proof along an equality of the Boolean. -/
theorem reflCongr (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) {p c c' : Expr ζ 0 0}
    (hp : E[Ctx.nil] ⊢ p : Expr.prop) (hc : E[Ctx.nil] ⊢ c ≡ c' : (Gₘ).bool) :
    E[Ctx.nil] ⊢ reflT (Gₘ) c p ≡ reflT (Gₘ) c' p : Expr.prop := by
  have h0 := h 0 (by decide)
  have hσ : E[Ctx.nil] ⊢ (s0.extend p).extend c ≡ (s0.extend p).extend c' ⊣ Δpb (Lₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normV
    all_goals first | exact hc | exact hp
  have c1 := Defeq.substitution_congr h0.1 hσ h0.2
  subst_normV at c1 ⊢
  exact c1

/-- `a = b` in `Nat` is a proposition. -/
theorem eqN_prop (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) (a b : Nat) :
    E[Ctx.nil] ⊢ ((Gₘ).eqN (nl a) (nl b) : Expr ζ 0 0) : Expr.prop := by
  have h1 := h 1 (by decide)
  have hσ : E[Ctx.nil] ⊢ (s0.extend (nl a)).extend (nl b) ≡ (s0.extend (nl a)).extend (nl b) ⊣ Γ2 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normV
    all_goals exact nl_ty _
  have c1 := Defeq.substitution_congr h1.1 hσ h1.2
  subst_normV at c1
  exact c1

/-- `c = true` in `Bool` is a proposition. -/
theorem eqB_prop (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) {c : Expr ζ 0 0} (hc : E[Ctx.nil] ⊢ c : (Gₘ).bool) :
    E[Ctx.nil] ⊢ (Gₘ).eqB c ((Gₘ).lit true) : Expr.prop := by
  have h2 := h 2 (by decide)
  have hσ : E[Ctx.nil] ⊢ (s0.extend c).extend ((Gₘ).lit true) ≡
      (s0.extend c).extend ((Gₘ).lit true) ⊣ Γbb (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normV
    all_goals first | exact hc | exact (h 7 (by decide)).2.symm.left
  have c1 := Defeq.substitution_congr h2.1 hσ h2.2
  subst_normV at c1
  exact c1

/-- `decide (c = true)` is the value of `c`, and `reflects_decide` has its type at that value. -/
theorem decEval (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) {c : Expr ζ 0 0} {b : Bool}
    (hc : E[Ctx.nil] ⊢ c ≡ (Gₘ).lit b : (Gₘ).bool) :
    (E[Ctx.nil] ⊢ GcdFix.decT (Gₘ) c ≡ (Gₘ).lit b : (Gₘ).bool) ∧
      (E[Ctx.nil] ⊢ rdecT (Gₘ) c : reflT (Gₘ) (GcdFix.decT (Gₘ) c) ((Gₘ).eqB c ((Gₘ).lit true))) ∧
      E[Ctx.nil] ⊢ rdecT (Gₘ) c : reflT (Gₘ) ((Gₘ).lit b) ((Gₘ).eqB c ((Gₘ).lit true)) := by
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have hσ : E[Ctx.nil] ⊢ s0.extend c ≡ s0.extend ((Gₘ).lit b) ⊣ Γb (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_normV
    exact hc
  have hσ' : E[Ctx.nil] ⊢ s0.extend c ≡ s0.extend c ⊣ Γb (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_normV
    exact hc.left
  have d1 := Defeq.substitution_congr h4.1 hσ h4.2
  have d2 := Defeq.substitution_congr h5.1 hσ' h5.2
  have d3 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ GcdFix.decT (Gₘ) ((Gₘ).lit b) ≡ (Gₘ).lit b : (Gₘ).bool := by
    cases b
    exacts [(h 6 (by decide)).2, (h 7 (by decide)).2]
  have e1 : E[Ctx.nil] ⊢ GcdFix.decT (Gₘ) c ≡ (Gₘ).lit b : (Gₘ).bool := by
    refine Defeq.trans ?_ d3
    subst_normV at d1 ⊢
    exact d1
  have e2 : E[Ctx.nil] ⊢ rdecT (Gₘ) c : reflT (Gₘ) (GcdFix.decT (Gₘ) c) ((Gₘ).eqB c ((Gₘ).lit true)) := by
    subst_normV at d2 ⊢
    exact d2
  exact ⟨e1, e2, Defeq.defeqDF (reflCongr h (eqB_prop h hc.left) e1) e2⟩

/-- `Nat.decEq._proof_1 a 0` at the value of `a == 0`. -/
theorem prEval (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) (hO : OpVals E ηN ηB Q P) (a : Nat) :
    (E[Ctx.nil] ⊢ prET (Gₘ) (nl a) (Gₘ).zero :
        reflT (Gₘ) (beqT (Gₘ) (nl a) (Gₘ).zero) ((Gₘ).eqN (nl a) (Gₘ).zero)) ∧
      E[Ctx.nil] ⊢ prET (Gₘ) (nl a) (Gₘ).zero :
        reflT (Gₘ) ((Gₘ).lit (a == 0)) ((Gₘ).eqN (nl a) (Gₘ).zero) := by
  have h3 := h 3 (by decide)
  have hσ : E[Ctx.nil] ⊢ s0.extend (nl a) ≡ s0.extend (nl a) ⊣ Γ1 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_normV
    exact nl_ty a
  have d := Defeq.substitution_congr h3.1 hσ h3.2
  have d' : E[Ctx.nil] ⊢ prET (Gₘ) (nl a) (Gₘ).zero :
      reflT (Gₘ) (beqT (Gₘ) (nl a) (Gₘ).zero) ((Gₘ).eqN (nl a) (Gₘ).zero) := by
    subst_normV at d ⊢
    exact d
  exact ⟨d', Defeq.defeqDF (reflCongr h (eqN_prop h a 0) (hO.beq a 0)) d'⟩

/-- The functional at the closed `f` has its type. -/
theorem fun_ty (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) (hF : FTab E ηB fT f) :
    E[Ctx.nil] ⊢ Fo.subst (fun _ => fT) : (funTy (Lₘ) : Expr ζ 0 0) := by
  have h31 := h 31 (by decide)
  have hσ : E[Ctx.nil] ⊢ s0.extend fT ≡ s0.extend fT ⊣ Δf (Lₘ) := by
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_normV
    exact hF.ty
  have d := Defeq.substitution_congr h31.1 hσ h31.2
  subst_normV at d ⊢
  exact d

/-- `fix.go` along equal fuels and arguments. -/
theorem goCongr (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) (hF : FTab E ηB fT f)
    {k k' a a' b b' hh : Expr ζ 0 0} (hk : E[Ctx.nil] ⊢ k ≡ k' : (Gₘ).nat)
    (ha : E[Ctx.nil] ⊢ a ≡ a' : (Gₘ).nat) (hb : E[Ctx.nil] ⊢ b ≡ b' : (Gₘ).nat)
    (hp : E[Ctx.nil] ⊢ hh : ltT (Gₘ) a k) :
    (E[Ctx.nil] ⊢ goF (Lₘ) (Fo.subst fun _ => fT) k ((Gₘ).pmk a b) hh ≡
        goF (Lₘ) (Fo.subst fun _ => fT) k' ((Gₘ).pmk a' b') hh : (Gₘ).nat) ∧
      E[Ctx.nil] ⊢ hh : ltT (Gₘ) a' k' := by
  have h26 := h 26 (by decide)
  have h11 := h 11 (by decide)
  have hσ : E[Ctx.nil] ⊢
      ((((s0.extend (Fo.subst fun _ => fT)).extend k).extend a).extend b).extend hh ≡
      ((((s0.extend (Fo.subst fun _ => fT)).extend k').extend a').extend b').extend hh ⊣ Δgo (Lₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
      (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil))))
    · subst_normV
      subst_normV at hp
      exact hp
    · subst_normV
      exact hb
    · subst_normV
      exact ha
    · subst_normV
      exact hk
    · have := fun_ty h hF
      subst_normV at this ⊢
      exact this
  have hσ2 : E[Ctx.nil] ⊢ (s0.extend a).extend k ≡ (s0.extend a').extend k' ⊣ Γ2 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    · subst_normV
      exact hk
    · subst_normV
      exact ha
  have d := Defeq.substitution_congr h26.1 hσ h26.2
  have e := Defeq.substitution_congr h11.1 hσ2 h11.2
  constructor
  · subst_normV at d ⊢
    exact d
  · refine Defeq.defeqDF (l := .zero) ?_ hp
    subst_normV at e ⊢
    exact e

/-- `Nat.add` along equal arguments. -/
theorem addCongr (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) {a a' b b' : Expr ζ 0 0}
    (ha : E[Ctx.nil] ⊢ a ≡ a' : (Gₘ).nat) (hb : E[Ctx.nil] ⊢ b ≡ b' : (Gₘ).nat) :
    E[Ctx.nil] ⊢ addT (Xₘ) a b ≡ addT (Xₘ) a' b' : (Gₘ).nat := by
  have h10 := h 10 (by decide)
  have hσ : E[Ctx.nil] ⊢ (s0.extend a).extend b ≡ (s0.extend a').extend b' ⊣ Γ2 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    · subst_normV
      exact hb
    · subst_normV
      exact ha
  have d := Defeq.substitution_congr h10.1 hσ h10.2
  subst_normV at d ⊢
  exact d

/-- The condition of the third `dite` with `fT` for `f`. -/
def condF (A : GAtoms ζ) (X : BExtra ζ) (fT a b : Expr ζ 0 0) : Expr ζ 0 0 :=
  .app (.app fT (decNT A X (modT A a (twoT A)))) (decNT A X (modT A b (twoT A)))

/-- The condition of the third `dite` on literals. -/
theorem condEval (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) (hF : FTab E ηB fT f) (hO : OpVals E ηN ηB Q P)
    (a b : Nat) : E[Ctx.nil] ⊢ condF (Gₘ) (Xₘ) fT (nl a) (nl b) ≡
      (Gₘ).lit (f (a % 2 == 1) (b % 2 == 1)) : (Gₘ).bool := by
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h12 := h 12 (by decide)
  have hpar : ∀ c, E[Ctx.nil] ⊢ decNT (Gₘ) (Xₘ) (modT (Gₘ) (nl c) (twoT (Gₘ))) ≡
      (Gₘ).lit (c % 2 == 1) : (Gₘ).bool := by
    intro c
    have hσx : E[Ctx.nil] ⊢ s0.extend (modT (Gₘ) (nl c) (twoT (Gₘ))) ≡ s0.extend (nl (c % 2)) ⊣
        Γ1 (Gₘ) := by
      refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
      have := hO.mod c 2
      subst_normV at this ⊢
      exact this
    have hσ1 : E[Ctx.nil] ⊢ s0.extend (nl (c % 2)) ≡ s0.extend (nl (c % 2)) ⊣ Γ1 (Gₘ) := by
      refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
      subst_normV
      exact nl_ty _
    have d1 := Defeq.substitution_congr h8.1 hσx h8.2
    have d2 := Defeq.substitution_congr h9.1 hσ1 h9.2
    have d3 := hO.beq (c % 2) 1
    subst_normV at d1 d2 d3 ⊢
    exact d1.trans (d2.trans d3)
  have hσ : E[Ctx.nil] ⊢ ((s0.extend fT).extend (decNT (Gₘ) (Xₘ) (modT (Gₘ) (nl a) (twoT (Gₘ))))).extend
        (decNT (Gₘ) (Xₘ) (modT (Gₘ) (nl b) (twoT (Gₘ)))) ≡
      ((s0.extend fT).extend ((Gₘ).lit (a % 2 == 1))).extend ((Gₘ).lit (b % 2 == 1)) ⊣ Δfb (Lₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
      Metalean.SubstEq.nil))
    · have := hpar b
      subst_normV at this ⊢
      exact this
    · have := hpar a
      subst_normV at this ⊢
      exact this
    · subst_normV
      exact hF.ty
  have d := Defeq.substitution_congr h12.1 hσ h12.2
  subst_normV at d
  unfold condF
  subst_normV
  exact d.trans (hF.lit _ _)

/-- **The fuel induction of `WellFounded.Nat.fix.go` at the functional of `Nat.bitwise`.** -/
theorem goEvalV (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) (hF : FTab E ηB fT f) (hO : OpVals E ηN ηB Q P)
    (k : Nat) : ∀ a b, a < k → ∀ hh : Expr ζ 0 0, E[Ctx.nil] ⊢ hh : ltT (Gₘ) (nl a) (nl k) →
      E[Ctx.nil] ⊢ goF (Lₘ) (Fo.subst fun _ => fT) (nl k) ((Gₘ).pmk (nl a) (nl b)) hh ≡
        nl (Nat.bitwise f a b) : (Gₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Gₘ).nat := nl_ty
  induction k with
  | zero => intro a b ha; omega
  | succ k ih =>
    intro a b ha hh hhh
    have hσgs : E[Ctx.nil] ⊢
        ((((s0.extend (Fo.subst fun _ => fT)).extend (nl k)).extend (nl a)).extend (nl b)).extend hh ≡
        ((((s0.extend (Fo.subst fun _ => fT)).extend (nl k)).extend (nl a)).extend (nl b)).extend hh ⊣
        Δgs (Lₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
        (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil))))
      · subst_normV
        subst_normV at hhh
        exact hhh
      · subst_normV
        exact hl _
      · subst_normV
        exact hl _
      · subst_normV
        exact hl _
      · have := fun_ty h hF
        subst_normV at this ⊢
        exact this
    have h32 := h 32 (by decide)
    have h33 := h 33 (by decide)
    have h34 := h 34 (by decide)
    have c1 := Defeq.substitution_congr h32.1 hσgs h32.2
    have hR := Defeq.substitution_congr h33.1 hσgs h33.2
    obtain ⟨hpa, hpa'⟩ := prEval h hO a
    -- the recursive call at `a / 2`, `b / 2`
    have hrec : ∀ hpA' : E[Ctx.nil] ⊢ prET (Gₘ) (nl a) (Gₘ).zero :
          reflT (Gₘ) ((Gₘ).lit false) ((Gₘ).eqN (nl a) (Gₘ).zero), a ≠ 0 →
        ∀ hpB' : E[Ctx.nil] ⊢ prET (Gₘ) (nl b) (Gₘ).zero :
          reflT (Gₘ) ((Gₘ).lit false) ((Gₘ).eqN (nl b) (Gₘ).zero),
        E[Ctx.nil] ⊢ .app (.app ((recLam (Lₘ)).subst
            ((((s0.extend (Fo.subst fun _ => fT)).extend (nl k)).extend (nl a)).extend (nl b)|>.extend hh))
            ((Gₘ).pmk (divT (Xₘ) (nl a) (twoT (Gₘ))) (divT (Xₘ) (nl b) (twoT (Gₘ)))))
            (bgp1T (Gₘ) (nl a) (prET (Gₘ) (nl a) (Gₘ).zero)) ≡
          nl (Nat.bitwise f (a / 2) (b / 2)) : (Gₘ).nat := by
      intro hpA' ha0 hpB'
      have h35 := h 35 (by decide)
      have h25 := h 25 (by decide)
      have hσgr := Metalean.SubstEq.extend (t := reflT (Gₘ) ((Gₘ).lit false) ((Gₘ).eqN (.var ⟨2, by decide⟩) (Gₘ).zero))
        (e₁ := prET (Gₘ) (nl a) (Gₘ).zero) (e₂ := prET (Gₘ) (nl a) (Gₘ).zero)
        (by subst_normV; subst_normV at hpA'; exact hpA') hσgs
      have c := Defeq.substitution_congr h35.1 hσgr h35.2
      have hσB : E[Ctx.nil] ⊢
          (((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hh).extend
            (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero) ≡
          (((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hh).extend
            (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero) ⊣ ΓB (Gₘ) false := by
        refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
          (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
            Metalean.SubstEq.nil)))))
        · subst_normV
          subst_normV at hpB'
          exact hpB'
        · subst_normV
          subst_normV at hpA'
          exact hpA'
        · subst_normV
          subst_normV at hhh
          exact hhh
        all_goals subst_normV
        all_goals exact hl _
      have hfp := Defeq.substitution_congr h25.1 hσB h25.2
      have hfp' : E[Ctx.nil] ⊢ fp1T (Gₘ) (nl k) ((Gₘ).pmk (nl a) (nl b)) hh
          ((Gₘ).pmk (divT (Xₘ) (nl a) (twoT (Gₘ))) (divT (Xₘ) (nl b) (twoT (Gₘ))))
          (bgp1T (Gₘ) (nl a) (prET (Gₘ) (nl a) (Gₘ).zero)) :
          ltT (Gₘ) (divT (Xₘ) (nl a) (twoT (Gₘ))) (nl k) := by
        subst_normV at hfp ⊢
        exact hfp
      obtain ⟨g1, g2⟩ := goCongr h hF (hl k) (hO.div a 2) (hO.div b 2) hfp'
      have g3 := ih (a / 2) (b / 2) (by omega) _ g2
      have g4 := g1.trans g3
      subst_normV at c g4 ⊢
      exact c.trans g4
    subst_normV at c1
    generalize hRe : (recLam (Lₘ)).subst
      (((((s0.extend (Fo.subst fun _ => fT)).extend (nl k)).extend (nl a)).extend (nl b)).extend hh) = R
      at hR c1 hrec
    have hσs : E[Ctx.nil] ⊢ (((s0.extend fT).extend (nl a)).extend (nl b)).extend R ≡
        (((s0.extend fT).extend (nl a)).extend (nl b)).extend R ⊣ Δst (Lₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
        (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)))
      · subst_normV
        subst_normV at hR
        exact hR
      · subst_normV
        exact hl _
      · subst_normV
        exact hl _
      · subst_normV
        exact hF.ty
    have c2 := Defeq.substitution_congr h34.1 hσs h34.2
    -- the first `dite` (`a = 0`)
    have hσsc : E[Ctx.nil] ⊢
        ((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
          (beqT (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl a) (Gₘ).zero)) ≡
        ((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
          ((Gₘ).lit (a == 0))).extend (prET (Gₘ) (nl a) (Gₘ).zero)) ⊣ ΨAc (Lₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσs)
      · subst_normV
        subst_normV at hpa
        exact hpa
      · have := hO.beq a 0
        subst_normV at this ⊢
        exact this
    have h16 := h 16 (by decide)
    have c3 := Defeq.substitution_congr h16.1 hσsc h16.2
    have c123 : E[Ctx.nil] ⊢ goF (Lₘ) (Fo.subst fun _ => fT) (nl (k + 1)) ((Gₘ).pmk (nl a) (nl b)) hh ≡
        (stA (Lₘ) (k := 2) (.var ⟨4, by decide⟩) (.var ⟨5, by decide⟩)).subst
          ((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
            ((Gₘ).lit (a == 0))).extend (prET (Gₘ) (nl a) (Gₘ).zero)) : (Gₘ).nat := by
      subst_normV at c2 c3 ⊢
      exact c1.trans (c2.trans c3)
    refine c123.trans ?_
    clear c123 c1 c2 c3 hσsc hσgs h32 h33 h34 h16
    cases hab : (a == 0) with
    | true =>
      rw [hab] at hpa'
      have ha0 : a = 0 := by simpa using hab
      subst ha0
      have hσt := Metalean.SubstEq.extend (t := reflT (Gₘ) ((Gₘ).lit true) ((Gₘ).eqN (.var ⟨1, by decide⟩) (Gₘ).zero))
        (e₁ := prET (Gₘ) (nl 0) (Gₘ).zero) (e₂ := prET (Gₘ) (nl 0) (Gₘ).zero)
        (by subst_normV; subst_normV at hpa'; exact hpa') hσs
      have h17 := h 17 (by decide)
      have c := Defeq.substitution_congr h17.1 hσt h17.2
      have e : Nat.bitwise f 0 b = cond (f false true) b 0 := by
        rw [Nat.bitwise.eq_1]
        cases f false true <;> simp
      rw [e]
      have d := iteEval0 h hF false true b
      subst_normV at c ⊢
      exact c.trans d
    | false =>
      rw [hab] at hpa'
      have ha0 : a ≠ 0 := by simpa using hab
      have hσA : E[Ctx.nil] ⊢ ((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
            (prET (Gₘ) (nl a) (Gₘ).zero) ≡
          ((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
            (prET (Gₘ) (nl a) (Gₘ).zero) ⊣ ΨA (Lₘ) false := by
        refine Metalean.SubstEq.extend ?_ hσs
        subst_normV
        subst_normV at hpa'
        exact hpa'
      have h18 := h 18 (by decide)
      have c4 := Defeq.substitution_congr h18.1 hσA h18.2
      -- the second `dite` (`b = 0`)
      obtain ⟨hpb, hpb'⟩ := prEval h hO b
      have hσBc : E[Ctx.nil] ⊢
          (((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
            (prET (Gₘ) (nl a) (Gₘ).zero)).extend (beqT (Gₘ) (nl b) (Gₘ).zero)).extend
            (prET (Gₘ) (nl b) (Gₘ).zero)) ≡
          (((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
            (prET (Gₘ) (nl a) (Gₘ).zero)).extend ((Gₘ).lit (b == 0))).extend
            (prET (Gₘ) (nl b) (Gₘ).zero)) ⊣ ΨBc (Lₘ) := by
        refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσA)
        · subst_normV
          subst_normV at hpb
          exact hpb
        · have := hO.beq b 0
          subst_normV at this ⊢
          exact this
      have h19 := h 19 (by decide)
      have c5 := Defeq.substitution_congr h19.1 hσBc h19.2
      have c45 : E[Ctx.nil] ⊢ (stA (Lₘ) (k := 2) (.var ⟨4, by decide⟩) (.var ⟨5, by decide⟩)).subst
            ((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
              ((Gₘ).lit false)).extend (prET (Gₘ) (nl a) (Gₘ).zero)) ≡
          (stB (Lₘ) (k := 2) 4 (by decide) (.var ⟨5, by decide⟩) (.var ⟨6, by decide⟩)).subst
            (((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend ((Gₘ).lit (b == 0))).extend
              (prET (Gₘ) (nl b) (Gₘ).zero)) : (Gₘ).nat := by
        subst_normV at c4 c5 ⊢
        exact c4.trans c5
      refine c45.trans ?_
      clear c45 c4 c5 hσBc h18 h19
      cases hbb : (b == 0) with
      | true =>
        rw [hbb] at hpb'
        have hb0 : b = 0 := by simpa using hbb
        subst hb0
        have hσBt := Metalean.SubstEq.extend
          (t := reflT (Gₘ) ((Gₘ).lit true) ((Gₘ).eqN (.var ⟨2, by decide⟩) (Gₘ).zero))
          (e₁ := prET (Gₘ) (nl 0) (Gₘ).zero) (e₂ := prET (Gₘ) (nl 0) (Gₘ).zero)
          (by subst_normV; subst_normV at hpb'; exact hpb') hσA
        have h20 := h 20 (by decide)
        have c := Defeq.substitution_congr h20.1 hσBt h20.2
        have e : Nat.bitwise f a 0 = cond (f true false) a 0 := by
          rw [Nat.bitwise.eq_1]
          cases f true false <;> simp [ha0]
        rw [e]
        have d := iteEval0 h hF true false a
        subst_normV at c ⊢
        exact c.trans d
      | false =>
        rw [hbb] at hpb'
        have hb0 : b ≠ 0 := by simpa using hbb
        have hσB : E[Ctx.nil] ⊢
            (((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero) ≡
            (((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero) ⊣ ΨB (Lₘ) false := by
          refine Metalean.SubstEq.extend ?_ hσA
          subst_normV
          subst_normV at hpb'
          exact hpb'
        have h21 := h 21 (by decide)
        have c6 := Defeq.substitution_congr h21.1 hσB h21.2
        -- the third `dite`
        obtain ⟨hD, hrd, hrd'⟩ := decEval h (condEval h hF hO a b)
        have hσCc : E[Ctx.nil] ⊢
            ((((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero)).extend
              (GcdFix.decT (Gₘ) (condF (Gₘ) (Xₘ) fT (nl a) (nl b)))).extend
              (rdecT (Gₘ) (condF (Gₘ) (Xₘ) fT (nl a) (nl b)))) ≡
            ((((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero)).extend
              ((Gₘ).lit (f (a % 2 == 1) (b % 2 == 1)))).extend
              (rdecT (Gₘ) (condF (Gₘ) (Xₘ) fT (nl a) (nl b)))) ⊣ ΨCc (Lₘ) := by
          refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσB)
          · unfold condF at hrd ⊢
            subst_normV
            subst_normV at hrd
            exact hrd
          · subst_normV
            subst_normV at hD
            exact hD
        have h22 := h 22 (by decide)
        have c7 := Defeq.substitution_congr h22.1 hσCc h22.2
        have c67 : E[Ctx.nil] ⊢ (stB (Lₘ) (k := 2) 4 (by decide) (.var ⟨5, by decide⟩) (.var ⟨6, by decide⟩)).subst
              (((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
                (prET (Gₘ) (nl a) (Gₘ).zero)).extend ((Gₘ).lit false)).extend
                (prET (Gₘ) (nl b) (Gₘ).zero)) ≡
            (stC (Lₘ) (k := 2) 4 (by decide) (.var ⟨6, by decide⟩) (.var ⟨7, by decide⟩)).subst
              ((((((((s0.extend fT).extend (nl a)).extend (nl b)).extend R).extend
                (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero)).extend
                ((Gₘ).lit (f (a % 2 == 1) (b % 2 == 1)))).extend
                (rdecT (Gₘ) (condF (Gₘ) (Xₘ) fT (nl a) (nl b)))) : (Gₘ).nat := by
          unfold condF at c7 ⊢
          subst_normV at c6 c7 ⊢
          exact c6.trans c7
        refine c67.trans ?_
        clear c67 c6 c7 hσCc h21 h22
        have hr := hrec hpa' ha0 hpb'
        have hrr := (addCongr h hr hr).trans
          (hO.add (Nat.bitwise f (a / 2) (b / 2)) (Nat.bitwise f (a / 2) (b / 2)))
        have e : Nat.bitwise f a b = cond (f (a % 2 == 1) (b % 2 == 1))
            (Nat.bitwise f (a / 2) (b / 2) + Nat.bitwise f (a / 2) (b / 2) + 1)
            (Nat.bitwise f (a / 2) (b / 2) + Nat.bitwise f (a / 2) (b / 2)) := by
          rw [Nat.bitwise.eq_1]
          simp only [ha0, hb0, ite_false]
          have e1 : decide (a % 2 = 1) = (a % 2 == 1) := by
            cases h1 : a % 2 == 1 <;> simp_all
          have e2 : decide (b % 2 = 1) = (b % 2 == 1) := by
            cases h1 : b % 2 == 1 <;> simp_all
          rw [e1, e2]
          cases f (a % 2 == 1) (b % 2 == 1) <;> simp
        rw [e]
        cases hfb : f (a % 2 == 1) (b % 2 == 1) with
        | true =>
          rw [hfb] at hrd'
          have hσC := Metalean.SubstEq.extend
            (t := reflT (Gₘ) ((Gₘ).lit true)
              ((Gₘ).eqB (condT (Gₘ) (Lₘ).Xv (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩)) ((Gₘ).lit true)))
            (e₁ := rdecT (Gₘ) (condF (Gₘ) (Xₘ) fT (nl a) (nl b)))
            (e₂ := rdecT (Gₘ) (condF (Gₘ) (Xₘ) fT (nl a) (nl b)))
            (by unfold condF at hrd' ⊢; subst_normV; subst_normV at hrd'; exact hrd') hσB
          have h23 := h 23 (by decide)
          have c := Defeq.substitution_congr h23.1 hσC h23.2
          have hs := (addCongr h hrr (nl_ty 1)).trans
            (hO.add (Nat.bitwise f (a / 2) (b / 2) + Nat.bitwise f (a / 2) (b / 2)) 1)
          change E[Ctx.nil] ⊢ addT (Xₘ) _ (oneT (Gₘ)) ≡ _ : _ at hs
          unfold condF at c ⊢
          subst_normV at c hs ⊢
          exact c.trans hs
        | false =>
          rw [hfb] at hrd'
          have hσC := Metalean.SubstEq.extend
            (t := reflT (Gₘ) ((Gₘ).lit false)
              ((Gₘ).eqB (condT (Gₘ) (Lₘ).Xv (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩)) ((Gₘ).lit true)))
            (e₁ := rdecT (Gₘ) (condF (Gₘ) (Xₘ) fT (nl a) (nl b)))
            (e₂ := rdecT (Gₘ) (condF (Gₘ) (Xₘ) fT (nl a) (nl b)))
            (by unfold condF at hrd' ⊢; subst_normV; subst_normV at hrd'; exact hrd') hσB
          have h24 := h 24 (by decide)
          have c := Defeq.substitution_congr h24.1 hσC h24.2
          unfold condF at c ⊢
          subst_normV at c hrr ⊢
          exact c.trans hrr

/-- `WellFounded.Nat.eager c ≡ c` on literals. -/
theorem eagerEvalV (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) (hO : OpVals E ηN ηB Q P) (c : Nat) :
    E[Ctx.nil] ⊢ eagerT (Gₘ) (nl c) ≡ nl c : (Gₘ).nat := by
  have hσ1 : E[Ctx.nil] ⊢ s0.extend (nl c) ≡ s0.extend (nl c) ⊣ Γ1 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_normV
    exact nl_ty c
  have hb : E[Ctx.nil] ⊢ beqT (Gₘ) (nl c) (nl c) ≡ (Gₘ).lit true : (Gₘ).bool := by
    have := hO.beq c c
    rw [beq_self_eq_true] at this
    exact this
  obtain ⟨hD, hrd, hrd'⟩ := decEval h hb
  have h28 := h 28 (by decide)
  have h29 := h 29 (by decide)
  have h30 := h 30 (by decide)
  have c1 := Defeq.substitution_congr h28.1 hσ1 h28.2
  have hσkc : E[Ctx.nil] ⊢ ((s0.extend (nl c)).extend (GcdFix.decT (Gₘ) (beqT (Gₘ) (nl c) (nl c)))).extend
        (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ≡
      ((s0.extend (nl c)).extend ((Gₘ).lit true)).extend (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ⊣
      Γkc (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσ1)
    · subst_normV
      subst_normV at hrd
      exact hrd
    · subst_normV
      subst_normV at hD
      exact hD
  have c2 := Defeq.substitution_congr h29.1 hσkc h29.2
  have hσkt : E[Ctx.nil] ⊢ (s0.extend (nl c)).extend (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ≡
      (s0.extend (nl c)).extend (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ⊣ Γkt (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ hσ1
    subst_normV
    subst_normV at hrd'
    exact hrd'
  have c3 := Defeq.substitution_congr h30.1 hσkt h30.2
  subst_normV at c1 c2 c3 ⊢
  exact c1.trans (c2.trans c3)

/-- **`Nat.bitwise fT` on literals**, for every closed `fT : Bool → Bool → Bool` with truth table `f`. -/
theorem bitEvalV (h : ∀ i < nLeaf, (leaf (Lₘ) i).Holds E) (hF : FTab E ηB fT f) (hO : OpVals E ηN ηB Q P)
    (a b : Nat) :
    E[Ctx.nil] ⊢ .app (.app (.app bw.e fT) (nl a)) (nl b) ≡ nl (Nat.bitwise f a b) : (Gₘ).nat := by
  have hσ2 : E[Ctx.nil] ⊢ (s0.extend (nl a)).extend (nl b) ≡ (s0.extend (nl a)).extend (nl b) ⊣
      Γ2 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normV
    all_goals exact nl_ty _
  have h27 := h 27 (by decide)
  have h36 := h 36 (by decide)
  have hfp := Defeq.substitution_congr h27.1 hσ2 h27.2
  have hfp2 : E[Ctx.nil] ⊢ fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b)) :
      ltT (Gₘ) (nl a) (eagerT (Gₘ) ((Gₘ).succ (nl a))) := by
    subst_normV at hfp ⊢
    exact hfp
  have hσe : E[Ctx.nil] ⊢
      (((s0.extend fT).extend (nl a)).extend (nl b)).extend (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ≡
      (((s0.extend fT).extend (nl a)).extend (nl b)).extend (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ⊣
      Δen (Lₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
      (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)))
    · subst_normV
      subst_normV at hfp2
      exact hfp2
    · subst_normV
      exact nl_ty _
    · subst_normV
      exact nl_ty _
    · subst_normV
      exact hF.ty
  have c1 := Defeq.substitution_congr h36.1 hσe h36.2
  obtain ⟨g1, g2⟩ := goCongr h hF (eagerEvalV h hO (a + 1)) (nl_ty a) (nl_ty b) hfp2
  have g3 := goEvalV h hF hO (a + 1) a b (Nat.lt_succ_self a) _ g2
  have g := g1.trans g3
  change E[Ctx.nil] ⊢ goF (Lₘ) (Fo.subst fun _ => fT) (eagerT (Gₘ) ((Gₘ).succ (nl a)))
    ((Gₘ).pmk (nl a) (nl b)) (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ≡ _ : _ at g
  subst_normV at c1 g ⊢
  exact c1.trans g

end Eval

end Middle.Prim.Eq.PF
