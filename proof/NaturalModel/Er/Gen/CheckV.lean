import NaturalModel.Er.Gen.Pre
import NaturalModel.Er.Gen.Value
import NaturalModel.Struct3.EmitDefK

/-!
# The value of a program that the checker accepts

`cert_of_ck`: the certificate, for every environment that extends `ClassicalEnv.E` without axioms. `value_of_ck`: an
accepted program of type `Nat` runs to the numeral that the kernel computes, and to no other value. The
premises are computations of the kernel; none of them is a run of the emitted program.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.ProgModel.SlowF (holds_of_toBool)
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.SetModel.Real (RParams Ev Plain)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.EmitDefK (noFV noFV_sound)

universe u

/-- All bodies are closed terms. -/
def lenvClosedB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun d => match d.2 with
    | .constantDecl ⟨some b⟩ => closedn 0 b && noFV b
    | _ => true

theorem lenvClosed_of_ck {lenv : GlobalDeclarations} (h : lenvClosedB lenv = true) : LenvClosed lenv := by
  intro kn cb b hl hb
  unfold lookupConst at hl
  split at hl
  · rename_i k cb' hf
    cases hl
    have h1 := List.all_eq_true.1 h _ (List.mem_of_find?_eq_some hf)
    obtain ⟨o⟩ := cb
    dsimp only at hb
    subst hb
    simp only [Bool.and_eq_true] at h1
    exact ⟨h1.1, fun x => noFV_sound x b h1.2⟩
  · cases hl

/-- The evaluation in the declarations `lenv`. -/
def runP (lenv : GlobalDeclarations) : RParams where
  fl := defaultFlags
  lenv := lenv
  pairV a b := .app (.app .box a) b
  nodeV a b := .app (.app .box a) b

variable {ζ : Sigs} {E : Env ζ}

/-- What the checker is given for the main term: all constants of the list. -/
def CkS.main {ρ : RParams} (hE : EnvWF E) (hfl : ρ.fl = defaultFlags) (hev : EvClosed ρ) (N : Names ζ)
    (K : List (Kept E)) (inl : Kername → Bool) : CkS E ρ (declAllow ρ.lenv N (keptSet K)) where
  hE := hE
  fl := hfl
  ev := hev
  const θ z := decCk (keptSet K θ z)
  ctor θ _ := declCk ρ.lenv N θ true
  cas θ _ := declCk ρ.lenv N θ false
  quot _ := .ok ⟨trivial⟩
  inl := inl

/-- **The premises on a program**, all computations: the declarations are closed, the checker accepts the
bodies of the kept constants and the main term `tb` for the kernel term `t`. -/
structure Accepted (hE : EnvWF E) (lenv : GlobalDeclarations) (N : Names ζ) (K : List (Kept E))
    (inl : Kername → Bool) (fuel : Nat) (t : Expr ζ 0 0) (tb : LBTerm) : Prop where
  closed : LenvClosed lenv
  kept : (K.all fun k =>
    (keptCk (ρ := runP lenv) hE rfl (evClosed_of_plain rfl rfl closed) N K inl fuel k).toBool) = true
  main : (ckG (N := N) (CkS.main (ρ := runP lenv) hE rfl (evClosed_of_plain rfl rfl closed) N K inl) fuel
    Cx.nil t tb).toBool = true

/-- A kernel proof `pr` of `t = k`. -/
def litCk (hE : EnvWF E) (ηN : Head ζ (.inductive nSig)) (pr : EqHead E × Expr ζ 0 0) (t : Expr ζ 0 0) (k : ℕ) :
    Ck (CvG E (Ctx.nil : Ctx ζ 0 0 0) List.nil t (natLitM ηN k) ∧
      E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ natLitM ηN k : mN ηN) := do
  let ⟨h⟩ ← eqnCk hE .nil (some pr) (mN ηN) t (natLitM ηN k)
  let ⟨hk⟩ ← tyCk hE .nil (natLitM ηN k) (mN ηN)
  pure ⟨h, hk⟩

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **The certificate of an accepted program.** No constant is given. -/
theorem cert_of_ck {hE : EnvWF E} (pre : ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ IsAxiom entry)
    {lenv : GlobalDeclarations} {N : Names ζ} {K : List (Kept E)} {inl : Kername → Bool} {fuel : Nat}
    {t : Expr ζ 0 0} {tb : LBTerm} (h : Accepted hE lenv N K inl fuel t tb) :
    ∃ (nf : NameFam) (H : HeadSem ζ (MR hm hi (runP lenv))),
      Models (Multi.QL hm hi (runP lenv)) (IndG hm hi nf) E H ∧
      CertG E H (SR hm hi (runP lenv)) (genR E H) (genSys E (runP lenv) N (declAllow lenv N (keptSet K)))
        (fun _ _ => False) := by
  obtain ⟨nf, H, hM, hC⟩ := certG_of_src (ρ := runP lenv) hm hi hE pre hax rfl
    (srcTied_of_ck (ρ := runP lenv) hE rfl (evClosed_of_plain rfl rfl h.closed) N K inl fuel
      (List.all_eq_true.1 h.kept))
  exact ⟨nf, H, hM, hC fun _ _ h => h.elim⟩

/-- **The value of an accepted program of type `Nat`.** -/
theorem value_of_ck {hE : EnvWF E} (pre : ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ IsAxiom entry)
    {lenv : GlobalDeclarations} {N : Names ζ} {K : List (Kept E)} {inl : Kername → Bool} {fuel : Nat}
    {t : Expr ζ 0 0} {tb : LBTerm} (h : Accepted hE lenv N K inl fuel t tb)
    {ηN : Head ζ (.inductive nSig)} (hn : (E.get ηN).block = nBlock) (hdN : (declCk lenv N ηN false).toBool = true)
    (hNN : NatNames N ηN) {k : ℕ} (ht : E[.nil] ⊢ t ≡ natLitM ηN k : mN ηN) (v : LBTerm) :
    LBEval defaultFlags lenv tb v ↔ v = numG N ηN k := by
  obtain ⟨nf, H, hM, hC⟩ := cert_of_ck hm hi pre hax h
  have := value_nat_lit hC hM hn (holds_of_toBool hdN) hNN ht (holds_of_toBool h.main) v
  rwa [Plain.ev (ρ := runP lenv) rfl] at this

/-- **The value of an accepted program from a kernel proof** of `t = k`. It is needed where the kernel does not
compute `t`, for example in a recursion on a well-founded relation. -/
theorem value_of_eq {hE : EnvWF E} (pre : ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ IsAxiom entry)
    {lenv : GlobalDeclarations} {N : Names ζ} {K : List (Kept E)} {inl : Kername → Bool} {fuel : Nat}
    {t : Expr ζ 0 0} {tb : LBTerm} (h : Accepted hE lenv N K inl fuel t tb)
    {ηN : Head ζ (.inductive nSig)} (hn : (E.get ηN).block = nBlock) (hdN : (declCk lenv N ηN false).toBool = true)
    (hNN : NatNames N ηN) {k : ℕ} (pr : EqHead E × Expr ζ 0 0) (hp : (litCk hE ηN pr t k).toBool = true)
    (v : LBTerm) : LBEval defaultFlags lenv tb v ↔ v = numG N ηN k := by
  obtain ⟨nf, H, hM, hC⟩ := cert_of_ck hm hi pre hax h
  obtain ⟨he, hk⟩ := holds_of_toBool hp
  have hm' : ErG E (genSys E (runP lenv) N (declAllow lenv N (keptSet K))) Cx.nil (natLitM ηN k) tb :=
    .conv (by
      rw [show (Cx.nil : Cx ζ (Lab ζ) 0 0).s = Subst.id from rfl, Expr.subst_id, Expr.subst_id]
      exact he.symm) (holds_of_toBool h.main)
  have := value_nat_lit hC hM hn (holds_of_toBool hdN) hNN hk hm' v
  rwa [Plain.ev (ρ := runP lenv) rfl] at this

end NaturalModel.E4.Gen
