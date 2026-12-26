import LcnfProof.Init.FrontD

/-!
# Lookup of a constant in a λ□ environment

A constant that `lookupConst` finds in the environment `lenv` is the body of an entry of `lenv` with
that name (`lookupConst_mem`). A property checked on every entry of the list therefore holds of
every constant that evaluation looks up.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline AsmNat
open Front.Lcnf Front.Lcnf.Check
open LcnfProof.PassB.N (LBEvalS RNatS)

namespace LcnfProof.Init

/-! ## The entry of a constant -/

/-- `RbOK`, decided. -/
def rbOKB (F : Name → Option ConstantInfo) : Bool :=
  decide (ctorTab F ``Bool.false = some (boolInd, 0, 0, 0)) &&
    decide (ctorTab F ``Bool.true = some (boolInd, 1, 0, 0)) &&
    match ctorTab F ``Decidable.intro with
    | some (ind, 0, _, _) => decide (ind = decInd)
    | _ => false

theorem rbOK_of_B {F : Name → Option ConstantInfo} (h : rbOKB F = true) : RbOK F := by
  simp only [rbOKB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · rename_i ind np nf hd
    simp only [decide_eq_true_eq] at h3
    subst h3
    exact ⟨np, nf, hd⟩
  · cases h3

/-- The bodies of the environment have small integers and no binder `limbs`. -/
def envOKB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun p => match p.2 with
    | .constantDecl ⟨some b⟩ => smallLits b && noLimbs b
    | _ => true

theorem lookupConst_mem {lenv : GlobalDeclarations} {c : Kername} {d : ConstantBody}
    (h : lookupConst lenv c = some d) : ∃ c', (c', GlobalDecl.constantDecl d) ∈ lenv ∧ c' = c := by
  unfold lookupConst at h
  split at h
  · rename_i cb hf
    cases h
    refine ⟨_, List.mem_of_find?_eq_some hf, ?_⟩
    simpa using List.find?_some hf
  · cases h

theorem envOK_of_B {lenv : GlobalDeclarations} (h : envOKB lenv = true) : EnvOK lenv := by
  intro c d b hl hb
  obtain ⟨c', hm, -⟩ := lookupConst_mem hl
  have := List.all_eq_true.mp h _ hm
  obtain ⟨cb⟩ := d
  simp only at hb
  subst hb
  simpa only [Bool.and_eq_true] using this

/-- **The check of the bridge** on a program of the LCNF front. -/
def bridgeChk (q : (Name → Option ConstantInfo) × GlobalDeclarations × LBTerm) : Bool :=
  rbOKB q.1 && envOKB q.2.1 && smallLits q.2.2 && noLimbs q.2.2

/-! ## The pass -/

/-- λ□ programs evaluated by the strict semantics with the binary realizer. -/
def LBoxS : Lang where
  Prog := GlobalDeclarations × LBTerm
  Val := LBTerm
  Eval p w := LBEvalS RNatS defaultFlags p.1 p.2 w

/-- **The bridge as a pass**: from the LCNF front's deterministic semantics to the strict binary
one, the value read by `encT`. -/
def natBridge : Pass LBoxDT LBoxS where
  Err := Empty
  compile q := .ok (q.2.1, q.2.2)
  check := bridgeChk
  Rel _ w w' := w' = encT w
  correct := by
    rintro ⟨F, lenv, main⟩ q w hk hq ⟨hw, -⟩
    cases hq
    simp only [bridgeChk, Bool.and_eq_true] at hk
    obtain ⟨⟨⟨hr, he⟩, hs⟩, hn⟩ := hk
    have hc := realCorr_nat (lenv := lenv) (rbOK_of_B hr)
    obtain ⟨e, -⟩ := bridge hc (envOK_of_B he) hw hn
    rw [encT_of_small hs] at e
    exact ⟨_, e, rfl⟩

/-- **The checked LCNF front into the strict binary λ□ semantics.** -/
noncomputable def lcnfFrontKS (tableOf : LcnfSrc → List (Name × Option Nat)) :
    Pass LeanLcnfCN LBoxS :=
  lcnfFrontKND tableOf ≫ₚ natBridge

/-- The relation of `lcnfFrontKS`, unfolded. -/
theorem lcnfFrontKS_rel {tableOf : LcnfSrc → List (Name × Option Nat)} {p : LcnfSrc} {v : Expr}
    {w : LBTerm} (h : (lcnfFrontKS tableOf).Rel p v w) : w = encT (srcErase p.toProg.σ v []) := by
  obtain ⟨q, u, -, rfl, rfl⟩ := h
  rfl

/-! ## Numbers -/

/-- The kernel value of a number, as `PerfAuto.lean` reads it: a literal, `Nat.zero`, or
`Nat.succ` of a number. -/
def natOfE? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .const c _ => if c = ``Nat.zero then some 0 else none
  | .app (.const c _) e => if c = ``Nat.succ then (natOfE? e).map (· + 1) else none
  | _ => none

theorem srcErase_natOf {σ : EvalEnv} : ∀ {v : Expr} {n : Nat}, natOfE? v = some n →
    srcErase σ v [] = natTerm n
  | .lit (.natVal m), n, h => by
    simp only [natOfE?, Option.some.injEq] at h
    subst h
    rfl
  | .const c us, n, h => by
    simp only [natOfE?] at h
    split at h
    · rename_i hc
      subst hc
      simp only [Option.some.injEq] at h
      subst h
      simp [srcErase]
    · cases h
  | .app (.const c us) e, n, h => by
    simp only [natOfE?] at h
    split at h
    · rename_i hc
      subst hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      rw [srcErase, srcErase_natOf hm, srcErase]
      simp only [show (``Nat.succ : Name) ≠ ``Nat.zero by decide, if_false, if_true]
      exact natTerm_succ m
    · cases h
  | .lit (.strVal _), _, h | .bvar _, _, h | .fvar _, _, h | .mvar _, _, h | .sort _, _, h
  | .forallE .., _, h | .lam .., _, h | .letE .., _, h | .mdata .., _, h | .proj .., _, h
  | .app (.bvar _) _, _, h | .app (.fvar _) _, _, h | .app (.mvar _) _, _, h
  | .app (.sort _) _, _, h | .app (.app ..) _, _, h | .app (.lam ..) _, _, h
  | .app (.forallE ..) _, _, h | .app (.letE ..) _, _, h | .app (.lit _) _, _, h
  | .app (.mdata ..) _, _, h | .app (.proj ..) _, _, h => by simp [natOfE?] at h

theorem encT_natTerm_mod (n : Nat) : encT (natTerm n) = enc (n % 2 ^ 63) := by
  simp only [natTerm, encT, BitVec.toNat_ofNat]

/-- **A number through the checked LCNF front into the binary semantics**: for a kernel value
that is the number `n`, the program evaluates strictly to `enc (n % 2 ^ 63)`. -/
theorem lcnfFrontKS_nat {tableOf : LcnfSrc → List (Name × Option Nat)} {p : LcnfSrc}
    {F : Name → Option ConstantInfo} {lenv : GlobalDeclarations} {main : LBTerm} {v : Expr}
    {n : Nat} (hk : frontKB p (tableOf p) = true) (hq : lcnfCompile p.toProg = .ok (F, lenv, main))
    (hb : bridgeChk (F, lenv, main) = true)
    (hev : SrcEval p.toProg.σ p.C (.const p.f []) v) (hn : natOfE? v = some n) :
    LBEvalS RNatS defaultFlags lenv main (enc (n % 2 ^ 63)) := by
  have hc : (lcnfFrontKS tableOf).check p = true :=
    Pass.comp_check_of (A := lcnfFrontKND tableOf) (B := natBridge) hq hk hb
  have hc' : (lcnfFrontKS tableOf).compile p = .ok (lenv, main) :=
    Pass.comp_compile_ok.mpr ⟨_, hq, rfl⟩
  obtain ⟨w, hw, hr⟩ := (lcnfFrontKS tableOf).correct hc hc' hev
  rw [lcnfFrontKS_rel hr, srcErase_natOf hn, encT_natTerm_mod] at hw
  exact hw

end LcnfProof.Init
