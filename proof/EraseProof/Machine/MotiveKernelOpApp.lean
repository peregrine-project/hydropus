import EraseProof.Machine.SuccConstMA

/-!
# The head-β motive at the corrected kernel rule

`simMH_kernelOpApp`: the case `SrcEvalMA.kernelOpApp` of the head-β motive `SimMH`. A head-β
reduct of `.app f a` is the application itself, the application of a reduct of `f` (which
evaluates to the same table spine, and is no short special spine: `eval_shortMA`,
`evalMA_succConst`), or a reduct through a λ, which the table spine excludes (`fixedMA_atom`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The head of a short application is a short spine. -/
theorem short_headA {XF a : Lean.Expr} (h : ShortSpine σ (.app XF a)) :
    ∃ c us ar as, XF = mkAppN (.const c us) (as : List Lean.Expr).toArray ∧
      specialArity σ c = some ar ∧ as.length + 1 ≤ ar := by
  obtain ⟨c, us, ar, hfn, har, hle⟩ := h
  have hfn' : XF.getAppFn = .const c us := by simpa [Lean.Expr.getAppFn] using hfn
  obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn hfn'
  refine ⟨c, us, ar, as, rfl, har, ?_⟩
  rw [SrcDefeq.getAppNumArgs_app, SrcDefeq.getAppNumArgs_mkAppN_const] at hle
  exact hle

/-- A head-β reduct of the head that evaluates to a table spine leaves the application no short
spine. -/
theorem not_short_of_table (H : MachineEnv E B lps σ lenv) (hT : TableOK σ) {XF a : Lean.Expr}
    {c : Name} {us : List Level} {zs : List Lean.Expr}
    (hXF : SrcEvalMA σ (SrcConv E B lps) XF (mkAppN (.const c us) zs.toArray)) :
    ¬ ShortSpine σ (.app XF a) := by
  intro hsh
  obtain ⟨c', us', ar, as, rfl, har, hle⟩ := short_headA hsh
  have notLam : ∀ {x A b bi}, mkAppN (Lean.Expr.const c us) zs.toArray ≠ .lam x A b bi :=
    fun h => CasesWhred.ne_mkAppN_const (fun _ _ h => by cases h) h.symm
  obtain ⟨⟨cz, hcz, -, -, hzp, hzf⟩, ⟨cs, hcs, -, -, hsp, hsf⟩⟩ := H.natDecl
  by_cases hs : c' = ``Nat.succ
  · subst hs
    rw [show specialArity σ ``Nat.succ = some (cs.numParams + cs.numFields) by
      unfold specialArity; rw [hcs]] at har
    cases har
    rw [hsp, hsf] at hle
    obtain rfl : as = List.nil := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨x, A, b, bi, h⟩ := evalMA_succConst hT hXF
    exact notLam h
  by_cases hz : c' = ``Nat.zero
  · subst hz
    rw [show specialArity σ ``Nat.zero = some (cz.numParams + cz.numFields) by
      unfold specialArity; rw [hcz]] at har
    cases har
    omega
  have he := eval_shortMA hT hXF har (by omega) hz hs
  obtain ⟨x, A, b, bi, h⟩ := SimInd.etaSpine?_lam he
  exact notLam h

/-- **The head-β motive at `SrcEvalMA.kernelOpApp`.** -/
theorem simMH_kernelOpApp (H : MachineEnv E B lps σ lenv) (hN : NatLitSound E B lps)
    (hE : EnvWF E) (hB : BoolDecl σ) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {f a v : Lean.Expr} {c : Name} {us : List Level} {op : NatOp} {ys : List Nat} {x : Nat}
    (hns : ¬ ShortSpine σ (.app f a)) (hk : kernelOp? c = some op) (hlen : ys.length + 1 = op.ar)
    (hf : SrcEvalMA σ (SrcConv E B lps) f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (ha : SrcEvalMA σ (SrcConv E B lps) a (.lit (.natVal x)))
    (hres : resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x])) = some v)
    (ihf : SimMH E B lps σ lenv f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (iha : SimMH E B lps σ lenv a (.lit (.natVal x))) :
    SimMH E B lps σ lenv (.app f a) v := by
  have hT := tableOK_of H.table H.natDecl hB
  have sa : SrcDefeq.Sound E B lps a (.lit (.natVal x)) := (soundMA_of H hN henv hE hsub ha).1
  intro X hX
  rcases hX.app_inv with rfl | ⟨-, ⟨XF, hXF, rfl⟩ | ⟨n, A, b, bi, hFl, -⟩⟩
  · exact ⟨.kernelOpApp hns hk hlen hf ha hres,
      simM_kernelOpApp_all H hE hB henv hsub hns hk hlen hres hf (soundMA_of H hN henv hE hsub hf)
        sa (simM_of_simMH ihf) (simM_of_simMH iha)⟩
  · obtain ⟨hXFe, hXFs⟩ := ihf XF hXF
    have hns' := not_short_of_table (a := a) H hT hXFe
    exact ⟨.kernelOpApp hns' hk hlen hXFe ha hres,
      simM_kernelOpApp_all H hE hB henv hsub hns' hk hlen hres hXFe
        (soundMA_of H hN henv hE hsub hXFe) sa hXFs (simM_of_simMH iha)⟩
  · obtain ⟨hl, -⟩ := ihf _ hFl
    have := fixedMA_atom (σ := σ) (C := SrcConv E B lps)
      (show SrcAtom (Lean.Expr.lam n A b bi) from trivial) _ hl
    exact absurd this (CasesWhred.ne_mkAppN_const (fun _ _ h => by cases h) ·.symm)

end EraseProof.Machine
