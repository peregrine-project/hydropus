import EraseProof.Machine.MotiveKernelOpApp

/-!
# Heads of applications that evaluate by congruence

`not_short_of_noBlock`: if the head `XF` evaluates to a value that does not block congruence, the
application `.app XF a` is no short special spine. A short special spine evaluates to a λ
(`eval_shortMA`, `evalMA_succConst`), and a λ blocks congruence. The congruence case of the head-β
motive (`Iota/MR/MotiveAppCong.lean`) uses this for the head-β reducts of an application.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The `appCong` case of the simulation at every head. -/
theorem simM_appCong_all (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    {f a f' a' : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a)) (hnk : ¬ KernelFull (.app f' a'))
    (hf : SrcEvalMA σ (SrcConv E B lps) f f') (hnb : ¬ BlocksCong σ f')
    (ha : SrcEvalMA σ (SrcConv E B lps) a a')
    (ihf : SimM E B lps σ lenv f f') (iha : SimM E B lps σ lenv a a') :
    SimM E B lps σ lenv (.app f a) (.app f' a') := by
  by_cases ht : ∃ c us op, f'.getAppFn = .const c us ∧ kernelOp? c = some op
  · obtain ⟨c, us, op, hfn, hk⟩ := ht
    by_cases hp : f'.getAppNumArgs + 1 < op.ar
    · exact simM_appCongPartialA H sr henv hE hsub hns hnk hf hnb ha hfn hk hp ihf iha
    · rcases Nat.lt_or_ge op.ar (f'.getAppNumArgs + 1) with hlt | hge
      · exact (appCongTable_vacuous (tableOK_of H.table H.natDecl hB) hfn hk hlt hf).elim
      · exact absurd (kernelFull_app_of_table hfn hk (by omega)) hnk
  · exact simM_appCongA H sr henv hE hsub hB hns hnk hf hnb ha ht ihf iha

/-- A head that evaluates to a value blocking no congruence leaves the application no short
spine. -/
theorem not_short_of_noBlock (H : MachineEnv E B lps σ lenv) (hT : TableOK σ) {XF a w : Lean.Expr}
    (hXF : SrcEvalMA σ (SrcConv E B lps) XF w) (hnb : ¬ BlocksCong σ w) :
    ¬ ShortSpine σ (.app XF a) := by
  intro hsh
  obtain ⟨c', us', ar, as, rfl, har, hle⟩ := short_headA hsh
  obtain ⟨⟨cz, hcz, -, -, hzp, hzf⟩, ⟨cs, hcs, -, -, hsp, hsf⟩⟩ := H.natDecl
  by_cases hs : c' = ``Nat.succ
  · subst hs
    rw [show specialArity σ ``Nat.succ = some (cs.numParams + cs.numFields) by
      unfold specialArity; rw [hcs]] at har
    cases har
    rw [hsp, hsf] at hle
    obtain rfl : as = List.nil := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨x, A, b, bi, rfl⟩ := evalMA_succConst hT hXF
    exact hnb trivial
  by_cases hz : c' = ``Nat.zero
  · subst hz
    rw [show specialArity σ ``Nat.zero = some (cz.numParams + cz.numFields) by
      unfold specialArity; rw [hcz]] at har
    cases har
    omega
  have he := eval_shortMA hT hXF har (by omega) hz hs
  obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam he
  exact hnb trivial

/-- **The head-β motive at `SrcEvalMA.appCong`.** -/
theorem simMH_appCong (H : MachineEnv E B lps σ lenv) (hN : NatLitSound E B lps)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    {f a f' a' : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a)) (hnk : ¬ KernelFull (.app f' a'))
    (hf : SrcEvalMA σ (SrcConv E B lps) f f') (hnb : ¬ BlocksCong σ f')
    (ha : SrcEvalMA σ (SrcConv E B lps) a a')
    (ihf : SimMH E B lps σ lenv f f') (iha : SimMH E B lps σ lenv a a') :
    SimMH E B lps σ lenv (.app f a) (.app f' a') := by
  have hT := tableOK_of H.table H.natDecl hB
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H hN henv hE hsub
  intro X hX
  rcases hX.app_inv with rfl | ⟨-, ⟨XF, hXF, rfl⟩ | ⟨n, A, b, bi, hFl, -⟩⟩
  · exact ⟨.appCong hns hnk hf hnb ha,
      simM_appCong_all H sr henv hE hsub hB hns hnk hf hnb ha (simM_of_simMH ihf)
        (simM_of_simMH iha)⟩
  · obtain ⟨hXFe, hXFs⟩ := ihf XF hXF
    have hns' := not_short_of_noBlock (a := a) H hT hXFe hnb
    exact ⟨.appCong hns' hnk hXFe hnb ha,
      simM_appCong_all H sr henv hE hsub hB hns' hnk hXFe hnb ha hXFs (simM_of_simMH iha)⟩
  · obtain ⟨hl, -⟩ := ihf _ hFl
    have := fixedMA_atom (σ := σ) (C := SrcConv E B lps)
      (show SrcAtom (Lean.Expr.lam n A b bi) from trivial) _ hl
    subst this
    exact absurd trivial hnb

end EraseProof.Machine
