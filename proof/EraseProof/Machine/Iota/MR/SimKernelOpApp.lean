import EraseProof.Machine.SubjRedA
import EraseProof.Machine.SimKernelOpApp
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.AppCong
import EraseProof.Machine.Iota.MR.AppCongTable
import EraseProof.Machine.Iota.MR.CasesIota0
import EraseProof.Machine.Iota.MR.CasesSucc
import EraseProof.Machine.Iota.MR.Levels
import EraseProof.Machine.Iota.MR.Delta
import EraseProof.Machine.Iota.MR.FixSubstM
import EraseProof.Machine.Iota.MR.DeltaRec
import EraseProof.Machine.Iota.MR.EtaAlt

/-!
# The simulation of the rule `kernelOpApp`

The rule evaluates an application `.app f a` whose head `f` evaluates to a partial spine of a kernel
operation. `simM_kernelOpAppD` proves the case from two facts: the translation of the application is
the application of the translations, and no constructor heads `f`. `simM_kernelOpApp_all` derives
them from the head's evaluation to a table spine and its subject
reduction (`SoundM`, from `soundMA_of`): at a quotient or recursor head by `quot_app_trMA`,
`rec_app_trMA`; at another special head (a constructor among them) the head's value would be a
spine of the same constant, which has no special binding (`MachineEnv.tableNS`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed)
open EraseProof.SrcDefeq

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The case `SrcEvalMA.kernelOpApp`, with the decomposition of the application's translation and
the absence of a constructor head as premises. -/
theorem simM_kernelOpAppD (H : MachineEnv E B lps σ lenv) (_hE : EnvWF E) (hB : BoolDecl σ)
    (_henv : ProgEnv P ζ E B) (_hsub : SubEnv σ.decls P)
    {f a v : Lean.Expr} {c : Name} {us : List Level} {op : NatOp} {ys : List Nat} {x : Nat}
    (hns : ¬ ShortSpine σ (.app f a))
    (hdec : ∀ {t T : Metalean.Expr ζ lps.length 0}, TrM E B lps .nil List.nil (.app f a) t →
      E[.nil] ⊢ t : T → ∃ f'' a'', TrM E B lps .nil List.nil f f'' ∧
        TrM E B lps .nil List.nil a a'' ∧ t = .app f'' a'' ∧ (∃ F, E[.nil] ⊢ f'' : F) ∧
        ∃ A, E[.nil] ⊢ a'' : A)
    (hnc : ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv))
    (hk : kernelOp? c = some op) (hlen : ys.length + 1 = op.ar)
    (hres : resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x])) = some v)
    (hsr : ∀ {t T : Metalean.Expr ζ lps.length 0}, TrM E B lps .nil List.nil (.app f a) t →
      E[.nil] ⊢ t : T → ∃ t', TrM E B lps .nil List.nil v t' ∧ E[.nil] ⊢ t ≡ t' : T)
    (ihf : SimM E B lps σ lenv f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (iha : SimM E B lps σ lenv a (.lit (.natVal x))) :
    SimM E B lps σ lenv (.app f a) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  obtain ⟨f₀, a₀, hf₀, ha₀, rfl, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ := hdec he ht
  rcases app_invM H hns hnc her with ⟨rfl, hbx⟩ | ⟨tf, ta, rfl, herf, hera⟩
  · obtain ⟨t₀, htr, T₀, ht₀, hT₀⟩ := hbx
    obtain ⟨t', htr', hd⟩ := hsr htr ht₀
    have hv : ErasableS E B lps .nil List.nil v := ⟨t', htr', T₀, hd.right, hT₀⟩
    refine ⟨.box, .box hv, .atom rfl, ?_⟩
    intro y hy
    subst hy
    exact absurd hv (H.natNE _ (.lit y))
  cases hdeps with
  | app hdf hda =>
  obtain ⟨vf, hvf, hevf, -⟩ := ihf hf₀ ⟨F, hF⟩ herf hdf
  obtain ⟨va, -, heva, hnuma⟩ := iha ha₀ ⟨A₁, hA₁⟩ hera hda
  rw [hnuma x rfl] at heva
  have hdvf := ErasesDepsMR.eval H.resDeps hdf hevf
  obtain ⟨hm, hname⟩ := kernelOp?_spec hk
  have hR := rNatS_kernelOp op hm
  rw [hname] at hR
  obtain ⟨hv, hnum⟩ := erasesM_res H hB hres
  have har := kernelOp_ar hk
  rcases ys with _ | ⟨y, _ | ⟨y₂, ys⟩⟩
  · simp only [List.length_nil, Nat.zero_add] at hlen
    rcases ErasesMR.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hvf with
      ⟨rfl, hbx⟩ | ⟨_, _, _, _, he', -⟩ | ⟨_, -, rfl⟩
    · exact absurd hbx (H.spineNE c us List.nil op hk (by simp; omega))
    · cases he'
    · have hax := deps_table_ax H hk hdvf
      refine ⟨_, hv, ?_, hnum⟩
      exact .axFull (vs := List.nil) hevf hax hR (by simp; omega) heva
        (by simpa using gS_one_enc hlen.symm x)
  · simp only [List.length_cons, List.length_nil] at hlen
    rcases ErasesMR.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hvf with
      ⟨rfl, hbx⟩ | ⟨g, b, g', w, he', rfl, hg, hw⟩ | ⟨_, he', -⟩
    · exact absurd hbx (H.spineNE c us (List.cons (Lean.Expr.lit (.natVal y)) List.nil) op hk (by simp; omega))
    · cases he'
      rcases ErasesMR.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hg with
        ⟨rfl, hbx⟩ | ⟨_, _, _, _, he'', -⟩ | ⟨_, -, rfl⟩
      · exact absurd hbx (H.spineNE c us List.nil op hk (by simp; omega))
      · cases he''
      · cases hdvf with
        | app hdc _ =>
        have hax := deps_table_ax H hk hdc
        have hw' := erasesM_case_lit H.table H.natNE H.add H.shl y w hw
        have h1 : LBEvalS RNatS defaultFlags lenv (.app (.const (toKername c)) w)
            (mkApps (.const (toKername c)) (List.nil ++ [enc y])) :=
          .axPartial (.axConst hax hR (by omega)) hax hR (by simp; omega) hw'
        have hvv := Middle.LBoxNat.evalS_idem H.rgood hevf
        have heq := AsmNat.LBEvalD.deterministic hvv.toD h1.toD
        rw [heq] at hevf
        refine ⟨_, hv, ?_, hnum⟩
        exact .axFull hevf hax hR (by simp; omega) heva (by simpa using gS_two_enc hlen.symm y x)
    · cases he'
  · simp only [List.length_cons] at hlen
    omega


/-- **The simulation case of `SrcEvalMA.kernelOpApp` at every head**: from the head's evaluation
to the table spine and the subject reduction `SoundM` of that evaluation. -/
theorem simM_kernelOpApp_all (H : MachineEnv E B lps σ lenv) (hE : EnvWF E) (hB : BoolDecl σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {f a v : Lean.Expr} {c : Name} {us : List Level} {op : NatOp} {ys : List Nat} {x : Nat}
    (hns : ¬ ShortSpine σ (.app f a)) (hk : kernelOp? c = some op) (hlen : ys.length + 1 = op.ar)
    (hres : resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x])) = some v)
    (hf : SrcEvalMA σ C f (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (sf : SoundM σ E B lps f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (sa : Sound E B lps a (.lit (.natVal x)))
    (ihf : SimM E B lps σ lenv f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (iha : SimM E B lps σ lenv a (.lit (.natVal x))) :
    SimM E B lps σ lenv (.app f a) v := by
  have hsp : SpineOK σ E B lps f _ := sf.2.resolve_left
    fun ⟨_, _, _, _, hx, hc, hcv, hle⟩ => by
      obtain ⟨k, hk'⟩ := natSat_evalA H.natDecl hf hx hc hcv hle
      exact absurd hk'.symm (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  have hnot : ∀ c' us' (bs : List Lean.Expr) (bb : MBinding ζ),
      f = mkAppN (.const c' us') bs.toArray → B c' = some bb →
      bb.isSpecial = true → (∀ η k, bb = .quot η k → k = .type) →
      (∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) os,
        bb ≠ .recr η s os) → False := by
    intro c' us' bs bb hfx hb hs hq hr
    subst hfx
    obtain ⟨-, vs, hv, -⟩ := hsp c' us' bs bb rfl hb hs hq hr (spine_cond hns)
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hv
    have := H.tableNS _ _ _ hk hb
    rw [hs] at this; cases this
  have hdec : ∀ {t T : Metalean.Expr ζ lps.length 0}, TrM E B lps .nil List.nil (.app f a) t →
      E[.nil] ⊢ t : T → ∃ f'' a'', TrM E B lps .nil List.nil f f'' ∧
        TrM E B lps .nil List.nil a a'' ∧ t = .app f'' a'' ∧ (∃ F, E[.nil] ⊢ f'' : F) ∧
        ∃ A, E[.nil] ⊢ a'' : A := by
    intro t T he ht
    by_cases hsh : SpecialHead B f
    · obtain ⟨c', us', bb, hfn, hb, hs⟩ := hsh
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
      by_cases hq : ∃ η k, bb = .quot η k ∧ k ≠ .type
      · obtain ⟨η, k, rfl, hk'⟩ := hq
        exact quot_app_trMA H henv hsub hb hk' hf hns he ht
      by_cases hr : ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι))
          (s : Fin ι.nsorts) (os : List (List (List Nat))), bb = .recr η s os
      · obtain ⟨ι, η, s, os, rfl⟩ := hr
        exact rec_app_trMA H henv hsub hb hf hns he ht
      exact (hnot c' us' bs bb rfl hb hs
        (fun η k h => Classical.byContradiction fun hk' => hq ⟨η, k, h, hk'⟩)
        (fun ι η s os h => hr ⟨ι, η, s, os, h⟩)).elim
    · exact TrM.wf_app hE nil_ok hsh he ht
  have hnc : ∀ c' us' cv, f.getAppFn = .const c' us' → findDecl σ.decls c' ≠ some (.ctorInfo cv) := by
    intro c' us' cv hfn hc
    obtain ⟨ι, η, s, k, o, hB', -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
    exact hnot c' us' bs _ rfl hB' rfl (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  intro t tb he hT her hdeps
  exact simM_kernelOpAppD H hE hB henv hsub hns hdec hnc hk hlen hres
    (sound_kernelOpAppG H hE hk hlen hres sf.1 sa hdec) ihf iha he hT her hdeps

end EraseProof.MachineMR
