import EraseProof.Machine.NatRecSat
import Pipeline.Spec.MachineA
import EraseProof.Machine.SubjRed

/-!
# Saturated applications of a kernel operation and the congruence rule

The kernel table (`kernelOps`) lists the operations on `Nat` that the kernel computes on literals,
each with its arity. `KernelFull e` says that `e` is a saturated application of a table constant.
The source evaluation `SrcEvalMA` (`Pipeline/Spec/MachineA.lean`) has a congruence rule `appCong`:
if `f` evaluates to `f'` and `a` to `a'`, then `f a` evaluates to `f' a'`, provided `f' a'` is not
`KernelFull`. The rule `kernelOpApp` computes the operation in the excluded case. For example, the
value of `(fun y => Nat.add y) 1` is `Nat.add 1`, and applied to `2` it gives the result of
`Nat.add 1 2`.

`kernelFull_app_of_table`: `f' a'` is `KernelFull` when `f'` is a table constant applied to one
argument less than its arity. `kernelOp_ar`: every operation of the table has arity one or two.

Counterpart: MetaRocq's rules `eval_app_cong` and `eval_prim` (`MR P/PCUICWcbvEval.v:311`);
CertiRocq's `wcbvEval` applies a primitive with a realizer.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed)
open EraseProof.SrcDefeq

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The operations of the kernel table have arity one or two. -/
theorem kernelOp_ar {c : Name} {op : NatOp} (hk : kernelOp? c = some op) : 1 ≤ op.ar ∧ op.ar ≤ 2 := by
  have h := List.mem_of_find?_eq_some hk
  simp only [kernelOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- **The simulation case of the corrected kernel rule** (`SrcEvalMA.kernelOpApp`) at a head
that is no special spine: the head's erasure evaluates to the λ□ axiom applied to the encodings of
the literals (`axPartial`), the argument's to the encoding of its literal, and λ□ applies the
realizer (`axFull`) to give the erasure of the result. `hsr` is the subject reduction of the step
(the conjunct of `SubjRedM` for the new rule). Counterpart: the `eval_prim` case of
`erases_correct` (none in MetaRocq for realised axioms). -/
theorem simM_kernelOpApp (H : MachineEnv E B lps σ lenv) (hE : EnvWF E) (hB : BoolDecl σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {f a v : Lean.Expr} {c : Name} {us : List Level} {op : NatOp} {ys : List Nat} {x : Nat}
    (hns : ¬ ShortSpine σ (.app f a)) (hsh : ¬ SpecialHead B f)
    (hk : kernelOp? c = some op) (hlen : ys.length + 1 = op.ar)
    (hres : resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x])) = some v)
    (hsr : ∀ {t T : Metalean.Expr ζ lps.length 0}, TrM E B lps .nil List.nil (.app f a) t →
      E[.nil] ⊢ t : T → ∃ t', TrM E B lps .nil List.nil v t' ∧ E[.nil] ⊢ t ≡ t' : T)
    (ihf : SimM E B lps σ lenv f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (iha : SimM E B lps σ lenv a (.lit (.natVal x))) :
    SimM E B lps σ lenv (.app f a) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  obtain ⟨f₀, a₀, hf₀, ha₀, rfl, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ :=
    TrM.wf_app hE SrcDefeq.nil_ok hsh he ht
  have hnc : ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv) := by
    intro c us cv hfn hc
    obtain ⟨ι, η, s, k, o, hB', -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    exact hsh ⟨c, us, _, hfn, hB', rfl⟩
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
  have hdvf := ErasesDepsM.eval H.resDeps hdf hevf
  obtain ⟨hm, hname⟩ := kernelOp?_spec hk
  have hR := rNatS_kernelOp op hm
  rw [hname] at hR
  obtain ⟨hv, hnum⟩ := erasesM_res H hB hres
  have har := kernelOp_ar hk
  rcases ys with _ | ⟨y, _ | ⟨y₂, ys⟩⟩
  · simp only [List.length_nil, Nat.zero_add] at hlen
    rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hvf with
      ⟨rfl, hbx⟩ | ⟨_, _, _, _, he', -⟩ | ⟨_, -, rfl⟩
    · exact absurd hbx (H.spineNE c us List.nil op hk (by simp; omega))
    · cases he'
    · have hax := deps_table_ax H hk hdvf
      refine ⟨_, hv, ?_, hnum⟩
      exact .axFull (vs := List.nil) hevf hax hR (by simp; omega) heva
        (by simpa using gS_one_enc hlen.symm x)
  · simp only [List.length_cons, List.length_nil] at hlen
    rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hvf with
      ⟨rfl, hbx⟩ | ⟨g, b, g', w, he', rfl, hg, hw⟩ | ⟨_, he', -⟩
    · exact absurd hbx (H.spineNE c us (List.cons (Lean.Expr.lit (.natVal y)) List.nil) op hk (by simp; omega))
    · cases he'
      rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hg with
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

/-- **The rule `SrcEvalMA.appCong` excludes a saturated table application**: when the head's value
`f'` is a spine of a table constant one argument short of the arity, `.app f' a'` is a saturated
table application (`KernelFull`). -/
theorem kernelFull_app_of_table {f' a' : Lean.Expr} {c : Name} {us : List Level} {op : NatOp}
    (hfn : f'.getAppFn = .const c us) (hk : kernelOp? c = some op)
    (har : f'.getAppNumArgs + 1 = op.ar) : KernelFull (.app f' a') := by
  obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
  rw [SrcDefeq.getAppNumArgs_mkAppN_const] at har
  refine ⟨c, us, bs ++ [a'], op, ?_, hk, by simp [har]⟩
  rw [SrcDefeq.mkAppN_snoc]

/-- Hence no derivation of `SrcEvalMA.appCong` has a value of that shape. -/
theorem appCongA_not_table {f' a' : Lean.Expr} {c : Name}
    {us : List Level} {op : NatOp} (hfn : f'.getAppFn = .const c us) (hk : kernelOp? c = some op)
    (har : f'.getAppNumArgs + 1 = op.ar) (hnk : ¬ KernelFull (.app f' a')) : False :=
  hnk (kernelFull_app_of_table hfn hk har)

/-- **The subject reduction of the corrected kernel rule** at a head that is no special spine:
from the soundness of the head's and of the argument's evaluations, the application is sound with
respect to the result (`app_tr_sound`, then the kernel's literal rule `sound_kernelOp`). This is
the case `kernelOpApp` of the subject reduction of `SrcEvalMA`. -/
theorem sound_kernelOpApp (H : MachineEnv E B lps σ lenv) (hE : EnvWF E)
    {f a v : Lean.Expr} {c : Name} {us : List Level} {op : NatOp} {ys : List Nat} {x : Nat}
    (hsh : ¬ SpecialHead B f) (hk : kernelOp? c = some op) (hlen : ys.length + 1 = op.ar)
    (hres : resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x])) = some v)
    (ihf : Sound E B lps f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (iha : Sound E B lps a (.lit (.natVal x))) :
    Sound E B lps (.app f a) v := by
  have h1 : Sound E B lps (.app f a)
      (.app (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray)
        (.lit (.natVal x))) := fun he ht => by
    obtain ⟨f₀, a₀, hf₀, ha₀, heq, hF, hA⟩ := TrM.wf_app hE SrcDefeq.nil_ok hsh he ht
    exact app_tr_sound hE ihf iha ht f₀ a₀ hf₀ ha₀ heq hF hA
  have h2 : Sound E B lps
      (mkAppN (.const c us) ((ys ++ [x]).map fun y => Lean.Expr.lit (.natVal y)).toArray) v :=
    sound_kernelOp H hE hk (by simp; omega) (by simp)
      (fun i a y ha hy => by
        rw [List.getElem?_map, hy] at ha
        cases ha
        exact (case_refl (σ := σ) fun _ _ h => by cases h).1)
      hres
  rw [List.map_append, List.map_singleton, SrcDefeq.mkAppN_snoc] at h2
  intro t T he ht
  exact sound_trans hE h1 h2 he ht

/-- **The simulation case of `kernelOpApp`** at a head that is no special spine, with the
soundness of the two sub-evaluations (the induction hypotheses of the subject reduction) in place
of the step's subject reduction. -/
theorem simM_kernelOpApp' (H : MachineEnv E B lps σ lenv) (hE : EnvWF E) (hB : BoolDecl σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {f a v : Lean.Expr} {c : Name} {us : List Level} {op : NatOp} {ys : List Nat} {x : Nat}
    (hns : ¬ ShortSpine σ (.app f a)) (hsh : ¬ SpecialHead B f)
    (hk : kernelOp? c = some op) (hlen : ys.length + 1 = op.ar)
    (hres : resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x])) = some v)
    (sf : Sound E B lps f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (sa : Sound E B lps a (.lit (.natVal x)))
    (ihf : SimM E B lps σ lenv f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (iha : SimM E B lps σ lenv a (.lit (.natVal x))) :
    SimM E B lps σ lenv (.app f a) v :=
  simM_kernelOpApp H hE hB henv hsub hns hsh hk hlen hres
    (sound_kernelOpApp H hE hsh hk hlen hres sf sa) ihf iha

end EraseProof.Machine
