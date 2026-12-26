import EraseProof.Machine.SimKernelOpApp
import EraseProof.Machine.CasesNat
import EraseProof.Machine.Cases

/-!
# Erasable terms evaluate to erasable values under `SrcEvalMA`

`SubjRedMA` states subject reduction for the source evaluation `SrcEvalMA`: a typed term and its
value have definitionally equal Metalean translations. It holds for a machine environment with
sound `Nat` literals (`subjRedMA_holds`). `ErasableS.evalMA`: with it, the value of an erasable
closed term is erasable.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed)
open EraseProof.SrcDefeq

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- `SubjRedM` for `SrcEvalMA`. -/
def SubjRedMA {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) : Prop :=
  ∀ {e v : Lean.Expr} {t T : Metalean.Expr ζ lps.length 0}, TrM E B lps .nil List.nil e t →
    E[.nil] ⊢ t : T → SrcEvalMA σ (SrcConv E B lps) e v →
    ∃ t', TrM E B lps .nil List.nil v t' ∧ E[.nil] ⊢ t ≡ t' : T

/-- `SubjRedMA` holds under the hypotheses of `subjRedMA_of`. -/
theorem subjRedMA_holds (H : MachineEnv E B lps σ lenv) (hN : NatLitSound E B lps)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) : SubjRedMA E B lps σ :=
  fun he ht hev => subjRedMA_of H hN henv hE hsub he ht hev

theorem ErasableS.evalMA (sr : SubjRedMA E B lps σ) {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) (h : ErasableS E B lps .nil List.nil e) :
    ErasableS E B lps .nil List.nil v := by
  obtain ⟨t₀, htr, T₀, ht₀, hT₀⟩ := h
  obtain ⟨t', htr', hd⟩ := sr htr ht₀ hev
  exact ⟨t', htr', T₀, hd.right, hT₀⟩

/-- `simM_box` for `SrcEvalMA`. -/
theorem simM_boxA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) (hb : ErasableS E B lps .nil List.nil e) :
    ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv .box vb ∧
      ∀ x, v = .lit (.natVal x) → vb = enc x := by
  have hv := ErasableS.evalMA sr hev hb
  refine ⟨.box, .box hv, .atom rfl, ?_⟩
  intro x hx
  subst hx
  exact absurd hv (H.natNE _ (.lit x))

/-- **A constant of the kernel table** (`SrcEvalMA.kernelConst`): it erases to `□` or to the λ□
constant (`ErasesM.plain_inv`), an axiom of `lenv` that the realizer implements with a positive
arity, a value (`LBEvalS.axConst`). -/
theorem simM_kernelConstA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) {c : Name}
    {us : List Level} {op : NatOp} (hk : kernelOp? c = some op) :
    SimM E B lps σ lenv (.const c us) (.const c us) := by
  intro t tb _ _ her hdeps
  rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hb⟩ | ⟨f, a, f', a', he', -⟩ | ⟨us', -, rfl⟩
  · exact simM_boxA H sr (.kernelConst hk) hb
  · cases he'
  · refine ⟨_, her, ?_, fun x hx => by cases hx⟩
    have hax := deps_table_ax H hk hdeps
    obtain ⟨hm, hn⟩ := kernelOp?_spec hk
    have hR := rNatS_kernelOp op hm
    rw [hn] at hR
    refine .axConst hax hR ?_
    rcases kernelOps_ar op hm with h | h <;> omega

/-- **`Nat.zero`** (`SrcEvalMA.natZero`): it erases to `0` (`ErasesM.natZero`) or to `□`; as a
constructor of `Nat` (`NatDecl`) it has no other rule. -/
theorem simM_natZeroA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) {us : List Level} :
    SimM E B lps σ lenv (.const ``Nat.zero us) (.lit (.natVal 0)) := by
  intro t tb _ _ her _
  obtain ⟨⟨cv, hcv, -, hind, hp, hf⟩, -⟩ := H.natDecl
  have hsp : specialArity σ ``Nat.zero = some (cv.numParams + cv.numFields) := by
    simp [specialArity, hcv]
  have hfn : (Lean.Expr.const ``Nat.zero us).getAppFn = .const ``Nat.zero us := rfl
  generalize hx : Lean.Expr.const ``Nat.zero us = x at her
  cases her with
  | box hb => subst hx; exact simM_boxA H sr .natZero hb
  | natZero => exact ⟨enc 0, .litVal, evalS_lit_small (by decide), fun _ h => by cases h; rfl⟩
  | const _ har => cases hx; rw [hsp] at har; cases har
  | fixVar _ _ hF => rw [findFix_nil] at hF; cases hF
  | constFix hci hdef => cases hx; rw [hcv] at hci; cases hci; cases hdef
  | ctor hc hne =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hc; cases hc; exact absurd hind hne
  | eta heta =>
    obtain rfl := mkAppN_head hx.symm hfn
    have has := mkAppN_args hx.symm
    simp only [spineArgs] at has
    subst has
    unfold EvalEnv.etaSpine? at heta
    rw [hcv, hsp] at heta
    simp at heta
    exact absurd heta.1 (by omega)
  | cases hco | casesReduced hco | casesNat hco =>
    obtain rfl := mkAppN_head hx.symm hfn
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    rw [hcv] at hd; cases hd
  | quotMk hq | quotLift hq | recLet hq | recFix hq | natRec hq =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hq; cases hq
  | bvar | fvar | lam | letE | app | proj | mdata | litSmall | litBig | litVal | natSucc => cases hx

/-- **`Nat.succ` on a literal** (`SrcEvalMA.natSucc`): it erases to `Nat.add a 1`
(`ErasesM.natSucc`) or to `□`; the argument's translation is typed (the constructor spine,
`erases_correct_ctor`), the induction hypothesis gives `enc k`, and the realised `Nat.add` gives
`enc (k + 1)`. -/
theorem simM_natSuccA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {us : List Level} {a : Lean.Expr} {k : Nat}
    (hev : SrcEvalMA σ (SrcConv E B lps) a (.lit (.natVal k)))
    (iha : SimM E B lps σ lenv a (.lit (.natVal k))) :
    SimM E B lps σ lenv (.app (.const ``Nat.succ us) a) (.lit (.natVal (k + 1))) := by
  intro t tb he ⟨T, ht⟩ her hdeps
  obtain ⟨-, ⟨cv, hcv, -, hind, hp, hf⟩⟩ := H.natDecl
  have hsp : specialArity σ ``Nat.succ = some (cv.numParams + cv.numFields) := by
    simp [specialArity, hcv]
  have hfn : (Lean.Expr.app (.const ``Nat.succ us) a).getAppFn = .const ``Nat.succ us := rfl
  generalize hx : Lean.Expr.app (.const ``Nat.succ us) a = x at her
  cases her with
  | box hb => subst hx; exact simM_boxA H sr (.natSucc hev) hb
  | natSucc ha' =>
    cases hx
    obtain ⟨ι, η, s, k', o, hB, -, -, -, hmo, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hcv)
    have he' : TrM E B lps .nil List.nil (mkAppN (.const ``Nat.succ us) ([a] : List Lean.Expr).toArray) t :=
      he
    obtain ⟨bs', hlb, hargs, hsat⟩ := TrM.special_inv hB rfl he'
    have htyped := SrcDefeq.satTr_ctor_typed hmo hsat ht
    obtain ⟨a₀, hbs⟩ : ∃ a₀, bs' = [a₀] := by
      match bs', hlb with
      | [a₀], _ => exact ⟨a₀, rfl⟩
    subst hbs
    obtain ⟨A, hA⟩ := htyped a₀ (List.mem_singleton_self _)
    cases hdeps with
    | app hd1 _ =>
    cases hd1 with
    | app _ hda =>
    obtain ⟨va, -, heva, hnuma⟩ := iha (hargs 0 a a₀ rfl rfl) ⟨A, hA⟩ ha' hda
    rw [hnuma k rfl] at heva
    have h2 := evalS_kernelOp2 kernelOp_add rfl H.add heva
      (evalS_lit_small (k := 1) (by decide))
    rw [natOp_add_toLB] at h2
    exact ⟨enc (k + 1), .litVal, h2, fun _ h => by cases h; rfl⟩
  | app hns =>
    cases hx
    exact absurd ⟨``Nat.succ, us, rfl, .inl ⟨cv, hcv⟩⟩ hns
  | ctor hc hne =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hc; cases hc; exact absurd hind hne
  | eta heta =>
    obtain rfl := mkAppN_head hx.symm hfn
    have has := mkAppN_args hx.symm
    simp only [spineArgs] at has
    subst has
    unfold EvalEnv.etaSpine? at heta
    rw [hcv, hsp] at heta
    simp at heta
    exact absurd heta.1 (by omega)
  | cases hco | casesReduced hco | casesNat hco =>
    obtain rfl := mkAppN_head hx.symm hfn
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    rw [hcv] at hd; cases hd
  | quotMk hq | quotLift hq | recLet hq | recFix hq | natRec hq =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hq; cases hq
  | bvar | fvar | lam | letE | const | fixVar | constFix | proj | mdata | litSmall | litBig | litVal
    | natZero => cases hx

/-- **Metadata** (`SrcEvalMA.mdata`): transparent in the translation, the relation and the
semantics (`erases_correct_mdata`). -/
theorem simM_mdataA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) {d : MData}
    {e v : Lean.Expr} (hev : SrcEvalMA σ (SrcConv E B lps) e v) (ih : SimM E B lps σ lenv e v) :
    SimM E B lps σ lenv (.mdata d e) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have he' : TrM E B lps .nil List.nil e t := by
    generalize hx : Lean.Expr.mdata d e = x at he
    cases he with
    | mdata h => cases hx; exact h
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx
  generalize hx : Lean.Expr.mdata d e = x at her
  cases her with
  | mdata h => cases hx; exact ih he' ⟨T, ht⟩ h hdeps
  | box hb => subst hx; exact simM_boxA H sr (.mdata hev) hb
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc => cases hx

end EraseProof.Machine
