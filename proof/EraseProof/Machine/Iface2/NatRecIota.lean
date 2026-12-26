import EraseProof.Machine.Rec.NatRecConst
import EraseProof.Machine.Rec.MR.RecInv
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Rec.NatMinors
import EraseProof.Machine.Iota.CasesIotaB

/-!
# The λ□ constant `Nat.rec`: its body and its evaluation

At `nat := .machine`, `Nat.rec` erases to a λ□ constant whose body `Rec.natRecF` is a fixpoint on
the machine encoding `enc k` of the literal `k`.

* `natRecF_of_depsMR`: erased dependencies (`ErasesDepsMR`) of the λ□ constant `Nat.rec` give its body.
* `evalS_natRecMR_zero`, `evalS_natRecMR_succ`: `Nat.rec □ z' s' d` with erased dependencies, where
  `z'`, `s'` evaluate to `z`, `s`, evaluates as `z` if `d` evaluates to `enc 0`, and as
  `s (enc k) (natRecF □ z s (enc k))` if `d` evaluates to `enc (k + 1)`.
* `erasesMR_natRec_inv`: the erasures of a saturated spine of the recursor of `Nat`; the motive's
  erasure is `□`.
* `natRec_counts`, `natMajor_cases`: the number of parameters, motives, minors and indices of the
  recursor of `Nat`, and the form of the major premise's value.

Counterpart: none (MetaRocq's `nat` is unary; compare MetaRocq's `eval_iota` and `eval_fix`,
`MR E/EWcbvEval.v`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.Machine.Iface2

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lps : List Name}
  {lenv : GlobalDeclarations}

/-- **The body of the λ□ constant `Nat.rec` from the dependency relation**: with `Bool` declared as in Lean, erased dependencies of the λ□ constant `Nat.rec` give its body
`natRecF`; the rule `const`, which would give a body-less entry, excludes the kername. -/
theorem natRecF_of_depsMR (hB : BoolDecl σ)
    (h : ErasesDepsMR E B σ lenv (.const (toKername ``Nat.rec))) :
    lookupConst lenv (toKername ``Nat.rec) = some ⟨some Rec.natRecF⟩ := by
  generalize hk : LBTerm.const (toKername ``Nat.rec) = t at h
  cases h with
  | const _ _ _ _ hnr =>
    injection hk with hk
    exact absurd hk.symm hnr
  | natRec hlk hbid =>
    rw [hB.1] at hbid
    cases hbid
    exact hlk
  | box | bvar | fvar | lambda | letIn | app | construct | case | proj | fix | prim => cases hk

/-- **`Nat.rec` on `0` over the pass's relations**: the motive is `□` and the body comes from
the dependencies. -/
theorem evalS_natRecMR_zero (H : MachineEnv E B lps σ lenv) (hB : BoolDecl σ)
    (hdeps : ErasesDepsMR E B σ lenv (.const (toKername ``Nat.rec)))
    {z s z' s' d r : LBTerm}
    (hz : LBEvalS RNatS defaultFlags lenv z' z) (hs : LBEvalS RNatS defaultFlags lenv s' s)
    (hz' : LBEvalS RNatS defaultFlags lenv z z) (hs' : LBEvalS RNatS defaultFlags lenv s s)
    (hcz : closedn 0 z = true) (hcs : closedn 0 s = true)
    (hd : LBEvalS RNatS defaultFlags lenv d (enc 0)) (hr : LBEvalS RNatS defaultFlags lenv z r) :
    LBEvalS RNatS defaultFlags lenv
      (mkApps (.const (toKername ``Nat.rec)) (.box :: z' :: s' :: d :: List.nil)) r :=
  Rec.evalS_natRecConst_zero H.cases (natRecF_of_depsMR hB hdeps) (.atom rfl) hz hs (.atom rfl)
    hz' hs' rfl hcz hcs hd hr

/-- **`Nat.rec` on `k + 1` over the pass's relations**: the result of the successor minor's value
applied to `enc k` and to the recursive call (the fixpoint at the values, as the λ□ constant at
them, `Rec.evalS_natRecF_of_const`). -/
theorem evalS_natRecMR_succ (H : MachineEnv E B lps σ lenv) (hB : BoolDecl σ)
    (hdeps : ErasesDepsMR E B σ lenv (.const (toKername ``Nat.rec)))
    {z s z' s' d r : LBTerm} {k : Nat}
    (hz : LBEvalS RNatS defaultFlags lenv z' z) (hs : LBEvalS RNatS defaultFlags lenv s' s)
    (hz' : LBEvalS RNatS defaultFlags lenv z z) (hs' : LBEvalS RNatS defaultFlags lenv s s)
    (hcz : closedn 0 z = true) (hcs : closedn 0 s = true)
    (hd : LBEvalS RNatS defaultFlags lenv d (enc (k + 1)))
    (hr : LBEvalS RNatS defaultFlags lenv
      (.app (.app s (enc k)) (mkApps Rec.natRecF (.box :: z :: s :: enc k :: List.nil))) r) :
    LBEvalS RNatS defaultFlags lenv
      (mkApps (.const (toKername ``Nat.rec)) (.box :: z' :: s' :: d :: List.nil)) r :=
  Rec.evalS_natRecConst_succ H.cases (natRecF_of_depsMR hB hdeps) (.atom rfl) hz hs (.atom rfl)
    hz' hs' rfl hcz hcs hd hr

/-- **The erasures of a saturated spine of the recursor of `Nat` over the pass's relation**: `□`,
or the λ□ constant `Nat.rec` applied to erasures of the arguments whose motive is `□`
(`ErasesMR.rec_inv`). -/
theorem erasesMR_natRec_inv (H : MachineEnv E B lps σ lenv) {c : Name} {rv : RecursorVal}
    {us : List Level} {as : List Lean.Expr} {tb : LBTerm}
    (hc : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [``Nat])
    (hge : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length)
    (h : ErasesMR E B lps σ .nil List.nil (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray)) ∨
    ∃ as' : List LBTerm, as.length = as'.length ∧
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' →
        ErasesMR E B lps σ .nil List.nil a a') ∧
      as'[rv.numParams]? = some .box ∧ tb = mkApps (.const (toKername ``Nat.rec)) as' := by
  rcases ErasesMR.rec_inv H hc hge h with hb | ⟨-, as', hlen, hargs, hmot, rfl⟩ | ⟨hne, -⟩ |
      ⟨hne, -⟩
  · exact .inl hb
  · refine .inr ⟨as', hlen, hargs, ?_, rfl⟩
    have hi : rv.numParams < as'.length := by omega
    obtain ⟨m, hm⟩ : ∃ m, as'[rv.numParams]? = some m := ⟨_, List.getElem?_eq_getElem hi⟩
    rw [hm, hmot m hm]
  · exact absurd hall hne
  · exact absurd hall hne

/-- **The counts of the recursor of `Nat`**: no parameter, one motive, two minor premises, no
index (from the block of `ProgEnv`, `IndBlock.recr`, at the signature `natSig`). -/
theorem natRec_counts {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hNB : NatBinds B) {c : Name} {rv : RecursorVal} {iv : InductiveVal}
    {cvs : List ConstructorVal} (hcr : findDecl σ.decls c = some (.recInfo rv))
    (hall : rv.all = [``Nat]) (hcT : c = mkRecName ``Nat)
    (hblk : σ.recBlock? rv = some ([iv], cvs)) :
    rv.numParams = 0 ∧ rv.numMotives = 1 ∧ rv.numMinors = 2 ∧ rv.numIndices = 0 := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hBA, rfl, rfl, -, hBT, -, hns, rfl⟩ :=
    RecWhred.rec_block henv hsub hcr hall hcT hblk
  obtain ⟨ηN, -, -, hN, -, -⟩ := hNB
  rw [hBT] at hN
  have hN' := Option.some.inj hN
  injection hN' with hι hη hs
  subst hι
  have hs0 : s = 0 := eq_of_heq hs
  subst hs0
  obtain ⟨⟨ζ₀, E₀, B₀, η₀, hIB⟩, -⟩ := hBA
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRidx⟩ := hIB.recr 0
  exact ⟨hRnp, hRnm, hRmin, hRidx⟩

/-- **The major value of the recursor of `Nat`**: a value of `SrcEvalMA` read as a constructor
value of `Nat` (`natLitCtor`) is the literal `0` (constructor `0`, no field) or a literal `m + 1`
(constructor `1`, the field `m`): no value is a constructor spine of `Nat`
(`not_ctorValue_nat`). -/
theorem natMajor_cases (hT : TableOK σ) (hN : NatDecl σ) {C : Lean.Expr → Lean.Expr → Prop}
    {mj : Lean.Expr} {k : Nat} {fs : List Lean.Expr} (hr : ResMA σ C mj)
    (hcv : CtorValue σ ``Nat (natLitCtor mj) k fs) :
    (mj = .lit (.natVal 0) ∧ k = 0 ∧ fs = []) ∨
      ∃ m, mj = .lit (.natVal (m + 1)) ∧ k = 1 ∧ fs = [.lit (.natVal m)] := by
  obtain ⟨⟨cz, hcz, hcz0, -, hcznp, hcznf⟩, ⟨cs, hcs, hcs1, -, hcsnp, hcsnf⟩⟩ := hN
  match mj, hr, hcv with
  | .lit (.natVal 0), _, hcv =>
    refine .inl ⟨rfl, ?_⟩
    obtain ⟨C', us, cv, ps, hC', -, hidx, hps, hfs, heq⟩ := hcv
    have heq' : mkAppN (Lean.Expr.const ``Nat.zero List.nil) (List.nil : List Lean.Expr).toArray =
        mkAppN (.const C' us) (ps ++ fs).toArray := heq
    obtain ⟨rfl, -, hnil⟩ := SimIota.mkAppN_inj heq'
    rw [hcz] at hC'
    cases hC'
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil.symm
    exact ⟨hidx.symm.trans hcz0, rfl⟩
  | .lit (.natVal (m + 1)), _, hcv =>
    refine .inr ⟨m, rfl, ?_⟩
    obtain ⟨C', us, cv, ps, hC', -, hidx, hps, hfs, heq⟩ := hcv
    have heq' : mkAppN (Lean.Expr.const ``Nat.succ List.nil)
        ([Lean.Expr.lit (.natVal m)] : List Lean.Expr).toArray =
        mkAppN (.const C' us) (ps ++ fs).toArray := heq
    obtain ⟨rfl, -, hl⟩ := SimIota.mkAppN_inj heq'
    rw [hcs] at hC'
    cases hC'
    have hps0 : ps = [] := List.eq_nil_of_length_eq_zero (hps.trans hcsnp)
    subst hps0
    exact ⟨hidx.symm.trans hcs1, by simpa using hl.symm⟩
  | .lit (.strVal _), hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .bvar _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .fvar _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .mvar _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .sort _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .const _ _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .app _ _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .lam _ _ _ _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .forallE _ _ _ _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .letE _ _ _ _ _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .mdata _ _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)
  | .proj _ _ _, hr, hcv => exact absurd hcv (not_ctorValue_nat hT hr)

end EraseProof.Machine.Iface2
