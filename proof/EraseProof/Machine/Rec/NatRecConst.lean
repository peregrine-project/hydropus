import EraseProof.Machine.Rec.NatRecStuck

/-!
# The λ□ constant `Nat.rec` applied to erasures

`evalS_natRecConst_zero`, `evalS_natRecConst_succ`: an application of the λ□ constant `Nat.rec`
whose body is `natRecMachineBody` (`natRecF`) to terms `mo' z' s' d` evaluating to values
`mo z s` and to `enc 0` (`enc (k + 1)`) evaluates as `z` (as `s (enc k) (natRecF mo z s (enc k))`).
The hypotheses are that the environment has this body for `Nat.rec` and that the erasure of the
motive has a value.

Counterpart: none (MetaRocq's `nat` is unary). The λ□ steps are the unfolding of a constant
(MetaRocq's `eval_delta`) and those of `evalS_natRecF_zero`, `evalS_natRecF_succ`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.Machine.Rec

variable {lenv : GlobalDeclarations}

/-- The head `natRecF` and its first three arguments may be replaced by the λ□ constant `Nat.rec`
and by terms evaluating to the arguments, when these evaluate to themselves. -/
theorem evalS_natRecConst_of {mo z s mo' z' s' d r : LBTerm}
    (hNR : lookupConst lenv (toKername ``Nat.rec) = some ⟨some natRecF⟩)
    (hmo : LBEvalS RNatS defaultFlags lenv mo' mo) (hz : LBEvalS RNatS defaultFlags lenv z' z)
    (hs : LBEvalS RNatS defaultFlags lenv s' s)
    (hmo' : LBEvalS RNatS defaultFlags lenv mo mo) (hz' : LBEvalS RNatS defaultFlags lenv z z)
    (hs' : LBEvalS RNatS defaultFlags lenv s s)
    (h : LBEvalS RNatS defaultFlags lenv (mkApps natRecF (mo :: z :: s :: d :: List.nil)) r) :
    LBEvalS RNatS defaultFlags lenv
      (mkApps (.const (toKername ``Nat.rec)) (mo' :: z' :: s' :: d :: List.nil)) r := by
  have hrep : List.Forall₂ (fun b c => LBEvalS RNatS defaultFlags lenv b c ∧
      LBEvalS RNatS defaultFlags lenv c c) (mo' :: z' :: s' :: List.nil) (mo :: z :: s :: List.nil) :=
    .cons ⟨hmo, hmo'⟩ (.cons ⟨hz, hz'⟩ (.cons ⟨hs, hs'⟩ .nil))
  have h1 : LBEvalS RNatS defaultFlags lenv
      (mkApps (mkApps natRecF (mo :: z :: s :: List.nil)) (d :: List.nil)) r := by
    rw [← RecEval.mkApps_append]; exact h
  have h2 := evalS_mkApps_head (fun f' hf' => evalS_args_replace hrep List.nil f' hf') _ r h1
  rw [← RecEval.mkApps_append] at h2
  exact evalS_mkApps_head (fun f' hf' => .delta hNR rfl hf') _ r h2

/-- **`Nat.rec` on `0` as a λ□ constant**. -/
theorem evalS_natRecConst_zero (H : CasesEnvS defaultFlags lenv)
    (hNR : lookupConst lenv (toKername ``Nat.rec) = some ⟨some natRecF⟩)
    {mo z s mo' z' s' d r : LBTerm}
    (hmo : LBEvalS RNatS defaultFlags lenv mo' mo) (hz : LBEvalS RNatS defaultFlags lenv z' z)
    (hs : LBEvalS RNatS defaultFlags lenv s' s)
    (hmo' : LBEvalS RNatS defaultFlags lenv mo mo) (hz' : LBEvalS RNatS defaultFlags lenv z z)
    (hs' : LBEvalS RNatS defaultFlags lenv s s)
    (hcm : closedn 0 mo = true) (hcz : closedn 0 z = true) (hcs : closedn 0 s = true)
    (hd : LBEvalS RNatS defaultFlags lenv d (enc 0)) (hr : LBEvalS RNatS defaultFlags lenv z r) :
    LBEvalS RNatS defaultFlags lenv
      (mkApps (.const (toKername ``Nat.rec)) (mo' :: z' :: s' :: d :: List.nil)) r :=
  evalS_natRecConst_of hNR hmo hz hs hmo' hz' hs'
    (evalS_natRecF_zero H hmo' hz' hs' hcm hcz hcs hd hr)

/-- **`Nat.rec` on `k + 1` as a λ□ constant**: the recursive call is the fixpoint `natRecF` at the
values, which the λ□ constant `Nat.rec` at the same values evaluates like (`.delta`). -/
theorem evalS_natRecConst_succ (H : CasesEnvS defaultFlags lenv)
    (hNR : lookupConst lenv (toKername ``Nat.rec) = some ⟨some natRecF⟩)
    {mo z s mo' z' s' d r : LBTerm} {k : Nat}
    (hmo : LBEvalS RNatS defaultFlags lenv mo' mo) (hz : LBEvalS RNatS defaultFlags lenv z' z)
    (hs : LBEvalS RNatS defaultFlags lenv s' s)
    (hmo' : LBEvalS RNatS defaultFlags lenv mo mo) (hz' : LBEvalS RNatS defaultFlags lenv z z)
    (hs' : LBEvalS RNatS defaultFlags lenv s s)
    (hcm : closedn 0 mo = true) (hcz : closedn 0 z = true) (hcs : closedn 0 s = true)
    (hd : LBEvalS RNatS defaultFlags lenv d (enc (k + 1)))
    (hr : LBEvalS RNatS defaultFlags lenv
      (.app (.app s (enc k)) (mkApps natRecF (mo :: z :: s :: enc k :: List.nil))) r) :
    LBEvalS RNatS defaultFlags lenv
      (mkApps (.const (toKername ``Nat.rec)) (mo' :: z' :: s' :: d :: List.nil)) r :=
  evalS_natRecConst_of hNR hmo hz hs hmo' hz' hs'
    (evalS_natRecF_succ H hmo' hz' hs' hcm hcz hcs hd hr)

/-- The recursive call through the λ□ constant: an evaluation of `Nat.rec mo z s (enc k)` (the
λ□ constant at values) is one of the fixpoint at the same arguments. -/
theorem evalS_natRecF_of_const {mo z s a r : LBTerm}
    (hNR : lookupConst lenv (toKername ``Nat.rec) = some ⟨some natRecF⟩)
    (h : LBEvalS RNatS defaultFlags lenv
      (mkApps (.const (toKername ``Nat.rec)) (mo :: z :: s :: a :: List.nil)) r) :
    LBEvalS RNatS defaultFlags lenv (mkApps natRecF (mo :: z :: s :: a :: List.nil)) r := by
  refine evalS_mkApps_head (fun f' hf' => ?_) _ r h
  cases hf' with
  | delta h1 h2 h3 =>
    rw [hNR] at h1
    cases h1
    cases h2
    exact h3
  | axConst h1 => rw [hNR] at h1; cases h1
  | atom h1 => simp [lbAtom] at h1

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lps : List Name}

/-- **The body of the λ□ constant `Nat.rec`**: under `MachineEnv` and `BoolDecl`, erased
dependencies of the λ□ constant `Nat.rec` and a body in `lenv` (`NatRecBody`)
give the body `natRecMachineBody` over `AsmNat`'s `Bool` (`natRecF`): the
rule `ErasesDepsM.const` would give a body-less entry (the source recursor has no value). -/
theorem natRecF_of_deps (H : MachineEnv E B lps σ lenv) (hB : BoolDecl σ)
    (hNR : NatRecBody lenv) (h : ErasesDepsM E B σ lenv (.const (toKername ``Nat.rec))) :
    lookupConst lenv (toKername ``Nat.rec) = some ⟨some natRecF⟩ := by
  obtain ⟨b, hb⟩ := hNR
  generalize hk : LBTerm.const (toKername ``Nat.rec) = t at h
  cases h with
  | const hfd hlk hdecl _ =>
    injection hk with hk
    obtain ⟨rv, rfl⟩ := H.natRecKn _ _ hfd hk.symm
    rw [← hk, hb] at hlk
    cases hlk
    unfold ErasesDeclM at hdecl
    simp [ConstantInfo.value?] at hdecl
  | natRec hlk hbid =>
    rw [hB.1] at hbid
    cases hbid
    exact hlk
  | box | bvar | fvar | lambda | letIn | app | construct | case | proj | fix | prim => cases hk

end

end EraseProof.Machine.Rec
