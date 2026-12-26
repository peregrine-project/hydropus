import EraseProof.Machine.Rec.EvalS

/-!
# The λ□ constant `Nat.rec` of the `.machine` erasure

Under `nat := .machine` an application of the recursor of `Nat` erases to an application of the λ□
constant `Nat.rec` (`ErasesM.natRec`), whose body is `natRecMachineBody`: the guarded fixpoint on
the fourth argument `λ motive z s n. case (Bool, 0) (Nat.beq n 0) [let p := Nat.sub n 1 in
s p (Nat.rec motive z s p), z]`. `evalS_natRecF_zero`, `evalS_natRecF_succ`: the fixpoint
applied to values `mo z s` and to a term evaluating to `enc 0` evaluates as `z`, to `enc (k + 1)`
as `s (enc k) (F mo z s (enc k))`, the realised axioms `Nat.beq` and `Nat.sub` computing the test
and the predecessor (`evalS_kernelOp2`, as `evalS_casesNat_body` does for `Nat.casesOn`).

Counterpart: none in MetaRocq (its `nat` is unary and its recursors are fixpoints, MetaRocq's
`guarded_to_unguarded_fix`); the λ□ steps are MetaRocq's `eval_fix`, `eval_fix_value`, `eval_beta`,
`eval_zeta` and `eval_iota` (MetaRocq's `EWcbvEval.v`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.Machine.Rec

variable {lenv : GlobalDeclarations}

/-- The body of the λ□ constant `Nat.rec` over the kernames of `Nat.beq`, `Nat.sub` and the
inductive `Bool` of `AsmNat`. -/
abbrev natRecF : LBTerm :=
  Erasure.natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) boolInd

/-- The definitions of the fixpoint `natRecF`. -/
abbrev natRecDefs : List (@FixDef LBTerm) :=
  match natRecF with
  | .fix defs _ => defs
  | _ => []

theorem natRecF_eq : natRecF = LBTerm.fix natRecDefs 0 := rfl

/-- The fixpoint applied to fewer than four values is a value. -/
theorem evalS_natRecF_pre {mo z s : LBTerm} (hmo : LBEvalS RNatS defaultFlags lenv mo mo)
    (hz : LBEvalS RNatS defaultFlags lenv z z) (hs : LBEvalS RNatS defaultFlags lenv s s) :
    LBEvalS RNatS defaultFlags lenv (mkApps natRecF (mo :: z :: s :: List.nil)) (mkApps natRecF (mo :: z :: s :: List.nil)) := by
  have h0 : LBEvalS RNatS defaultFlags lenv natRecF (mkApps (LBTerm.fix natRecDefs 0) List.nil) := .atom rfl
  have h1 : LBEvalS RNatS defaultFlags lenv (.app natRecF mo) (mkApps (LBTerm.fix natRecDefs 0) (mo :: List.nil)) :=
    .fixValue rfl h0 hmo rfl (by simp)
  have h2 : LBEvalS RNatS defaultFlags lenv (.app (.app natRecF mo) z)
      (mkApps (LBTerm.fix natRecDefs 0) (mo :: z :: List.nil)) :=
    .fixValue rfl h1 hz rfl (by simp)
  exact .fixValue rfl h2 hs rfl (by simp)

/-- The fixpoint applied to four arguments, the fourth evaluating to `enc n`, evaluates as its
body at the values. -/
theorem evalS_natRecF_body {mo z s d r : LBTerm} {n : Nat}
    (hmo : LBEvalS RNatS defaultFlags lenv mo mo) (hz : LBEvalS RNatS defaultFlags lenv z z)
    (hs : LBEvalS RNatS defaultFlags lenv s s)
    (hcm : closedn 0 mo = true) (hcz : closedn 0 z = true) (hcs : closedn 0 s = true)
    (hd : LBEvalS RNatS defaultFlags lenv d (enc n))
    (h : LBEvalS RNatS defaultFlags lenv
      (.case (boolInd, 0) (app2K ``Nat.beq (enc n) (primN 0))
        ((List.nil, .letIn (.named "p") (app2K ``Nat.sub (enc n) (primN 1))
            (.app (.app s (.bvar 0)) (mkApps natRecF (mo :: z :: s :: LBTerm.bvar 0 :: List.nil)))) ::
         (List.nil, z) :: List.nil)) r) :
    LBEvalS RNatS defaultFlags lenv (mkApps natRecF (mo :: z :: s :: d :: List.nil)) r := by
  refine .fix (argsv := mo :: z :: s :: List.nil) rfl (evalS_natRecF_pre hmo hz hs) hd rfl ?_
  refine .beta (.beta (.beta (.beta (.atom rfl) (by simp [encLit?]) hmo (.atom rfl))
    (by simp [encLit?]) hz (.atom rfl)) (by simp [encLit?]) hs (.atom rfl)) (by simp [encLit?])
    (Middle.LBoxNat.enc_self n) ?_
  simp +decide only [csubst, csubstB, List.length_nil, Nat.add_zero, Nat.zero_add,
    Nat.reduceAdd, ↓reduceIte, TargetSubst.csubst_closedn _ _ 0 _ hcm (Nat.zero_le _),
    TargetSubst.csubst_closedn _ _ 0 _ hcz (Nat.zero_le _),
    TargetSubst.csubst_closedn _ _ 0 _ hcs (Nat.zero_le _)] at h ⊢
  exact h

/-- **`Nat.rec` on `0`**: the fixpoint applied to values `mo z s` and to a term evaluating to
`enc 0` evaluates as `z`. -/
theorem evalS_natRecF_zero (H : CasesEnvS defaultFlags lenv) {mo z s d r : LBTerm}
    (hmo : LBEvalS RNatS defaultFlags lenv mo mo) (hz : LBEvalS RNatS defaultFlags lenv z z)
    (hs : LBEvalS RNatS defaultFlags lenv s s)
    (hcm : closedn 0 mo = true) (hcz : closedn 0 z = true) (hcs : closedn 0 s = true)
    (hd : LBEvalS RNatS defaultFlags lenv d (enc 0)) (hr : LBEvalS RNatS defaultFlags lenv z r) :
    LBEvalS RNatS defaultFlags lenv (mkApps natRecF (mo :: z :: s :: d :: List.nil)) r := by
  refine evalS_natRecF_body hmo hz hs hcm hcz hcs hd ?_
  have hbeq := evalS_kernelOp2 (c := ``Nat.beq) (op := opBeq) rfl rfl H.beq
    (Middle.LBoxNat.enc_self 0) (evalS_lit_small (lenv := lenv) (fl := defaultFlags) (k := 0)
      (by decide))
  obtain ⟨cd, hc, hn⟩ := H.bool true
  refine .iota (xargs := List.nil) (br := (List.nil, z)) H.block
    (by simpa [app2K, opBeq, op2, NatRes.toLB, boolT, mkApps] using hbeq) hc rfl
    (by simp [hn]) rfl ?_
  simpa [iotaRed, substl] using hr

/-- **`Nat.rec` on `k + 1`**: the fixpoint applied to values `mo z s` and to a term evaluating to
`enc (k + 1)` evaluates as `s (enc k) (F mo z s (enc k))`; `Nat.sub (k + 1) 1` is evaluated by the
realizer. -/
theorem evalS_natRecF_succ (H : CasesEnvS defaultFlags lenv) {mo z s d r : LBTerm} {k : Nat}
    (hmo : LBEvalS RNatS defaultFlags lenv mo mo) (hz : LBEvalS RNatS defaultFlags lenv z z)
    (hs : LBEvalS RNatS defaultFlags lenv s s)
    (hcm : closedn 0 mo = true) (hcz : closedn 0 z = true) (hcs : closedn 0 s = true)
    (hd : LBEvalS RNatS defaultFlags lenv d (enc (k + 1)))
    (hr : LBEvalS RNatS defaultFlags lenv
      (.app (.app s (enc k)) (mkApps natRecF (mo :: z :: s :: enc k :: List.nil))) r) :
    LBEvalS RNatS defaultFlags lenv (mkApps natRecF (mo :: z :: s :: d :: List.nil)) r := by
  refine evalS_natRecF_body hmo hz hs hcm hcz hcs hd ?_
  have hbeq := evalS_kernelOp2 (c := ``Nat.beq) (op := opBeq) rfl rfl H.beq
    (Middle.LBoxNat.enc_self (k + 1)) (evalS_lit_small (lenv := lenv) (fl := defaultFlags) (k := 0)
      (by decide))
  have hsub := evalS_kernelOp2 (c := ``Nat.sub) (op := opSub) rfl rfl H.sub
    (Middle.LBoxNat.enc_self (k + 1)) (evalS_lit_small (lenv := lenv) (fl := defaultFlags) (k := 1)
      (by decide))
  have e : (opSub.f ([k + 1, 1])).toLB = enc k := by simp [opSub, op2, NatRes.toLB]
  rw [e] at hsub
  obtain ⟨cd, hc, hn⟩ := H.bool false
  refine .iota (xargs := List.nil) (br := (List.nil, .letIn (.named "p")
      (app2K ``Nat.sub (enc (k + 1)) (primN 1))
      (.app (.app s (.bvar 0)) (mkApps natRecF (mo :: z :: s :: LBTerm.bvar 0 :: List.nil)))))
    H.block (by simpa [app2K, opBeq, op2, NatRes.toLB, boolT, mkApps] using hbeq) hc rfl
    (by simp [hn]) rfl ?_
  simp only [iotaRed, List.drop_nil, List.reverse_nil, substl, List.foldl_nil]
  refine .zeta hsub ?_
  have hF : closedn 0 natRecF = true := by decide
  simpa [csubst, mkApps, TargetSubst.csubst_closedn _ _ 0 _ hcm (Nat.zero_le _),
    TargetSubst.csubst_closedn _ _ 0 _ hcz (Nat.zero_le _),
    TargetSubst.csubst_closedn _ _ 0 _ hcs (Nat.zero_le _),
    TargetSubst.csubst_closedn _ _ 0 _ hF (Nat.zero_le _)] using hr

end EraseProof.Machine.Rec
