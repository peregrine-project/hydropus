import Middle.LBoxNat.RealizerRoute

/-!
# Lean with binary `Nat` to VeIR, with one check on the front's output

The check `frontCheckS (lenv, tb)` tests closedness, the absence of the binder `limbs` and
`rgoodB` on the front's output. `lboxHyp_front` gives `M4.LBoxHyp` for every program of the
front's fragment whose output passes it, and `lean_veir_m5f_correct` is the correctness theorem
of the route with that check.

`natFront` and `natTail` are a front and the tail of this route as `RFront RNatS` and
`RTail RNatS`; `lboxHyp_env` and `lean_veir_m5e_correct` are the generic theorem for
`M4.LBoxHyp` and the generic correctness of the route (`LBoxNat/RealizerRoute.lean`) at them.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat AsmNat.Machine
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof.PassB.N (RNatS)

namespace Middle.LBoxNat

open LcnfProof.Impure
open AsmNat.Machine (KExp)

/-! ## The tail, and the front with the check on its output -/

/-- **The tail for `RNatS`**: pass B with `Nat` builtins (with `natChecks`), the λpure
passes, the wrapper translation, the emitter and VeIR's parser (with the emitter's checks); the
conclusion is `M4.VeirNum rt l`. -/
def natTail (rt : LeanRt) (l : Nat) : RTail RNatS where
  Out := LcnfProof.PassB.PassBOut × VProgN
  Ok pq o := LcnfProof.PassB.N.natChecks pq.1 pq.2 = true ∧
    LcnfProof.PassB.N.passBOut pq.1 pq.2 = .ok o.1 ∧ emitCompileN (M4.m4Ds o.1.decls) = .ok o.2 ∧
    emitCheckN l (M4.m4Ds o.1.decls) = true
  Res o v := M4.VeirNum rt l (M4.m4Ds o.1.decls) o.2 v
  correct ho hv := M4.tail_m4 rt l ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 hv

/-- **The `.machine` front for `RNatS`, with the check `frontCheckS` on its output.** -/
def natFrontF : RFront RNatS where
  Prog := NatProg
  Hyp := NatHyp
  Err := EraseError
  compile := frontNCompile
  SrcVal p v := SrcNatM List.nil p.k.toExpr v
  chk _ q := frontCheckS q
  eval H hf hev := M4.front_eval H hf hev
  front_check _ _ hc := hc

/-- **`M4.LBoxHyp` for the programs of the front's fragment** whose output passes
`frontCheckS`: the generic theorem of the route at `natFrontF`. -/
theorem lboxHyp_front (n : Nat) {p : NatProg} (H : NatHyp p) {lenv : GlobalDeclarations}
    {tb : LBTerm} {pq' : GlobalDeclarations × LBTerm} {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb)) (hev : SrcNatM List.nil p.k.toExpr v)
    (hm : M4.m4Prog n (lenv, tb) = some pq') (hc : frontCheckS (lenv, tb) = true) :
    M4.LBoxHyp (lenv, tb) pq' :=
  ⟨lboxHypR (F := natFrontF) keepsRes_natKeep n (p := p) H hf hev hm hc⟩

/-- **Lean with binary `Nat` to VeIR through the middle end, with one check on the
front's output**, `frontCheckS (lenv, tb)` (closed term and bodies, no binder `limbs`,
`rgoodB`): the generic correctness of the route at `natFrontF` and `natTail rt l`. -/
theorem lean_veir_m5f_correct (rt : LeanRt) (l n : Nat) {p : NatProg} (H : NatHyp p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {pq' : GlobalDeclarations × LBTerm}
    {out : LcnfProof.PassB.PassBOut} {q : VProgN} {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb))
    (hm : M4.m4Prog n (lenv, tb) = some pq')
    (hc : frontCheckS (lenv, tb) = true)
    (hk : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true)
    (hout : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out)
    (hq : emitCompileN (M4.m4Ds out.decls) = .ok q) (he : emitCheckN l (M4.m4Ds out.decls) = true)
    (hev : SrcNatM List.nil p.k.toExpr v) :
    M4.VeirNum rt l (M4.m4Ds out.decls) q v :=
  routeR_correct (F := natFrontF) (T := natTail rt l) (o := (out, q)) keepsRes_natKeep n (p := p)
    H hf hm hc ⟨hk, hout, hq, he⟩ hev

/-! ## The main term from the front's hypotheses -/

/-- The value literals of the source program are below `2^62` (`KExp.val n` is erased to
`enc n`, a limb λ above that bound). -/
def smallVals : KExp → Bool
  | .lit _ | .var _ | .zero => true
  | .val n => decide (n ≤ smallMax)
  | .succ a => smallVals a
  | .op _ a b => smallVals a && smallVals b
  | .cases d z b => smallVals d && smallVals z && smallVals b
  | .recN z s d => smallVals z && smallVals s && smallVals d

theorem noLimbs_nexp : ∀ e : NExp, noLimbs e.toLB = true
  | .lit _ => rfl
  | .app1 _ _ a => by simp [NExp.toLB, Middle.LBoxNat.noLimbs, noLimbs_nexp a]
  | .app2 _ _ a b => by
    simp [NExp.toLB, AsmNat.app2, Middle.LBoxNat.noLimbs, noLimbs_nexp a, noLimbs_nexp b]

theorem isLimbs_n : isLimbs (.named "n") = false := rfl
theorem isLimbs_ih : isLimbs (.named "ih") = false := rfl
theorem isLimbs_m : isLimbs (.named "m") = false := rfl

theorem noLimbs_toLB : ∀ k : KExp, smallVals k = true → noLimbs k.toLB = true
  | .lit n, _ => noLimbs_nexp (litN n)
  | .val n, h => by
    simp only [smallVals, decide_eq_true_eq] at h
    simp only [KExp.toLB, enc, h, ite_true]
    rfl
  | .var _, _ => rfl
  | .zero, _ => rfl
  | .succ a, h => by
    simp only [smallVals] at h
    simp [KExp.toLB, app2, primN, Middle.LBoxNat.noLimbs, noLimbs_toLB a h]
  | .op _ a b, h => by
    simp only [smallVals, Bool.and_eq_true] at h
    simp [KExp.toLB, app2, Middle.LBoxNat.noLimbs, noLimbs_toLB a h.1, noLimbs_toLB b h.2]
  | .cases d z b, h => by
    simp only [smallVals, Bool.and_eq_true] at h
    simp [KExp.toLB, AsmNat.casesT', AsmNat.app2, primN, Middle.LBoxNat.noLimbs, noLimbsB, isLimbs_m,
      noLimbs_toLB d h.1.1, noLimbs_toLB z h.1.2, noLimbs_toLB b h.2]
  | .recN z s d, h => by
    simp only [smallVals, Bool.and_eq_true] at h
    simp [KExp.toLB, mkApps, Middle.LBoxNat.noLimbs, isLimbs_n, isLimbs_ih,
      noLimbs_toLB z h.1.1, noLimbs_toLB s h.1.2, noLimbs_toLB d h.2]

/-- The check on the environment the front emits: closed bodies, no binder `limbs`, `rgoodB`. -/
def envCheckS (lenv : GlobalDeclarations) : Bool :=
  NaturalModel.LBEvalFuel.bodiesClosedB lenv && envNoLimbsB lenv && rgoodB lenv

/-- **`frontCheckS` from the front's hypotheses**: under `NatHyp` the main term is `k.toLB`
(from `MachineHyp`), closed by the scoping `Sc 0` and without a limb λ when the value
literals are small; the environment is checked by `envCheckS`. -/
theorem frontCheckS_of {p : NatProg} (H : NatHyp p) {lenv : GlobalDeclarations} {tb : LBTerm}
    (hf : frontNCompile p = .ok (lenv, tb)) (hs : smallVals p.k = true)
    (he : envCheckS lenv = true) : frontCheckS (lenv, tb) = true := by
  obtain ⟨lenv', inl', hrun, -⟩ := H.run.run
  obtain ⟨inl, -, hp⟩ := frontNCompile_ok hf
  rw [hrun] at hp
  simp only [Except.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨h1, -⟩ := hp
  injection h1 with e1 e2
  injection e2 with e3
  subst e1 e3
  have hc := KExp.closed_toLB p.k H.sc
  simp only [envCheckS, Bool.and_eq_true] at he
  simp only [frontCheckS, inv0, shrinkCheck, noLimbsProg, Bool.and_eq_true]
  exact ⟨⟨⟨hc, he.1.1⟩, noLimbs_toLB p.k hs, he.1.2⟩, he.2⟩

/-! ## The front with the checks on the source and the environment -/

/-- **The `.machine` front for `RNatS` with checks on the source**: `NatHyp` programs, the `.machine` front's compiler, the source
evaluation `SrcNatM`, and the check `smallVals` on the source with `envCheckS` on the emitted
environment. -/
def natFront : RFront RNatS where
  Prog := NatProg
  Hyp := NatHyp
  Err := EraseError
  compile := frontNCompile
  SrcVal p v := SrcNatM List.nil p.k.toExpr v
  chk p q := smallVals p.k && envCheckS q.1
  eval H hf hev := M4.front_eval H hf hev
  front_check H hf hc := by
    simp only [Bool.and_eq_true] at hc
    exact frontCheckS_of H hf hc.1 hc.2

/-- **`M4.LBoxHyp` for the programs of the front's fragment** with small value literals, whose
emitted environment passes `envCheckS`: the generic theorem of the route at `natFront`. -/
theorem lboxHyp_env (n : Nat) {p : NatProg} (H : NatHyp p) {lenv : GlobalDeclarations}
    {tb : LBTerm} {pq' : GlobalDeclarations × LBTerm} {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb)) (hev : SrcNatM List.nil p.k.toExpr v)
    (hm : M4.m4Prog n (lenv, tb) = some pq') (hs : smallVals p.k = true)
    (he : envCheckS lenv = true) : M4.LBoxHyp (lenv, tb) pq' :=
  ⟨lboxHypR (F := natFront) keepsRes_natKeep n (p := p) H hf hev hm
    (by simp only [natFront, hs, he, Bool.and_self])⟩

/-- **Lean with binary `Nat` to VeIR through the middle end, with a check on the emitted
environment**, `smallVals p.k` and `envCheckS lenv`: the generic correctness of the route at
`natFront` and `natTail rt l`. -/
theorem lean_veir_m5e_correct (rt : LeanRt) (l n : Nat) {p : NatProg} (H : NatHyp p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {pq' : GlobalDeclarations × LBTerm}
    {out : LcnfProof.PassB.PassBOut} {q : VProgN} {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb))
    (hm : M4.m4Prog n (lenv, tb) = some pq')
    (hs : smallVals p.k = true) (he : envCheckS lenv = true)
    (hk : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true)
    (hout : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out)
    (hq : emitCompileN (M4.m4Ds out.decls) = .ok q) (he' : emitCheckN l (M4.m4Ds out.decls) = true)
    (hev : SrcNatM List.nil p.k.toExpr v) :
    M4.VeirNum rt l (M4.m4Ds out.decls) q v :=
  routeR_correct (F := natFront) (T := natTail rt l) (o := (out, q)) keepsRes_natKeep n (p := p)
    H hf hm (by simp only [natFront, hs, he, Bool.and_self]) ⟨hk, hout, hq, he'⟩ hev

/-! ## Instances -/

namespace Inst

open AsmNat.Machine.Inst AsmNat.NonVacuity

end Inst

end Middle.LBoxNat
