import Middle.Typed.OpsAt

/-!
# The checks at a program that declares `Nat.mod`

`EnvChecks` (`RunsO.lean`) checks the equation of `Nat.mod` by `ModGo.modEqB`: 18 judgements, with a conversion
checker that unfolds every constant. Two of them, number 0 (the step of `Nat.modCore.go`) and number 10
(`Nat.modCore` in terms of `Nat.modCore.go`), take more than 16 GB each in the kernel on the environment of
`trSum 4`. Here these two run with the checker that keeps some constants opaque
(`Middle/Prim/Eq/Stop.lean`); a result of it carries its derivation, as before. The other 16 are unchanged.

* `opEqAt_mod_of_on`: `opEqAt_mod_of_B` for any test that gives the 18 judgements; `modSchemas_of_all`: ours does;
* `opsAt_of_parts`: the equations of all operations, with that of `Nat.mod` as a premise;
* `EnvChecksM`, `src_of_lit`: **the checks on the literal give the premise of `typed_front_full_ops_src`**.

`k1EnvCheck` is not proved for such a program, and is not needed.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open EraseProof.MachineEnv.DivGo EraseProof.MachineEnv.ModGo
open EraseProof.ProgModel.Gen Pipeline Pipeline.Spec
open Middle.Prim.Eq (modEqOn modJs modJ modEqOn_and defeqS stopOf ok_of_defeqS)
open Metalean (Env Sigs EnvWF Expr Ctx Defeq)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)

namespace Middle.Typed

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-! ## `Nat.mod` -/

/-- The constants that stay opaque in judgement 0. -/
def modStop0 : List Name := List.cons ``Nat.sub (List.cons ``Nat.ble List.nil)

/-- The constants that stay opaque in judgement 10; `Nat.ble` computes `0 < y + 1` there. -/
def modStop10 : List Name := List.cons ``Nat.modCore.go (List.cons ``Nat.sub List.nil)

/-- Judgement 0 with opaque constants. -/
def modSt0 (hE : EnvWF E) (B : Binds ζ) (A : Atoms ζ) (_ : CH ζ) : Bool :=
  defeqS (stopOf B modStop0) 300 hE (ctx5E 300 hE A) A.nat (jUL A) (mUR A)

/-- Judgement 10 with opaque constants. -/
def modSt10 (hE : EnvWF E) (B : Binds ζ) (A : Atoms ζ) (_ : CH ζ) : Bool :=
  defeqS (stopOf B modStop10) 300 hE (ctxDE 300 hE A) A.nat (jD1L A) (jD1R A)

/-- The 18 judgements, 0 and 10 with opaque constants. -/
def modAll (hE : EnvWF E) (B : Binds ζ) (A : Atoms ζ) (mc : CH ζ) : Bool :=
  (modSt0 hE B A mc && modJs 300 hE 1 9 A mc) && (modSt10 hE B A mc && modJs 300 hE 11 2 A mc) &&
    modJs 300 hE 13 5 A mc

theorem modSchemas_of_all {hE : EnvWF E} {A : Atoms ζ} {mc : CH ζ} (h : modAll hE B A mc = true) :
    ModSchemas A mc E := by
  simp only [modAll, modJs, modJ, Bool.and_eq_true, Nat.add_zero, Nat.reduceAdd, true_and] at h
  obtain ⟨⟨⟨h1, ⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, ⟨h11, h12, h13⟩⟩,
    ⟨⟨⟨h14, h15⟩, h16⟩, h17⟩, h18⟩ := h
  obtain ⟨o5, j1⟩ := ok_of_defeqS h1
  obtain ⟨o7, j2⟩ := ok_of_tyIn h2
  obtain ⟨o6t, j3⟩ := ok_of_defeqIn h3
  obtain ⟨o6f, j4⟩ := ok_of_defeqIn h4
  obtain ⟨o5g, j5⟩ := ok_of_tyIn h5
  obtain ⟨-, j6⟩ := ok_of_tyIn h6
  obtain ⟨o2, j7⟩ := ok_of_tyIn h7
  obtain ⟨o3b, j8⟩ := ok_of_tyIn h8
  obtain ⟨-, j9⟩ := ok_of_tyIn h9
  obtain ⟨-, j10⟩ := ok_of_defeqIn h10
  obtain ⟨oD, j11⟩ := ok_of_defeqS h11
  obtain ⟨-, j12⟩ := ok_of_tyIn h12
  obtain ⟨-, j13⟩ := ok_of_tyIn h13
  obtain ⟨-, j14⟩ := ok_of_defeqIn h14
  obtain ⟨oM4, j15⟩ := ok_of_tyIn h15
  obtain ⟨oM3t, j16⟩ := ok_of_defeqIn h16
  obtain ⟨oM3f, j17⟩ := ok_of_defeqIn h17
  obtain ⟨-, j18⟩ := ok_of_defeqIn h18
  exact ⟨o5, o7, o6t, o6f, o5g, oD, o2, o3b, oM4, oM3t, oM3f, j1, j2, j3, j4, j5, j6, j7, j8, j9,
    j10, j11, j12, j13, j14, j15, j16, j17, j18⟩

/-! ## All operations -/

/-- **The equations of the operations** from the checks on typed terms, with that of `Nat.mod` as a premise. -/
theorem opsAt_of_parts {hE : EnvWF E}
    (hall : (kernelOps.all fun op =>
      op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
        moreOps.contains op.name || (decOp? op.name).isSome || (B op.name).isNone) = true)
    (hble : bleEqB 300 E hE B = true) (hadd : addEqB 300 E hE B = true) (hbeq : beqEqB 300 E hE B = true)
    (hsub : subEqB 300 E hE B = true) (hmul : mulEqB 300 E hE B = true) (hshl : shlEqB 300 E hE B = true)
    (hmod : OpEqAt E B ``Nat.mod opMod) (habs : absentB B = true) :
    ∀ c op, kernelOp? c = some op → decOp? c = none → OpEqAt E B c op :=
  have hmul' := opEqAt_mul_of_B hmul (opEqAt_add_of_B hadd)
  opsAt_of_facts hall (opEqAt_ble_of_B hble) (opEqAt_add_of_B hadd) (opEqAt_beq_of_B hbeq) (opEqAt_sub_of_B hsub)
    hmul' (opEqAt_shl_of_B hshl hmul') hmod habs

/-- `machineSrc_of_checks` with the equations of the operations as a premise. -/
theorem machineSrc_of_ops {s : FrontSrc} (r : FrontOK s)
    (hs : (machineSigmaB r.1.view r.1.cfg r.1.P && natBindsB r.1.B && boolBindsB r.1.B &&
      boolNPB r.1.E r.1.B) = true)
    (hops : ∀ c op, kernelOp? c = some op → decOp? c = none → OpEqAt r.1.E r.1.B c op)
    (hd : decOpB 300 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B = true)
    (hfo : foChecksB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B = true) : MachineSrc r.1.E r.1.B r.1.lps r.1.σ := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨hσ, hN⟩, hBo⟩, hNP⟩ := hs
  have hE := r.2.2.2.2.2.2.hwf
  obtain ⟨htab, hnd, hbd, hkn, hlvl, hrec, hcases⟩ := machineSigma_of_B hσ
  obtain ⟨ηN, hT, hNB, hlN⟩ := foChecks_of_B hfo
  have hdefeq : ∀ {lps : List Name}, KernelOpsDefeq r.1.E r.1.B lps := fun {_} =>
    kernelOpsDefeq_of_natOpEq hE (natBinds_of_B hN) (boolBinds_of_B hBo) hops
  have hdec : DecOpsOK r.1.E r.1.B r.1.lps r.1.σ := by
    have hl : r.1.lps = List.nil := r.2.2.2.2.1
    rw [hl]
    refine decOpsOK_of_B r.2.2.2.2.2.2.henv rfl hd (natBinds_of_B hN) hdefeq ?_
    rintro c o ho ⟨c', us', bb, h1, h2, h3⟩
    cases h1
    obtain ⟨op, hk⟩ : ∃ op, kernelOp? c = some op := by
      rcases (decName_cases ho).2 with rfl | rfl | rfl
      · exact ⟨opDecEq, rfl⟩
      · exact ⟨opDecLt, rfl⟩
      · exact ⟨opDecLe, rfl⟩
    obtain ⟨_, _, _, rfl, -⟩ := hT c op bb hk h2
    cases h3
  exact {
    dec := hdec
    table := htab
    natNE := natNE_of hE hT hNB hlN
    spineNE := spineNE_of hE hT hNB hlN
    tableNS := fun c op bb hk hb => by
      obtain ⟨_, _, _, rfl, -⟩ := hT c op bb hk hb
      rfl
    natDecl := hnd
    tableKn := hkn
    tableLvl := hlvl
    natRecKn := hrec
    natCases := hcases
    boolNP := boolNP_of_B hNP
    defeq := hdefeq
    boolDecl := hbd
    natBinds := natBinds_of_B hN }

/-! ## The premise -/

/-- The checks of `s` on the environment of the literal, at a program that declares `Nat.mod`: `EnvChecks` with
`mod` and `absent` in place of `rest`. -/
structure EnvChecksM (s : FrontSrc) {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) (fb : Bool) (A : STy) :
    Prop where
  names : viewNamesB s.view s.names = true
  pre : (preDefsCheck 300 300 E B hE s.view s.cfg s.P).toBool = true
  main : mainB' 300 300 E B hE s.e = true
  sigma : (machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B && boolNPB E B) = true
  all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (B op.name).isNone) = true
  ble : bleEqB 300 E hE B = true
  add : addEqB 300 E hE B = true
  beq : beqEqB 300 E hE B = true
  sub : subEqB 300 E hE B = true
  mul : mulEqB 300 E hE B = true
  shl : shlEqB 300 E hE B = true
  mod : modEqOn (modAll hE B) B = true
  absent : absentB B = true
  dec1 : decB1 E hE B = true
  dec2 : decB2 E hE B = true
  dec3 : decB3 E hE B = true
  fo : foChecksB 300 E hE B = true
  types : EraseProof.Machine.Iface2.opTypesB 300 E hE B = true
  binds : bindsB B = true
  frag : fragOn fb A s ζ E hE B = true

/-- **The checks on the literal give the premise of `typed_front_full_ops_src`.** -/
theorem src_of_lit {s : FrontSrc} {L : CLit} {fb : Bool} {A : STy} (h : OkAt s.P L)
    (c : EnvChecksM s L.E h.props.2 L.B fb A) :
    ∃ r : FrontOK s, MachineSrc r.1.E r.1.B r.1.lps r.1.σ ∧
      EraseProof.Machine.Iface2.opTypesR 300 r = true ∧ bindsB r.1.B = true ∧ fragR fb A r = true := by
  classical
  have hg : GenOn' s L.E h.props.2 L.B := by
    have hp := h.props
    obtain ⟨g, hA, hm⟩ := id h
    exact frontGen_of_cLit' hA hm hp c.names c.pre c.main
  have hops := opsAt_of_parts c.all c.ble c.add c.beq c.sub c.mul c.shl
    (opEqAt_mod_of_on (fun _ _ => modSchemas_of_all) c.mod (opEqAt_sub_of_B c.sub) (opEqAt_ble_of_B c.ble))
    c.absent
  obtain ⟨r, -, hF⟩ := hg
  obtain ⟨hP, hv, hcf, -⟩ := r.2
  refine ⟨r, machineSrc_of_ops r ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · rw [hP, hv, hcf]
    exact (hF fun _ E _ B => machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B && boolNPB E B).trans
      c.sigma
  · have := (hF fun _ E _ B => decide (∀ c op, kernelOp? c = some op → decOp? c = none → OpEqAt E B c op)).trans
      (decide_eq_true hops)
    exact of_decide_eq_true this
  · exact (hF fun _ E hE B => decOpB 300 300 E hE B).trans (decOpB_of_parts' c.dec1 c.dec2 c.dec3)
  · exact (hF fun _ E hE B => foChecksB 300 E hE B).trans c.fo
  · exact (hF fun _ E hE B => EraseProof.Machine.Iface2.opTypesB 300 E hE B).trans c.types
  · exact (hF fun _ _ _ B => bindsB B).trans c.binds
  · have h1 : fragR fb A r = fragOn fb A s r.1.ζ r.1.E r.2.2.2.2.2.2.hwf r.1.B := by
      unfold fragR fragOn
      cases headsOf r.1.B <;> rfl
    exact h1.trans ((hF (fragOn fb A s)).trans c.frag)

end Middle.Typed
