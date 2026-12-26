import EraseProof.Machine.NV.CasesShape
import Middle.LBoxNat.PSPasses
import EraseProof.Machine.Iface2.NatRecSuccTyped

/-!
# Boolean checks for `MachineLenv` and `ResDeps`

The simulation for machine naturals assumes `MachineEnv E B lps σ lenv`, which `MachineEnv.of`
builds from `MachineSrc` of the source environment and `MachineLenv` of the λ□ environment `lenv`.
This file gives checks that the kernel can evaluate on a given program:

* `machineLenv_of_check`: the check `lenvCheckB` on `lenv`, together with `ResDeps`, gives
  `MachineLenv`;
* `resDeps_of_B`: the check `axOkB`, together with the erasure of the block of `Bool`, gives
  `ResDeps`;
* `erasesInd_bool_of_B`: the check `boolIndB` gives the erasure of the block of `Bool`.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline Pipeline.Spec
open EraseProof.MachineEnv Middle.FrontProg.Inst
open EraseProof.Machine EraseProof.Machine.NV
open Metalean (Defeq)

namespace EraseProof.Machine.Iface2

/-- A λ□ constant declared without a body (an axiom). -/
def axiomB (lenv : GlobalDeclarations) (kn : Kername) : Bool :=
  match lookupConst lenv kn with
  | some cb => cb.cst_body.isNone
  | none => false

theorem axiomB_sound {lenv : GlobalDeclarations} {kn : Kername} (h : axiomB lenv kn = true) :
    lookupConst lenv kn = some ⟨none⟩ := by
  unfold axiomB at h
  split at h
  · rename_i cb hcb
    rw [hcb]
    cases cb with
    | mk b => cases b <;> simp_all
  · cases h

/-- The constructor `c` of `Bool`'s λ□ block is not propositional, has no parameters and no
arguments. -/
def boolCtorB (lenv : GlobalDeclarations) (c : Nat) : Bool :=
  match ctorIsPropParsDecl lenv boolInd c with
  | some (p, n, cd) => !p && n == 0 && cd.nargs == 0
  | none => false

theorem boolCtorB_sound {lenv : GlobalDeclarations} {c : Nat} (h : boolCtorB lenv c = true) :
    ∃ cdecl, ctorIsPropParsDecl lenv boolInd c = some (false, 0, cdecl) ∧ cdecl.nargs = 0 := by
  unfold boolCtorB at h
  split at h
  · rename_i p n cd hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
    exact ⟨cd, hc, h3⟩
  · cases h

/-- **The fields of `MachineLenv` other than `resDeps`, as a check.** -/
def lenvCheckB (lenv : GlobalDeclarations) : Bool :=
  axiomB lenv (toKername ``Nat.add) && axiomB lenv (toKername ``Nat.shiftLeft) &&
    axiomB lenv (toKername ``Nat.beq) && axiomB lenv (toKername ``Nat.sub) &&
    boolCtorB lenv 0 && boolCtorB lenv 1 && Middle.LBoxNat.rgoodB lenv

/-- `MachineLenv` from the check and `ResDeps`. -/
theorem machineLenv_of_check {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {lenv : GlobalDeclarations} (h : lenvCheckB lenv = true) (hR : ResDeps E B σ lenv) :
    MachineLenv E B σ lenv := by
  simp only [lenvCheckB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hadd, hshl⟩, hbeq⟩, hsub⟩, hb0⟩, hb1⟩, hrg⟩ := h
  refine ⟨axiomB_sound hadd, axiomB_sound hshl,
    ⟨rfl, axiomB_sound hbeq, axiomB_sound hsub, fun b => ?_⟩, hR,
    Middle.LBoxNat.rgoodS_of_B hrg⟩
  cases b
  · exact boolCtorB_sound hb0
  · exact boolCtorB_sound hb1

/-- The check on the output of a run of the pinned compiler's two stages. -/
def runLenvB (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match collectDepsMachine view cfg e with
  | .error _ => false
  | .ok decls => match erasePureD view cfg decls e with
    | .ok (.untyped lenv (some _), _) => lenvCheckB lenv
    | _ => false

theorem runLenv_of_B {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    (h : runLenvB view cfg e = true) :
    ∃ decls lenv tb, collectDepsMachine view cfg e = .ok decls ∧
      frontMDOf view cfg e = .ok (lenv, tb) ∧ lenvCheckB lenv = true := by
  unfold runLenvB at h
  split at h
  · cases h
  · rename_i decls hcd
    split at h
    · rename_i lenv tb inl hrun
      exact ⟨decls, lenv, tb, hcd, by simp [frontMDOf, hcd, hrun], h⟩
    · cases h

/-- The check at the literal program `5` (kernel). -/
theorem fiveLenvB : runLenvB allS.view cfgK eFive = true := by decide +kernel

/-- **`MachineEnv` at the literal program `5`, given `ResDeps`**: the program has K1-NV's
precondition, the pinned `frontM` compiles it to `(lenv, tb)`, the restricted source environment
satisfies `MachineSrc`, and with `ResDeps` the pair satisfies `MachineEnv`. -/
theorem five_machineEnv_of_resDeps :
    ∃ (p : FrontProg) (decls : List ConstantInfo) (lenv : GlobalDeclarations) (tb : LBTerm),
      K1Pre p ∧ p.e = eFive ∧ collectDepsMachine p.view p.cfg p.e = .ok decls ∧
      frontM p = .ok (lenv, tb) ∧ MachineSrc p.E p.B p.lps (evalEnvOf p.view p.cfg decls) ∧
      (ResDeps p.E p.B (evalEnvOf p.view p.cfg decls) lenv →
        MachineEnv p.E p.B p.lps (evalEnvOf p.view p.cfg decls) lenv) := by
  obtain ⟨p, hP, hv, hc, he, hpre⟩ := k1PreP_allLit 5
  obtain ⟨decls, lenv, tb, hcd, hrun, hchk⟩ := runLenv_of_B fiveLenvB
  have hcd' : collectDepsMachine p.view p.cfg p.e = .ok decls := by
    rw [hv, hc, he]; exact hcd
  obtain ⟨hH, -, hS, hC⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, -, hS'⟩ :=
    collectMSpec'_of hH.henv hH.hview hH.hpre hH.he hC hS hcd'
  refine ⟨p, decls, lenv, tb, ⟨hH, by rw [hc]; rfl, hS, hC⟩, he, hcd',
    by rw [NV.frontM_eq, hv, hc, he]; exact hrun, hS', fun hR => ?_⟩
  exact MachineEnv.of hS' (machineLenv_of_check hchk hR)

/-! ## `ResDeps` at a λ□ environment whose axioms are `Nat.add`, `Nat.shiftLeft`, `Nat.beq`,
`Nat.sub` -/

/-- Every λ□ axiom is one of `Nat.add`, `Nat.shiftLeft`, `Nat.beq`, `Nat.sub`, and `Nat.rec` is not
a constant. -/
def axOkB (lenv : GlobalDeclarations) : Bool :=
  (lenv.all fun d => match d.2 with
    | .constantDecl cb => cb.cst_body.isSome || d.1 == toKername ``Nat.add ||
        d.1 == toKername ``Nat.shiftLeft || d.1 == toKername ``Nat.beq || d.1 == toKername ``Nat.sub
    | _ => true) && (lookupConst lenv (toKername ``Nat.rec)).isNone

/-- `Bool`'s block is erased to a non-propositional λ□ inductive with its constructors' arities. -/
def boolIndB (decls : List ConstantInfo) (lenv : GlobalDeclarations) : Bool :=
  match findDecl decls ``Bool with
  | some (.inductInfo iv) =>
    iv.all == [``Bool] &&
    (match lookupInd lenv ⟨blockKername iv, 0⟩ with
     | some (mib, ob) => mib.npars == iv.numParams && ob.ctors.length == iv.ctors.length &&
        !ob.propositional && (List.range iv.ctors.length).all fun k =>
          match iv.ctors[k]?, ob.ctors[k]? with
          | some cn, some cb => (match findDecl decls cn with
              | some (.ctorInfo cv) => cb.nargs == cv.numFields
              | _ => false)
          | _, _ => false
     | none => false)
  | _ => false

theorem erasesInd_bool_of_B {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {decls : List ConstantInfo} {lenv : GlobalDeclarations} (hσ : σ.decls = decls)
    (h : boolIndB decls lenv = true) (hnp : ¬ PropInductive E B ``Bool) :
    ErasesInd E B σ lenv ``Bool := by
  subst hσ
  unfold boolIndB at h
  split at h
  · rename_i iv hiv
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hall, h2⟩ := h
    split at h2
    · rename_i mib ob hl
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
        List.mem_range] at h2
      obtain ⟨⟨⟨hnp', hlen⟩, hprop⟩, hcs⟩ := h2
      refine ⟨iv, hiv, fun j n hj => ?_⟩
      rw [hall] at hj
      match j, hj with
      | 0, hj =>
        cases hj
        refine ⟨iv, mib, ob, hiv, hl, hnp', hlen, fun k cn hk => ?_, ?_⟩
        · have hk' : k < iv.ctors.length := (List.getElem?_eq_some_iff.mp hk).1
          have hc := hcs k hk'
          rw [hk] at hc
          split at hc
          · rename_i cn' cb hcn hcb
            cases hcn
            split at hc
            · rename_i cv hcv
              exact ⟨cv, cb, hcv, hcb, by simpa using hc⟩
            · cases hc
          · cases hc
        · rw [hprop]
          exact ⟨fun h => absurd h (by simp), fun h => (hnp h).elim⟩
    · cases h2
  · cases h

theorem resDeps_of_B {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {lenv : GlobalDeclarations} (hax : axOkB lenv = true) (hbd : BoolDecl σ)
    (hEB : ErasesInd E B σ lenv ``Bool) : ResDeps E B σ lenv := by
  simp only [axOkB, Bool.and_eq_true, Option.isNone_iff_eq_none] at hax
  obtain ⟨hall, hrec⟩ := hax
  refine ⟨fun c ar g vs r hl hc hg => ?_, fun b hl => by rw [hrec] at hl; cases hl⟩
  have hc4 : c = toKername ``Nat.add ∨ c = toKername ``Nat.shiftLeft ∨
      c = toKername ``Nat.beq ∨ c = toKername ``Nat.sub := by
    unfold lookupConst at hl
    split at hl
    · rename_i x cb hf
      cases hl
      have hmem := List.mem_of_find?_eq_some hf
      have hx := List.find?_some hf
      have := List.all_eq_true.mp hall _ hmem
      simp only [Option.isSome_none, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this hx
      subst hx
      rcases this with ((h | h) | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · cases hl
  have hnat : ∀ (op : NatOp) (n : Name) (f : Nat → Nat → Nat), op = op2 n (fun a b => .nat (f a b)) →
      RNatS c = some (2, gS op) → ErasesDepsM E B σ lenv r := by
    intro op n f hop hR
    rw [hR] at hc
    cases hc
    unfold gS at hg
    split at hg
    · obtain ⟨xs, -, rfl⟩ := Option.map_eq_some_iff.1 hg
      obtain ⟨k, hk⟩ : ∃ k, op.f xs = .nat k := by
        subst hop
        match xs with
        | [] => exact ⟨0, rfl⟩
        | [_] => exact ⟨0, rfl⟩
        | [a, b] => exact ⟨f a b, rfl⟩
        | _ :: _ :: _ :: _ => exact ⟨0, rfl⟩
      rw [hk]
      exact Machine.deps_enc k
    · cases hg
  rcases hc4 with rfl | rfl | rfl | rfl
  · exact hnat opAdd _ _ rfl rfl
  · exact hnat opShiftLeft _ _ rfl rfl
  · have hR : RNatS (toKername ``Nat.beq) = some (2, gS opBeq) := rfl
    rw [hR] at hc
    cases hc
    unfold gS at hg
    split at hg
    · obtain ⟨xs, -, rfl⟩ := Option.map_eq_some_iff.1 hg
      have hk : (∃ b, opBeq.f xs = .bool b) ∨ opBeq.f xs = .nat 0 := by
        match xs with
        | [] => exact .inr rfl
        | [_] => exact .inr rfl
        | [a, b] => exact .inl ⟨_, rfl⟩
        | _ :: _ :: _ :: _ => exact .inr rfl
      rcases hk with ⟨b, hb⟩ | hb
      · rw [hb]
        exact .construct hbd.1 hEB (by simp)
      · rw [hb]
        exact Machine.deps_enc 0
    · cases hg
  · exact hnat opSub _ _ rfl rfl

/-- The checks of `ResDeps` on the output of a run of the pinned compiler's two stages. -/
def runResB (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match collectDepsMachine view cfg e with
  | .error _ => false
  | .ok decls => match erasePureD view cfg decls e with
    | .ok (.untyped lenv (some _), _) => axOkB lenv && boolIndB decls lenv
    | _ => false

theorem runRes_of_B {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    (h : runResB view cfg e = true) :
    ∃ decls lenv tb, collectDepsMachine view cfg e = .ok decls ∧
      frontMDOf view cfg e = .ok (lenv, tb) ∧ axOkB lenv = true ∧ boolIndB decls lenv = true := by
  unfold runResB at h
  split at h
  · cases h
  · rename_i decls hcd
    split at h
    · rename_i lenv tb inl hrun
      simp only [Bool.and_eq_true] at h
      exact ⟨decls, lenv, tb, hcd, by simp [frontMDOf, hcd, hrun], h.1, h.2⟩
    · cases h

/-- The checks of `ResDeps` at the literal program `5` (kernel). -/
theorem fiveResB : runResB allS.view cfgK eFive = true := by decide +kernel

/-- **`MachineEnv` at the literal program `5`**: K1-NV's program `eFive`, the source environment
the pass restricts to and the λ□ environment of the pinned `frontM`'s output satisfy `MachineEnv`
(an inhabitant of the hypothesis of `erases_correct_MR_statement7`). -/
theorem five_machineEnv :
    ∃ (p : FrontProg) (decls : List ConstantInfo) (lenv : GlobalDeclarations) (tb : LBTerm),
      K1Pre p ∧ p.e = eFive ∧ collectDepsMachine p.view p.cfg p.e = .ok decls ∧
      frontM p = .ok (lenv, tb) ∧
      MachineEnv p.E p.B p.lps (evalEnvOf p.view p.cfg decls) lenv := by
  obtain ⟨p, hP, hv, hc, he, hpre⟩ := k1PreP_allLit 5
  obtain ⟨decls, lenv, tb, hcd, hrun, hchk⟩ := runLenv_of_B fiveLenvB
  obtain ⟨decls', lenv', tb', hcd2, hrun2, hax, hbi⟩ := runRes_of_B fiveResB
  rw [hcd] at hcd2
  cases hcd2
  rw [hrun] at hrun2
  cases hrun2
  have hcd' : collectDepsMachine p.view p.cfg p.e = .ok decls := by
    rw [hv, hc, he]; exact hcd
  obtain ⟨hH, -, hS, hC⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, -, hS'⟩ :=
    collectMSpec'_of hH.henv hH.hview hH.hpre hH.he hC hS hcd'
  have hEB := erasesInd_bool_of_B (σ := evalEnvOf p.view p.cfg decls) rfl hbi hS'.boolNP
  refine ⟨p, decls, lenv, tb, ⟨hH, by rw [hc]; rfl, hS, hC⟩, he, hcd',
    by rw [NV.frontM_eq, hv, hc, he]; exact hrun, ?_⟩
  exact MachineEnv.of hS' (machineLenv_of_check hchk (resDeps_of_B hax hS'.boolDecl hEB))

/-! ## The hypotheses of `erases_correct_MR_statement7` at the literal program `5` -/

/-- No λ□ constant has a body. -/
def noBodiesB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun d => match d.2 with
    | .constantDecl cb => cb.cst_body.isNone
    | _ => true

theorem lenvClosed_of_noBodies {lenv : GlobalDeclarations} (h : noBodiesB lenv = true) :
    LenvClosed lenv := by
  intro kn cb b hl hb
  unfold lookupConst at hl
  split at hl
  · rename_i x cb' hf
    cases hl
    have := List.all_eq_true.mp h _ (List.mem_of_find?_eq_some hf)
    simp only [Option.isNone_iff_eq_none] at this
    rw [this] at hb
    cases hb
  · cases hl

/-- The main term is the `primInt` of `5`. -/
def prim5B (tb : LBTerm) : Bool :=
  match tb with
  | .prim ⟨.primInt, b⟩ => b == BitVec.ofNat 63 5
  | _ => false

theorem prim5_of_B {tb : LBTerm} (h : prim5B tb = true) : tb = primN 5 := by
  unfold prim5B at h
  split at h
  · rename_i b
    simp only [beq_iff_eq] at h
    subst h
    rfl
  · cases h

/-- The checks of the remaining hypotheses on a run of the pinned compiler's two stages. -/
def runInstB (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match collectDepsMachine view cfg e with
  | .error _ => false
  | .ok decls => match erasePureD view cfg decls e with
    | .ok (.untyped lenv (some tb), _) =>
      noBodiesB lenv && prim5B tb && etaTotalB (evalEnvOf view cfg decls)
    | _ => false

theorem runInst_of_B {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    (h : runInstB view cfg e = true) :
    ∃ decls lenv tb, collectDepsMachine view cfg e = .ok decls ∧
      frontMDOf view cfg e = .ok (lenv, tb) ∧ noBodiesB lenv = true ∧ prim5B tb = true ∧
      etaTotalB (evalEnvOf view cfg decls) = true := by
  unfold runInstB at h
  split at h
  · cases h
  · rename_i decls hcd
    split at h
    · rename_i lenv tb inl hrun
      simp only [Bool.and_eq_true] at h
      exact ⟨decls, lenv, tb, hcd, by simp [frontMDOf, hcd, hrun], h.1.1, h.1.2, h.2⟩
    · cases h

/-- The checks at the literal program `5` (kernel). -/
theorem fiveInstB : runInstB allS.view cfgK eFive = true := by decide +kernel

/-- **Every hypothesis of `erases_correct_MR_statement7` holds at the literal program `5`**: the
environments, the term `5` with its translation and typing, its erasure by the pinned `frontM`
(`primN 5`) with erased dependencies, and its evaluation; with `erases_correct_MR_holds`, the
erasure evaluates to an erasure of the value. -/
theorem five_statement7_instance :
    ∃ (p : FrontProg) (decls : List ConstantInfo) (lenv : GlobalDeclarations) (tb : LBTerm),
      p.e = eFive ∧ frontM p = .ok (lenv, tb) ∧
      ProgEnv p.P p.ζ p.E p.B ∧ Metalean.EnvWF p.E ∧
      SubEnv (evalEnvOf p.view p.cfg decls).decls p.P ∧
      KernameInj (evalEnvOf p.view p.cfg decls).decls ∧
      BlockNamesInj (evalEnvOf p.view p.cfg decls).decls ∧
      ArityTypes (evalEnvOf p.view p.cfg decls).decls ∧ LenvClosed lenv ∧
      BoolDecl (evalEnvOf p.view p.cfg decls) ∧
      MachineEnv p.E p.B p.lps (evalEnvOf p.view p.cfg decls) lenv ∧
      EtaTotal (evalEnvOf p.view p.cfg decls) ∧
      TrM p.E p.B p.lps .nil List.nil p.e p.t ∧ (∃ T, p.E[.nil] ⊢ p.t : T) ∧
      ErasesMR p.E p.B p.lps (evalEnvOf p.view p.cfg decls) .nil List.nil p.e tb ∧
      ErasesDepsMR p.E p.B (evalEnvOf p.view p.cfg decls) lenv tb ∧
      SrcEvalMA (evalEnvOf p.view p.cfg decls) (SrcConv p.E p.B p.lps) p.e p.e ∧
      ∃ vb, ErasesMR p.E p.B p.lps (evalEnvOf p.view p.cfg decls) .nil List.nil p.e vb ∧
        LBEvalS RNatS defaultFlags lenv tb vb := by
  obtain ⟨p, hP, hv, hc, he, hpre⟩ := k1PreP_allLit 5
  obtain ⟨decls, lenv, tb, hcd, hrun, hchk⟩ := runLenv_of_B fiveLenvB
  obtain ⟨decls', lenv', tb', hcd2, hrun2, hax, hbi⟩ := runRes_of_B fiveResB
  obtain ⟨decls'', lenv'', tb'', hcd3, hrun3, hnb, hp5, heta⟩ := runInst_of_B fiveInstB
  rw [hcd] at hcd2 hcd3
  cases hcd2
  cases hcd3
  rw [hrun] at hrun2 hrun3
  cases hrun2
  cases hrun3
  have hcd' : collectDepsMachine p.view p.cfg p.e = .ok decls := by
    rw [hv, hc, he]; exact hcd
  obtain ⟨hH, -, hS, hC⟩ := hpre
  obtain ⟨hsub, -, -, -, -, hinj, hbinj, har, hS'⟩ :=
    collectMSpec'_of hH.henv hH.hview hH.hpre hH.he hC hS hcd'
  have hEB := erasesInd_bool_of_B (σ := evalEnvOf p.view p.cfg decls) rfl hbi hS'.boolNP
  have hME : MachineEnv p.E p.B p.lps (evalEnvOf p.view p.cfg decls) lenv :=
    MachineEnv.of hS' (machineLenv_of_check hchk (resDeps_of_B hax hS'.boolDecl hEB))
  have htb := prim5_of_B hp5
  subst htb
  have hE5 : ErasesMR p.E p.B p.lps (evalEnvOf p.view p.cfg decls) .nil List.nil p.e (primN 5) := by
    rw [he]; exact .litSmall (by decide)
  have hD5 : ErasesDepsMR p.E p.B (evalEnvOf p.view p.cfg decls) lenv (primN 5) := .prim
  have hev : SrcEvalMA (evalEnvOf p.view p.cfg decls) (SrcConv p.E p.B p.lps) p.e p.e := by
    rw [he]; exact .lit
  have hcl := lenvClosed_of_noBodies hnb
  have hET := etaTotal_of_B heta
  obtain ⟨vb, hvb, hevb⟩ := EraseProof.MachineMR.Rec.erases_correct_MR_holds hH.henv hH.hwf hsub
    hinj hbinj har hcl hS'.boolDecl hME hET hH.he hH.hty hE5 hD5 hev
  exact ⟨p, decls, lenv, primN 5, he, by rw [NV.frontM_eq, hv, hc, he]; exact hrun, hH.henv,
    hH.hwf, hsub, hinj, hbinj, har, hcl, hS'.boolDecl, hME, hET, hH.he, hH.hty, hE5, hD5, hev,
    vb, hvb, hevb⟩

end EraseProof.Machine.Iface2
