import Pipeline.Spec.Statements
import LcnfProof.Init.FrontS
import LcnfProof.Checked.Checks

/-!
# L2, the LCNF front, as a pass into `LBEvalS RNatS`

The aim of the pass is: for an LCNF program `p` under `LcnfPre p` whose translation
`lcnfCompileM p` succeeds with `q`, `WfLB q` holds, and every number `n` that the LCNF semantics
`evalDecl` computes for the root is computed by `q` in `LBEvalS RNatS defaultFlags`. The
statement proved (`l2_statement_corr`) has two further premises: `RbOK` of the context and the
check `l2Chk` of the output.

* `erase_lcnf_nat`: `erase_lcnf_correct` at a numeric result, with the bound `n < 2 ^ 63` that the
  simulation's value relation carries (`VX.nat`); the readback `natTerm n` is then exact.
* `l2_eval`: the correctness half of L2 into `LBEvalS RNatS`, by the bridge of
  `LcnfProof/Init/Bridge.lean` (`bridge`, with the realizers' correspondence at `Nat`), under `RbOK` of the context (`Bool`
  and `Decidable` declared as in Lean's prelude) and the bridge's side conditions on the output
  (`l2BridgeB`: small integers, no binder `limbs`).

Counterpart: MetaRocq `erases_correct` (`erasure/theories/ErasureCorrectness.v:51`) for the
shape of the statement; CertiRocq's front `correct_erase` composed by `correct_rel_compose`
(`LambdaANF/toplevel_theorems.v:901`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof.Sim LcnfProof.Init Pipeline.Spec AsmNat
open LcnfProof.PassB.N (LBEvalS RNatS)
open LcnfProof.Checked (checkAll ctxOf ctxOf_heads)

namespace LcnfProof.L2

/-! ## A numeric result is below `2 ^ 63` and reads back exactly -/

/-- **`erase_lcnf_correct` at a numeric result**: under the hypotheses of
`erase_lcnf_correct_evalDeclTD`, a run of the typed semantics returning `nat n` has `n < 2 ^ 63`
(the value relation `VX.nat` carries the bound), and the λ□ program evaluates to `natTerm n`.
Counterpart: MetaRocq `erases_correct` (`erasure/theories/ErasureCorrectness.v:51`). -/
theorem erase_lcnf_nat (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat) (n : Nat)
    (hfrag : InFragment comps)
    (Γ : Ctx) (hF : Γ.F = findConst pc.decls)
    (hE : Adequacy.EnvWf pc) (hH : Adequacy.HeadsRec Γ comps)
    (hbool : Adequacy.indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = ((progOfComps Γ.F comps).prim? c).map (·.1))
    (hCs : ∀ c, Γ.C c ↔ Adequacy.CtorMet (findConst pc.decls) comps c)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : Adequacy.CompsOk pc comps) (hNP : Adequacy.NoPure comps)
    (hlast : ∃ pre d0, comps = pre ++ List.cons (List.cons (f, some d0) List.nil) List.nil)
    (hnc : ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci))
    (hinj : ∀ n m, Adequacy.KAll pc comps n → Adequacy.KAll pc comps m →
      toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m, Adequacy.KAll pc comps m → mutualBlockKername iv.all ≠ toKername m)
    (hBR : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Adequacy.CtorMet (findConst pc.decls) comps ``Bool.false ∧
      Adequacy.CtorMet (findConst pc.decls) comps ``Bool.true ∧
      (c ∈ decBuiltins → Adequacy.CtorMet (findConst pc.decls) comps ``Decidable.intro))
    (hProp : ∀ m n iv, Adequacy.CompMet (findConst pc.decls) comps m n →
      findConst pc.decls n = some (.inductInfo iv) →
      Erasure.Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel List.nil iv.type = .ok false)
    (hTyped : evalDeclT Γ.F (progOfComps Γ.F comps) fuel f = .ok (.nat n))
    {lenv : GlobalDeclarations} {main : LBTerm} {ws : Array String}
    (htr : eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws)) :
    n < natBound ∧ LBEvalPD (natRealizer (findConst pc.decls)) defaultFlags lenv main (natTerm n) := by
  have heads : HeadOk Γ := fun c h hc => hH.closed hc
  have hCC : Adequacy.CompsC (findConst pc.decls) Γ comps :=
    fun m d body hm hb c ci hc hmt => (hCs c).mpr ⟨ci, hc, m, d, body, hm, hb, hmt⟩
  have hres : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro) := by
    intro c hc hb
    obtain ⟨h1, h2, h3⟩ := hBR c hc hb
    exact ⟨(hCs _).mpr h1, (hCs _).mpr h2, fun hd => (hCs _).mpr (h3 hd)⟩
  have henv : EnvOk Γ lenv := Adequacy.envOk_of hF hE hbool
    (Adequacy.envCtor_of hE hF hH hD hbool hC hNP hCC (fun m hm n iv hn => hblk n iv hn m hm)
      (fun c hc => (hCs c).mp hc) hProp htr)
  have hglob := Adequacy.globalsEnv_rec_of hE hF hfrag hH hD hAr hbool hdec hC hNP hinj
    (fun n iv hn m hm => hblk n iv hn m (.inl hm)) hCC hres htr
  have hsim := simulation_globals heads henv (Adequacy.natOk_of hF hE hfrag hbool hglob)
    (Adequacy.progOk_of hF hE hfrag) (hglob.globalsOk henv)
  unfold evalDeclT at hTyped
  split at hTyped
  · rename_i d hd
    split at hTyped
    · rename_i body hb
      split at hTyped
      · rename_i hp
        obtain ⟨tb, htb, hmain⟩ := Adequacy.root_of hE hF
          (fun c hc => (hH c _).mpr ⟨hc, .inl rfl⟩) (fun c h hc => hH.closed hc) hbool hC hlast hnc
          hCC htr (natRealizer Γ.F) d body hd hb hp
        have hρ : EnvRel Γ List.nil (fun _ => .box) :=
          ⟨fun x w h => by simp [Env.find?] at h, fun _ => ⟨rfl, fun _ => rfl⟩⟩
        obtain ⟨t, e, hv⟩ := (hsim fuel).1 List.nil _ body tb (.nat n) hρ htb hTyped
        cases hv with
        | nat hn =>
          rw [← hF]
          exact ⟨hn, hmain _ e⟩
      · cases hTyped
    · cases hTyped
  · cases hTyped

/-! ## The correctness half of L2 into `LBEvalS RNatS` -/

/-- The side conditions of the bridge on a λ□ program (those on the context are `RbOK`): the stored bodies have small integers and no binder `limbs` (`envOKB`), and so has the
main term. -/
def l2BridgeB (q : LProg) : Bool := envOKB q.1 && smallLits q.2 && noLimbs q.2

/-- The translation of L2 succeeded: the λ□ program comes from `eraseLcnfPure`. -/
theorem lcnfCompileM_inv {p : LcnfSrc} {q : LProg} (hq : lcnfCompileM p = .ok q) :
    ∃ ws, eraseLcnfPure p.pc {} .base p.comps p.f = .ok (.untyped q.1 (some q.2), ws) := by
  unfold lcnfCompileM at hq
  split at hq
  · rename_i lenv main ws he
    cases hq
    exact ⟨ws, he⟩
  · cases hq
  · cases hq

/-- **The correctness half of L2** (`LcnfN` into `LBoxN`): under `LcnfPre`, with `Bool` and
`Decidable` declared as in Lean's prelude (`RbOK`) and the bridge's side
conditions on the output (`l2BridgeB`), a number computed by the LCNF semantics is computed by the
λ□ program in `LBEvalS RNatS defaultFlags`. Counterpart: MetaRocq `erases_correct`
(`erasure/theories/ErasureCorrectness.v:51`) composed with the bridge of realizers (none in
MetaRocq; CertiRocq's primitive-operation realisation has no counterpart pass). -/
theorem l2_eval {p : LcnfSrc} {q : LProg} (hp : LcnfPre p) (hrb : RbOK (findConst p.pc.decls))
    (hq : lcnfCompileM p = .ok q) (hb : l2BridgeB q = true) {n : Nat} (hv : LcnfN.Eval p n) :
    LBoxN.Eval q n := by
  obtain ⟨hfrag, Γ, hF, hE, hH, hbool, hD, hAr, hCs, hdec, hC, hNP, hlast, hnc, hinj, hblk, hBR,
    hProp, hTy⟩ := hp
  obtain ⟨fuel, hrun⟩ := hv
  obtain ⟨ws, htr⟩ := lcnfCompileM_inv hq
  have hrun' : evalDecl (progOfComps Γ.F p.comps) fuel p.f = .ok (.nat n) := by
    rw [hF]; exact hrun
  obtain ⟨hn, hw⟩ := erase_lcnf_nat p.pc p.comps p.f fuel n hfrag Γ hF hE hH hbool hD hAr hCs hdec
    hC hNP hlast hnc hinj hblk hBR hProp (Typed.evalDeclT_of_typeCheck hTy hrun') htr
  simp only [l2BridgeB, Bool.and_eq_true] at hb
  obtain ⟨⟨he, hs⟩, hl⟩ := hb
  obtain ⟨e, -⟩ := bridge (realCorr_nat (lenv := q.1) hrb) (envOK_of_B he) hw hl
  rw [encT_of_small hs, encT_natTerm_mod, Nat.mod_eq_of_lt (show n < 2 ^ 63 from hn)] at e
  exact e

/-! ## `LcnfPre` decided -/

open LcnfProof.Checked in
/-- **`LcnfPre` from the checks**: the decidable hypotheses `checkAll` of `#erase_lcnf_checked`
(`LcnfProof/Checked/Checks.lean`) and the type checker `Typed.typeCheck` give `LcnfPre`, with the
context `ctxOf`. Counterpart: MetaRocq's `SafeChecker` deciding `wf` and typing (decision
procedure with its soundness lemma); here the checks of the LCNF front. -/
theorem lcnfPre_of_checks {p : LcnfSrc} (hchk : LcnfProof.Checked.checkAll p.pc p.comps p.f = true)
    (hTy : Typed.typeCheck (findConst p.pc.decls) p.comps = true) : LcnfPre p := by
  simp only [checkAll, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfr, hE⟩, hC⟩, hNP⟩, hB⟩, hD⟩, hL⟩, hN⟩, hI⟩, hK⟩, hR⟩, hP⟩ := hchk
  exact ⟨check_frag_sound hfr, ctxOf p.pc p.comps, rfl, check_env_sound hE,
    ctxOf_heads p.pc p.comps, check_bool_sound hB, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl,
    check_dec_sound hD, check_comps_sound hC, check_noPure_sound hNP, check_last_sound hL,
    check_nc_sound hN, check_inj_sound hI, check_blk_sound hK, check_BR_sound hR,
    check_prop_sound hP, hTy⟩

/-! ## The statement of L2 -/

/-- **The check on L2's output**: the checks that decide `WfLB` (`frontCheckS`, `natChecks`,
`wfLB_of_checks`) and the bridge's side conditions (`l2BridgeB`). `WfLB` does not hold of every
output without a check: a partial application of a builtin violates `WfLB.satL`, and a parameter
named `limbs` violates `WfLB.noLimbs`. -/
def l2Chk (q : LProg) : Bool :=
  Middle.LBoxNat.frontCheckS q && LcnfProof.PassB.N.natChecks q.1 q.2 && l2BridgeB q

theorem l2Chk_wfLB {q : LProg} (h : l2Chk q = true) : WfLB q := by
  simp only [l2Chk, Bool.and_eq_true] at h
  exact wfLB_of_checks h.1.1 h.1.2

theorem l2Chk_bridge {q : LProg} (h : l2Chk q = true) : l2BridgeB q = true := by
  simp only [l2Chk, Bool.and_eq_true] at h
  exact h.2

/-- **The statement of L2**: under `LcnfPre`, `RbOK` of the context (`Bool` and `Decidable`
declared as in Lean's prelude) and the check `l2Chk` of the output, the output
satisfies `WfLB` and computes the numbers that the LCNF semantics computes. Counterpart: MetaRocq `erases_correct`
(`erasure/theories/ErasureCorrectness.v:51`); CertiRocq's `correct_erase` with its `Post`. -/
def L2_statement_corr : Prop :=
  ∀ (p : LcnfSrc) (q : LProg), LcnfPre p → RbOK (findConst p.pc.decls) →
    lcnfCompileM p = .ok q → l2Chk q = true →
    WfLB q ∧ ∀ n, LcnfN.Eval p n → LBoxN.Eval q n

/-- **The statement of L2, proved.** -/
theorem l2_statement_corr : L2_statement_corr :=
  fun _ _ hp hrb hq hc => ⟨l2Chk_wfLB hc, fun _ hv => l2_eval hp hrb hq (l2Chk_bridge hc) hv⟩

/-! ## L2 as a pass with invariants -/

/-- The precondition of the pass L2: `LcnfPre`, `RbOK` of the context, and the check `l2Chk` of
the output of a successful translation. -/
def L2Pre (p : LcnfSrc) : Prop :=
  LcnfPre p ∧ RbOK (findConst p.pc.decls) ∧ ∀ q, lcnfCompileM p = .ok q → l2Chk q = true

/-- **L2 as a pass with invariants** (`PassI`, no Boolean check): from the LCNF semantics into
`LBEvalS RNatS defaultFlags`, `pre := L2Pre`, `post := WfLB`, the identity on numbers.
Counterpart: CertiRocq `correct_rel` (`LambdaANF/toplevel_theorems.v:884`) of the front;
MetaRocq `Transform.t` of the erasure. -/
def l2Pass : Pipeline.PassI LcnfN LBoxN where
  Err := EraseError
  compile := lcnfCompileM
  pre := L2Pre
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq => l2Chk_wfLB (hp.2.2 _ hq)
  correct := fun {_ _ n} hp hq hv =>
    ⟨n, l2_eval hp.1 hp.2.1 hq (l2Chk_bridge (hp.2.2 _ hq)) hv, rfl⟩

end LcnfProof.L2
