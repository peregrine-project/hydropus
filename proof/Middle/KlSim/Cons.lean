import Middle.AllProg.UniReal
import Middle.Feat.Bool.Route
import Middle.Feat.Nat.Route
import LcnfProof.Init.FrontD
import LcnfProof.KlSim.Cons

open Metalean.OldSet

/-!
# One kernel↔LCNF code relation, `ECode`

The LCNF route is stated over the relation `ECode` on λ□ (decided by `klSimB` and its
variants) and the kernel front's erasure; KEQ's `VCode` over kernel terms is not a premise.

* `klSimE`: the disjunction of the checks `klSimBA`, `klSimBAB`, `klSimBAT`, `klSimBF`;
  `klSimE_sound`.
* `EnvAgreeE p q`: the LCNF program `p` and the kernel front's program `q` read the same
  evaluation environment and conversion, and `q`'s main term is `p`'s root constant.
* `rootVRel_of_ecode`: the conclusion of `vdecl_sim` (`vcode_sim` at the root) for a source value
  of `Nat`, from `klSimE`, the kernel front's hypotheses and `EnvAgreeE`.
* `LcnfHypE`: `LcnfHyp` with `hcode` (a `VCode` at the root) replaced by those premises;
  `lcnfFrontNDE`, the LCNF front on the values of `Nat` with `LcnfHypE`
  (`lcnfFrontND` with `vdecl_sim` replaced by `rootVRel_of_ecode`).
* `routeAllLE`, `allCheckLE`: the route of `allprog.LS` with `klSimE`;
  `lean_veir_lcnf_allprog_E` (AllProg form) and `lean_veir_lcnf_E` (`lean_veir_lcnf`'s form: the
  LCNF program's source evaluation, under `EnvAgreeE`).
* The `ECode` routes `rAllLS`, `rAllLSB`, `rAllLST` as corollaries of `lean_veir_lcnf_allprog_E`.

Counterparts: CertiRocq composes per-pass correctness theorems (`anf_correct_top`,
`LambdaBoxLocal_to_LambdaANF` correctness, between λ□ and λANF with the relation `anf_cvt_rel`);
CompCert composes per-pass forward simulations with `match_states` (`Smallstep.v`,
`compose_forward_simulations`). Here the two fronts share no intermediate language: the kernel
front's erasure (`erase_correct`, MetaRocq's `erases_correct`) is composed with the simulation
`ecode_sim` from λ□ to LCNF, through the root's number.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof LcnfProof.Keq LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open LcnfProof.AllProg (rootNat? lcnf_front_typedS)
open Middle.AllProg Middle.LcnfSim
open Middle.FrontProg.Closed
open NaturalModel.AdeqUni.Eval (IsNatVal natDeclB natDeclB_sound)

namespace Middle.KlSim

/-! ## The check -/

/-- **The one check of the relation `ECode`**: `klSimBA`, `klSimBAB` (the rules),
`klSimBAT` (the `Nat` builtins from the card) or `klSimBF` (function values). -/
def klSimE (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  klSimBA lenvE tb p || Middle.Feat.Bool.klSimBAB lenvE tb p ||
    Middle.Feat.Nat.klSimBAT lenvE tb p || LcnfProof.KlSim.klSimBF natIndP' lenvE tb p

/-- KEQ's `VRel` between a kernel value of `Nat` and the LCNF number. -/
theorem vrel_nat {σ : EvalEnv} {v : Lean.Expr} {n : Nat} (hv : IsNatVal v n) :
    VRel σ v (.nat n) := by
  induction hv with
  | lit => exact .lit _
  | zero => exact .zero
  | succ _ ih => exact .succ ih

/-- A kernel value read by `natOfE?` is a value of `Nat` (`IsNatVal`). -/
theorem isNatVal_of_natOfE : ∀ {v : Lean.Expr} {n : Nat}, natOfE? v = some n → IsNatVal v n
  | .lit (.natVal m), n, h => by
    simp only [natOfE?, Option.some.injEq] at h
    subst h
    exact .lit
  | .const c us, n, h => by
    simp only [natOfE?] at h
    split at h
    · rename_i hc
      subst hc
      simp only [Option.some.injEq] at h
      subst h
      exact .zero
    · cases h
  | .app (.const c us) e, n, h => by
    simp only [natOfE?] at h
    split at h
    · rename_i hc
      subst hc
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .succ (isNatVal_of_natOfE hm)
    · cases h
  | .lit (.strVal _), _, h => by simp [natOfE?] at h
  | .bvar _, _, h => by simp [natOfE?] at h
  | .fvar _, _, h => by simp [natOfE?] at h
  | .mvar _, _, h => by simp [natOfE?] at h
  | .sort _, _, h => by simp [natOfE?] at h
  | .app (.bvar _) _, _, h => by simp [natOfE?] at h
  | .app (.fvar _) _, _, h => by simp [natOfE?] at h
  | .app (.mvar _) _, _, h => by simp [natOfE?] at h
  | .app (.sort _) _, _, h => by simp [natOfE?] at h
  | .app (.app _ _) _, _, h => by simp [natOfE?] at h
  | .app (.lam ..) _, _, h => by simp [natOfE?] at h
  | .app (.forallE ..) _, _, h => by simp [natOfE?] at h
  | .app (.letE ..) _, _, h => by simp [natOfE?] at h
  | .app (.lit _) _, _, h => by simp [natOfE?] at h
  | .app (.mdata ..) _, _, h => by simp [natOfE?] at h
  | .app (.proj ..) _, _, h => by simp [natOfE?] at h
  | .lam .., _, h => by simp [natOfE?] at h
  | .forallE .., _, h => by simp [natOfE?] at h
  | .letE .., _, h => by simp [natOfE?] at h
  | .mdata .., _, h => by simp [natOfE?] at h
  | .proj .., _, h => by simp [natOfE?] at h

/-! ## The two fronts' environments -/

/-- **The LCNF program `p` and the kernel front's program `q` agree**: the same evaluation
environment and conversion of `SrcEval`, and `q`'s main term is the root constant of `p`. -/
def EnvAgreeE (p : Front.Lcnf.LcnfProg) (q : Pipeline.FrontProg) : Prop :=
  p.σ = q.σ ∧ p.C = SrcConv q.E q.B q.lps ∧ q.e = .const p.f List.nil

/-- The kernel front's premises of `rootVRel_of_ecode` for the LCNF program `p`: a program `a` of
the front's model (`AdeqHyp`) on the fragment `FragE`, its erasure `(lenvE, tb)`, the check
`klSimE` and `EnvAgreeE`. -/
def KernelPairE (p : Front.Lcnf.LcnfProg) : Prop :=
  ∃ (a : AdeqProg) (lenvE : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
    AdeqHyp a ∧ FragE a ∧ eraseEntry a.view a.cfg a.e = pure (.untyped lenvE (some tb), inl) ∧
    klSimE lenvE tb p = true ∧ EnvAgreeE p a.front

/-! ## The LCNF front with `ECode` -/

/-- **The hypotheses of the LCNF front with `ECode`**: `LcnfHyp` with `hcode` (a `VCode` at the
root) replaced by the kernel front's premises `KernelPairE` (and without `hN`, which only
`vcode_sim` reads). -/
structure LcnfHypE (p : Front.Lcnf.LcnfProg) : Prop where
  /-- The kernel semantics reads the declarations of the context. -/
  hdecls : ∀ c, findDecl p.σ.decls c = findConst p.pc.decls c
  /-- The constructors of `σ` are well formed. -/
  hwf : CtorsWF p.σ
  /-- The kernel front's program of the root, with `klSimE` and `EnvAgreeE`. -/
  hker : KernelPairE p

/-- Lean declarations with their LCNF code under `LcnfHypE`, evaluated by `SrcEval`, with values
of `Nat`. -/
def LeanLcnfNE : Lang where
  Prog := { p : Front.Lcnf.LcnfProg // LcnfHypE p }
  Val := Lean.Expr
  Eval p v := SrcEval p.1.σ p.1.C (.const p.1.f List.nil) v ∧ ∃ n, IsNatVal v n

open Erasure.FromLCNF EraseProof.Nest LcnfProof.Sim LcnfProof.Checked LcnfProof.Total
  LcnfProof.LBEnv in
/-! ## The route -/

/-- **The route of `allprog.LS` with the check `chk`, as one computation** (`lbl` names the
check in the error): `routeAllLS`, `routeAllLSB`, `routeAllLST` and `routeAllLE` are its
instances. -/
def routeAllLX (chk : GlobalDeclarations → LBTerm → Front.Lcnf.LcnfProg → Bool) (lbl : String)
    (x : AllInL) : Except String (AllOutL x) :=
  if fragSB x.s = false then .error "frag(fragKB)" else
  match adeqGen x.k x.tk x.s with
  | .error e => .error s!"AdeqHyp(adeqGen): {e}"
  | .ok a =>
  match Pipeline.frontCompile a.1.front with
  | .error _ => .error "hrun(frontCompile)"
  | .ok (lenvE, tb) =>
  if lcnfCheck x.p.toProg = false then .error "hk(lcnfCheck)" else
  match lcnfCompile x.p.toProg with
  | .error _ => .error "hf(lcnfCompile)"
  | .ok (F, lenv, main) =>
  if bridgeChk (F, lenv, main) = false then .error "hb(bridgeChk)" else
  match M4.m4Prog x.kM (lenv, main) with
  | none => .error "hm(m4Prog)"
  | some pq' =>
  if LBoxNat.frontCheckS (lenv, main) = false then .error "hc(frontCheckS)" else
  if LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = false then .error "hkN(natChecks)" else
  match LcnfProof.PassB.N.passBOut pq'.1 pq'.2 with
  | .error _ => .error "hout(passBOut)"
  | .ok out =>
  match emitCompileN (M4.m4Ds out.decls) with
  | .error _ => .error "hq(emitCompileN)"
  | .ok q =>
  if emitCheckN x.l (M4.m4Ds out.decls) = false then .error "he(emitCheckN)" else
  if chk lenvE tb x.p.toProg = false then .error lbl else
  .ok ⟨a, lenvE, tb, F, lenv, main, pq', out, q⟩

theorem routeAllLX_facts {chk : GlobalDeclarations → LBTerm → Front.Lcnf.LcnfProg → Bool}
    {lbl : String} {x : AllInL} {o : AllOutL x} (h : routeAllLX chk lbl x = .ok o) :
    fragSB x.s = true ∧ adeqGen x.k x.tk x.s = .ok o.a ∧
      Pipeline.frontCompile o.a.1.front = .ok (o.lenvE, o.tb) ∧
      lcnfCheck x.p.toProg = true ∧ lcnfCompile x.p.toProg = .ok (o.F, o.lenv, o.main) ∧
      bridgeChk (o.F, o.lenv, o.main) = true ∧ M4.m4Prog x.kM (o.lenv, o.main) = some o.pq' ∧
      LBoxNat.frontCheckS (o.lenv, o.main) = true ∧
      LcnfProof.PassB.N.natChecks o.pq'.1 o.pq'.2 = true ∧
      LcnfProof.PassB.N.passBOut o.pq'.1 o.pq'.2 = .ok o.out ∧
      emitCompileN (M4.m4Ds o.out.decls) = .ok o.q ∧ emitCheckN x.l (M4.m4Ds o.out.decls) = true ∧
      chk o.lenvE o.tb x.p.toProg = true := by
  unfold routeAllLX at h
  split at h
  · cases h
  rename_i hfr
  split at h
  · cases h
  rename_i a ha
  split at h
  · cases h
  rename_i lenvE tb hc0
  split at h
  · cases h
  rename_i hk
  split at h
  · cases h
  rename_i F lenv main hf
  split at h
  · cases h
  rename_i hb
  split at h
  · cases h
  rename_i pq' hm
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i hkN
  split at h
  · cases h
  rename_i out hout
  split at h
  · cases h
  rename_i q hq
  split at h
  · cases h
  rename_i he
  split at h
  · cases h
  rename_i hR
  cases h
  simp only [Bool.not_eq_false] at hfr hk hb hc hkN he hR
  exact ⟨hfr, ha, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he, hR⟩

/-- The route depends on its check only through its success on the route's data. -/
theorem routeAllLX_mono {chk chk' : GlobalDeclarations → LBTerm → Front.Lcnf.LcnfProg → Bool}
    {lbl lbl' : String} (hchk : ∀ l t p, chk l t p = true → chk' l t p = true) {x : AllInL}
    {o : AllOutL x} (h : routeAllLX chk lbl x = .ok o) : routeAllLX chk' lbl' x = .ok o := by
  obtain ⟨hfr, ha, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he, hR⟩ := routeAllLX_facts h
  unfold routeAllLX
  simp only [hfr, ha, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he, hchk _ _ _ hR]
  rfl

/-- **The LCNF route with `klSimE`, as one computation**: `routeAllLS` with `klSimE` in place of
`klSimBA`. -/
def routeAllLE (x : AllInL) : Except String (AllOutL x) := routeAllLX klSimE "hR(klSimE)" x

theorem routeAllLS_eq (x : AllInL) : routeAllLS x = routeAllLX klSimBA "hR(klSimB)" x := by
  unfold routeAllLS routeAllLX
  rfl

theorem routeAllLSB_eq (x : AllInL) :
    Middle.Feat.Bool.routeAllLSB x = routeAllLX Middle.Feat.Bool.klSimBAB "hR(klSimBAB)" x := by
  unfold Middle.Feat.Bool.routeAllLSB routeAllLX
  rfl

theorem routeAllLE_facts {x : AllInL} {o : AllOutL x} (h : routeAllLE x = .ok o) :
    FragK o.a.1 ∧ Pipeline.frontCompile o.a.1.front = .ok (o.lenvE, o.tb) ∧
      lcnfCheck x.p.toProg = true ∧ lcnfCompile x.p.toProg = .ok (o.F, o.lenv, o.main) ∧
      bridgeChk (o.F, o.lenv, o.main) = true ∧ M4.m4Prog x.kM (o.lenv, o.main) = some o.pq' ∧
      LBoxNat.frontCheckS (o.lenv, o.main) = true ∧
      LcnfProof.PassB.N.natChecks o.pq'.1 o.pq'.2 = true ∧
      LcnfProof.PassB.N.passBOut o.pq'.1 o.pq'.2 = .ok o.out ∧
      emitCompileN (M4.m4Ds o.out.decls) = .ok o.q ∧ emitCheckN x.l (M4.m4Ds o.out.decls) = true ∧
      klSimE o.lenvE o.tb x.p.toProg = true := by
  obtain ⟨hfr, -, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he, hR⟩ := routeAllLX_facts h
  obtain ⟨hP, hv, hcf, hee, -⟩ := o.a.2
  exact ⟨(fragKB_eq_fragSB hP hv hcf hee).trans hfr, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he,
    hR⟩

/-- The check of the route (cell `allprog.LE`). -/
def allCheckLE (x : AllInL) : Bool := (routeAllLE x).isOk

/-! ## Witnesses: `EnvAgreeE` and `LcnfHypE` are satisfiable -/

/-- **`EnvAgreeE` is satisfiable** for every output of the route whose kernel main term is the
LCNF root constant and whose program is the LCNF context's declarations: the LCNF source with the
same context, components, root and clocks, with the kernel front's evaluation environment and
conversion. -/
theorem envAgreeE_witness {x : AllInL} (o : AllOutL x) (hP : x.p.pc.decls = x.s.P)
    (he : x.s.e = .const x.p.f List.nil) :
    ∃ p' : LcnfSrc, p'.pc = x.p.pc ∧ p'.comps = x.p.comps ∧ p'.f = x.p.f ∧ p'.fuel = x.p.fuel ∧
      p'.chkFuel = x.p.chkFuel ∧ EnvAgreeE p'.toProg o.a.1.front := by
  obtain ⟨hP', hv, hcf, hee, -⟩ := o.a.2
  refine ⟨⟨axiomatized x.s.view x.s.cfg, preDef? x.s.view x.s.cfg, SrcConv o.a.1.E o.a.1.B List.nil,
    x.p.pc, x.p.comps, x.p.f, x.p.fuel, x.p.chkFuel⟩, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · show (⟨x.p.pc.decls, axiomatized x.s.view x.s.cfg, preDef? x.s.view x.s.cfg⟩ : EvalEnv) =
      evalEnvOf o.a.1.view o.a.1.cfg o.a.1.P
    rw [hP', hv, hcf, hP]
    rfl
  · show o.a.1.e = _
    rw [hee]
    exact he

/-- **`LcnfHypE` from the route**: the route's success, `natDeclB`, the decided well-formedness of
the constructors (`ctorsWFB`, as in `baseB`) and `EnvAgreeE` give `LcnfHypE`. -/
theorem lcnfHypE_of_route {x : AllInL} {o : AllOutL x} (h : routeAllLE x = .ok o)
    (hN : natDeclB x.s.P = true) (hw : ctorsWFB x.p.pc.decls = true)
    (hA : EnvAgreeE x.p.toProg o.a.1.front) : LcnfHypE x.p.toProg := by
  obtain ⟨-, hc0, -, -, -, -, -, -, -, -, -, hR⟩ := routeAllLE_facts h
  obtain ⟨hP, -, -, -, H⟩ := o.a.2
  obtain ⟨-, inl, -, hrun⟩ := Pipeline.eraseEntry_of_frontCompile hc0
  have hFE : FragE o.a.1 := ⟨Pipeline.frontCheck_of_frontCompile hc0, by rw [hP]; exact hN⟩
  exact { hdecls := fun _ => rfl
          hwf := Front.Lcnf.ctorsWF_of (σ := x.p.toProg.σ) hw
          hker := ⟨o.a.1, o.lenvE, o.tb, inl, H, hFE, hrun, hR, hA⟩ }

/-- **The open step of `vcode_sim_open_of_ecode` holds at the root** (its witness): the kernel
front's main term, a constant, and the erased main term without free variables satisfy
`EraseOpenNat` for every relation of the substitutions, by `erasedAdequacyE_fragE` (the kernel
front's `erase_correct` with `erases_natVal`). -/
theorem eraseOpenNat_root {a : AdeqProg} {lenvE : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername} (H : AdeqHyp a) (hF : FragE a)
    (hrun : eraseEntry a.view a.cfg a.e = pure (.untyped lenvE (some tb), inl)) {f : Name}
    (he : a.e = .const f List.nil) (hnf : LcnfProof.KlSim.noFV tb = true)
    (rel : Lean.Expr → LBTerm → Prop) :
    LcnfProof.KlSim.EraseOpenNat (evalEnvOf a.view a.cfg a.P) (SrcConv a.E a.B List.nil) lenvE
      natIndP' rel a.e tb := by
  intro θ θ' v n _ hev hn
  have hev' : SrcEval (evalEnvOf a.view a.cfg a.P) (SrcConv a.E a.B List.nil) a.e v := by
    rw [he] at hev ⊢
    exact hev
  rw [LcnfProof.KlSim.fsub_noFV (LcnfProof.KlSim.noFV_sound hnf) θ']
  exact (erasedAdequacyE_fragE.{0} a hF H.henv H.hwf H.hview (H.hpre.toB H.henv) H.he H.hB H.hty lenvE tb inl
    hrun v n hev' (isNatVal_of_natOfE hn)).1

/-! ## The `ECode` routes as corollaries -/

/-- `allprog.LS`'s route succeeds with the same output as `routeAllLE`. -/
theorem routeAllLE_of_routeAllLS {x : AllInL} {o : AllOutL x} (h : routeAllLS x = .ok o) :
    routeAllLE x = .ok o := by
  rw [routeAllLS_eq] at h
  exact routeAllLX_mono (fun _ _ _ hh => by unfold klSimE; simp [hh]) h

/-- `allprog.LSB`'s route succeeds with the same output as `routeAllLE`. -/
theorem routeAllLE_of_routeAllLSB {x : AllInL} {o : AllOutL x}
    (h : Middle.Feat.Bool.routeAllLSB x = .ok o) : routeAllLE x = .ok o := by
  rw [routeAllLSB_eq] at h
  exact routeAllLX_mono (fun _ _ _ hh => by unfold klSimE; simp [hh]) h

/-- `allprog.LST`'s route succeeds with the same output as `routeAllLE`. -/
theorem routeAllLE_of_routeAllLST {x : AllInL} {o : AllOutL x}
    (h : Middle.Feat.Nat.routeAllLST x = .ok o) : routeAllLE x = .ok o := by
  rw [Middle.Feat.Nat.routeAllLST_eq] at h
  exact routeAllLE_of_routeAllLS h

/-- The check `allCheckLE` holds where the route succeeds with output `o`, and its route returns
`o`. -/
theorem allCheckLE_of_route {x : AllInL} {o : AllOutL x} (h : routeAllLE x = .ok o) :
    allCheckLE x = true := by
  unfold allCheckLE
  rw [h]
  rfl

/-- The output of a route that succeeds. -/
theorem ok_of_isOk {ε α : Type} {e : Except ε α} (h : e.isOk = true) : ∃ a, e = .ok a := by
  revert h
  cases e <;> simp [Except.isOk, Except.toBool]

end Middle.KlSim
