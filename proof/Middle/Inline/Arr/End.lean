import Middle.Inline.Arr.Front
import Middle.Inline.Arr.Text
import Middle.M4.KnownSim
import Middle.M4.UncurrySim
import Middle.M4.DeadSim
import Middle.M4.GlobSim
import LcnfProof.Main
import LcnfProof.Init.Bridge

/-!
# From Lean's LCNF code with arrays to the text

**`arr_end_correct`**: if the front accepts the components `comps` (the program with the functions of `Impl.lean` in place of Lean's), the checks
`lcnfChecks` hold, the semantics with tests of types of LCNF gives the number `m`, and `textArr` writes a text, then this is the text of a module that is correct for
`m`. In this semantics an array is the constructor `Array.mk` with a list, as in Lean's logic.

The step from the kernel term to the run of LCNF is that of `compile_correct_compiler` (the check `klSimE`). Its modules, and `LcnfProof.Init.FrontS` and
`Middle.M4.Passes`, need modules of pure-veir that are not compiled here. `bridgeB` is `bridgeChk` of the first,
`purePasses_eval` is `pureM4_rel` of the second.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open LcnfProof LcnfProof.Sim LcnfProof.Checked LcnfProof.Init
open LcnfProof.PassB.N (LBEvalS RNatS)
open NaturalModel.LBEvalFuel (bodiesClosedB)

namespace Middle.Inline.Arr

/-! ## The λpure passes -/

/-- **The λpure passes keep a number.** -/
theorem purePasses_eval {ds : Array (Decl .impure)} {n : Nat}
    (h : ∃ k, Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) k LcnfProof.PassB.mainName = .ok (.num n)) :
    ∃ k, Impure.evalDecl (LcnfProof.PassB.N.progOfDecls (purePasses ds)) k LcnfProof.PassB.mainName = .ok (.num n) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨w₁, e₁, r₁⟩ := Middle.M4.Known.knownDs_evalDecl Middle.M4.natPrimsB_num (pr := LcnfProof.PassB.N.natPrimsB) h
  cases r₁
  obtain ⟨w₂, e₂, r₂⟩ := Middle.M4.Uncurry.uncurryDs_evalDecl Middle.M4.Uncurry.natPrimsB_uprims (pr := LcnfProof.PassB.N.natPrimsB) (spec := false) e₁
  cases r₂
  obtain ⟨w₃, e₃, r₃⟩ := Middle.M4.Uncurry.uncurryDs_evalDecl Middle.M4.Uncurry.natPrimsB_uprims (pr := LcnfProof.PassB.N.natPrimsB) (spec := true) e₂
  cases r₃
  obtain ⟨w₄, e₄, r₄⟩ := Middle.M4.Dead.deadDs_evalDecl Middle.M4.natPrimsB_num (pr := LcnfProof.PassB.N.natPrimsB) e₃
  cases r₄
  obtain ⟨m, w₅, e₅, r₅⟩ := Middle.M4.Glob.globDs_evalDecl Middle.M4.natPrimsB_num (pr := LcnfProof.PassB.N.natPrimsB) e₄
  have : w₅ = .num n := by
    unfold Middle.M4.Glob.GRel at r₅
    split at r₅
    · cases r₅; rfl
    · exact r₅
  subst this
  exact Copy.cpDs_num Middle.M4.natPrimsB_num _ ⟨m, e₅⟩

/-! ## The computed premises -/

/-- `Bool` and `Decidable` have the constructors that the binary reading of λ□ uses (`RbOK`), decided. -/
def rbB (F : Name → Option ConstantInfo) : Bool :=
  decide (ctorTab F ``Bool.false = some (boolInd, 0, 0, 0)) && decide (ctorTab F ``Bool.true = some (boolInd, 1, 0, 0)) &&
    match ctorTab F ``Decidable.intro with
    | some (ind, 0, _, _) => decide (ind = decInd)
    | _ => false

theorem rbB_ok {F : Name → Option ConstantInfo} (h : rbB F = true) : RbOK F := by
  simp only [rbB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · rename_i ind np nf hd
    simp only [decide_eq_true_eq] at h3
    subst h3
    exact ⟨np, nf, hd⟩
  · cases h3

/-- The bodies of the environment have small integers and no binder `limbs` (`EnvOK`), decided. -/
def envB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun p => match p.2 with
    | .constantDecl ⟨some b⟩ => smallLits b && noLimbs b
    | _ => true

theorem envB_ok {lenv : GlobalDeclarations} (h : envB lenv = true) : EnvOK lenv := by
  intro c d b hl hb
  have hm : ∃ c', (c', GlobalDecl.constantDecl d) ∈ lenv := by
    unfold lookupConst at hl
    split at hl
    · rename_i cb hf
      cases hl
      exact ⟨_, List.mem_of_find?_eq_some hf⟩
    · cases hl
  obtain ⟨c', hm⟩ := hm
  have := List.all_eq_true.mp h _ hm
  obtain ⟨cb⟩ := d
  simp only at hb
  subst hb
  simpa only [Bool.and_eq_true] using this

def bridgeB (F : Name → Option ConstantInfo) (lenv : GlobalDeclarations) (main : LBTerm) : Bool :=
  rbB F && envB lenv && smallLits main && noLimbs main

/-- **The computed premises on the program of LCNF**: the hypotheses of the theorem of erasure, and the form of the λ□ program (its binary reading, and
closed terms). -/
def lcnfChecks (pc : PureCtx) (comps : List FromLCNF.Component) (f : Name) : Bool :=
  checkAll pc comps f true &&
    match FromLCNF.eraseLcnfPure pc cfgP .base comps f with
    | .ok (.untyped lenv (some main), _) => bridgeB (findConst pc.decls) lenv main && (closedn 0 main && bodiesClosedB lenv)
    | _ => false

/-- **The removal of the parameters of constructors keeps a number.** -/
theorem dpProgK_num {p q : GlobalDeclarations × LBTerm} {n : Nat} (hc : closedn 0 p.2 = true) (hb : bodiesClosedB p.1 = true)
    (hq : Middle.LBoxNat.dpProgK Middle.LBoxNat.natKeep p = some q) (h : LBEvalS RNatS defaultFlags p.1 p.2 (enc n)) :
    LBEvalS RNatS defaultFlags q.1 q.2 (enc n) := by
  obtain ⟨w, e, r, -⟩ := Middle.LBoxNat.dpK_evalS (NaturalModel.LBEvalFuel.bodiesClosed_of_B hb) Middle.LBoxNat.rNatS_closed
    (Middle.LBoxNat.dpProgK_env hq) (Middle.LBoxNat.dpProgK_axSame hq) Middle.LBoxNat.rNatS_okKeep h hc (Middle.LBoxNat.dpProgK_rel hq)
  rw [Middle.LBoxNat.DPK.decS_eq r (LcnfProof.PassB.N.decS_enc n)] at e
  exact e

/-- **From λ□ to λpure keeps a number.** The premise `h` is `LBoxN.Eval q n`, the conclusion of the theorem of the kernel front
(`Middle.Typed.frontEval_at`). -/
theorem arrOfBox_eval {q : GlobalDeclarations × LBTerm} {p : ArrProg} {n : Nat} (ho : arrOfBox q = .ok p) (hc : closedn 0 q.2 = true)
    (hb : bodiesClosedB q.1 = true) (h : LBEvalS RNatS defaultFlags q.1 q.2 (enc n)) :
    ∃ k, Impure.evalDecl (LcnfProof.PassB.N.progOfDecls p.ds) k rootA = .ok (.num n) := by
  unfold arrOfBox at ho
  split at ho
  · cases ho
  · rename_i q' hq
    split at ho
    · rename_i hk
      split at ho
      · cases ho
      · rename_i out hout
        cases ho
        exact Words.wordDs_num _ (purePasses_eval (LcnfProof.PassB.N.lbox_to_pure_nat_num (dpProgK_num hc hb hq h) hk hout).2)
    · cases ho

/-- **From λ□ with array functions to the text.** This is the part of the route that both fronts can share; `n` is the number that the
λ□ program returns. -/
theorem arr_box_correct {q : GlobalDeclarations × LBTerm} {p : ArrProg} {a : ArrI} {txt : String} {n : Nat} (ho : arrOfBox q = .ok p)
    (hc : (closedn 0 q.2 && bodiesClosedB q.1) = true) (h : LBEvalS RNatS defaultFlags q.1 q.2 (enc n)) (ht : textArr a p.ds = .ok txt) :
    ∃ b b', Middle.RouteRR.RcM.buildModule (a.mod p.ds) = some b ∧ Middle.RouteRR.RcM.buildModule (a.part p.ds) = some b' ∧
      txt = (a.part p.ds).print ∧ CorrectArr a p.ds b b' n :=
  have hc := Bool.and_eq_true_iff.1 hc
  textArr_correct (arrOfBox_eval ho hc.1 hc.2 h) ht

/-! ## The theorem -/

/-- The run of LCNF, down to λ□ with binary numbers. -/
theorem lcnf_lbox {pc : PureCtx} {comps : List FromLCNF.Component} {f : Name} {lenv : GlobalDeclarations} {main : LBTerm} {ws : _} {fuel m : Nat}
    (hk : lcnfChecks pc comps f = true) (hf : FromLCNF.eraseLcnfPure pc cfgP .base comps f = .ok (.untyped lenv (some main), ws))
    (hr : evalDeclT (findConst pc.decls) (progOfComps (findConst pc.decls) comps) fuel f = .ok (.nat m)) :
    LBEvalS RNatS defaultFlags lenv main (enc m) ∧ closedn 0 main = true ∧ bodiesClosedB lenv = true := by
  simp only [lcnfChecks, hf, Bool.and_eq_true, bridgeB] at hk
  obtain ⟨hchk, ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hcl⟩ := hk
  refine ⟨?_, hcl⟩
  simp only [checkAll, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfr', hE⟩, hC⟩, hNP⟩, hB⟩, hD⟩, hL⟩, hN'⟩, hI⟩, hK⟩, hR⟩, hP⟩ := hchk
  obtain ⟨lenv', main', ws', htr', hlb⟩ := erase_lcnf_correct_evalDeclTD pc comps f fuel
    (.nat m) (check_frag_sound hfr') (.nat m) (ctxOf pc comps) rfl (check_env_sound hE)
    (ctxOf_heads pc comps) (check_bool_sound hB) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Iff.rfl) (check_dec_sound hD) (check_comps_sound hC) (check_noPure_sound hNP)
    (check_last_sound hL) (check_nc_sound hN') (check_inj_sound hI) (check_blk_sound hK)
    (check_BR_sound hR) (check_prop_sound hP) hr ⟨lenv, main, ws, hf⟩
  rw [hf] at htr'
  cases htr'
  obtain ⟨e, -⟩ := bridge (realCorr_nat (lenv := lenv) (rbB_ok hb1)) (envB_ok hb2) hlb hb4
  rw [encT_of_small hb3] at e
  have en : encT (natTerm m) = enc m := encT_natTerm m
  exact en ▸ e

/-- **The front keeps the number**: a run of LCNF that returns `m` is a run of the λpure program that returns `m`. -/
theorem arrFront_eval {env : Environment} {comps : List FromLCNF.Component} {f : Name} {p : ArrProg} {fuel m : Nat} (h : arrFrontOf env comps f = .ok p)
    (hk : lcnfChecks (arrCtx env comps) comps f = true)
    (hr : evalDeclT (findConst (arrCtx env comps).decls) (progOfComps (findConst (arrCtx env comps).decls) comps) fuel f = .ok (.nat m)) :
    ∃ k, Impure.evalDecl (LcnfProof.PassB.N.progOfDecls p.ds) k rootA = .ok (.num m) := by
  unfold arrFrontOf at h
  dsimp only at h
  split at h
  · split at h
    · rename_i lenv main ws he
      obtain ⟨e, h1, h2⟩ := lcnf_lbox hk he hr
      exact arrOfBox_eval h h1 h2 e
    · cases h
    · cases h
  · cases h

/-- **From Lean's LCNF code with arrays to the text**, for a run in the semantics with the tests of types at run time (`evalDeclT`). -/
theorem arr_end_correct {env : Environment} {comps : List FromLCNF.Component} {f : Name} {p : ArrProg} {a : ArrI} {txt : String} {fuel m : Nat}
    (h : arrFrontOf env comps f = .ok p) (hk : lcnfChecks (arrCtx env comps) comps f = true)
    (hr : evalDeclT (findConst (arrCtx env comps).decls) (progOfComps (findConst (arrCtx env comps).decls) comps) fuel f = .ok (.nat m))
    (ht : textArr a p.ds = .ok txt) :
    ∃ b b', Middle.RouteRR.RcM.buildModule (a.mod p.ds) = some b ∧ Middle.RouteRR.RcM.buildModule (a.part p.ds) = some b' ∧
      txt = (a.part p.ds).print ∧ CorrectArr a p.ds b b' m :=
  textArr_correct (arrFront_eval h hk hr) ht

/-- **The same for a program that passes the type check**, for a run in the semantics of LCNF. Of the test programs
the type check refuses those with `Array.map` (`mapT`, `map2T`) and the loop that returns from its body (`breakT`); `arr_end_correct` holds for them. -/
theorem arr_end_correct_typed {env : Environment} {comps : List FromLCNF.Component} {f : Name} {p : ArrProg} {a : ArrI} {txt : String} {fuel m : Nat}
    (h : arrFrontOf env comps f = .ok p) (hk : lcnfChecks (arrCtx env comps) comps f = true)
    (hT : Typed.typeCheck (findConst (arrCtx env comps).decls) comps = true)
    (hr : evalDecl (progOfComps (findConst (arrCtx env comps).decls) comps) fuel f = .ok (.nat m)) (ht : textArr a p.ds = .ok txt) :
    ∃ b b', Middle.RouteRR.RcM.buildModule (a.mod p.ds) = some b ∧ Middle.RouteRR.RcM.buildModule (a.part p.ds) = some b' ∧
      txt = (a.part p.ds).print ∧ CorrectArr a p.ds b b' m :=
  arr_end_correct h hk (Typed.evalDeclT_of_typeCheck hT hr) ht

end Middle.Inline.Arr
