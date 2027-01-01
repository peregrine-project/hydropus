import Middle.Inline.Hyd.LcnfMode
import Middle.ComposeK.NestErase.Unary
import Middle.ComposeK.NestFront.Front
import Middle.ComposeK.NestFront.Eqns
import Middle.ComposeK.NestFront.UnaryRun

/-!
# The compiler front for a program with nested types

The typed environment has no nested types, so `LcnfRun` asks for one that does not exist. As on the kernel front, the program `s` is compared with a
translation `s'` in which each container at an instance is a further type of the block (`NestFront.translate`):

1. a run of `s` to a number gives a run of `s'` to the same number (`srcRun_unary`, by the simulation `srcEval_corr` in unary arithmetic);
2. the λ□ program of `s'` computes this number (`Erased.computes`, in the typed environment of `s'`);
3. so does the λ□ program of `s` (`unary_of_check`);
4. the comparison `chk` relates it to the LCNF program, and the rest is as in `LcnfRun.pure`.

None of these steps reads the kernel value of a function with a compiled body. That the body is the function is a check of its own: `eqnsB` (`NestFront/Eqns.lean`).

**`NestedRun.pure`** is the composition. All fields of `NestedRun` are computed.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Erasure AsmNat
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open Middle.AllProg Middle.LcnfSim Middle.HeadlineL
open Middle.FrontProg.Closed
open Middle.NestFront Middle.NestErase
open EraseProof.Machine (NatDecl)
open NaturalModel.AdeqUni.Eval (IsNatVal natDeclB)

/-! ## Numbers -/

namespace Middle.NestFront

variable {T : Tab} {σ σ' : EvalEnv}

/-- **What corresponds to a unary number is this number.** -/
theorem NCorr.num (H : TabOK true T σ σ') (hN : NatDecl σ') {V : Lean.Expr → Prop} {v : Lean.Expr} {n : Nat} (hv : IsNatVal v n) :
    ∀ {w : Lean.Expr}, NCorr T V v w → IsNatVal w n := by
  induction hv with
  | lit => intro w h; rw [h.lit_inv]; exact .lit
  | zero =>
    intro w h
    obtain ⟨us', bs, h1, rfl⟩ := nat_pair H (c := ``Nat.zero) (xs := List.nil) rfl hN (by rw [mkAppN_nil']; exact h)
    cases h1
    rw [mkAppN_nil']
    exact .zero
  | @succ us a n _ ih =>
    intro w h
    obtain ⟨us', bs, h1, rfl⟩ := nat_pair H (c := ``Nat.succ) (xs := List.cons a List.nil) rfl hN h
    cases h1 with
    | cons ha h1 => cases h1; exact .succ (ih ha)

theorem natDecl_of_B {P : List ConstantInfo} (h : natDeclB P = true) (hσ : σ.decls = P) : NatDecl σ := by
  unfold natDeclB at h
  split at h
  · rename_i iv z s _ hz hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, z1⟩, z2⟩, z3⟩, z4⟩, s1⟩, s2⟩, s3⟩, s4⟩ := h
    subst hσ
    exact ⟨⟨z, hz, z2, z1, z3, z4⟩, s, hs, s2, s1, s3, s4⟩
  · cases h

/-- `corrSrcB` in unary arithmetic. -/
def corrUnaryB (D : CorrData) (k : Nat) (s s' : FrontSrc) : Bool :=
  let T := D.tab (envOf s)
  let σ' := envOf s'
  corrB T k s.e s'.e && tabOkB true D (envOf s) σ' && D.heads.all (headOkB true T (envOf s) σ' k)

/-- **A run of the source to a number gives a run of the translated program to this number**, in unary arithmetic. The oracle of the source is `Takes`, as
in `run_of_run`. -/
theorem srcRun_unary {D : CorrData} {k k' : Nat} {s s' : FrontSrc} (a : AdeqOKB s') {ts : Trees} {fs : List Nat} (hN : natDeclB s'.P = true)
    (h : corrUnaryB D k s s' = true)
    (hR : recsB true a.2.2.2.2.2.henv a.2.2.2.2.2.hwf fs k' (D.tab (envOf s)) (envOf s') ts = true) {v : Lean.Expr} {n : Nat}
    (hev : SrcEval (envOf s) (Takes (envOf s).decls ts) s.e v) (hv : IsNatVal v n) :
    ∃ w, SrcEval (envOf s') (SrcConv a.1.E a.1.B List.nil) s'.e w ∧ IsNatVal w n := by
  simp only [corrUnaryB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have H := tabOK_of h2 h3
  have hp := a.2.2.2.2.2
  have hP : a.1.P = s'.P := a.2.1
  have S : Tgt true a.1.E a.1.B a.1.P List.nil (envOf s') := Tgt.unary hp.henv hp.hwf
    (by rw [hP]; exact fun _ h => CasesWhred.findDecl_of_nodup (hP ▸ hp.henv.fresh) h)
  have he : TrM a.1.E a.1.B List.nil .nil List.nil s'.e a.1.t := by have := hp.he; rwa [a.2.2.2.2.1] at this
  obtain ⟨w, hw, hr⟩ := srcEval_corr H S (fun _ _ h => convAt_of_takes H S hR h) (.ofSrc hev) s'.e (.inl ⟨_, _, he, hp.hty⟩) (corrB_sound h1)
  exact ⟨w, hw.toSrc, hr.num H (natDecl_of_B hN rfl) hv⟩

end Middle.NestFront

/-! ## The run -/

namespace Middle.Inline.Hyd

open Middle.FrontProg.Closed (FrontSrc)

/-- The rest of the route, from a λ□ program that the comparison `chk` relates to the LCNF program. -/
theorem LcnfPure.pure_of_box {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool}
    (hs : RunSound chk) {q : GlobalDeclarations × LBTerm} (hr : chk q.1 q.2 x.p.toProg = true) {n : Nat}
    (hv : LBEval defaultFlags q.1 q.2 (LM.Init.numL natIndP' n)) : PureN.Eval b.ds n := by
  obtain ⟨k, hk', hr⟩ := soundT_of_runSound hs b.checked hr hv
  exact pure_of_lbox b.natOK b.passB (Middle.Red.boxRun_eval b.frontOK b.passes
    (LcnfProof.AllProg.lcnf_front_typedS (p := fuelAt x.p.toProg k) hk' b.compiled b.bridge hr))

/-- **The computed hypotheses for a program with nested types**: the translated program `s'` with its typed environment and its λ□ program (`t`), the λ□
program `q` of the source, the comparison of `q` with the LCNF program, and the data and the checks of the two comparisons of the source with `s'`. -/
structure NestedRun {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) where
  s' : FrontSrc
  t : LcnfTyped { x with s := s' }
  q : GlobalDeclarations × LBTerm
  cmp : Comparison
  D : CorrData
  N : NData
  /-- The case distinctions of the recursive functions. -/
  trees : List (Name × Nat × LTree)
  /-- The fuels of the checks. -/
  k : Nat
  kr : Nat
  fs : List Nat
  related : cmp.chk q.1 q.2 x.p.toProg = true
  nat : natDeclB s'.P = true
  corr : corrUnaryB D k x.s s' = true
  box : unaryB N k q (t.lenvE, t.tb) = true
  recs : recsB true t.a.2.2.2.2.2.henv t.a.2.2.2.2.2.hwf fs kr (D.tab (envOf x.s)) (envOf s') (treesFn trees) = true
  /-- Every compiled body is the right side of the equation theorem of its function. -/
  eqns : eqnsB x.s = true
  /-- The view of the evaluation has the declarations of the source. -/
  names : viewNamesB x.s.view x.s.names = true
  wcheck : wcheck b.ds = true

/-- The trees as a function of the name. -/
abbrev NestedRun.ts {x : AllInL} {bo : Middle.Red.BoxOpts} {b : LcnfPure x bo} (r : NestedRun b) : Trees := treesFn r.trees

/-- **From a program with nested types to λpure on the compiler front.** -/
theorem NestedRun.pure {x : AllInL} {bo : Middle.Red.BoxOpts} {b : LcnfPure x bo} (r : NestedRun b) {v : Lean.Expr} {n : Nat}
    (hev : SrcEval (envOf x.s) (Takes (envOf x.s).decls r.ts) x.s.e v) (hv : IsNatVal v n) : PureN.Eval b.ds n := by
  obtain ⟨w, hw, hn⟩ := srcRun_unary r.t.a r.nat r.corr r.recs hev hv
  exact b.pure_of_box r.cmp.sound r.related (unary_of_check r.box (r.t.erased.computes r.nat w n hw hn))

/-- **The translated term is the number of the program by definition**, in the typed environment of the translation. -/
theorem NestedRun.numOf {x : AllInL} {bo : Middle.Red.BoxOpts} {b : LcnfPure x bo} (r : NestedRun b) {v : Lean.Expr} {n : Nat}
    (hev : SrcEval (envOf x.s) (Takes (envOf x.s).decls r.ts) x.s.e v) (hv : IsNatVal v n) : LcnfGen.NumOf r.t.a.1 r.t.a.1.t n := by
  obtain ⟨w, hw, hn⟩ := srcRun_unary r.t.a r.nat r.corr r.recs hev hv
  obtain ⟨hP, hvw, hcf, hee, H⟩ := r.t.a.2
  exact LcnfGen.numOf_eval H H.he H.hty (by rw [hP, hvw, hcf, hee]; exact hw) hn

end Middle.Inline.Hyd
