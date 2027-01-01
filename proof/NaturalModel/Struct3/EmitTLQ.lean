import NaturalModel.Struct3.EmitTLP
import NaturalModel.Struct3.EntryCheck
import NaturalModel.Struct3.ListRun2.Run

open Metalean.OldSet

set_option autoImplicit false

/-!
# Joint non-vacuity at `tLQ`: a kernel-checked run of the eraser with a literal, a list, `Dec`
# and `propext` in the closure

`ListRun2.hrun`: the eraser on the Lean source of `tLQ` (`List.rec (motive := fun _ => B)
(Dec.rec (motive := fun _ => B) (fun _ => B.f) (fun _ => B.t) (Dec.isTrue hpx)) (fun _a _t ih => ih)
[nat_lit 2]` with `def hpx : B.f = B.f := (fun (_ : True = True) => rfl) (propext …)`) returns
`ListRun2.p0`, checked by the kernel. The Metalean terms are in `F7` (`B`, `Dec`, `Eq`, `Iff`,
`propext`, `Nat`, `List`): `tLQP` with `hpx` unfolded to `hpxB := (fun _ => rfl) (propext P Q h)`
(`P := (B.t = B.t)`, `Q := (B.f = B.f)`; `True` is not in `F7`), and `tLQ` with `rfl` in its place.
The proof oracle `pfL` does not reduce in the kernel at the constant `propext`,
so the kernel α-check is done on `tLQ` (`alphaQ`) and `erSS_tLQP` shows that `tLQP` has the
same erasure (`erSS_ctor_eq`, `erSS_recr_eq` along the path to `hpxB`, which `pfL_ok` with
`hpxB`'s typing sends to `□`). The environment is assembled
over the emitted declarations without parameters (`lenvQ`; no `Eq`, which the emitted program
does not declare), with the eraser's recursor encodings (`asmQ`). `alphaQ` (kernel),
`tbQ_eval` (kernel), `vdecide_tLQ_emitted`; `alphaQP`, `vdecide_tLQP_emitted` (`propext` in the
term).
-/

namespace NaturalModel.Struct3.PropAxRun

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVP (eqA reflA eqA_typed reflA_typed eqBlock_subsingleton typed_of_eq')
open NaturalModel.Struct3 (InFrag Uses)

/-- `hpx`'s value: `(fun _ : P = Q => rfl) (propext P Q h) : Q`. -/
def hpxB : Expr ζ5 0 0 := .app (.lam (eqP PT QF) reflF) peT

theorem QF_inst (a : Expr ζ5 0 0) : (QF : Expr ζ5 0 1).inst a = QF := by
  simp only [QF, eqA, mB, mF, Expr.inst, Expr.subst]
  congr 1 <;> funext i <;> fin_cases i <;> simp [Expr.subst]

theorem hpxB_typed : E5[.nil] ⊢ hpxB : QF := by
  have hA : E5[(Ctx.nil : Ctx ζ5 0 0 0)] ⊢ eqP PT QF : .prop := eqP_typed PT_typed QF_typed
  have hb : E5[(Ctx.nil : Ctx ζ5 0 0 0).snoc (eqP PT QF)] ⊢ (reflF : Expr ζ5 0 1) : QF := reflF_typed
  have hQ : E5[(Ctx.nil : Ctx ζ5 0 0 0).snoc (eqP PT QF)] ⊢ (QF : Expr ζ5 0 1) : .prop := QF_typed
  have hl := Defeq.lamDF hA hQ hQ hb hb
  have h := Defeq.appDF hA hQ hl pe_typed (by rw [QF_inst]; exact QF_typed)
  rw [QF_inst] at h
  exact h

/-- `Dec.isTrue rfl : Dec Q` (`hpx`'s value in β-normal form). -/
def instQQ : Expr ζ5 0 0 := ctorD 1 QF reflF

theorem instQQ_typed : E5[.nil] ⊢ instQQ : decT QF := ctorD_typed .nil 1 QF_typed reflF_typed

/-- `Dec.rec (motive := fun _ => B) (fun _ => B.f) (fun _ => B.t) (Dec.isTrue rfl)`. -/
def tDQ : Expr ζ5 0 0 :=
  .recr ηD5 0 Fin.elim0 l1 ![QF] (fun _ => motB) (fun _ c => minD c) Fin.elim0 instQQ

theorem tDQ_typed : E5[.nil] ⊢ tDQ : mB ηB5 := by
  have hres : E5[.nil] ⊢ Inductive.motiveResult ((fun _ => motB) 0) Fin.elim0 (instQQ : Expr ζ5 0 0) :
      .sort l1 := by
    simp only [Inductive.motiveResult, Expr.apps_zero]
    exact (motB_beta instQQ_typed).left
  have h := Defeq.recrDF (E := E5) (Γ := .nil) (η := ηD5) (s := 0) (ls := Fin.elim0)
    (l := l1) (ps₁ := ![QF]) (ps₂ := ![QF])
    (ms₁ := fun _ => motB) (ms₂ := fun _ => motB) (mins₁ := fun _ c => minD c)
    (mins₂ := fun _ c => minD c) (is₁ := Fin.elim0) (is₂ := Fin.elim0) (maj₁ := instQQ)
    (maj₂ := instQQ) recAllowedD (decPs QF_typed) ?_ ?_ (fun i => Fin.elim0 i) instQQ_typed hres
  · simp only [Inductive.motiveResult, Expr.apps_zero] at h
    exact Defeq.defeqDF (motB_beta instQQ_typed) h
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _; rw [motiveType_D]; exact motB_typed
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    exact .defeqDF (minTyD_defeq c).symm (minD_typed c)

theorem tDQ_frag : InFrag tDQ := by
  refine ⟨fun s c => ?_, ?_⟩
  · fin_cases c
    · show InFrag (minD 0); exact ⟨fun f => f.elim0, fun f => f.elim0⟩
    · show InFrag (minD 1); exact ⟨fun f => f.elim0, fun f => f.elim0⟩
  · refine ⟨fun f => ?_, fun f => f.elim0⟩
    fin_cases f
    exact ⟨fun f => f.elim0, fun f => f.elim0⟩

end NaturalModel.Struct3.PropAxRun

namespace NaturalModel.Struct3.ListProp

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 (Uses InFrag Allow ProofOracle erS erSS_eq pfL pfL_ok)
open EraseProof.Test.NV1 (bSig bBlock mB mT indB_typed ctorB_typed iidB)
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN indN_typed)
open CaseTrees.Rec (listSig listBlock listT nilT consT listRecD listRecD_typed listT_typed nilT_typed
  consT_typed listVars_typed listCtx_ok)
open NaturalModel.Struct3.PropAxRun (E5 ζ5 ηB5 tDQ tDQ_typed tDQ_frag)

/-- `tDQ` in `F7`. -/
def tDQ7 : Expr ζ7 0 0 := tDQ.map pre57.sigs

theorem tDQ7_typed : F7[.nil] ⊢ tDQ7 : mB ηB7 := by
  have h := Defeq.map pre57 tDQ_typed
  have e1 : (mB ηB5 : Expr ζ5 0 0).map pre57.sigs = mB ηB7 := by
    unfold mB
    rw [Expr.map]
    congr 1 <;> funext i <;> exact i.elim0
  rw [e1] at h
  exact h

theorem tDQ7_frag : InFrag tDQ7 := (inFrag_map pre57.sigs tDQ).2 tDQ_frag

def minsLQ : (s : Fin listSig.nsorts) → Fin (listSig.nctors s) → Expr ζ7 0 0
  | _, ⟨0, _⟩ => tDQ7
  | _, ⟨_ + 1, _⟩ => minC

/-- **The program `tLQ`**: `List.rec (motive := fun _ => B) tDQ (fun a t ih => ih) [2]`. -/
def tLQ : Expr ζ7 0 0 :=
  .recr ηL7 0 Fin.elim0 (.succ .zero) ![A7] (fun _ => P7) minsLQ Fin.elim0 two7

theorem tLQ_typed : F7[.nil] ⊢ tLQ : mB ηB7 := by
  obtain ⟨l, hdf⟩ := minC_defeq
  have hP : F7[.nil] ⊢ (P7 : Expr ζ7 0 0) : .forallE (listT ηL7 A7) (.sort (.succ .zero)) := P7_typed
  have hmins : ∀ s c, F7[.nil] ⊢ minsLQ s c :
      (F7.get ηL7).block.caseFnType ηL7 Fin.elim0 ![A7] (fun _ => P7) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ =>
      show F7[.nil] ⊢ tDQ7 : (F7.get ηL7).block.caseFnType ηL7 Fin.elim0 ![A7] (fun _ => P7) 0 0
      rw [hl7, CaseTrees.Rec.caseFnTypeL_nil]
      exact .defeqDF (motL_beta (nilT_typed hl7 hA7)).symm tDQ7_typed
    | ⟨1, _⟩ =>
      show F7[.nil] ⊢ minC : (F7.get ηL7).block.caseFnType ηL7 Fin.elim0 ![A7] (fun _ => P7) 0 1
      exact .defeqDF hdf.symm minC_typed
  have hres : F7[.nil] ⊢ Inductive.motiveResult P7 Fin.elim0 (two7 : Expr ζ7 0 0) :
      .sort (.succ .zero) :=
    Defeq.appDF (listT_typed hl7 hA7) .sortDF hP two7_typed .sortDF
  have h := Defeq.recrDF (ps₂ := ![A7]) (is₂ := Fin.elim0) (CaseTrees.Rec.recAllowedL hl7 _)
    (CaseTrees.Rec.listPs_typed hl7 hA7) (CaseTrees.Rec.listMs_typed hl7 hP) hmins
    (fun i => i.elim0) two7_typed hres
  exact .defeqDF (motL_beta two7_typed) h

theorem tLQ_frag : InFrag tLQ := by
  refine ⟨fun s c => ?_, two7_frag⟩
  obtain rfl : s = 0 := Subsingleton.elim _ _
  match c with
  | ⟨0, _⟩ => exact tDQ7_frag
  | ⟨1, _⟩ => exact trivial

theorem uses_tLQ : Uses (pfL F7) AF Ctx.nil tLQ :=
  uses_all _ AF (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) _ _

end NaturalModel.Struct3.ListProp

namespace NaturalModel.Struct3.EmitTLQ

open EraseProof
open Metalean Metalean.StructSemantics
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (Uses InFrag Allow erS erSS_eq pfL pfL_ok)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.ListProp
open NaturalModel.Struct3.MultiInst (slen)
open NaturalModel.Struct3.PropAxRun (decSig decBlock decBlock_wf decSig_ne eq_subsingleton
  iff_subsingleton E5 ζ5)
open NaturalModel.Struct3.PropAx (EpSnoc EpSnoc_closed)
open NaturalModel.Struct3.EmitRec (EpSnocE recEncE recEncE_closed)
open NaturalModel.Struct3.EmitAlpha (cnN fnN misN hfnN)
open NaturalModel.Struct3.SubEnc (encS encS_closed substl_encS)
open NaturalModel.Struct3.EmitTLP (knE iidNatE iidEqE iidDecE iidListE EpT2 EpT3 EpT4 EpT5 EpT6 EpT7
  bsEqT hcT2 hcT3 hcT4 hcT5 hcT6 lbEqB_sound)
open EraseProof.Test.NV1 (bSig bBlock mT iidB)
open EraseProof.Test.NVL (nBlock nBlock_wf)
open CaseTrees.Rec (listBlock)
open Metalean.ClassicalEnv

/-- The λ□ declarations the eraser emits for `tLQ`, without parameters. -/
def lenvQ : GlobalDeclarations :=
  (mutualBlockKername (`Nat :: List.nil), .inductiveDecl ⟨.finite, 0, ListRun2.bodyN :: List.nil⟩) ::
  (mutualBlockKername (`B :: List.nil), .inductiveDecl ⟨.finite, 0, ListRun2.bodyB :: List.nil⟩) ::
  (mutualBlockKername (`Dec :: List.nil), .inductiveDecl ⟨.finite, 0, ListRun2.bodyD :: List.nil⟩) ::
  (mutualBlockKername (`List :: List.nil), .inductiveDecl ⟨.finite, 0, ListRun2.bodyL :: List.nil⟩) ::
  List.nil

/-- The parameter counts the eraser declares. -/
def npQ (kn : Kername) : Nat :=
  if kn == mutualBlockKername (`Dec :: List.nil) || kn == mutualBlockKername (`List :: List.nil) then 1
  else 0

/-- The declarations of the program the kernel-checked run returns. -/
def lenvPQ : GlobalDeclarations :=
  (mutualBlockKername (`Nat :: List.nil), .inductiveDecl ⟨.finite, 0, ListRun2.bodyN :: List.nil⟩) ::
  (mutualBlockKername (`B :: List.nil), .inductiveDecl ⟨.finite, 0, ListRun2.bodyB :: List.nil⟩) ::
  (mutualBlockKername (`Dec :: List.nil), .inductiveDecl ⟨.finite, 1, ListRun2.bodyD :: List.nil⟩) ::
  (mutualBlockKername (`List :: List.nil), .inductiveDecl ⟨.finite, 1, ListRun2.bodyL :: List.nil⟩) ::
  List.nil

theorem p0Q_eq : ListRun2.p0 = .untyped lenvPQ (some ListRun2.eL) := rfl

theorem hlenvQ : lenvPQ = ParBox.mapLenv npQ lenvQ := rfl

/-- The evaluation parameters (no parameters in the declarations). -/
def ρQ : RParams := ⟨defaultFlags, lenvQ, fun _ _ => .box, fun _ _ => .box⟩
/-- The evaluation parameters of the emitted program. -/
def ρEQ : RParams := { ρQ with lenv := lenvPQ, sys := .lb _ _ }

theorem gDQ : GEnvC ρQ iidDecE 2 (fun c => (fun _ => 1) c + (fun _ => 0) c) :=
  ⟨⟨rfl, Erasure.nameToString `Dec, ![Erasure.nameToString `Dec.isFalse, Erasure.nameToString `Dec.isTrue], rfl⟩⟩
theorem gNQ : GEnvC ρQ iidNatE 2 (fun c => (fun _ => 0) c + c.val) :=
  ⟨⟨rfl, Erasure.nameToString `Nat, ![Erasure.nameToString `Nat.zero, Erasure.nameToString `Nat.succ], rfl⟩⟩
theorem gLQ : GEnvC ρQ iidListE 2 (fun c => c.val + c.val) :=
  ⟨⟨rfl, Erasure.nameToString `List, ![Erasure.nameToString `List.nil, Erasure.nameToString `List.cons], rfl⟩⟩
theorem bEnvQ : BEnv ρQ := ⟨rfl, rfl, rfl⟩

def bDQ : GBlk ρQ where
  ζ := Sigs.nil.snoc (.inductive bSig)
  nl := 0
  np := 1
  ns := 1
  Ns _ := 2
  ni _ := 0
  N := 2
  fl := fl1 2
  k _ := 1
  j _ := 0
  ar _ f := f.elim0
  tg _ f := f.elim0
  iid := iidDecE
  genv := gDQ
  I := decBlock

def bNQ : GBlk ρQ where
  ζ := ζ5
  nl := 0
  np := 0
  ns := 1
  Ns _ := 2
  ni _ := 0
  N := 2
  fl := fl1 2
  k _ := 0
  j c := c.val
  ar _ _ := 0
  tg _ _ := 0
  iid := iidNatE
  genv := gNQ
  I := castI eN nBlock

def bLQ : GBlk ρQ where
  ζ := ζ6
  nl := 0
  np := 1
  ns := 1
  Ns _ := 2
  ni _ := 0
  N := 2
  fl := fl1 2
  k c := c.val
  j c := c.val
  ar _ _ := 0
  tg _ _ := 0
  iid := iidListE
  genv := gLQ
  I := castI eL listBlock

def LQ : List (GBlk ρQ) := [bDQ, bNQ, bLQ]

theorem lokQ : LOK LQ where
  pw := by
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩⟩
    all_goals
      intro a ha h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> (have := congrArg slen h; simp [slen, bDQ, bNQ, bLQ] at this)
  neB := by
    simp only [LQ, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl)
    exacts [decSig_ne, nSigX_ne_bSig, listSigX_ne]

/-- The erasure with the eraser's names and recursor encodings. -/
abbrev EpT2 : ErParams PropAxRun.ζ2 :=
  EpSnocE (EpSnocB Ep0) iidDecE (fun _ => 1) (fun _ => 0) (fun _ c => c) `Dec `t cnD fnD misD
def bsEqT : List Lean.Name := `a :: `t :: List.nil
abbrev EpT3 : ErParams PropAxRun.ζ3 := EpSnocSE EpT2 `Eq bsEqT iidEqE miEq
abbrev EpT4 : ErParams PropAxRun.ζ4 := EpSnocS EpT3 Iff.sig
abbrev EpT5 : ErParams ζ5 := EpSnoc EpT4 .box
abbrev EpT6 : ErParams ζ6 :=
  EpSnocE EpT5 iidNatE (fun _ => 0) (fun c => c.val) (fun _ c => c) `Nat `t cnN fnN misN
abbrev EpT7 : ErParams ζ7 :=
  EpSnocE EpT6 iidListE (fun c => c.val) (fun c => c.val) (fun _ c => c) `List `t cnL fnL misL

theorem hcT2 : EpT2.Closed :=
  EpSnocC_closed (EpSnocB_closed (closed_nil Ep0))
    (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
    (fun _ K xs m hxs hm => recEncE_closed `Dec `t cnD fnD hfnD misD K xs m hxs hm)
theorem hcT3 : EpT3.Closed :=
  EpSnocC_closed hcT2 (fun _ _ _ _ _ => rfl)
    (fun _ K xs _ hxs _ => encS_closed `Eq bsEqT iidEqE miEq rfl (by simp [bsEqT]) K xs .box hxs rfl)
theorem hcT4 : EpT4.Closed := EpSnocS_closed hcT3 _
theorem hcT5 : EpT5.Closed := EpSnoc_closed hcT4 rfl (fun _ _ _ _ _ _ => rfl)
theorem hcT6 : EpT6.Closed :=
  EpSnocC_closed hcT5 (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
    (fun _ K xs m hxs hm => recEncE_closed `Nat `t cnN fnN hfnN misN K xs m hxs hm)

theorem lenvClosedQ : LenvClosed ρQ.lenv := by
  intro kn cb b h
  unfold lookupConst at h
  split at h
  · rename_i heq
    have hm := List.mem_of_find?_eq_some heq
    simp [ρQ, lenvQ] at hm
  · cases h

theorem hevEqQ (s : Fin Eq.sig.nsorts) (xs : List LBTerm)
    (hl : xs.length = NT Eq.sig.nsorts Eq.sig.nctors) (hxs : ∀ x ∈ xs, closedn 0 x = true) (r : LBTerm)
    (h : Ev ρQ (RSv Eq.sig.nctors (flT Eq.sig.nctors) (fun i => (ctorT Eq.sig i).nfields)
      (fun i => (ctorT Eq.sig i).nrecFields) (fun i => (ctorT Eq.sig i).recursiveArity)
      (fun i => (ctorT Eq.sig i).recursiveTarget) (Eq.sig.nsorts + 1) s xs) r) :
    Ev ρQ (encS `Eq bsEqT iidEqE miEq xs .box) r := by
  have hl1 : xs.length = 1 := hl
  match xs, hl1, hxs with
  | [], h1, _ => exact absurd h1 (by simp)
  | _ :: _ :: _, h1, _ => exact absurd h1 (by simp)
  | x :: List.nil, _, hxs =>
    have hs : s = ⟨0, by decide⟩ := Fin.ext (by
      have h1 : Eq.sig.nsorts = 1 := rfl
      have := s.isLt; omega)
    subst hs
    have hx : Ev ρQ x r := h
    have hxc := hxs x List.mem_cons_self
    have hrc : closedn 0 r = true :=
      NaturalModel.EraseSim2.LBEval.closed lenvClosedQ rfl hx hxc
    exact SubEnc.ev_encS `Eq bsEqT iidEqE miEq rfl (by simp [bsEqT]) rfl hxc hx hrc rfl (.atom rfl) rfl
      (.atom rfl) (LBEval.idem hx)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev HQ1 : HeadSem (Sigs.nil.snoc (.inductive bSig)) (MR hm hi ρQ) :=
  (HeadSem.trivial .nil _).snoc ((IndL hm hi LQ).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HQ2 : HeadSem PropAxRun.ζ2 (MR hm hi ρQ) :=
  (HQ1 hm hi).snoc ((IndL hm hi LQ).sem SK.IB.EB (HQ1 hm hi) decBlock)
noncomputable abbrev HQ3 : HeadSem PropAxRun.ζ3 (MR hm hi ρQ) :=
  (HQ2 hm hi).snoc ((IndL hm hi LQ).sem PropAxRun.E2 (HQ2 hm hi) Eq.block)
noncomputable abbrev HQ4 : HeadSem PropAxRun.ζ4 (MR hm hi ρQ) :=
  (HQ3 hm hi).snoc ((IndL hm hi LQ).sem PropAxRun.E3 (HQ3 hm hi) Iff.block)
noncomputable abbrev HQ5 : HeadSem ζ5 (MR hm hi ρQ) :=
  (HQ4 hm hi).snoc (sig := .const .axiom 0) fun _ => none
noncomputable abbrev HQ6 : HeadSem ζ6 (MR hm hi ρQ) :=
  (HQ5 hm hi).snoc ((IndL hm hi LQ).sem E5 (HQ5 hm hi) nBlock)
noncomputable abbrev HQ7 : HeadSem ζ7 (MR hm hi ρQ) :=
  (HQ6 hm hi).snoc ((IndL hm hi LQ).sem F6 (HQ6 hm hi) listBlock)

/-- **`F7` over the declarations the eraser emits for `tLQ` (no `Eq`), with its recursor
encodings.** -/
theorem asmQ : Asm hm hi LQ F7 (HQ7 hm hi) EpT7 := by
  have a1 : Asm hm hi LQ SK.IB.EB (HQ1 hm hi) (EpSnocB Ep0) :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  have a2 : Asm hm hi LQ PropAxRun.E2 (HQ2 hm hi) EpT2 :=
    EmitRec.Asm.snocE hm hi bDQ (by simp [LQ]) (fun _ i => i.elim0) a1
      (EpSnocB_closed (closed_nil Ep0)) rfl decBlock rfl (decBlock_wf _) (fun _ => 0) (fun _ => rfl)
      (law1 2) (fun _ c => c) (fun _ _ => rfl) `Dec `t cnD fnD hfnD misD
  have a3 : Asm hm hi LQ PropAxRun.E3 (HQ3 hm hi) EpT3 :=
    .subR a2 Eq.block eq_subsingleton rfl (fun _ _ f => Fin.elim0 f) (Eq.wf _)
      (erExtendsP_EpSnocC _ _ _) hcT3
      (fun _ xs _ σ hσ => by
        show substl σ (encS _ _ _ _ xs .box) = encS _ _ _ _ _ .box
        rw [substl_encS `Eq bsEqT iidEqE miEq rfl (by simp [bsEqT]) xs .box σ hσ,
          NaturalModel.SetModel.Real.substl_closed _ _ rfl]) hevEqQ
  have a4 : Asm hm hi LQ PropAxRun.E4 (HQ4 hm hi) EpT4 :=
    a3.snocS hm hi hcT3 Iff.block iff_subsingleton rfl
      (fun _ c f => by fin_cases c; fin_cases f <;> rfl) (Iff.wf _)
  have a5 : Asm hm hi LQ E5 (HQ5 hm hi) EpT5 := a4.propext PropAxRun.heq4 PropAxRun.hiff4
  have a6 : Asm hm hi LQ F6 (HQ6 hm hi) EpT6 :=
    EmitRec.Asm.snocE hm hi bNQ (by simp [LQ]) (fun _ _ => rfl) a5 hcT5 eN nBlock rfl (nBlock_wf _)
      (fun _ => 0) (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)
      `Nat `t cnN fnN hfnN misN
  exact EmitRec.Asm.snocE hm hi bLQ (by simp [LQ]) (fun _ _ => rfl) a6 hcT6 eL listBlock rfl
    (SK.LB.listBlock_wf _) (fun _ => 0) (castI_level eL listBlock (fun _ => rfl)) (law1 2)
    (fun _ c => c) (fun _ _ => rfl) `List `t cnL fnL hfnL misL


/-! ## The α-check, the run, the theorem -/

/-- **The main term of the kernel-checked run of the eraser on `tLQ` and the erasure `erS` with
the parameters as boxes are equal up to binder names** (kernel). -/
theorem alphaQ : Anon.an ListRun2.eL = Anon.an (ParBox.ap npQ (erS EpT7 (pfL F7) Ctx.nil tLQ)) := by
  rw [← erSS_eq EpT7 (pfL F7) tLQ .nil tLQ_frag]
  exact lbEqB_sound (by decide +kernel)

/-- **The run of the emitted main term** in the emitted declarations (kernel). -/
theorem tbQ_eval : Ev ρEQ ListRun2.eL (.construct iidB 1 List.nil) := by
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (eq_of_isCtorVal ?_)
  decide +kernel

theorem HSQ : HeadSound F7 (MR hm hi ρQ) (HQ7 hm hi) ν0 :=
  have h := (asmQ hm hi).inv hm hi lokQ bEnvQ
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **Joint non-vacuity at `tLQ`**: the eraser returns the program `(lenvPQ, eL)` on the Lean
source of `tLQ` (`ListRun2.hrun`, kernel), and `⟦tLQ⟧ = ⟦B.t⟧` by `vdecide_alpha_par` from the
kernel run of `eL` in `lenvPQ` and the kernel-checked α-check `alphaQ`. -/
theorem vdecide_tLQ_emitted :
    Erasure.eraseEntry ListRun2.view ListRun2.cfg ListRun2.e =
        pure (.untyped lenvPQ (some ListRun2.eL), []) ∧
    den F7 (MR hm hi ρQ) (HQ7 hm hi) ν0 Ctx.nil tLQ Fin.elim0 =
      den F7 (MR hm hi ρQ) (HQ7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  ⟨ListRun2.hrun,
    EmitAlpha.vdecide_alpha_par hm hi lokQ bEnvQ (asmQ hm hi) AF npQ (ρE := ρEQ) rfl hlenvQ
      tLQ_typed tLQ_frag uses_tLQ
      (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρQ wf7 (HSQ hm hi) hb7
        (wL_B hm hi lokQ _ _) (fun _ _ _ _ _ _ => rfl))
      alphaQ tbQ_eval⟩

end NaturalModel.Struct3.EmitTLQ

/-! ## `tLQ` with `hpx`'s value: the erasure is that of `tLQ` -/

namespace NaturalModel.Struct3.ListProp

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 (Uses InFrag Allow ProofOracle erS erSS_eq pfL pfL_ok erS_app boxIf_of_pf
  boxIf_of_not)
open CaseTrees.Rec (listSig)
open NaturalModel.Struct3.PropAxRun (E5 ζ5 ηB5 tDQ hpxB hpxB_typed instQQ QF QF_typed reflF_typed
  ctorD ηD5 l1 motB minD)

/-- `Dec.isTrue hpx` with `hpx`'s value `hpxB`, and the programs built on it. -/
def instQP : Expr ζ5 0 0 := ctorD 1 QF hpxB
def tDQP : Expr ζ5 0 0 :=
  .recr ηD5 0 Fin.elim0 l1 ![QF] (fun _ => motB) (fun _ c => minD c) Fin.elim0 instQP
def tDQP7 : Expr ζ7 0 0 := tDQP.map pre57.sigs

def minsLQP : (s : Fin listSig.nsorts) → Fin (listSig.nctors s) → Expr ζ7 0 0
  | _, ⟨0, _⟩ => tDQP7
  | _, ⟨_ + 1, _⟩ => minC

/-- **`tLQ` with `hpx`'s value `(fun _ => rfl) (propext P Q h)`** (`propext` in the term). -/
def tLQP : Expr ζ7 0 0 :=
  .recr ηL7 0 Fin.elim0 (.succ .zero) ![A7] (fun _ => P7) minsLQP Fin.elim0 two7

theorem erS_hpxB7 (Ep : NaturalModel.SetModel.Real.ErParams ζ7) : erS Ep (pfL F7) Ctx.nil (hpxB.map pre57.sigs) = .box := by
  have h1 := Defeq.map pre57 hpxB_typed
  have h2 := Defeq.map pre57 (QF_typed (Γ := (Ctx.nil : Metalean.Ctx ζ5 0 0 0)))
  have hp := ((pfL_ok wf7) Ctx.nil _ _ .zero .nil h1 h2).2 rfl
  have e : hpxB.map pre57.sigs = .app ((Expr.lam (PropAxRun.eqP PropAxRun.PT QF) PropAxRun.reflF).map pre57.sigs)
      (PropAxRun.peT.map pre57.sigs) := rfl
  rw [e] at hp ⊢
  rw [erS_app, boxIf_of_pf hp]

end NaturalModel.Struct3.ListProp

namespace NaturalModel.Struct3.ListProp

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 (InFrag erS erSS erSS_eq pfL pfL_ok boxIf boxIf_of_pf)
open NaturalModel.Struct3.PropAxRun (ζ5 hpxB hpxB_typed instQQ QF QF_typed reflF_typed)

variable {ζ : Sigs} {Ep : NaturalModel.SetModel.Real.ErParams ζ} {pf : NaturalModel.Struct3.ProofOracle ζ}

/-- `erSS` at a constructor node depends on the fields only through their erasures. -/
theorem erSS_ctor_eq {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls} {ps} {fds fds'} {recFds}
    (hpf : pf Γ (.ctor η s c ls ps fds recFds) = pf Γ (.ctor η s c ls ps fds' recFds))
    (hf : ∀ f, erSS Ep pf Γ (fds f) = erSS Ep pf Γ (fds' f)) :
    erSS Ep pf Γ (.ctor η s c ls ps fds recFds) = erSS Ep pf Γ (.ctor η s c ls ps fds' recFds) := by
  simp only [erSS, boxIf, hpf, hf]

/-- `erSS` at a recursor node depends on the minor premises and the major only through their
erasures. -/
theorem erSS_recr_eq {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls} {l} {ps} {ms} {mins mins'} {is} {maj maj'}
    (hpf : pf Γ (.recr η s ls l ps ms mins is maj) = pf Γ (.recr η s ls l ps ms mins' is maj'))
    (hm : ∀ s c, erSS Ep pf Γ (mins s c) = erSS Ep pf Γ (mins' s c))
    (hj : erSS Ep pf Γ maj = erSS Ep pf Γ maj') :
    erSS Ep pf Γ (.recr η s ls l ps ms mins is maj) = erSS Ep pf Γ (.recr η s ls l ps ms mins' is maj') := by
  simp only [erSS, boxIf, hpf, hm, hj]

end NaturalModel.Struct3.ListProp

namespace NaturalModel.Struct3.PropAxRun

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof EraseProof.Test.NV1
open NaturalModel.Struct3 (InFrag Uses)

theorem instQP_typed : E5[.nil] ⊢ ListProp.instQP : decT QF := ctorD_typed .nil 1 QF_typed hpxB_typed

theorem tDQP_typed : E5[.nil] ⊢ ListProp.tDQP : mB ηB5 := by
  have hres : E5[.nil] ⊢ Inductive.motiveResult ((fun _ => motB) 0) Fin.elim0
      (ListProp.instQP : Expr ζ5 0 0) : .sort l1 := by
    simp only [Inductive.motiveResult, Expr.apps_zero]
    exact (motB_beta instQP_typed).left
  have h := Defeq.recrDF (E := E5) (Γ := .nil) (η := ηD5) (s := 0) (ls := Fin.elim0)
    (l := l1) (ps₁ := ![QF]) (ps₂ := ![QF])
    (ms₁ := fun _ => motB) (ms₂ := fun _ => motB) (mins₁ := fun _ c => minD c)
    (mins₂ := fun _ c => minD c) (is₁ := Fin.elim0) (is₂ := Fin.elim0) (maj₁ := ListProp.instQP)
    (maj₂ := ListProp.instQP) recAllowedD (decPs QF_typed) ?_ ?_ (fun i => Fin.elim0 i) instQP_typed hres
  · simp only [Inductive.motiveResult, Expr.apps_zero] at h
    exact Defeq.defeqDF (motB_beta instQP_typed) h
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _; rw [motiveType_D]; exact motB_typed
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    exact .defeqDF (minTyD_defeq c).symm (minD_typed c)

theorem hpxB_frag : InFrag hpxB := by
  refine ⟨⟨fun f => f.elim0, fun f => f.elim0⟩, ⟨⟨trivial, trivial⟩, trivial⟩, ?_⟩
  refine ⟨fun f => ?_, fun f => f.elim0⟩
  fin_cases f <;> exact ⟨fun f => f.elim0, fun f => f.elim0⟩

theorem tDQP_frag : InFrag ListProp.tDQP := by
  refine ⟨fun s c => ?_, ?_⟩
  · fin_cases c
    · show InFrag (minD 0); exact ⟨fun f => f.elim0, fun f => f.elim0⟩
    · show InFrag (minD 1); exact ⟨fun f => f.elim0, fun f => f.elim0⟩
  · refine ⟨fun f => ?_, fun f => f.elim0⟩
    fin_cases f
    exact hpxB_frag

end NaturalModel.Struct3.PropAxRun

namespace NaturalModel.Struct3.ListProp

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 (Uses InFrag erS erSS erSS_eq pfL pfL_ok boxIf)
open EraseProof.Test.NV1 (mB mT)
open CaseTrees.Rec (listSig listT nilT)
open NaturalModel.Struct3.PropAxRun (ζ5 ηB5 hpxB hpxB_typed instQQ QF QF_typed reflF_typed tDQP_typed
  tDQP_frag)

theorem erSS_of_pf {ζ : Sigs} {Ep : NaturalModel.SetModel.Real.ErParams ζ}
    {pf : NaturalModel.Struct3.ProofOracle ζ} {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {e : Expr ζ 0 n}
    (h : pf Γ e = true) : erSS Ep pf Γ e = .box := by
  cases e <;> simp [erSS, boxIf, h]

theorem tDQP7_typed : F7[.nil] ⊢ tDQP7 : mB ηB7 := by
  have h := Defeq.map pre57 tDQP_typed
  have e1 : (mB ηB5 : Expr ζ5 0 0).map pre57.sigs = mB ηB7 := by
    unfold mB
    rw [Expr.map]
    congr 1 <;> funext i <;> exact i.elim0
  rw [e1] at h
  exact h

theorem tLQP_typed : F7[.nil] ⊢ tLQP : mB ηB7 := by
  obtain ⟨l, hdf⟩ := minC_defeq
  have hP : F7[.nil] ⊢ (P7 : Expr ζ7 0 0) : .forallE (listT ηL7 A7) (.sort (.succ .zero)) := P7_typed
  have hmins : ∀ s c, F7[.nil] ⊢ minsLQP s c :
      (F7.get ηL7).block.caseFnType ηL7 Fin.elim0 ![A7] (fun _ => P7) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ =>
      show F7[.nil] ⊢ tDQP7 : (F7.get ηL7).block.caseFnType ηL7 Fin.elim0 ![A7] (fun _ => P7) 0 0
      rw [hl7, CaseTrees.Rec.caseFnTypeL_nil]
      exact .defeqDF (motL_beta (CaseTrees.Rec.nilT_typed hl7 hA7)).symm tDQP7_typed
    | ⟨1, _⟩ =>
      show F7[.nil] ⊢ minC : (F7.get ηL7).block.caseFnType ηL7 Fin.elim0 ![A7] (fun _ => P7) 0 1
      exact .defeqDF hdf.symm minC_typed
  have hres : F7[.nil] ⊢ Inductive.motiveResult P7 Fin.elim0 (two7 : Expr ζ7 0 0) :
      .sort (.succ .zero) :=
    Defeq.appDF (CaseTrees.Rec.listT_typed hl7 hA7) .sortDF hP two7_typed .sortDF
  have h := Defeq.recrDF (ps₂ := ![A7]) (is₂ := Fin.elim0) (CaseTrees.Rec.recAllowedL hl7 _)
    (CaseTrees.Rec.listPs_typed hl7 hA7) (CaseTrees.Rec.listMs_typed hl7 hP) hmins
    (fun i => i.elim0) two7_typed hres
  exact .defeqDF (motL_beta two7_typed) h

theorem tLQP_frag : InFrag tLQP := by
  refine ⟨fun s c => ?_, two7_frag⟩
  obtain rfl : s = 0 := Subsingleton.elim _ _
  match c with
  | ⟨0, _⟩ => exact (inFrag_map pre57.sigs tDQP).2 tDQP_frag
  | ⟨1, _⟩ => exact trivial

theorem uses_tLQP : Uses (pfL F7) AF Ctx.nil tLQP :=
  uses_all _ AF (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) _ _

/-- **The erasure of `tLQP` (with `propext`) is that of `tLQ`**: they differ in one proof, `hpx`'s
value against `rfl`, which both erase to `□` (`pfL_ok` with the typing of `hpxB`). -/
theorem erSS_tLQP : erSS EmitTLP.EpT7 (pfL F7) Ctx.nil tLQP = erSS EmitTLP.EpT7 (pfL F7) Ctx.nil tLQ := by
  have h1 := Defeq.map pre57 hpxB_typed
  have h2 := Defeq.map pre57 (QF_typed (Γ := (Ctx.nil : Metalean.Ctx ζ5 0 0 0)))
  have hp : pfL F7 Ctx.nil (hpxB.map pre57.sigs) = true := ((pfL_ok wf7) Ctx.nil _ _ .zero .nil h1 h2).2 rfl
  have hr1 := Defeq.map pre57 (reflF_typed (Γ := (Ctx.nil : Metalean.Ctx ζ5 0 0 0)))
  have hq : pfL F7 Ctx.nil ((PropAxRun.reflF : Expr ζ5 0 0).map pre57.sigs) = true :=
    ((pfL_ok wf7) Ctx.nil _ _ .zero .nil hr1 h2).2 rfl
  have eI1 : instQP.map pre57.sigs = Expr.ctor _ _ _ _ _ _ _ := rfl
  have eI2 : instQQ.map pre57.sigs = Expr.ctor _ _ _ _ _ _ _ := rfl
  have hI : erSS EmitTLP.EpT7 (pfL F7) Ctx.nil (instQP.map pre57.sigs) =
      erSS EmitTLP.EpT7 (pfL F7) Ctx.nil (instQQ.map pre57.sigs) := by
    rw [eI1, eI2]
    refine erSS_ctor_eq ?_ (fun f => ?_)
    swap
    · fin_cases f
      show erSS _ _ _ (hpxB.map pre57.sigs) = erSS _ _ _ ((PropAxRun.reflF : Expr ζ5 0 0).map pre57.sigs)
      rw [erSS_of_pf hp, erSS_of_pf hq]
    rw [← eI1, ← eI2]
    have a : pfL F7 Ctx.nil (instQP.map pre57.sigs) = false := by decide +kernel
    have b : pfL F7 Ctx.nil (instQQ.map pre57.sigs) = false := by decide +kernel
    rw [a, b]
  have eD1 : tDQP7 = Expr.recr _ _ _ _ _ _ _ _ (instQP.map pre57.sigs) := rfl
  have eD2 : tDQ7 = Expr.recr _ _ _ _ _ _ _ _ (instQQ.map pre57.sigs) := rfl
  have hD : erSS EmitTLP.EpT7 (pfL F7) Ctx.nil tDQP7 = erSS EmitTLP.EpT7 (pfL F7) Ctx.nil tDQ7 := by
    rw [eD1, eD2]
    refine erSS_recr_eq ?_ (fun _ _ => rfl) hI
    rw [← eD1, ← eD2]
    have a : pfL F7 Ctx.nil tDQP7 = false := by decide +kernel
    have b : pfL F7 Ctx.nil tDQ7 = false := by decide +kernel
    rw [a, b]
  unfold tLQP tLQ
  refine erSS_recr_eq ?_ (fun s c => ?_) rfl
  · have a : pfL F7 Ctx.nil tLQP = false := by decide +kernel
    have b : pfL F7 Ctx.nil tLQ = false := by decide +kernel
    unfold tLQP at a; unfold tLQ at b
    rw [a, b]
  · obtain rfl : s = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ => exact hD
    | ⟨1, _⟩ => rfl

end NaturalModel.Struct3.ListProp

namespace NaturalModel.Struct3.EmitTLQ

open EraseProof
open Metalean Metalean.StructSemantics
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (Uses InFrag Allow erS erSS_eq pfL pfL_ok)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.ListProp
open EraseProof.Test.NV1 (mT iidB)

/-- **The α-check with `propext` in the term**: `tLQP` (`hpx`'s value `(fun _ => rfl) (propext
P Q h)`) has the erasure of `tLQ` (`erSS_tLQP`), so `alphaQ` applies. -/
theorem alphaQP : Anon.an ListRun2.eL = Anon.an (ParBox.ap npQ (erS EmitTLP.EpT7 (pfL F7) Ctx.nil tLQP)) := by
  rw [← erSS_eq EmitTLP.EpT7 (pfL F7) tLQP .nil tLQP_frag, erSS_tLQP,
    erSS_eq EmitTLP.EpT7 (pfL F7) tLQ .nil tLQ_frag]
  exact alphaQ

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **Joint non-vacuity at `tLQ` with `propext` in the term**: the kernel-checked run of
the eraser (`ListRun2.hrun`) and `⟦tLQP⟧ = ⟦B.t⟧`, where `tLQP` carries `hpx`'s value
`(fun _ => rfl) (propext P Q h)`. -/
theorem vdecide_tLQP_emitted :
    Erasure.eraseEntry ListRun2.view ListRun2.cfg ListRun2.e =
        pure (.untyped lenvPQ (some ListRun2.eL), []) ∧
    den F7 (MR hm hi ρQ) (HQ7 hm hi) ν0 Ctx.nil tLQP Fin.elim0 =
      den F7 (MR hm hi ρQ) (HQ7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  ⟨ListRun2.hrun,
    EmitAlpha.vdecide_alpha_par hm hi lokQ bEnvQ (asmQ hm hi) AF npQ (ρE := ρEQ) rfl hlenvQ
      tLQP_typed tLQP_frag uses_tLQP
      (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρQ wf7 (HSQ hm hi) hb7
        (wL_B hm hi lokQ _ _) (fun _ _ _ _ _ _ => rfl))
      alphaQP tbQ_eval⟩

/-- `vdecide_tLQP_emitted` in the tower of Metalean's inaccessibles. -/
theorem vdecide_tLQP_emitted_metalean :
    Erasure.eraseEntry ListRun2.view ListRun2.cfg ListRun2.e =
        pure (.untyped lenvPQ (some ListRun2.eL), []) ∧
    den F7 (MR Cardinal.inaccessible_strictMono.{u} Cardinal.inaccessible_isInaccessible ρQ)
        (HQ7 Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil tLQP
        Fin.elim0 =
      den F7 (MR Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible ρQ)
        (HQ7 Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil
        (mT ηB7) Fin.elim0 :=
  vdecide_tLQP_emitted Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible




/-- **`EntryCheck.vdecide_entry` on `ListRun2.e`**: the run of the eraser, the run of the emitted main
term and the bridge (the α branch: the emitted main term is the erasure `erS` up to binder names and parameter boxes) are one kernel evaluation of `entryCheck`. -/
theorem vdecide_tLQ_entry :
    (∃ lenvE tb inl, Erasure.eraseEntry ListRun2.view ListRun2.cfg ListRun2.e = pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρQ.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den F7 (MR hm hi ρQ) (HQ7 hm hi) ν0 Ctx.nil tLQ Fin.elim0 =
      den F7 (MR hm hi ρQ) (HQ7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  EntryCheck.vdecide_entry hm hi lokQ bEnvQ (asmQ hm hi) AF npQ tLQ_typed tLQ_frag uses_tLQ
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρQ wf7 (HSQ hm hi) hb7
      (wL_B hm hi lokQ _ _) (fun _ _ _ _ _ _ => rfl))
    (NaturalModel.Struct3.erSS_eq _ _ _ _ tLQ_frag).symm 1000 (by decide +kernel)

end NaturalModel.Struct3.EmitTLQ
