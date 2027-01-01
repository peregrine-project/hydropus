import NaturalModel.Struct3.EmitTLP

set_option autoImplicit false

/-!
# A definition erased to a λ□ constant: `tLP` as `def dLP`

`#erase dLP` for `noncomputable def dLP : B := ⟨tLP's source⟩` prints the declaration
`dLP := tbE` (a `ConstantDecl`, before `EmitTLP`'s `lenvE`) and the main term `tConst dLP`. The
meta-theorem is applied over the same declarations without parameters (`lenvT8`, with the
constant's body the erasure of `tLP`), `F8 = F7` followed by `d := tLP` (erased to the λ□
constant): `asmT8`. `vdecide_alpha_parA` (`vdecide_alpha_par` with the declarations equal up to
binder names, `mapLenvA`) gives `vdecide_dLP_emitted`, with the kernel-checked α-check of the
main term (`alpha8`), of the declarations (`hlenvA8`, from `EmitTLP.alphaT`) and the kernel run.
-/

namespace NaturalModel.Struct3.EmitDefK

open EraseProof
open Metalean Metalean.StructSemantics
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (Uses InFrag Allow erS erSS_eq pfL pfL_ok erS_closed real_fundamentalX
  canonPf_ok uses_agree erS_agree)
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
open NaturalModel.Struct3.EmitTLP
open EraseProof.Test.NV1 (bSig bBlock mT mB iidB)
open EraseProof.Test.NVL (nBlock nBlock_wf)
open CaseTrees.Rec (listBlock)
open Metalean.ClassicalEnv

/-! ## The α-check with declarations equal up to binder names -/

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **`vdecide_alpha_par` with the declarations equal up to binder names** (`mapLenvA`): the
bodies of λ□ constants may differ in binder names. -/
theorem vdecide_alpha_parA {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : Allow ζ) (np : Kername → Nat) {ρE : RParams} (hfl : ρE.fl = ρ.fl)
    (hlenv : Anon.mapLenvA ρE.lenv = Anon.mapLenvA (ParBox.mapLenv np ρ.lenv)) {tb : LBTerm}
    {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {i : InductiveId} {c : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct i c List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (halpha : Anon.an tb = Anon.an (ParBox.ap np (erS Ep (pfL E) Ctx.nil t)))
    (hev : Ev ρE tb (.construct i c List.nil))
    (hplE : NaturalModel.SetModel.Real.Plain ρE := by plain) :
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  have h := hA.inv hm hi hL hB
  have hE := h.1
  have HS := headSound_of_ok h.1 (h.2.1.ok h.1) ν0
  have OC := openCasesX_asm hm hi hL hB hA A
  have hu' := (uses_agree hE (pfL_ok hE) (canonPf_ok hE) A t .nil hty hfr).1 hu
  have C := ((real_fundamentalX hE HS (canonPf_ok hE) h.2.2.1 OC hty) .nil).1 hu' Fin.elim0
    List.nil rfl
  obtain ⟨w, hw⟩ := C.1
  have hw' : Ev ρ (erS Ep (pfL E) Ctx.nil t) w := by
    rw [erS_agree hE (pfL_ok hE) (canonPf_ok hE) Ep t .nil hty hfr]
    exact hw
  have hfb : ρ.fl.with_constructor_as_block = false := by rw [hB.fl]; rfl
  have a1 := Anon.an_eval hfb (ParBox.ap_eval (np := np) hfb (hB.plain.ev ▸ hw'))
  have hev' : LBEval ρ.fl ρE.lenv tb (.construct i c List.nil) := by
    have := hev
    rw [hplE.ev, hfl] at this
    exact this
  have a2 := Anon.an_eval hfb hev'
  rw [halpha, hlenv] at a2
  have e := Test.LBEval.deterministic a1 a2
  have hwv : w = .construct i c List.nil := EmitAlpha.ap_an_eq_ctor_nil np (by rw [e]; rfl)
  subst hwv
  exact vdecide_asm hm hi hL hB hA A (pfL_ok hE) hty hfr hu hfo hw'

/-! ## Terms without free variables -/

mutual
def noFV : LBTerm → Bool
  | .fvar _ => false
  | .lambda _ b => noFV b
  | .letIn _ b b' => noFV b && noFV b'
  | .app u v => noFV u && noFV v
  | .construct _ _ args => noFVL args
  | .case _ c brs => noFV c && noFVB brs
  | .proj _ c => noFV c
  | .fix defs _ => noFVD defs
  | _ => true
def noFVL : List LBTerm → Bool
  | [] => true
  | a :: as => noFV a && noFVL as
def noFVB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => noFV b && noFVB bs
def noFVD : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => noFV b && noFVD ds
end

mutual
theorem noFV_sound (x : Lean.FVarId) : ∀ (t : LBTerm), noFV t = true → hasFVar x t = false
  | .box, _ | .bvar _, _ | .const _, _ | .prim _, _ => rfl
  | .fvar _, h => by simp [noFV] at h
  | .lambda _ b, h => by simp only [noFV] at h; simp only [hasFVar, noFV_sound x b h]
  | .letIn _ b b', h => by
    simp only [noFV, Bool.and_eq_true] at h
    simp only [hasFVar, noFV_sound x b h.1, noFV_sound x b' h.2, Bool.or_false]
  | .app u v, h => by
    simp only [noFV, Bool.and_eq_true] at h
    simp only [hasFVar, noFV_sound x u h.1, noFV_sound x v h.2, Bool.or_false]
  | .construct _ _ args, h => by simp only [noFV] at h; simp only [hasFVar, noFVL_sound x args h]
  | .case _ c brs, h => by
    simp only [noFV, Bool.and_eq_true] at h
    simp only [hasFVar, noFV_sound x c h.1, noFVB_sound x brs h.2, Bool.or_false]
  | .proj _ c, h => by simp only [noFV] at h; simp only [hasFVar, noFV_sound x c h]
  | .fix defs _, h => by simp only [noFV] at h; simp only [hasFVar, noFVD_sound x defs h]
theorem noFVL_sound (x : Lean.FVarId) : ∀ (as : List LBTerm), noFVL as = true → hasFVarL x as = false
  | [], _ => rfl
  | a :: as, h => by
    simp only [noFVL, Bool.and_eq_true] at h
    simp only [hasFVarL, noFV_sound x a h.1, noFVL_sound x as h.2, Bool.or_false]
theorem noFVB_sound (x : Lean.FVarId) : ∀ (bs : List (List BinderName × LBTerm)), noFVB bs = true →
    hasFVarB x bs = false
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [noFVB, Bool.and_eq_true] at h
    simp only [hasFVarB, noFV_sound x b h.1, noFVB_sound x bs h.2, Bool.or_false]
theorem noFVD_sound (x : Lean.FVarId) : ∀ (ds : List (@FixDef LBTerm)), noFVD ds = true →
    hasFVarD x ds = false
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noFVD, Bool.and_eq_true] at h
    simp only [hasFVarD, noFV_sound x b h.1, noFVD_sound x ds h.2, Bool.or_false]
end

/-! ## The declarations with the constant `dLP` -/

def knD : Kername := knE "dLP"

theorem hcT7 : EpT7.Closed :=
  EpSnocC_closed hcT6 (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
    (fun _ K xs m hxs hm => recEncE_closed `List `t cnL fnL hfnL misL K xs m hxs hm)

/-- The declarations: `dLP` defined as the erasure `erS` of `tLP`, then `lenvT`. -/
noncomputable def lenvT8 : GlobalDeclarations :=
  (knD, .constantDecl ⟨some (erS EpT7 (pfL F7) Ctx.nil tLP)⟩) :: lenvT

/-- **The declarations `#erase dLP` prints** (transcribed): `dLP := tbE`, then `lenvE`. -/
def lenvE8 : GlobalDeclarations := (knD, .constantDecl ⟨some tbE⟩) :: lenvE

noncomputable def ρT8 : RParams := ⟨defaultFlags, lenvT8, fun _ _ => .box, fun _ _ => .box⟩
def ρE8 : RParams := ⟨defaultFlags, lenvE8, fun _ _ => .box, fun _ _ => .box⟩

theorem gDT8 : GEnvC ρT8 iidDecE 2 (fun c => (fun _ => 1) c + (fun _ => 0) c) :=
  ⟨⟨rfl, "Dec", ![ "Dec.isFalse", "Dec.isTrue"], rfl⟩⟩
theorem gNT8 : GEnvC ρT8 iidNatE 2 (fun c => (fun _ => 0) c + c.val) :=
  ⟨⟨rfl, "Nat", ![ "Nat.zero", "Nat.succ"], rfl⟩⟩
theorem gLT8 : GEnvC ρT8 iidListE 2 (fun c => c.val + c.val) :=
  ⟨⟨rfl, "List", ![ "List.nil", "List.cons"], rfl⟩⟩
theorem bEnvT8 : BEnv ρT8 := ⟨rfl, rfl, rfl⟩

def bDT8 : GBlk ρT8 where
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
  genv := gDT8
  I := decBlock

def bNT8 : GBlk ρT8 where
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
  genv := gNT8
  I := castI eN nBlock

def bLT8 : GBlk ρT8 where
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
  genv := gLT8
  I := castI eL listBlock

def LT8 : List (GBlk ρT8) := [bDT8, bNT8, bLT8]

theorem lokT8 : LOK LT8 where
  pw := by
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩⟩
    all_goals
      intro a ha h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> (have := congrArg slen h; simp [slen, bDT8, bNT8, bLT8] at this)
  neB := by
    simp only [LT8, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl)
    exacts [decSig_ne, nSigX_ne_bSig, listSigX_ne]


theorem lenvClosedT8 : LenvClosed ρT8.lenv := by
  intro kn cb b h
  unfold lookupConst at h
  split at h
  · rename_i heq
    have hm := List.mem_of_find?_eq_some heq
    simp only [ρT8, lenvT8, List.mem_cons] at hm
    rcases hm with hm | hm
    · obtain ⟨-, h2⟩ := Prod.mk.inj hm
      injection h2 with h2
      subst h2
      injection h with h
      subst h
      intro hb
      injection hb with hb
      subst hb
      refine ⟨erS_closed hcT7 Ctx.nil tLP, fun x => noFV_sound x _ ?_⟩
      rw [← erSS_eq EpT7 (pfL F7) tLP .nil tLP_frag]
      decide +kernel
    · simp [lenvT] at hm
  · cases h

theorem hevEqT8 (s : Fin Eq.sig.nsorts) (xs : List LBTerm)
    (hl : xs.length = NT Eq.sig.nsorts Eq.sig.nctors) (hxs : ∀ x ∈ xs, closedn 0 x = true) (r : LBTerm)
    (h : Ev ρT8 (RSv Eq.sig.nctors (flT Eq.sig.nctors) (fun i => (ctorT Eq.sig i).nfields)
      (fun i => (ctorT Eq.sig i).nrecFields) (fun i => (ctorT Eq.sig i).recursiveArity)
      (fun i => (ctorT Eq.sig i).recursiveTarget) (Eq.sig.nsorts + 1) s xs) r) :
    Ev ρT8 (encS `Eq bsEqT iidEqE miEq xs .box) r := by
  have hl1 : xs.length = 1 := hl
  match xs, hl1, hxs with
  | [], h1, _ => exact absurd h1 (by simp)
  | _ :: _ :: _, h1, _ => exact absurd h1 (by simp)
  | x :: List.nil, _, hxs =>
    have hs : s = ⟨0, by decide⟩ := Fin.ext (by
      have h1 : Eq.sig.nsorts = 1 := rfl
      have := s.isLt; omega)
    subst hs
    have hx : Ev ρT8 x r := h
    have hxc := hxs x List.mem_cons_self
    have hrc : closedn 0 r = true :=
      NaturalModel.EraseSim2.LBEval.closed lenvClosedT8 rfl hx hxc
    exact SubEnc.ev_encS `Eq bsEqT iidEqE miEq rfl (by simp [bsEqT]) rfl hxc hx hrc rfl (.atom rfl) rfl
      (.atom rfl) (LBEval.idem hx)


noncomputable abbrev HT18 : HeadSem (Sigs.nil.snoc (.inductive bSig)) (MR hm hi ρT8) :=
  (HeadSem.trivial .nil _).snoc ((IndL hm hi LT8).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HT28 : HeadSem PropAxRun.ζ2 (MR hm hi ρT8) :=
  (HT18 hm hi).snoc ((IndL hm hi LT8).sem SK.IB.EB (HT18 hm hi) decBlock)
noncomputable abbrev HT38 : HeadSem PropAxRun.ζ3 (MR hm hi ρT8) :=
  (HT28 hm hi).snoc ((IndL hm hi LT8).sem PropAxRun.E2 (HT28 hm hi) Eq.block)
noncomputable abbrev HT48 : HeadSem PropAxRun.ζ4 (MR hm hi ρT8) :=
  (HT38 hm hi).snoc ((IndL hm hi LT8).sem PropAxRun.E3 (HT38 hm hi) Iff.block)
noncomputable abbrev HT58 : HeadSem ζ5 (MR hm hi ρT8) :=
  (HT48 hm hi).snoc (sig := .const .axiom 0) fun _ => none
noncomputable abbrev HT68 : HeadSem ζ6 (MR hm hi ρT8) :=
  (HT58 hm hi).snoc ((IndL hm hi LT8).sem E5 (HT58 hm hi) nBlock)
noncomputable abbrev HT78 : HeadSem ζ7 (MR hm hi ρT8) :=
  (HT68 hm hi).snoc ((IndL hm hi LT8).sem F6 (HT68 hm hi) listBlock)


theorem asmT7_8 : Asm hm hi LT8 F7 (HT78 hm hi) EpT7 := by
  have a1 : Asm hm hi LT8 SK.IB.EB (HT18 hm hi) (EpSnocB Ep0) :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  have a2 : Asm hm hi LT8 PropAxRun.E2 (HT28 hm hi) EpT2 :=
    EmitRec.Asm.snocE hm hi bDT8 (by simp [LT8]) (fun _ i => i.elim0) a1
      (EpSnocB_closed (closed_nil Ep0)) rfl decBlock rfl (decBlock_wf _) (fun _ => 0) (fun _ => rfl)
      (law1 2) (fun _ c => c) (fun _ _ => rfl) `Dec `t cnD fnD hfnD misD
  have a3 : Asm hm hi LT8 PropAxRun.E3 (HT38 hm hi) EpT3 :=
    .subR a2 Eq.block eq_subsingleton rfl (fun _ _ f => Fin.elim0 f) (Eq.wf _)
      (erExtendsP_EpSnocC _ _ _) hcT3
      (fun _ xs _ σ hσ => by
        show substl σ (encS _ _ _ _ xs .box) = encS _ _ _ _ _ .box
        rw [substl_encS `Eq bsEqT iidEqE miEq rfl (by simp [bsEqT]) xs .box σ hσ,
          NaturalModel.SetModel.Real.substl_closed _ _ rfl]) hevEqT8
  have a4 : Asm hm hi LT8 PropAxRun.E4 (HT48 hm hi) EpT4 :=
    a3.snocS hm hi hcT3 Iff.block iff_subsingleton rfl
      (fun _ c f => by fin_cases c; fin_cases f <;> rfl) (Iff.wf _)
  have a5 : Asm hm hi LT8 E5 (HT58 hm hi) EpT5 := a4.propext PropAxRun.heq4 PropAxRun.hiff4
  have a6 : Asm hm hi LT8 F6 (HT68 hm hi) EpT6 :=
    EmitRec.Asm.snocE hm hi bNT8 (by simp [LT8]) (fun _ _ => rfl) a5 hcT5 eN nBlock rfl (nBlock_wf _)
      (fun _ => 0) (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)
      `Nat `t cnN fnN hfnN misN
  exact EmitRec.Asm.snocE hm hi bLT8 (by simp [LT8]) (fun _ _ => rfl) a6 hcT6 eL listBlock rfl
    (SK.LB.listBlock_wf _) (fun _ => 0) (castI_level eL listBlock (fun _ => rfl)) (law1 2)
    (fun _ c => c) (fun _ _ => rfl) `List `t cnL fnL hfnL misL



/-! ## The definition `d := tLP` and the program `d` -/

noncomputable abbrev HT8 : HeadSem (ζ7.snoc (.const .def 0)) (MR hm hi ρT8) :=
  (HT78 hm hi).snoc (defSem F7 (MR hm hi ρT8) (HT78 hm hi) tLP)

noncomputable abbrev EpT8 : ErParams (ζ7.snoc (.const .def 0)) :=
  EpSnoc (sig := .const .def 0) EpT7 (.const knD)

/-- **`F8` with `d := tLP` erased to the λ□ constant `dLP`** (`Asm.defnK`). -/
theorem asmT8 : Asm hm hi LT8 F8 (HT8 hm hi) EpT8 :=
  (asmT7_8 hm hi).defnK wf8 tLP_frag AF uses_tLP knD rfl

abbrev ηB8 : Head (ζ7.snoc (.const .def 0)) (.inductive bSig) := ηB7.there

theorem hb8 : (F8.get ηB8).block = bBlock := by
  simp! [F8, F7, F6, E5, PropAxRun.E4, PropAxRun.E3, PropAxRun.E2, SK.IB.EB, Env.get, Entry.block]

/-- The program: the constant `d`. -/
def t8 : Expr (ζ7.snoc (.const .def 0)) 0 0 := .const .here Fin.elim0

theorem t8_typed : F8[.nil] ⊢ t8 : mB ηB8 :=
  EraseProof.Test.NV1.const_typed wf8 .here Fin.elim0 (by simp! [F8, Env.get, Entry.constType, mB])

def A8 : Allow (ζ7.snoc (.const .def 0)) := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

theorem uses8 : Uses (pfL F8) A8 Ctx.nil t8 :=
  ListProp.uses_all _ A8 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    _ _

/-- **The main term `#erase dLP` prints and the erasure `erS` of `d`**, up to binder names
(kernel). -/
theorem alpha8 : Anon.an (.const knD) = Anon.an (ParBox.ap npT (erS EpT8 (pfL F8) Ctx.nil t8)) := by
  have hT : F8[(Ctx.nil : Ctx (ζ7.snoc (.const .def 0)) 0 0 0)] ⊢ mB ηB8 : .sort (.succ .zero) :=
    EraseProof.Test.NV1.indB_typed hb8
  have hp : pfL F8 Ctx.nil t8 = false := by
    simpa using ((pfL_ok wf8) _ _ _ _ .nil t8_typed hT).not.2 (by simp)
  unfold t8 at hp ⊢
  rw [NaturalModel.Struct3.erS, NaturalModel.Struct3.boxIf_of_not hp]
  rfl

/-- **The declarations `#erase dLP` prints and those of `ρT8`, with the parameters, up to binder
names**: the body of `dLP` by `alphaT`, the inductives by `lenvE_eq`. -/
theorem hlenvA8 : Anon.mapLenvA ρE8.lenv = Anon.mapLenvA (ParBox.mapLenv npT ρT8.lenv) := by
  show Anon.mapLenvA lenvE8 = Anon.mapLenvA (ParBox.mapLenv npT lenvT8)
  unfold lenvE8 lenvT8
  rw [lenvE_eq]
  simp only [Anon.mapLenvA, ParBox.mapLenv, List.map_cons, Anon.mapDeclA, ParBox.mapDecl,
    Option.map_some]
  rw [alphaT]

/-- **The run of the emitted main term `tConst dLP`** (δ, then `tbE`; kernel). -/
theorem hev8 : Ev ρE8 (.const knD) (.construct iidB 1 List.nil) := by
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (eq_of_isCtorVal ?_)
  decide +kernel

theorem HST8 : HeadSound F8 (MR hm hi ρT8) (HT8 hm hi) ν0 :=
  have h := (asmT8 hm hi).inv hm hi lokT8 bEnvT8
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **The meta-theorem at the program `#erase dLP` emits**: a definition erased to a λ□
constant, whose body is the decision `tLP` (literal, list, `Dec`, `Eq.rec` over `propext`). -/
theorem vdecide_dLP_emitted :
    den F8 (MR hm hi ρT8) (HT8 hm hi) ν0 Ctx.nil t8 Fin.elim0 =
      den F8 (MR hm hi ρT8) (HT8 hm hi) ν0 Ctx.nil (mT ηB8) Fin.elim0 :=
  vdecide_alpha_parA hm hi lokT8 bEnvT8 (asmT8 hm hi) A8 npT (ρE := ρE8) rfl hlenvA8 t8_typed trivial
    uses8
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρT8 wf8 (HST8 hm hi) hb8
      (wL_B hm hi lokT8 _ _) (fun _ _ _ _ _ _ => rfl))
    alpha8 hev8

end NaturalModel.Struct3.EmitDefK
