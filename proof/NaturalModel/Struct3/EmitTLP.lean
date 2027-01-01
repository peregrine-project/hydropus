import NaturalModel.Struct3.SubEncInst
import NaturalModel.Struct3.ApRec

open Metalean.OldSet

set_option autoImplicit false

/-!
# The α-check against the program the eraser emits for `tLP`

`#erase` (`LeanToLambdaBox/Erasure/Command.lean`, a compiled run of the eraser) on the Lean
source of `tLP`

    List.rec (motive := fun _ => B)
      (@Dec.rec (B.f = B.f) (fun _ => B) (fun _ => B.f) (fun _ => B.t)
        (@Eq.rec Prop (B.t = B.t) (fun X _ => Dec X) (Dec.isTrue rfl) (B.f = B.f)
          (propext ⟨fun _ => rfl, fun _ => rfl⟩)))
      (fun (_a : Nat) (_t : List Nat) (ih : B) => ih) [nat_lit 2]

with `nat := .peano` prints the λ□ declarations `lenvE` (`Nat`, `Eq`, `B`, `Dec`, `List`) and the
main term `tbE`, transcribed here. The meta-theorem is instantiated over the same declarations without
parameters (`lenvT`, `lenvE = mapLenv npT lenvT`, `rfl`), with the eraser's names and recursor
encodings (`asmT`). `alphaT`: `an tbE = an (ap npT (erS EpT7 (pfL F7) .nil tLP))`, checked by the
kernel (`lbEqB`, `lbEqB_sound`). `vdecide_tLP_emitted`: `vdecide_alpha_par` at `tbE`, with the
kernel run of `tbE`. The run of the eraser itself is the compiled `#erase` (not a hypothesis of
the theorem; `vdecide_alpha_par` does not take it).
-/

namespace NaturalModel.Struct3.EmitTLP

open EraseProof

/-! ## A Boolean equality on λ□ terms -/

def bnEqB : BinderName → BinderName → Bool
  | .anon, .anon => true
  | .named s, .named t => s == t
  | _, _ => false

theorem bnEqB_sound : ∀ {a b : BinderName}, bnEqB a b = true → a = b
  | .anon, .anon, _ => rfl
  | .named s, .named t, h => by simp [bnEqB] at h; rw [h]
  | .anon, .named _, h => by simp [bnEqB] at h
  | .named _, .anon, h => by simp [bnEqB] at h

def bnsEqB : List BinderName → List BinderName → Bool
  | [], [] => true
  | a :: as, b :: bs => bnEqB a b && bnsEqB as bs
  | _, _ => false

theorem bnsEqB_sound : ∀ {as bs : List BinderName}, bnsEqB as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [bnsEqB, Bool.and_eq_true] at h
    rw [bnEqB_sound h.1, bnsEqB_sound h.2]
  | [], _ :: _, h => by simp [bnsEqB] at h
  | _ :: _, [], h => by simp [bnsEqB] at h

def iidEqB (i j : InductiveId) : Bool := i.mutualBlockName == j.mutualBlockName && i.idx == j.idx

theorem iidEqB_sound {i j : InductiveId} (h : iidEqB i j = true) : i = j := by
  obtain ⟨kn, n⟩ := i
  obtain ⟨kn', n'⟩ := j
  simp only [iidEqB, Bool.and_eq_true, beq_iff_eq] at h
  rw [ParBox.kername_eq_of_beq _ _ h.1, h.2]

mutual
def lbEqB : LBTerm → LBTerm → Bool
  | .box, .box => true
  | .bvar n, .bvar m => n == m
  | .lambda a b, .lambda a' b' => bnEqB a a' && lbEqB b b'
  | .letIn a b c, .letIn a' b' c' => bnEqB a a' && lbEqB b b' && lbEqB c c'
  | .app f a, .app f' a' => lbEqB f f' && lbEqB a a'
  | .const kn, .const kn' => kn == kn'
  | .construct i c as, .construct i' c' as' => iidEqB i i' && c == c' && lbsEqB as as'
  | .case (i, p) d bs, .case (i', p') d' bs' =>
    iidEqB i i' && p == p' && lbEqB d d' && brsEqB bs bs'
  | .fix ds n, .fix ds' n' => fixEqB ds ds' && n == n'
  | .proj p d, .proj p' d' => iidEqB p.indType p'.indType && p.paramCount == p'.paramCount &&
      p.fieldIdx == p'.fieldIdx && lbEqB d d'
  | _, _ => false
def lbsEqB : List LBTerm → List LBTerm → Bool
  | [], [] => true
  | a :: as, b :: bs => lbEqB a b && lbsEqB as bs
  | _, _ => false
def brsEqB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Bool
  | [], [] => true
  | (ns, a) :: as, (ns', b) :: bs => bnsEqB ns ns' && lbEqB a b && brsEqB as bs
  | _, _ => false
def fixEqB : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Bool
  | [], [] => true
  | ⟨nm, b, r⟩ :: ds, ⟨nm', b', r'⟩ :: ds' => bnEqB nm nm' && lbEqB b b' && r == r' && fixEqB ds ds'
  | _, _ => false
end

mutual
theorem lbEqB_sound : ∀ {a b : LBTerm}, lbEqB a b = true → a = b
  | .box, .box, _ => rfl
  | .bvar n, .bvar m, h => by simp [lbEqB] at h; rw [h]
  | .lambda x b, .lambda x' b', h => by
    simp only [lbEqB, Bool.and_eq_true] at h
    rw [bnEqB_sound h.1, lbEqB_sound h.2]
  | .letIn x b c, .letIn x' b' c', h => by
    simp only [lbEqB, Bool.and_eq_true] at h
    rw [bnEqB_sound h.1.1, lbEqB_sound h.1.2, lbEqB_sound h.2]
  | .app f a, .app f' a', h => by
    simp only [lbEqB, Bool.and_eq_true] at h
    rw [lbEqB_sound h.1, lbEqB_sound h.2]
  | .const kn, .const kn', h => by
    simp only [lbEqB] at h
    rw [ParBox.kername_eq_of_beq _ _ h]
  | .construct i c as, .construct i' c' as', h => by
    simp only [lbEqB, Bool.and_eq_true, beq_iff_eq] at h
    rw [iidEqB_sound h.1.1, h.1.2, lbsEqB_sound h.2]
  | .case (i, p) d bs, .case (i', p') d' bs', h => by
    simp only [lbEqB, Bool.and_eq_true, beq_iff_eq] at h
    rw [iidEqB_sound h.1.1.1, h.1.1.2, lbEqB_sound h.1.2, brsEqB_sound h.2]
  | .fix ds n, .fix ds' n', h => by
    simp only [lbEqB, Bool.and_eq_true, beq_iff_eq] at h
    rw [fixEqB_sound h.1, h.2]
  | .box, .bvar _, h | .box, .fvar _, h | .box, .lambda _ _, h | .box, .letIn _ _ _, h
  | .box, .app _ _, h | .box, .const _, h | .box, .construct _ _ _, h | .box, .case _ _ _, h
  | .box, .proj _ _, h | .box, .fix _ _, h | .box, .prim _, h => by simp [lbEqB] at h
  | .bvar _, .box, h | .bvar _, .fvar _, h | .bvar _, .lambda _ _, h | .bvar _, .letIn _ _ _, h
  | .bvar _, .app _ _, h | .bvar _, .const _, h | .bvar _, .construct _ _ _, h
  | .bvar _, .case _ _ _, h | .bvar _, .proj _ _, h | .bvar _, .fix _ _, h
  | .bvar _, .prim _, h => by simp [lbEqB] at h
  | .proj ⟨i, p, f⟩ d, .proj ⟨i', p', f'⟩ d', h => by
    simp only [lbEqB, Bool.and_eq_true, beq_iff_eq] at h
    rw [iidEqB_sound h.1.1.1, h.1.1.2, h.1.2, lbEqB_sound h.2]
  | .proj _ _, .box, h | .proj _ _, .bvar _, h | .proj _ _, .fvar _, h | .proj _ _, .lambda _ _, h
  | .proj _ _, .letIn _ _ _, h | .proj _ _, .app _ _, h | .proj _ _, .const _, h
  | .proj _ _, .construct _ _ _, h | .proj _ _, .case _ _ _, h | .proj _ _, .fix _ _, h
  | .proj _ _, .prim _, h => by simp [lbEqB] at h
  | .fvar _, _, h | .prim _, _, h => by cases ‹LBTerm› <;> simp [lbEqB] at h
  | .lambda _ _, .box, h | .lambda _ _, .bvar _, h | .lambda _ _, .fvar _, h
  | .lambda _ _, .letIn _ _ _, h | .lambda _ _, .app _ _, h | .lambda _ _, .const _, h
  | .lambda _ _, .construct _ _ _, h | .lambda _ _, .case _ _ _, h | .lambda _ _, .proj _ _, h
  | .lambda _ _, .fix _ _, h | .lambda _ _, .prim _, h => by simp [lbEqB] at h
  | .letIn _ _ _, .box, h | .letIn _ _ _, .bvar _, h | .letIn _ _ _, .fvar _, h
  | .letIn _ _ _, .lambda _ _, h | .letIn _ _ _, .app _ _, h | .letIn _ _ _, .const _, h
  | .letIn _ _ _, .construct _ _ _, h | .letIn _ _ _, .case _ _ _, h | .letIn _ _ _, .proj _ _, h
  | .letIn _ _ _, .fix _ _, h | .letIn _ _ _, .prim _, h => by simp [lbEqB] at h
  | .app _ _, .box, h | .app _ _, .bvar _, h | .app _ _, .fvar _, h | .app _ _, .lambda _ _, h
  | .app _ _, .letIn _ _ _, h | .app _ _, .const _, h | .app _ _, .construct _ _ _, h
  | .app _ _, .case _ _ _, h | .app _ _, .proj _ _, h | .app _ _, .fix _ _, h
  | .app _ _, .prim _, h => by simp [lbEqB] at h
  | .const _, .box, h | .const _, .bvar _, h | .const _, .fvar _, h | .const _, .lambda _ _, h
  | .const _, .letIn _ _ _, h | .const _, .app _ _, h | .const _, .construct _ _ _, h
  | .const _, .case _ _ _, h | .const _, .proj _ _, h | .const _, .fix _ _, h
  | .const _, .prim _, h => by simp [lbEqB] at h
  | .construct _ _ _, .box, h | .construct _ _ _, .bvar _, h | .construct _ _ _, .fvar _, h
  | .construct _ _ _, .lambda _ _, h | .construct _ _ _, .letIn _ _ _, h
  | .construct _ _ _, .app _ _, h | .construct _ _ _, .const _, h
  | .construct _ _ _, .case _ _ _, h | .construct _ _ _, .proj _ _, h
  | .construct _ _ _, .fix _ _, h | .construct _ _ _, .prim _, h => by simp [lbEqB] at h
  | .case _ _ _, .box, h | .case _ _ _, .bvar _, h | .case _ _ _, .fvar _, h
  | .case _ _ _, .lambda _ _, h | .case _ _ _, .letIn _ _ _, h | .case _ _ _, .app _ _, h
  | .case _ _ _, .const _, h | .case _ _ _, .construct _ _ _, h | .case _ _ _, .proj _ _, h
  | .case _ _ _, .fix _ _, h | .case _ _ _, .prim _, h => by simp [lbEqB] at h
  | .fix _ _, .box, h | .fix _ _, .bvar _, h | .fix _ _, .fvar _, h | .fix _ _, .lambda _ _, h
  | .fix _ _, .letIn _ _ _, h | .fix _ _, .app _ _, h | .fix _ _, .const _, h
  | .fix _ _, .construct _ _ _, h | .fix _ _, .case _ _ _, h | .fix _ _, .proj _ _, h
  | .fix _ _, .prim _, h => by simp [lbEqB] at h
theorem lbsEqB_sound : ∀ {as bs : List LBTerm}, lbsEqB as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [lbsEqB, Bool.and_eq_true] at h
    rw [lbEqB_sound h.1, lbsEqB_sound h.2]
  | [], _ :: _, h => by simp [lbsEqB] at h
  | _ :: _, [], h => by simp [lbsEqB] at h
theorem brsEqB_sound : ∀ {as bs : List (List BinderName × LBTerm)}, brsEqB as bs = true → as = bs
  | [], [], _ => rfl
  | (ns, a) :: as, (ns', b) :: bs, h => by
    simp only [brsEqB, Bool.and_eq_true] at h
    rw [bnsEqB_sound h.1.1, lbEqB_sound h.1.2, brsEqB_sound h.2]
  | [], _ :: _, h => by simp [brsEqB] at h
  | _ :: _, [], h => by simp [brsEqB] at h
theorem fixEqB_sound : ∀ {as bs : List (@FixDef LBTerm)}, fixEqB as bs = true → as = bs
  | [], [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, ⟨nm', b', r'⟩ :: ds', h => by
    simp only [fixEqB, Bool.and_eq_true, beq_iff_eq] at h
    rw [bnEqB_sound h.1.1.1, lbEqB_sound h.1.1.2, h.1.2, fixEqB_sound h.2]
  | [], _ :: _, h => by simp [fixEqB] at h
  | _ :: _, [], h => by simp [fixEqB] at h
end

/-! ## The declarations and the main term the eraser emits for `tLP` -/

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
open EraseProof.Test.NV1 (bSig bBlock mT iidB)
open EraseProof.Test.NVL (nBlock nBlock_wf)
open CaseTrees.Rec (listBlock)
open Metalean.ClassicalEnv

def knE (s : String) : Kername := ⟨.MPfile [], s⟩
def iidNatE : InductiveId := ⟨knE "Nat", 0⟩
def iidEqE : InductiveId := ⟨knE "Eq", 0⟩
def iidDecE : InductiveId := ⟨knE "Dec", 0⟩
def iidListE : InductiveId := ⟨knE "List", 0⟩

def bodyNatE : OneInductiveBody :=
  bodyGN "Nat" 2 ![ "Nat.zero", "Nat.succ"] (fun c => (fun _ => 0) c + c.val)
def bodyEqE : OneInductiveBody :=
  { name := "Eq", propositional := true, ctors := ⟨"Eq.refl", 0⟩ :: List.nil, projs := List.nil }
def bodyDecE : OneInductiveBody :=
  bodyGN "Dec" 2 ![ "Dec.isFalse", "Dec.isTrue"] (fun c => (fun _ => 1) c + (fun _ => 0) c)
def bodyListE : OneInductiveBody :=
  bodyGN "List" 2 ![ "List.nil", "List.cons"] (fun c => c.val + c.val)

/-- The λ□ declarations the eraser emits, without parameters. -/
def lenvT : GlobalDeclarations :=
  (knE "Nat", .inductiveDecl ⟨.finite, 0, bodyNatE :: List.nil⟩) ::
  (knE "Eq", .inductiveDecl ⟨.finite, 0, bodyEqE :: List.nil⟩) ::
  (mutualBlockKername (`B :: List.nil),
    .inductiveDecl ⟨.finite, 0, EraseProof.Test.NV1.bodyB :: List.nil⟩) ::
  (knE "Dec", .inductiveDecl ⟨.finite, 0, bodyDecE :: List.nil⟩) ::
  (knE "List", .inductiveDecl ⟨.finite, 0, bodyListE :: List.nil⟩) :: List.nil

/-- The parameter counts the eraser declares. -/
def npT (kn : Kername) : Nat :=
  if kn == knE "Eq" then 2 else if kn == knE "Dec" || kn == knE "List" then 1 else 0

def cb (s : String) (n : Nat) : ConstructorBody := ⟨s, n⟩
def oib (nm : String) (prop : Bool) (cs : List ConstructorBody) : OneInductiveBody :=
  OneInductiveBody.mk nm prop .IntoAny cs List.nil
def indD (npars : Nat) (body : OneInductiveBody) : GlobalDecl :=
  .inductiveDecl ⟨.finite, npars, body :: List.nil⟩

/-- **The declarations `#erase` prints for `tLP`** (transcribed). -/
def lenvE : GlobalDeclarations :=
  (knE "Nat", indD 0 (oib "Nat" false (cb "Nat.zero" 0 :: cb "Nat.succ" 1 :: List.nil))) ::
  (knE "Eq", indD 2 (oib "Eq" true (cb "Eq.refl" 0 :: List.nil))) ::
  (mutualBlockKername (`B :: List.nil), indD 0 EraseProof.Test.NV1.bodyB) ::
  (knE "Dec", indD 1 (oib "Dec" false (cb "Dec.isFalse" 1 :: cb "Dec.isTrue" 1 :: List.nil))) ::
  (knE "List", indD 1 (oib "List" false (cb "List.nil" 0 :: cb "List.cons" 2 :: List.nil))) ::
  List.nil

theorem lenvE_eq : lenvE = ParBox.mapLenv npT lenvT := rfl

/-- **The main term `#erase` prints for `tLP`** (transcribed). -/
def tbE : LBTerm :=
  .letIn (.named "nil")
    (.letIn (.named "isFalse") (.lambda (.named "x1") (.construct iidB 0 List.nil))
      (.letIn (.named "isTrue") (.lambda (.named "x2") (.construct iidB 1 List.nil))
        (.app (.fix (⟨.named "Dec.rec", .lambda (.named "t") (.case (iidDecE, 1) (.bvar 0)
            ((.named "h" :: List.nil, .app (.bvar 4) (.bvar 0)) ::
             (.named "h" :: List.nil, .app (.bvar 3) (.bvar 0)) :: List.nil)), 0⟩ :: List.nil) 0)
          (.letIn (.named "refl") (.app (.app (.construct iidDecE 1 List.nil) .box) .box)
            (.app (.app (.fix (⟨.named "Eq.rec", .lambda (.named "a") (.lambda (.named "t")
              (.bvar 3)), 1⟩ :: List.nil) 0) .box) .box)))))
    (.letIn (.named "cons") (.lambda (.named "_a") (.lambda (.named "_t") (.lambda (.named "ih")
        (.bvar 0))))
      (.app (.fix (⟨.named "List.rec", .lambda (.named "t") (.case (iidListE, 1) (.bvar 0)
          ((List.nil, .bvar 3) :: (.named "head" :: .named "tail" :: List.nil,
            .app (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)) (.app (.bvar 3) (.bvar 0))) :: List.nil)),
            0⟩ :: List.nil) 0)
        (.app (.app (.app (.construct iidListE 1 List.nil) .box)
            (.app (.construct iidNatE 1 List.nil)
              (.app (.construct iidNatE 1 List.nil) (.construct iidNatE 0 List.nil))))
          (.app (.construct iidListE 0 List.nil) .box))))

/-! ## The meta-theorem over the emitted declarations -/

/-- The evaluation parameters (no parameters in the declarations). -/
def ρT : RParams := ⟨defaultFlags, lenvT, fun _ _ => .box, fun _ _ => .box⟩
/-- The evaluation parameters of the emitted program. -/
def ρE : RParams := { ρT with lenv := lenvE, sys := .lb _ _ }

theorem gDT : GEnvC ρT iidDecE 2 (fun c => (fun _ => 1) c + (fun _ => 0) c) :=
  ⟨⟨rfl, "Dec", ![ "Dec.isFalse", "Dec.isTrue"], rfl⟩⟩
theorem gNT : GEnvC ρT iidNatE 2 (fun c => (fun _ => 0) c + c.val) :=
  ⟨⟨rfl, "Nat", ![ "Nat.zero", "Nat.succ"], rfl⟩⟩
theorem gLT : GEnvC ρT iidListE 2 (fun c => c.val + c.val) :=
  ⟨⟨rfl, "List", ![ "List.nil", "List.cons"], rfl⟩⟩
theorem bEnvT : BEnv ρT := ⟨rfl, rfl, rfl⟩

def bDT : GBlk ρT where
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
  genv := gDT
  I := decBlock

def bNT : GBlk ρT where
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
  genv := gNT
  I := castI eN nBlock

def bLT : GBlk ρT where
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
  genv := gLT
  I := castI eL listBlock

def LT : List (GBlk ρT) := [bDT, bNT, bLT]

theorem lokT : LOK LT where
  pw := by
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩⟩
    all_goals
      intro a ha h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> (have := congrArg slen h; simp [slen, bDT, bNT, bLT] at this)
  neB := by
    simp only [LT, List.mem_cons, List.not_mem_nil, or_false]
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

theorem lenvClosedT : LenvClosed ρT.lenv := by
  intro kn cb b h
  unfold lookupConst at h
  split at h
  · rename_i heq
    have hm := List.mem_of_find?_eq_some heq
    simp [ρT, lenvT] at hm
  · cases h

theorem hevEqT (s : Fin Eq.sig.nsorts) (xs : List LBTerm)
    (hl : xs.length = NT Eq.sig.nsorts Eq.sig.nctors) (hxs : ∀ x ∈ xs, closedn 0 x = true) (r : LBTerm)
    (h : Ev ρT (RSv Eq.sig.nctors (flT Eq.sig.nctors) (fun i => (ctorT Eq.sig i).nfields)
      (fun i => (ctorT Eq.sig i).nrecFields) (fun i => (ctorT Eq.sig i).recursiveArity)
      (fun i => (ctorT Eq.sig i).recursiveTarget) (Eq.sig.nsorts + 1) s xs) r) :
    Ev ρT (encS `Eq bsEqT iidEqE miEq xs .box) r := by
  have hl1 : xs.length = 1 := hl
  match xs, hl1, hxs with
  | [], h1, _ => exact absurd h1 (by simp)
  | _ :: _ :: _, h1, _ => exact absurd h1 (by simp)
  | x :: List.nil, _, hxs =>
    have hs : s = ⟨0, by decide⟩ := Fin.ext (by
      have h1 : Eq.sig.nsorts = 1 := rfl
      have := s.isLt; omega)
    subst hs
    have hx : Ev ρT x r := h
    have hxc := hxs x List.mem_cons_self
    have hrc : closedn 0 r = true :=
      NaturalModel.EraseSim2.LBEval.closed lenvClosedT rfl hx hxc
    exact SubEnc.ev_encS `Eq bsEqT iidEqE miEq rfl (by simp [bsEqT]) rfl hxc hx hrc rfl (.atom rfl) rfl
      (.atom rfl) (LBEval.idem hx)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev HT1 : HeadSem (Sigs.nil.snoc (.inductive bSig)) (MR hm hi ρT) :=
  (HeadSem.trivial .nil _).snoc ((IndL hm hi LT).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HT2 : HeadSem PropAxRun.ζ2 (MR hm hi ρT) :=
  (HT1 hm hi).snoc ((IndL hm hi LT).sem SK.IB.EB (HT1 hm hi) decBlock)
noncomputable abbrev HT3 : HeadSem PropAxRun.ζ3 (MR hm hi ρT) :=
  (HT2 hm hi).snoc ((IndL hm hi LT).sem PropAxRun.E2 (HT2 hm hi) Eq.block)
noncomputable abbrev HT4 : HeadSem PropAxRun.ζ4 (MR hm hi ρT) :=
  (HT3 hm hi).snoc ((IndL hm hi LT).sem PropAxRun.E3 (HT3 hm hi) Iff.block)
noncomputable abbrev HT5 : HeadSem ζ5 (MR hm hi ρT) :=
  (HT4 hm hi).snoc (sig := .const .axiom 0) fun _ => none
noncomputable abbrev HT6 : HeadSem ζ6 (MR hm hi ρT) :=
  (HT5 hm hi).snoc ((IndL hm hi LT).sem E5 (HT5 hm hi) nBlock)
noncomputable abbrev HT7 : HeadSem ζ7 (MR hm hi ρT) :=
  (HT6 hm hi).snoc ((IndL hm hi LT).sem F6 (HT6 hm hi) listBlock)

/-- **`tLP`'s environment over the declarations the eraser emits, with its recursor
encodings.** -/
theorem asmT : Asm hm hi LT F7 (HT7 hm hi) EpT7 := by
  have a1 : Asm hm hi LT SK.IB.EB (HT1 hm hi) (EpSnocB Ep0) :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  have a2 : Asm hm hi LT PropAxRun.E2 (HT2 hm hi) EpT2 :=
    EmitRec.Asm.snocE hm hi bDT (by simp [LT]) (fun _ i => i.elim0) a1
      (EpSnocB_closed (closed_nil Ep0)) rfl decBlock rfl (decBlock_wf _) (fun _ => 0) (fun _ => rfl)
      (law1 2) (fun _ c => c) (fun _ _ => rfl) `Dec `t cnD fnD hfnD misD
  have a3 : Asm hm hi LT PropAxRun.E3 (HT3 hm hi) EpT3 :=
    .subR a2 Eq.block eq_subsingleton rfl (fun _ _ f => Fin.elim0 f) (Eq.wf _)
      (erExtendsP_EpSnocC _ _ _) hcT3
      (fun _ xs _ σ hσ => by
        show substl σ (encS _ _ _ _ xs .box) = encS _ _ _ _ _ .box
        rw [substl_encS `Eq bsEqT iidEqE miEq rfl (by simp [bsEqT]) xs .box σ hσ,
          NaturalModel.SetModel.Real.substl_closed _ _ rfl]) hevEqT
  have a4 : Asm hm hi LT PropAxRun.E4 (HT4 hm hi) EpT4 :=
    a3.snocS hm hi hcT3 Iff.block iff_subsingleton rfl
      (fun _ c f => by fin_cases c; fin_cases f <;> rfl) (Iff.wf _)
  have a5 : Asm hm hi LT E5 (HT5 hm hi) EpT5 := a4.propext PropAxRun.heq4 PropAxRun.hiff4
  have a6 : Asm hm hi LT F6 (HT6 hm hi) EpT6 :=
    EmitRec.Asm.snocE hm hi bNT (by simp [LT]) (fun _ _ => rfl) a5 hcT5 eN nBlock rfl (nBlock_wf _)
      (fun _ => 0) (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)
      `Nat `t cnN fnN hfnN misN
  exact EmitRec.Asm.snocE hm hi bLT (by simp [LT]) (fun _ _ => rfl) a6 hcT6 eL listBlock rfl
    (SK.LB.listBlock_wf _) (fun _ => 0) (castI_level eL listBlock (fun _ => rfl)) (law1 2)
    (fun _ c => c) (fun _ _ => rfl) `List `t cnL fnL hfnL misL

/-! ## The α-check, the run, the theorem -/

/-- **The program the eraser emits for `tLP` and the erasure `erS` with the parameters as boxes
are equal up to binder names** (checked by the kernel). -/
theorem alphaT : Anon.an tbE = Anon.an (ParBox.ap npT (erS EpT7 (pfL F7) Ctx.nil tLP)) := by
  rw [← erSS_eq EpT7 (pfL F7) tLP .nil tLP_frag]
  exact lbEqB_sound (by decide +kernel)

/-- **The run of the emitted main term** in the emitted declarations (kernel). -/
theorem tbE_eval : Ev ρE tbE (.construct iidB 1 List.nil) := by
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (eq_of_isCtorVal ?_)
  decide +kernel

theorem HST : HeadSound F7 (MR hm hi ρT) (HT7 hm hi) ν0 :=
  have h := (asmT hm hi).inv hm hi lokT bEnvT
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **The meta-theorem at the program the eraser emits for `tLP`** (a decision over a
`Nat` literal and a list, with `propext` in its closure): from the kernel run of the emitted main
term `tbE` in the emitted declarations and the kernel-checked α-check `alphaT`,
`⟦tLP⟧ = ⟦B.t⟧`. -/
theorem vdecide_tLP_emitted :
    den F7 (MR hm hi ρT) (HT7 hm hi) ν0 Ctx.nil tLP Fin.elim0 =
      den F7 (MR hm hi ρT) (HT7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  EmitAlpha.vdecide_alpha_par hm hi lokT bEnvT (asmT hm hi) AF npT (ρE := ρE) rfl lenvE_eq
    tLP_typed tLP_frag uses_tLP
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρT wf7 (HST hm hi) hb7
      (wL_B hm hi lokT _ _) (fun _ _ _ _ _ _ => rfl))
    alphaT tbE_eval

/-- `vdecide_tLP_emitted` in the tower of Metalean's inaccessibles. -/
theorem vdecide_tLP_emitted_metalean :
    den F7 (MR Cardinal.inaccessible_strictMono.{u} Cardinal.inaccessible_isInaccessible ρT)
        (HT7 Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil tLP
        Fin.elim0 =
      den F7 (MR Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible ρT)
        (HT7 Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil
        (mT ηB7) Fin.elim0 :=
  vdecide_tLP_emitted Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible

end NaturalModel.Struct3.EmitTLP
