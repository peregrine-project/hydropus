import NaturalModel.Struct3.DefPolyInst
import NaturalModel.Struct3.EmitFwd
import NaturalModel.Struct3.AnonNames

set_option autoImplicit false

/-!
# The forward bridge at a `casesOn`: the `NV1` test over the declarations `#erase` prints

`#erase (B.neg B.f)` for `def B.neg (b : B) : B := B.casesOn (motive := fun _ => B) b B.t B.f`
prints (transcribed) the declarations `lenvN`: `B.neg` with
body `negE = λ b. case b [B.t, B.f]` (the recognized `casesOn`), then `B`; and the main term
`tbN = tConst B.neg B.f`. The `NV1` environment (`B`, `B.casesOn.{u}`, `B.neg`) is assembled over `ρN`, whose declarations are `lenvN`; its erasure of `B.neg B.f` is
`tNeg (B.f)`, with `tNeg = λ b. tC (λ □) b B.t B.f` the β-expansion of `negE`. The two programs
are not α-equivalent (`alpha_failsN`); the bridge is `EmitFwd`, discharged by the two runs
(kernel): `vdecide_negN_emitted`.
-/

namespace NaturalModel.Struct3.EmitNegCase

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses canonPf canonPf_ok erS_agree)
open NaturalModel.Struct3.NV0 (lenvB)
open NaturalModel.Struct3.NV1F (tC tNeg)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.DefPolyInst
open NaturalModel.Struct3.EmitFwd (EmitFwd vdecide_asm_fwd)
open NaturalModel.Struct3.PropAx (EpSnoc EpSnoc_closed)
open NaturalModel.Struct3.BlockKB (MR SR)

/-- `B.neg`'s kernel name as `#erase` prints it. -/
def knNeg : Kername := ⟨.MPdot (.MPfile List.nil) "B", "neg"⟩

/-- The body of `B.neg` that `#erase` prints: `λ b. case b [B.t, B.f]`. -/
def negE : LBTerm := .lambda (.named "b") (.case (iidB, 0) (.bvar 0)
  ((List.nil, .construct iidB 1 List.nil) :: (List.nil, .construct iidB 0 List.nil) :: List.nil))

/-- The declarations `#erase (B.neg B.f)` prints: `B.neg := negE`, then `B`. -/
def lenvN : GlobalDeclarations := (knNeg, .constantDecl ⟨some negE⟩) :: lenvB

/-- The main term `#erase (B.neg B.f)` prints. -/
def tbN : LBTerm := .app (.const knNeg) (.construct iidB 0 List.nil)

def ρN : RParams := ⟨defaultFlags, lenvN, fun _ _ => .box, fun _ _ => .box⟩

theorem lokNilN : LOK (List.nil : List (GBlk ρN)) where
  pw := List.Pairwise.nil
  neB := fun _ h => nomatch h

theorem bEnvN : NaturalModel.Struct3.SK.GP.BEnv ρN := ⟨rfl, rfl, rfl⟩

/-- The two main terms are not α-equivalent: STRUCT's inlines `B.neg` and β-expands the `case`. -/
theorem alpha_failsN : Anon.an tbN ≠ Anon.an (erS Ep3A (pfL E3) .nil tE) := by
  rw [erS_tEA]
  intro h
  simp only [Anon.an, tbN, LBTerm.app.injEq] at h
  have h1 := h.1
  unfold tNeg at h1
  simp only [Anon.an] at h1
  cases h1

/-- The run of the erasure of `B.neg B.f` over `lenvN` (kernel). -/
theorem hsN : Ev ρN (erS Ep3A (pfL E3) .nil tE) (.construct iidB 1 List.nil) := by
  rw [erS_tEA]
  exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) rfl

/-- The run of the emitted main term (kernel; δ, then the `case`). -/
theorem htbN : Ev ρN tbN (.construct iidB 1 List.nil) :=
  NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) rfl

/-- **The forward bridge**, from the two runs and determinism. -/
theorem fwdN : EmitFwd ρN (erS Ep3A (pfL E3) .nil tE) tbN := fun w hw => by
  have := Test.LBEval.deterministic hw hsN
  subst this
  exact htbN

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev HM1 : HeadSem ζ1 (MR hm hi ρN) :=
  (HeadSem.trivial .nil _).snoc
    ((IndL hm hi (List.nil : List (GBlk ρN))).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HM2 : HeadSem ζ2 (MR hm hi ρN) :=
  (HM1 hm hi).snoc (sig := .const .def 1) (defSem E1 (MR hm hi ρN) (HM1 hm hi) (casesOnValM ηB1))
noncomputable abbrev HM3 : HeadSem ζ3 (MR hm hi ρN) :=
  (HM2 hm hi).snoc (sig := .const .def 0) (defSem E2 (MR hm hi ρN) (HM2 hm hi) negValM)

/-- The `NV1` environment assembled by `Asm` over `ρN`. -/
theorem asmN : Asm hm hi (List.nil : List (GBlk ρN)) E3 (HM3 hm hi) Ep3A := by
  have a1 : Asm hm hi (List.nil : List (GBlk ρN)) E1 (HM1 hm hi) EpB1 :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  have a2 : Asm hm hi (List.nil : List (GBlk ρN)) E2 (HM2 hm hi) Ep2A :=
    .defnP a1 wf2 A1 tC rfl (fun ls => by rw [casesOnValM_inst]; exact frag_casesOnValL _)
      (fun ls => ListProp.uses_all _ A1 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) _ _) ht_casesOn
  exact .defn a2 wf3 negValM_frag A2
    (ListProp.uses_all _ A2 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)

theorem HSM : HeadSound E3 (MR hm hi ρN) (HM3 hm hi) ν0 :=
  have h := (asmN hm hi).inv hm hi lokNilN bEnvN
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **STRUCT's meta-theorem at the program `#erase (B.neg B.f)` emits**, whose `B.neg` is a λ□
`case` (the recognized `casesOn`): the bridge is `EmitFwd` (`fwdN`), the run is the emitted main
term's (`htbN`). -/
theorem vdecide_negN_emitted :
    den E3 (MR hm hi ρN) (HM3 hm hi) ν0 Ctx.nil tE Fin.elim0 =
      den E3 (MR hm hi ρN) (HM3 hm hi) ν0 Ctx.nil (mT ηB3) Fin.elim0 :=
  vdecide_asm_fwd hm hi lokNilN bEnvN (asmN hm hi) A3 tE_typed tE_frag
    (ListProp.uses_all _ A3 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρN wf3 (HSM hm hi) hb3
      (wL_B hm hi lokNilN _ _) (fun _ _ _ _ _ _ => rfl))
    fwdN htbN

end NaturalModel.Struct3.EmitNegCase
