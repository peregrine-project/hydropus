import NaturalModel.Struct3.NatBProg

/-!
# λ□ facts for `Nat` and `B` over an extended λ□ environment

`ρNX X`: the λ□ environment `lenvNB ++ X` (`Nat`, `B`, then any further declarations `X`, such as
the block of `Vector`). The evaluation lemmas of `NatK.lean` and `NatBProg.lean` (constructors,
the unfolded fixpoint `fnN`, the case analysis on `B`) restated over it; the lookups of `Nat` and
`B` do not depend on `X`.
-/

namespace NaturalModel.Struct3.SK.NS

open Metalean EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.NatI (iidN bodyN recHN fixN defsN brsN csubst_cl subst_recHN)
open NaturalModel.Struct3.NatK (lenvNB fnN cunfold_fixN)

/-- The λ□ parameters over `lenvNB ++ X`. -/
def ρNX (X : GlobalDeclarations) : RParams := ⟨defaultFlags, lenvNB ++ X, fun _ _ => .box, fun _ _ => .box⟩

variable {X : GlobalDeclarations}

theorem lookup_succX : lookupCtor (lenvNB ++ X) iidN 1 =
    some (⟨.finite, 0, [bodyN]⟩, bodyN, ⟨toString `Nat.succ, 1⟩) := rfl

theorem ev_c0 : Ev (ρNX X) (.construct iidN 0 List.nil) (.construct iidN 0 List.nil) := .atom rfl

theorem final_c0 : Final (ρNX X) (.construct iidN 0 List.nil) :=
  ⟨ev_c0, fun _ hw => Test.LBEval.deterministic hw ev_c0⟩

theorem ev_c1 {a w : LBTerm} (h : Ev (ρNX X) a w) :
    Ev (ρNX X) (.app (.construct iidN 1 List.nil) a) (.app (.construct iidN 1 List.nil) w) :=
  LBEval.construct (args := List.nil) rfl lookup_succX (.atom rfl) (by decide) h

theorem final_c1 {w : LBTerm} (hw : Final (ρNX X) w) :
    Final (ρNX X) (.app (.construct iidN 1 List.nil) w) :=
  ⟨ev_c1 hw.1, fun _ hr => Test.LBEval.deterministic hr (ev_c1 hw.1)⟩

section EvN

variable {zv sv : LBTerm} (hz : closedn 0 zv = true) (hs : closedn 0 sv = true)
include hz hs

theorem ev_fixN_app {f a av r : LBTerm} (hf : Ev (ρNX X) f (fixN zv sv)) (ha : Ev (ρNX X) a av)
    (hb : Ev (ρNX X) (.app (fnN zv sv) av) r) : Ev (ρNX X) (.app f a) r :=
  LBEval.fix (argsv := List.nil) rfl hf ha (cunfold_fixN hz hs) hb

theorem ev_head {z s : LBTerm} (hez : Ev (ρNX X) z zv) (hes : Ev (ρNX X) s sv) :
    Ev (ρNX X) (.app (.app recHN z) s) (fixN zv sv) := by
  refine LBEval.beta (na := .anon) (b := csubst zv 1 (.fix (defsN (.bvar 3) (.bvar 3)) 0))
    (LBEval.beta (.atom rfl) hez ?_) hes ?_
  · exact .atom rfl
  · rw [subst_recHN hz hs]; exact .atom rfl

theorem ev_fnN_zero (hzf : Final (ρNX X) zv) :
    Ev (ρNX X) (.app (fnN zv sv) (.construct iidN 0 List.nil)) zv := by
  refine LBEval.beta (.atom rfl) ev_c0 ?_
  refine LBEval.iota (args := List.nil) rfl ev_c0 rfl rfl rfl rfl ?_
  show Ev (ρNX X) _ _
  convert hzf.1 using 1
  simp [iotaRed, substl, csubst_cl hz]

theorem ev_fnN_succ {pv r : LBTerm} (hpf : Final (ρNX X) pv) (hpc : closedn 0 pv = true)
    (h : Ev (ρNX X) (.app (.app sv pv) (.app (fixN zv sv) pv)) r) :
    Ev (ρNX X) (.app (fnN zv sv) (.app (.construct iidN 1 List.nil) pv)) r := by
  refine LBEval.beta (.atom rfl) (ev_c1 hpf.1) ?_
  refine LBEval.iota (args := pv :: List.nil) rfl (ev_c1 hpf.1) rfl rfl rfl rfl ?_
  have hF : closedn 0 (fixN zv sv) = true := by
    simp [fixN, closedn, closednD, closednB, defsN, brsN, TargetLift.closedn_mono _ 0 _ hz,
      TargetLift.closedn_mono _ 0 _ hs]
  show Ev (ρNX X) _ _
  convert h using 1
  simp [iotaRed, substl, csubst, csubst_cl hs, csubst_cl hF]

end EvN

/-! ## `B` -/

theorem final_ctorB_X (c : Nat) (hc : c = 0 ∨ c = 1) :
    Final (ρNX X) (.construct iidB c List.nil) := by
  have ha : LBEval (ρNX X).fl (ρNX X).lenv (.construct iidB c List.nil)
      (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem hcaseBX : ∀ {d : LBTerm} {c : Nat}, (c = 0 ∨ c = 1) →
    Ev (ρNX X) d (.construct iidB c List.nil) →
    (∀ w, Ev (ρNX X) d w → w = .construct iidB c List.nil) → ∀ {ms : List LBTerm} {b : LBTerm},
    ms[c]? = some b → ∀ r, (Ev (ρNX X) (.case (iidB, 0) d (brs0 ms)) r ↔ Ev (ρNX X) b r) := by
  intro d c hc hd hdet ms b hb r
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev (ρNX X) = LBEval (ρNX X).fl (ρNX X).lenv from rfl] at hd hdet ⊢
  constructor
  · intro h
    cases h with
    | iota _ hdisc hcp hbr' _ _ hres =>
      have e := hdet _ hdisc
      obtain ⟨hargs, hhead⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
        (t := .construct iidB c List.nil) (fun _ _ h => LBTerm.noConfusion h) _ _ e
      subst hargs
      cases hhead
      rw [hbr] at hbr'
      cases hbr'
      simpa [iotaRed, substl] using hres
    | iotaBlock hfl => exact absurd hfl (by simp [ρNX, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    rcases hc with rfl | rfl
    · exact LBEval.iota (args := List.nil) rfl hd rfl hbr rfl rfl
        (by simpa [iotaRed, substl] using h)
    · exact LBEval.iota (args := List.nil) rfl hd rfl hbr rfl rfl
        (by simpa [iotaRed, substl] using h)

end NaturalModel.Struct3.SK.NS
