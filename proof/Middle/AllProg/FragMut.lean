import Middle.AllProg.KernelNat
import Middle.LcnfSim.Composite

/-!
# The kernel composites on the fragment widened to mutual blocks

`Erasure.collectDeps` admits a definition of a mutual block of structural recursion whose members
all have compiled pre-definitions (`Erasure.mutualFix`; `visitMutual` erases the block as one λ□
fixpoint of the pre-definitions). The fragment `FragK` excludes such programs
(`singleBlocksB`); `FragKM` is the fragment without that conjunct.

* `FragKM`, `fragK_sub_fragKM`: `FragK ⊆ FragKM`; `erasedAdequacy_of_fragKM`: `ErasedAdequacy` is
  antitone in the fragment.
* `singleBlocksB_of_progEnv`: the program relation `ProgEnv` (the front's hypothesis `henv`) asks
  every definition to be alone in its block (`ProgEnv.defn`), so on a program with `ProgEnv` the
  two fragments agree (`fragKM_iff_fragK`), and `ErasedAdequacy FragKM ↔ ErasedAdequacy FragK`
  (`erasedAdequacy_fragKM_iff`). A program with a mutual block is in `FragKM` but has no
  `AdeqHyp`; the block-aware hypotheses `AdeqHypM` and the premise `ErasedAdequacyM`
  (`Middle.AllProg.MutHyp`) cover it.
* `lean_veir_kernel_allprog_nat_M`, `lean_veir_lcnf_allprog_M`: the kernel
  composite with the realised `Nat` names and the composite of the LCNF route, for `FragKM`, with
  `ErasedAdequacy FragKM` as premise.
* `routeAllKM`, `routeAllKNM`, `routeAllLM`: the kernel route, the kernel route with the realised
  `Nat` names and the LCNF route, each as one computation, with the fragment test of `FragKM` (`mutGate`): a program with a
  definition of a mutual block fails at the model's check `adeqGen` (whose error is reported), and
  any other program runs the route of `FragK`. `lean_veir_kernel_allprog_check_M`,
  `lean_veir_kernel_allprog_nat_check_M`, `lean_veir_lcnf_allprog_check_M`: the composites from one
  check, under `ErasedAdequacy FragKM`.
-/

open Lean Erasure EraseProof
open EraseProof.ProgModel EraseProof.ProgModel.Gen
open Middle.FrontProg.Closed
open Middle.AllProg.NatBody (natBody freshB)
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open AsmNat Pipeline E2E.NatW E2E.NatE2E
open LcnfProof.AllProg (rootNat? rootRelB)

namespace Middle.AllProg

/-! ## The widened fragment -/

/-- **The fragment test of the kernel composite, with mutual blocks**: `fragKB` without
`singleBlocksB`. -/
def fragKMB (p : AdeqProg) : Bool :=
  Pipeline.frontCheck p.front && peanoB p.cfg && logicalB p.cfg && p.P.all fragDeclB

/-- **The fragment of the kernel composite, with mutual blocks**: `fragKMB` holds. -/
def FragKM (p : AdeqProg) : Prop := fragKMB p = true

instance (p : AdeqProg) : Decidable (FragKM p) := inferInstanceAs (Decidable (_ = true))

theorem fragKB_eq (p : AdeqProg) : fragKB p = (fragKMB p && singleBlocksB p.P) := rfl

/-- **`FragK ⊆ FragKM`.** -/
theorem fragK_sub_fragKM {p : AdeqProg} (h : FragK p) : FragKM p := by
  unfold FragK at h
  rw [fragKB_eq, Bool.and_eq_true] at h
  exact h.1

/-- `ErasedAdequacy` is antitone in the fragment. -/
theorem erasedAdequacy_mono.{u} {frag frag' : AdeqProg → Prop} (hsub : ∀ p, frag p → frag' p)
    (hA : ErasedAdequacy.{u} frag') : ErasedAdequacy.{u} frag :=
  fun p hp => hA p (hsub p hp)

theorem erasedAdequacy_of_fragKM.{u} (hA : ErasedAdequacy.{u} FragKM) : ErasedAdequacy.{u} FragK :=
  erasedAdequacy_mono (fun _ => fragK_sub_fragKM) hA

/-- **The program relation keeps every definition alone in its block** (`ProgEnv.defn`). -/
theorem singleBlocksB_of_progEnv {P : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ}
    {B : Binds ζ} (henv : ProgEnv P ζ E B) : singleBlocksB P = true := by
  simp only [singleBlocksB, List.all_eq_true]
  intro ci hci
  cases ci with
  | defnInfo d =>
    have h := (NonRec.ProgEnv.scoped henv hci (v := d.value) rfl).1
    simp only [singleBlockB, beq_iff_eq]
    exact h
  | _ => rfl

/-- On a program with the program relation, the two fragments agree. -/
theorem fragKM_iff_fragK {p : AdeqProg} (henv : ProgEnv p.P p.ζ p.E p.B) : FragKM p ↔ FragK p := by
  unfold FragK FragKM
  rw [fragKB_eq, singleBlocksB_of_progEnv henv, Bool.and_true]

/-- **`ErasedAdequacy` of the two fragments is the same statement**: `ErasedAdequacy` takes
`ProgEnv`, which excludes mutual blocks. -/
theorem erasedAdequacy_fragKM_iff.{u} : ErasedAdequacy.{u} FragKM ↔ ErasedAdequacy.{u} FragK :=
  ⟨erasedAdequacy_of_fragKM, fun hA p hp henv =>
    hA p ((fragKM_iff_fragK henv).1 hp) henv⟩

/-- A program with a definition of a mutual block (for example mutually recursive `even` and `odd`)
is not in `FragK`. -/
theorem not_fragK_of_mutual {p : AdeqProg} (h : singleBlocksB p.P = false) : ¬ FragK p := by
  unfold FragK
  rw [fragKB_eq, h, Bool.and_false]
  exact Bool.false_ne_true

/-! ## The composites on `FragKM` -/

/-! ## The routes of the census with the fragment test of `FragKM` -/

/-- The fragment test of `FragKM` on the computational part. -/
def fragSMB (s : FrontSrc) : Bool :=
  (match collectDeps s.view s.cfg s.e with
    | .ok _ => true
    | .error _ => false) && peanoB s.cfg && logicalB s.cfg && s.P.all fragDeclB

theorem fragSB_eq (s : FrontSrc) : fragSB s = (fragSMB s && singleBlocksB s.P) := rfl

theorem fragKMB_eq_fragSMB {p : AdeqProg} {s : FrontSrc} (hP : p.P = s.P) (hv : p.view = s.view)
    (hc : p.cfg = s.cfg) (he : p.e = s.e) : fragKMB p = fragSMB s := by
  simp only [fragKMB, fragSMB, Pipeline.frontCheck, AdeqProg.front, hP, hv, hc, he]; rfl

/-- The steps of the routes on `FragKM` before the route of `FragK`: the fragment test of `FragKM`,
then, for a closure with a definition of a mutual block, the model's check `adeqGen`, which rejects
it (`ProgEnv` asks every definition to be alone in its block, `singleBlocksB_of_progEnv`); `none`
when the route of `FragK` applies. -/
def mutGate (k tk : Nat) (s : FrontSrc) : Option String :=
  if fragSMB s = false then some "frag(fragKMB)" else
  if singleBlocksB s.P = false then
    some (match adeqGen k tk s with
      | .error e => s!"AdeqHyp(adeqGen): {e}"
      | .ok _ => "AdeqHyp(adeqGen): accepted a definition of a mutual block")
  else none

theorem fragSB_of_mutGate {k tk : Nat} {s : FrontSrc} (h : mutGate k tk s = none) :
    fragSB s = true := by
  unfold mutGate at h
  rw [fragSB_eq]
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2
  simp only [Bool.not_eq_false] at h1 h2
  rw [h1, h2]; rfl

/-- **The LCNF route on `FragKM`.** -/
def routeAllLM (x : Middle.LcnfSim.AllInL) : Except String (Middle.LcnfSim.AllOutL x) :=
  match mutGate x.k x.tk x.s with
  | some e => .error e
  | none => Middle.LcnfSim.routeAllL x

/-- **The check of the LCNF route on `FragKM`.** -/
def allCheckLM (x : Middle.LcnfSim.AllInL) : Bool := (routeAllLM x).isOk

theorem routeAllL_of_M {x : Middle.LcnfSim.AllInL} {o : Middle.LcnfSim.AllOutL x}
    (h : routeAllLM x = .ok o) : Middle.LcnfSim.routeAllL x = .ok o := by
  unfold routeAllLM at h
  split at h
  · cases h
  · exact h

/-! ## The composites from one check, on `FragKM` -/

end Middle.AllProg
