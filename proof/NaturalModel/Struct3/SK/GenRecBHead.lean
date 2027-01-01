import NaturalModel.Struct3.SK.GenRecXInst
import NaturalModel.Struct3.SK.BlockSK

/-!
# `B` next to a block of `genSigX`

The λ□ environment `ρG N r` contains the inductive `B` next to `iidG`. `headOC_B`: the head of
`B` declared after any prefix has a certificate in the model `MR hm hi (ρG N r)` for every relation
family that is the enumeration relation on the trees of `B` (`BSK.real_ctorBK`,
`BSK.real_recrBK`). `WBV`: the relation family of `B` and `VecL` together.
Instance: `EBV2` (`B`, then `VecL`), `OCBV2`, assembled from the two certificates; two inductive
types in one environment and one λ□ environment.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.VDecideB (brs0)
open NaturalModel.Struct3 (HeadOC ErExtendsP headOC_there openCasesX_of_headOC)

universe u

/-! ## λ□ facts for `B` over `ρG` -/

theorem final_ctorB_G {N : Nat} {r : Fin N → Nat} (c : Nat) (hc : c = 0 ∨ c = 1) :
    Final (ρG N r) (.construct iidB c List.nil) := by
  have ha : LBEval (ρG N r).fl (ρG N r).lenv (.construct iidB c List.nil)
      (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_caseB_G {N : Nat} {r : Fin N → Nat} {d : LBTerm} {c : Nat} (hc : c = 0 ∨ c = 1)
    (hd : Ev (ρG N r) d (.construct iidB c List.nil))
    (hdet : ∀ w, Ev (ρG N r) d w → w = .construct iidB c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (res : LBTerm) :
    Ev (ρG N r) (.case (iidB, 0) d (brs0 ms)) res ↔ Ev (ρG N r) b res := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev (ρG N r) = LBEval (ρG N r).fl (ρG N r).lenv from rfl] at hd hdet ⊢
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
    | iotaBlock hfl => exact absurd hfl (by simp [ρG, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    rcases hc with rfl | rfl
    · exact LBEval.iota (args := List.nil) rfl hd rfl hbr rfl rfl
        (by simpa [iotaRed, substl] using h)
    · exact LBEval.iota (args := List.nil) rfl hd rfl hbr rfl rfl
        (by simpa [iotaRed, substl] using h)

/-! ## The certificate of `B` -/

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **The certificate of the head of `B`** declared after any prefix, erased to the λ□ inductive `B`
(constructors to `construct iidB c`, the recursor to a case analysis), for a relation family that
is the enumeration relation on the trees of `B`. -/
theorem headOC_B {N : Nat} {r : Fin N → Nat} (W : TreeRelK (MR hm hi (ρG N r)) LBTerm)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρG N r))}
    (hWB : ∀ us pv xi t v, W E₀ H₀ bBlock us pv xi t v ↔
      WEnum (ρG N r) iidB (DB hm hi (ρG N r) E₀ H₀) us pv xi t v)
    {Ep : ErParams (ζ₀.snoc (.inductive bSig))}
    (hEpc : ∀ s c : Nat, Ep.ctor Head.here s c List.nil = .construct iidB c List.nil)
    (hEpr : ∀ s ms m, Ep.recr Head.here s ms m = .case (iidB, 0) m (brs0 ms)) :
    HeadOC (SR hm hi (ρG N r)) (E₀.snoc (.inductive bBlock))
      (H₀.snoc (sig := .inductive bSig) (blockSem (BSK.SKK hm hi (ρG N r) W)
        (recrVal (BSK.SKK hm hi (ρG N r) W)) E₀ H₀ bBlock)) Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp' hE' HS'
  have hb : (E'.get (Head.here.map pre.sigs)).block = bBlock := by
    rw [block_of_pre pre, bBlock_map, bBlock_map]
  have hHc : ∀ s c us pv fv rv, H'.ctor (Head.here.map pre.sigs) s c us pv fv rv =
      Block.ctorVal E₀ (MR hm hi (ρG N r)) H₀ bBlock us pv (BSK.SKK hm hi (ρG N r) W) s c fv rv :=
    fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl
  have hEpc' : ∀ s c : Nat, Ep'.ctor (Head.here.map pre.sigs) s c List.nil =
      .construct iidB c List.nil := fun s c => (hEp'.ctor _ s c _).trans (hEpc s c)
  have hEpr' : ∀ s ms m, Ep'.recr (Head.here.map pre.sigs) s ms m = .case (iidB, 0) m (brs0 ms) :=
    fun s ms m => (hEp'.recr _ s ms m).trans (hEpr s ms m)
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _ _ _ hΓ
    obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
    exact ⟨fun _ => BSK.real_ctorBK hm hi (ρG N r) (W := W) hE' HS' hb hWB hHc hΓ final_ctorB_G hEpc',
      fun _ => BSK.real_ctorBK hm hi (ρG N r) (W := W) hE' HS' hb hWB hHc hΓ final_ctorB_G hEpc'⟩
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ ihmaj hΓ
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, humins, humaj⟩
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
    · exact BSK.real_recrBK hm hi (ρG N r) (W := W) hE' HS' hb hWB hHc (fun hc => ev_caseB_G hc)
        hEpr' hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
        (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
        (fun s c => (hmins s c).left) hmaj.left
        (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
    · exact BSK.real_recrBK hm hi (ρG N r) (W := W) hE' HS' hb hWB hHc (fun hc => ev_caseB_G hc)
        hEpr' hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
        (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
        (fun s c => (hmins s c).symm) hmaj.symm
        (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)

/-! ## `B`, then `VecL` -/

open NaturalModel.Struct3.SK.GRI (vecSig vecBlock vecBlock_wf law1)

/-- The λ□ environment of `VecL` (with `B`). -/
abbrev ρBV : RParams := ρG 2 (fun c => 2 * c.val + c.val)

/-- **The relation family of `B` and `VecL`**: the enumeration relation on the trees of `B`,
`RGtX` on the trees of `VecL`. -/
def WBV : TreeRelK (MR hm hi ρBV) LBTerm :=
  fun {_} E H {ι} I us pv x t v => Val ρBV v ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 4 → (MR hm hi ρBV).Obj) (x' : IdxSet (MR hm hi ρBV) vecSig)
      (t' : Block.Tree E (MR hm hi ρBV) H vecBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackG hm hi E H) = ⟨vecSig, vecBlock, us', pv', x', t'⟩ →
        RGtX hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρBV).Obj) (x' : IdxSet (MR hm hi ρBV) bSig)
      (t' : Block.Tree E (MR hm hi ρBV) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackG hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWV {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρBV)} {us : Fin 0 → ℕ}
    {pv : Fin 4 → (MR hm hi ρBV).Obj} {x : IdxSet (MR hm hi ρBV) vecSig}
    (t : Block.Tree E (MR hm hi ρBV) H vecBlock us pv x) (v : LBTerm) :
    WBV hm hi E H vecBlock us pv x t v ↔ RGtX hm hi t v := by
  constructor
  · intro h; exact h.2.1 us pv x t rfl
  · intro h
    refine ⟨rgtX_val hm hi t h, fun us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h
    · have := congrArg (fun p : PackG hm hi E H => p.1.nparams) e
      simp at this

theorem hWBB {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρBV)) :
    ∀ us pv xi t v, WBV hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρBV iidB (DB hm hi ρBV E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackG hm hi E₀ H₀ => p.1.nparams) e
      simp at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

noncomputable abbrev SmBV := SKG hm hi (WBV hm hi)

abbrev EB2 : Env (Sigs.nil.snoc (.inductive bSig)) := Env.nil.snoc (.inductive bBlock)

/-- `B`, then `VecL`. -/
abbrev EBV2 : Env ((Sigs.nil.snoc (.inductive bSig)).snoc (.inductive vecSig)) :=
  EB2.snoc (.inductive vecBlock)

noncomputable abbrev HB2 : HeadSem (Sigs.nil.snoc (.inductive bSig)) (MR hm hi ρBV) :=
  (HeadSem.trivial .nil (MR hm hi ρBV)).snoc (sig := .inductive bSig)
    ((structInterpK (SmBV hm hi)).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρBV)) bBlock)

noncomputable abbrev HBV2 : HeadSem ((Sigs.nil.snoc (.inductive bSig)).snoc (.inductive vecSig))
    (MR hm hi ρBV) :=
  (HB2 hm hi).snoc (sig := .inductive vecSig) ((structInterpK (SmBV hm hi)).sem EB2 (HB2 hm hi) vecBlock)

/-- The erasure of `B` alone. -/
def EpB0 : ErParams (Sigs.nil.snoc (.inductive bSig)) where
  cst _ := .box
  ctor _ _ c args := mkApps (.construct iidB c List.nil) args
  recr _ _ ms m := .case (iidB, 0) m (brs0 ms)

/-- The erasure of `EBV2`: `VecL` as `EpX`, `B` as `EpB0`. -/
def EpBV : ErParams ((Sigs.nil.snoc (.inductive bSig)).snoc (.inductive vecSig)) where
  cst _ := .box
  ctor η s c args := match η with
    | .here => mkApps (.construct iidG c List.nil) args
    | .there η => EpB0.ctor η s c args
  recr η s ms m := match η with
    | .here => mkApps (.app (recGP 2 (fun c => 2 * c.val) (fun c => c.val) (fun _ _ => 0)) m) ms
    | .there η => EpB0.recr η s ms m

theorem wfB2 : EnvWF EB2 := .snoc .nil (.inductive (bBlock_wf _))
theorem wfBV2 : EnvWF EBV2 := .snoc wfB2 (.inductive (vecBlock_wf _))

theorem HSB2 (ℓ : Nat) (ν : Param ℓ → Nat) : HeadSound EB2 (MR hm hi ρBV) (HB2 hm hi) ν :=
  headSound_of_ok wfB2 ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} ρBV)) (Ind := structInterpK (SmBV hm hi))).ind.ok wfB2) ν

theorem HSBV2 : HeadSound EBV2 (MR hm hi ρBV) (HBV2 hm hi) ν0 :=
  headSound_of_ok wfBV2 ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} ρBV)) (Ind := structInterpK (SmBV hm hi))).ind.ind.ok wfBV2) ν0

/-- **`OpenCasesX` for `B` followed by `VecL`**, two inductive types in one environment and one λ□
environment, from the certificates of the two heads. -/
theorem OCBV2 (A : Allow ((Sigs.nil.snoc (.inductive bSig)).snoc (.inductive vecSig))) :
    OpenCasesX EBV2 (HBV2 hm hi) (SR hm hi ρBV) EpBV (canonPf EBV2) A := by
  refine openCasesX_of_headOC _ wfBV2 (HSBV2 hm hi) (fun θ => ?_) A
  cases θ with
  | here =>
    exact headOC_genX hm hi (WBV hm hi) vecBlock (fun _ => 0) (fun _ => rfl)
      (fun _ _ _ t v => hWV hm hi t v)
      (fun us pv x => small_tree_of_wf (SmBV hm hi) wfB2 (vecBlock_wf _) (HSB2 hm hi _ us) rfl pv x)
      wfBV2 (fun ν => HSB2 hm hi _ ν) (law1 2) (fun _ c => c) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
  | there θ =>
    cases θ with
    | here =>
      refine headOC_there _ (HeadSem.extends_snoc _ _) (Ep := EpB0)
        ⟨(fun η => nomatch η), fun η _ _ _ => rfl, fun η _ _ _ => rfl⟩ ?_
      exact headOC_B hm hi (WBV hm hi) (E₀ := Env.nil) (H₀ := HeadSem.trivial .nil _)
        (hWBB hm hi _ _) (fun _ _ => rfl) (fun _ _ _ => rfl)
    | there θ => exact nomatch θ

end NaturalModel.Struct3.SK.GP
