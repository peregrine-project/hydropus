import NaturalModel.Struct3.SK.GenRecBHead

/-!
# Several blocks of `genSigX` in one environment

The generic chains are stated for any λ□ environment `ρ` that contains the inductive of the block
under a name `iid` (`GEnvC`). Here:

* `headOC_genX_eq`: the certificate of the head of a block `I : Inductive ζ₀ ι` whose signature is
  a `genSigX` by an equation `e : ι = genSigX …` (not by definition), from `headOC_genX` at the
  block `castI e I`; so a block written with its own signature (`nBlock`, `vnBlock`, …)
  has a certificate;
* `BEnv ρ`: `ρ` has the default flags and declares NV-0's `B`; `headOC_BX`: the certificate of `B`
  in such a `ρ` (`BSK.real_ctorBK`, `BSK.real_recrBK`);
* `ρG2 N₁ k₁ N₂ k₂`: a λ□ environment with two inductives `G` (`iidG`) and `G2` (`iidG2`) next to
  `B`, with the instances `gEnvC_ρG2_1`, `gEnvC_ρG2_2` and `bEnv_ρG2`.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.VDecideB (brs0)
open NaturalModel.Struct3 (HeadOC ErExtendsP headOC_there openCasesX_of_headOC)

universe u

/-! ## A block whose signature is a `genSigX` by an equation -/

/-- A block along an equation of signatures. -/
def castI {ζ : Sigs} {ι ι' : IndSig} (e : ι = ι') (I : Inductive ζ ι) : Inductive ζ ι' := e ▸ I

theorem castI_wf {ζ : Sigs} {E : Env ζ} {ι ι' : IndSig} (e : ι = ι') {I : Inductive ζ ι}
    (h : InductiveWF E I) : InductiveWF E (castI e I) := by
  subst e; exact h

theorem castI_level {ζ : Sigs} {ι ι' : IndSig} (e : ι = ι') (I : Inductive ζ ι) {c : Nat}
    (h : ∀ us, I.level.eval us = c) : ∀ us, (castI e I).level.eval us = c := by
  subst e; exact h

section transport

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (W : TreeRelK (MR hm hi ρ) LBTerm)

/-- **The certificate of the head of a block whose signature equals a `genSigX`**: the hypotheses
of `headOC_genX` at the block `castI e I`. -/
theorem headOC_genX_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)} {ι : IndSig}
    (e : ι = genSigX nl np ns Ns ni N fl k j ar tg) (I : Inductive ζ₀ ι)
    (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, (castI e I).level.eval us = lev us + 1)
    (hW : ∀ us pv xi t v, W E₀ H₀ (castI e I) us pv xi t v ↔ RGtX hm hi t v)
    (hsm : ∀ us pv x, (SKX hm hi W).Small (lev us)
      (Block.Tree E₀ (MR hm hi ρ) H₀ (castI e I) us pv x))
    (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi ρ) H₀ ν)
    (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    {Ep : ErParams (ζ₀.snoc (.inductive ι))}
    (hEpc : ∀ s c args, Ep.ctor Head.here s c args = mkApps (.construct iid (flN s c) List.nil) args)
    (hEpr : ∀ s xs m, Ep.recr Head.here s xs m = mkApps (.app (recGPI iid N k j ar) m) xs) :
    HeadOC (SR hm hi ρ) (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive ι) (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I))
      Ep Head.here := by
  subst e
  exact headOC_genX hm hi W I lev hlev hW hsm hE₀ HS₀ law flN hflN hEpc hEpr

end transport

/-! ## `B` in any λ□ environment that declares it -/

/-- `ρ` has the default flags, evaluates by `LBEval` and declares NV-0's `B` under `iidB`. -/
structure BEnv (ρ : RParams) : Prop where
  fl : ρ.fl = defaultFlags
  look : lookupInd ρ.lenv iidB = lookupInd NV0.lenvB iidB
  plain : NaturalModel.SetModel.Real.Plain ρ

theorem BEnv.lookupCtor {ρ : RParams} (hB : BEnv ρ) (c : Nat) :
    EraseProof.lookupCtor ρ.lenv iidB c = EraseProof.lookupCtor NV0.lenvB iidB c := by
  simp only [EraseProof.lookupCtor, hB.look]

theorem final_ctorB_X {ρ : RParams} (hB : BEnv ρ) (c : Nat) (hc : c = 0 ∨ c = 1) :
    Final ρ (.construct iidB c List.nil) := by
  have ha : Ev ρ (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    refine .atom ?_
    rw [lbAtom, hB.fl, hB.lookupCtor]
    rcases hc with rfl | rfl <;> rfl
  exact ⟨ha, fun w hw => Ev.det hw ha⟩

theorem ev_caseB_X {ρ : RParams} (hB : BEnv ρ) {d : LBTerm} {c : Nat} (hc : c = 0 ∨ c = 1)
    (hd : Ev ρ d (.construct iidB c List.nil))
    (hdet : ∀ w, Ev ρ d w → w = .construct iidB c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (res : LBTerm) :
    Ev ρ (.case (iidB, 0) d (brs0 ms)) res ↔ Ev ρ b res := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  have hcp : ctorIsPropParsDecl ρ.lenv iidB c = ctorIsPropParsDecl NV0.lenvB iidB c := by
    simp only [ctorIsPropParsDecl, hB.lookupCtor]
  have hfl : ρ.fl.with_constructor_as_block = false := by rw [hB.fl]; rfl
  constructor
  · intro h
    cases h.inv with
    | iota _ hdisc hcp' hbr' _ _ hres =>
      have e := hdet _ hdisc
      obtain ⟨hargs, hhead⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
        (t := .construct iidB c List.nil) (fun _ _ h => LBTerm.noConfusion h) _ _ e
      subst hargs
      cases hhead
      rw [hbr] at hbr'
      cases hbr'
      simpa [iotaRed, substl] using hres
    | iotaBlock hfl' => rw [hfl] at hfl'; exact absurd hfl' (by simp)
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    rcases hc with rfl | rfl
    · exact Ev.iota (args := List.nil) hfl hd (by rw [hcp]; rfl) hbr rfl rfl
        (by simpa [iotaRed, substl] using h)
    · exact Ev.iota (args := List.nil) hfl hd (by rw [hcp]; rfl) hbr rfl rfl
        (by simpa [iotaRed, substl] using h)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **The certificate of the head of `B`** in any λ□ environment that declares NV-0's `B`
(`headOC_B` at any such `ρ`). -/
theorem headOC_BX {ρ : RParams} (hB : BEnv ρ) (W : TreeRelK (MR hm hi ρ) LBTerm)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)}
    (hWB : ∀ us pv xi t v, W E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρ iidB (DB hm hi ρ E₀ H₀) us pv xi t v)
    {Ep : ErParams (ζ₀.snoc (.inductive bSig))}
    (hEpc : ∀ s c : Nat, Ep.ctor Head.here s c List.nil = .construct iidB c List.nil)
    (hEpr : ∀ s ms m, Ep.recr Head.here s ms m = .case (iidB, 0) m (brs0 ms)) :
    HeadOC (SR hm hi ρ) (E₀.snoc (.inductive bBlock))
      (H₀.snoc (sig := .inductive bSig) (blockSem (BSK.SKK hm hi ρ W)
        (recrVal (BSK.SKK hm hi ρ W)) E₀ H₀ bBlock)) Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp' hE' HS'
  have hb : (E'.get (Head.here.map pre.sigs)).block = bBlock := by
    rw [block_of_pre pre, bBlock_map, bBlock_map]
  have hHc : ∀ s c us pv fv rv, H'.ctor (Head.here.map pre.sigs) s c us pv fv rv =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ bBlock us pv (BSK.SKK hm hi ρ W) s c fv rv :=
    fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl
  have hEpc' : ∀ s c : Nat, Ep'.ctor (Head.here.map pre.sigs) s c List.nil =
      .construct iidB c List.nil := fun s c => (hEp'.ctor _ s c _).trans (hEpc s c)
  have hEpr' : ∀ s ms m, Ep'.recr (Head.here.map pre.sigs) s ms m = .case (iidB, 0) m (brs0 ms) :=
    fun s ms m => (hEp'.recr _ s ms m).trans (hEpr s ms m)
  have hfin : ∀ c, c = 0 ∨ c = 1 → Final ρ (.construct iidB c List.nil) := final_ctorB_X hB
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _ _ _ hΓ
    obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
    exact ⟨fun _ => BSK.real_ctorBK hm hi ρ (W := W) hE' HS' hb hWB hHc hΓ hfin hEpc',
      fun _ => BSK.real_ctorBK hm hi ρ (W := W) hE' HS' hb hWB hHc hΓ hfin hEpc'⟩
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ ihmaj hΓ
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, humins, humaj⟩
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
    · exact BSK.real_recrBK hm hi ρ (W := W) hE' HS' hb hWB hHc (fun hc => ev_caseB_X hB hc)
        hEpr' hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
        (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
        (fun s c => (hmins s c).left) hmaj.left
        (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
    · exact BSK.real_recrBK hm hi ρ (W := W) hE' HS' hb hWB hHc (fun hc => ev_caseB_X hB hc)
        hEpr' hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
        (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
        (fun s c => (hmins s c).symm) hmaj.symm
        (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)

/-! ## A λ□ environment with two inductives -/

def iidG2 : InductiveId := ⟨mutualBlockKername [`G2], 0⟩

/-- The λ□ environment: the inductive `G2` (arities `k₂`), then `G` (arities `k₁`) and NV-0's `B`. -/
def lenvG2 (N₁ : Nat) (k₁ : Fin N₁ → Nat) (N₂ : Nat) (k₂ : Fin N₂ → Nat) : GlobalDeclarations :=
  (mutualBlockKername [`G2], .inductiveDecl ⟨.finite, 0, [bodyG N₂ k₂]⟩) :: lenvG N₁ k₁

def ρG2 (N₁ : Nat) (k₁ : Fin N₁ → Nat) (N₂ : Nat) (k₂ : Fin N₂ → Nat) : RParams :=
  ⟨defaultFlags, lenvG2 N₁ k₁ N₂ k₂, fun _ _ => .box, fun _ _ => .box⟩

variable {N₁ N₂ : Nat} {k₁ : Fin N₁ → Nat} {k₂ : Fin N₂ → Nat}

instance gEnvC_ρG2_1 : GEnvC (ρG2 N₁ k₁ N₂ k₂) iidG N₁ k₁ := ⟨.of_bodyG rfl rfl⟩

instance gEnvC_ρG2_2 : GEnvC (ρG2 N₁ k₁ N₂ k₂) iidG2 N₂ k₂ := ⟨.of_bodyG rfl rfl⟩

theorem bEnv_ρG2 : BEnv (ρG2 N₁ k₁ N₂ k₂) := ⟨rfl, rfl, rfl⟩

end NaturalModel.Struct3.SK.GP
