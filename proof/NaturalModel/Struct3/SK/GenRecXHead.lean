import NaturalModel.Struct3.SK.GenRecXEnv
import NaturalModel.Struct3.HeadOC

/-!
# Certificates of the heads of blocks of `genSigX`, and blocks followed by definitions

`headOC_genX`: the head of a block of `genSigX` added to `E₀`, erased by the conventions of
`EpX` (constructor `c` of sort `s` to `construct iid (flN s c)`, the recursor of every sort to
`recGPI iid`), has a certificate `HeadOC`: the `OpenCasesX` fields at its image hold in every extension
of the environment. `headOC_ERX`: the case of `ERX I`.

`OCX_def`: for `ERX I` followed by a definition `c : T := b` whose erasure is a chosen closed term
`t` with `DefRealC`, `OpenCasesX` of the extended environment is assembled from the certificate of
the block and the certificate of the definition, with no case analysis on
terms.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3 (HeadOC ErExtendsP headOC_there headOC_defC openCasesX_of_headOC
  defRealC_snoc_of_real)

universe u

section generic

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (W : TreeRelK (MR hm hi (ρ)) LBTerm)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρ))}
  (I : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us = lev us + 1)
  (hW : ∀ us pv xi t v, W E₀ H₀ I us pv xi t v ↔ RGtX hm hi t v)
  (hsm : ∀ us pv x, (SKX hm hi W).Small (lev us)
    (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρ)) H₀ I us pv x))

omit hlev hsm in
include hW in
/-- **The certificate of the head of a block of `genSigX`, at the assignments where its level is
positive**: the hypotheses on the level and the smallness of trees only where the level is
positive, and at the others the block is no syntactic subsingleton (`hz`); there its constructors
and recursors are proofs. -/
theorem headOC_genXZ (hlevZ : ∀ us, I.level.eval us ≠ 0 → I.level.eval us = lev us + 1)
    (hsmZ : ∀ us, I.level.eval us ≠ 0 → ∀ pv x, (SKX hm hi W).Small (lev us)
      (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρ)) H₀ I us pv x))
    (hz : ∀ us, I.level.eval us = 0 → ¬ I.Subsingleton)
    (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
    (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    {Ep : ErParams (ζ₀.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))}
    (hEpc : ∀ s c args, Ep.ctor Head.here s c args = mkApps (.construct iid (flN s c) List.nil) args)
    (hEpr : ∀ s xs m, Ep.recr Head.here s xs m = mkApps (.app (recGPI iid N k j ar) m) xs) :
    HeadOC (SR hm hi (ρ)) (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)) Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp hE' HS'
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds ihrec _ _ hpsd hfdsd _
    exact oc_ctor_genX hm hi W I lev hlevZ hW hsmZ hE' HS' pre hX hE₀ HS₀ flN hflN
      (fun s c args => (hEp.ctor _ s c args).trans (hEpc s c args)) hd ihfds ihrec hpsd hfdsd
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ ihmaj
    exact oc_recr_genX hm hi W I lev hlevZ hW hsmZ hE' HS' pre hX hE₀ HS₀ hz law
      (fun s xs m => (hEp.recr _ s xs m).trans (hEpr s xs m)) hal hps hms hmins his hmaj hres
      ihmins ihmaj

include hlev hW hsm in
/-- **The certificate of the head of a block of `genSigX`.** -/
theorem headOC_genX (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
    (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    {Ep : ErParams (ζ₀.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))}
    (hEpc : ∀ s c args, Ep.ctor Head.here s c args = mkApps (.construct iid (flN s c) List.nil) args)
    (hEpr : ∀ s xs m, Ep.recr Head.here s xs m = mkApps (.app (recGPI iid N k j ar) m) xs) :
    HeadOC (SR hm hi (ρ)) (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)) Ep Head.here :=
  headOC_genXZ hm hi W I lev hW (fun us _ => hlev us) (fun us _ => hsm us)
    (fun us h0 => absurd h0 (by rw [hlev]; omega)) hE₀ HS₀ law flN hflN hEpc hEpr

end generic

section env

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (I : ∀ {ζ : Sigs}, Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg))
  (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, (I (ζ := Sigs.nil)).level.eval us = lev us + 1)
  (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)

include hI hlev law hflN in
/-- **The certificate of the head of `ERX I`.** -/
theorem headOC_ERX : HeadOC (SR hm hi (ρ)) (ERX I) (HRX hm hi I) (EpX iid flN)
    Head.here :=
  headOC_genX hm hi (WGX hm hi I) I lev hlev (fun _ _ _ t v => wGX_iff hm hi I t v)
    (hsRX hm hi I hI lev hlev) (wfRX I hI) (HS0X hm hi) law flN hflN (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

/-- The erasure of `ERX I` followed by a definition whose erasure is the closed term `t`. -/
def EpXD (iid : InductiveId) (flN : Nat → Nat → Nat) (nd : Nat) (t : LBTerm) :
    ErParams ((ζX nl np ns Ns ni N fl k j ar tg).snoc (.const .def nd)) where
  cst η := match η.unstep with
    | some η' => (EpX iid flN).cst η'
    | none => t
  ctor η s c args := match η.unstep with
    | some η' => (EpX iid flN).ctor η' s c args
    | none => .box
  recr η s xs m := match η.unstep with
    | some η' => (EpX iid flN).recr η' s xs m
    | none => .box

theorem erExtendsP_EpXD (iid : InductiveId) (flN : Nat → Nat → Nat) (nd : Nat) (t : LBTerm) :
    ErExtendsP (Sigs.Prefix.step .refl) (EpX iid (nl := nl) (np := np) (N := N) (k := k) (j := j)
      (ar := ar) (ni := ni) (fl := fl) (tg := tg) flN) (EpXD iid flN nd t) :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

include hI hlev law hflN in
/-- **`OpenCasesX` for a block followed by a definition**, assembled from the certificates of the
two heads: the block by `headOC_ERX`, the definition `c : T := b` erased to the closed term `t`
by its certificate, obtained from `DefRealC`. Any `A`. -/
theorem OCX_def {nd : Nat} {T b : Expr (ζX nl np ns Ns ni N fl k j ar tg) nd 0} {t : LBTerm}
    (hE₂ : EnvWF ((ERX I).snoc (.def T b))) (hcl : closedn 0 t = true)
    (hD : DefRealC ((ERX I).snoc (.def T b))
      ((HRX hm hi I).snoc (defSem (ERX I) (MR hm hi (ρ)) (HRX hm hi I) b))
      (SR hm hi (ρ)) (EpXD iid flN nd t) Head.here)
    (A : Allow ((ζX nl np ns Ns ni N fl k j ar tg).snoc (.const .def nd))) :
    OpenCasesX ((ERX I).snoc (.def T b))
      ((HRX hm hi I).snoc (defSem (ERX I) (MR hm hi (ρ)) (HRX hm hi I) b))
      (SR hm hi (ρ)) (EpXD iid flN nd t) (canonPf ((ERX I).snoc (.def T b))) A := by
  have HS₂ := headSound_of_ok hE₂ (((mRX hm hi (ρ := ρ) I).defn).ok hE₂) ν0
  refine openCasesX_of_headOC _ hE₂ HS₂ (fun θ => ?_) A
  cases θ with
  | here => exact headOC_defC _ hE₂ hcl hD
  | there θ =>
    cases θ with
    | here =>
      exact headOC_there _ (HeadSem.extends_snoc _ _) (erExtendsP_EpXD iid flN nd t)
        (headOC_ERX hm hi I hI lev hlev law flN hflN)
    | there θ => exact nomatch θ

include hI hlev law hflN in
/-- **`OpenCasesX` for a block followed by a monomorphic definition, from the typing of its body
alone**: the definition is erased to the erasure of its body in `ERX I`, which the fundamental
theorem over `ERX I` (`OCX`) realises when the body's kept nodes are constructors and recursors. -/
theorem OCX_def_body {T b : Expr (ζX nl np ns Ns ni N fl k j ar tg) 0 0}
    (hE₂ : EnvWF ((ERX I).snoc (.def T b))) (hu : Uses (canonPf (ERX I)) ARX Ctx.nil b)
    (A : Allow ((ζX nl np ns Ns ni N fl k j ar tg).snoc (.const .def 0))) :
    OpenCasesX ((ERX I).snoc (.def T b))
      ((HRX hm hi I).snoc (defSem (ERX I) (MR hm hi (ρ)) (HRX hm hi I) b))
      (SR hm hi (ρ))
      (EpXD iid flN 0 (erS (EpX iid flN) (canonPf (ERX I)) Ctx.nil b))
      (canonPf ((ERX I).snoc (.def T b))) A := by
  have hbb : (ERX I)[.nil] ⊢ b : T := (entryWF_of_snoc hE₂).value
  have hb := ((real_fundamentalX (wfRX I hI) (HSRX hm hi (ρ := ρ) I hI) (canonPf_ok (wfRX I hI)) (hcRX flN)
    (OCX hm hi I hI lev hlev law flN hflN) hbb) .nil).1 hu
  have hcl := erS_closed (pf := canonPf (ERX I)) (hcRX (iid := iid) flN) Ctx.nil b
  exact OCX_def hm hi I hI lev hlev law flN hflN hE₂ hcl
    (defRealC_snoc_of_real _ hE₂ rfl hcl hb) A

end env

end NaturalModel.Struct3.SK.GP
