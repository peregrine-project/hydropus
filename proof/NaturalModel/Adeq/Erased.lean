import NaturalModel.Adeq.EntryK
import Pipeline.Front
import LM.Init.Numeral
import LM.Metalean.Instance
import EraseProof.Core.Glue

set_option autoImplicit false

/-!
# `ErasedAdequacy` from the glued model of `NaturalModel.Struct3`

`ErasedAdequacyS` is the statement `Middle.AllProg.ErasedAdequacy`, written here with its own
copies of `AdeqProg` and `natIndP'`, because `Middle` imports this package and not the converse.
`Middle.AllProg.Glue` identifies the two statements.

The fragment (`AdeqCert`): the Metalean environment is assembled from the blocks of
`NaturalModel.Struct3` (`Asm`), the term lies in its fragment (`InFrag`, `Uses`), `Nat`'s λ□ name
has no parameters to box, and the program that the pipeline's erasure emits passes the syntactic α-check against
the erasure `erS` at the names it declares (`alphaCheckK`). Nothing in the fragment evaluates the
source or the program.

`erasedAdequacy_glue`: `ErasedAdequacyS` for the programs of the fragment whose certificate has
the read-back `NatGlue`: a λ□ value realising the term's denotation in the glued tower is a unary
numeral `numL natIndP' m`, and `m` is the reading of the term in every set model. `NatGlue` is the
one step that relates the glued tower to Metalean's set models; `natGlue_of_deqt` (file `Transfer`)
discharges it for `DEQT` environments.
-/

namespace NaturalModel.Adeq

open Lean Erasure EraseProof Metalean Metalean.StructSemantics
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL InFrag Uses Allow Val ν0)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Anon (an anL)
open NaturalModel.Struct3.ParBox (ap apL)
open LM.Init (numL natTyM NatReading NatAbove)

/-! ## The statement of `Middle.AllProg.ErasedAdequacy` -/

/-- `Middle.AllProg.natIndP'`. -/
def natIndP' : InductiveId := { mutualBlockName := mutualBlockKername [``Nat], idx := 0 }

/-- `Middle.AllProg.AdeqProg`. -/
structure AdeqProg where
  P : List ConstantInfo
  ζ : Metalean.Sigs
  E : Metalean.Env ζ
  B : Binds ζ
  view : EnvView
  cfg : ErasureConfig
  e : Lean.Expr
  t : Metalean.Expr ζ 0 0
  ηN : Metalean.Head ζ (.inductive natSig)

/-- `Middle.AllProg.ErasedAdequacy`, word for word. -/
def ErasedAdequacyS.{u} (frag : AdeqProg → Prop) : Prop :=
  ∀ p : AdeqProg, frag p →
    ProgEnv p.P p.ζ p.E p.B → Metalean.EnvWF p.E → ViewAgrees p.view p.P →
    PreDefsOK p.E p.B p.view p.cfg p.P → TrM p.E p.B List.nil .nil List.nil p.e p.t →
    p.B ``Nat = some (.ind p.ηN 0) →
    p.E[.nil] ⊢ p.t : LM.Init.natTyM p.ηN →
    ∀ (lenv : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
      eraseEntry p.view p.cfg p.e = pure (.untyped lenv (some tb), inl) →
      ∃ n : Nat, LBEval defaultFlags lenv tb (LM.Init.numL natIndP' n) ∧
        ∀ (C : LM.SetInst.SetChain.{u}) (H : HeadSem p.ζ (LM.SetInst.metaleanModel C).tagged),
          Models (LM.SetInst.metaleanModel C).taggedQuot (LM.SetInst.metaleanModel C).blocksT
            p.E H →
          LM.Init.NatReading (LM.SetInst.metaleanModel C) p.E H p.ηN
            (LM.denC (LM.SetInst.metaleanModel C) p.E H p.t) n

/-! ## Numerals under `ap` and `an` -/

theorem ap_numL (np : Kername → Nat) {iid : InductiveId} (h : np iid.mutualBlockName = 0) :
    ∀ m, ap np (numL iid m) = numL iid m
  | 0 => by simp [numL, ap, apL, h, mkApps]
  | m + 1 => by
    simp only [numL, ap]
    rw [ap_numL np h m]
    simp [apL, h, mkApps]

theorem an_numL (iid : InductiveId) : ∀ m, an (numL iid m) = numL iid m
  | 0 => rfl
  | m + 1 => by
    simp only [numL, an, anL]
    rw [an_numL iid m]

/-- A term whose binders, made anonymous, give a numeral is that numeral. -/
theorem eq_numL_of_an {iid : InductiveId} : ∀ (m : Nat) {v : LBTerm}, an v = numL iid m →
    v = numL iid m
  | 0, v, h => by
    obtain ⟨as, rfl, e⟩ := an_inv_construct (y := v) h
    cases as with
    | nil => rfl
    | cons _ _ => simp [anL] at e
  | m + 1, v, h => by
    obtain ⟨f, a, rfl, e1, e2⟩ := an_inv_app h
    obtain ⟨as, rfl, e⟩ := an_inv_construct e1
    cases as with
    | nil => rw [eq_numL_of_an m e2]; rfl
    | cons _ _ => simp [anL] at e

/-! ## The fragment -/

/-- **The certificate of a program of the fragment.** STRUCT's assembly of the environment
(`Asm`, over a tower `κ` and the λ□ declarations `ρ.lenv`), the term in STRUCT's fragment, no
parameter boxes at `Nat`'s λ□ name, and the syntactic α-check of the emitted program at the
names it declares (`alphaCheckK`). -/
structure AdeqCert (p : AdeqProg) where
  κ : ℕ → Cardinal.{0}
  hm : StrictMono κ
  hi : ∀ n, (κ n).IsInaccessible
  ρ : RParams
  L : List (GBlk ρ)
  hL : LOK L
  hB : BEnv ρ
  H : HeadSem p.ζ (MR hm hi ρ)
  Ep : ErParams p.ζ
  hA : Asm hm hi L p.E H Ep
  A : Allow p.ζ
  np : Kername → Nat
  hnp : np natIndP'.mutualBlockName = 0
  hfr : InFrag p.t
  hu : Uses (pfL p.E) A Ctx.nil p.t
  hchk : alphaCheckK p.view p.cfg p.e np ρ.lenv (erS Ep (pfL p.E) Ctx.nil p.t) = true

/-- The relation of STRUCT's tower at the term's type `Nat`. -/
def AdeqCert.RelNat {p : AdeqProg} (c : AdeqCert p) (w : LBTerm) : Prop :=
  (SR c.hm c.hi c.ρ).RelO
    ((MR c.hm c.hi c.ρ).decode (den p.E (MR c.hm c.hi c.ρ) c.H ν0 Ctx.nil (natTyM p.ηN) Fin.elim0))
    (den p.E (MR c.hm c.hi c.ρ) c.H ν0 Ctx.nil p.t Fin.elim0) w

/-- **The read-back across the models** (the step from STRUCT's tower to Metalean's set models):
every λ□ value realising the term's denotation at `Nat` in STRUCT's tower is a unary numeral, and
its number is the term's reading in every set model of the environment. -/
def NatGlue.{u} {p : AdeqProg} (c : AdeqCert p) : Prop :=
  p.E[.nil] ⊢ p.t : natTyM p.ηN → NatAbove p.E p.ηN →
  ∀ w, Val c.ρ w → c.RelNat w → ∃ m, w = numL natIndP' m ∧
    ∀ (C : LM.SetInst.SetChain.{u}) (H : HeadSem p.ζ (LM.SetInst.metaleanModel C).tagged),
      Models (LM.SetInst.metaleanModel C).taggedQuot (LM.SetInst.metaleanModel C).blocksT p.E H →
      NatReading (LM.SetInst.metaleanModel C) p.E H p.ηN
        (LM.denC (LM.SetInst.metaleanModel C) p.E H p.t) m

/-! ## The theorem -/

/-- **`ErasedAdequacy` for the fragment, given the read-back `NatGlue`** and that `Nat`'s block
lies above `Prop` (`NatAbove`, a check of the block's level). -/
theorem erasedAdequacy_glue.{u} :
    ErasedAdequacyS.{u} (fun p => NatAbove p.E p.ηN ∧ ∃ c : AdeqCert p, NatGlue.{u} c) := by
  intro p ⟨hlev, c, hg⟩ _ _ _ _ _ _ hty lenv tb inl hrun
  obtain ⟨lenvE, tbE, inlE, hrunE, v, w, hv, hav, -, hval, hR⟩ :=
    adeq_entryK c.hm c.hi c.hL c.hB c.hA c.A c.np hty c.hfr c.hu rfl c.hchk
  have e := CoreM.pure_inj (hrun.symm.trans hrunE)
  injection e with e1 _
  injection e1 with e3 e4
  injection e4 with e5
  subst e3 e5
  obtain ⟨m, rfl, hread⟩ := hg hty hlev w hval hR
  rw [ap_numL c.np c.hnp, an_numL] at hav
  rw [eq_numL_of_an m hav] at hv
  exact ⟨m, hv, hread⟩

end NaturalModel.Adeq
