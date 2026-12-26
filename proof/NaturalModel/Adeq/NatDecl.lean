import NaturalModel.Adeq.NatReal

set_option autoImplicit false

/-!
# `NatRealizers` from the step that declares `Nat`

`natGBlk ζ₀ iid genv` is the block of STRUCT's list with `Nat`'s shape (one sort, constructors of
arities `0` and `1`, no ordinary fields, a recursive field of arity `0`), declared over a prefix
with signature `ζ₀`, under the λ□ name `iid` (`bNL` is the case of `EN`). When an
assembled environment declares `Nat`'s block `nBlock` by `Asm.snocG` at this block, the realizers
of the numerals are the λ□ numerals at that step (`natRealizers_here`), and they stay so along
every later entry (`natRealizersAt_map`, by Metalean's `den_map`). `NatDecl c` records the step
in the certificate; `natRealizers_of_decl` gives `NatRealizers c` from it.
-/

namespace NaturalModel.Adeq

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses Allow Val ν0 boxIf_of_not)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open NaturalModel.Struct3.Multi

open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mZ_typed mS_typed)
open LM.Init (numL natTyM NatAbove)
open NaturalModel.Can (DEQT)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams}

/-- The block of STRUCT's list with `Nat`'s shape. -/
def natGBlk (ζ₀ : Sigs) (iid : InductiveId)
    (genv : GEnvC ρ iid 2 (fun c => (fun _ => 0) c + c.val)) : GBlk ρ where
  ζ := ζ₀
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
  iid := iid
  genv := genv
  I := castI eN nBlock

/-- The realizers of numerals at the head `η` of `Nat` in `E`, `H`. -/
def NatRealizersAt {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρ))
    (η : Head ζ (.inductive natSig)) (iid : InductiveId) : Prop :=
  ∀ m w, Val ρ w →
    (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil (natTyM η) Fin.elim0))
      (den E (MR hm hi ρ) H ν0 Ctx.nil (natLitM η m) Fin.elim0) w →
    w = numL iid m

/-! ## Numerals -/

/-- The numerals `numX` are `numL`. -/
theorem numX_eq_numL (iid : InductiveId) : ∀ m, NaturalModel.Struct3.LitStruct.numX iid m = numL iid m
  | 0 => rfl
  | m + 1 => by rw [NaturalModel.Struct3.LitStruct.numX, numL, numX_eq_numL iid m]

/-! ## The step that declares `Nat` -/

/-- Every head allowed. -/
def allowAll (ζ : Sigs) : Allow ζ := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

section Here

variable {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ₀ : Sigs} {E₀ : Env ζ₀}
  {H₀ : HeadSem ζ₀ (MR hm hi ρ)} {Ep₀ : ErParams ζ₀}

include hL hB in
/-- **The realizers of numerals at the step that declares `Nat`.** -/
theorem natRealizers_here (a₀ : Asm hm hi L E₀ H₀ Ep₀) {iid : InductiveId}
    (genv : GEnvC ρ iid 2 (fun c => (fun _ => 0) c + c.val)) (hb : natGBlk ζ₀ iid genv ∈ L) :
    NatRealizersAt hm hi (E₀.snoc (.inductive nBlock))
      (H₀.snoc ((IndL hm hi L).sem E₀ H₀ nBlock)) Head.here iid := by
  intro m w _ hr
  have hc₀ := (a₀.inv hm hi hL hB).2.2.1
  have aN := a₀.snocG hm hi (natGBlk ζ₀ iid genv) hb hc₀ eN nBlock rfl (nBlock_wf _) (fun _ => 0)
    (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)
  have hinv := aN.inv hm hi hL hB
  have := genv
  have hn : ((E₀.snoc (.inductive nBlock)).get Head.here).block = nBlock := by
    simp! [Env.get, Entry.block]
  have h2 := NaturalModel.Struct3.LitStruct.real_natLitM (ρ := ρ) (iid := iid)
    (M := MR hm hi ρ) (S := SR hm hi ρ) (A := allowAll _) hinv.1
    (headSound_of_ok hinv.1 (hinv.2.1.ok hinv.1) ν0) hinv.2.2.1
    (openCasesX_asm hm hi hL hB aN (allowAll _)) (ηNat := Head.here) (fun _ _ _ => rfl)
    (by erw [hn]; simp) m
    (NaturalModel.Struct3.ListProp.uses_all _ (allowAll _) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) (fun _ => trivial) _ _)
  rw [numX_eq_numL] at h2
  obtain ⟨hs, hdec⟩ := decode_last hm hi hL hB a₀ nBlock (nBlock_wf _) (Γ := Ctx.nil)
    (γ := Fin.elim0) (s := 0) (ls := Fin.elim0) (ps := Fin.elim0) (is := Fin.elim0) (lev := 0) rfl
  have hr' : (SR hm hi ρ).RelO ⟨0 + 1, (SmL hm hi L).codeK hs⟩
      (den (E₀.snoc (.inductive nBlock)) (MR hm hi ρ) (H₀.snoc ((IndL hm hi L).sem E₀ H₀ nBlock))
        ν0 Ctx.nil (natLitM Head.here m) Fin.elim0) w := by
    rw [← hdec]; exact hr
  have h2' : (SR hm hi ρ).RelO ⟨0 + 1, (SmL hm hi L).codeK hs⟩
      (den (E₀.snoc (.inductive nBlock)) (MR hm hi ρ) (H₀.snoc ((IndL hm hi L).sem E₀ H₀ nBlock))
        ν0 Ctx.nil (natLitM Head.here m) Fin.elim0) (numL iid m) := by
    rw [← hdec]; exact h2
  exact relO_func_TI hm hi hL (b := natGBlk ζ₀ iid genv) hb eN nBlock rfl hs
    (fun _ _ _ t g₁ g₂ => rgtx_func_D hm hi (iid := iid) (hρ := genv)
      (fun _ _ f => ⟨⟨f, ⟨Fin.elim0, LM.Init.ctxVal_len_zero _ (by simp [natGBlk]) _⟩⟩, rfl⟩)
      t g₁ g₂) hr' h2'

end Here

/-! ## Along later entries -/

theorem natTyM_map {ζ₁ ζ : Sigs} (σ : ζ₁ ⟶ ζ) (η : Head ζ₁ (.inductive natSig)) :
    (natTyM η : Expr ζ₁ 0 0).map σ = natTyM (η.map σ) := by
  unfold natTyM
  rw [Expr.map]
  congr 1 <;> funext i <;> exact i.elim0

theorem natLitM_map {ζ₁ ζ : Sigs} (σ : ζ₁ ⟶ ζ) (η : Head ζ₁ (.inductive natSig)) :
    ∀ m, (natLitM η m : Expr ζ₁ 0 0).map σ = natLitM (η.map σ) m
  | 0 => by
    rw [natLitM, natLitM, Expr.map]
    congr 1 <;> funext i <;> exact i.elim0
  | m + 1 => by
    rw [natLitM, natLitM, Expr.map]
    congr 1 <;> funext i
    all_goals first
      | exact i.elim0
      | (obtain rfl : i = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
         exact natLitM_map σ η m)

/-- **The realizers of numerals stay the λ□ numerals along later entries.** -/
theorem natRealizersAt_map {ζ₁ ζ : Sigs} {E₁ : Env ζ₁} {E : Env ζ} (pre : Env.Prefix E₁ E)
    {H₁ : HeadSem ζ₁ (MR hm hi ρ)} {H : HeadSem ζ (MR hm hi ρ)} (hX : H₁.ExtendsP pre.sigs H)
    (hE : EnvWF E) {η : Head ζ₁ (.inductive natSig)}
    {iid : InductiveId} (h : NatRealizersAt hm hi E₁ H₁ η iid) :
    NatRealizersAt hm hi E H (η.map pre.sigs) iid := by
  intro m w hw hr
  apply h m w hw
  have hN : E₁[.nil] ⊢ (natTyM η : Expr ζ₁ 0 0) :
      .sort ((E₁.get η).block.level{(![] : Fin 0 → Level 0)}) :=
    .indDF (fun p => p.elim0) (fun i => i.elim0)
  have e1 := den_map pre hX hE (ν := ν0) (Γ := Ctx.nil) .nil hN Fin.elim0
  have e2 := den_map pre hX hE (ν := ν0) (Γ := Ctx.nil) .nil
    (EraseProof.OracleInfer.natLitM_typed (lps := List.nil) η m) Fin.elim0
  have e1' : den E (MR hm hi ρ) H ν0 Ctx.nil (natTyM (η.map pre.sigs)) Fin.elim0 =
      den E₁ (MR hm hi ρ) H₁ ν0 Ctx.nil (natTyM η) Fin.elim0 := by
    rw [← natTyM_map]; exact e1
  have e2' : den E (MR hm hi ρ) H ν0 Ctx.nil (natLitM (η.map pre.sigs) m) Fin.elim0 =
      den E₁ (MR hm hi ρ) H₁ ν0 Ctx.nil (natLitM η m) Fin.elim0 := by
    rw [← natLitM_map]; exact e2
  rw [e1', e2'] at hr
  exact hr

/-! ## The certificate of the `Nat` step -/

/-- **The step that declares `Nat`**, in the certificate's assembly: a prefix `E₀` assembled over
the same tower and list, `Nat`'s block `nBlock` declared after it at the list's block
`natGBlk ζ₀ natIndP' genv` (by `Asm.snocG`), and the environment of the program an extension of
`E₀.snoc nBlock` whose head values extend the prefix's, with `Nat`'s head the image of the
declared one. -/
def NatDecl {p : AdeqProg} (c : AdeqCert p) : Prop :=
  ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR c.hm c.hi c.ρ)) (Ep₀ : ErParams ζ₀)
    (_ : Asm c.hm c.hi c.L E₀ H₀ Ep₀)
    (genv : GEnvC c.ρ natIndP' 2 (fun c => (fun _ => 0) c + c.val))
    (_ : natGBlk ζ₀ natIndP' genv ∈ c.L) (pre : Env.Prefix (E₀.snoc (.inductive nBlock)) p.E),
    (H₀.snoc (sig := .inductive nSig) ((IndL c.hm c.hi c.L).sem E₀ H₀ nBlock)).ExtendsP pre.sigs c.H ∧
      p.ηN = (Head.here : Head (ζ₀.snoc (.inductive nSig)) (.inductive nSig)).map pre.sigs

/-- **`NatRealizers` from the certificate of the `Nat` step.** -/
theorem natRealizers_of_decl {p : AdeqProg} (c : AdeqCert p) (hd : NatDecl c) :
    NatRealizers c := by
  obtain ⟨ζ₀, E₀, H₀, Ep₀, a₀, genv, hb, pre, hX, hη⟩ := hd
  have h := natRealizers_here c.hm c.hi c.hL c.hB a₀ genv hb
  have h' := natRealizersAt_map c.hm c.hi pre hX (c.hA.inv c.hm c.hi c.hL c.hB).1 h
  rw [← hη] at h'
  exact h'

/-- **`ErasedAdequacy` for the fragment of `DEQT` environments with the certificate of the `Nat`
step**: no open step. -/
theorem erasedAdequacy_decl.{v} :
    ErasedAdequacyS.{v} (fun p => NatAbove p.E p.ηN ∧ DEQT p.E ∧ ∃ c : AdeqCert p, NatDecl c) :=
  fun p ⟨hlev, hD, c, hd⟩ => erasedAdequacy_deqt.{v} p ⟨hlev, hD, c, natRealizers_of_decl c hd⟩

/-- `Nat`'s block lies above `Prop` in an environment with the certificate of the `Nat` step. -/
theorem natAbove_of_decl {p : AdeqProg} (c : AdeqCert p) (hd : NatDecl c) : NatAbove p.E p.ηN := by
  obtain ⟨ζ₀, E₀, H₀, Ep₀, -, -, -, pre, -, hη⟩ := hd
  unfold NatAbove
  rw [hη, Env.get_map, Entry.block_map]
  have hn : ((E₀.snoc (.inductive nBlock)).get Head.here).block = nBlock := by
    simp! [Env.get, Entry.block]
  erw [hn]
  exact Nat.succ_ne_zero _

/-- **`ErasedAdequacy` for `DEQT` environments with the certificate of the `Nat` step.** -/
theorem erasedAdequacy_decl'.{v} :
    ErasedAdequacyS.{v} (fun p => DEQT p.E ∧ ∃ c : AdeqCert p, NatDecl c) :=
  fun p ⟨hD, c, hd⟩ => erasedAdequacy_decl.{v} p ⟨natAbove_of_decl c hd, hD, c, hd⟩

end NaturalModel.Adeq
