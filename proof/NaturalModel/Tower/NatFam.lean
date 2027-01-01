import NaturalModel.Tower.NatBlock
import EraseProof.Spec

/-!
# All blocks, with `Nat` realised by the run-time numbers

* `WN sel nm`: the relation family that is `RN` (numbers) on the trees of the blocks `Nat` that
  `sel` selects and the family `WU nm` of `BlockAll.lean` on every other block. A program may
  contain a second copy of `Nat`, which `sel` leaves to the λ□ constructors.
* `Certd.snocNat`: the step of a certified environment for the selected `Nat`;
  `Certd.snocErasedN`: the step for every other block.
* `NatAt`: the head `η` is a `Nat` realised by the numbers. `relO_nat`: the realizers at `Nat` are
  the pairs of the denotation of the literal `n` and `enc n`. So a literal of any size has a closed
  realizer of constant depth, although its denotation is that of a chain of successors.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3.SK.NT

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock nBlock_map nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi (QL)
open AsmNat (enc)

universe u

/-! ## Literals -/

theorem natLitM_zero {ζ : Sigs} {ℓ n : ℕ} (η : Head ζ (.inductive nSig)) :
    (natLitM η 0 : Expr ζ ℓ n) = mZ η := by
  rw [natLitM, mZ]
  congr 1 <;> (funext i; exact i.elim0)

theorem natLitM_succ {ζ : Sigs} {ℓ n : ℕ} (η : Head ζ (.inductive nSig)) (k : ℕ) :
    (natLitM η (k + 1) : Expr ζ ℓ n) = mS η (natLitM η k) := by
  rw [natLitM, mS]
  congr 1 <;> (funext i; exact i.elim0)

theorem natLit_typed {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive nSig)} {ℓ n : ℕ}
    {Γ : Ctx ζ ℓ 0 n} (hn : (E.get η).block = nBlock) : ∀ k, E[Γ] ⊢ natLitM η k : mN η
  | 0 => natLitM_zero (ζ := ζ) η ▸ mZ_typed hn
  | k + 1 => natLitM_succ (ζ := ζ) η k ▸ mS_typed hn (natLit_typed hn k)

section fam

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}

/-- Which blocks are the `Nat` of the run-time numbers. -/
abbrev Sel : Type := ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → Prop

/-- **The relation family for all blocks, numbers at the selected ones.** -/
def WN (sel : Sel) (nm : ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → InductiveId) :
    TreeRelK (MR hm hi ρ) LBTerm :=
  fun {_} E H {_} I us pv x t v => (sel E I ∧ RN t v) ∨ (¬ sel E I ∧ WU hm hi nm E H I us pv x t v)

/-- The interpretation of all blocks with the family `WN`. -/
noncomputable abbrev IndN (sel : Sel)
    (nm : ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → InductiveId) :
    IndInterp (MR hm hi ρ) := structInterpK (SKX hm hi (WN hm hi sel nm))

variable {sel : Sel} {nm : ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → InductiveId}

theorem wN_sel {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {ι : IndSig} {I : Inductive ζ ι}
    (h : sel E I) (us pv x) (t : Block.Tree E (MR hm hi ρ) H I us pv x) (v : LBTerm) :
    WN hm hi sel nm E H I us pv x t v ↔ RN t v := by
  simp only [WN, h, true_and, not_true_eq_false, false_and, or_false]

/-- **The certificate of every block that is not a selected `Nat`.** -/
theorem headOC_blockN {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {ι : IndSig}
    (I : Inductive ζ ι) (hs : ¬ sel E I) (hE : EnvWF E) (hI : InductiveWF E I)
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E (MR hm hi ρ) H ν)
    (hdecl : NeedsDecl I → GEnv ρ (nm E I) (NT ι.nsorts ι.nctors)
      (fun i => (ctorT ι i).nfields + (ctorT ι i).nrecFields))
    {Ep' : ErParams (ζ.snoc (.inductive ι))} (hEp : ErasesBlk I ρ (nm E I) Ep') :
    HeadOCc (SR hm hi ρ) (E.snoc (.inductive I)) (H.snoc ((IndN hm hi sel nm).sem E H I))
      Ep' Head.here := by
  have hE' : EnvWF (E.snoc (.inductive I)) := .snoc hE (.inductive hI)
  have hsm : ∀ us k, I.level.eval us = k + 1 → ∀ pv x, (SKX hm hi (WN hm hi sel nm)).Small k
      (Block.Tree E (MR hm hi ρ) H I us pv x) :=
    fun us k hk pv x => small_tree_of_wf _ hE hI (HS us) hk pv x
  rcases Classical.em (TupErased I) with hT | hT
  · exact fun {_} => headOCc_of_headOC (fun {_} => headOC_tupErased hm hi (WN hm hi sel nm) I hT
      (fun us pv x t v => by
        simp only [WN, WU, hs, hT, true_and, not_true_eq_false, not_false_eq_true, false_and,
          or_false, false_or])
      hsm hE' HS (hEp.tup hT).1 (hEp.tup hT).2)
  · exact fun {_} => headOC_notTup hm hi (WN hm hi sel nm) I hT (nm E I) hdecl
      (fun us pv x t v => by
        simp only [WN, WU, hs, hT, false_and, not_false_eq_true, true_and, false_or])
      hsm hE' HS hEp

/-! ## The heads of `Nat` -/

/-- The head `η` is a block `Nat` whose trees are realised by the numbers. -/
def NatAt (W : TreeRelK (MR hm hi ρ) LBTerm) {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρ))
    (η : Head ζ (.inductive nSig)) : Prop :=
  (E.get η).block = nBlock ∧ ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρ)),
    EnvWF E₀ ∧ (∀ us : Param 0 → ℕ, HeadSound E₀ (MR hm hi ρ) H₀ us) ∧
    (∀ us pv xi t v, W E₀ H₀ nBlock us pv xi t v ↔ RN t v) ∧
    (∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ nBlock us pv (SKX hm hi W) s c fv rv) ∧
    ∀ us pv iv, H.ind η 0 us pv iv =
      Block.indVal E₀ (MR hm hi ρ) H₀ nBlock us pv (SKX hm hi W) 0 iv

variable {W : TreeRelK (MR hm hi ρ) LBTerm}

theorem natAt_here {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} (hE : EnvWF E)
    (HS : ∀ us : Param 0 → ℕ, HeadSound E (MR hm hi ρ) H us)
    (hW : ∀ us pv xi t v, W E H nBlock us pv xi t v ↔ RN t v) :
    NatAt hm hi W (E.snoc (.inductive nBlock))
      (H.snoc ((structInterpK (SKX hm hi W)).sem E H nBlock)) Head.here :=
  ⟨nBlock_map _, _, E, H, hE, HS, hW, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem natAt_there {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {sig : Sig}
    {entry : Entry ζ sig} {v : SigSem (MR hm hi ρ) sig} {η : Head ζ (.inductive nSig)}
    (h : NatAt hm hi W E H η) : NatAt hm hi W (E.snoc entry) (H.snoc v) (.there η) := by
  obtain ⟨hn, ζ₀, E₀, H₀, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ζ₀, E₀, H₀, h1, h2, h3, h4, h5⟩
  show (((E.get η).map stepP).block) = nBlock
  rw [Entry.block_map, hn, nBlock_map]

section read

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {η : Head ζ (.inductive nSig)}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0)

include hE HS

/-- **The literal `k` is realised by `enc k`**, of any size. -/
theorem relO_lit (h : NatAt hm hi W E H η) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {γ : Fin n → (MR hm hi ρ).Obj} (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) : ∀ k : ℕ,
    (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (mN η) γ))
      (den E (MR hm hi ρ) H ν0 Γ (natLitM η k) γ) (enc k) := by
  obtain ⟨hn, ζ₀, E₀, H₀, hE₀, HS₀, hW, hHc, hHi⟩ := h
  have hsA : ∀ us pv x, (SKX hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρ) H₀ nBlock us pv x) :=
    fun us pv x => small_tree_of_wf _ hE₀ (nBlock_wf E₀) (HS₀ us) (levelN us) pv x
  intro k
  induction k with
  | zero =>
    rw [natLitM_zero]
    exact relO_zeroN hm hi hE HS hn hW hsA hHc hHi hΓ hγ
  | succ k ih =>
    rw [natLitM_succ]
    exact relO_succN hm hi hE HS hn hW hsA hHc hHi hΓ (mS_typed hn (natLit_typed hn k)) hγ ih

/-- **The realizers at `Nat`**: the literals with the encodings of their numbers. -/
theorem relO_nat (h : NatAt hm hi W E H η) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {γ : Fin n → (MR hm hi ρ).Obj} (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) {o : (MR hm hi ρ).Obj}
    {v : LBTerm} :
    (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (mN η) γ)) o v ↔
      ∃ k, o = den E (MR hm hi ρ) H ν0 Γ (natLitM η k) γ ∧ v = enc k := by
  refine ⟨fun hr => ?_, fun ⟨k, ho, hv⟩ => ho ▸ hv ▸ relO_lit hm hi hE HS h hΓ hγ k⟩
  obtain ⟨hn, ζ₀, E₀, H₀, hE₀, HS₀, hW, hHc, hHi⟩ := h
  have hsA : ∀ us pv x, (SKX hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρ) H₀ nBlock us pv x) :=
    fun us pv x => small_tree_of_wf _ hE₀ (nBlock_wf E₀) (HS₀ us) (levelN us) pv x
  have hI₀ : InductiveWF E₀ (nBlock (ζ := ζ₀)) := nBlock_wf E₀
  have hS0 : ∀ k, (nBlock (ζ := ζ₀)).level.eval Fin.elim0 = k + 1 → ∀ x,
      (SKX hm hi W).Small k (Block.Tree E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 x) := by
    intro k hk x
    obtain rfl : k = 0 := by rw [levelN] at hk; omega
    exact hsA _ _ x
  have key : ∀ {x : IdxSet (MR hm hi ρ) nSig}
      (t : Block.Tree E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 x) (k : ℕ), Num t k →
      Block.treeVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W) x t =
        den E (MR hm hi ρ) H ν0 Γ (natLitM η k) γ := by
    intro x t
    induction t with
    | sup x a ch ih =>
      obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
      obtain ⟨s, iv⟩ := x
      obtain rfl : s = 0 := Subsingleton.elim _ _
      have happ := Block.appChain_recFieldVals (S := SKX hm hi W) hE₀ hI₀ (HS₀ _) hS0
        ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch
      have htv := (Block.ctorVal_recFieldVals (S := SKX hm hi W) hS0
        ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch happ).symm
      intro k hv
      rcases c with _ | _ | c
      · obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
        obtain rfl : k = 0 := hv.1 rfl
        rw [natLitM_zero, htv, mZ, den_ctor, hHc]
        congr 1 <;> (funext i; exact i.elim0)
      · obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
        obtain ⟨k, rfl, hrt⟩ := hv.2 (by simp)
        have hpos : Nonempty (Block.Pos E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0
            ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩) := by
          refine ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, ?_⟩⟩
          have h := hfv.1
          show CtxVal E₀ (MR hm hi ρ) H₀ Fin.elim0 (Block.fieldCtx nBlock 0 ⟨0 + 1, hc⟩ ++
            (Ctx.nil : Ctx ζ₀ 0 (nSig.nparams + (nSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
              (nSig.nparams + (nSig.ctors 0 ⟨0 + 1, hc⟩).nfields + 0)))
            (Fin.append (Fin.append (Fin.elim0 : Fin 0 → (MR hm hi ρ).Obj) Fin.elim0)
              (Fin.elim0 : Fin 0 → (MR hm hi ρ).Obj))
          rw [Fin.append_elim0]
          exact h
        obtain ⟨⟨⟨f, hf⟩, tv, htv'⟩⟩ := hpos
        obtain rfl : f = 0 := by
          have h := hf
          simp at h
          omega
        obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
        have hT := (happ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).trans
          (ih ⟨⟨0, hf⟩, Fin.elim0, htv'⟩ k (hrt _))
        rw [natLitM_succ, htv, mS, den_ctor, hHc]
        congr 1
        · funext i; exact i.elim0
        · funext i; exact i.elim0
        · funext i; exact i.elim0
        · funext f
          fin_cases f
          exact hT
      · exact absurd hc (by simp)
  rw [decode_N hm hi hsA hHi γ Fin.elim0] at hr
  obtain ⟨y, rfl, hr⟩ := hr
  obtain ⟨k, rfl, hk⟩ := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W (hsA _ _ _) y _).1 hr)
  refine ⟨k, ?_, rfl⟩
  rw [← key _ k hk, treeVal_eqN hm hi hsA, Equiv.symm_apply_apply]

end read

end fam

end NaturalModel.Struct3.SK.NT

namespace NaturalModel.Struct3.Certd

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock nBlock_wf)
open NaturalModel.SetModel.Real (RParams ErParams)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK NaturalModel.Struct3.SK.GP NaturalModel.Struct3.SK.NT
open NaturalModel.Struct3.Multi (QL)

universe u

variable {κ : ℕ → Cardinal.{u}} {hm : StrictMono κ} {hi : ∀ n, (κ n).IsInaccessible} {ρ : RParams}
  {sel : Sel} {nm : ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → InductiveId}
  {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} {C : HeadClass ζ}

/-- **`Nat` realised by the run-time numbers** is a step of a certified environment, for every
erasure of its constructors and its recursor with the runs `ErNat`. -/
theorem snocNat (h : Certd (SR hm hi ρ) (QL hm hi ρ) (IndN hm hi sel nm) E H Ep C)
    (hs : sel E nBlock) {cs : ℕ → ℕ → List LBTerm → LBTerm} {r : ℕ → List LBTerm → LBTerm → LBTerm}
    (hEr : ErNat ρ cs r)
    (hcs : ∀ s c k args, (∀ a ∈ args, closedn k a = true) → closedn k (cs s c args) = true)
    (hr : ∀ s k ms m, (∀ a ∈ ms, closedn k a = true) → closedn k m = true →
      closedn k (r s ms m) = true) :
    Certd (SR hm hi ρ) (QL hm hi ρ) (IndN hm hi sel nm) (E.snoc (.inductive nBlock))
      (H.snoc ((IndN hm hi sel nm).sem E H nBlock)) (Multi.EpSnocC Ep cs r) (C.snoc True) :=
  h.snocCert (.snoc h.wf (.inductive (nBlock_wf E))) h.model.ind (Multi.erExtendsP_EpSnocC _ _ _)
    (Multi.EpSnocC_closed h.closed hcs hr)
    fun _ => headOC_natEnc hm hi (WN hm hi sel nm) (wN_sel hm hi hs) h.wf h.sound hEr

/-- `Certd.snocErased` in the interpretation with numbers: every block that is not selected. -/
theorem snocErasedN (h : Certd (SR hm hi ρ) (QL hm hi ρ) (IndN hm hi sel nm) E H Ep C) {ι : IndSig}
    (I : Inductive ζ ι) (hs : ¬ sel E I) (hI : InductiveWF E I)
    (hdecl : NeedsDecl I → GEnv ρ (nm E I) (NT ι.nsorts ι.nctors)
      (fun i => (ctorT ι i).nfields + (ctorT ι i).nrecFields))
    {Ep' : ErParams (ζ.snoc (.inductive ι))} (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep')
    (hc : Ep'.Closed) (hEp : ErasesBlk I ρ (nm E I) Ep') :
    Certd (SR hm hi ρ) (QL hm hi ρ) (IndN hm hi sel nm) (E.snoc (.inductive I))
      (H.snoc ((IndN hm hi sel nm).sem E H I)) Ep' (C.snoc True) :=
  h.snocCert (.snoc h.wf (.inductive hI)) h.model.ind hext hc
    fun _ => headOC_blockN hm hi I hs h.wf hI h.sound hdecl hEp

/-- `snocErasedN` for the reference erasure `EpBlk`. -/
theorem snocBlockN (h : Certd (SR hm hi ρ) (QL hm hi ρ) (IndN hm hi sel nm) E H Ep C) {ι : IndSig}
    (I : Inductive ζ ι) (hs : ¬ sel E I) (hI : InductiveWF E I)
    (hdecl : NeedsDecl I → GEnv ρ (nm E I) (NT ι.nsorts ι.nctors)
      (fun i => (ctorT ι i).nfields + (ctorT ι i).nrecFields)) :
    Certd (SR hm hi ρ) (QL hm hi ρ) (IndN hm hi sel nm) (E.snoc (.inductive I))
      (H.snoc ((IndN hm hi sel nm).sem E H I)) (EpBlk I Ep (nm E I)) (C.snoc True) :=
  h.snocErasedN I hs hI hdecl (erExtendsP_EpBlk I Ep _) (EpBlk_closed I h.closed _)
    (erasesBlk_EpBlk I ρ Ep _)

end NaturalModel.Struct3.Certd
