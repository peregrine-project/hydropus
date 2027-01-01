import NaturalModel.Struct3.BlockAll
import NaturalModel.Struct3.SK.NatSKRec
import Asm.Nat.Enc

/-!
# `Nat` realised by the run-time numbers

* `Num t n`: the tree `t` of a block is the number `n` (constructor `0` is zero, every other
  constructor the successor of its recursive fields).
* `RN t v`: `v` is the encoding `enc` of the number of `t`. A number has one realizer, whatever its
  size, and no constructor of λ□ occurs in it.
* `ErNat ρ cs r`: the constructors of `Nat` may be erased to `cs` and its recursor to `r`. The
  conditions speak of runs only.
* `headOC_natEnc`: the certificate of the block of `Nat` for every relation family that is `RN` on its
  trees, over any evaluation system.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3.SK.NT

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock nBlock_map nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.NatK (ΓN1 ihN ΓN2 codN hΓ1 hΓ2 ihN_typed codN_typed piN_typed
  caseFnType_zeroG caseFnType_succG motiveType_G)
open AsmNat (enc)

universe u

/-! ## The number of a tree -/

/-- The tree `t` is the number `n`. -/
def Num {M : StructModel.{u}} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig}
    {I : Inductive ζ ι} {us : Fin ι.nlevels → ℕ} {pv : Fin ι.nparams → M.Obj} {x : IdxSet M ι}
    (t : Block.Tree E M H I us pv x) : ℕ → Prop :=
  IW.rec (motive := fun _ _ => ℕ → Prop)
    (fun _ a _ ih n => (a.1.val = 0 → n = 0) ∧ (a.1.val ≠ 0 → ∃ m, n = m + 1 ∧ ∀ p, ih p m)) t

/-- **The relation of a tree of `Nat`**: the encoding of its number. -/
def RN {M : StructModel.{u}} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig}
    {I : Inductive ζ ι} {us : Fin ι.nlevels → ℕ} {pv : Fin ι.nparams → M.Obj} {x : IdxSet M ι}
    (t : Block.Tree E M H I us pv x) (v : LBTerm) : Prop := ∃ n, v = enc n ∧ Num t n

section enc

variable (ρ : RParams)

theorem ev_enc (n : ℕ) : Ev ρ (enc n) (enc n) := by
  unfold AsmNat.enc
  split
  · exact Ev.mk .prim
  · exact Ev.atom (by simp [AsmNat.limbVal, lbAtom])

theorem val_enc (n : ℕ) : Val ρ (enc n) :=
  ⟨⟨ev_enc ρ n, fun _ h => Ev.det h (ev_enc ρ n)⟩, AsmNat.enc_closed0 n⟩

end enc

/-- **`cs` erases the constructors of `Nat` and `r` its recursor**: zero runs to `enc 0`, the
successor of a term with the value `enc n` to `enc (n + 1)`, and the recursor has the runs of the
two rules of `Nat.rec` on the encodings. -/
structure ErNat (ρ : RParams) (cs : ℕ → ℕ → List LBTerm → LBTerm)
    (r : ℕ → List LBTerm → LBTerm → LBTerm) : Prop where
  substC : ∀ c args (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
    substl σ (cs 0 c args) = cs 0 c (args.map (substl σ))
  zero : Ev ρ (cs 0 0 ([])) (enc 0)
  succ : ∀ a n, Ev ρ a (enc n) → Ev ρ (cs 0 1 ([a])) (enc (n + 1))
  substR : ∀ x₀ x₁ m (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
    closedn σ.length x₀ = true → closedn σ.length x₁ = true → closedn σ.length m = true →
    ∀ v, Ev ρ (r 0 ([substl σ x₀, substl σ x₁]) (substl σ m)) v → Ev ρ (substl σ (r 0 ([x₀, x₁]) m)) v
  recZ : ∀ x₀ x₁ m z s, closedn 0 x₀ = true → closedn 0 x₁ = true → closedn 0 m = true →
    Ev ρ x₀ z → Val ρ z → Ev ρ x₁ s → Val ρ s → Ev ρ m (enc 0) → Ev ρ (r 0 ([x₀, x₁]) m) z
  recS : ∀ x₀ x₁ m z s n, closedn 0 x₀ = true → closedn 0 x₁ = true → closedn 0 m = true →
    Ev ρ x₀ z → Val ρ z → Ev ρ x₁ s → Val ρ s → Ev ρ m (enc (n + 1)) →
    ∀ v, Ev ρ (.app (.app s (enc n)) (r 0 ([z, s]) (enc n))) v → Ev ρ (r 0 ([x₀, x₁]) m) v

section block

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)}
  {W : TreeRelK (MR hm hi ρ) LBTerm}

theorem levelN (us : Fin 0 → ℕ) : (nBlock (ζ := ζ₀)).level.eval us = 0 + 1 := rfl

theorem idxN (x : IdxSet (MR hm hi ρ) nSig) : x = ⟨0, Fin.elim0⟩ := by
  obtain ⟨s, iv⟩ := x
  obtain rfl : s = 0 := Subsingleton.elim _ _
  congr
  funext i; exact i.elim0

section transfer

variable (hsA : ∀ us pv x, (SKX hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρ) H₀ nBlock us pv x))

theorem num_transfer {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj}
    {x1 x2 : IdxSet (MR hm hi ρ) nSig} (hx : x1 = x2)
    (y1 : (MR hm hi ρ).Elt ⟨1, (SKX hm hi W).codeK (hsA us pv x1)⟩)
    (y2 : (MR hm hi ρ).Elt ⟨1, (SKX hm hi W).codeK (hsA us pv x2)⟩)
    (h : (MR hm hi ρ).enc _ y1 = (MR hm hi ρ).enc _ y2) (n : ℕ) :
    Num ((SKX hm hi W).codeKEquiv (hsA us pv x1) y1) n →
      Num ((SKX hm hi W).codeKEquiv (hsA us pv x2) y2) n := by
  subst hx
  obtain rfl := (MR hm hi ρ).enc_inj _ h
  exact id

theorem treeVal_eqN {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj} {x : IdxSet (MR hm hi ρ) nSig}
    (t : Block.Tree E₀ (MR hm hi ρ) H₀ nBlock us pv x) :
    Block.treeVal E₀ (MR hm hi ρ) H₀ nBlock us pv (SKX hm hi W) x t =
      (MR hm hi ρ).enc ⟨1, (SKX hm hi W).codeK (hsA us pv x)⟩
        (((SKX hm hi W).codeKEquiv (hsA us pv x)).symm t) := by
  unfold Block.treeVal
  rw [levelN]
  dsimp only
  rw [dif_pos (fun y => hsA us pv y)]

end transfer

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive nSig)}
  {H : HeadSem ζ (MR hm hi ρ)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0)
  (hn : (E.get ηN).block = nBlock)
  (hWN : ∀ us pv xi t v, W E₀ H₀ nBlock us pv xi t v ↔ RN t v)
  (hsA : ∀ us pv x, (SKX hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρ) H₀ nBlock us pv x))
  (hHc : ∀ s c us pv fv rv, H.ctor ηN s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρ) H₀ nBlock us pv (SKX hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηN 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρ) H₀ nBlock us pv (SKX hm hi W) 0 iv)
  {Ep : ErParams ζ}

/-! ## The constructors -/

include hsA hHi in
/-- The value of `Nat`, in every context. -/
theorem decode_N {n : ℕ} {Γ : Ctx ζ 0 0 n} (γ : Fin n → (MR hm hi ρ).Obj)
    (iv : Fin 0 → (MR hm hi ρ).Obj) :
    (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (mN ηN) γ) =
      ⟨1, (SKX hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, iv⟩)⟩ := by
  simp only [mN, den_ind]
  rw [hHi]
  unfold Block.indVal
  rw [levelN]
  dsimp only
  rw [dif_pos (hsA _ _ _), (MR hm hi ρ).decode_tyVal]
  congr 3 <;> first | (funext i; exact i.elim0) | skip

include hE HS hn hWN hsA hHc hHi in
/-- **The value of `zero`** is realised by `enc 0`. -/
theorem relO_zeroN {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {γ : Fin n → (MR hm hi ρ).Obj}
    (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) :
    (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (mN ηN) γ))
      (den E (MR hm hi ρ) H ν0 Γ (mZ ηN) γ) (enc 0) := by
  have hty : E[Γ] ⊢ mZ ηN : mN ηN := mZ_typed hn
  have hT : E[Γ] ⊢ mN ηN : .sort (.succ .zero) := indN_typed hn
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi ρ) H ν0 Γ (mZ ηN) γ =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W) 0 0
        Fin.elim0 Fin.elim0 := by
    rw [mZ, den_ctor, hHc]
    congr 1 <;> (funext i; exact i.elim0)
  have hne : Block.ctorVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W) 0 0
      Fin.elim0 Fin.elim0 ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi ρ).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [levelN] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 0 0 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0
        (SKX hm hi W) 0 (fun x => hsA _ _ x) 0 0 Fin.elim0 Fin.elim0 := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_N hm hi hsA hHi γ (Block.tgt E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 0 0
    Fin.elim0)]
  refine (SR hm hi ρ).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWN _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  exact ⟨0, rfl, fun _ => rfl, fun h0 => absurd rfl h0⟩

include hE HS hn hWN hsA hHc hHi in
/-- **The value of `succ t`** is realised by `enc (k + 1)`, when that of `t` is by `enc k`. -/
theorem relO_succN {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    (hty : E[Γ] ⊢ mS ηN t : mN ηN) {γ : Fin n → (MR hm hi ρ).Obj}
    (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) {k : ℕ}
    (hrt : (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (mN ηN) γ))
      (den E (MR hm hi ρ) H ν0 Γ t γ) (enc k)) :
    (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (mN ηN) γ))
      (den E (MR hm hi ρ) H ν0 Γ (mS ηN t) γ) (enc (k + 1)) := by
  have hT : E[Γ] ⊢ mN ηN : .sort (.succ .zero) := indN_typed hn
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi ρ) H ν0 Γ (mS ηN t) γ =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W) 0 1
        Fin.elim0 (fun _ => den E (MR hm hi ρ) H ν0 Γ t γ) := by
    rw [mS, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
  have hne : Block.ctorVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W) 0 1
      Fin.elim0 (fun _ => den E (MR hm hi ρ) H ν0 Γ t γ) ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi ρ).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [levelN] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 0 1 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0
        (SKX hm hi W) 0 (fun x => hsA _ _ x) 0 1 Fin.elim0
        (fun _ => den E (MR hm hi ρ) H ν0 Γ t γ) := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_N hm hi hsA hHi γ (Block.tgt E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 0 1
    Fin.elim0)]
  refine (SR hm hi ρ).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWN _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  refine ⟨k + 1, rfl, fun h0 => by simp at h0, fun _ => ⟨k, rfl, fun p => ?_⟩⟩
  rw [decode_N hm hi hsA hHi γ Fin.elim0] at hrt
  obtain ⟨y1, hy1, hr1⟩ := hrt
  obtain ⟨k', hk', hr1'⟩ := (hWN _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y1 _).1 hr1)
  obtain rfl := AsmNat.enc_injective hk'
  refine num_transfer hm hi hsA (idxN hm hi _).symm y1 _ ?_ k hr1'
  rw [hy1]
  erw [StructModel.enc_toElt]
  rcases p with ⟨f, tv, htv⟩
  fin_cases f
  rfl

/-! ## The recursor along trees -/

section claim

variable (hE₀ : EnvWF E₀) (HS₀ : ∀ us : Param 0 → ℕ, HeadSound E₀ (MR hm hi ρ) H₀ us)
  {cs : ℕ → ℕ → List LBTerm → LBTerm} {r : ℕ → List LBTerm → LBTerm → LBTerm} (hEr : ErNat ρ cs r)
  {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hl0 : l.eval ν0 ≠ 0) (hmt : E[Γ] ⊢ m : .forallE (mN ηN) (.sort l))
  {γ : Fin n → (MR hm hi ρ).Obj} (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ)
  {minsv : (s : Fin 1) → Fin (nSig.nctors s) → (MR hm hi ρ).Obj} {zv sv : LBTerm}
  (hZ : Val ρ zv ∧ (SR hm hi ρ).RelO
    ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (.app m (mZ ηN)) γ)) (minsv 0 0) zv)
  (hS : Val ρ sv ∧ (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
    (.forallE (mN ηN) (.forallE (ihN m) (codN ηN m))) γ)) (minsv 0 1) sv)
include hsA hE₀ HS₀ hWN hE HS hn hHc hHi hEr hΓ hl0 hmt hγ hZ hS

set_option Elab.async false in
/-- **The recursor of `Nat` along trees**: at the number of the tree it runs to a realizer of the
value of the recursor at the tree. -/
theorem rec_claimN :
    ∀ {x : IdxSet (MR hm hi ρ) nSig}
      (t : Block.Tree E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 x) (k : ℕ), Num t k →
      ∀ x₀ x₁ a : LBTerm, closedn 0 x₀ = true → closedn 0 x₁ = true → closedn 0 a = true →
        Ev ρ x₀ zv → Ev ρ x₁ sv → Ev ρ a (enc k) →
        CompR ρ ((SR hm hi ρ).RelO ((MR hm hi ρ).decode ((MR hm hi ρ).app
          (den E (MR hm hi ρ) H ν0 Γ m γ)
          (Block.treeVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W) x t)))
          (Block.recVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W)
            (l.eval ν0) minsv x t))
          (r 0 ([x₀, x₁]) a) := by
  intro x t
  have hI₀ : InductiveWF E₀ (nBlock (ζ := ζ₀)) := nBlock_wf E₀
  have hS0 : ∀ k, (nBlock (ζ := ζ₀)).level.eval Fin.elim0 = k + 1 → ∀ x,
      (SKX hm hi W).Small k (Block.Tree E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 x) := by
    intro k hk x
    obtain rfl : k = 0 := by rw [levelN] at hk; omega
    exact hsA _ _ x
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    have htv := (Block.ctorVal_recFieldVals (S := SKX hm hi W) hS0
      ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch
      (Block.appChain_recFieldVals hE₀ hI₀ (HS₀ _) hS0 _ _ ch)).symm
    intro k hv x₀ x₁ a hx₀ hx₁ hac he₀ he₁ hea
    rcases c with _ | _ | c
    · -- `zero`
      obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have hL := htv.trans (show _ = den E (MR hm hi ρ) H ν0 Γ (mZ ηN) γ by
        rw [mZ, den_ctor, hHc]
        congr 1 <;> (funext i; exact i.elim0))
      have hZ2 := hZ.2
      rw [den_app, ← hL] at hZ2
      obtain rfl : k = 0 := hv.1 rfl
      have hev := hEr.recZ x₀ x₁ a zv sv hx₀ hx₁ hac he₀ hZ.1 he₁ hS.1 hea
      refine ⟨⟨zv, hev⟩, fun r hr => ?_⟩
      rw [Ev.det hr hev]
      exact ⟨hZ.1, hZ2⟩
    · -- `succ`
      obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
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
      have happ := Block.appChain_recFieldVals (S := SKX hm hi W) hE₀ hI₀ (HS₀ _) hS0 _ _ ch
      have hT : Block.recFieldVals E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0
          (SKX hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ =
          Block.treeVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W) _
            (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) :=
        happ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩
      have hIH : Block.ihVals E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0
            (SKX hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ =
          Block.recVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W)
            (l.eval ν0) minsv _ (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) := by
        unfold Block.ihVals
        erw [lamLv_nil]
        exact dif_pos htv'
      set T := Block.recFieldVals E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0
          (SKX hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ with hTdef
      set IH := Block.ihVals E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0
            (SKX hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ with hIHdef
      have hrT : (SR hm hi ρ).RelO ((MR hm hi ρ).decode
          (den E (MR hm hi ρ) H ν0 Γ (mN ηN) γ)) T (enc k) := by
        rw [decode_N hm hi hsA hHi γ (Block.src E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2]
        rw [hT, treeVal_eqN hm hi hsA]
        exact (SR hm hi ρ).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2
          ((hWN _ _ _ _ _).2 (by erw [Equiv.apply_symm_apply]; exact ⟨k, rfl, hrt _⟩)))
      have hγ1 : CtxVal E (MR hm hi ρ) H ν0 (ΓN1 ηN Γ)
          (Fin.snoc (α := fun _ => (MR hm hi ρ).Obj) γ T) :=
        ctxVal_init.2 ⟨hγ, (SR hm hi ρ).relO_mem hrT⟩
      have hdI : den E (MR hm hi ρ) H ν0 (ΓN1 ηN Γ) (ihN m)
          (Fin.snoc (α := fun _ => (MR hm hi ρ).Obj) γ T) =
          (MR hm hi ρ).app (den E (MR hm hi ρ) H ν0 Γ m γ) T := by
        simp only [ihN, den_app, den_var, Fin.snoc_last]
        rw [den_wk hE hΓ ⟨_, mN_typed hn⟩ hmt]
      have CI := ih ⟨⟨0, hf⟩, Fin.elim0, htv'⟩ k (hrt _) zv sv (enc k) hZ.1.2 hS.1.2
        (AsmNat.enc_closed0 k) hZ.1.1.1 hS.1.1.1 (ev_enc ρ k)
      have hl2 : (Level.imax l l).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl0
      have C1 := comp_app_val (S := SR hm hi ρ) hE HS hΓ (mN_typed hn) (piN_typed hn hΓ hmt)
        hl2 hγ hS.2 (val_enc ρ k) hrT
      have D3 := compR_app ρ C1.1 CI.1 (fun wf wI hwf hwI => by
        obtain ⟨-, hrf⟩ := C1.2 wf hwf
        obtain ⟨hvI, hrI⟩ := CI.2 wI hwI
        exact comp_app_val (S := SR hm hi ρ) hE HS (hΓ1 hn hΓ) (ihN_typed hn hΓ hmt)
          (codN_typed hn hΓ hmt) hl0 hγ1 (x := IH) hrf hvI (by rw [hdI, hT, hIH]; exact hrI))
      have hdC : den E (MR hm hi ρ) H ν0 (ΓN2 ηN Γ m) (codN ηN m)
          (Fin.snoc (α := fun _ => (MR hm hi ρ).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρ).Obj) γ T) IH) =
          (MR hm hi ρ).app (den E (MR hm hi ρ) H ν0 Γ m γ)
            (Block.ctorVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W) 0
              ⟨0 + 1, hc⟩ Fin.elim0
              (Block.recFieldVals E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0
                (SKX hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ch)) := by
        simp only [codN, den_app, den_ctor]
        rw [den_wk hE (hΓ1 hn hΓ) ⟨_, ihN_typed hn hΓ hmt⟩ (hmt.wk (mN ηN)),
          den_wk hE hΓ ⟨_, mN_typed hn⟩ hmt, hHc]
        congr 1
        congr 1
        · funext i; exact i.elim0
        · funext i; exact i.elim0
        · funext i; exact i.elim0
        · funext f
          fin_cases f
          simp [den_var, Fin.snoc, T]
      refine compR_fwd (fun v hv => hEr.recS x₀ x₁ a zv sv k hx₀ hx₁ hac he₀ hZ.1 he₁ hS.1 hea v hv) ?_
      refine compR_mono ρ (fun w hw => ?_) D3
      rw [hdC] at hw
      rw [htv]
      erw [Block.recVal_sup]
      exact hw
    · exact absurd hc (by simp)

end claim

/-! ## The nodes -/

variable (hE₀ : EnvWF E₀) (HS₀ : ∀ us : Param 0 → ℕ, HeadSound E₀ (MR hm hi ρ) H₀ us)
  (hHr : ∀ us u pv mv mins iv maj, H.recr ηN 0 us u pv mv mins iv maj =
    recrVal (SKX hm hi W) ζ₀ E₀ H₀ nSig nBlock 0 us u pv mv mins iv maj)
  (hEp : ErNat ρ (Ep.ctor ηN) (Ep.recr ηN)) (hcl : Ep.Closed)

include hE HS hn hWN hsA hHc hHi hEp in
/-- **`zero`**. -/
theorem real_zeroN {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (mZ ηN) (mN ηN) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (mZ ηN) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ (mZ_typed hn) (indN_typed hn)).not.2 (by simp)
  have her : substl σ (erS Ep (canonPf E) Γ (mZ ηN)) = Ep.ctor ηN 0 0 ([]) := by
    have hpf' := hpf
    rw [mZ] at hpf'
    rw [mZ, erS, boxIf_of_not hpf']
    exact hEp.substC 0 _ σ (rctx_closed hσ)
  rw [her]
  exact compR_fwd (fun v hv => by
    obtain rfl := (val_enc ρ 0).1.2 v hv; exact hEp.zero)
    (compR_val ρ (val_enc ρ 0) (relO_zeroN hm hi hE HS hn hWN hsA hHc hHi hΓ hγ))

include hE HS hn hWN hsA hHc hHi hEp in
/-- **`succ t`**. -/
theorem real_succN {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    (hty : E[Γ] ⊢ mS ηN t : mN ηN)
    (iht : Real E H (SR hm hi ρ) Ep (canonPf E) Γ t (mN ηN)) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (mS ηN t) (mN ηN) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (mS ηN t) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty (indN_typed hn)).not.2 (by simp)
  have her : substl σ (erS Ep (canonPf E) Γ (mS ηN t)) =
      Ep.ctor ηN 0 1 ([substl σ (erS Ep (canonPf E) Γ t)]) := by
    have hpf' := hpf
    rw [mS] at hpf'
    rw [mS, erS, boxIf_of_not hpf']
    refine (hEp.substC 1 _ σ (rctx_closed hσ)).trans ?_
    simp [List.ofFn_succ]
  rw [her]
  obtain ⟨wt, hwt⟩ := (iht γ σ hσ).1
  obtain ⟨-, hrt⟩ := (iht γ σ hσ).2 wt hwt
  have hrt' := hrt
  rw [decode_N hm hi hsA hHi γ Fin.elim0] at hrt'
  obtain ⟨y1, -, hr1⟩ := hrt'
  obtain ⟨k, rfl, -⟩ := (hWN _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W (hsA _ _ _) y1 _).1 hr1)
  exact compR_fwd (fun v hv => by
    obtain rfl := (val_enc ρ (k + 1)).1.2 v hv; exact hEp.succ _ k hwt)
    (compR_val ρ (val_enc ρ (k + 1)) (relO_succN hm hi hE HS hn hWN hsA hHc hHi hΓ hty hγ hrt))

include hsA hE₀ HS₀ hWN hE HS hn hHc hHi hHr hEp hcl in
/-- **The recursor of `Nat`**. -/
theorem real_recrN {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin nSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin nSig.nparams → Expr ζ 0 n} {ms : Fin nSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin nSig.nsorts) → Fin (nSig.nctors s) → Expr ζ 0 n}
    {is : Fin (nSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηN).block.motiveType ηN ls ps l s)
    (hmaj : E[Γ] ⊢ maj : .ind ηN s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηN s ls l ps' ms' mins' is' maj' ≡ .recr ηN s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηN).block.caseFnType ηN ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηN s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi ρ) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηN).block.caseFnType ηN ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρ) Ep (canonPf E) Γ maj' (.ind ηN s ls ps is)) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (.recr ηN s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl0 : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl0
  have hp : canonPf E Γ (.recr ηN s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl0
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : ps = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : is = Fin.elim0 := funext fun i => i.elim0
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hσc := rctx_closed hσ
  have hσl := rctx_len hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      [erS Ep (canonPf E) Γ (mins' 0 0), erS Ep (canonPf E) Γ (mins' 0 1)] := by
    simp [List.ofFn_succ]
  have hc0 : ∀ e : Expr ζ 0 n, closedn σ.length (erS Ep (canonPf E) Γ e) = true := fun e => by
    rw [hσl]; exact erS_closed hcl Γ e
  have hc1 : ∀ e : Expr ζ 0 n, closedn 0 (substl σ (erS Ep (canonPf E) Γ e)) = true := fun e =>
    TargetLift.closedn_substl σ _ 0 hσc (by rw [Nat.zero_add]; exact hc0 e)
  rw [erS, boxIf_of_not hp, hL]
  refine compR_fwd (fun v hv => hEp.substR _ _ _ σ hσc (hc0 _) (hc0 _) (hc0 _) v hv) ?_
  obtain ⟨zv, hzv⟩ := (ihmins 0 0 γ σ hσ).1
  obtain ⟨hZv, hZr⟩ := (ihmins 0 0 γ σ hσ).2 zv hzv
  obtain ⟨sv, hsv⟩ := (ihmins 0 1 γ σ hσ).1
  obtain ⟨hSv, hSr⟩ := (ihmins 0 1 γ σ hσ).2 sv hsv
  obtain ⟨w, hw'⟩ := (ihmaj γ σ hσ).1
  obtain ⟨-, hwr⟩ := (ihmaj γ σ hσ).2 w hw'
  rw [(snd hE HS hΓ hmaj' hγ).1] at hwr
  have hdec : (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
      (.ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0) γ) =
      ⟨1, (SKX hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)⟩ :=
    decode_N hm hi hsA hHi γ Fin.elim0
  rw [hdec] at hwr
  obtain ⟨y, hy, hry⟩ := hwr
  set t := ((SKX hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)) y with ht
  have hyt : (MR hm hi ρ).enc _ y =
      (MR hm hi ρ).enc ⟨1, (SKX hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)⟩
        (((SKX hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)).symm t) := by
    rw [ht, Equiv.symm_apply_apply]
  obtain ⟨k, rfl, hwt⟩ : RN t w := (hWN _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y w).1 hry)
  have hmt : E[Γ] ⊢ ms 0 : .forallE (mN ηN) (.sort l) := by
    have h := hms 0; rw [motiveType_G hn] at h; exact h
  have hZ : Val ρ zv ∧ (SR hm hi ρ).RelO ((MR hm hi ρ).decode
      (den E (MR hm hi ρ) H ν0 Γ (.app (ms 0) (mZ ηN)) γ))
      (den E (MR hm hi ρ) H ν0 Γ (mins 0 0) γ) zv := by
    refine ⟨hZv, ?_⟩
    have h := hZr
    rw [caseFnType_zeroG hn, (snd hE HS hΓ (hmins' 0 0) hγ).1] at h
    exact h
  have hS : Val ρ sv ∧ (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
      (.forallE (mN ηN) (.forallE (ihN (ms 0)) (codN ηN (ms 0)))) γ))
      (den E (MR hm hi ρ) H ν0 Γ (mins 0 1) γ) sv := by
    refine ⟨hSv, ?_⟩
    have h := hSr
    rw [caseFnType_succG hn, (snd hE HS hΓ (hmins' 0 1) hγ).1] at h
    exact h
  have C' := rec_claimN hm hi hE HS hn hWN hsA hHc hHi hE₀ HS₀ hEp hΓ hl0 hmt hγ
    (minsv := fun s c => den E (MR hm hi ρ) H ν0 Γ (mins s c) γ) hZ hS t k hwt
    _ _ _ (hc1 (mins' 0 0)) (hc1 (mins' 0 1)) (hc1 maj') hzv hsv hw'
  have hv : den E (MR hm hi ρ) H ν0 Γ (.recr ηN 0 Fin.elim0 l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi ρ) H ν0 Γ (mins s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, ← hy, hyt, hHr, ← treeVal_eqN hm hi hsA t]
    have e1 : (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0) = Fin.elim0 :=
      funext fun i => i.elim0
    have e3 : (fun p => den E (MR hm hi ρ) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ) =
      Fin.elim0 := funext fun i => i.elim0
    simp only [e1, e3]
    exact Block.recrVal_treeVal (levelN Fin.elim0) (fun x => hsA _ _ x) _ _ _ 0 _ t
  have hT : (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
      (Inductive.motiveResult (ms 0) Fin.elim0 maj) γ) =
      (MR hm hi ρ).decode ((MR hm hi ρ).app (den E (MR hm hi ρ) H ν0 Γ (ms 0) γ)
        (Block.treeVal E₀ (MR hm hi ρ) H₀ nBlock Fin.elim0 Fin.elim0 (SKX hm hi W) _ t)) := by
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app]
    rw [← hy, hyt, ← treeVal_eqN hm hi hsA t]
  rw [hv, hT]
  exact C'

end block

/-! ## The certificate -/

section cert

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}

/-- **The certificate of `Nat` realised by the run-time numbers**, for every erasure with the runs
`ErNat`. No λ□ declaration is used. -/
theorem headOC_natEnc (W : TreeRelK (MR hm hi ρ) LBTerm) {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {H₀ : HeadSem ζ₀ (MR hm hi ρ)} (hWN : ∀ us pv xi t v, W E₀ H₀ nBlock us pv xi t v ↔ RN t v)
    (hE₀ : EnvWF E₀) (HS₀ : ∀ {ℓ : ℕ} (ν : Param ℓ → ℕ), HeadSound E₀ (MR hm hi ρ) H₀ ν)
    {Ep : ErParams (ζ₀.snoc (.inductive nSig))} (hEp : ErNat ρ (Ep.ctor .here) (Ep.recr .here)) :
    HeadOCc (SR hm hi ρ) (E₀.snoc (.inductive nBlock))
      (H₀.snoc (sig := .inductive nSig) (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ nBlock))
      Ep Head.here := by
  have hsA : ∀ us pv x, (SKX hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρ) H₀ nBlock us pv x) :=
    fun us pv x => small_tree_of_wf _ hE₀ (nBlock_wf E₀) (HS₀ us) (levelN us) pv x
  intro ζ' E' H' Ep' A' pre hX hEp' hc' hE' HS'
  have hn : (E'.get (Head.here.map pre.sigs)).block = nBlock := by
    rw [block_of_pre pre]; simp only [nBlock_map]
  have hHc : ∀ s c us pv fv rv, H'.ctor (Head.here.map pre.sigs) s c us pv fv rv =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ nBlock us pv (SKX hm hi W) s c fv rv :=
    fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl
  have hHi : ∀ us pv iv, H'.ind (Head.here.map pre.sigs) 0 us pv iv =
      Block.indVal E₀ (MR hm hi ρ) H₀ nBlock us pv (SKX hm hi W) 0 iv :=
    fun us pv iv => by rw [hX.ind Head.here]; rfl
  have hHr : ∀ us u pv mv mins iv maj, H'.recr (Head.here.map pre.sigs) 0 us u pv mv mins iv maj =
      recrVal (SKX hm hi W) ζ₀ E₀ H₀ nSig nBlock 0 us u pv mv mins iv maj :=
    fun us u pv mv mins iv maj => by rw [hX.recr Head.here]; rfl
  have hEpN : ErNat ρ (Ep'.ctor (Head.here.map pre.sigs)) (Ep'.recr (Head.here.map pre.sigs)) := by
    have e1 : Ep'.ctor (Head.here.map pre.sigs) = Ep.ctor .here := by
      funext s c args; exact hEp'.ctor _ s c args
    have e2 : Ep'.recr (Head.here.map pre.sigs) = Ep.recr .here := by
      funext s xs m; exact hEp'.recr _ s xs m
    rw [e1, e2]; exact hEp
  have hI : ∀ {n : ℕ} (tgt : Fin 0 → Expr ζ' 0 n),
      (.ind (Head.here.map pre.sigs) 0 Fin.elim0 Fin.elim0 tgt : Expr ζ' 0 n) =
        mN (Head.here.map pre.sigs) := by
    intro n tgt; unfold mN; congr 1; funext i; exact i.elim0
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ ihrec _ _ _ _ _ hΓ
    obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
    obtain rfl : ps₁ = Fin.elim0 := funext fun i => i.elim0
    obtain rfl : ps₂ = Fin.elim0 := funext fun i => i.elim0
    obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
      obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
      obtain rfl : recFds₁ = Fin.elim0 := funext fun i => i.elim0
      obtain rfl : recFds₂ = Fin.elim0 := funext fun i => i.elim0
      have R := real_zeroN hm hi hE' HS' hn hWN hsA hHc hHi hEpN hΓ
      rw [hI]
      exact ⟨fun _ => R, fun _ => R⟩
    · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
      obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
      obtain ⟨a₁, rfl⟩ : ∃ a, recFds₁ = ![a] :=
        ⟨recFds₁ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
      obtain ⟨a₂, rfl⟩ : ∃ a, recFds₂ = ![a] :=
        ⟨recFds₂ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
      rw [hI] at hd ⊢
      have hA : (((E'.get (Head.here.map pre.sigs)).block.ctors 0 ⟨0 + 1, hc⟩).recursive
          ⟨0, Nat.zero_lt_one⟩).instantiatedType (Head.here.map pre.sigs) Fin.elim0
          (Fin.elim0 : Fin 0 → Expr ζ' 0 n) (Fin.append Fin.elim0 Fin.elim0) =
          mN (Head.here.map pre.sigs) := by
        rw [hn]
        exact hI _
      have ih := ihrec ⟨0, Nat.zero_lt_one⟩ hΓ
      rw [hA] at ih
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨-, -, hu⟩
      · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
      · exact real_succN hm hi hE' HS' hn hWN hsA hHc hHi hEpN hΓ hd.left (ih.1 (hu ⟨0, Nat.zero_lt_one⟩))
      · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
      · exact real_succN hm hi hE' HS' hn hWN hsA hHc hHi hEpN hΓ hd.right (ih.2 (hu ⟨0, Nat.zero_lt_one⟩))
    · exact absurd hc (by simp)
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ ihmaj hΓ
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, humins, humaj⟩
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
    · exact real_recrN hm hi hE' HS' hn hWN hsA hHc hHi hE₀ HS₀ hHr hEpN hc' hΓ
        (fun s => (hms s).left) hmaj.left hres.left hd.left (fun s c => (hmins s c).left) hmaj.left
        (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
    · exact real_recrN hm hi hE' HS' hn hWN hsA hHc hHi hE₀ HS₀ hHr hEpN hc' hΓ
        (fun s => (hms s).left) hmaj.left hres.left hd.symm (fun s c => (hmins s c).symm) hmaj.symm
        (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)

end cert

end NaturalModel.Struct3.SK.NT
