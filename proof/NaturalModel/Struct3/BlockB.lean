import NaturalModel.Struct3.NV0

/-!
# The block `B` on top of any environment

`E₀.snoc (.inductive bBlock)` with head values `HB H₀ = H₀.snoc (sem of bBlock)`, in the
assembly tower with the block interpretation over `asmSmall (Val ρB)`. The constructors of `B`
are realised by their erasures `construct iidB c []` (`ft_ctorB`), and `B` is not a structure
(`not_isStructure_B`). NV-0 is the case `E₀ = Env.nil` (`NV0.lean`).
-/

namespace NaturalModel.Struct3.BlockB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.NV0 (ρB final_ctorB MB SB IndB)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (hΛ : Cardinal.lift.{u} (Cardinal.mk LBTerm) < κ 0)
  {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MB hm hi hΛ))

/-- The head values of `E₀.snoc B`. -/
noncomputable def HB : HeadSem (ζ₀.snoc (.inductive bSig)) (MB hm hi hΛ) :=
  H₀.snoc (sig := .inductive bSig) ((IndB hm hi hΛ).sem E₀ H₀ bBlock)

theorem hbB : ((E₀.snoc (.inductive bBlock)).get Head.here).block = bBlock := by
  simp! [Env.get, Entry.block]

variable {E₀ H₀} (hE : EnvWF (E₀.snoc (.inductive bBlock)))
  (HS : HeadSound (E₀.snoc (.inductive bBlock)) (MB hm hi hΛ) (HB hm hi hΛ E₀ H₀) ν0)
include hE HS

/-- The code of `B` is a code of a small type, with the relation `Val ρB`. -/
theorem decode_indB {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive bSig)) 0 0 n}
    (hΓ : (E₀.snoc (.inductive bBlock))[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin bSig.nlevels → Level 0} {ps : Fin bSig.nparams → Expr _ 0 n}
    {is : Fin (bSig.nindices s) → Expr _ 0 n} {γ : Fin n → (MB hm hi hΛ).Obj}
    (hγ : CtxVal (E₀.snoc (.inductive bBlock)) (MB hm hi hΛ) (HB hm hi hΛ E₀ H₀) ν0 Γ γ) :
    ∃ c : (MB hm hi hΛ).U 1,
      (MB hm hi hΛ).decode (den (E₀.snoc (.inductive bBlock)) (MB hm hi hΛ) (HB hm hi hΛ E₀ H₀)
        ν0 Γ (.ind Head.here s ls ps is) γ) = ⟨1, c⟩ ∧
      ∀ y w, (SB hm hi hΛ).Rel c y w ↔ Val ρB w := by
  have hind : (E₀.snoc (.inductive bBlock))[Γ] ⊢ .ind Head.here s ls ps is : .sort (.succ .zero) :=
    indB_typed (hbB E₀)
  have m := (snd hE HS hΓ hind hγ).2
  rw [den_sort, mem_sortVal_iff] at m
  obtain ⟨c0, hc0⟩ := m
  have e : den (E₀.snoc (.inductive bBlock)) (MB hm hi hΛ) (HB hm hi hΛ E₀ H₀) ν0 Γ
      (.ind Head.here s ls ps is) γ =
      Block.indVal E₀ (MB hm hi hΛ) H₀ bBlock
        (fun i => (ls i).eval ν0)
        (fun p => den (E₀.snoc (.inductive bBlock)) (MB hm hi hΛ) (HB hm hi hΛ E₀ H₀) ν0 Γ (ps p) γ)
        (asmSmall hm hi hΛ (kleene.{u} ρB) (Val ρB)) s
        (fun i => den (E₀.snoc (.inductive bBlock)) (MB hm hi hΛ) (HB hm hi hΛ E₀ H₀) ν0 Γ
          (is i) γ) := by
    rw [den_ind]; rfl
  rw [e] at hc0 ⊢
  unfold Block.indVal at hc0 ⊢
  simp only [bBlock, Level.eval_succ, Level.eval_zero] at hc0 ⊢
  split_ifs at hc0 ⊢ with h
  · exact ⟨_, StructModel.decode_tyVal _ _, rel_code hm hi hΛ (kleene.{u} ρB) (Val ρB) h⟩
  · rw [ModelCore.tyVal_eq] at hc0
    cases hc0

variable {Ep : ErParams (ζ₀.snoc (.inductive bSig))}
  (hEp : ∀ s c : Nat, Ep.ctor (Head.here : Head _ (.inductive bSig)) s c List.nil =
    .construct iidB c List.nil)
include hEp

omit HS in
theorem erS_ctorB {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive bSig)) 0 0 n}
    (hΓ : (E₀.snoc (.inductive bBlock))[Γ] ⊢ ok) {s : Fin 1}
    {c : Fin (bSig.nctors s)} {ls : Fin bSig.nlevels → Level 0}
    {ps : Fin bSig.nparams → Expr _ 0 n} {fds : Fin (bSig.ctors s c).nfields → Expr _ 0 n}
    {recFds : Fin (bSig.ctors s c).nrecFields → Expr _ 0 n} :
    erS Ep (canonPf (E₀.snoc (.inductive bBlock))) Γ (.ctor Head.here s c ls ps fds recFds) =
      .construct iidB c.val List.nil := by
  have hty : (E₀.snoc (.inductive bBlock))[Γ] ⊢ .ctor Head.here s c ls ps fds recFds :
      .ind Head.here s ls ps Fin.elim0 := ctorB_typed (hbB E₀)
  have hp : canonPf (E₀.snoc (.inductive bBlock)) Γ (.ctor Head.here s c ls ps fds recFds) =
      false := by
    have := ((canonPf_ok hE) Γ _ _ _ hΓ hty (indB_typed (hbB E₀))).not.2 (by simp)
    simpa using this
  rw [erS, boxIf_of_not hp]
  simp [hEp]

/-- A constructor of `B` is realised by its erasure. -/
theorem real_ctorB {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive bSig)) 0 0 n}
    (hΓ : (E₀.snoc (.inductive bBlock))[Γ] ⊢ ok) {s : Fin 1}
    {c : Fin (bSig.nctors s)} {ls : Fin bSig.nlevels → Level 0}
    {ps : Fin bSig.nparams → Expr _ 0 n} {fds : Fin (bSig.ctors s c).nfields → Expr _ 0 n}
    {recFds : Fin (bSig.ctors s c).nrecFields → Expr _ 0 n}
    {is : Fin (bSig.nindices s) → Expr _ 0 n} :
    Real (E₀.snoc (.inductive bBlock)) (HB hm hi hΛ E₀ H₀) (SB hm hi hΛ) Ep
      (canonPf (E₀.snoc (.inductive bBlock))) Γ (.ctor Head.here s c ls ps fds recFds)
      (.ind Head.here s ls ps is) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : (E₀.snoc (.inductive bBlock))[Γ] ⊢ .ctor Head.here s c ls ps fds recFds :
      .ind Head.here s ls ps is := ctorB_typed (hbB E₀)
  have hc : c.val = 0 ∨ c.val = 1 := by
    have h := c.isLt; simp only [bSig] at h; omega
  have hv : Val ρB (.construct iidB c.val List.nil) := ⟨final_ctorB c.val hc, rfl⟩
  rw [erS_ctorB hE hEp hΓ, substl_closed _ _ rfl]
  obtain ⟨c', hdec, hrel⟩ := decode_indB hm hi hΛ hE HS hΓ (is := is) (ls := ls) (ps := ps) hγ
  refine compR_val ρB hv ?_
  have hmem := (snd hE HS hΓ hty hγ).2
  rw [hdec] at hmem ⊢
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, hx, (hrel x _).2 hv⟩

/-- **The constructor rule for `B`.** -/
theorem ft_ctorB {A : Allow (ζ₀.snoc (.inductive bSig))} {n : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive bSig)) 0 0 n} {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} :
    FT (E₀.snoc (.inductive bBlock)) (HB hm hi hΛ E₀ H₀) (SB hm hi hΛ) Ep
      (canonPf (E₀.snoc (.inductive bBlock))) A Γ (.ctor Head.here s c ls ps₁ fds₁ recFds₁)
      (.ctor Head.here s c ls ps₂ fds₂ recFds₂)
      (.ind Head.here s ls ps₁ ((((E₀.snoc (.inductive bBlock)).get Head.here).block.ctors s c).targetIndex
        ls ps₁ fds₁)) := by
  intro hΓ
  obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
  exact ⟨fun _ => real_ctorB hm hi hΛ hE HS hEp hΓ, fun _ => real_ctorB hm hi hΛ hE HS hEp hΓ⟩

omit hE HS hEp in
theorem not_isStructure_B {s : Fin bSig.nsorts} {c : Fin (bSig.nctors s)} :
    ¬ ((E₀.snoc (.inductive bBlock)).get Head.here).block.IsStructure s c := fun h => by
  have h0 := h.ctor_unique 0
  have h1 := h.ctor_unique 1
  exact absurd (congrArg Fin.val (h0.trans h1.symm)) (by simp [bSig])

end NaturalModel.Struct3.BlockB
