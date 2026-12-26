import CLB.Rules.Const
import Mathlib.Tactic.FinCases
import EraseProof.Spec

/- Not a module, though Mathlib is: `allowNonModules` in the lakefile (Lean 4.37). -/

open Metalean.OldSet

/-!
# Rules of the set model:`Nat`, its type former and its constructors (numerals)

`NatHyp`: the two models' `Nat` at the head `ηN` (Metalean's `natSig`, the shape `TrM.lit`
translates literals with): both interpret `Nat` as the injective image of its numerals (Metalean's
`natLitM ηN k`, con-leche's reading of it), in `Sort 1`; the displayed atom of `Nat` is the
numeral correspondence (`natRel`); the block's level is `1` and the successor's recursive field
is `Nat`.

* `valid_natInd` (`indDF` at `Nat`): the two `Nat`s are related codes of `Sort 1`, decoding to
  the numeral correspondence.
* `valid_natCtor` (`ctorDF` at `Nat`): `zero` is the numeral `0` on both sides; `succ` of
  related numerals `k` is the numeral `k + 1` on both sides.
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type v} [ConLeche.SetTheory V] {ζ : Sigs}
  (ε : Atom ζ 0 → ZFSet.{u}) (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)
  (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop)

/-- Metalean's numeral `k`. -/
noncomputable def zm (ηN : Head ζ (.inductive EraseProof.natSig)) (k : Nat) : ZFSet.{u} :=
  Expr.denote ε ν₀ ![] (EraseProof.natLitM (n := 0) ηN k)

/-- con-leche's reading of Metalean's numeral `k`. -/
noncomputable def zc (ηN : Head ζ (.inductive EraseProof.natSig)) (k : Nat) : V :=
  cden A ![] (EraseProof.natLitM (n := 0) ηN k)

theorem denote_natLitM {n : Nat} (γ : Fin n → ZFSet.{u}) (ηN : Head ζ (.inductive EraseProof.natSig))
    (k : Nat) : Expr.denote ε ν₀ γ (EraseProof.natLitM ηN k) = zm ε ηN k := by
  induction k with
  | zero =>
    simp only [zm, EraseProof.natLitM, Expr.denote]
    congr 1; congr 1 <;> funext i <;> exact i.elim0
  | succ k ih =>
    simp only [zm, EraseProof.natLitM, Expr.denote] at ih ⊢
    congr 1; congr 1 <;> funext i <;> first | exact i.elim0 | (fin_cases i; simpa using ih)

theorem cden_natLitM {n : Nat} (γ : Fin n → V) (ηN : Head ζ (.inductive EraseProof.natSig))
    (k : Nat) : cden A γ (EraseProof.natLitM ηN k) = zc A ηN k := by
  induction k with
  | zero =>
    simp only [zc, EraseProof.natLitM, cden]
    congr 1 <;> funext i <;> exact i.elim0
  | succ k ih =>
    simp only [zc, EraseProof.natLitM, cden] at ih ⊢
    congr 1 <;> funext i <;> first | exact i.elim0 | (fin_cases i; simpa using ih)

/-- **The two models' `Nat`**, at the head `ηN`. -/
structure NatHyp (E : Env ζ) (ηN : Head ζ (.inductive EraseProof.natSig)) : Prop where
  hD : ∀ lv ps is, D.ind ηN 0 lv ps is = natRel (zm ε ηN) (zc A ηN)
  hX : ∀ ls vps vis lv cps cis,
    NatModel (ε (.ind ηN 0 ls vps vis)) (A.ind ηN 0 lv cps cis) (zm ε ηN) (zc A ηN)
  hsortm : ∀ ls vps vis, ε (.ind ηN 0 ls vps vis) ∈ ZFSet.sort 1
  hsortc : ∀ lv cps cis, A.ind ηN 0 lv cps cis ∈ˢ (univ 1 : V)
  hlev : ∀ ls : Fin 0 → Level 0, lev ((E.get ηN).block.level{ls}) = 1
  hrecTy : ∀ {n : Nat} (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n) σ,
    ∃ ls' ps' is', (((E.get ηN).block.ctors 0 1).recursive 0).instantiatedType ηN ls ps σ =
      .ind ηN 0 ls' ps' is'

variable {ε A D si}

theorem NatHyp.rel_ind {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (h : NatHyp ε A D E ηN) {n : Nat} (δ : Fin n → Slot.{u} V) (ls ps is) :
    rel ε A D δ (.ind ηN 0 ls ps is) = fun a b =>
      a ∈ ε (.ind ηN 0 ls (fun i => Expr.denote ε ν₀ (mlEnv δ) (ps i))
        fun i => Expr.denote ε ν₀ (mlEnv δ) (is i)) ∧
      b ∈ˢ A.ind ηN 0 (fun i => lev (ls i)) (fun i => cden A (clEnv δ) (ps i))
        (fun i => cden A (clEnv δ) (is i)) ∧ natRel (zm ε ηN) (zc A ηN) a b := by
  funext a b
  simp only [rel, h.hD]
  rfl

theorem NatHyp.corr {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (h : NatHyp ε A D E ηN) {n : Nat} (δ : Fin n → Slot.{u} V) (ls ps is) :
    Corr (dml ε δ (.ind ηN 0 ls ps is)) (dcl A δ (.ind ηN 0 ls ps is))
      (rel ε A D δ (.ind ηN 0 ls ps is)) := by
  rw [h.rel_ind]
  exact (Corr.nat (h.hX _ _ _ _ _ _)).restrict

variable (ε A D si)

/-- **`Nat`'s type former.** -/
theorem valid_natInd {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (h : NatHyp ε A D E ηN) {n : Nat} {Γ : Ctx ζ 0 0 n} {ls ps₁ ps₂ is₁ is₂} :
    Valid ε A D si Γ (.ind ηN 0 ls ps₁ is₁) (.ind ηN 0 ls ps₂ is₂)
      (.sort ((E.get ηN).block.level{ls})) := by
  have hps : ps₁ = ps₂ := Subsingleton.elim _ _
  have his : is₁ = is₂ := Subsingleton.elim _ _
  subst hps his
  intro δ _
  refine ⟨rfl, rfl, ?_, fun _ _ => ⟨rfl, fun _ => h.corr δ ls ps₁ is₁⟩⟩
  show univRel _ (dml ε δ _) (dcl A δ _)
  rw [h.hlev]
  exact ⟨h.hsortm _ _ _, h.hsortc _ _ _⟩

/-- **`Nat`'s constructors**: `zero` and `succ` give numerals on both sides. -/
theorem valid_natCtor {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (h : NatHyp ε A D E ηN) {n : Nat} {Γ : Ctx ζ 0 0 n} {c : Fin 2} {ls : Fin 0 → Level 0}
    {ps₁ ps₂ : Fin 0 → Expr ζ 0 n}
    {fds₁ fds₂ : Fin (EraseProof.natSig.ctors 0 c).nfields → Expr ζ 0 n}
    {recFds₁ recFds₂ : Fin (EraseProof.natSig.ctors 0 c).nrecFields → Expr ζ 0 n}
    (hrec : ∀ f, Valid ε A D si Γ (recFds₁ f) (recFds₂ f)
      ((((E.get ηN).block.ctors 0 c).recursive f).instantiatedType ηN ls ps₁
        (Fin.append ps₁ fds₁))) :
    Valid ε A D si Γ (.ctor ηN 0 c ls ps₁ fds₁ recFds₁) (.ctor ηN 0 c ls ps₂ fds₂ recFds₂)
      (.ind ηN 0 ls ps₁ (((E.get ηN).block.ctors 0 c).targetIndex ls ps₁ fds₁)) := by
  intro δ hδ
  have hps : ps₁ = ps₂ := Subsingleton.elim _ _
  subst hps
  have hval : ∃ k, dml ε δ (.ctor ηN 0 c ls ps₁ fds₁ recFds₁) = zm ε ηN k ∧
      dml ε δ (.ctor ηN 0 c ls ps₁ fds₂ recFds₂) = zm ε ηN k ∧
      dcl A δ (.ctor ηN 0 c ls ps₁ fds₁ recFds₁) = zc A ηN k ∧
      dcl A δ (.ctor ηN 0 c ls ps₁ fds₂ recFds₂) = zc A ηN k := by
    match c, fds₁, fds₂, recFds₁, recFds₂, hrec with
    | 0, fds₁, fds₂, recFds₁, recFds₂, _ =>
      refine ⟨0, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [zm, zc, dml, dcl, EraseProof.natLitM, Expr.denote, cden]
        congr 1
        try congr 1
        all_goals exact Subsingleton.elim _ _
    | 1, fds₁, fds₂, recFds₁, recFds₂, hrec =>
      obtain ⟨e₁, e₂, hr, -⟩ := hrec 0 δ hδ
      obtain ⟨ls', ps', is', hty⟩ := h.hrecTy ls ps₁ (Fin.append ps₁ fds₁)
      rw [hty, h.rel_ind] at hr
      obtain ⟨k, hk₁, hk₂⟩ := hr.2.2
      refine ⟨k + 1, ?_, ?_, ?_, ?_⟩
      · simp only [zm, dml, EraseProof.natLitM, Expr.denote]
        congr 1; congr 1 <;> first | exact Subsingleton.elim _ _ |
          (funext i; fin_cases i; simpa [dml, denote_natLitM] using hk₁)
      · simp only [zm, dml, EraseProof.natLitM, Expr.denote]
        congr 1; congr 1 <;> first | exact Subsingleton.elim _ _ |
          (funext i; fin_cases i; simpa [dml, denote_natLitM, ← e₁] using hk₁)
      · simp only [zc, dcl, EraseProof.natLitM, cden]
        congr 1 <;> first | exact Subsingleton.elim _ _ |
          (funext i; fin_cases i; simpa [dcl, cden_natLitM] using hk₂)
      · simp only [zc, dcl, EraseProof.natLitM, cden]
        congr 1 <;> first | exact Subsingleton.elim _ _ |
          (funext i; fin_cases i; simpa [dcl, cden_natLitM, ← e₂] using hk₂)
  obtain ⟨k, h₁, h₂, h₃, h₄⟩ := hval
  have hX := h.hX ls (fun i => Expr.denote ε ν₀ (mlEnv δ) (ps₁ i))
    (fun i => Expr.denote ε ν₀ (mlEnv δ)
      ((((E.get ηN).block.ctors 0 c).targetIndex ls ps₁ fds₁) i))
    (fun i => lev (ls i)) (fun i => cden A (clEnv δ) (ps₁ i))
    (fun i => cden A (clEnv δ) ((((E.get ηN).block.ctors 0 c).targetIndex ls ps₁ fds₁) i))
  refine ⟨h₁.trans h₂.symm, h₃.trans h₄.symm, ?_, fun k' hk' => ?_⟩
  · rw [h.rel_ind, h₁, h₃]
    exact ⟨(hX.memm _).mpr ⟨k, rfl⟩, (hX.memc _).mpr ⟨k, rfl⟩, natRel_numeral _ _ k⟩
  · exact absurd (hk' ▸ h.corr δ ls ps₁ _) (not_corr_univRel k')

end CLB
