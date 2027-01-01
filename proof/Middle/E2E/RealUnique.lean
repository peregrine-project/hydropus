import Middle.E2E.RealCodeTree

/-!
# How many Lean elements a term realizes

* `rz_unique`: at `Nat → Nat` a term realizes at most one function. `realizes_unique`: an accepted program of this type realizes exactly one.
* `rz_not_unique`: at `(Nat → Nat) → Nat` each functional has a different one with the same realizers. A functional is determined only at
  arguments that have a realizer, and some function has none (`no_realizer`): there are countably many terms.
* `succ_realizes`: the constructor `Nat.succ` without its argument is a realizer of a function.
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open Lean (ConstantInfo)
open Erasure (ErasureConfig)

namespace KleeneReal
universe u

/-- **First order: one term realizes one function**, if the numerals are values. -/
theorem rz_unique {ρ : RParams} {i : InductiveId} (hv : ∀ k, Val ρ (numLB i k)) {f g : ℕ → ℕ} {tb : LBTerm}
    (hf : CompR ρ (Rz ρ (natRe i) NTy.fn f) tb) (hg : CompR ρ (Rz ρ (natRe i) NTy.fn g) tb) : f = g := by
  obtain ⟨w, hw⟩ := hf.1
  have h1 := (hf.2 w hw).2.2
  have h2 := (hg.2 w hw).2.2
  funext x
  have c1 := h1 x _ (hv x) rfl
  have c2 := h2 x _ (hv x) rfl
  obtain ⟨r, hr⟩ := c1.1
  exact numLB_inj ((c1.2 r hr).2.symm.trans (c2.2 r hr).2)

/-- **An accepted program of type `Nat → Nat` realizes exactly one function.** -/
theorem realizes_unique {P : List ConstantInfo} {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {k : Nat} {view : Erasure.EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {ρ : RParams} (hfl : ρ.fl = defaultFlags)
    (hpl : NaturalModel.SetModel.Real.Plain ρ) {tb : LBTerm} {i : InductiveId} (h : realAccept k P view cfg e NTy.fn = .ok (ρ.lenv, tb, i))
    (hnat : natCtorsB ρ.lenv i = true) : ∃! f : ℕ → ℕ, CompR ρ (Rz ρ (natRe i) NTy.fn f) tb := by
  obtain ⟨-, _, _, _, _, _, -, -, -, -, -, -, ⟨f, hf⟩, -⟩ := realizes_of_accept.{u} hm hi hfl hpl h
  exact ⟨f, hf, fun g hg => rz_unique (num_val hfl hnat) hg hf⟩

/-- There is a function without a realizer. -/
theorem no_realizer {ρ : RParams} {i : InductiveId} (hv : ∀ k, Val ρ (numLB i k)) : ∃ g : ℕ → ℕ, ∀ w, ¬ Rz ρ (natRe i) NTy.fn g w := by
  by_contra h
  push_neg at h
  choose r hr using h
  have hinj : Function.Injective r := by
    intro f g e
    have h2 := hr g
    rw [← e] at h2
    have hc : ∀ {f' : ℕ → ℕ}, Rz ρ (natRe i) NTy.fn f' (r f) → CompR ρ (Rz ρ (natRe i) NTy.fn f') (r f) := fun h => compR_val ρ h.1 h
    exact rz_unique hv (hc (hr f)) (hc h2)
  have := NaturalModel.Struct3.LBCount.countable_LBTerm
  have hc : Countable (ℕ → ℕ) := hinj.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨n, hn⟩ := he fun n => e n n + 1
  have := congrFun hn n
  omega

/-- **Second order: two different functionals with the same realizers.** -/
theorem rz_not_unique {ρ : RParams} {i : InductiveId} (hv : ∀ k, Val ρ (numLB i k)) (F : (ℕ → ℕ) → ℕ) :
    ∃ F' : (ℕ → ℕ) → ℕ, F' ≠ F ∧ ∀ w, Rz ρ (natRe i) (.arr NTy.fn (.data ())) F w ↔ Rz ρ (natRe i) (.arr NTy.fn (.data ())) F' w := by
  classical
  obtain ⟨g, hg⟩ := no_realizer hv
  refine ⟨fun h => if h = g then F h + 1 else F h, fun e => ?_, fun w => ?_⟩
  · have := congrFun e g
    simp at this
  · refine and_congr_right fun _ => forall_congr' fun x => forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hx => ?_
    have : x ≠ g := fun e => hg v (e ▸ hx)
    simp only [if_neg this]

theorem succ_realizes {ρ : RParams} {i : InductiveId} (hv : ∀ k, Val ρ (numLB i k)) (hs : Val ρ (.construct i 1 .nil)) :
    Rz ρ (natRe i) NTy.fn Nat.succ (.construct i 1 .nil) :=
  ⟨hs, fun x v _ hx => by
    obtain rfl : v = numLB i x := hx
    exact compR_val ρ (hv (x + 1)) rfl⟩

end KleeneReal
