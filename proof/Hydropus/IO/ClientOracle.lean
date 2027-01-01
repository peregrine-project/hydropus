import LcnfProof.PassBN.EvalS
import Pipeline.Spec.Machine

/-!
# λ□ with a constant for a function of a client

A function argument that is not compiled with the program has no λ□ term. Here it is the constant `io.g`, whose realizer is a function `g : ℕ → ℕ` on
machine numbers (`RG`), beside the realizers `RNatS` of the operations.

* **`ev_mod`**: an evaluation asks finitely many questions: there is a bound such that the term has the same value for every function that agrees with `g`
  below it. The bound depends on `g` and on the evaluation.
* `Cont`, `cont_of_ev`: so a function of `g` that a λ□ program computes for all `g` reads a finite part of `g` at each input.
-/

set_option autoImplicit false

open Erasure EraseProof AsmNat
open LcnfProof.PassB.N (LBEvalS RNatS decS)

namespace Hydropus.IO.Client

/-- The name of the client's function in λ□. -/
def gName : Lean.Name := `io.g
def gK : Kername := toKername gName

/-- The realizers of the operations, and `g` for the constant `gK`. -/
def RG (g : ℕ → ℕ) : LcnfProof.Sim.Realizer := fun c =>
  if c = gK then some (1, fun vs => match vs with | .cons v .nil => (decS v).map fun k => enc (g k) | _ => none) else RNatS c

theorem RG_ar {g g' : ℕ → ℕ} {c : Kername} {ar : ℕ} {f : List LBTerm → Option LBTerm} (h : RG g c = some (ar, f)) : ∃ f', RG g' c = some (ar, f') := by
  unfold RG at h ⊢
  split at h
  · rename_i hc
    cases h
    exact ⟨_, by rw [ite_eq_left hc]⟩
  · rename_i hc
    exact ⟨f, by rw [ite_eq_right hc]; exact h⟩

theorem RG_isSome (g g' : ℕ → ℕ) (c : Kername) : (RG g c).isSome = (RG g' c).isSome := by
  unfold RG; split <;> rfl

theorem RG_ax (g g' : ℕ → ℕ) (L : GlobalDeclarations) (t : LBTerm) : isRAxApp (RG g) L t = isRAxApp (RG g') L t := by
  unfold isRAxApp
  split <;> simp [RG_isSome g g']

/-- One answer of a realizer asks at most one question. -/
theorem RG_ans {g : ℕ → ℕ} {c : Kername} {ar : ℕ} {f : List LBTerm → Option LBTerm} {vs : List LBTerm} {r : LBTerm} (h : RG g c = some (ar, f))
    (hr : f vs = some r) : ∃ m, ∀ g', (∀ k < m, g' k = g k) → ∃ f', RG g' c = some (ar, f') ∧ f' vs = some r := by
  unfold RG at h ⊢
  split at h
  · rename_i hc
    cases h
    dsimp only at hr
    split at hr
    · rename_i v
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hr
      exact ⟨k + 1, fun g' hg => ⟨_, by rw [ite_eq_left hc], by simp [hk, hg k (Nat.lt_succ_self k)]⟩⟩
    · cases hr
  · rename_i hc
    exact ⟨0, fun g' _ => ⟨f, by rw [ite_eq_right hc]; exact h, hr⟩⟩

/-- **An evaluation asks finitely many questions.** If `t` has the value `v` with `g` for the constant `io.g`, then there is a bound `m` such that `t` has
the value `v` with every `g'` that agrees with `g` below `m`. -/
theorem ev_mod {fl : WcbvFlags} {g : ℕ → ℕ} {L : GlobalDeclarations} {t v : LBTerm} (h : LBEvalS (RG g) fl L t v) :
    ∃ m, ∀ g', (∀ k < m, g' k = g k) → LBEvalS (RG g') fl L t v := by
  have lt1 : ∀ {k a b : ℕ}, k < a → k < max a b := fun h => lt_of_lt_of_le h (le_max_left _ _)
  have lt2 : ∀ {k a b : ℕ}, k < b → k < max a b := fun h => lt_of_lt_of_le h (le_max_right _ _)
  induction h with
  | box _ _ ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2
    exact ⟨max m n, fun g' h => .box (h1 g' fun k hk => h k (lt1 hk)) (h2 g' fun k hk => h k (lt2 hk))⟩
  | beta _ a _ _ ih1 ih2 ih3 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2; obtain ⟨p, h3⟩ := ih3
    exact ⟨max m (max n p), fun g' h => .beta (h1 g' fun k hk => h k (lt1 hk)) a (h2 g' fun k hk => h k (lt2 (lt1 hk))) (h3 g' fun k hk => h k (lt2 (lt2 hk)))⟩
  | zeta _ _ ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2
    exact ⟨max m n, fun g' h => .zeta (h1 g' fun k hk => h k (lt1 hk)) (h2 g' fun k hk => h k (lt2 hk))⟩
  | iota a _ c d e f _ ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2
    exact ⟨max m n, fun g' h => .iota a (h1 g' fun k hk => h k (lt1 hk)) c d e f (h2 g' fun k hk => h k (lt2 hk))⟩
  | iotaSing a _ c d _ ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2
    exact ⟨max m n, fun g' h => .iotaSing a (h1 g' fun k hk => h k (lt1 hk)) c d (h2 g' fun k hk => h k (lt2 hk))⟩
  | fix a _ _ d _ ih1 ih2 ih3 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2; obtain ⟨p, h3⟩ := ih3
    exact ⟨max m (max n p), fun g' h => .fix a (h1 g' fun k hk => h k (lt1 hk)) (h2 g' fun k hk => h k (lt2 (lt1 hk))) d (h3 g' fun k hk => h k (lt2 (lt2 hk)))⟩
  | fixValue a _ _ d e ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2
    exact ⟨max m n, fun g' h => .fixValue a (h1 g' fun k hk => h k (lt1 hk)) (h2 g' fun k hk => h k (lt2 hk)) d e⟩
  | fix' a _ c _ _ ih1 ih2 ih3 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2; obtain ⟨p, h3⟩ := ih3
    exact ⟨max m (max n p), fun g' h => .fix' a (h1 g' fun k hk => h k (lt1 hk)) c (h2 g' fun k hk => h k (lt2 (lt1 hk))) (h3 g' fun k hk => h k (lt2 (lt2 hk)))⟩
  | delta a b _ ih => obtain ⟨m, h1⟩ := ih; exact ⟨m, fun g' h => .delta a b (h1 g' h)⟩
  | proj a _ c d e _ ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2
    exact ⟨max m n, fun g' h => .proj a (h1 g' fun k hk => h k (lt1 hk)) c d e (h2 g' fun k hk => h k (lt2 hk))⟩
  | projProp a _ c ih => obtain ⟨m, h1⟩ := ih; exact ⟨m, fun g' h => .projProp a (h1 g' h) c⟩
  | construct a b _ d _ ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2
    exact ⟨max m n, fun g' h => .construct a b (h1 g' fun k hk => h k (lt1 hk)) d (h2 g' fun k hk => h k (lt2 hk))⟩
  | appCong _ b _ ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2
    refine ⟨max m n, fun g' h => .appCong (h1 g' fun k hk => h k (lt1 hk)) ?_ (h2 g' fun k hk => h k (lt2 hk))⟩
    rw [RG_ax g' g]; exact b
  | prim => exact ⟨0, fun _ _ => .prim⟩
  | atom a => exact ⟨0, fun _ _ => .atom a⟩
  | axConst a b c => exact ⟨0, fun g' _ => by obtain ⟨_, h⟩ := RG_ar (g' := g') b; exact .axConst a h c⟩
  | axPartial _ b c d _ ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2
    refine ⟨max m n, fun g' h => ?_⟩
    obtain ⟨_, hc⟩ := RG_ar (g' := g') c
    exact .axPartial (h1 g' fun k hk => h k (lt1 hk)) b hc d (h2 g' fun k hk => h k (lt2 hk))
  | axFull _ b c d _ f ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1; obtain ⟨n, h2⟩ := ih2; obtain ⟨p, h3⟩ := RG_ans c f
    refine ⟨max m (max n p), fun g' h => ?_⟩
    obtain ⟨_, hc, hf⟩ := h3 g' fun k hk => h k (lt2 (lt2 hk))
    exact .axFull (h1 g' fun k hk => h k (lt1 hk)) b hc d (h2 g' fun k hk => h k (lt2 (lt1 hk))) hf

/-- `F` reads a finite part of its argument at each list of `a` numbers. -/
def Cont (a : ℕ) (F : (ℕ → ℕ) → List ℕ → ℕ) : Prop :=
  ∀ g ns, ns.length = a → ∃ m, ∀ g', (∀ k < m, g' k = g k) → F g' ns = F g ns

/-- **What a λ□ term computes at every `g` reads a finite part of `g`.** `t ns` is the term at the numbers `ns`, the same for every `g`. -/
theorem cont_of_ev {L : GlobalDeclarations} {t : List ℕ → LBTerm} {a : ℕ} {Φ : (ℕ → ℕ) → List ℕ → ℕ}
    (h : ∀ g ns, ns.length = a → LBEvalS (RG g) defaultFlags L (t ns) (enc (Φ g ns))) : Cont a Φ := by
  intro g ns hn
  obtain ⟨m, hm⟩ := ev_mod (h g ns hn)
  refine ⟨m, fun g' hg' => ?_⟩
  have h1 := (h g' ns hn).toD.deterministic (hm g' hg').toD
  have h2 := congrArg decS h1
  rw [LcnfProof.PassB.N.decS_enc, LcnfProof.PassB.N.decS_enc] at h2
  exact Option.some.inj h2

end Hydropus.IO.Client
