import NaturalModel.Struct3.SK.VN

open Metalean.OldSet

/-!
# `Vec (α : Type) : Nat → Type` in the assembly tower

The λ□ environment `lenvNB ++ XV` (`Nat`, `B`, `Vec`), the relation of the trees of `Vec` (`RVnt`,
by recursion on the tree: `nil` by `construct iidV 0 []`, `cons k a v` by
`construct iidV 1 [] · vk · va · vv` with `vk` realising `k` at `⟦Nat⟧`, `va` realising `a` at the
parameter value and `vv` realising the child), and the relation family `WVK` (`RVnt` on `Vec`,
`RNt` on `Nat`, the enumeration relation on `B`).
-/

namespace NaturalModel.Struct3.SK.VN

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.Struct3.NatK (lenvNB)
open NaturalModel.Struct3.SK.NS (ρNX RNt)
open NaturalModel.Struct3.SK.WB (nr01)
open NaturalModel.Struct3.SK.PV (ni0P)

universe u

/-! ## λ□ -/

def iidV : InductiveId := ⟨mutualBlockKername [`Vec], 0⟩

def bodyV : OneInductiveBody :=
  { name := toString `Vec, propositional := false,
    ctors := [⟨toString `Vec.nil, 0⟩, ⟨toString `Vec.cons, 3⟩], projs := [] }

/-- The declaration of `Vec`, appended to `lenvNB`. -/
def XV : GlobalDeclarations :=
  (mutualBlockKername [`Vec], .inductiveDecl ⟨.finite, 0, [bodyV]⟩) :: List.nil

abbrev ρV : RParams := ρNX XV

theorem lookup_consV : lookupCtor (lenvNB ++ XV) iidV 1 =
    some (⟨.finite, 0, [bodyV]⟩, bodyV, ⟨toString `Vec.cons, 3⟩) := rfl

theorem ev_nilV : Ev ρV (.construct iidV 0 List.nil) (.construct iidV 0 List.nil) := .atom rfl

theorem final_nilV : Final ρV (.construct iidV 0 List.nil) :=
  ⟨ev_nilV, fun _ hw => Test.LBEval.deterministic hw ev_nilV⟩

/-- The λ□ value of `cons` applied to three values. -/
def consVn (b a v : LBTerm) : LBTerm := .app (.app (.app (.construct iidV 1 List.nil) b) a) v

theorem ev_consV {b a v wb wa wv : LBTerm} (hb : Ev ρV b wb) (ha : Ev ρV a wa) (hv : Ev ρV v wv) :
    Ev ρV (consVn b a v) (consVn wb wa wv) :=
  LBEval.construct (args := wb :: wa :: List.nil) rfl lookup_consV
    (LBEval.construct (args := wb :: List.nil) rfl lookup_consV
      (LBEval.construct (args := List.nil) rfl lookup_consV (.atom rfl) (by decide) hb)
      (by simp) ha)
    (by simp) hv

theorem final_consV {wb wa wv : LBTerm} (hb : Final ρV wb) (ha : Final ρV wa) (hv : Final ρV wv) :
    Final ρV (consVn wb wa wv) :=
  ⟨ev_consV hb.1 ha.1 hv.1, fun _ hr => Test.LBEval.deterministic hr (ev_consV hb.1 ha.1 hv.1)⟩

theorem val_consV {wb wa wv : LBTerm} (hb : Val ρV wb) (ha : Val ρV wa) (hv : Val ρV wv) :
    Val ρV (consVn wb wa wv) :=
  ⟨final_consV hb.1 ha.1 hv.1, by
    simp only [consVn, closedn, Bool.and_eq_true]; exact ⟨⟨⟨rfl, hb.2⟩, ha.2⟩, hv.2⟩⟩

theorem nf_consV {s : Fin 1} {c : Fin (vnSig.nctors s)} (h : c.val ≠ 0) :
    (vnSig.ctors s c).nfields = 2 := by
  simp [vnSig, h]

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The relation -/

/-- **The relation of a tree of `VecB`** at the parameter values `pv`: `nil` by
`construct iidV 0 []`, `cons` by `consVn vb va vv` with `vb` realising the field `b` at `⟦B⟧`, `va`
realising the field `a` at `pv 0` and `vv` realising the child. -/
def RVnt {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρV)} {ηN : Head ζ (.inductive nSig)}
    {us : Fin 0 → ℕ} {pv : Fin 1 → (MR hm hi ρV).Obj} :
    {x : IdxSet (MR hm hi ρV) vnSig} → Block.Tree E (MR hm hi ρV) H (vnBlock ηN) us pv x →
      LBTerm → Prop
  | _, .sup _ a ch, v => Val ρV v ∧ (a.1.val = 0 → v = .construct iidV 0 List.nil) ∧
      (∀ h : a.1.val ≠ 0, ∃ vb va vv, v = consVn vb va vv ∧ Val ρV vb ∧ Val ρV va ∧
        (SR hm hi ρV).RelO ((MR hm hi ρV).decode
          (den E (MR hm hi ρV) H us (Ctx.nil : Ctx ζ 0 0 0) (mN ηN) Fin.elim0))
          (a.2.1 ⟨0, by rw [nf_consV h]; decide⟩) vb ∧
        (SR hm hi ρV).RelO ((MR hm hi ρV).decode (pv 0))
          (a.2.1 ⟨1, by rw [nf_consV h]; decide⟩) va ∧
        ∀ p : Block.Pos E (MR hm hi ρV) H (vnBlock ηN) us pv _ a, RVnt (ch p) vv)

theorem rvnt_val {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρV)} {ηN : Head ζ (.inductive nSig)}
    {us : Fin 0 → ℕ} {pv : Fin 1 → (MR hm hi ρV).Obj} {x : IdxSet (MR hm hi ρV) vnSig}
    (t : Block.Tree E (MR hm hi ρV) H (vnBlock ηN) us pv x) {v : LBTerm} (h : RVnt hm hi t v) :
    Val ρV v := by
  cases t with
  | sup x a ch => exact h.1

/-- A tree with its block and arguments. -/
abbrev PackV {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρV)) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi ρV).Obj, Σ x : IdxSet (MR hm hi ρV) ι,
      Block.Tree E (MR hm hi ρV) H I us pv x

/-- **The relation family**: `RVnt` on the trees of `vnBlock ηN`, `RNt` on those of `Nat`, the
enumeration relation on `B`. -/
def WVK : TreeRelK (MR hm hi ρV) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val ρV v ∧
    (∀ (ηN : Head ζ (.inductive nSig)) (us' : Fin 0 → ℕ) (pv' : Fin 1 → (MR hm hi ρV).Obj)
      (x' : IdxSet (MR hm hi ρV) vnSig) (t' : Block.Tree E (MR hm hi ρV) H (vnBlock ηN) us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackV hm hi E H) = ⟨vnSig, vnBlock ηN, us', pv', x', t'⟩ →
        RVnt hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρV).Obj)
      (x' : IdxSet (MR hm hi ρV) nSig) (t' : Block.Tree E (MR hm hi ρV) H nBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackV hm hi E H) = ⟨nSig, nBlock, us', pv', x', t'⟩ →
        RNt hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρV).Obj) (x' : IdxSet (MR hm hi ρV) bSig)
      (t' : Block.Tree E (MR hm hi ρV) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackV hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWV {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρV))
    (ηN₀ : Head ζ₀ (.inductive nSig)) :
    ∀ us pv xi t v, WVK hm hi E₀ H₀ (vnBlock ηN₀) us pv xi t v ↔ RVnt hm hi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact h.2.1 ηN₀ us pv xi t rfl
  · intro h
    have hv := rvnt_val hm hi t h
    refine ⟨hv, fun ηN' us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_, fun _ _ _ _ e => ?_⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨e1, e⟩ := e
      obtain rfl : ηN₀ = ηN' := by
        have := congrArg (fun I : Inductive ζ₀ vnSig => I.indices 0) e1
        simpa [vnBlock, mN] using this
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h
    · have := congrArg (fun p : PackV hm hi E₀ H₀ => ni0P p.1) e
      simp [ni0P] at this
    · have := congrArg (fun p : PackV hm hi E₀ H₀ => ni0P p.1) e
      simp [ni0P] at this

theorem hWNV {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρV)) :
    ∀ us pv xi t v, WVK hm hi E₀ H₀ nBlock us pv xi t v ↔ RNt hm hi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact h.2.2.1 us pv xi t rfl
  · intro h
    have hv : Val ρV v := by
      cases t with
      | sup x a ch => exact h.1
    refine ⟨hv, fun _ _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · have := congrArg (fun p : PackV hm hi E₀ H₀ => ni0P p.1) e
      simp [ni0P] at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h
    · have := congrArg (fun p : PackV hm hi E₀ H₀ => nr01 p.1) e
      simp [nr01] at this

theorem hWBV {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρV)) :
    ∀ us pv xi t v, WVK hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρV iidB (DB hm hi ρV E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackV hm hi E₀ H₀ => ni0P p.1) e
      simp [ni0P] at this
    · have := congrArg (fun p : PackV hm hi E₀ H₀ => nr01 p.1) e
      simp [nr01] at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

end NaturalModel.Struct3.SK.VN
