import NaturalModel.Struct3.SK.PB

open Metalean.OldSet

/-!
# `VecB (α : Type) : B → Type` in the assembly tower

The λ□ environment `lenvP` (declaring `VecB` and `B`), the relation of the trees of `VecB` (`RPt`,
by recursion on the tree: `nil` by `construct iidP 0 []`, `cons b a v` by
`construct iidP 1 [] · vb · va · vv` with `vb` realising `b` at `⟦B⟧`, `va` realising `a` at the
parameter value and `vv` realising the child), and the relation family `WPB`.
-/

namespace NaturalModel.Struct3.SK.PV

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)

universe u

/-! ## λ□ -/

def iidP : InductiveId := ⟨mutualBlockKername [`VecB], 0⟩

def bodyP : OneInductiveBody :=
  { name := toString `VecB, propositional := false,
    ctors := [⟨toString `VecB.nil, 0⟩, ⟨toString `VecB.cons, 3⟩], projs := [] }

def lenvP : GlobalDeclarations :=
  (mutualBlockKername [`VecB], .inductiveDecl ⟨.finite, 0, [bodyP]⟩) :: NV0.lenvB

def ρP : RParams := ⟨defaultFlags, lenvP, fun _ _ => .box, fun _ _ => .box⟩

theorem lookup_consP : lookupCtor lenvP iidP 1 =
    some (⟨.finite, 0, [bodyP]⟩, bodyP, ⟨toString `VecB.cons, 3⟩) := rfl

theorem ev_nilP : Ev ρP (.construct iidP 0 List.nil) (.construct iidP 0 List.nil) := .atom rfl

theorem final_nilP : Final ρP (.construct iidP 0 List.nil) :=
  ⟨ev_nilP, fun _ hw => Test.LBEval.deterministic hw ev_nilP⟩

/-- The λ□ value of `cons` applied to three values. -/
def consP (b a v : LBTerm) : LBTerm := .app (.app (.app (.construct iidP 1 List.nil) b) a) v

theorem ev_consP {b a v wb wa wv : LBTerm} (hb : Ev ρP b wb) (ha : Ev ρP a wa) (hv : Ev ρP v wv) :
    Ev ρP (consP b a v) (consP wb wa wv) :=
  LBEval.construct (args := wb :: wa :: List.nil) rfl lookup_consP
    (LBEval.construct (args := wb :: List.nil) rfl lookup_consP
      (LBEval.construct (args := List.nil) rfl lookup_consP (.atom rfl) (by decide) hb)
      (by simp) ha)
    (by simp) hv

theorem final_consP {wb wa wv : LBTerm} (hb : Final ρP wb) (ha : Final ρP wa) (hv : Final ρP wv) :
    Final ρP (consP wb wa wv) :=
  ⟨ev_consP hb.1 ha.1 hv.1, fun _ hr => Test.LBEval.deterministic hr (ev_consP hb.1 ha.1 hv.1)⟩

theorem val_consP {wb wa wv : LBTerm} (hb : Val ρP wb) (ha : Val ρP wa) (hv : Val ρP wv) :
    Val ρP (consP wb wa wv) :=
  ⟨final_consP hb.1 ha.1 hv.1, by
    simp only [consP, closedn, Bool.and_eq_true]; exact ⟨⟨⟨rfl, hb.2⟩, ha.2⟩, hv.2⟩⟩

theorem nf_consP {s : Fin 1} {c : Fin (pSig.nctors s)} (h : c.val ≠ 0) :
    (pSig.ctors s c).nfields = 2 := by
  simp [pSig, h]

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The relation -/

/-- **The relation of a tree of `VecB`** at the parameter values `pv`: `nil` by
`construct iidP 0 []`, `cons` by `consP vb va vv` with `vb` realising the field `b` at `⟦B⟧`, `va`
realising the field `a` at `pv 0` and `vv` realising the child. -/
def RPt {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρP)} {ηB : Head ζ (.inductive bSig)}
    {us : Fin 0 → ℕ} {pv : Fin 1 → (MR hm hi ρP).Obj} :
    {x : IdxSet (MR hm hi ρP) pSig} → Block.Tree E (MR hm hi ρP) H (pBlock ηB) us pv x →
      LBTerm → Prop
  | _, .sup _ a ch, v => Val ρP v ∧ (a.1.val = 0 → v = .construct iidP 0 List.nil) ∧
      (∀ h : a.1.val ≠ 0, ∃ vb va vv, v = consP vb va vv ∧ Val ρP vb ∧ Val ρP va ∧
        (SR hm hi ρP).RelO ((MR hm hi ρP).decode
          (den E (MR hm hi ρP) H us (Ctx.nil : Ctx ζ 0 0 0) (mB ηB) Fin.elim0))
          (a.2.1 ⟨0, by rw [nf_consP h]; decide⟩) vb ∧
        (SR hm hi ρP).RelO ((MR hm hi ρP).decode (pv 0))
          (a.2.1 ⟨1, by rw [nf_consP h]; decide⟩) va ∧
        ∀ p : Block.Pos E (MR hm hi ρP) H (pBlock ηB) us pv _ a, RPt (ch p) vv)

theorem rpt_val {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρP)} {ηB : Head ζ (.inductive bSig)}
    {us : Fin 0 → ℕ} {pv : Fin 1 → (MR hm hi ρP).Obj} {x : IdxSet (MR hm hi ρP) pSig}
    (t : Block.Tree E (MR hm hi ρP) H (pBlock ηB) us pv x) {v : LBTerm} (h : RPt hm hi t v) :
    Val ρP v := by
  cases t with
  | sup x a ch => exact h.1

/-- A tree with its block and arguments. -/
abbrev PackP {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρP)) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi ρP).Obj, Σ x : IdxSet (MR hm hi ρP) ι,
      Block.Tree E (MR hm hi ρP) H I us pv x

/-- The number of indices of the first sort. -/
def ni0P (ι : IndSig) : ℕ := if h : 0 < ι.nsorts then ι.nindices ⟨0, h⟩ else 0

/-- **The relation family**: `RPt` on the trees of `pBlock ηB`, the enumeration relation on `B`. -/
def WPB : TreeRelK (MR hm hi ρP) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val ρP v ∧
    (∀ (ηB : Head ζ (.inductive bSig)) (us' : Fin 0 → ℕ) (pv' : Fin 1 → (MR hm hi ρP).Obj)
      (x' : IdxSet (MR hm hi ρP) pSig) (t' : Block.Tree E (MR hm hi ρP) H (pBlock ηB) us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackP hm hi E H) = ⟨pSig, pBlock ηB, us', pv', x', t'⟩ →
        RPt hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρP).Obj) (x' : IdxSet (MR hm hi ρP) bSig)
      (t' : Block.Tree E (MR hm hi ρP) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackP hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWP {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρP))
    (ηB₀ : Head ζ₀ (.inductive bSig)) :
    ∀ us pv xi t v, WPB hm hi E₀ H₀ (pBlock ηB₀) us pv xi t v ↔ RPt hm hi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact h.2.1 ηB₀ us pv xi t rfl
  · intro h
    have hv := rpt_val hm hi t h
    refine ⟨hv, fun ηB' us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨e1, e⟩ := e
      obtain rfl : ηB₀ = ηB' := by
        have := congrArg (fun I : Inductive ζ₀ pSig => I.indices 0) e1
        simpa [pBlock, mB] using this
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h
    · have := congrArg (fun p : PackP hm hi E₀ H₀ => ni0P p.1) e
      simp [ni0P] at this

theorem hWBP {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρP)) :
    ∀ us pv xi t v, WPB hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρP iidB (DB hm hi ρP E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackP hm hi E₀ H₀ => ni0P p.1) e
      simp [ni0P] at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

end NaturalModel.Struct3.SK.PV
