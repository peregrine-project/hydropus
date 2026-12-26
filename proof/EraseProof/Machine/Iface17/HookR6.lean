import EraseProof.Core.Route6.Card3R
import EraseProof.Machine.Iface12.HookT

/-!
# The typing premise at a constructor with a recursive field before an ordinary one

At a recursor in `RecSimpleT1` outside `RecSimple` (for example of a tree with the constructor
`node left key right`), Metalean's translation wraps
the minor of a constructor in a λ-telescope over the constructor's fields (`Metalean.Frontend.wrapCase`),
so the minor is typed only under that telescope. `HookT` asks that it is typed without it.

When the binders of the telescope are inhabited, a substitution removes them
(`Core/Route6/Card3R.lean`). The condition for this is `Route6`; one part of it asks for inhabitants of
the ordinary fields (`Route6Inh`). Here `Route6` is decided on the generated
environment, for ordinary fields whose type is an inductive without parameters and indices that has a
constructor without fields (`Nat`, `Bool`, a colour):

* `nullTyB`, `nullTy_inh`: such a type is inhabited in every context, at every level count;
* `route6B`, `route6_of_B`: the check of `Route6`;
* `recHookB`, `hookT_of_R6B`: **the check of `HookT`** on a closure: every recursor other than `Nat.rec` is
  in `RecSimple` or passes `route6B`.

Not covered: a field whose type is a parameter (`Tree α`), a type whose constructors all have fields, an
indexed family.

Counterpart: none (PCUIC keeps constructor arguments in declaration order).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF Head)

namespace EraseProof.Machine.Iface17

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M EraseProof.Machine.Iface10
  EraseProof.Machine.Iface11 EraseProof.Machine.Iface12 Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs}

/-- An inductive type without parameters and indices that has a constructor without fields. -/
def nullTyB {ℓ n : Nat} : Metalean.Expr ζ ℓ n → Bool
  | .ind (ι := ι) _ s _ _ _ => decide (ι.nparams = 0) && decide (ι.nindices s = 0) &&
      decide (∃ c : Fin (ι.nctors s), (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nrecFields = 0)
  | _ => false

/-- **A type that passes `nullTyB` is inhabited** in every context, whatever is substituted in it, by its
constructor without fields. Counterpart: none. -/
theorem nullTy_inh {E : Metalean.Env ζ} (hE : EnvWF E) {ℓ₀ m : Nat} {T : Metalean.Expr ζ ℓ₀ m}
    (h : nullTyB T = true) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (ls : Metalean.Param ℓ₀ → Metalean.Level ℓ) :
    ∃ x : Metalean.Expr ζ ℓ n, ∀ σ : Metalean.Subst ζ ℓ m n, E[Γ] ⊢ x : (T{ls}).subst σ := by
  unfold nullTyB at h
  split at h
  · rename_i ι η s ls' ps is
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hi⟩, c, hf, hr⟩ := h
    obtain ⟨x, hx⟩ : ∃ x, E[Γ] ⊢ x : .ind η s (fun i => (ls' i){ls})
        (fun p => absurd p.isLt (by omega)) (fun i => absurd i.isLt (by omega)) :=
      ⟨_, ctor_nullary_typed hE η s c (fun i => (ls' i){ls})
        (fun p => absurd p.isLt (by omega)) (Γ := Γ) (fun p => absurd p.isLt (by omega)) hf hr hi⟩
    refine ⟨x, fun σ => ?_⟩
    have e : ((Metalean.Expr.ind η s ls' ps is){ls}).subst σ =
        .ind η s (fun i => (ls' i){ls}) (fun p => absurd p.isLt (by omega))
          (fun i => absurd i.isLt (by omega)) := by
      show Metalean.Expr.ind η s _ _ _ = _
      congr 1
      · funext p; exact absurd p.isLt (by omega)
      · funext i; exact absurd i.isLt (by omega)
    rw [e]
    exact hx
  · cases h

/-- **The check of `Route6`** on a block of the environment. -/
def route6B (E : Metalean.Env ζ) {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) : Bool :=
  decide (∀ s, ι.nindices s = 0) && decide (∀ t c f, (ι.ctors t c).recursiveArity f = 0) &&
    decide (∀ s, ∃ c : Fin (ι.nctors s), (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nrecFields = 0) &&
    decide (∀ t c f, nullTyB (((E.get η).block.ctors t c).ordinary f).type = true)

/-- **`route6B` is sound**, the inhabitants of the ordinary fields included. Counterpart: none. -/
theorem route6_of_B {E : Metalean.Env ζ} (hE : EnvWF E) {ι : Metalean.IndSig}
    {η : Head ζ (.inductive ι)} (h : route6B E η = true) : Route6 E η := by
  simp only [route6B, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ⟨fun s => Classical.choose (h3 s), fun s => Classical.choose_spec (h3 s)⟩, ?_⟩
  intro ℓ n Γ s ls l ps ms mins is maj T _ _ t c
  have hx := fun f => nullTy_inh hE (h4 t c f) (Γ := Γ) ls
  exact ⟨fun f => Classical.choose (hx f), fun f => Classical.choose_spec (hx f) _⟩

/-- `route6B` at the block of a recursor of the name table. -/
def route6AtB (E : Metalean.Env ζ) (B : Binds ζ) (c : Name) : Bool :=
  match B c with
  | some (.recr η _ _) => route6B E η
  | _ => false

/-- **The check of `HookT` on a closure**: every recursor other than `Nat.rec` is in `RecSimple`
or its block passes `route6B`. Counterpart: none. -/
def recHookB (view : EnvView) (cfg : ErasureConfig) (E : Metalean.Env ζ) (B : Binds ζ)
    (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => match ci with
    | .recInfo rv => rv.name == ``Nat.rec || recSimpleB view cfg decls rv.name rv ||
        route6AtB E B rv.name
    | _ => true

section
variable {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo} {view : EnvView}
  {cfg : ErasureConfig}

/-- **The arguments of a typed recursor spine are typed**, if the recursor's block passes
`route6B`. Counterpart: none. -/
theorem rec_args_typedRM (hG : CoreEnvM E B P decls view cfg) {c : Name} {rv : RecursorVal}
    (hrv : findDecl decls c = some (.recInfo rv)) (hS : RecSimpleT1 view cfg decls c rv)
    (h6 : route6AtB E B c = true) : TravArgsTypedAt E B decls c := by
  obtain ⟨T, iv, cvs, motives, minors, hall, hcT, -, hblk, -⟩ := hS
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, -, rfl, -, -, hBc, -, -, -⟩ :=
    MutFrag.rec_block_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hrv
      (by rw [hall]; exact List.mem_singleton_self T) hcT hblk
  intro lps n Γ hΓ Δ e t us rv' hfn _ he ht
  obtain ⟨U, ht⟩ := ht
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact Steps.mkAppN_spine e
  rw [← hsp] at he
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hBc rfl he
  have h6' : Route6 E η := by
    unfold route6AtB at h6
    rw [hBc] at h6
    exact route6_of_B hG.wf h6
  have htyped := satTr_recr_typedR hG.wf hΓ h6' hsat ht
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  exact ⟨a', hargs i a a' hi ha', htyped a' (List.mem_of_getElem? ha')⟩

/-- **`HookT` from the check `recHookB`** in the environment of a program. Counterpart: none. -/
theorem hookT_of_R6B (hG : CoreEnvM E B P decls view cfg) (h : recHookB view cfg E B decls = true) :
    HookT view cfg E B decls := by
  intro c rv hrv hT1 hRS
  obtain ⟨hmem, hname⟩ := findDecl_eq_some hrv
  have hc := List.all_eq_true.1 h _ hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rw [show rv.name = c from hname] at hc
  rcases hc with (rfl | hc) | hc
  · exact (not_recSimpleT1_natRec hT1).elim
  · exact (hRS (recSimpleB_sound hc)).elim
  · exact .inr (rec_args_typedRM hG hrv hT1 hc)

end

end EraseProof.Machine.Iface17
