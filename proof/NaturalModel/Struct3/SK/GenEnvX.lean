import NaturalModel.Struct3.SK.GenRecR

/-!
# λ□ environments that contain the inductive of a block

`ρG N k` declares one λ□ inductive `iidG` (next to `B`). `GEnv ρ iid N k`: the λ□
environment of `ρ` contains, under the name `iid`, an inductive body `bodyGN nm N cn k` (any names,
the arities `k`), and `ρ` has the default flags. Every statement of the generic chains (the
modules `GenRecPEnv.lean`, `GenRecMEnv.lean`, `GenRecXEnv.lean` and their companions) is stated
for such a `ρ` and `iid` (the class `GEnvC`), so that a λ□ environment with one inductive per block
serves several blocks at once. `ρG N k` with `iidG` is one instance (`gEnvC_ρG`); `ρG2` (two
inductives `G`, `G2` and `B`) gives two instances (`gEnvC_ρG2_1`, `gEnvC_ρG2_2`).

The evaluation lemmas at `ρG` used by the chains are restated here for such a `ρ`:
`lookup_GX`, `ev_mkApps_ctorX`, `final_mkApps_ctorX`, `ev_fix1X`, `ctorIsProp_GX`.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev)

/-- The λ□ inductive body with the name `nm`, the constructor names `cn` and the arities `k`
(`bodyG N k` is the case `nm = "G"`, `cn c = "G.c"`). -/
def bodyGN (nm : String) (N : Nat) (cn : Fin N → String) (k : Fin N → Nat) : OneInductiveBody :=
  { name := nm, propositional := false,
    ctors := List.ofFn (fun c : Fin N => (⟨cn c, k c⟩ : ConstructorBody)), projs := [] }

theorem bodyG_eq (N : Nat) (k : Fin N → Nat) : bodyG N k = bodyGN "G" N (fun _ => "G.c") k := rfl

/-- The λ□ environment of `ρ` contains, under the name `iid`, a non-propositional inductive without
parameters whose constructors have the arities `k c` (`bodyGN`, any names), and `ρ` has the default
flags. -/
structure GEnv (ρ : RParams) (iid : InductiveId) (N : Nat) (k : Fin N → Nat) : Prop where
  fl : ρ.fl = defaultFlags
  look : ∃ (nm : String) (cn : Fin N → String),
    lookupInd ρ.lenv iid = some (⟨.finite, 0, [bodyGN nm N cn k]⟩, bodyGN nm N cn k)

/-- `GEnv` as a class, so that the generic lemmas find it in their context. -/
class GEnvC (ρ : RParams) (iid : outParam InductiveId) (N : Nat) (k : Fin N → Nat) : Prop where
  h : GEnv ρ iid N k

/-- `GEnv` at the body `bodyG N k`. -/
theorem GEnv.of_bodyG {ρ : RParams} {iid : InductiveId} {N : Nat} {k : Fin N → Nat}
    (fl : ρ.fl = defaultFlags)
    (look : lookupInd ρ.lenv iid = some (⟨.finite, 0, [bodyG N k]⟩, bodyG N k)) : GEnv ρ iid N k :=
  ⟨fl, "G", fun _ => "G.c", look⟩

instance gEnvC_ρG {N : Nat} {k : Fin N → Nat} : GEnvC (ρG N k) iidG N k := ⟨.of_bodyG rfl rfl⟩

variable {ρ : RParams} {iid : InductiveId} {N : Nat} {k : Fin N → Nat}

theorem GEnv.lookupCtor (h : GEnv ρ iid N k) (c : Fin N) : ∃ (nm : String) (cn : Fin N → String),
    lookupCtor ρ.lenv iid c.val =
      some (⟨.finite, 0, [bodyGN nm N cn k]⟩, bodyGN nm N cn k, ⟨cn c, k c⟩) := by
  obtain ⟨nm, cn, hl⟩ := h.look
  exact ⟨nm, cn, by simp [EraseProof.lookupCtor, hl, bodyGN]⟩

theorem lookup_GX [hρ : GEnvC ρ iid N k] (c : Fin N) : ∃ (nm : String) (cn : Fin N → String),
    lookupCtor ρ.lenv iid c.val =
      some (⟨.finite, 0, [bodyGN nm N cn k]⟩, bodyGN nm N cn k, ⟨cn c, k c⟩) := hρ.h.lookupCtor c

theorem ctorIsProp_GX [hρ : GEnvC ρ iid N k] (c : Fin N) : ∃ cn : String,
    ctorIsPropParsDecl ρ.lenv iid c.val = some (false, 0, ⟨cn, k c⟩) := by
  obtain ⟨nm, cn, hl⟩ := hρ.h.lookupCtor c
  exact ⟨cn c, by rw [ctorIsPropParsDecl, hl]; rfl⟩

/-- **A constructor applied to evaluating arguments**, at any `ρ` containing the inductive. -/
theorem ev_mkApps_ctorX [hρ : GEnvC ρ iid N k] (c : Fin N) :
    ∀ {as ws : List LBTerm}, List.Forall₂ (fun a w => Ev ρ a w) as ws →
      ∀ {f : LBTerm} {args0 : List LBTerm}, Ev ρ f (mkApps (.construct iid c.val List.nil) args0) →
        args0.length + as.length ≤ k c →
        Ev ρ (mkApps f as) (mkApps (.construct iid c.val List.nil) (args0 ++ ws)) := by
  intro as ws h
  induction h with
  | nil => intro f args0 hf _; simpa [mkApps] using hf
  | @cons a w as ws haw _ ih =>
    intro f args0 hf hlen
    have hstep : Ev ρ (.app f a) (mkApps (.construct iid c.val List.nil) (args0 ++ w :: List.nil)) := by
      rw [NaturalModel.Asm.mkApps_snoc]
      obtain ⟨_, _, hl⟩ := lookup_GX (ρ := ρ) (iid := iid) (k := k) c
      exact LBEval.construct (by rw [hρ.h.fl]; rfl) hl hf
        (by simp only [List.length_cons] at hlen; show args0.length < 0 + k c; omega) haw
    have := ih (f := .app f a) (args0 := args0 ++ w :: List.nil) hstep
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
    simpa [mkApps] using this

theorem lbAtom_ctorX [hρ : GEnvC ρ iid N k] (c : Fin N) :
    lbAtom ρ.fl ρ.lenv (.construct iid c.val List.nil) = true := by
  obtain ⟨_, _, hl⟩ := hρ.h.lookupCtor c
  simp [lbAtom, hl, hρ.h.fl, defaultFlags]

theorem final_mkApps_ctorX [hρ : GEnvC ρ iid N k] (c : Fin N) {ws : List LBTerm}
    (hws : ∀ w ∈ ws, Final ρ w) (hlen : ws.length ≤ k c) :
    Final ρ (mkApps (.construct iid c.val List.nil) ws) := by
  have h2 : List.Forall₂ (fun a w => Ev ρ a w) ws ws := by
    induction ws with
    | nil => exact .nil
    | cons w ws ih =>
      exact .cons (hws w (List.mem_cons_self ..)).1
        (ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
          (by simp only [List.length_cons] at hlen; omega))
  have hat : lbAtom ρ.fl ρ.lenv (.construct iid c.val List.nil) = true :=
    lbAtom_ctorX (ρ := ρ) (iid := iid) (k := k) c
  have hev := ev_mkApps_ctorX c h2 (f := .construct iid c.val List.nil) (args0 := List.nil)
    (.atom hat) (by simpa using hlen)
  simp only [List.nil_append] at hev
  exact ⟨hev, fun _ hr => Test.LBEval.deterministic hr hev⟩

theorem closedn_mkApps_ctorX (c : Fin N) {ws : List LBTerm} (hws : ∀ w ∈ ws, closedn 0 w = true) :
    closedn 0 (mkApps (.construct iid c.val List.nil) ws) = true :=
  NaturalModel.Struct3.NatI.closedn_mkApps' rfl hws

theorem ev_fix1X (hfl : ρ.fl = defaultFlags) {b f a av r : LBTerm}
    (hf : Ev ρ f (fix1 b)) (ha : Ev ρ a av) (hav : Ev ρ av av)
    (hr : Ev ρ (csubst av 0 (csubst (fix1 b) 1 b)) r) :
    Ev ρ (.app f a) r :=
  LBEval.fix (argsv := List.nil) (by rw [hfl]; rfl) hf ha (cunfold_fix1 b)
    (LBEval.beta (.atom (by rw [hfl]; rfl)) hav hr)

/-! ## The small types and the packed trees over any `ρ` -/

open Metalean.StructSemantics
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

section model

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The small types of the tower over `ρ` with the relation family `W` (`SKG` at any `ρ`). -/
noncomputable abbrev SKX (W : TreeRelK (MR hm hi ρ) LBTerm) : SmallModelK (MR hm hi ρ) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ) W

/-- A tree with its block and arguments (`PackG` at any `ρ`). -/
abbrev PackX {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρ)) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi ρ).Obj, Σ x : IdxSet (MR hm hi ρ) ι,
      Block.Tree E (MR hm hi ρ) H I us pv x

end model

end NaturalModel.Struct3.SK.GP
