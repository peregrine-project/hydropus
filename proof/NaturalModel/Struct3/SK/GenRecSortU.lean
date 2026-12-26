import NaturalModel.Struct3.SK.GenRecAll

/-!
# Blocks whose level is `0` at some assignments (`Sort u` blocks)

The generic chain (`GenRecXRecr`, `GenRecXCtor`, `GenRecXOC`) takes the level of the block and the
smallness of its trees only at the assignments where the level is positive; at a constructor or
recursor node whose assignment gives level `0`:

* a constructor node is a proof (its type has sort `0`) and is realised by `real_proof`;
* a recursor node is a proof when the block is no syntactic subsingleton: `RecAllowed` then gives
  `l ≤ imax l (level)`, so the motive is a proposition (`oc_recr_genX`, hypothesis `hz`).

`OC_allZ`: for every valid block declared first that is no syntactic subsingleton at the
assignments where its level is `0`, `OpenCasesX` of its environment. This contains `OC_all`
(level positive everywhere), the class of `OC_prop` (level `0` everywhere, no subsingleton) and the
`Sort u` blocks that are no subsingleton. Instance: `SOr.{u} (a b : Sort u) : Sort u | inl (h : a)
| inr (h : b)` (`OCSOr`).

What fails for a `Sort u` subsingleton (`PUnit.{u}`, `S.{u} : Sort u | mk (h : P)`): at the
assignments where the level is `0`, `RecAllowed` holds for every motive (large elimination), the
major premise is a proof and is erased to `□`, and the erased recursor `recGPI` applied to `□`
has no value (the case analysis has no rule for `□` at an inductive that is not
propositional in λ□); at the assignments where the level is positive, the major premise is
realised by a constructor value and `recGPI` is needed for the recursive fields of a block with
them. `ErParams.recr η s ms m` receives neither the universe arguments nor the major premise's type,
so it cannot choose between the two erasures.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- `OC_allZ` at a block of `genSigX` with a flat numbering. -/
theorem OC_genZ {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
    {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    (I : ∀ {ζ : Sigs}, Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg))
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
    (hz : ∀ us, (I (ζ := Sigs.nil)).level.eval us = 0 → ¬ (I (ζ := Sigs.nil)).Subsingleton) :
    ∃ (N' : Nat) (r : Fin N' → Nat)
      (H : HeadSem (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))
        (MR hm hi (ρG N' r)))
      (Ep : ErParams (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))),
      HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N' r)) H ν0 ∧ Ep.Closed ∧
      OpenCasesX (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N' r)) Ep
        (canonPf (Env.nil.snoc (.inductive I)))
        ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩ :=
  ⟨N, fun c => k c + j c, HRX hm hi I, EpX iidG flN, HSRX hm hi I hI, hcRX _,
    OCXZ hm hi I hI (fun us => (I (ζ := Sigs.nil)).level.eval us - 1) law flN hflN
      (fun us h => (Nat.succ_pred_eq_of_ne_zero h).symm) hz⟩

/-- **`OpenCasesX` for every valid block declared first that is no syntactic subsingleton at the
assignments of its universe levels where its level is `0`**, with constructors and recursors kept:
in the model over `ρG N r` of the presentation `genSigX_complete`, with `HRX` and `EpX`. -/
theorem OC_allZ (ι : IndSig) (I : ∀ {ζ : Sigs}, Inductive ζ ι)
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
    (hz : ∀ us, (I (ζ := Sigs.nil)).level.eval us = 0 → ¬ (I (ζ := Sigs.nil)).Subsingleton) :
    ∃ (N : Nat) (r : Fin N → Nat) (H : HeadSem (Sigs.nil.snoc (.inductive ι)) (MR hm hi (ρG N r)))
      (Ep : ErParams (Sigs.nil.snoc (.inductive ι))),
      HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N r)) H ν0 ∧ Ep.Closed ∧
      OpenCasesX (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N r)) Ep
        (canonPf (Env.nil.snoc (.inductive I)))
        ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩ := by
  cases ι with
  | mk nl np ns ni Ns C =>
    obtain ⟨D, hD⟩ : ∃ D : Fin (NT ns Ns) → CtorSig ns, D = ctorT ⟨nl, np, ns, ni, Ns, C⟩ :=
      ⟨_, rfl⟩
    have hC : C = fun s c =>
        { nfields := (D (flT Ns s c)).nfields
          nrecFields := (D (flT Ns s c)).nrecFields
          recursiveArity := (D (flT Ns s c)).recursiveArity
          recursiveTarget := (D (flT Ns s c)).recursiveTarget } := by
      subst hD
      funext s c
      exact (ctorT_flT ⟨nl, np, ns, ni, Ns, C⟩ s c).symm
    subst hC
    clear hD
    exact OC_genZ hm hi (k := fun i => (D i).nfields) (j := fun i => (D i).nrecFields)
      (ar := fun i => (D i).recursiveArity) (tg := fun i => (D i).recursiveTarget)
      (lawT ns Ns) (flNT ns Ns) (flNT_spec ns Ns) I hI hz

/-! ## Instance: `SOr.{u} (a b : Sort u) : Sort u` -/

abbrev sorSig : IndSig where
  nlevels := 1
  nparams := 2
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _ _ :=
    { nfields := 1
      nrecFields := 0
      recursiveArity := Fin.elim0
      recursiveTarget := Fin.elim0 }

/-- `SOr.{u} (a b : Sort u) : Sort u | inl (h : a) | inr (h : b)`: a proposition at `u = 0`
(`Or`), a type at `u > 0` (`PSum` at one universe). -/
@[reducible] def sorBlock {ζ : Sigs} : Inductive ζ sorSig where
  params := #t[.sort (.param 0), .sort (.param 0)]
  indices _ := .nil
  level := .param 0
  ctors _ c := match c with
    | ⟨0, _⟩ => { ordinary := fun _ => ⟨.var 0, .param 0⟩, recursive := fun f => f.elim0,
                  targetIndices := fun i => i.elim0 }
    | ⟨1, _⟩ => { ordinary := fun _ => ⟨.var 1, .param 0⟩, recursive := fun f => f.elim0,
                  targetIndices := fun i => i.elim0 }

theorem varGetL {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (v : Var n) {T : Expr ζ ℓ n} (h : Γ.get v = T) : E[Γ] ⊢ .var v : T :=
  h ▸ hΓ.var v

theorem sorBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (sorBlock (ζ := ζ)) := by
  have h1 : E[(#t[.sort (.param 0)] : Ctx ζ 1 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have h2 : E[(#t[.sort (.param 0), .sort (.param 0)] : Ctx ζ 1 0 2)] ⊢ ok := .snoc h1 ⟨_, .sortDF⟩
  refine ⟨.snoc (.snoc .nil ⟨_, trivial, .sortDF⟩) ⟨_, trivial, .sortDF⟩, fun _ => .nil,
    fun s c => ?_⟩
  fin_cases s; fin_cases c
  · exact ⟨fun f => by fin_cases f; exact ⟨varGetL h2 0 rfl, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩, fun f => f.elim0,
      fun i => i.elim0⟩
  · exact ⟨fun f => by fin_cases f; exact ⟨varGetL h2 1 rfl, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩, fun f => f.elim0,
      fun i => i.elim0⟩

theorem sorBlock_not_subsingleton : ¬ (sorBlock (ζ := Sigs.nil)).Subsingleton := fun h => by
  have := h.unique 0 ⟨0, by decide⟩ ⟨1, by decide⟩
  simp at this

/-- **`OpenCasesX` for `SOr.{u}`**, a `Sort u` block: a proposition at `u = 0`, a type at
`u > 0`. -/
theorem OCSOr : ∃ (N : Nat) (r : Fin N → Nat)
      (H : HeadSem (Sigs.nil.snoc (.inductive sorSig)) (MR hm hi (ρG N r)))
      (Ep : ErParams (Sigs.nil.snoc (.inductive sorSig))),
      HeadSound (Env.nil.snoc (.inductive sorBlock)) (MR hm hi (ρG N r)) H ν0 ∧ Ep.Closed ∧
      OpenCasesX (Env.nil.snoc (.inductive sorBlock)) H (SR hm hi (ρG N r)) Ep
        (canonPf (Env.nil.snoc (.inductive sorBlock)))
        ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩ :=
  OC_allZ hm hi sorSig (fun {_} => sorBlock) (sorBlock_wf _)
    (fun _ _ => sorBlock_not_subsingleton)

/-! ## The erased recursor at `□` -/

/-- **The case analysis of the erased recursor at a discriminant with value `□` has no value**, in
every λ□ environment that declares the block's inductive (not propositional in λ□) under `iid`:
iota needs a constructor value, singleton elimination a propositional inductive. Under `EpX`, a
recursor node of a `Sort u` subsingleton at level `0` with a large motive has a major premise that
is a proof, erased to `□`; `recGPI` applied to it and to the minor premises reduces to this case
analysis. -/
theorem case_box_stuck {ρ : RParams} {iid : InductiveId} {N : Nat} {r : Fin N → Nat}
    [hρ : GEnvC ρ iid N r] {d : LBTerm} (hd : Ev ρ d .box) (brs : List (List BinderName × LBTerm))
    (v : LBTerm) : ¬ Ev ρ (.case (iid, 0) d brs) v := by
  intro h
  unfold Ev at h hd
  cases h with
  | iota _ hdisc _ _ _ _ _ =>
    have e := Test.LBEval.deterministic hdisc hd
    obtain ⟨-, hh⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
      (t := .box) (fun _ _ h => LBTerm.noConfusion h) _ _ e
    exact LBTerm.noConfusion hh
  | iotaBlock hfl _ => rw [hρ.h.fl] at hfl; exact absurd hfl (by simp [defaultFlags])
  | iotaSing _ _ hprop _ _ =>
    obtain ⟨_, _, hl⟩ := hρ.h.look
    simp [indIsPropAndPars, hl, bodyGN] at hprop
  | atom ha => simp [lbAtom] at ha

end NaturalModel.Struct3.SK.GP
