import NaturalModel.EraseSim4.Compose4T
import EraseProof.Simulation.Ind

/-!
# The field `lit` from conditions on the environment

`LitFacts`: the statement of the field `lit` of `ErasesSim4Hyp`, `ErasesSim4HypD`,
`ErasesSim4HypT`. `NatStd`: `Nat` declared with the standard block (`Nat.zero`, `Nat.succ` at
constructor indices `0`, `1`, no parameters, `0` and `1` fields, bound to the constructors `0`,
`1` of the Metalean block `natSig` with identity field orders). `litFacts_of_env`: `LitFacts` from
`ProgEnv`, `SubEnv`, `NatStd`, the constructor encoding `CtorEncP`, the erasure of `Nat` into the
λ□ environment (`ErasesInd`) and the field skeletons of `Nat` in the type environment.
-/

namespace NaturalModel.LitSmall

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.EraseSim4 NaturalModel.SetModel.Real NaturalModel.Asm

variable {ζ : Metalean.Sigs}

/-- The statement of the field `lit` (identical in `ErasesSim4Hyp`, `ErasesSim4HypD`,
`ErasesSim4HypT`). -/
def LitFacts (lenv : GlobalDeclarations) (T : TEnv) (B : Binds ζ) (σ : EvalEnv)
    (Ep : ErParams ζ) : Prop :=
  ∀ (ηNat : Metalean.Head ζ (.inductive natSig)) (iid : InductiveId),
    B ``Nat = some (.ind ηNat 0) → IndIdOf σ ``Nat = some iid →
    Ep.ctor ηNat 0 0 List.nil = .construct iid 0 List.nil ∧
    (∀ w, Ep.ctor ηNat 0 1 (w :: List.nil) = .app (.construct iid 1 List.nil) w) ∧
    T.sig iid List.nil 0 = some List.nil ∧ T.sig iid List.nil 1 = some (.ind iid List.nil :: List.nil) ∧
    (∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (c₀ : ConstructorBody),
      lookupCtor lenv iid 0 = some (mdecl, idecl, c₀) ∧ mdecl.npars = 0 ∧ c₀.nargs = 0) ∧
    (∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (c₁ : ConstructorBody),
      lookupCtor lenv iid 1 = some (mdecl, idecl, c₁) ∧ mdecl.npars = 0 ∧ c₁.nargs = 1)

/-- **`Nat` with the standard block and constructor order**: whenever `Nat` is bound to the
sort `0` of a Metalean block of shape `natSig`, ``Nat.zero`` and ``Nat.succ`` are bound to its
constructors `0` and `1` with the identity field orders `[]` and `[0]`, and both are constructors
of `Nat` in `σ` at constructor indices `0` and `1`, without parameters, with `0` and `1` fields. -/
structure NatStd (B : Binds ζ) (σ : EvalEnv) : Prop where
  bind : ∀ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
    B ``Nat.zero = some (.ctor ηNat 0 0 List.nil) ∧
      B ``Nat.succ = some (.ctor ηNat 0 1 (0 :: List.nil))
  zero : ∃ cv : ConstructorVal, findDecl σ.decls ``Nat.zero = some (.ctorInfo cv) ∧
    cv.induct = ``Nat ∧ cv.cidx = 0 ∧ cv.numParams = 0 ∧ cv.numFields = 0
  succ : ∃ cv : ConstructorVal, findDecl σ.decls ``Nat.succ = some (.ctorInfo cv) ∧
    cv.induct = ``Nat ∧ cv.cidx = 1 ∧ cv.numParams = 0 ∧ cv.numFields = 1

/-- **The field `lit` from the environment.** -/
theorem litFacts_of_env {P : List ConstantInfo} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {lenv : GlobalDeclarations} {T : TEnv} {Ep : ErParams ζ}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) (hN : NatStd B σ)
    (hEnc : CtorEncP B σ Ep) (hind : ErasesInd E B σ lenv ``Nat)
    (hsig : ∀ iid, IndIdOf σ ``Nat = some iid →
      T.sig iid List.nil 0 = some List.nil ∧ T.sig iid List.nil 1 = some (.ind iid List.nil :: List.nil)) :
    LitFacts lenv T B σ Ep := by
  intro ηNat iid hB hid
  obtain ⟨hB0, hB1⟩ := hN.bind ηNat hB
  obtain ⟨cz, hcz, hzi, hzc, hzp, -⟩ := hN.zero
  obtain ⟨cs, hcs, hsi, hsc, hsp, -⟩ := hN.succ
  obtain ⟨hs0, hs1⟩ := hsig iid hid
  refine ⟨?_, ?_, hs0, hs1, ?_, ?_⟩
  · obtain ⟨L, hL, hlen, -⟩ := hEnc ``Nat.zero cz ηNat 0 0 List.nil iid hcz hB0 (by rw [hzi]; exact hid)
      List.nil rfl
    refine hL.trans ?_
    rw [hzc, hzp]
    obtain rfl : L = List.nil := List.eq_nil_of_length_eq_zero hlen
    rfl
  · intro w
    obtain ⟨L, hL, hlen, hperm⟩ := hEnc ``Nat.succ cs ηNat 0 1 (0 :: List.nil) iid hcs hB1 (by rw [hsi]; exact hid)
      (w :: List.nil) rfl
    refine hL.trans ?_
    rw [hsc, hsp]
    have h0 := hperm 0 0 (by simp) rfl
    match L, hlen, h0 with
    | [x], _, h0 =>
      simp at h0
      subst h0
      rfl
  · obtain ⟨mib, ob, cb, hl, hnp, hna, -⟩ := SimInd.lookupCtor_ind henv hsub hB hid hind (0 : Fin 2)
    exact ⟨mib, ob, cb, hl, hnp, hna⟩
  · obtain ⟨mib, ob, cb, hl, hnp, hna, -⟩ := SimInd.lookupCtor_ind henv hsub hB hid hind (1 : Fin 2)
    exact ⟨mib, ob, cb, hl, hnp, hna⟩

end NaturalModel.LitSmall
