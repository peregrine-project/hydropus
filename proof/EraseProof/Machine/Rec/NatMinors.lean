import EraseProof.Bridge.RecWhred
import EraseProof.Core.StepsRec
import EraseProof.Machine.Hyp

/-!
# The minor premises of `Nat.rec`

`natRec_minors`: in a program environment whose binding of `Nat` is the Metalean `Nat` of
signature `natSig` (`NatBinds`), the shape that `recShape` reads from the type of the recursor of
`Nat` has two minor premises. The one of `Nat.zero` has no field and no induction hypothesis; the
one of `Nat.succ` has one field and one induction hypothesis, about member `0`, without binders.
The count comes from `IndBlock.recIHs` with the signature `natSig`.
-/

open Lean Erasure

namespace EraseProof.Machine.Rec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- **The minors of the recursor of `Nat`**: zero has no field and no induction hypothesis, succ
has one field and one induction hypothesis without binders. -/
theorem natRec_minors {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hNB : NatBinds B) {c : Name} {rv : RecursorVal} {iv : InductiveVal}
    {cvs : List ConstructorVal} (hcr : findDecl σ.decls c = some (.recInfo rv))
    (hall : rv.all = [``Nat]) (hcT : c = mkRecName ``Nat)
    (hblk : σ.recBlock? rv = some ([iv], cvs)) {motives : List (List Name)}
    {minors : List RecMinor}
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors)) :
    ∃ mz ms h, minors = [mz, ms] ∧ mz.fields = [] ∧ mz.ihs = [] ∧ ms.fields.length = 1 ∧
      ms.ihs = [h] ∧ h.member = 0 ∧ h.binders = [] := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hBA, rfl, rfl, -, hBT, -, hns, rfl⟩ :=
    RecWhred.rec_block henv hsub hcr hall hcT hblk
  obtain ⟨ηN, -, -, hN, -, -⟩ := hNB
  rw [hBT] at hN
  have hN' := Option.some.inj hN
  injection hN' with hι hη hs
  subst hι
  have hs0 : s = 0 := eq_of_heq hs
  subst hs0
  obtain ⟨⟨ζ₀, E₀, B₀, η₀, hIB⟩, -⟩ := hBA
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, -, -⟩ := hIB.recr 0
  obtain ⟨motives', mins', hsh', -, hcl⟩ := hIB.recIHs 0
  have hinput : (List.ofFn (Cs 0)).map (·.numFields) = (List.ofFn fun t => List.ofFn fun c =>
      (natSig.ctors t c).nfields + (natSig.ctors t c).nrecFields).flatten := by
    rw [RecWhred.ofFn_single hns 0, List.flatten_singleton, List.map_ofFn]
    congr 1
    funext c
    exact (hIB.ctor 0 c).2.2.2.2.2.1
  have hlen := Steps.recShape_length hshape
  rw [hinput, hRnp, hRnm, hsh'] at hshape
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hshape)
  have hl2 : mins'.length = 2 := by simpa using hlen
  match mins', hl2, hcl with
  | [mz, ms], _, hcl =>
    have h0 := hcl 0 0
    have h1 := hcl 0 1
    simp at h0 h1
    obtain ⟨hzf, hzi⟩ := h0
    obtain ⟨hsf, hsi⟩ := h1
    obtain ⟨h, hh⟩ : ∃ h, ms.ihs = [h] := by
      match hm : ms.ihs, hsi with
      | [h], _ => exact ⟨h, rfl⟩
    rw [hh] at hsi
    simp at hsi
    obtain ⟨hm, -, hb⟩ := hsi
    exact ⟨mz, ms, h, rfl, hzf, hzi, hsf, hh, hm, hb⟩

end EraseProof.Machine.Rec
