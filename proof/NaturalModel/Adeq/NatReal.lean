import NaturalModel.Adeq.Transfer
import NaturalModel.Struct3.HfoGen

set_option autoImplicit false

/-!
# Realizers of trees are unique

In STRUCT's tower the realizers of a tree of a block without ordinary fields whose recursive
fields have arity `0` are determined by the tree (`rgtx_func_D`), when every recursive field has a
position (the valuation of the empty telescopes). This is the converse of
`tree_uniq_D` (a realizer determines its tree). `relO_func_T`, `relO_func_TI` lift it to the
elements of a block's tree code; `NatDecl.lean` uses them at `Nat`.
-/

namespace NaturalModel.Adeq

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL InFrag Uses Allow Val ν0)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Multi (piRelL_zero)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams}

section dataFree

variable {nl np N : Nat} {j : Fin N → Nat}
  {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => (fun _ => 0) c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}

/-- **Realizers of trees are unique** for a block without ordinary fields whose recursive fields
have arity `0`, given a position at every recursive field. -/
theorem rgtx_func_D {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
    {I : Inductive ζ (genSigX nl np ns Ns ni N fl (fun _ => 0) j (fun _ _ => 0) tg)}
    {us : Fin nl → ℕ} {pv : Fin np → (MR hm hi ρ).Obj}
    (hpos : ∀ (x : IdxSet (MR hm hi ρ) (genSigX nl np ns Ns ni N fl (fun _ => 0) j (fun _ _ => 0) tg))
      (a : Block.Shape E (MR hm hi ρ) H I us pv x) f,
      ∃ b : Block.Pos E (MR hm hi ρ) H I us pv x a, b.1 = f) :
    ∀ {x : IdxSet (MR hm hi ρ) (genSigX nl np ns Ns ni N fl (fun _ => 0) j (fun _ _ => 0) tg)}
      (t : Block.Tree E (MR hm hi ρ) H I us pv x) {v v' : LBTerm},
      RGtX hm hi (iid := iid) t v → RGtX hm hi (iid := iid) t v' → v = v' := by
  intro x t
  induction t with
  | sup x a ch ih =>
  intro v v' h₁ h₂
  obtain ⟨-, ws₁, rs₁, hv₁, -, hr₁⟩ := h₁
  obtain ⟨-, ws₂, rs₂, hv₂, -, hr₂⟩ := h₂
  have hw : ws₁ = ws₂ := funext fun i => i.elim0
  have hrs : rs₁ = rs₂ := funext fun f => by
    obtain ⟨⟨f', tv, hf⟩, hb⟩ := hpos x a f
    simp only at hb
    subst hb
    obtain rfl : tv = Fin.elim0 := funext fun i => i.elim0
    have q₁ := piRelL_zero (hr₁ f').2
    have q₂ := piRelL_zero (hr₂ f').2
    exact ih _ (q₁ hf) (q₂ hf)
  rw [hv₁, hv₂, hw, hrs]

end dataFree

/-! ## Realizers at the code of a block's trees -/

open NaturalModel.Struct3.Multi in
/-- **Realizers of an element of a block's tree code are unique**, given uniqueness on trees. -/
theorem relO_func_T {L : List (GBlk ρ)} (hL : LOK L) {b : GBlk ρ} (hb : b ∈ L) {E : Env b.ζ}
    {H : HeadSem b.ζ (MR hm hi ρ)} {us : Fin b.nl → ℕ} {pv : Fin b.np → (MR hm hi ρ).Obj}
    {x : IdxSet (MR hm hi ρ) b.sig} {lev : ℕ}
    (hs : (SmL hm hi L).Small lev (Block.Tree E (MR hm hi ρ) H b.I us pv x)) {v v' : LBTerm}
    (hfunc : ∀ t : Block.Tree E (MR hm hi ρ) H b.I us pv x,
      RGb hm hi b t v → RGb hm hi b t v' → v = v') {o : (MR hm hi ρ).Obj}
    (h₁ : (SR hm hi ρ).RelO ⟨lev + 1, (SmL hm hi L).codeK hs⟩ o v)
    (h₂ : (SR hm hi ρ).RelO ⟨lev + 1, (SmL hm hi L).codeK hs⟩ o v') : v = v' := by
  obtain ⟨z₁, rfl, r₁⟩ := h₁
  obtain ⟨z₂, e, r₂⟩ := h₂
  have g₁ := (wL_iff hm hi hL hb _ _).1 ((rel_codeKK hm hi _ _ (WL hm hi L) hs z₁ _).1 r₁)
  have g₂ := (wL_iff hm hi hL hb _ _).1 ((rel_codeKK hm hi _ _ (WL hm hi L) hs z₂ _).1 r₂)
  obtain rfl := (MR hm hi ρ).enc_inj _ e
  exact hfunc _ g₁ g₂

open NaturalModel.Struct3.Multi in
/-- `relO_func_T` for a block declared at a signature equal to the block's (`Asm.snocG`'s cast). -/
theorem relO_func_TI {L : List (GBlk ρ)} (hL : LOK L) {b : GBlk ρ} (hb : b ∈ L) {E : Env b.ζ}
    {H : HeadSem b.ζ (MR hm hi ρ)} {ι : IndSig} (e : ι = b.sig) (I : Inductive b.ζ ι)
    (hIb : castI e I = b.I) {us : Fin ι.nlevels → ℕ} {pv : Fin ι.nparams → (MR hm hi ρ).Obj}
    {x : IdxSet (MR hm hi ρ) ι} {lev : ℕ}
    (hs : (SmL hm hi L).Small lev (Block.Tree E (MR hm hi ρ) H I us pv x)) {v v' : LBTerm}
    (hfunc : ∀ us pv x (t : Block.Tree E (MR hm hi ρ) H b.I us pv x),
      RGb hm hi b t v → RGb hm hi b t v' → v = v') {o : (MR hm hi ρ).Obj}
    (h₁ : (SR hm hi ρ).RelO ⟨lev + 1, (SmL hm hi L).codeK hs⟩ o v)
    (h₂ : (SR hm hi ρ).RelO ⟨lev + 1, (SmL hm hi L).codeK hs⟩ o v') : v = v' := by
  subst e
  change I = b.I at hIb
  subst hIb
  exact relO_func_T hm hi hL hb hs (hfunc us pv x) h₁ h₂


end NaturalModel.Adeq
