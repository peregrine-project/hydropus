import Middle.LBoxNat.RecS
import Middle.LBoxNat.DeargLiftS

/-!
# The nine stages of `pgProg n` over the strict binary semantics, assembled

`pgProg_evalV`: for a realizer `R` with a check (`RealizerCheck`) and under the decidable check
`pgCheckR R n`, `pgProg n` preserves the strict evaluation `LBEvalS R` to argument values. The
proof composes the nine stages: recursor inlining (`recProg_stageV`), the two shrinking stages
(`shrIter_stageV`), and the six `PS`-transformations (`alProg_stageV`, `cfProg_stageV`,
`cseProg_stageV`, `deargProg_stageV`, `cidProg_stageV`, `liftProg_stageV`). `pgCheckS` is the check
written for the realizer `RNatS`.
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (RNatS)

namespace Middle.LBoxNat

open Middle.PG (recProg alProg cfProg cseProg deargProg cidProg liftProg pgProg)

/-- The check of the stages of `pgProg n`: the inputs of the recursor inlining and of both
shrinking stages are closed with closed bodies and have no binder `limbs` (in the first `n`
rounds of each shrinking); each `PS`-stage satisfies `psCheckS` (closed input and output, no
binder `limbs` in the input, `rgoodB` of the output's environment). -/
def pgCheckS (n : Nat) (p : GlobalDeclarations × LBTerm) : Bool :=
  let p1 := recProg p
  let p2 := shrIter {} n p1
  let p3 := alProg p2
  let p4 := cfProg p3
  let p5 := shrIter {} n p4
  let p6 := cseProg p5
  let p7 := deargProg p6
  let p8 := cidProg p7
  shrinkCheck p && noLimbsProg p && shrinkCheck p1 && noLimbsStages {} n p1 &&
    psCheckS alProg p2 && psCheckS cfProg p3 && shrinkCheck p4 && noLimbsStages {} n p4 &&
    psCheckS cseProg p5 && psCheckS deargProg p6 && psCheckS cidProg p7 && psCheckS liftProg p8

/-- The check of the stages of `pgProg n` for a realizer with a check (`pgCheckS` for `RNatS`). -/
def pgCheckR (R : Realizer) [RealizerCheck R] (n : Nat) (p : GlobalDeclarations × LBTerm) : Bool :=
  let p1 := recProg p
  let p2 := shrIter {} n p1
  let p3 := alProg p2
  let p4 := cfProg p3
  let p5 := shrIter {} n p4
  let p6 := cseProg p5
  let p7 := deargProg p6
  let p8 := cidProg p7
  shrinkCheck p && noLimbsProg p && shrinkCheck p1 && noLimbsStages {} n p1 &&
    psCheckR R alProg p2 && psCheckR R cfProg p3 && shrinkCheck p4 && noLimbsStages {} n p4 &&
    psCheckR R cseProg p5 && psCheckR R deargProg p6 && psCheckR R cidProg p7 &&
    psCheckR R liftProg p8

theorem pgCheckS_eq (n : Nat) (p : GlobalDeclarations × LBTerm) :
    pgCheckS n p = pgCheckR RNatS n p := rfl

/-- **`pgProg n` preserves the strict evaluation to argument values**, for a realizer
with a check, under `pgCheckR R`. -/
theorem pgProg_evalV {R : Realizer} [RealizerCheck R] {I : InductiveId → Bool} {n : Nat}
    {p : GlobalDeclarations × LBTerm} (hc : pgCheckR R n p = true) : StageV R I (pgProg n) p := by
  intro w hw hv
  simp only [pgCheckR, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h0'⟩, h1⟩, h2⟩, ha⟩, hcf⟩, h3⟩, h4⟩, hcse⟩, hde⟩, hcid⟩, hl⟩ := hc
  exact liftProg_stageV hl _ hw (cidProg_stageV hcid _ hw (deargProg_stageV hde _ hw
    (cseProg_stageV hcse _ hw (shrIter_stageV h3 h4 _ hw (cfProg_stageV hcf _ hw
    (alProg_stageV ha _ hw (shrIter_stageV h1 h2 _ hw (recProg_stageV h0 h0' _ hw hv))))))))

/-- **The ports preserve the strict evaluation to encodings**, for a realizer with a
check, under `pgCheckR R`. -/
theorem pgProg_evalR {R : Realizer} [RealizerCheck R] {n : Nat} {p : GlobalDeclarations × LBTerm}
    (hc : pgCheckR R n p = true) : StageR R (pgProg n) p :=
  (pgProg_evalV (I := fun _ => false) hc).enc

/-- **The ports preserve the strict evaluation to encodings**, under the check
`pgCheckS`. -/
theorem pgProg_evalS {n : Nat} {p : GlobalDeclarations × LBTerm} (hc : pgCheckS n p = true) :
    StageS (pgProg n) p :=
  pgProg_evalR (R := RNatS) hc

end Middle.LBoxNat
