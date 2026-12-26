import Middle.ComposeK.PrimBits.LitsA

/-! # The environment of `bitsMain`: run 13

The runs are a chain of modules `GenA` to `GenN`: each step (`#ckpt_step`) has the theorem of the step before it. A run
under the hypothesis that the step before holds could be built side by side with the others, but in Lean 4.37 the kernel
then needs more than 500 s for a run that takes 40 s in this form.

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#ckpt_base L13 l13 : bitsA, 10, 13

end Middle.Prim.Bits
