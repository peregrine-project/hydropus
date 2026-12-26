import Hydropus.Print.LlvmModule

/-!
# What `llvmText` does not keep

The theorems `*_same_text` give two different modules with the same text, so no reader takes every module back.
`printableB` excludes one of each pair, except for the constants: `const_same_text` is why `readLlvm_llvmText` gives
`signedConsts m`.
-/

namespace Hydropus.Print

open PureVeir.Compiler

/-- A function `f` with one block. -/
def oneBlock (args : List MArg) (params : List MTy) (ops : Array MOp) (term : MTerm) : MModule :=
  { funcs := [{ name := "f", params, ret := .i 8,
                blocks := [{ label := "entry", args, ops, term }] }] }

/-- A function with an entry block that ends in `term` and a block `b` with one argument. -/
def twoBlocks (term : MTerm) : MModule :=
  { funcs := [{ name := "f", params := [], ret := .i 8,
                blocks := [{ label := "entry", args := [], ops := #[], term },
                  { label := "b", args := [("y", .i 8)], ops := #[], term := .ret ("y", .i 8) }] }] }

/-- The first operation of the first function. -/
def firstOp (m : MModule) : Option MOp :=
  (m.funcs.head?.bind fun f => f.blocks.head?).bind fun b => b.ops[0]?

/-- **A constant is changed**: `255 : i8` is printed as `-1`. -/
theorem const_same_text :
    llvmText (oneBlock [] [] #[.const "c" (.i 8) 255] (.ret ("c", .i 8)))
      = llvmText (oneBlock [] [] #[.const "c" (.i 8) (-1)] (.ret ("c", .i 8))) ∧
    firstOp (oneBlock [] [] #[.const "c" (.i 8) 255] (.ret ("c", .i 8)))
      ≠ firstOp (oneBlock [] [] #[.const "c" (.i 8) (-1)] (.ret ("c", .i 8))) := by
  refine ⟨?_, by decide⟩
  have h : signedOf 8 255 = signedOf 8 (-1) := by decide
  simp [llvmText, llFunc, oneBlock, llOp, llLine, MOp.ll, h]

/-- So `readLlvm (llvmText m) = some m` is false, also for a printable module. -/
theorem readLlvm_llvmText_self_false :
    ∃ m : MModule, printableB m = true ∧ readLlvm (llvmText m) ≠ some m := by
  refine ⟨oneBlock [] [] #[.const "c" (.i 8) 255] (.ret ("c", .i 8)), by decide, ?_⟩
  rw [readLlvm_llvmText _ (by decide)]
  intro h
  have := congrArg (Option.bind · firstOp) h
  have h8 : signedOf 8 255 = -1 := by decide
  simp [firstOp, signedConsts, signedBlock, signedConst, oneBlock, widthOf, h8] at this

/-- The exact form holds where the constants are in the signed range already. -/
theorem readLlvm_llvmText_of_signed (m : MModule) (h : printableB m = true) (hs : signedConsts m = m) :
    readLlvm (llvmText m) = some m := by
  rw [readLlvm_llvmText m h, hs]

/-- The new value has the same bits, and it is what a second printing keeps. -/
theorem signedConst_bits (w : Nat) (v : Int) : signedOf w v % 2 ^ w = v % 2 ^ w ∧ signedOf w (signedOf w v) = signedOf w v :=
  ⟨signedOf_emod w v, signedOf_signedOf w v⟩

/-- **The parameter types of a function with blocks are dropped**: the text has those of the entry block. -/
theorem params_same_text :
    llvmText (oneBlock [("x", .i 8)] [.i 8] #[] (.ret ("x", .i 8)))
      = llvmText (oneBlock [("x", .i 8)] [.ptr] #[] (.ret ("x", .i 8))) := rfl

/-- **The type of an argument of a branch is dropped**: the `phi` line has the type of the block argument. -/
theorem edgeType_same_text :
    llvmText (twoBlocks (.br "b" [("x", .i 8)])) = llvmText (twoBlocks (.br "b" [("x", .i 64)])) := by
  simp [llvmText, llFunc, twoBlocks, edges, MTerm.ll]

/-- **A predicate above 9 is printed as `uge`**. -/
theorem icmp_same_text :
    llvmText (oneBlock [] [] #[.icmp "c" 9 (.i 8) "a" "b"] (.ret ("c", .i 8)))
      = llvmText (oneBlock [] [] #[.icmp "c" 10 (.i 8) "a" "b"] (.ret ("c", .i 8))) := by
  simp [llvmText, llFunc, oneBlock, llOp, llLine, MOp.ll, icmpName]

/-- **The type `ptr` of `intr.umulh` is dropped**: it is printed as `i64` (LLVM rejects the text of a pointer operand). -/
theorem umulh_same_text :
    llvmText (oneBlock [] [] #[.binop "r" "intr.umulh" .ptr "a" "b"] (.ret ("r", .i 8)))
      = llvmText (oneBlock [] [] #[.binop "r" "intr.umulh" (.i 64) "a" "b"] (.ret ("r", .i 8))) := by
  simp [llvmText, llFunc, oneBlock, llOp]

/-- **With one target for both branches of a `condBr`, different arguments give a `phi` with two values for one
predecessor**. LLVM rejects such a text, so `printableB` excludes the module. (This is not a pair with the same text.) -/
theorem condBr_one_target_not_printable :
    printableB (twoBlocks (.condBr "c" "b" [("u", .i 8)] "b" [("v", .i 8)])) = false := by decide

/-- **A call of a function whose name begins with `llvm.` is not printable**: LLVM reads one of its own functions there. Its verifier
accepts this module, and `llvm.ctpop.i8` counts the bits of its argument whatever the module says about that name. -/
theorem llvm_name_not_printable :
    printableB (oneBlock [("x", .i 8)] [.i 8] #[.call "r" (.i 8) "llvm.ctpop.i8" [("x", .i 8)]] (.ret ("r", .i 8))) = false ∧
      printableB (oneBlock [("x", .i 8)] [.i 8] #[.call "r" (.i 8) "llvm_ctpop" [("x", .i 8)]] (.ret ("r", .i 8))) = true := by decide

end Hydropus.Print
