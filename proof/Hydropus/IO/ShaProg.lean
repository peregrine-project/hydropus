import Asm.Nat.ShaNat
import Hydropus.IO.Tree

/-!
# SHA-256 of a message that is read

`prog` reads the number of bytes `l`, then the `l` bytes, each as a number, and writes the eight words of the digest. Its result is `l`. It keeps one block
and the state, so its memory does not grow with the message. `Hydropus/IO/ShaCorrect.lean` proves that it writes the words of `AsmNat.Sha.sha256`.

It is written on numbers only: the theorem for a program with input and output (`tree_correct`) has no step for machine words. A block and a state are
arrays of words as numbers (`AsmNat.WordArr.packW`), which is what the linked block step `Prim.sha256Absorb` takes.

* `padByte l i`: the byte `i` of the padded message, for `l ≤ i`.
* `byteAt l i`: the byte `i` of the padded message: read, or made.
* `word`, `block`, `blocks`: the next word, the next `n` words, and `k` calls of the block step.
-/

namespace Hydropus.IO.Sha

open AsmNat.ShaN (cat get hx)

/-- The number of blocks of a message of `l` bytes. -/
def count (l : Nat) : Nat := (l + 72) / 64

/-- The padding of a message of `l` bytes at the place `i ≥ l`: `0x80`, zeros, and in the last 8 bytes the number of bits. -/
def padByte (l i : Nat) : Nat :=
  if i = l then 128 else
  let j := 64 * count l - 1 - i
  if j < 8 then (8 * l) >>> (8 * j) % 256 else 0

/-- The byte `i` of the padded message. -/
def byteAt (l i : Nat) : Prog Nat := fun k => if i < l then .op opGet 0 fun r => k (r % 256) else k (padByte l i)

/-- The big-endian word at the bytes `i` to `i + 3`. -/
def word (l i : Nat) : Prog Nat := do
  let a ← byteAt l i
  let b ← byteAt l (i + 1)
  let c ← byteAt l (i + 2)
  let d ← byteAt l (i + 3)
  return ((a * 256 + b) * 256 + c) * 256 + d

/-- The next `n` words from the byte `i`, as an array. -/
def block (l : Nat) : (n i : Nat) → Prog Nat
  | 0, _ => pure 1
  | n + 1, i => do
    let w ← word l i
    let r ← block l n (i + 4)
    return cat w r

/-- `k` blocks from the byte `i`, from the state `h`. -/
def blocks (l : Nat) : (k i h : Nat) → Prog Nat
  | 0, _, h => pure h
  | k + 1, i, h => do
    let w ← block l 16 i
    blocks l k (i + 64) (Prim.sha256Absorb h w)

/-- Writes the first `n` words of the array `h`. -/
def putWords : (n h : Nat) → Prog Unit
  | 0, _ => pure ()
  | n + 1, h => do
    MonadNatIO.putNat (get h 0)
    putWords n (h >>> 64)

/-- A word by its eight hexadecimal digits. The class of the correctness theorem has unary numerals, so no literal above 20000. -/
def hex (a b c d e f g h : Nat) : Nat := hx (hx (hx (hx (hx (hx (hx a b) c) d) e) f) g) h

/-- The start state. -/
def h0 : Nat :=
  cat (hex 6 10 0 9 14 6 6 7) (cat (hex 11 11 6 7 10 14 8 5) (cat (hex 3 12 6 14 15 3 7 2) (cat (hex 10 5 4 15 15 5 3 10)
    (cat (hex 5 1 0 14 5 2 7 15) (cat (hex 9 11 0 5 6 8 8 12) (cat (hex 1 15 8 3 13 9 10 11) (cat (hex 5 11 14 0 12 13 1 9) 1)))))))

example : h0 = cat 0x6a09e667 (cat 0xbb67ae85 (cat 0x3c6ef372 (cat 0xa54ff53a (cat 0x510e527f (cat 0x9b05688c (cat 0x1f83d9ab (cat 0x5be0cd19 1))))))) := rfl

/-- **SHA-256 of the message that is read.** -/
def prog : Prog Nat := do
  let l ← MonadNatIO.getNat
  let h ← blocks l (count l) 0 h0
  putWords 8 h
  return l

/-- What is compiled. -/
def progKit : (i : Nat) → Kit i := kit (Prog.tree prog)

end Hydropus.IO.Sha
