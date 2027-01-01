import Asm.Nat.WArrSha

/-!
# SHA-256 of a list of bytes, in the form of FIPS 180-4

`Sha.sha256` is the reference: the padding of section 5.1.1, the start state of 5.3.3, the blocks of 5.2.1 and the iteration of 6.2.2 over the block step
`WordArr.step`. A word has 32 bits. It is written to be read, not to be compiled.

* `Sha.padding_length`, `Sha.zeros_spec`: the padded message has a multiple of 64 bytes, with the least number of zeros.
* `Sha.absorb_pack`: the linked block step on two arrays of words is `WordArr.step`.
-/

namespace AsmNat.Sha

/-! ## The definition -/

/-- The number of bytes 0 in the padding of a message of `l` bytes. -/
def zeros (l : Nat) : Nat := (119 - l % 64) % 64

/-- The low 8 bytes of a number, the highest first. -/
def lenBytes (n : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (n >>> (8 * (7 - i)))

/-- **5.1.1**: the message, a bit 1, zeros, and the number of bits of the message in 64 bits. -/
def padding (m : List UInt8) : List UInt8 := m ++ 0x80 :: (List.replicate (zeros m.length) 0 ++ lenBytes (8 * m.length))

/-- The big-endian word at the byte `i`. -/
def wordAt (p : List UInt8) (i : Nat) : UInt32 :=
  let b := fun j => (p.getD (i + j) 0).toNat
  UInt32.ofNat (((b 0 * 256 + b 1) * 256 + b 2) * 256 + b 3)

/-- **5.2.1**: the 16 words of the block `i`. -/
def blockAt (p : List UInt8) (i : Nat) : List UInt32 := (List.range 16).map fun j => wordAt p (64 * i + 4 * j)

/-- **5.3.3**: the start state. -/
def H0 : List UInt32 := [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- **6.2.2**: the state after `n` blocks. -/
def hash (p : List UInt8) : Nat → List UInt32
  | 0 => H0
  | n + 1 => (WordArr.step (hash p n) (blockAt p n)).toList

/-- The digest as eight words. -/
def digest (m : List UInt8) : List UInt32 := hash (padding m) ((padding m).length / 64)

/-- The bytes of a word, the highest first. -/
def bytesOf (w : UInt32) : List UInt8 := [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- **SHA-256.** -/
def sha256 (m : List UInt8) : List UInt8 := (digest m).flatMap bytesOf

/-! ## Tests: published digests -/

private def ofString (s : String) : List UInt8 := s.toUTF8.data.toList

#guard digest [] = [0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924, 0x27ae41e4, 0x649b934c, 0xa495991b, 0x7852b855]
#guard digest (ofString "abc") = [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]
#guard digest (ofString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
  [0x248d6a61, 0xd20638b8, 0xe5c02693, 0x0c3e6039, 0xa33ce459, 0x64ff2167, 0xf6ecedd4, 0x19db06c1]
#guard digest (List.replicate 1000 97) = [0x41edece4, 0x2d63e8d9, 0xbf515a9b, 0xa6932e1c, 0x20cbc9f5, 0xa5d13464, 0x5adb5db1, 0xb9737ea3]
#guard (sha256 (ofString "abc")).take 5 = [0xba, 0x78, 0x16, 0xbf, 0x8f]

/-! ## The padding -/

theorem length_lenBytes (n : Nat) : (lenBytes n).length = 8 := by simp [lenBytes]

/-- The number of zeros is the least one with which the length field ends a block. -/
theorem zeros_spec (l : Nat) : (l + 1 + zeros l) % 64 = 56 ∧ ∀ z, (l + 1 + z) % 64 = 56 → zeros l ≤ z := by
  unfold zeros
  exact ⟨by omega, fun z hz => by omega⟩

theorem padding_length (m : List UInt8) : (padding m).length = 64 * ((m.length + 72) / 64) := by
  simp only [padding, List.length_append, List.length_cons, List.length_replicate, length_lenBytes, zeros]
  omega

theorem digest_eq (m : List UInt8) : digest m = hash (padding m) ((m.length + 72) / 64) := by
  rw [digest, padding_length, Nat.mul_div_cancel_left _ (by decide)]

theorem length_hash (p : List UInt8) : ∀ n, (hash p n).length = 8
  | 0 => rfl
  | _ + 1 => Vector.length_toList

theorem length_blockAt (p : List UInt8) (i : Nat) : (blockAt p i).length = 16 := by simp [blockAt]

theorem length_sha256 (m : List UInt8) : (sha256 m).length = 32 := by
  have h : ∀ l : List UInt32, (l.flatMap bytesOf).length = 4 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons w l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, bytesOf, List.length_nil]; omega
  rw [sha256, h, digest, length_hash]

/-! ## The linked block step -/

/-- The words of 32 bits as an array of words of 64 bits. -/
def pack (ws : List UInt32) : Nat := WordArr.packW (ws.map (·.toUInt64))

theorem mask32 (v : UInt32) : v.toUInt64 &&& ~~~(0xffffffff : UInt64) = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  show v.toNat &&& 0xffffffff00000000 = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  rcases Nat.lt_or_ge i 32 with h | h
  · rw [(show ∀ i < 32, Nat.testBit 0xffffffff00000000 i = false by decide) i h, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) h)), Bool.false_and]

theorem words_ofWords (ws : List UInt64) : (WArr.ofWords ws).words = ws := by
  apply List.ext_getElem
  · rw [WArr.length_words]
  · intro i h1 h2
    simp only [WArr.words, List.getElem_map, List.getElem_range]
    exact WArr.get_ofWords ws i h2

theorem arrOk_pack {ws : List UInt32} {n : Nat} (h : ws.length = n) : WordArr.arrOk n 0xffffffff (pack ws) = true := by
  subst h
  have hl : (ws.map (·.toUInt64)).length = ws.length := by simp
  rw [← hl]
  refine (WArr.arrOk_val (WArr.ofWords (ws.map (·.toUInt64)))).2 fun i hi => ?_
  rw [WArr.get_ofWords _ i hi, List.getElem_map]
  exact mask32 _

theorem unpack_pack {ws : List UInt32} {n : Nat} (h : ws.length = n) : (WordArr.unpackW n (pack ws)).toList = ws.map (·.toUInt64) := by
  subst h
  have hl : (ws.map (·.toUInt64)).length = ws.length := by simp
  rw [← hl]
  exact (WArr.unpackW_val (WArr.ofWords (ws.map (·.toUInt64)))).trans (words_ofWords _)

/-- **The linked block step is the block step of the standard**, on arrays. -/
theorem absorb_pack {h b : List UInt32} (hh : h.length = 8) (hb : b.length = 16) :
    Prim.sha256Absorb (pack h) (pack b) = pack (WordArr.step h b).toList := by
  have e : ∀ l : List UInt32, (l.map (·.toUInt64)).map (·.toUInt32) = l := fun l => by
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => UInt32.toUInt32_toUInt64 x).trans (List.map_id l)
  simp only [Prim.sha256Absorb_eq, WordArr.absorbL, WordArr.shaArgs, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    arrOk_pack hh, arrOk_pack hb, Bool.and_self, ite_true, List.map_cons, List.map_nil, unpack_pack hh, unpack_pack hb, WordArr.absorb,
    List.getD_cons_zero, List.getD_cons_succ, e, Vector.toList_map]
  rfl

end AsmNat.Sha
