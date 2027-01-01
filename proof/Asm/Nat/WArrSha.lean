import Asm.Nat.WArr
import Asm.Nat.ShaNat

/-!
# The linked block step on arrays of words

`Prim.sha256Absorb` is a function on numbers. `sha256Absorb_get`: on a state and a block whose words have 32 bits, its result is the array of
the words of `WordArr.absorb`. `arrOk_val` and `unpackW_val` say the same of the domain and of the words for any length and any mask, so
another primitive on arrays needs only its own last line.
-/

namespace AsmNat.WArr

variable {n : Nat}

/-- The words of an array. -/
def words (a : WArr n) : List UInt64 := (List.range n).map a.get

theorem length_words (a : WArr n) : a.words.length = n := by simp [words]

/-- **The domain**: an array is accepted if its words have only the bits of `mask`. -/
theorem arrOk_val {mask : UInt64} (a : WArr n) : WordArr.arrOk n mask a.val = true ↔ ∀ i < n, a.get i &&& ~~~mask = 0 := by
  simp only [WordArr.arrOk, a.ok, BEq.rfl, Bool.true_and, List.all_eq_true, List.mem_range, beq_iff_eq]
  exact Iff.rfl

theorem unpackW_val (a : WArr n) : (WordArr.unpackW n a.val).toList = a.words := by
  apply List.ext_getElem
  · simp [length_words]
  · intro i h1 h2
    simp only [WordArr.unpackW, Vector.getElem_toList, Vector.getElem_ofFn, words, List.getElem_map, List.getElem_range]
    rfl

/-- The number of the words `ws` is an array. -/
theorem packW_ok : ∀ ws : List UInt64, WordArr.packW ws >>> (64 * ws.length) = 1
  | [] => rfl
  | w :: ws => (cons w ⟨WordArr.packW ws, packW_ok ws⟩).ok

/-- The array of the words `ws`. -/
def ofWords (ws : List UInt64) : WArr ws.length := ⟨WordArr.packW ws, packW_ok ws⟩

theorem get_ofWords : ∀ (ws : List UInt64) (i : Nat) (h : i < ws.length), (ofWords ws).get i = ws[i]
  | w :: ws, 0, _ => get_cons_zero w (ofWords ws)
  | w :: ws, i + 1, h => (get_cons_succ w (ofWords ws) i).trans (get_ofWords ws i (Nat.lt_of_succ_lt_succ h))

theorem get_ofNat {x i : Nat} (h : x >>> (64 * n) = 1) : (ofNat n x).get i = UInt64.ofNat (x >>> (64 * i)) := by
  rw [ofNat, dite_eq_left h]; rfl

/-- **The block step on arrays**: from a state and a block of words of 32 bits, the words of the new state. -/
theorem sha256Absorb_get (h : WArr 8) (w : WArr 16) (hh : ∀ i < 8, h.get i &&& ~~~(0xffffffff : UInt64) = 0)
    (hw : ∀ i < 16, w.get i &&& ~~~(0xffffffff : UInt64) = 0) {i : Nat} (hi : i < 8) :
    (ofNat 8 (Prim.sha256Absorb h.val w.val)).get i = (WordArr.absorb [h.words, w.words])[i] := by
  have e : Prim.sha256Absorb h.val w.val = WordArr.packW (WordArr.absorb [h.words, w.words]).toList := by
    simp only [Prim.sha256Absorb_eq, WordArr.absorbL, WordArr.shaArgs, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
      (arrOk_val h).mpr hh, (arrOk_val w).mpr hw, Bool.and_self, ite_true, List.map_cons, List.map_nil, unpackW_val]
  have hl : (WordArr.absorb [h.words, w.words]).toList.length = 8 := Vector.length_toList
  have hk := packW_ok (WordArr.absorb [h.words, w.words]).toList
  rw [hl] at hk
  rw [e, get_ofNat hk]
  exact (get_ofWords _ i (by rw [hl]; exact hi)).trans (Vector.getElem_toList _)

/-! ## Tests on the real definitions -/

/-- The start state, and the only block of `abc`. -/
private def h0 : List UInt64 := [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
private def abc : List UInt64 := [0x61626380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24]

#guard (WordArr.absorb [h0, abc]).toList =
  [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]
#guard WordArr.absorbL [(ofWords h0).val, (ofWords abc).val] = WordArr.packW (WordArr.absorb [h0, abc]).toList
/-- Lean's kernel computes the block step at numerals. -/
example : Prim.sha256Absorb (WordArr.packW h0) (WordArr.packW abc) = WordArr.packW
    [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad] := by decide +kernel
-- outside the domain the result is 0: a wrong length, a word of 33 bits, no array, a top limb that is not 1
#guard WordArr.absorbL [(ofWords h0).val, (ofWords h0).val] = 0
#guard WordArr.absorbL [(ofWords (0x100000000 :: h0.tail)).val, (ofWords abc).val] = 0
#guard WordArr.absorbL [(ofWords h0).val, 5] = 0
#guard WordArr.absorbL [(ofWords h0).val + 2 ^ 512, (ofWords abc).val] = 0
#guard (ofFn 5 fun i => UInt64.ofNat (i * i)).words = [0, 1, 4, 9, 16]
#guard ((ofFn 5 fun i => UInt64.ofNat (i * i)).set 3 7).words = [0, 1, 4, 7, 16]
#guard ((ofFn 2 fun _ => 0 - 1).set 9 7).words = [0 - 1, 0 - 1]

end AsmNat.WArr
