import Asm.Nat.Sha256
import Hydropus.IO.ShaProg

/-!
# The program that reads a message writes its SHA-256 digest

`prog_trace`: at the responses `l`, then `l` numbers, then eight more for the writes, the operations of `Sha.prog` are `l + 1` reads and the writes of the eight
words of `AsmNat.Sha.digest` of the message, and the result is `l`. The message has the numbers modulo 256 as its bytes, so nothing is assumed of them.

* `Reads m p i j v`: from the byte `i` the program `p` reads the bytes of the message before the byte `j` and goes on with the value `v`. `Reads.bind` composes, so
  the proof goes along the program: a byte, a word, a block, the loop.
* `padByte_eq`: the bytes that the program makes are those of `AsmNat.Sha.padding`.
-/

namespace Hydropus.IO.Sha

open AsmNat.ShaN (cat get)
open AsmNat.Sha (padding hash blockAt wordAt pack zeros lenBytes digest)

/-! ## The padding -/

/-- The bytes that the program makes are those of the padding. -/
theorem padByte_eq (m : List UInt8) {i : Nat} (h1 : m.length ≤ i) (h2 : i < 64 * count m.length) :
    padByte m.length i = ((padding m).getD i 0).toNat := by
  have hz : m.length + 9 + zeros m.length = 64 * count m.length := by unfold zeros count; omega
  unfold padding
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h1]
  unfold padByte
  by_cases h3 : i = m.length
  · rw [ite_eq_left h3, h3, Nat.sub_self]; rfl
  rw [ite_eq_right h3]
  obtain ⟨j, hj⟩ : ∃ j, i - m.length = j + 1 := ⟨i - m.length - 1, by omega⟩
  rw [hj, List.getElem?_cons_succ]
  dsimp only
  by_cases h4 : j < zeros m.length
  · rw [ite_eq_right (by omega), List.getElem?_append_left (by simpa using h4), List.getElem?_replicate, ite_eq_left h4]; rfl
  · rw [ite_eq_left (by omega), List.getElem?_append_right (by simpa using h4), List.length_replicate]
    have h5 : j - zeros m.length < 8 := by omega
    unfold lenBytes
    rw [List.getElem?_map, List.getElem?_range h5, Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
    congr 3
    omega

/-! ## Programs that read -/

/-- The operations `n` reads before those of `t`. -/
def pre (n : Nat) (t : List (Nat × Nat) × Option Nat) : List (Nat × Nat) × Option Nat := (List.replicate n (opGet, 0) ++ t.1, t.2)

theorem pre_pre (a b : Nat) (t : List (Nat × Nat) × Option Nat) : pre a (pre b t) = pre (a + b) t := by
  simp only [pre, ← List.append_assoc, List.replicate_append_replicate]

/-- From the byte `i` the program `p` reads the bytes of the message `rs` before `j` and goes on with the value `v`. -/
def Reads {α : Type} (rs : List Nat) (p : Prog α) (i j : Nat) (v : α) : Prop :=
  i ≤ j ∧ ∀ (k : α → Tree) (rest : List Nat), (p k).trace (rs.drop i ++ rest) = pre (min j rs.length - min i rs.length) ((k v).trace (rs.drop j ++ rest))

theorem Reads.pure {α : Type} {rs : List Nat} (v : α) (i : Nat) : Reads rs (Pure.pure v : Prog α) i i v :=
  ⟨Nat.le_refl i, fun k rest => by rw [Nat.sub_self]; rfl⟩

theorem Reads.bind {α β : Type} {rs : List Nat} {p : Prog α} {f : α → Prog β} {i j n : Nat} {v : α} {w : β} (h1 : Reads rs p i j v)
    (h2 : Reads rs (f v) j n w) : Reads rs (p >>= f) i n w := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun k rest => ?_⟩
  have h3 := h1.1
  have h4 := h2.1
  show (p fun a => f a k).trace _ = _
  rw [h1.2, h2.2, pre_pre]
  congr 1
  omega

/-! ## The program, piece by piece -/

variable {rs : List Nat}

/-- The bytes of the message that is read. -/
def bytes (rs : List Nat) : List UInt8 := rs.map UInt8.ofNat

theorem length_bytes (rs : List Nat) : (bytes rs).length = rs.length := List.length_map _

theorem byteAt_reads {i : Nat} (h : i < 64 * count rs.length) :
    Reads rs (byteAt rs.length i) i (i + 1) ((padding (bytes rs)).getD i 0).toNat := by
  refine ⟨Nat.le_succ i, fun k rest => ?_⟩
  unfold byteAt
  by_cases hi : i < rs.length
  · rw [ite_eq_left hi, List.drop_eq_getElem_cons hi]
    have e : ((padding (bytes rs)).getD i 0).toNat = rs[i] % 256 := by
      unfold padding
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rwa [length_bytes]), bytes, List.getElem?_map, List.getElem?_eq_getElem hi]
      exact UInt8.toNat_ofNat'
    have e2 : min (i + 1) rs.length - min i rs.length = 1 := by omega
    rw [e, e2]
    rfl
  · have e2 : min (i + 1) rs.length - min i rs.length = 0 := by omega
    have h1 := padByte_eq (bytes rs) (by rw [length_bytes]; omega) (i := i) (by rwa [length_bytes])
    rw [length_bytes] at h1
    rw [ite_eq_right hi, h1, e2, List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl

theorem word_reads {i : Nat} (h : i + 3 < 64 * count rs.length) :
    Reads rs (word rs.length i) i (i + 4) (wordAt (padding (bytes rs)) i).toNat := by
  have e : (wordAt (padding (bytes rs)) i).toNat = ((((padding (bytes rs)).getD i 0).toNat * 256 + ((padding (bytes rs)).getD (i + 1) 0).toNat) * 256 +
      ((padding (bytes rs)).getD (i + 2) 0).toNat) * 256 + ((padding (bytes rs)).getD (i + 3) 0).toNat := by
    unfold wordAt
    have h0 := ((padding (bytes rs)).getD i 0).toNat_lt
    have h1 := ((padding (bytes rs)).getD (i + 1) 0).toNat_lt
    have h2 := ((padding (bytes rs)).getD (i + 2) 0).toNat_lt
    have h3 := ((padding (bytes rs)).getD (i + 3) 0).toNat_lt
    dsimp only [Nat.add_zero]
    rw [UInt32.toNat_ofNat']
    omega
  rw [e]
  exact (byteAt_reads (by omega)).bind ((byteAt_reads (by omega)).bind ((byteAt_reads (by omega)).bind ((byteAt_reads (by omega)).bind (.pure _ _))))

theorem cat_pack (w : UInt32) (ws : List UInt32) : cat w.toNat (pack ws) = pack (w :: ws) := by
  show w.toNat + 2 ^ 64 * pack ws = w.toUInt64.toNat + 2 ^ 64 * pack ws
  rw [UInt32.toNat_toUInt64]

theorem block_reads : ∀ (n i : Nat), i + 4 * n ≤ 64 * count rs.length →
    Reads rs (block rs.length n i) i (i + 4 * n) (pack ((List.range n).map fun j => wordAt (padding (bytes rs)) (i + 4 * j)))
  | 0, i, _ => .pure _ _
  | n + 1, i, h => by
    have ih := block_reads n (i + 4) (by omega)
    have e : pack ((List.range (n + 1)).map fun j => wordAt (padding (bytes rs)) (i + 4 * j)) =
        cat (wordAt (padding (bytes rs)) i).toNat (pack ((List.range n).map fun j => wordAt (padding (bytes rs)) (i + 4 + 4 * j))) := by
      rw [cat_pack, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg (fun l => pack (wordAt (padding (bytes rs)) i :: l)) (List.map_congr_left fun j _ => ?_)
      exact congrArg (wordAt (padding (bytes rs))) (show i + 4 * (j + 1) = i + 4 + 4 * j by omega)
    rw [e, show i + 4 * (n + 1) = i + 4 + 4 * n by omega]
    exact (word_reads (by omega)).bind (ih.bind (.pure _ _))

/-- **The loop computes the states of the standard.** -/
theorem blocks_reads : ∀ (k n : Nat), n + k ≤ count rs.length →
    Reads rs (blocks rs.length k (64 * n) (pack (hash (padding (bytes rs)) n))) (64 * n) (64 * (n + k)) (pack (hash (padding (bytes rs)) (n + k)))
  | 0, n, _ => .pure _ _
  | k + 1, n, h => by
    have h1 := block_reads (rs := rs) 16 (64 * n) (by omega)
    have h2 := blocks_reads k (n + 1) (by omega)
    rw [show n + (k + 1) = n + 1 + k by omega]
    have e : pack (hash (padding (bytes rs)) (n + 1)) = Prim.sha256Absorb (pack (hash (padding (bytes rs)) n)) (pack (blockAt (padding (bytes rs)) n)) :=
      (AsmNat.Sha.absorb_pack (AsmNat.Sha.length_hash _ _) (AsmNat.Sha.length_blockAt _ _)).symm
    rw [e] at h2
    exact h1.bind h2

theorem h0_eq (p : List UInt8) : h0 = pack (hash p 0) := by
  show h0 = pack AsmNat.Sha.H0
  decide +kernel

/-! ## The writes -/

theorem putWords_trace : ∀ (ws : List UInt32) (ps rest : List Nat) (k : Unit → Tree), ps.length = ws.length →
    (putWords ws.length (pack ws) k).trace (ps ++ rest) =
      (ws.map (fun w => (opPut, w.toNat)) ++ ((k ()).trace rest).1, ((k ()).trace rest).2)
  | [], [], _, _, _ => rfl
  | w :: ws, p :: ps, rest, k, h => by
    have hw := w.toNat_lt
    have e0 : pack (w :: ws) = w.toNat + 2 ^ 64 * pack ws := (cat_pack w ws).symm
    have e1 : get (pack (w :: ws)) 0 = w.toNat := by
      show (pack (w :: ws) >>> (64 * 0)) % 2 ^ 32 = _
      rw [Nat.mul_zero, Nat.shiftRight_zero, e0]
      omega
    have e2 : pack (w :: ws) >>> 64 = pack ws := by
      rw [e0, Nat.shiftRight_eq_div_pow]
      omega
    have ih := putWords_trace ws ps rest k (Nat.succ.inj h)
    show (Tree.op opPut (get (pack (w :: ws)) 0) fun _ => putWords ws.length (pack (w :: ws) >>> 64) k).trace (p :: (ps ++ rest)) = _
    rw [e1, e2]
    simp only [Tree.trace, ih, List.map_cons, List.cons_append]

/-! ## The program -/

/-- **The program writes the SHA-256 digest of the message that it reads.** The responses are the number of bytes, the bytes `rs` (each number modulo 256), and
one response `ps` to each write, which is not used. -/
theorem prog_trace (rs ps : List Nat) (hp : ps.length = 8) :
    (Prog.tree prog).trace (rs.length :: (rs ++ ps)) =
      (List.replicate (rs.length + 1) (opGet, 0) ++ (digest (bytes rs)).map (fun w => (opPut, w.toNat)), some rs.length) := by
  have hc : rs.length ≤ 64 * count rs.length := by unfold count; omega
  have h := (blocks_reads (rs := rs) (count rs.length) 0 (by omega)).2 (fun h => (putWords 8 h) fun _ => .ret rs.length) ps
  rw [Nat.zero_add, List.drop_eq_nil_of_le hc, ← h0_eq, List.nil_append] at h
  have hl : (hash (padding (bytes rs)) (count rs.length)).length = 8 := AsmNat.Sha.length_hash _ _
  have h2 := putWords_trace (hash (padding (bytes rs)) (count rs.length)) ps List.nil (fun _ => .ret rs.length) (hp.trans hl.symm)
  rw [hl, List.append_nil] at h2
  rw [h2] at h
  have h3 : (Prog.tree prog).trace (rs.length :: (rs ++ ps)) = pre 1 ((blocks rs.length (count rs.length) 0 h0
      fun h => (putWords 8 h) fun _ => .ret rs.length).trace (rs ++ ps)) := rfl
  have h4 : digest (bytes rs) = hash (padding (bytes rs)) (count rs.length) := by rw [AsmNat.Sha.digest_eq, length_bytes]; rfl
  rw [h3, h4]
  refine (congrArg (pre 1) h).trans ?_
  rw [pre_pre, Nat.min_eq_right hc]
  simp only [pre, Tree.trace, List.append_nil, Nat.mul_zero, Nat.zero_min, Nat.sub_zero, Nat.add_comm 1]

/-- The same for a list of bytes. -/
theorem prog_trace_bytes (m : List UInt8) (ps : List Nat) (hp : ps.length = 8) :
    (Prog.tree prog).trace (m.length :: (m.map (·.toNat) ++ ps)) =
      (List.replicate (m.length + 1) (opGet, 0) ++ (digest m).map (fun w => (opPut, w.toNat)), some m.length) := by
  have h := prog_trace (m.map (·.toNat)) ps hp
  have e : bytes (m.map (·.toNat)) = m := by
    unfold bytes
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => UInt8.ofNat_toNat).trans (List.map_id m)
  rwa [e, List.length_map] at h

/-- **The kit that is compiled**, observed as the driver does: `ask` and `next` at the start tree. -/
theorem progKit_trace (m : List UInt8) (ps : List Nat) (hp : ps.length = 8) :
    askTrace (progKit 1) (progKit 2) (progKit 0) (m.length :: (m.map (·.toNat) ++ ps)) =
      (List.replicate (m.length + 1) (opGet, 0) ++ (digest m).map (fun w => (opPut, w.toNat)), some m.length) :=
  (askTrace_eq _ _).trans (prog_trace_bytes m ps hp)

/-- **The numbers that pass are below `2^63`**, as `tree_correct` asks (`SmallTrace`), for a message of fewer than `2^63` bytes: those that are written have 32 bits. -/
theorem digest_small (m : List UInt8) : ∀ w ∈ digest m, w.toNat < 2 ^ 63 := fun w _ => Nat.lt_trans w.toNat_lt (by decide)

end Hydropus.IO.Sha
