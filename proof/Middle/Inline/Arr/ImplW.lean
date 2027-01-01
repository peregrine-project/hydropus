/-!
# The conversions between numbers and machine words, for the front `.kernel`

Lean's `UInt8.ofNat n` is `BitVec.ofNat 8 n`, and that is `n % 2 ^ 8` with the power through the class `NatPow`. The front `.kernel` compiles this
definition: each conversion would compute the power by closures. The functions of this file have the same value with the literal.
-/

namespace Middle.Inline.Arr.ImplW

/-! The numerals have names. The typed environment of the theorem has numbers as constructors; it compares a name with itself, but not the large numeral
of one definition with that of another. The front puts the numeral in place of its name (`betaCfg`). -/

def size16 : Nat := nat_lit 65536
def size32 : Nat := nat_lit 4294967296
def size64 : Nat := nat_lit 18446744073709551616

theorem lt8 (n : Nat) : Nat.mod n (nat_lit 256) < 2 ^ 8 := Nat.mod_lt n (by decide)
theorem lt16 (n : Nat) : Nat.mod n size16 < 2 ^ 16 := Nat.mod_lt n (by decide)
theorem lt32 (n : Nat) : Nat.mod n size32 < 2 ^ 32 := Nat.mod_lt n (by decide)
theorem lt64 (n : Nat) : Nat.mod n size64 < 2 ^ 64 := Nat.mod_lt n (by decide)

@[noinline] def ofNat8 (n : Nat) : UInt8 := ⟨⟨⟨Nat.mod n (nat_lit 256), lt8 n⟩⟩⟩
@[noinline] def ofNat16 (n : Nat) : UInt16 := ⟨⟨⟨Nat.mod n size16, lt16 n⟩⟩⟩
@[noinline] def ofNat32 (n : Nat) : UInt32 := ⟨⟨⟨Nat.mod n size32, lt32 n⟩⟩⟩
@[noinline] def ofNat64 (n : Nat) : UInt64 := ⟨⟨⟨Nat.mod n size64, lt64 n⟩⟩⟩

theorem ofNat8_eq : @UInt8.ofNat = @ofNat8 := rfl
theorem ofNat16_eq : @UInt16.ofNat = @ofNat16 := rfl
theorem ofNat32_eq : @UInt32.ofNat = @ofNat32 := rfl
theorem ofNat64_eq : @UInt64.ofNat = @ofNat64 := rfl

/-! ### A word from a number with its bound

Lean's `UInt32.ofNatLT n h` has a proof `h` of `n < 4294967296` where `n < 2 ^ 32` is needed. The typed environment of the theorem has numbers as
constructors, so it cannot compare the numeral with the power, and it refuses the definition. Here a theorem goes from the one bound to the other. -/

theorem bound8 {n : Nat} (h : n < UInt8.size) : n < 2 ^ 8 := h
theorem bound16 {n : Nat} (h : n < UInt16.size) : n < 2 ^ 16 := h
theorem bound32 {n : Nat} (h : n < UInt32.size) : n < 2 ^ 32 := h
theorem bound64 {n : Nat} (h : n < UInt64.size) : n < 2 ^ 64 := h

def ofLT8 (n : Nat) (h : n < UInt8.size) : UInt8 := ⟨⟨⟨n, bound8 h⟩⟩⟩
def ofLT16 (n : Nat) (h : n < UInt16.size) : UInt16 := ⟨⟨⟨n, bound16 h⟩⟩⟩
def ofLT32 (n : Nat) (h : n < UInt32.size) : UInt32 := ⟨⟨⟨n, bound32 h⟩⟩⟩
def ofLT64 (n : Nat) (h : n < UInt64.size) : UInt64 := ⟨⟨⟨n, bound64 h⟩⟩⟩

theorem ofLT8_eq : @UInt8.ofNatLT = @ofLT8 := rfl
theorem ofLT16_eq : @UInt16.ofNatLT = @ofLT16 := rfl
theorem ofLT32_eq : @UInt32.ofNatLT = @ofLT32 := rfl
theorem ofLT64_eq : @UInt64.ofNatLT = @ofLT64 := rfl

theorem charBound {n : Nat} (h : n.isValidChar) : n < 2 ^ 32 := by
  have := h
  simp only [Nat.isValidChar] at this
  omega
theorem charValid {n : Nat} (h : n.isValidChar) : UInt32.isValidChar ⟨⟨⟨n, charBound h⟩⟩⟩ := h
theorem zeroValid : (nat_lit 0).isValidChar := .inl (by decide)

/-- A character from its number, with the word as above. -/
def charOf (n : Nat) (h : n.isValidChar) : Char := ⟨⟨⟨⟨n, charBound h⟩⟩⟩, charValid h⟩
def surr1 : Nat := nat_lit 55296
def surr2 : Nat := nat_lit 57343
def points : Nat := nat_lit 1114112
theorem validOf {n : Nat} (h : n < surr1 ∨ surr2 < n ∧ n < points) : n.isValidChar := h
/-- The condition is `n.isValidChar` with its definition unfolded and names for the numerals. -/
def charOfNat (n : Nat) : Char :=
  if h : n < surr1 ∨ surr2 < n ∧ n < points then charOf n (validOf h) else charOf (nat_lit 0) zeroValid

theorem charOfNat_eq : @Char.ofNat = @charOfNat := rfl

end Middle.Inline.Arr.ImplW
