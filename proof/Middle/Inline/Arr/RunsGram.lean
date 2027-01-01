/-! Programs that go through the grammar of what a program may do with a primitive type: element types, fields, literals, matches, loops, strings. -/

namespace PrimGram

/-! ## Element types -/

structure P where
  a : UInt8
  c : Char
  n : Nat
  w : UInt32
  b : Bool
def nest : Nat := let a : Array (Array Nat) := #[#[1, 2], #[3], #[]]; (a[0]!)[1]! * 10 + (a[1]!).size
def structs : Nat := let a : Array P := #[⟨3, 'x', 5, 70000, true⟩, ⟨4, 'y', 6, 7, false⟩]
  match a[1]? with
  | some p => p.a.toNat + p.c.toNat + p.n + p.w.toNat + (if p.b then 1 else 0)
  | none => 0
def words : Nat := let a : Array UInt32 := #[1, 2, 3]; (a[2]!).toNat + a.size
def bools : Nat := let a : Array Bool := #[true, false]; if a[0]! then 1 else 2
def funs : Nat := let a : Array (Nat → Nat) := #[fun x => x + 1, fun x => x * 2]; (a.getD 1 id) 21
def opts : Nat := let a : Array (Option Nat) := #[none, some 4]; match a[1]! with | some x => x | none => 9
def arrB : Nat := let a : Array ByteArray := #[ByteArray.empty.push 3]; ((a[0]!).get! 0).toNat

/-! ## Primitive values in structures and lists -/

structure Q where
  xs : Array Nat
  bs : ByteArray
def inStruct : Nat := let q : Q := ⟨#[1, 2, 3], ByteArray.empty.push 7⟩; q.xs.size + (q.bs.get! 0).toNat
def inList : Nat := let l := [#[1], #[2, 3]]; (l.map Array.size).foldl (· + ·) 0

/-! ## Literals, matches, contents -/

def matchA (a : Array Nat) : Nat := match a with | #[x, y] => x * 10 + y | _ => 0
def mat : Nat := matchA #[4, 2]
def toL : Nat := (#[1, 2, 3].toList.map (· + 1)).foldl (· + ·) 0
def ofL : Nat := (List.toArray [1, 2, 3]).size
def mkA : Nat := (Array.mk [1, 2, 3]).size
def dataB : Nat := (ByteArray.mk #[1, 2, 3]).size + (ByteArray.empty.push 3).data.size

/-! ## Loops and library functions -/

def mapA : Nat := (#[1, 2, 3].map (· + 1)).foldl (· + ·) 0
def forA : Nat := Id.run do
  let mut s := 0
  for x in #[1, 2, 3] do s := s + x
  return s
def forR : Nat := Id.run do
  let mut a := #[]
  for i in [0:5] do a := a.push (i * i)
  return a.foldl (· + ·) 0
def popA : Nat := (#[1, 2, 3].pop).back!
def swapA : Nat := (#[1, 2, 3].swapIfInBounds 0 2)[0]!
def appA : Nat := (#[1, 2] ++ #[3]).size
def modA : Nat := (#[1, 2, 3].modify 1 (· * 5))[1]!
def revA : Nat := (#[1, 2, 3].reverse)[0]!
def filA : Nat := (#[1, 2, 3, 4].filter (· % 2 == 0)).size
def eqA : Nat := if #[1, 2] == #[1, 2] then 1 else 0

/-! ## Strings. Lean computes the first ones when it compiles them -/

def strL : Nat := "hello".length
def strB : Nat := "hello".utf8ByteSize
def strA : Nat := ("ab" ++ "cd").length
def strE : Nat := if "ab" == "ab" then 1 else 0
def strP : Nat := ("ab".push 'c').length
def strM : Nat := match "ab" with | "ab" => 5 | _ => 6
def chr : Nat := 'a'.toNat
@[noinline] def s1 (n : Nat) : String := if n = 0 then "ab" else "grüße, 世界"
@[noinline] def sApp (s t : String) : String := s ++ t
@[noinline] def sLen (s : String) : Nat := s.length
def str1 : Nat := (sApp (s1 0) (s1 1)).utf8ByteSize
def str2 : Nat := sLen (sApp (s1 0) (s1 1))
@[noinline] def sEq (s t : String) : Nat := if s = t then 1 else 0
def str3 : Nat := sEq (s1 0) (s1 1) * 10 + sEq (s1 0) "ab"
@[noinline] def sPush (s : String) (c : Char) : String := s.push c
def str4 : Nat := (sPush (s1 0) 'ß').utf8ByteSize
@[noinline] def sMatch (s : String) : Nat := match s with | "ab" => 5 | "cd" => 6 | _ => 7
def str5 : Nat := sMatch (s1 0) + sMatch (s1 1)
@[noinline] def sCount (s : String) : Nat := s.foldl (fun n c => n + c.toNat) 0
def str6 : Nat := sCount (s1 0)
def str7 : Nat := (toString (s1 0).length).length
def str8 : Nat := ((s1 0).toList.map Char.toNat).foldl (· + ·) 0
def str9 : Nat := if s1 0 < s1 1 then 1 else 2
def str10 : Nat := (String.ofList ['x', 'y']).utf8ByteSize
def str11 : Nat := ((s1 1).splitOn ",").length
structure R where
  s : String
  k : Nat
def str13 : Nat := let a : Array R := #[⟨s1 0, 3⟩, ⟨s1 1, 4⟩]; (a.map (·.s.utf8ByteSize)).foldl (· + ·) 0

end PrimGram
