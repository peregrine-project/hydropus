import Middle.Inline.Arr.RunsK
import Middle.Inline.Arr.RunsProgs

/-! Programs with arrays and byte arrays in the front `.kernel`. -/

primk_ok PrimProgs.sumT PrimProgs.pushB PrimProgs.setB PrimProgs.appB PrimProgs.extB PrimProgs.eqB

/-! Classes: `^` at two types, classes of the user, and an instance that is an argument at run time. -/

namespace PrimClass

@[noinline] def powN (n : Nat) (a : Array Nat) : Nat := 2 ^ n + a[0]!
@[noinline] def powI (z : Int) (n : Nat) : Int := z ^ n
def pows : Nat := powN 5 #[7] + (powI (-3) 3).natAbs + (powI (-3) 2).toNat

class Size (α : Type) where
  size : α → Nat → Nat
  one : Nat
instance : Size Nat := ⟨fun a b => a + b, 1⟩
instance {α : Type} [Size α] : Size (Array α) := ⟨fun a b => a.foldl (fun s x => s + Size.size x b) (Size.one α), 2⟩
instance {α β : Type} [Size α] [Size β] : Size (α × β) := ⟨fun p n => Size.size p.1 (Size.size p.2 n), Size.one α + Size.one β⟩
@[noinline] def f (a : Array (Array Nat × Nat)) : Nat := Size.size a 5
def cls : Nat := f #[(#[1, 2], 3), (#[], 4)]
@[noinline] def g {α : Type} [Size α] (n : Nat) (x : α) : Nat := match n with | 0 => Size.one α | n + 1 => Size.size x n + g n x
def dyn : Nat := g 3 #[1, 2] + g 2 (5 : Nat)

end PrimClass

prim_ok PrimClass.pows PrimClass.cls PrimClass.dyn
primk_ok PrimClass.pows PrimClass.cls PrimClass.dyn
