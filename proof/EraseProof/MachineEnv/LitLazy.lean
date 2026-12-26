import EraseProof.Spec

/-!
# The unary numeral, built on demand

Metalean's term of the literal `k` is `natLitM η k`, a chain of `k` constructors. In compiled code `natLitM` builds the whole
chain: `1000000` overflows the stack of the interpreter, and `10^9` does not fit into memory, also where no check looks at the
numeral. The recursive field of a constructor is a function, so the chain can be built one constructor at a time, when a check
asks for it. `natLitZ` is that numeral, `natLitZ_eq` says that it is `natLitM`, and with `@[csimp]` the compiler uses it in the
modules that import this one. The theorem is proved, so nothing is trusted, and no statement changes.

Counterpart: none.
-/

open Metalean

namespace EraseProof

/-- `natLitM` with the recursive field as a closure. -/
def natLitZ {ζ : Sigs} {ℓ n : Nat} (ηNat : Head ζ (.inductive natSig)) : Nat → Metalean.Expr ζ ℓ n
  | 0 => natLitM ηNat 0
  | k + 1 => .ctor ηNat 0 1 ![] ![] ![] fun _ => natLitZ ηNat k

theorem natLitZ_eq {ζ : Sigs} {ℓ n : Nat} (ηNat : Head ζ (.inductive natSig)) :
    ∀ k, (natLitZ ηNat k : Metalean.Expr ζ ℓ n) = natLitM ηNat k
  | 0 => rfl
  | k + 1 => by
    simp only [natLitZ, natLitM, natLitZ_eq ηNat k]
    congr 1
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

@[csimp] theorem natLitM_csimp : @natLitM = @natLitZ := by
  funext ζ ℓ n η k
  exact (natLitZ_eq η k).symm

end EraseProof
