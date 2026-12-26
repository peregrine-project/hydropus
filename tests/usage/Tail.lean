-- Recursion and the stack (`TailTest.lean`): each program makes 10 000 000 calls.

/-- A call of itself in last position. -/
def sumTo : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => sumTo n (a + 1)

def selfTail : Nat := sumTo 10000000 0

/-- The control: the call is not in last position. -/
def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

def notTail : Nat := count 10000000

mutual
def ping : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => pong n (a + 1)
def pong : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => ping n (a + 1)
end

/-- Calls of another function in last position. -/
def otherTail : Nat := ping 10000000 0
