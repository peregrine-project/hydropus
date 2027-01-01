import Middle.E2E.RealRelGen

/-!
# An evaluator with stuck values, for the test of `#real_fun`

The evaluator of terms with recursors of `Nat` and `List`, without the read-back. `evalM` is a program that calls it, for the declarations.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option linter.dupNamespace false

namespace KleeneReal.RelTest

inductive Ty | nat | bool | list (A : Ty) | arr (A B : Ty)
inductive Op | add | mul | sub | mod
/-- `r - b` if `b ≤ r`, else `r`. -/
def subIf (r b : Nat) : Nat := match Nat.ble b r with
  | true => Nat.sub r b
  | false => r
/-- The remainder by doubling the divisor, at most `k` times. `Nat.mod` would bring Lean's proofs about `≤` into the program, 100 declarations, and the
check of its environment by the kernel would take more than twice as long. -/
def modF : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | k + 1, a, b => match Nat.ble b a with
    | true => subIf (modF k a (Nat.add b b)) b
    | false => a
def modN (a b : Nat) : Nat := match b with
  | 0 => a
  | b + 1 => modF a a (b + 1)

theorem modF_eq : ∀ (k a b : Nat), 0 < b → a < 2 ^ k * b → modF k a b = a % b
  | 0, a, b, _, h => by rw [modF, Nat.mod_eq_of_lt (by simpa using h)]
  | k + 1, a, b, hb, h => by
    rw [modF]
    cases hc : Nat.ble b a with
    | false => exact (Nat.mod_eq_of_lt (Nat.lt_of_not_le fun h' => by rw [Nat.ble_eq_true_of_le h'] at hc; cases hc)).symm
    | true =>
      have e : Nat.add b b = 2 * b := (Nat.two_mul b).symm
      have ih := modF_eq k a (2 * b) (by omega) (by rw [Nat.pow_succ, Nat.mul_assoc] at h; exact h)
      have hr : a % (2 * b) < 2 * b := Nat.mod_lt _ (by omega)
      have hm : a % b = a % (2 * b) % b := (Nat.mod_mod_of_dvd a (Nat.dvd_mul_left b 2)).symm
      simp only [e, ih, subIf, hm]
      generalize a % (2 * b) = r at hr
      cases hd : Nat.ble b r with
      | false => exact (Nat.mod_eq_of_lt (Nat.lt_of_not_le fun h' => by rw [Nat.ble_eq_true_of_le h'] at hd; cases hd)).symm
      | true =>
        have := Nat.le_of_ble_eq_true hd
        show r - b = r % b
        rw [Nat.mod_eq_sub_mod this, Nat.mod_eq_of_lt (by omega)]

theorem modN_eq (a b : Nat) : modN a b = Nat.mod a b := by
  cases b with
  | zero => exact (Nat.mod_zero a).symm
  | succ b => exact modF_eq a a (b + 1) (Nat.succ_pos b) (Nat.lt_of_lt_of_le a.lt_two_pow_self (Nat.le_mul_of_pos_right _ (Nat.succ_pos b)))

def Op.f : Op → Nat → Nat → Nat
  | .add => Nat.add
  | .mul => Nat.mul
  | .sub => Nat.sub
  | .mod => modN
inductive BOp | ble | beq
def BOp.f : BOp → Nat → Nat → Bool
  | .ble => Nat.ble
  | .beq => Nat.beq

inductive UTm
  | var (x : Nat) | lam (b : UTm) | app (A : Ty) (f a : UTm) | lit (n : Nat) | succ (n : UTm) | op (o : Op) (a b : UTm) | cmp (o : BOp) (a b : UTm)
  | natRec (z s n : UTm) | bool (b : Bool) | cond (c a b : UTm) | nil | cons (h t : UTm) | listRec (B : Ty) (z s l : UTm)

mutual
inductive UVal
  | ne (n : UNe) | lit (n : Nat) | off (k : Nat) (n : UNe) | bool (b : Bool) | nil | cons (h t : UVal) | clo (b : UTm) (E : UEnv)
inductive UNe
  | var (x : Nat) | app (A : Ty) (f : UNe) (a : UVal) | op (o : Op) (a b : UVal) | cmp (o : BOp) (a b : UVal)
  | natRec (z s : UTm) (E : UEnv) (n : UNe) | cond (a b : UTm) (E : UEnv) (c : UNe) | listRec (B : Ty) (z s : UTm) (E : UEnv) (l : UNe)
inductive UEnv
  | nil | cons (v : UVal) (E : UEnv)
end

def UEnv.get : Nat → UEnv → Option UVal
  | 0, .cons v _ => some v
  | x + 1, .cons _ E => UEnv.get x E
  | _, .nil => none

def UVal.succ : UVal → Option UVal
  | .lit n => some (.lit (n + 1))
  | .off k n => some (.off (k + 1) n)
  | .ne n => some (.off 0 n)
  | _ => none

def UVal.op (o : Op) : UVal → UVal → UVal
  | .lit m, .lit n => .lit (o.f m n)
  | a, b => .ne (.op o a b)

def UVal.cmp (o : BOp) : UVal → UVal → UVal
  | .lit m, .lit n => .bool (o.f m n)
  | a, b => .ne (.cmp o a b)

inductive UJob
  | ev (t : UTm) (E : UEnv) | app (A : Ty) (f a : UVal) | natR (E : UEnv) (z s : UTm) (n : UVal) | listR (B : Ty) (E : UEnv) (z s : UTm) (l : UVal)

/-- One step of the evaluator, with `g` for the recursive calls. It is a function by itself, so that the unfolding equation of `urun` is short: the class test
compares both sides of that equation, and with this body in it the comparison takes minutes. -/
def urunB (g : UJob → Option UVal) : UJob → Option UVal
  | .ev t E => match t with
    | .var x => E.get x
    | .lam b => some (.clo b E)
    | .app A f a => (g (.ev f E)).bind fun f => (g (.ev a E)).bind fun a => g (.app A f a)
    | .lit n => some (.lit n)
    | .succ n => (g (.ev n E)).bind fun n => n.succ
    | .op o a b => (g (.ev a E)).bind fun a => (g (.ev b E)).bind fun b => some (.op o a b)
    | .cmp o a b => (g (.ev a E)).bind fun a => (g (.ev b E)).bind fun b => some (.cmp o a b)
    | .natRec z s n => (g (.ev n E)).bind fun n => g (.natR E z s n)
    | .bool b => some (.bool b)
    | .cond c a b => (g (.ev c E)).bind fun c => match c with
      | .bool d => match d with
        | true => g (.ev a E)
        | false => g (.ev b E)
      | .ne c => some (.ne (.cond a b E c))
      | _ => none
    | .nil => some .nil
    | .cons h t => (g (.ev h E)).bind fun h => (g (.ev t E)).bind fun t => some (.cons h t)
    | .listRec B z s l => (g (.ev l E)).bind fun l => g (.listR B E z s l)
  | .app A f a => match f with
    | .clo b E => g (.ev b (.cons a E))
    | .ne f => some (.ne (.app A f a))
    | _ => none
  | .natR E z s n => match n with
    | .lit n => match n with
      | 0 => g (.ev z E)
      | n + 1 => (g (.natR E z s (.lit n))).bind fun r => g (.ev s (.cons r (.cons (.lit n) E)))
    | .off j n => match j with
      | 0 => (g (.natR E z s (.ne n))).bind fun r => g (.ev s (.cons r (.cons (.ne n) E)))
      | j + 1 => (g (.natR E z s (.off j n))).bind fun r => g (.ev s (.cons r (.cons (.off j n) E)))
    | .ne n => some (.ne (.natRec z s E n))
    | _ => none
  | .listR B E z s l => match l with
    | .nil => g (.ev z E)
    | .cons h t => (g (.listR B E z s t)).bind fun r => g (.ev s (.cons r (.cons t (.cons h E))))
    | .ne l => some (.ne (.listRec B z s E l))
    | _ => none

def urun : Nat → UJob → Option UVal
  | 0, _ => none
  | k + 1, j => urunB (fun j => urun k j) j

def litOf : Option UVal → Nat
  | some (.lit n) => n
  | _ => 0
def evalM (k : Nat) : Nat := litOf (urun k (.ev (.app .nat (.lam (.succ (.var 0))) (.lit 41)) .nil))

#real_decls U := evalM
#real_type U := Bool
#real_type U := Ty
#real_type U := Op
#real_type U := BOp
#real_type U := UTm
#real_type U := UVal UNe UEnv
#real_type U := UJob

end KleeneReal.RelTest
