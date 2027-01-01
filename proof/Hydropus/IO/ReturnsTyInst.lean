import Hydropus.IO.ReturnsTyModel

/-!
# λpure programs that are written down

The functions `sumL` and `down` of lists, whose modules are in `ReturnsTySrc.lean`, and the tools to evaluate a literal λpure program: `Call`, `run`, and
**`ty_of_call`**, the end theorem from the calls of the function in `main`. `ReturnsTyMap.lean` uses them for `mapC`. There the premise `hs` says what the λpure program is after the passes, and **the proof does not use the front**.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof
open PureVeir PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open LcnfProof.PassB (ctorInfo mainName)

namespace Hydropus.IO.Data

/-! ## The sources -/

def sumL : List Nat → Nat
  | .nil => 0
  | .cons a l => a + sumL l
def down : Nat → List Nat
  | 0 => .nil
  | n + 1 => n :: down n

/-! ## The pieces of a λpure program -/

/-- The names of the types in a program of the kernel front. -/
abbrev ids : Name → InductiveId := dataId

/-- The variable `i` of a declaration, and the pieces of a program. The variables of each declaration start at `0`; the name for the reader is `_hi (o + i)`,
which is counted through the whole program. -/
def V (i : ℕ) : FVarId := ⟨.num `_u i⟩
def A (i : ℕ) : Arg .impure := .fvar (V i)
def L (o i : ℕ) (v : LetValue .impure) (k : Code .impure) (t : Lean.Expr := ImpureType.tobject) : Code .impure := .let ⟨V i, .num `_hi (o + i), t, v⟩ k
def D (o : ℕ) (f : Name) (ps : Array ℕ) (b : Code .impure) : Decl .impure :=
  { name := f, levelParams := .nil, type := ImpureType.tobject, params := ps.map fun i => ⟨V i, .num `_hi (o + i), ImpureType.tobject, false⟩, value := .code b,
    inlineAttr? := none }
def lam (n : ℕ) : Name := .num `passB.lam n
/-- `main` is the closure of `f`. -/
def mainD (o : ℕ) (f : Name) : Decl .impure := D o mainName #[] (L o 0 (.pap f #[]) (.return (V 0)))
/-- A case distinction on a list, and on a truth value. -/
def onList (x : ℕ) (n c : Code .impure) : Code .impure :=
  .cases ⟨`passB, ImpureType.tobject, V x, #[.ctorAlt (ctorInfo (ids ``List) 0 0) n, .ctorAlt (ctorInfo (ids ``List) 1 2) c]⟩
def onBool (x : ℕ) (f t : Code .impure) : Code .impure :=
  .cases ⟨``UInt8, ImpureType.tobject, V x, #[.ctorAlt (ctorInfo (ids ``Bool) 0 0) f, .ctorAlt (ctorInfo (ids ``Bool) 1 0) t]⟩

/-- The sum of a list. -/
def sumD (o : ℕ) (f : Name) : Decl .impure := D o f #[0] <| onList 0 (L o 1 (.lit (.nat 0)) (.return (V 1))) <|
  L o 2 (.oproj 0 (V 0)) <| L o 3 (.oproj 1 (V 0)) <| L o 4 (.fap f #[A 3]) <| L o 5 (.fap ``Nat.add #[A 2, A 4]) <| .return (V 5)

/-! ## Evaluation with enough fuel -/

/-- The call has the value `w`, at each fuel from some fuel on. -/
def Call (ds : List (Decl .impure)) (f : Name) (vs : List IVal) (w : IVal) : Prop := ∃ k b, ∀ n, k ≤ n → callDeclS (progC ds) n f vs = .ok (w, b)

theorem Call.of {ds : List (Decl .impure)} {f : Name} {vs : List IVal} {w : IVal} (k : ℕ) (h : ∃ b, callDeclS (progC ds) k f vs = .ok (w, b)) :
    Call ds f vs w := h.elim fun b h => ⟨k, b, fun n hn => (evalS_mono _ k n hn).2.2.1 _ _ _ h⟩

/-- The builtin `f` computes `op` on two numbers. -/
def Prim (ds : List (Decl .impure)) (f : Name) (op : ℕ → ℕ → ℕ) : Prop :=
  ∀ n a b, callDeclS (progC ds) (n + 1) f (.cons (.num a) (.cons (.num b) .nil)) = .ok (.num (op a b), 0)

theorem Prim.of {ds : List (Decl .impure)} {f : Name} {g : List IVal → Option IVal} {op : ℕ → ℕ → ℕ} (hn : (progC ds).decl? f = none)
    (hg : (progC ds).prim? f = some (2, g)) (hv : ∀ a b, g (.cons (.num a) (.cons (.num b) .nil)) = some (.num (op a b))) : Prim ds f op :=
  fun n a b => by simp [callDeclS, hn, hg, hv]
theorem prim_add {ds : List (Decl .impure)} (hn : (progC ds).decl? ``Nat.add = none) : Prim ds ``Nat.add (· + ·) := .of hn rfl fun _ _ => rfl
theorem prim_sub {ds : List (Decl .impure)} (hn : (progC ds).decl? ``Nat.sub = none) : Prim ds ``Nat.sub (· - ·) := .of hn rfl fun _ _ => rfl
theorem prim_beq {ds : List (Decl .impure)} (hn : (progC ds).decl? ``Nat.beq = none) : Prim ds ``Nat.beq (fun a b => (a == b).toNat) :=
  .of hn rfl fun a b => by
    by_cases h : a = b
    · subst h; simp [toMono?, nat2, boolV]; rfl
    · rw [show (a == b) = false by simpa using h]; simp [toMono?, nat2, boolV, h]; rfl

theorem v_beq (i j : ℕ) : (V i == V j) = decide (i = j) := by
  rw [Bool.eq_iff_iff]; simp [V]

/-- The value of a list of numbers. -/
def vl (l : List ℕ) : IVal := (Ty.list .nat).rep (valA ids) l
theorem vl_nil : vl .nil = .ctor (ctorInfo (ids ``List) 0 0) .nil .nil := rfl
theorem vl_cons (a : ℕ) (l : List ℕ) : vl (a :: l) = .ctor (ctorInfo (ids ``List) 1 2) (.cons (.num a) (.cons (vl l) .nil)) .nil := rfl

/-- Evaluation of a program by `simp`. -/
macro "run" "[" ts:Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [evalCodeS, evalLetS, argVals, argVal, bindParams,
  declParams, IEnv.find?, IProg.arity?, litVal, bind, Res.bind, Res.ofOption, pure, D, L, A, onList, onBool, v_beq, tagOf, altOf, altSz, altCr, ctorInfo,
  Cases.discr, Cases.alts, Alt.getCode, isTag, RcRlink.isDflt, List.find?, $ts,*])

/-- **The end theorem from the calls of `f`**, for a program whose `main` is the closure of `f`. -/
theorem ty_of_call {Ds : List (Decl .impure)} (n : ℕ) (f : Name) {d : Decl .impure} (hm : (progC Ds).decl? mainName = some (mainD n f))
    (hd : (progC Ds).decl? f = some d) (hp : d.params.size = 1) {a b : Ty} {g : a.El → b.El}
    (h : ∀ x, Call Ds f (.cons (a.rep (valA ids) x) .nil) (b.rep (valA ids) (g x))) {c : Config} {ds : Array (Decl .impure)} {o : Output}
    (ho : emit c ds = .ok o) (hb : o.whole = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) (hs : srcOf (c.route.dsBig ds) = Ds) :
    o.ComputesTy c ids a b (fun _ => True) g := computes_of_cost ho hb hc fun x _ => by
  obtain ⟨k, b, h⟩ := h x
  have h1 : callDeclS (progC Ds) 3 mainName .nil = .ok (.pap f .nil, 1) := by
    simp [callDeclS, hm, mainD, D, L, evalCodeS, evalLetS, argVals, bindParams, declParams, IEnv.find?, IProg.arity?, hd, hp, bind, Res.bind, pure]
  exact ⟨_, shape_val ids _ _, hs ▸ ⟨_, _, 3, _, _, k + 2, _, h1,
    by simp [applyValS, IProg.arity?, hd, hp, h (k + 1) (by omega), bind, Res.bind]; rfl, rfl, rfl⟩⟩

theorem sum_call {ds : List (Decl .impure)} {o : ℕ} {f : Name} (hd : (progC ds).decl? f = some (sumD o f)) (ha : (progC ds).decl? ``Nat.add = none) :
    ∀ l : List ℕ, Call ds f (.cons (vl l) .nil) (.num (sumL l))
  | .nil => by
    refine .of 5 ?_
    run [callDeclS, hd, sumD, sumL, vl_nil]
  | a :: l => by
    obtain ⟨k, b, ih⟩ := sum_call hd ha l
    have ih := ih (k + 3) (by omega)
    refine .of (k + 9) ?_
    rw [callDeclS]
    run [hd, prim_add ha _ _ _, sumD, sumL, vl_cons, ih]

end Hydropus.IO.Data
