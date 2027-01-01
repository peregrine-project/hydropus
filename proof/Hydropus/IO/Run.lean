import Hydropus.Correct
import Hydropus.IO.Prog

/-!
# Observations of a compiled closure, and the driver

The compiled term is a closure: a function `Nat → Nat`, or the `kit` of a tree. A driver applies it.

* `Obs`: what a driver can build: the closure, a number, and applications. `Obs.expr`: the Lean term. `SrcNum`: its number in Lean's typed
  environment, by the evaluation of the theorems of today. `PureNum`: its number in λpure. `Obs`, `PureObs` and `PureNum` are in `Middle/Inline/Pass/Obs.lean`, since every
  pass on λpure has a theorem about them.
* `Trace`: the operations and the result of a kit at a list of responses, from the numbers of observations. Source and λpure use the same definition.
* `runObs`, `drive`: **the driver**, a function of the oracle that performs calls. At VeIR's interpreter it is the run of the module, at the model it is
  the run whose failure the theorems of today allow. It calls only `main`, `pg_apply_1`, `pg_inc` and `pg_dec`, passes numbers below `2^63` as tagged
  words, and reads no memory.
* `Route.Runs`: the form of `Route.CorrectBig` for a driver.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open Pipeline Pipeline.Spec
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt)
open Middle.Inline.Big (NumLink tableB)

namespace Hydropus.IO

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

/-! ## Observations -/

/-- The Lean term of an observation of the main term `e`. -/
def Obs.expr (e : Lean.Expr) : Obs → Lean.Expr
  | .main => e
  | .num n => .lit (.natVal n)
  | .app f x => .app (f.expr e) (x.expr e)

/-- The numbers in an observation are below `2^63`. -/
def Obs.Small : Obs → Prop
  | .main => True
  | .num n => n < 2 ^ 63
  | .app f x => f.Small ∧ x.Small

/-- The program `p` with the main term `e` and its translation `t`. -/
def withTerm (p : FrontProg) (e : Lean.Expr) (t : Metalean.Expr p.ζ p.lps.length 0) : FrontProg := { p with e := e, t := t }

/-- **The observation `a` of the program `p` is typed and evaluates to the number `n`**, over the declarations of `p`. -/
def SrcNum (p : FrontProg) (a : Obs) (n : Nat) : Prop :=
  ∃ t, FrontHyp (withTerm p (a.expr p.e) t) ∧ LeanMN.Eval (withTerm p (a.expr p.e) t) n

/-- The observation `a` is by definition the number `n`, in the typed environment of `p` (`Prep.EqNum`). -/
def SrcEq (p : FrontProg) (a : Obs) (n : Nat) : Prop :=
  ∃ t, FrontHyp (withTerm p (a.expr p.e) t) ∧ Middle.Inline.Hyd.Prep.EqNum (withTerm p (a.expr p.e) t) n

/-- At the closure itself this is the evaluation of the theorems of today. -/
theorem pureNum_main {ds : Array (Decl .impure)} {n : Nat} : PureNum ds .main n ↔ PureN.Eval ds n :=
  ⟨fun h => by cases h with | main h => exact ⟨_, h⟩, fun ⟨_, h⟩ => .main h⟩

/-! ## The kit -/

/-- The tree at the start. -/
def Obs.start : Obs := .app .main (.num 0)
/-- `Tree.ask t i`. -/
def Obs.ask (t : Obs) (i : Nat) : Obs := .app (.app (.app .main (.num 1)) t) (.num i)
/-- `Tree.next t r 0`. -/
def Obs.next (t : Obs) (r : Nat) : Obs := .app (.app (.app (.app .main (.num 2)) t) (.num r)) (.num 0)

/-- The trees that a driver reaches: the one at the start, and the one after a response. -/
inductive Obs.Node : Obs → Prop
  | start : Node .start
  | next {t : Obs} (r : Nat) : Node t → Node (t.next r)

/-- **The observations whose numbers a driver uses**: `main` at a number, and `ask t 0` and `ask t 1` at a tree that it reaches. -/
inductive Obs.Asked : Obs → Prop
  | main (m : Nat) : Asked (.app .main (.num m))
  | kind {t : Obs} : Node t → Asked (t.ask 0)
  | arg {t : Obs} : Node t → Asked (t.ask 1)

/-- **The operations and the result of the tree `t` at a list of responses**, for a relation `N` that gives the numbers of observations. As in
`Tree.trace`, an operation without a response is the last one, and there is no result. -/
inductive Trace (N : Obs → Nat → Prop) : Obs → List Nat → List (Nat × Nat) → Option Nat → Prop where
  | done {t rs n} : N (t.ask 0) 0 → N (t.ask 1) n → Trace N t rs List.nil (some n)
  | wait {t c a} : N (t.ask 0) (c + 1) → N (t.ask 1) a → Trace N t List.nil (List.cons (c, a) List.nil) none
  | step {t c a r rs ops res} : N (t.ask 0) (c + 1) → N (t.ask 1) a → Trace N (t.next r) rs ops res →
      Trace N t (r :: rs) ((c, a) :: ops) res

/-- **A trace uses the numbers of the observations `Obs.Asked` only.** So a statement about these is enough for `tree_correct`. -/
theorem Trace.mono {N N' : Obs → Nat → Prop} (h : ∀ a n, a.Asked → N a n → N' a n) {t : Obs} {rs : List Nat} {ops : List (Nat × Nat)}
    {res : Option Nat} (H : Trace N t rs ops res) (ht : t.Node) : Trace N' t rs ops res := by
  induction H with
  | done h0 h1 => exact .done (h _ _ (.kind ht) h0) (h _ _ (.arg ht) h1)
  | wait h0 h1 => exact .wait (h _ _ (.kind ht) h0) (h _ _ (.arg ht) h1)
  | step h0 h1 _ ih => exact .step (h _ _ (.kind ht) h0) (h _ _ (.arg ht) h1) (ih (.next _ ht))

/-- **There is one list of operations and one result**, if an observation has at most one number. -/
theorem Trace.unique {N : Obs → Nat → Prop} (h : ∀ a n m, N a n → N a m → n = m) {t : Obs} {rs : List Nat} {ops ops' : List (Nat × Nat)}
    {res res' : Option Nat} (H : Trace N t rs ops res) (H' : Trace N t rs ops' res') : ops = ops' ∧ res = res' := by
  induction H generalizing ops' res' with
  | done h0 h1 =>
    cases H' with
    | done h0' h1' => exact ⟨rfl, congrArg some (h _ _ _ h1 h1')⟩
    | wait h0' _ => cases h _ _ _ h0 h0'
    | step h0' _ _ => cases h _ _ _ h0 h0'
  | wait h0 h1 =>
    cases H' with
    | done h0' _ => cases h _ _ _ h0 h0'
    | wait h0' h1' => cases h _ _ _ h0 h0'; cases h _ _ _ h1 h1'; exact ⟨rfl, rfl⟩
  | step h0 h1 _ ih =>
    cases H' with
    | done h0' _ => cases h _ _ _ h0 h0'
    | step h0' h1' h2' =>
      cases h _ _ _ h0 h0'
      cases h _ _ _ h1 h1'
      obtain ⟨rfl, rfl⟩ := ih h2'
      exact ⟨rfl, rfl⟩

/-- **The first `k` responses give the first operations.** So a statement about every list of responses also says what is asked before a later
response is there, before a number that is too large, and before an operation that fails. -/
theorem Trace.take {N : Obs → Nat → Prop} {t : Obs} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} (H : Trace N t rs ops res) :
    ∀ k, ∃ ops' res', Trace N t (rs.take k) ops' res' ∧ ops' <+: ops := by
  induction H with
  | done h0 h1 => exact fun k => ⟨_, _, .done h0 h1, List.prefix_refl _⟩
  | wait h0 h1 => exact fun k => ⟨_, _, by rw [List.take_nil]; exact .wait h0 h1, List.prefix_refl _⟩
  | step h0 h1 _ ih =>
    intro k
    cases k with
    | zero => exact ⟨_, _, .wait h0 h1, _, rfl⟩
    | succ k =>
      obtain ⟨ops', res', h, hp⟩ := ih k
      exact ⟨_, _, .step h0 h1 h, (List.prefix_cons_inj _).2 hp⟩

/-- The numbers that pass between the program and the driver are below `2^63`: tagged words. **This is a premise on the run**, not only on the
responses: a program can compute a larger number and ask for an operation at it. The driver then ends in an error. -/
def SmallTrace(rs : List Nat) (ops : List (Nat × Nat)) (res : Option Nat) : Prop :=
  (∀ r ∈ rs, r < 2 ^ 63) ∧ (∀ o ∈ ops, o.1 + 1 < 2 ^ 63 ∧ o.2 < 2 ^ 63) ∧ ∀ n ∈ res, n < 2 ^ 63

/-! ## The driver -/

/-- The tagged word of a number below `2^63`. -/
def box (n : Nat) : RuntimeValue := .addr (.val ⟨UInt64.ofNat (2 * n + 1)⟩)

/-- The number of a tagged word. -/
def unbox : RuntimeValue → Option Nat
  | .addr (.val p) => if p.address.toNat % 2 = 1 then some (p.address.toNat / 2) else none
  | _ => none

/-- One call with one result. Another number of results is an error of the driver, `.ub`, which no conclusion below allows. -/
def call1 (call : CallOracle) (f : ByteArray) (args : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × RuntimeValue) := do
  let (m, rs) ← call f args m
  match rs.toList with
  | .cons v .nil => .ok (m, v)
  | _ => .ub none

/-- The closure `c` at `x`. **The call takes one reference to `c` and one to `x`, and gives one to the result.** -/
def apply (call : CallOracle) (c x : RuntimeValue) (m : MemoryState) : Interp (MemoryState × RuntimeValue) :=
  call1 call (sym "pg_apply_1") #[c, x] m

/-- One more reference to `v`, which the driver keeps over a call. -/
def retain (call : CallOracle) (v : RuntimeValue) (m : MemoryState) : Interp MemoryState := do
  let (m, _) ← call (sym "pg_inc") #[v] m
  .ok m

/-- The driver gives a reference back. -/
def release (call : CallOracle) (v : RuntimeValue) (m : MemoryState) : Interp MemoryState := do
  let (m, _) ← call (sym "pg_dec") #[v] m
  .ok m

/-- **The driver for one observation**: it builds the closure anew at each use, so it needs no change of a count. It refuses a number of `2^63` or
more, which `box` would cut off. -/
def runObs (call : CallOracle) : Obs → MemoryState → Interp (MemoryState × RuntimeValue)
  | .main, m => call1 call E2E.rootSym #[] m
  | .num n, m => if n < 2 ^ 63 then .ok (m, box n) else .ub none
  | .app f x, m => do
    let (m, c) ← runObs call f m
    let (m, v) ← runObs call x m
    apply call c v m

/-- The number `Tree.ask t i`, where `ask` and `t` keep their references. -/
def askNode (call : CallOracle) (ask t : RuntimeValue) (i : Nat) (m : MemoryState) : Interp (MemoryState × Nat) := do
  let m ← retain call ask m
  let m ← retain call t m
  let (m, g) ← apply call ask t m
  let (m, v) ← apply call g (box i) m
  match unbox v with
  | some n => .ok (m, n)
  | none => .ub none

/-- The loop of the driver at the tree `t`, whose reference it takes. The list `rs` stands for the world: the response to an operation is its next
number. At the end, and when there is no response, the tree is released. The closure `k` of `main` gives `next` at a response and not before: nothing
is assumed of `k` at 2 when no response is used. A response of `2^63` or more is refused. -/
def driveFrom (call : CallOracle) (k ask : RuntimeValue) :
    List Nat → RuntimeValue → MemoryState → Interp (MemoryState × List (Nat × Nat) × Option Nat)
  | rs, t, m => do
    let (m, kind) ← askNode call ask t 0 m
    let (m, a) ← askNode call ask t 1 m
    match kind with
    | 0 => do
      let m ← release call t m
      .ok (m, List.nil, some a)
    | c + 1 => match rs with
      | .nil => do
        let m ← release call t m
        .ok (m, List.cons (c, a) List.nil, none)
      | r :: rs => if 2 ^ 63 ≤ r then .ub none else do
          let m ← retain call k m
          let (m, next) ← apply call k (box 2) m
          let (m, g) ← apply call next t m
          let (m, g) ← apply call g (box r) m
          let (m, t) ← apply call g (box 0) m
          let (m, ops, res) ← driveFrom call k ask rs t m
          .ok (m, (c, a) :: ops, res)

/-- **The driver for a kit**: from the closure of `main` it gets the tree and `ask`, runs the loop, and releases `ask` and the closure. -/
def drive (call : CallOracle) (rs : List Nat) (m : MemoryState) : Interp (MemoryState × List (Nat × Nat) × Option Nat) := do
  let (m, k) ← call1 call E2E.rootSym #[] m
  let m ← retain call k m
  let m ← retain call k m
  let (m, t) ← apply call k (box 0) m
  let (m, ask) ← apply call k (box 1) m
  let (m, out) ← driveFrom call k ask rs t m
  let m ← release call ask m
  let m ← release call k m
  .ok (m, out)

/-! ## The conclusion for a driver -/

/-- The model of the module whose failure `Route.CorrectBig` allows, at the bounds `F`, `fi`, `fuel` and `lv`. -/
noncomputable def model (r : Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) (q : VBuilt) (L : NumLink) (F fi fuel lv : Nat) : CallOracle :=
  RcNumR.knotP (Middle.Inline.Big.numRtA (q.M L.rt) E2E.Tm F) E2E.Tm fi (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv

/-- **The driver `d` gives a result with `Q` on the built module `q`**, for every linked side and every start memory (`FromStart`: VeIR's own with any heap limit, or any memory with the
three invariants), or the same driver fails on the model at every bound. `Q` gets the memory before the run. -/
def Runs {β : Type} (r : Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) (q : VBuilt)
    (d : CallOracle → MemoryState → Interp β) (Q : MemoryState → β → Prop) : Prop :=
  ∀ (L : NumLink) (μ : MemoryState), Middle.Inline.FromStart (q.M L.rt) μ →
    (∃ res, d (interpretSym (q.M L.rt)) μ = .ok res ∧ Q μ res) ∨
    ∀ F fi fuel lv, ∃ op, d (model r ds C q L F fi fuel lv) μ = .fail op

/-- The conclusion from VeIR's own start memory, for every heap limit: the form before other starts were covered. -/
theorem Runs.own {β : Type} {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt}
    {d : CallOracle → MemoryState → Interp β} {Q : MemoryState → β → Prop} (h : Runs r ds C q d Q) (l : Nat) (L : NumLink) :
    (∃ res, d (interpretSym (q.M L.rt)) (q.m₀ L.rt l) = .ok res ∧ Q (q.m₀ L.rt l) res) ∨
    ∀ F fi fuel lv, ∃ op, d (model r ds C q L F fi fuel lv) (q.m₀ L.rt l) = .fail op := h L _ (.own _ l)

/-- No object that the run allocated is live. -/
def AllFreed (m₀ m : MemoryState) : Prop :=
  ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → m₀.objects.size ≤ i → o.frame = none → o.live = false

/-- What else a run leaves as it was: no memory of a stack frame is left, and the depth of the frames is that of the start. -/
def Kept (m₀ m : MemoryState) : Prop := NLA m ∧ m.depth = m₀.depth

/-- The result of a driver is the number `n`, and only the objects of this number are left. **For `n` of `2^63` or more the result is a pointer to a number
object**, which is live: a driver has to read its digits and to release it, and no statement here covers these two steps. -/
def NumFreed (n : Nat) (m₀ : MemoryState) (res : MemoryState × RuntimeValue) : Prop :=
  RcMain.Free.RunFreed m₀.objects.size n (res.1, #[res.2]) ∧ Kept m₀ res.1

/-- The result of the driver of a kit: the operations `ops` and the result `res`, and no object of the program is live. -/
def KitFreed (ops : List (Nat × Nat)) (res : Option Nat) (m₀ : MemoryState) (out : MemoryState × List (Nat × Nat) × Option Nat) : Prop :=
  out.2 = (ops, res) ∧ AllFreed m₀ out.1 ∧ Kept m₀ out.1

/-- **What the theorem says about a text `o` for a driver.** Only for a module with its own number functions (`o.big`). -/
def _root_.Hydropus.Output.Runs {β : Type} (c : Config) (o : Output) (d : CallOracle → MemoryState → Interp β) (Q : MemoryState → β → Prop) : Prop :=
  ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ IO.Runs c.route o.pure C q d Q

theorem call1_bind {call : CallOracle} {f : ByteArray} {args : Array RuntimeValue} {m m' : MemoryState} {v : RuntimeValue} :
    call1 call f args m = .ok (m', v) ↔ call f args m = .ok (m', #[v]) := by
  unfold call1
  match call f args m with
  | .ok (m1, ⟨rs⟩) =>
    simp only [bind]
    match rs with
    | .nil => simp
    | .cons _ .nil => simp
    | .cons _ (.cons _ _) => simp
  | .ub _ => simp [bind]
  | .fail _ => simp [bind]

/-- **The theorem of today is the case of the observation `main`**: `Runs` says the same as `Route.CorrectBig` there. -/
theorem runs_main {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {n : Nat} (h : r.CorrectBig ds C q n) :
    Runs r ds C q (fun call => runObs call .main) (NumFreed n) := by
  intro L μ hμ
  rcases h L μ hμ with ⟨⟨m, a⟩, h1, h2, h3⟩ | h
  · refine .inl ?_
    obtain ⟨p, hp, ha, h4⟩ := id h2
    cases ha
    exact ⟨_, call1_bind.2 h1, h2, h3⟩
  · refine .inr fun F fi fuel lv => ?_
    obtain ⟨op, h⟩ := h F fi fuel lv
    refine ⟨op, ?_⟩
    simp only [runObs, call1, model, h, bind]

/-- The other direction, for the first case: a run of the driver that returns is a run of `main` that returns, with all that `Route.CorrectBig` says. -/
theorem main_of_runObs {E : CallOracle} {m₀ : MemoryState} {n : Nat} {res : MemoryState × RuntimeValue} (h : runObs E .main m₀ = .ok res)
    (hn : NumFreed n m₀ res) : ∃ r, E E2E.rootSym #[] m₀ = .ok r ∧ RcMain.Free.RunFreed m₀.objects.size n r ∧ NLA r.1 ∧ r.1.depth = m₀.depth :=
  ⟨_, call1_bind.1 h, hn⟩

end Hydropus.IO
