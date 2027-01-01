import Hydropus.IO.Open
import Hydropus.Entry.Val

/-!
# The theorem for programs with arguments and results of first-order types

`programOf f` (`Codec.lean`) is `kit (entry g)`, or `kit (value v)` for a closed value, where `g` takes the trees of the arguments to the tree of the value of `f`. The
driver passes the words of the arguments and gets those of the result.

* `Call`: the arguments of one use of the compiled program. `none`: a closed value.
* `responses`, `operations`: what passes between the driver and the program, for a call with the result `r`. `none`: the arguments are refused.
* `Computes N a r`: by the numbers that `N` gives to observations the program does this. With `SrcNum p'` it speaks of the source in the typed environment.
* **`entry_correct`**: then the module does the same, and leaves no object. `call_trace`: what the term `entry g` does in Lean.
* `obs_correct`: the statement for any observation, from which `input_correct` follows, and `closed_correct`, the case of `compile_correct` for a module with its own number
  functions.
-/

open Lean Lean.Compiler.LCNF
open Hydropus.IO

namespace Hydropus.Entry

/-- The trees of the arguments, or `none` for a program without arguments. -/
abbrev Call := Option (List Val)

/-- What the driver passes: the number of words, the words, and 0 for each word of the result. -/
def responses : Call → Option Val → List Nat
  | none, r => acks r
  | some vs, r => (wordsOf vs).length :: wordsOf vs ++ acks r

/-- What the program asks for: the number of words, the words, and to write each word of the result. -/
def operations : Call → Option Val → List (Nat × Nat)
  | none, r => (result r).1
  | some vs, r => (opCount, 0) :: reads (wordsOf vs).length ++ (result r).1

/-- **The program at the arguments `a` ends with the result `r`**, by the numbers of the observations. -/
def Computes (N : Obs → Nat → Prop) (a : Call) (r : Option Val) : Prop := Trace N .start (responses a r) (operations a r) (result r).2

/-- **In Lean the program `entry g` does this with `r = g vs.reverse`.** -/
theorem call_trace (g : List Val → Option Val) (vs : List Val) :
    (entry g).trace (responses (some vs) (g vs.reverse)) = (operations (some vs) (g vs.reverse), (result (g vs.reverse)).2) := entry_trace g vs

/-- **In Lean, at related arguments the program ends with the related result.** `h` is the law of a program `f`, which `lawOf` (`Law.lean`) proves for all arguments
`a₁ … aₙ`: `vs` are their trees, and `v` is the tree of `f a₁ … aₙ`. -/
theorem law_trace {g : List Val → Option Val} {vs : List Val} {v : Val} (h : g vs.reverse = some v) :
    (entry g).trace (responses (some vs) (some v)) = (operations (some vs) (some v), some 0) := by
  have := call_trace g vs
  rwa [h] at this

/-- The numbers of constructors are below `2^60` and the arguments have fewer than `2^62` words. Nothing is asked of the numbers in the values. -/
def SmallCall (a : Call) (r : Option Val) : Prop :=
  (∀ vs ∈ a, (∀ v ∈ vs, v.Small) ∧ (wordsOf vs).length < 2 ^ 62) ∧ ∀ v ∈ r, v.Small

theorem wordsOf_small : ∀ vs : List Val, (∀ v ∈ vs, v.Small) → ∀ w ∈ wordsOf vs, w < 2 ^ 62
  | [], _ => by simp [wordsOf]
  | v :: vs, h => onto_small v _ (h v List.mem_cons_self) (wordsOf_small vs fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem small_trace {a : Call} {r : Option Val} (h : SmallCall a r) : SmallTrace (responses a r) (operations a r) (result r).2 := by
  obtain ⟨h1, h2⟩ := h
  have hr : ∀ o ∈ (result r).1, o.1 + 1 < 2 ^ 63 ∧ o.2 < 2 ^ 63 := by
    cases r with
    | none => simp [result]
    | some v =>
      intro o ho
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ho
      have := onto_small v _ (h2 v rfl) (by simp) w hw
      exact ⟨by simp [opWrite], by dsimp only; omega⟩
  have hk : ∀ w ∈ acks r, w < 2 ^ 63 := by cases r <;> simp [acks]
  have he : ∀ n ∈ (result r).2, n < 2 ^ 63 := by cases r <;> simp [result]
  cases a with
  | none => exact ⟨hk, hr, he⟩
  | some vs =>
    obtain ⟨h3, h4⟩ := h1 vs rfl
    refine ⟨fun w hw => ?_, fun o ho => ?_, he⟩
    · simp only [responses, List.cons_append, List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | hw | hw
      · omega
      · have := wordsOf_small vs h3 w hw; omega
      · exact hk w hw
    · simp only [operations, List.cons_append, List.mem_cons, List.mem_append, reads, List.mem_map, List.mem_reverse, List.mem_range] at ho
      rcases ho with rfl | ⟨i, hi, rfl⟩ | ho
      · simp [opCount]
      · exact ⟨by simp [opRead], by dsimp only; omega⟩
      · exact hr o ho

/-- **A program with arguments and a result of first-order types.** The main term of the user's source is the `kit` of a tree (`ht`, computed): that of `entry g`
or `value v` for the term of `programOf`. For **every** call `a` and result `r` with fewer than `2^62` words of arguments (`SmallCall`): if the **prepared** program `p'` at `a` ends with
`r`, then

* the user's program does so by definition, and with no other numbers (`OnlyNum p`);
* for each heap limit, and all linked allocators and kernels that meet their contracts (`NumLink`, assumed and not proved): the driver that passes the words of the
  arguments gets the words of `r` from the module, and leaves no object; or an operation of the model fails at every bound.

No theorem shows that a run returns: for a given program and limit the second case may be the one that holds. -/
theorem entry_correct {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} {t : Lean.Expr}
    (hcfg : u.user.cfg = Middle.FrontProg.Inst.cfgK) (ht : kitOf u.user = some t) (h : checksB fuel u = true) (hpl : plainB u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ p p', Programs fuel u p p' ∧ ∀ a r, SmallCall a r → Computes (SrcNum p') a r →
      Computes (OnlyNum p) a r ∧ o.Runs c (fun call => drive call (responses a r)) (KitFreed (operations a r) (result r).2) := by
  obtain ⟨p, p', hP, H⟩ := tree_correct hcfg ht h hpl hp ho hb
  exact ⟨p, p', hP, fun a r hs hr => H _ _ _ hr (small_trace hs)⟩

/-! ## The statement for any observation -/

/-- **Any observation of a compiled program.** The other statements are cases: `input_correct` is the observation `main m`. -/
theorem obs_correct {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : u.user.cfg = Middle.FrontProg.Inst.cfgK) (h : checksB fuel u = true) (hpl : plainB u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ p p', Programs fuel u p p' ∧ ∀ a : Obs, a.Small → ∀ n, SrcNum p' a n →
      OnlyNum p a n ∧ o.Runs c (fun call => runObs call a) (NumFreed n) := by
  obtain ⟨p, p', hP, hw, H⟩ := front_num hcfg h hpl hp
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  refine ⟨p, p', hP, fun a ha n hn => ?_⟩
  obtain ⟨h1, h2⟩ := H _ _ hn
  exact ⟨h1, C, q, hq, ht, back_num (route_direct c) hk hq hl hg ha (dsBig_wcheck hw) (passes_num h2)⟩

/-- `input_correct`, as a case of `obs_correct`. -/
example {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : u.user.cfg = Middle.FrontProg.Inst.cfgK) (h : checksB fuel u = true) (hpl : plainB u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ p p', Programs fuel u p p' ∧ ∀ m < 2 ^ 63, ∀ n, SrcNum p' (.app .main (.num m)) n →
      OnlyNum p (.app .main (.num m)) n ∧ o.Runs c (fun call => runObs call (.app .main (.num m))) (NumFreed n) := by
  obtain ⟨p, p', hP, H⟩ := obs_correct hcfg h hpl hp ho hb
  exact ⟨p, p', hP, fun m hm n hn => H (.app .main (.num m)) ⟨trivial, hm⟩ n hn⟩

/-- **A closed term of the type `Nat`, as the case `main` of `obs_correct`.** It is `compile_correct` for a module with its own number functions (`o.whole`) and a
main term that passes `plainB`: `SrcNum p' .main n` says that `p'` evaluates to `n`. `compile_correct` also covers the other kinds of output. -/
theorem closed_correct {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : u.user.cfg = Middle.FrontProg.Inst.cfgK) (h : checksB fuel u = true) (hpl : plainB u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ p p', Programs fuel u p p' ∧ ∀ n, SrcNum p' .main n → OnlyNum p .main n ∧ o.Runs c (fun call => runObs call .main) (NumFreed n) := by
  obtain ⟨p, p', hP, H⟩ := obs_correct hcfg h hpl hp ho hb
  exact ⟨p, p', hP, fun n hn => H .main trivial n hn⟩

end Hydropus.Entry
