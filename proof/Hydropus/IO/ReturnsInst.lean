import Hydropus.IO.CodeRightInst
import Hydropus.IO.Returns
import Hydropus.IO.ReturnsIterEnv4
import Hydropus.IO.ReturnsIterEnv5
import Hydropus.IO.ReturnsIterEnv6
import Hydropus.IO.ReturnsIterEnv7
import Hydropus.IO.ReturnsIterEnv8
import Hydropus.IO.ReturnsSqRun
import Hydropus.IO.SqClass

/-!
# Instances: the modules of `addTwo`, `double`, `sqPair` and `powThree` return

* **`two_word`**, **`dbl_word`**, **`sq_word`**: the emitted module computes `x + 2`, `x + x` and `x * x + 4`, at each `x < 2^63` with memory for the cost
  (`Output.Computes`). The program `sqPair` builds a closure besides that of `main` and applies it.
* **`pow_returns`**, **`clo_returns`**: the modules of `powThree`, `sqPair` and `capRec` return the number, at each input where the prepared source has one.
* **`two_bound`**: as `two_word`, with the bytes as a function of `x`, for a program with the shape `addB`.

For the first three the kernel checks all premises about the source. Left are the tower of cardinals and the computations that say which output the theorem
is about: `hp`, `ho`, `hb`, as in `CodeWordTwo.lean`, and `hc`, the class of the program. The kernel checks only that there is a `ds` with `hp`
(`two_pure`, `dbl_pure`, `sq_pure`). Compiled code evaluates the five for the three stored sources at the default options with `io`, and they hold
(`TestReturns.lean`). For `powThree` there is no tower, and the check `h` of the source is left. `TestReturns.lean` also computes `checksB` and the costs of
the programs in memory. At the inputs tested the cost of the first two and of `powThree` is 48 bytes when all numbers are below `2^63`: 32 for the closure
and 16 for the frame of the call; and 112 when the result is above (`add_cost`). That of `sqPair` is 160 bytes.
-/

set_option autoImplicit false

open Lean.Compiler.LCNF
open PureVeir.Proof.RcMain

namespace Hydropus.IO.Instance

universe u

variable {κ : ℕ → Cardinal.{u}} {c : Config} {ds : Array (Decl .impure)} {o : Output}

/-- **The module of `addTwo` returns `x + 2`** for all `x < 2^63`, if the memory has room for the cost. -/
theorem two_word (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box twoU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) : o.Computes c (· + 2) :=
  word_of_runs hm hi rfl two_checks two_class hp ho hb hc two_at

/-- **The module of `double` returns `x + x`** for all `x < 2^63`, if the memory has room for the cost. From `2^62` on it is a number object. -/
theorem dbl_word (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box dblU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    o.Computes c (fun x => x + x) :=
  word_of_runs hm hi rfl dbl_checks dbl_class hp ho hb hc dbl_at

theorem sq_checks : checksB none sqU = true :=
  checksB_of_parts rfl sq_decls (opsB_of_parts sq_ops1 (opsB2_of_parts sq_more₁ sq_more₂ sq_dec)) sq_rest sq_end sq_front

theorem sq_class : inClassFun 300 (modelNames sq.model) (modelView sq.model) sqU.src = true := sq_class_built

/-- `kernelPure` gives a λpure program for `sqPair`, at all options: there is a `ds` with the premise `hp`. -/
theorem sq_pure (b : Middle.Red.BoxOpts) : ∃ ds, kernelPure b sqU.src = .ok ds := pure_of_B (by decide +kernel) b

/-- **The module of `sqPair` returns `x * x + 4`** for all `x < 2^63`, if the memory has room for the cost. The function `x ↦ x * x` is a closure in a
pair. -/
theorem sq_word (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box sqU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    o.Computes c (fun x => x * x + 4) :=
  word_of_runs hm hi rfl sq_checks sq_class hp ho hb hc sq_at

/-- **The module of `powThree` returns**, at each input where the prepared source has a number. The check `h` of the source is a premise here. -/
theorem pow_returns (h : checksB none powU = true) (hp : kernelPure c.route.box powU.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    ∃ p p', Programs none powU p p' ∧ ∀ m < 2 ^ 63, ∀ n, SrcNum p' (.app .main (.num m)) n → OnlyNum p (.app .main (.num m)) n ∧
      ∃ R A, CostObs (progC (srcOf (c.route.dsBig ds))) (.app .main (.num m)) (.num n) R A ∧ o.Returning c m n R A :=
  input_returns rfl h pow_plain hp ho hb hc

/-- **The modules of `sqPair` and `capRec` return**, as `pow_returns`: a closure in a pair, and a closure that captures an argument. -/
theorem clo_returns {u : Middle.Inline.Hyd.Prep.UserSource} (hu : u = sqU ∨ u = capU) (h : checksB none u = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    ∃ p p', Programs none u p p' ∧ ∀ m < 2 ^ 63, ∀ n, SrcNum p' (.app .main (.num m)) n → OnlyNum p (.app .main (.num m)) n ∧
      ∃ R A, CostObs (progC (srcOf (c.route.dsBig ds))) (.app .main (.num m)) (.num n) R A ∧ o.Returning c m n R A := by
  rcases hu with rfl | rfl <;> exact input_returns rfl h (by first | exact clo_plain.1 | exact clo_plain.2) hp ho hb hc

/-! ## The cost as a function of the input -/

open PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcRlink

/-- The program is `main := g` with `g x := x + k`: a computed check on λpure, as `oneRunB`. -/
def addB (k : ℕ) (P : IProg) : Bool :=
  match P.decl? LcnfProof.PassB.mainName with
  | some { params := ⟨.nil⟩, value := .code (.let d (.return r)), .. } => d.fvarId == r && (P.decl? ``Nat.add).isNone && match d.value with
    | .pap g ⟨.nil⟩ _ => match P.decl? g with
      | some { params := ⟨.cons p .nil⟩, value := .code (.let a (.let b (.return s))), .. } => b.fvarId == s && a.fvarId != p.fvarId &&
        match a.value, b.value with
        | .lit (.nat n), .fap f ⟨.cons (.fvar y) (.cons (.fvar z) .nil)⟩ _ => n == k && f == ``Nat.add && y == p.fvarId && z == a.fvarId
        | _, _ => false
      | _ => false
    | _ => false
  | _ => false

/-- **The cost of `x + k`**: 8 references, and 48 bytes if the result is below `2^63`, 112 above. -/
theorem add_cost {k x : ℕ} {ds : List (Decl .impure)} (h : addB k (progC ds) = true) (hk : k < 2 ^ 63) (hx : x < 2 ^ 63) :
    CostObs (progC ds) (.app .main (.num x)) (.num (x + k)) 8 (if x + k < 2 ^ 63 then 48 else 112) := by
  obtain ⟨g, hp, hv⟩ : ∃ g, (progC ds).prim? ``Nat.add = some (2, g) ∧ g (.cons (.num x) (.cons (.num k) .nil)) = some (.num (x + k)) := ⟨_, rfl, rfl⟩
  have hb2 := fun a b => RcRet.primB_two (f := ``Nat.add) rfl a b
  unfold addB at h
  repeat' split at h
  all_goals simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none, Bool.false_eq_true, and_false] at h
  obtain ⟨⟨rfl, hn⟩, ⟨rfl, hne⟩, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  refine costOf_sound (k := 8) ?_
  simp [*, costOf, callDeclS, applyValS, evalCodeS, evalLetS, argVals, argVal, bindParams, declParams, IEnv.find?, IProg.arity?, bytesCall, bytesCode,
    bytesLet, bytesApply, noX, litVal, closB, frameB, stepsB, RcRet.cell, RcRet.primNB, callDecl, evalLet, bind, PureVeir.Res.bind,
    PureVeir.Res.ofOption, pure]
  repeat' split
  all_goals omega

/-- **The module of `addTwo` returns `x + 2` in 48 bytes**, and in 112 if the result is not below `2^63`, for all `x < 2^63`: no cost is left to compute. -/
theorem two_bound (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box twoU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true)
    (ha : addB 2 (progC (srcOf (c.route.dsBig ds))) = true) : ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧
      ∀ x < 2 ^ 63, ∀ l, (q.m₀ goodLink.rt l).nextBase + (if x + 2 < 2 ^ 63 then 48 else 112) ≤ min (2 ^ 64) l →
        ∃ res, runObs (Veir.interpretSym (q.M goodLink.rt)) (.app .main (.num x)) (q.m₀ goodLink.rt l) = .ok res ∧
          NumFreed (x + 2) (q.m₀ goodLink.rt l) res ∧ (x + 2 < 2 ^ 63 → res.2 = box (x + 2)) := by
  obtain ⟨C, q, hq, ht, H⟩ := two_word hm hi hp ho hb hc
  obtain ⟨rfl, -⟩ := emit_big ho hb
  exact ⟨C, q, hq, ht, fun x hx l hl => (H x hx).2 _ _ _ (add_cost ha (by decide) hx) (by decide) l hl⟩

end Hydropus.IO.Instance
