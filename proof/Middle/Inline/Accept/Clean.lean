import Middle.Inline.Accept.Copy
import Middle.Inline.Accept.CopyPass
import Middle.Inline.Accept.Counter

/-!
# A program of the front gets a text at every configuration

`emitAny` tries the program again without passes. That fails for a program with copies of shared constants (`Copy.lean`), as **`emit_shared`** shows on a program that the
last pass of the front makes. **`emitClean`** tries the program without its copies instead:

* `emitClean_ok`: its text is that of `emit` for a program with the same number and with `wcheck`, so the theorems about `emit` apply;
* **`emitClean_of_front`**: it gives a text for every program with `WfPure`, the names of the front, the bounds and the scope, at every configuration.

`keepC` is the same repair inside `Route.pureDs`.
-/

open Lean Lean.Compiler.LCNF
open E2E.NatW
open Pipeline.Spec
open LcnfProof.PassB (mkDecl letV mainName)
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.Inline.Arr.Copy

namespace Middle.Inline.Accept

theorem cpDs_eval {ds : Array (Decl .impure)} {n : Nat} (h : PureN.Eval ds n) : PureN.Eval (cpDs ds) n := cpDs_num Middle.M4.natPrimsB_num ds h

/-! ## The second attempt -/

/-- **`emit`, and if it gives no text, `emit` without the passes on λpure for the program without its copies**, with the options and the program of the text. -/
def emitClean (c : Hydropus.Config) (ds : Array (Decl .impure)) : Except Hydropus.Refusal (Hydropus.Config × Array (Decl .impure) × Hydropus.Output) :=
  match Hydropus.emit c ds with
  | .ok o => .ok (c, ds, o)
  | .error m => match Hydropus.emit (bare c) (cpDs ds) with
    | .ok o => .ok (bare c, cpDs ds, o)
    | .error _ => .error m

/-- **The text is that of `emit`** for a program with the same number and the same check. -/
theorem emitClean_ok {c c' : Hydropus.Config} {ds ds' : Array (Decl .impure)} {o : Hydropus.Output} (h : emitClean c ds = .ok (c', ds', o)) :
    Hydropus.emit c' ds' = .ok o ∧ (c' = c ∨ c' = bare c) ∧ (∀ n, PureN.Eval ds n → PureN.Eval ds' n) ∧ (wcheck ds = true → wcheck ds' = true) := by
  unfold emitClean at h
  split at h
  · rename_i o' ho; cases h; exact ⟨ho, .inl rfl, fun _ h => h, id⟩
  · split at h
    · rename_i o' ho; cases h; exact ⟨ho, .inr rfl, fun _ h => cpDs_eval h, cpDs_wcheck⟩
    · cases h

/-- **A program of the front within the bounds gets a text**, at every configuration and whatever the passes do, if its variables are in scope and VeIR reads the module
back. -/
theorem emitClean_of_front {c : Hydropus.Config} {ds : Array (Decl .impure)} (h : Sh ds) (hb : boundB ds = true) (hc : ctP ds = true) (hs : scP true ds = true)
    (ho : ds.all okDecl = true) (hR : Reads (bare c).route (cpDs ds)) : ∃ c' ds' o, emitClean c ds = .ok (c', ds', o) := by
  obtain ⟨o, he⟩ := emits_of_class' (c := bare c) (ds := cpDs ds) (by rw [bare_pureDs]; exact class_of_copy h hb hc hs ho) (by rw [bare_pureDs]; exact hR)
  unfold emitClean
  rcases h1 : Hydropus.emit c ds with m | o'
  · rw [he]; exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

/-! ## The passes with the class as a check -/

/-- **The program after the passes `r`, or the one without copies if the passes leave the class.** -/
def keepC (on : Bool) (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) := keepClass on (cpDs ds) (r.pureDs ds)

theorem keepC_num {on : Bool} {r : Route} {ds : Array (Decl .impure)} {n : Nat} (h : PureN.Eval ds n) : PureN.Eval (keepC on r ds) n :=
  keepClass_ind (M := fun d => PureN.Eval d n) (cpDs_eval h) (Route.pureDs_num h)

theorem keepC_wcheck {on : Bool} {r : Route} {ds : Array (Decl .impure)} (h : wcheck ds = true) : wcheck (keepC on r ds) = true :=
  keepClass_ind (M := fun d => wcheck d = true) (cpDs_wcheck h) (Route.pureDs_wcheck h)

/-- **The program that the emitter gets is of the class.** -/
theorem keepC_class {on : Bool} {r : Route} {ds : Array (Decl .impure)} (h : Sh ds) (hb : boundB ds = true) (hc : ctP ds = true) (hs : scP true ds = true)
    (ho : ds.all okDecl = true) : classB on (keepC on r ds) = true := keepClass_class (class_of_copy h hb hc hs ho)

/-! ## The program that is refused without the removal of copies -/

/-- The variable `n`. -/
def sx (n : Nat) : FVarId := ⟨.num `v n⟩
def sa (n : Nat) : Arg .impure := .fvar (sx n)
/-- The constant of the example and a function that reads it, with the names of pass B. -/
def constN : Name := .str (.num `passB.c 0) "tab"
def readN : Name := .num `passB.lam 0

/-- A constant pair `(7, 7)`, a function that adds its first component to the argument, and the main function that calls it with 2. -/
def sharedSrc : Array (Decl .impure) := #[
  mkDecl mainName List.nil (letV (sx 0) (.lit (.nat 2)) (letV (sx 1) (.fap readN #[sa 0]) (.return (sx 1)))),
  mkDecl constN List.nil (letV (sx 2) (.lit (.nat 7)) (letV (sx 3) (.ctor { name := `P.mk, cidx := 0, size := 2, usize := 0, ssize := 0 } #[sa 2, sa 2])
    (.return (sx 3)))),
  mkDecl readN (List.cons (sx 4) List.nil) (letV (sx 5) (.fap constN #[]) (letV (sx 6) (.oproj 0 (sx 5)) (letV (sx 7) (.fap ``Nat.add #[sa 4, sa 6])
    (.return (sx 7)))))]

/-- The program after the last passes of the front: the constant is made once and is a parameter of the function. -/
def shared : Array (Decl .impure) := Middle.M4.m4Ds sharedSrc

theorem shared_wf : WfPure shared := (Middle.M4.NamesSplit.wfPure_iff_E _).mpr (by decide +kernel)

/-- **`emit` without passes refuses it**: so for `plain` and for the second attempt of `emitAny` the fault is real. Every route has the pass `copyprop` unless the option
`without` names it, so the compiler refuses no program for this reason (`emitFile_front`, `BigFront.lean`). -/
theorem emit_shared : ¬ ∃ o, Hydropus.emit plain shared = .ok o := by
  rintro ⟨o, h⟩
  have h1 : Middle.Inline.Tag.rcCheckB plain.route.kind (plain.route.dsBig shared) = false := by decide +kernel
  have h2 : plain.route.gate shared = false := by decide +kernel
  rcases gate_of_emit h with h | h
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h

/-- The premises of `emitClean_of_front` on it, but for the scope `scP false` without the removal. -/
theorem shared_scope : scP true shared = true ∧ scP false shared = false ∧ shared.all okDecl = true ∧ boundB shared = true ∧ ctP shared = true := by decide +kernel

/-- **Without its copies it is of the class.** -/
theorem shared_class : classB true (cpDs shared) = true := by decide +kernel

end Middle.Inline.Accept
