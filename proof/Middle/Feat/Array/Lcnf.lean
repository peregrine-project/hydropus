import Middle.Feat.Array.Ops
import LcnfProof.Sim.Fragment

/-!
# The LCNF bodies of the `@[extern]` `Array` operations, from the realiser table

The LCNF front evaluates a declaration without LCNF code as a builtin of its program
(`LcnfProof.Prog.prim?`: an arity and a function on LCNF values `Val`); its builtins are the `Nat`
operations (`natPrims63`), so every `Array` operation is refused (`hfrag (InFragment)`: "no LCNF
code (not a builtin)"). This file gives every operation of the realiser
table `aiOps` a body on LCNF values, read off the table (one definition for every entry, the
appended ones included):

* `NSig`: a named signature, the constructors of the values with their Lean names (an LCNF
  constructor value carries its name; a first-order value its inductive and index).
* `FV.toV ns`, `decFVV ns`: the LCNF value of a first-order value and back.
* `gFOV ns f`: the LCNF builtin of a table function `f`: decode, apply, encode.
* `lcnfPrimsAI ns`: the builtins of the table on LCNF values, by Lean name (as `aiPrimsB` for
  pass B's λpure programs).
* `gFOV_toV`: on the encodings of first-order values, the builtin returns the encoding of the
  table's result (for an injective named signature, `NSigInj`, decidable).
* `lcnf_push`, …: with `Ops.lean`, each builtin computes Lean's operation on LCNF arrays
  (`arrVal`: `Array.mk ◾ (List.cons ◾ x₀ (… List.nil ◾))`, the LCNF value of a Lean array).

Not done here: appending these builtins to the LCNF front's program (`progOfComps`,
`natPrims63`, `builtinNames`) and proving the front's simulation for them.
-/

open Lean EraseProof
open LcnfProof (Val)

namespace Middle.Feat.Array

open Middle.MachineFrag

/-! ## Named signatures and the LCNF value of a first-order value -/

/-- A named signature: Lean name of the constructor, its inductive, index and number of arguments
(parameters and fields). -/
abbrev NSig := List (Name × InductiveId × Nat × Nat)

/-- The name of the constructor `c` of `i` with `n` arguments. -/
def nsName (ns : NSig) (i : InductiveId) (c n : Nat) : Option Name :=
  (ns.find? fun e => indEq e.2.1 i && e.2.2.1 == c && e.2.2.2 == n).map (·.1)

/-- The constructor of a name with `n` arguments. -/
def nsCtor (ns : NSig) (nm : Name) (n : Nat) : Option (InductiveId × Nat) :=
  (ns.find? fun e => e.1 == nm && e.2.2.2 == n).map fun e => (e.2.1, e.2.2.1)

mutual
/-- The LCNF value of a first-order value: a number, `◾`, a constructor with its name. -/
def FV.toV (ns : NSig) : FV → Option Val
  | .nat n => some (.nat n)
  | .box => some .erased
  | .ctor i c xs =>
    match nsName ns i c xs.length, FV.toVs ns xs with
    | some nm, some vs => some (.ctor nm vs)
    | _, _ => none

def FV.toVs (ns : NSig) : List FV → Option (List Val)
  | List.nil => some List.nil
  | x :: xs =>
    match FV.toV ns x, FV.toVs ns xs with
    | some v, some vs => some (v :: vs)
    | _, _ => none
end

mutual
/-- The first-order value of an LCNF value with the constructors of `ns`. -/
def decFVV (ns : NSig) : Val → Option FV
  | .nat n => some (.nat n)
  | .erased => some .box
  | .ctor nm vs =>
    match nsCtor ns nm vs.length, decFVVs ns vs with
    | some (i, c), some xs => some (.ctor i c xs)
    | _, _ => none
  | _ => none

def decFVVs (ns : NSig) : List Val → Option (List FV)
  | List.nil => some List.nil
  | v :: vs =>
    match decFVV ns v, decFVVs ns vs with
    | some x, some xs => some (x :: xs)
    | _, _ => none
end

/-- The named signature is injective: a name with a number of arguments names one constructor. -/
def NSigInj (ns : NSig) : Prop :=
  ∀ e ∈ ns, ∀ e' ∈ ns, e.1 = e'.1 → e.2.2.2 = e'.2.2.2 → e.2.1 = e'.2.1 ∧ e.2.2.1 = e'.2.2.1

theorem nsCtor_of_nsName {ns : NSig} (hinj : NSigInj ns) {i : InductiveId} {c n : Nat} {nm : Name}
    (h : nsName ns i c n = some nm) : nsCtor ns nm n = some (i, c) := by
  unfold nsName at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hem := List.mem_of_find?_eq_some he
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hi, hc⟩, hn⟩ := hp
  have hi := indEq_eq hi
  unfold nsCtor
  cases hf : ns.find? (fun e' => e'.1 == e.1 && e'.2.2.2 == n) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [hn]) (hf e hem)
  | some e' =>
    have hem' := List.mem_of_find?_eq_some hf
    have hp' := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp'
    obtain ⟨h1, h2⟩ := hinj e' hem' e hem hp'.1 (hp'.2.trans hn.symm)
    simp [h1, h2, hi, hc]

theorem toVs_length {ns : NSig} : ∀ {xs : List FV} {vs : List Val}, FV.toVs ns xs = some vs →
    vs.length = xs.length
  | List.nil, vs, h => by simp [FV.toVs] at h; subst h; rfl
  | x :: xs, vs, h => by
    simp only [FV.toVs] at h
    split at h
    · rename_i v vs' _ hvs
      cases h
      simp [toVs_length hvs]
    · cases h

mutual
theorem decFVV_toV {ns : NSig} (hinj : NSigInj ns) :
    ∀ (x : FV) {v : Val}, FV.toV ns x = some v → decFVV ns v = some x
  | .nat n, v, h => by simp [FV.toV] at h; subst h; rfl
  | .box, v, h => by simp [FV.toV] at h; subst h; rfl
  | .ctor i c xs, v, h => by
    simp only [FV.toV] at h
    split at h
    · rename_i nm vs hnm hvs
      cases h
      have hxs := decFVVs_toVs hinj xs hvs
      have hc := nsCtor_of_nsName hinj hnm
      rw [← toVs_length hvs] at hc
      simp [decFVV, hc, hxs]
    · cases h

theorem decFVVs_toVs {ns : NSig} (hinj : NSigInj ns) :
    ∀ (xs : List FV) {vs : List Val}, FV.toVs ns xs = some vs → decFVVs ns vs = some xs
  | List.nil, vs, h => by simp [FV.toVs] at h; subst h; rfl
  | x :: xs, vs, h => by
    simp only [FV.toVs] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      simp [decFVVs, decFVV_toV hinj x hv, decFVVs_toVs hinj xs hvs]
    · cases h
end

/-! ## The builtins of the table on LCNF values -/

/-- The LCNF builtin of a table function: decode the arguments, apply, encode the result. -/
def gFOV (ns : NSig) (f : List FV → Option FV) (ws : List Val) : Option Val :=
  match decFVVs ns ws with
  | some vs => (f vs).bind (FV.toV ns)
  | none => none

/-- **The LCNF bodies of the operations of the realiser table**, by Lean name. -/
def lcnfPrimsAI (ns : NSig) (n : Name) : Option (Nat × (List Val → Option Val)) :=
  (aiOps.find? fun e => e.1 == n).map fun e => (e.2.1, gFOV ns e.2.2)

/-- **The LCNF builtin on encodings**: on the LCNF values of first-order values, the builtin
returns the LCNF value of the table's result. -/
theorem gFOV_toV {ns : NSig} (hinj : NSigInj ns) {f : List FV → Option FV} {vs : List FV}
    {ws : List Val} {r : FV} {w : Val} (hvs : FV.toVs ns vs = some ws) (hf : f vs = some r)
    (hr : FV.toV ns r = some w) : gFOV ns f ws = some w := by
  simp [gFOV, decFVVs_toVs hinj vs hvs, hf, hr]

/-! ## The `Array` operations on LCNF values -/

/-- The check of `NSigInj`. -/
def nsigInjB (ns : NSig) : Bool :=
  ns.all fun e => ns.all fun e' =>
    !(e.1 == e'.1 && e.2.2.2 == e'.2.2.2) || (indEq e.2.1 e'.2.1 && e.2.2.1 == e'.2.2.1)

theorem nsigInj_of_B {ns : NSig} (h : nsigInjB ns = true) : NSigInj ns := by
  intro e he e' he' h1 h2
  have := List.all_eq_true.mp (List.all_eq_true.mp h e he) e' he'
  simp only [h1, h2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨indEq_eq this.1, this.2⟩

/-- The named signature of the encodings (`baseSig` with the Lean names of the constructors). -/
def baseNSig : NSig :=
  (``Int.ofNat, Middle.LBoxNat.intInd, 0, 1) :: (``Int.negSucc, Middle.LBoxNat.intInd, 1, 1) ::
    (``List.nil, listInd, 0, 1) :: (``List.cons, listInd, 1, 3) :: (``Array.mk, arrInd, 0, 2) ::
    (``Bool.false, AsmNat.boolInd, 0, 0) :: (``Bool.true, AsmNat.boolInd, 1, 0) ::
    (``Decidable.intro, AsmNat.decInd, 0, 3) :: (``Inhabited.mk, inhInd, 0, 2) :: List.nil

theorem nsigInjB_base : nsigInjB baseNSig = true := by decide

/-- A witness of the encoding: the LCNF value of the first-order array `#[1]` is the constructor
value of `Array.mk` over `List.cons`, with the type parameters erased, as LCNF's semantics builds
it. -/
theorem toV_arr_example :
    FV.toV baseNSig (arrV (FV.nat 1 :: List.nil)) =
      some (.ctor ``Array.mk (.erased :: .ctor ``List.cons (.erased :: .nat 1 ::
        .ctor ``List.nil (.erased :: List.nil) :: List.nil) :: List.nil)) := by
  rfl

/-- **The LCNF builtin of an `Array` operation**: at an entry of the table, `lcnfPrimsAI ns` has
the entry's arity and, on the LCNF values of first-order arguments, returns the LCNF value of the
table's result. With `Ops.lean` (`op_push`, …) the result is the encoding of Lean's operation on
the arguments. -/
theorem lcnf_arr {ns : NSig} (hinj : NSigInj ns) {e : Name × Nat × (List FV → Option FV)}
    (he : e ∈ arrEntries) {vs : List FV} {ws : List Val} {r : FV} {w : Val}
    (hvs : FV.toVs ns vs = some ws) (hf : e.2.2 vs = some r) (hr : FV.toV ns r = some w) :
    ∃ g, lcnfPrimsAI ns e.1 = some (e.2.1, g) ∧ g ws = some w := by
  refine ⟨gFOV ns e.2.2, ?_, gFOV_toV hinj hvs hf hr⟩
  simp [lcnfPrimsAI, (arrEntries_find e he).1]

/-- `lcnf_arr` at `Array.push` with Lean's operation (`op_push`). -/
theorem lcnf_push {ns : NSig} (hinj : NSigInj ns) {α : Type} (enc : α → FV) (t : FV) (xs : Array α)
    (v : α) {ws : List Val} {w : Val}
    (hvs : FV.toVs ns (t :: arrE enc xs :: enc v :: List.nil) = some ws)
    (hr : FV.toV ns (arrE enc (xs.push v)) = some w) :
    ∃ g, lcnfPrimsAI ns ``Array.push = some (3, g) ∧ g ws = some w :=
  lcnf_arr (e := (``Array.push, 3, opArrPush)) hinj (by simp [arrEntries]) hvs (op_push enc t xs v) hr

end Middle.Feat.Array
