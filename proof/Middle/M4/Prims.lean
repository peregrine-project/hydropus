import LcnfProof.PassBN.Compile

/-!
# λpure programs of declarations with builtins

The programs of pass B without builtins (`LcnfProof.PassB.progOfDecls ds`, with
`prim? := fun _ => none`) and with the `Nat` builtins `natPrimsB`
(`LcnfProof.PassB.N.progOfDecls ds`) belong to one family:

* `progP pr ds`: the declarations `ds` with the builtins `pr`;
* `NumPrims pr`: every builtin reads numbers and returns a number (`natPrimsB_num` for
  `natPrimsB`).

A builtin call is a call that the λpure semantics evaluates by its meaning (`callDecl`: a name
without declaration whose builtin has the call's arity). The passes do not change the builtins,
and every value relation of the passes is the identity on numbers, so a builtin call of the
source is simulated by the same builtin call on the same numbers.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4

open LcnfProof.Impure

/-- Builtins of a λpure program: arity and meaning. -/
abbrev Prims := Name → Option (Nat × (List IVal → Option IVal))

/-- The declarations `ds` with the builtins `pr`. -/
def progP (pr : Prims) (ds : Array (Decl .impure)) : IProg where
  decl? n := ds.find? (·.name == n)
  prim? := pr

/-- Every builtin reads numbers and returns a number. -/
def NumPrims (pr : Prims) : Prop :=
  ∀ f ar g, pr f = some (ar, g) → ∀ vs w, g vs = some w →
    (∃ ns : List Nat, vs = ns.map IVal.num) ∧ ∃ m, w = IVal.num m

theorem progP_natPrimsB (ds : Array (Decl .impure)) :
    progP LcnfProof.PassB.N.natPrimsB ds = LcnfProof.PassB.N.progOfDecls ds := rfl

theorem progP_none (ds : Array (Decl .impure)) :
    progP (fun _ => none) ds = LcnfProof.PassB.progOfDecls ds := rfl

theorem noPrims_num : NumPrims (fun _ => none) := by
  intro f ar g h; cases h

theorem mapM_numOf_eq : ∀ {ws : List IVal} {xs : List Nat},
    ws.mapM LcnfProof.PassB.N.numOf? = some xs → ws = xs.map IVal.num
  | [], xs, h => by
    simp only [List.mapM_nil] at h
    cases h; rfl
  | w :: ws, xs, h => by
    cases w with
    | num n =>
      cases e : ws.mapM LcnfProof.PassB.N.numOf? with
      | none =>
        simp only [List.mapM_cons, LcnfProof.PassB.N.numOf?, e] at h
        cases h
      | some ys =>
        simp only [List.mapM_cons, LcnfProof.PassB.N.numOf?, e] at h
        cases h
        simp [mapM_numOf_eq e]
    | _ => simp [List.mapM_cons, LcnfProof.PassB.N.numOf?] at h

theorem builtinRes_num (r : AsmNat.NatRes) :
    ∃ m, LcnfProof.PassB.N.builtinRes r = IVal.num m := by
  cases r <;> exact ⟨_, rfl⟩

/-- The builtins of pass B with `Nat` read and return numbers. -/
theorem natPrimsB_num : NumPrims LcnfProof.PassB.N.natPrimsB := by
  intro f ar g h vs w hg
  simp only [LcnfProof.PassB.N.natPrimsB, Option.map_eq_some_iff] at h
  obtain ⟨op, -, he⟩ := h
  cases he
  simp only [LcnfProof.PassB.N.gI] at hg
  split at hg
  · obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp hg
    exact ⟨⟨xs, mapM_numOf_eq hx⟩, builtinRes_num _⟩
  · cases hg

variable {pr : Prims} {ds : Array (Decl .impure)}

theorem progP_decl? (f : Name) :
    (progP pr ds).decl? f = (LcnfProof.PassB.progOfDecls ds).decl? f := rfl

/-- A declaration's arity is the same with builtins. -/
theorem progP_arity_of {f : Name} {k : Nat}
    (h : (LcnfProof.PassB.progOfDecls ds).arity? f = some k) : (progP pr ds).arity? f = some k := by
  unfold IProg.arity? at h ⊢
  rw [progP_decl?]
  cases e : (LcnfProof.PassB.progOfDecls ds).decl? f with
  | none => rw [e] at h; cases h
  | some d => rw [e] at h; exact h

theorem ofOption_eq_ok {α : Type} {o : Option α} {a : α} (h : LcnfProof.Res.ofOption o = .ok a) :
    o = some a := by
  cases o with
  | none => cases h
  | some b => cases h; rfl

end Middle.M4
