import Hydropus.IO.Values
import Middle.Inline.Hyd.FlowCSound
import Middle.Inline.Hyd.Search

/-!
# The flow table of a program with the calls of a driver

The calls of a driver are more functions `cs` next to the λpure program, from `io.root`. The gate does not need them. `DataSize.lean` reads from the table which
objects the driver gets.

* `Table`: a table that meets the demands of `io.root`, and of each function in each context in which the table calls it. `table_of`: the check gives it.
* `agree_calls`: the calls change nothing for the program itself.
* `Table.main`, `Table.app`: the value of `main`, and of its application to a value of the table, are in the table.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink (Tags srcB srcB_sound)
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs)
open Middle.Inline.Hyd.FlowC

namespace Hydropus.IO

/-! ## The calls in λpure -/

def callVar (n : Nat) : FVarId := ⟨.num `io.x n⟩
def callLet (n : Nat) (v : LetValue .impure) (k : Code .impure) : Code .impure :=
  .let { fvarId := callVar n, binderName := .anonymous, type := ImpureType.tobject, value := v } k
def callDef (n : Name) (ps : Array (Param .impure)) (b : Code .impure) : Decl .impure :=
  { name := n, levelParams := List.nil, type := ImpureType.tobject, params := ps, value := .code b, inlineAttr? := none }

/-- A `let` of the calls of the driver. -/
theorem _root_.Middle.Inline.Hyd.FlowC.COK.callLet {P : IProg} {pk : Pick Nat} {A : Tab Nat} (hA : A .bad = List.nil) {f : Name × Nat} {K : Tags} {n : Nat}
    {v : LetValue .impure} {k : Code .impure} (h : COK P pk A f K (callLet n v k)) : Holds A (genL P pk A f K (callVar n) v) ∧ ∃ K', COK P pk A f K' k := by
  obtain ⟨m, h⟩ := h
  cases m with
  | zero => exact (Holds.bad hA (by simpa only [IO.callLet, genC] using h)).elim
  | succ m =>
    simp only [IO.callLet, genC] at h
    exact ⟨h.left, _, m, h.right⟩

/-! ## What the check says -/

/-- A table that passes the check of `io.root` in the program with the calls `cs`. -/
structure Table (cs : List (Decl .impure)) (ds : Array (Decl .impure)) (pk : Pick Nat) (A : Tab Nat) : Prop where
  bad : A .bad = List.nil
  root : Ic.num ∈ A (.fn (`io.root, 0))
  body : ∀ (g : Name × Nat) d b, Ic.num ∈ A (.fn g) → (progC (srcOf ds ++ cs)).decl? g.1 = some d → d.value = .code b →
    COK (progC (srcOf ds ++ cs)) pk A g List.nil b

theorem table_of {cs : List (Decl .impure)} {ds : Array (Decl .impure)} {pk : Pick Nat} {m : Map Nat}
    (h : flowCB pk m 100000 (progC (srcOf ds ++ cs)) (`io.root, 0) = true) : Table cs ds pk (tabC m) := by
  simp only [flowCB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hA, hr⟩, h⟩ := h
  refine ⟨?_, hasC_mem hr, ?_⟩
  · unfold tabC
    refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
    have := Std.HashSet.mem_toList.1 hi
    simp_all [Std.HashSet.isEmpty_iff_forall_not_mem]
  · intro g d b hg hd hb
    refine ⟨100000, fun q hq => hasC_mem (h g (called_mem hg) q ?_)⟩
    unfold declG
    simp only [hd, hb]
    exact hq

/-- The names of the program of the gate. -/
def Names (ds : Array (Decl .impure)) (f : Name) : Prop := f ∈ reachD LcnfProof.PassB.mainName (srcDs ds)

theorem src_none {ds : Array (Decl .impure)} (hs : srcB eV LcnfProof.PassB.mainName (srcDs ds) = true) {f : Name} (hf : Names ds f)
    (hn : (progC (srcOf ds)).decl? f = none) : f ∈ natPrimsC := by
  refine (srcB_sound hs).2.2.1 f hf ?_
  have e : (progC (srcOf ds)).decl? f = Option.map (subD eV) ((progC (srcDs ds)).decl? f) :=
    (dsOf_decl _).trans (by rw [← keep_decl hf])
  rw [e] at hn
  exact Option.map_eq_none_iff.1 hn

/-- The calls change nothing for the names of the program. -/
theorem agree_calls {cs : List (Decl .impure)} {ds : Array (Decl .impure)} (hs : srcB eV LcnfProof.PassB.mainName (srcDs ds) = true)
    (hc : ∀ d ∈ cs, d.name ∉ natPrimsC) : Agree (Names ds) (progC (srcOf ds)) (progC (srcOf ds ++ cs)) := by
  refine ⟨fun f hf => ?_, fun _ _ _ => rfl, ?_, ?_⟩
  · show (srcOf ds).find? _ = (srcOf ds ++ cs).find? _
    rw [List.find?_append]
    cases h : (srcOf ds).find? fun d => d.name == f with
    | some d => rfl
    | none =>
      have h1 := src_none hs hf h
      symm
      show cs.find? _ = none
      refine List.find?_eq_none.2 fun d hd he => hc d hd ?_
      rw [beq_iff_eq.1 he]
      exact h1
  · intro f d b hf hd hb
    have e : (progC (srcOf ds)).decl? f = Option.map (subD eV) ((progC (srcDs ds)).decl? f) :=
      (dsOf_decl _).trans (by rw [← keep_decl hf])
    rw [e] at hd
    obtain ⟨d₁, h1, rfl⟩ := Option.map_eq_some_iff.1 hd
    unfold subD at hb
    split at hb
    · rename_i b' hb'
      cases hb
      intro g hg
      rw [effC_subB] at hg
      exact (srcB_sound hs).2.2.2.2 f d₁ b' hf h1 hb' g hg
    · rename_i hb'
      rw [hb'] at hb
      cases hb
  · intro f _ _ ar g hg vs w _ hw
    obtain ⟨-, m, rfl⟩ := primNum_progC _ f ar g hg vs w hw
    exact .num _

/-- A function of the calls, in the program with the calls. -/
theorem calls_decl {cs : List (Decl .impure)} {ds : Array (Decl .impure)} {f : Name} {d : Decl .impure} (h : ∀ d ∈ srcOf ds, d.name ≠ f)
    (hd : cs.find? (fun d => d.name == f) = some d) : (progC (srcOf ds ++ cs)).decl? f = some d := by
  show (srcOf ds ++ cs).find? _ = _
  rw [List.find?_append, List.find?_eq_none.2 fun d hd => by simpa using h d hd]
  exact hd

/-! ## The values that the driver gets -/

section
variable {cs : List (Decl .impure)} {ds : Array (Decl .impure)} {pk : Pick Nat} {A : Tab Nat}

theorem Table.flowN (T : Table cs ds pk A) : ∀ n, FlowN (progC (srcOf ds ++ cs)) pk A n :=
  Middle.Inline.Hyd.FlowC.flowN T.bad (primNum_progC _) T.body

/-- The closure of `main`, where a call of the driver binds it. -/
theorem Table.main (T : Table cs ds pk A) (G : Agree (Names ds) (progC (srcOf ds)) (progC (srcOf ds ++ cs))) (hm : Names ds LcnfProof.PassB.mainName)
    {f : Name × Nat} {K : Tags} {y : FVarId} {k : Nat} {v : IVal} (hv : callDecl (progC (srcOf ds)) k LcnfProof.PassB.mainName List.nil = .ok v)
    (h : Holds A (genL (progC (srcOf ds ++ cs)) pk A f K y (.fap LcnfProof.PassB.mainName #[]))) :
    VOK (progC (srcOf ds ++ cs)) pk A (A (.var f y)) v ∧ VIn (Names ds) v := by
  simp only [genL] at h
  obtain ⟨h1, h2⟩ := (agree_aux G k).2.2.1 _ _ _ hm (by simp) hv
  obtain ⟨h3, -⟩ := (T.flowN k).call (LcnfProof.PassB.mainName, pk.call f.2 f.1 y LcnfProof.PassB.mainName) List.nil v (fun i o z h _ => by simp at h)
    h.right.left h.right.right.left h1
  exact ⟨h3.mono h.right.right.right.sub, h2⟩

/-- An application of the driver to one argument. -/
theorem Table.app (T : Table cs ds pk A) (G : Agree (Names ds) (progC (srcOf ds)) (progC (srcOf ds ++ cs))) {f : Name × Nat} {K : Tags} {y c x : FVarId}
    {n : Nat} {vc vx v : IVal} (hc : VOK (progC (srcOf ds ++ cs)) pk A (A (.var f c)) vc) (nc : VIn (Names ds) vc)
    (hx : VOK (progC (srcOf ds ++ cs)) pk A (A (.var f x)) vx) (nx : VIn (Names ds) vx) (hv : applyVal (progC (srcOf ds)) n vc (List.cons vx List.nil) = .ok v)
    (h : Holds A (genL (progC (srcOf ds ++ cs)) pk A f K y (.fvar c #[.fvar x]))) : VOK (progC (srcOf ds ++ cs)) pk A (A (.var f y)) v :=
  ((T.flowN n).app f y 16 _ vc _ _ _ v hc (.cons hx .nil) h
    ((agree_aux G n).2.2.2 _ _ _ nc (fun u hu => by cases List.mem_singleton.1 hu; exact nx) hv).1).1
end

end Hydropus.IO
