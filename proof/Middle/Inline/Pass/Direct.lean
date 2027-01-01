import Middle.Inline.Hyd.Fast.Passes
import Middle.Inline.Pass.Basic
import Middle.Inline.Spec.Sim

/-!
# The pass `direct`

A call of a variable that is known to be a partial application becomes a call of the function: the rewriting `Spec.specWith` with the empty table, so that no copy is made. The rewriting has a
simulation for every table (`Spec.sim`); `keeps_spec` and `specWith_size` are also for the pass `specialise`, which has a table with copies.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (progP natPrimsB_num PB)

namespace Middle.Inline.Passes

/-- The copies for function arguments, for every table and every set of functions that stay. -/
theorem keeps_spec (K : Keep) (T : Spec.Table) (ds : Ds) : Keeps ds (Spec.specWith K T (progP PB ds) ds) :=
  SimBy.keeps (R := Spec.VS T PB ds) {
    main := fun _ _ h => Spec.specWith_evalDecl (S := K) (T := T) natPrimsB_num h
    app := fun k _ _ _ _ _ hf hx h => (Spec.sim (S := K) (T := T) natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h
    num := .num
    only := fun _ _ h => by cases h; rfl }

/-! ## The number of copies -/

theorem dedup_length : ∀ l : List Spec.Entry,
    (l.foldr (fun e l => if l.any (·.name == e.name) then l else e :: l) List.nil).length ≤ l.length
  | .nil => Nat.le_refl _
  | a :: l => by
    have := dedup_length l
    simp only [List.foldr_cons]
    split
    · exact Nat.le_succ_of_le this
    · exact Nat.succ_le_succ this

theorem okTable_length (P : IProg) (T : Spec.Table) : (Spec.okTable P T).length ≤ T.length :=
  Nat.le_trans (dedup_length _) (List.length_filter_le _ _)

/-- **The bound on the number of copies**: one for each entry of the table at most. -/
theorem specWith_size (K : Keep) (T : Spec.Table) (P : IProg) (ds : Ds) : (Spec.specWith K T P ds).size ≤ ds.size + T.length := by
  simp only [Spec.specWith, Array.size_map, Array.size_append, List.size_toArray]
  exact Nat.add_le_add_left (Nat.le_trans (List.length_filterMap_le _ _) (okTable_length _ _)) _

/-! ## The pass -/

/-- The code has a copy `let x := y`. -/
partial def hasCopy : Code .impure → Bool
  | .let d k => (match d.value with
      | .fvar _ as => as.isEmpty
      | _ => false) || hasCopy k
  | .jp d k => hasCopy d.value || hasCopy k
  | .cases cs => cs.alts.any fun a => hasCopy (Hyd.Opt.altCode a)
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => hasCopy k
  | _ => false

/-- The calls of known partial applications become direct. A copy `let x := y` in the program is a trace of `known`: something has moved. -/
def directRun (K : Keep) (s : Mem) (ds : Ds) : Ds × Mem :=
  (Spec.specWith K .nil (progP PB ds) ds, { s with moved := s.moved || (others K ds).any fun d => match d.value with
    | .code b => hasCopy b
    | _ => false })

/-- **The pass `direct`.** -/
def direct : Pass :=
  .checked "direct" "The call of a variable that is known to be a partial application becomes a call of the function." directRun (fun K _ ds => keeps_spec K _ ds)
    (size := fun K _ ds => by simpa [Grow.at, directRun] using specWith_size K .nil (progP PB ds) ds)

end Middle.Inline.Passes
