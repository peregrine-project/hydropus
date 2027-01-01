import Middle.M4.WfChain3

/-!
# Tables for the compiled functions

The passes look up a declaration by a search in the list of all declarations, and test that names are different by comparing each with each.
This is right for the proofs and for the kernel, and it takes quadratic time in compiled code. Here are the same functions with hash tables.
Each has its equation, and `@[csimp]` lets the compiler use it in the modules that import this one.

* `declTab`: the table of a list of declarations; the first declaration of a name counts. `progP_csimp`: a program with this table.
* `nodupF`: `Nodup` with a set. `namesP2_csimp`: the check of the names of a program.
* `unfolded% f [g, …]`: the value of `f` with `g, …` unfolded, to compile a caller again.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Fast

/-- `unfolded% f [g, …]` is the value of `f` in which the definitions `g, …` are unfolded, also those that this brings up. -/
elab "unfolded% " f:ident " [" gs:ident,* "]" : term => do
  let f ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo f
  let gs ← gs.getElems.mapM fun g => Lean.Elab.realizeGlobalConstNoOverloadWithInfo g
  let rec go : Nat → Lean.Expr → MetaM Lean.Expr
    | 0, e => pure e
    | n + 1, e => do
      if (e.find? fun | .const c _ => gs.contains c | _ => false).isNone then return e
      go n (← Meta.deltaExpand e gs.contains)
  go (gs.size + 1) (← getConstInfoDefn f).value

/-! ## Declarations by name -/

/-- The declarations of `l` by name; the first of a name counts. -/
def declTab (l : List (Decl .impure)) : Std.HashMap Name (Decl .impure) :=
  l.foldl (fun T d => T.insertIfNew d.name d) {}

theorem foldl_declTab (n : Name) : ∀ (l : List (Decl .impure)) (T : Std.HashMap Name (Decl .impure)),
    (l.foldl (fun T d => T.insertIfNew d.name d) T)[n]? = T[n]?.or (l.find? (·.name == n))
  | [], T => by simp
  | d :: l, T => by
    rw [List.foldl_cons, foldl_declTab n l, Std.HashMap.getElem?_insertIfNew, List.find?_cons]
    by_cases h : d.name = n
    · subst h
      cases hT : T[d.name]? with
      | none => simp_all
      | some w =>
        have : d.name ∈ T := by rw [Std.HashMap.mem_iff_isSome_getElem?, hT]; rfl
        simp [this]
    · simp [h, beq_eq_false_iff_ne.2 h]

theorem declTab_get (l : List (Decl .impure)) (n : Name) : (declTab l)[n]? = l.find? (·.name == n) := by
  simp [declTab, foldl_declTab]

/-- `Middle.M4.progP` with a table. -/
def progPF (pr : Middle.M4.Prims) (ds : Array (Decl .impure)) : LcnfProof.Impure.IProg :=
  let T := declTab ds.toList
  { decl? := fun n => T[n]?, prim? := pr }

theorem progPF_eq (pr : Middle.M4.Prims) (ds : Array (Decl .impure)) : progPF pr ds = Middle.M4.progP pr ds := by
  simp only [progPF, Middle.M4.progP, declTab_get, Array.find?_toList]

@[csimp] theorem progP_csimp : @Middle.M4.progP = @progPF := by
  funext pr ds; exact (progPF_eq pr ds).symm

/-! ## Different elements -/

/-- `Nodup` with the set of the elements before. -/
def nodupF {α : Type} [BEq α] [Hashable α] : List α → Std.HashSet α → Bool
  | [], _ => true
  | x :: l, s => !s.contains x && nodupF l (s.insert x)

theorem nodupF_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] :
    ∀ (l : List α) (s : Std.HashSet α), nodupF l s = true ↔ l.Nodup ∧ ∀ x ∈ l, x ∉ s
  | [], s => by simp [nodupF]
  | x :: l, s => by
    rw [nodupF, Bool.and_eq_true, nodupF_iff l, List.nodup_cons]
    simp only [Bool.not_eq_true', Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq, not_or]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun hx => (h3 x hx).1 rfl, h2⟩, ?_⟩
      rintro y (rfl | hy)
      · exact fun h => by rw [Std.HashSet.mem_iff_contains, h1] at h; cases h
      · exact (h3 y hy).2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨Bool.eq_false_iff.2 fun h => h3 x (.inl rfl) (Std.HashSet.mem_iff_contains.2 h), h2, fun y hy => ⟨?_, h3 y (.inr hy)⟩⟩
      rintro rfl
      exact h1 hy

theorem nodupF_eq {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (l : List α) [Decidable l.Nodup] :
    nodupF l {} = decide l.Nodup := by
  rw [Bool.eq_iff_iff, nodupF_iff]; simp

/-! ## The names of a program -/

open PureVeir.Proof PureVeir.Compiler

/-- The symbol of a name. -/
def symOf (n : Name) : String := mangle (nameStr n)

/-- `namesP2` with each symbol computed once, and with sets. -/
def namesP2F (ds : List (Decl .impure)) : Bool :=
  let M := ds.map fun d => symOf d.name
  let G := specPrims.map symOf
  ((nodupF (M ++ M.map (· ++ "._clo")) {} &&
    M.all fun s => decide (s ≠ "pg_alloc") && decide (s ≠ "pg_apply_1") && decide (s ++ "._clo" ≠ "pg_alloc") &&
      decide (s ++ "._clo" ≠ "pg_apply_1")) &&
  M.all (fun s => decide (s ≠ "pg_unsupported") && decide (s ++ "._clo" ≠ "pg_unsupported")) &&
  nodupF G {} &&
  G.all (fun g => decide (g ≠ "pg_alloc") && decide (g ≠ "pg_apply_1") && decide (g ≠ "pg_unsupported") &&
    decide (g ++ "._clo" ≠ "pg_alloc") && decide (g ++ "._clo" ≠ "pg_apply_1") &&
    G.all (fun g' => decide (g' ≠ g ++ "._clo")) &&
    M.all fun s => decide (s ≠ g) && decide (s ++ "._clo" ≠ g) && decide (s ≠ g ++ "._clo") &&
      decide (s ++ "._clo" ≠ g ++ "._clo")) &&
  M.all (fun s => decide (s ∉ rtNames) && decide (s ++ "._clo" ∉ rtNames)) &&
  G.all (fun g => decide (g ∉ rtNames) && decide (g ++ "._clo" ∉ rtNames)))

theorem namesP2F_eq (ds : List (Decl .impure)) : namesP2F ds = namesP2 ds := by
  simp only [namesP2F, namesP2, namesB2, nodupF_eq, List.all_map, List.map_map, Function.comp_def, symOf]
  rfl

@[csimp] theorem namesP2_csimp : @namesP2 = @namesP2F := by
  funext ds; exact (namesP2F_eq ds).symm

end Middle.Inline.Hyd.Fast
