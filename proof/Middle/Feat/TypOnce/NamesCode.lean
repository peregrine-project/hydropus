import Middle.Known.Wf
import Middle.M4.NamesSplit
import NaturalModel.LBEvalFuel.Reflect

/-!
# The name condition on number codes

`namesP2` compares the symbols of the declarations with each other and with 300 fixed symbols. The kernel
computes a symbol (`mangle (nameStr n)`) and encodes its characters again at each comparison. Here each
symbol is mapped once to a number (`code`, any function would do: different codes prove different strings),
and the comparisons are on number literals.

* `val_lit N : T := e`: evaluates `e : Option T` and defines `N : T` as the resulting term (`ToExpr`). The
  command is not trusted: the kernel proves the equation between `e` and `N` afterwards.
* `namesC M A`: the condition on the codes `A`, on their residues modulo `M` as bits of one number, so linear
  in the length of `A`; `pickM A`: a modulus for it; `namesP2_of_codes`: with `codes N = A` it gives `namesP2`.

Counterpart: none (a restatement of a check for kernel evaluation).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof PureVeir.Impure E2E.NatW E2E.NatE2E
open NaturalModel.LBEvalFuel

namespace Middle.Feat.TypOnce

/-- `val_lit N : T := e`: `N` is the value of `e : Option T`, as a term. -/
elab "val_lit " p:ident " : " t:term " := " e:term : command => do
  let ns ← getCurrNamespace
  let (ty, r) ← Elab.Command.liftTermElabM do
    let ty ← instantiateMVars (← Elab.Term.elabType t)
    let oty ← Elab.Term.elabType (← `(Option Lean.Expr))
    let x ← Elab.Term.elabTermEnsuringType (← `(Option.map (fun v : $t => Lean.toExpr v) $e)) oty
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let x ← instantiateMVars x
    let r ← unsafe Meta.evalExpr (Option Lean.Expr) oty x
    pure (ty, r)
  let some v := r | throwError "val_lit: the value is none"
  Elab.Command.liftCoreM <| addDecl <| .defnDecl {
    name := ns ++ p.getId, levelParams := List.nil, type := ty, value := v,
    hints := .abbrev, safety := .safe }

/-- A number for a string. -/
def code (s : String) : Nat := s.toList.foldl (fun a c => a * 2097152 + c.toNat) 1

/-- The codes of the symbols of the names and of their closure entries. -/
def codes (N : List Name) : List Nat :=
  N.map (fun n => code (mangle (nameStr n))) ++ N.map (fun n => code (mangle (nameStr n) ++ "._clo"))

/-- The symbols that no declaration may have. -/
def badSyms : List String :=
  "pg_unsupported" :: "pg_alloc" :: "pg_apply_1" :: rtNames ++ NamesSplitSyms ++
    NamesSplitSyms.map (· ++ "._clo")
where NamesSplitSyms := Middle.M4.NamesSplit.specSyms

val_lit badCodes : List Nat := some (badSyms.map code)

theorem badCodes_eq : badSyms.map code = badCodes := by decide +kernel

/-- Sets the bits of the residues modulo `M` in `acc`. -/
def mark (M : Nat) : Nat → List Nat → Nat
  | acc, .nil => acc
  | acc, b :: l => mark M (acc ||| 1 <<< (b % M)) l

/-- The residues modulo `M` are pairwise distinct, and their bits are not set in `acc`: one pass over the list
(a pairwise comparison takes the kernel about 1 ms per pair, 66000 pairs on a large program). -/
def fresh (M : Nat) : Nat → List Nat → Bool
  | _, .nil => true
  | acc, a :: l => !(acc.testBit (a % M)) && fresh M (acc ||| 1 <<< (a % M)) l

/-- The name condition on codes, with the codes `bad` excluded. -/
def namesCB (M : Nat) (bad A : List Nat) : Bool := fresh M (mark M 0 bad) A

/-- The name condition on codes. -/
noncomputable def namesC (M : Nat) (A : List Nat) : Bool := namesCB M badCodes A

/-- A modulus at which `namesC` succeeds. -/
def pickM (A : List Nat) : Option Nat :=
  ((List.range 4000).map (65537 + 2 * ·)).find? fun M => namesCB M (badSyms.map code) A

theorem testBit_set (acc a b : Nat) :
    (acc ||| 1 <<< a).testBit b = (acc.testBit b || decide (a = b)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem mark_spec {M : Nat} : ∀ (l : List Nat) (acc b : Nat), acc.testBit b = true ∨ (∃ x ∈ l, x % M = b) →
    (mark M acc l).testBit b = true
  | .nil, acc, b, h => by
    rcases h with h | ⟨x, hx, -⟩
    · exact h
    · cases hx
  | a :: l, acc, b, h => by
    refine mark_spec l _ b ?_
    rw [testBit_set]
    rcases h with h | ⟨x, hx, e⟩
    · exact .inl (by simp [h])
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (by simp [e])
      · exact .inr ⟨x, hx, e⟩

theorem fresh_spec {M : Nat} : ∀ (l : List Nat) (acc : Nat), fresh M acc l = true →
    l.Nodup ∧ ∀ a ∈ l, acc.testBit (a % M) = false
  | .nil, acc, _ => ⟨List.nodup_nil, fun a ha => by cases ha⟩
  | a :: l, acc, h => by
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := fresh_spec l _ h.2
    simp only [testBit_set, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
    refine ⟨List.nodup_cons.mpr ⟨fun ha => (h2 a ha).2 rfl, h1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact (h2 x hx).1

theorem namesCB_spec {M : Nat} {bad A : List Nat} (h : namesCB M bad A = true) :
    A.Nodup ∧ ∀ a ∈ A, ∀ b ∈ bad, a ≠ b := by
  obtain ⟨h1, h2⟩ := fresh_spec A _ h
  refine ⟨h1, fun a ha b hb e => ?_⟩
  have := mark_spec bad 0 (b % M) (.inr ⟨b, hb, rfl⟩)
  rw [← e, h2 a ha] at this
  cases this

/-- **The name condition from the codes.** -/
theorem namesP2_of_codes {N : List Name} {M : Nat} {A : List Nat} (h : codes N = A)
    (hA : namesC M A = true) : namesP2 (N.map Middle.Known.Wf.nmDecl) = true := by
  subst h
  unfold namesC at hA
  rw [← badCodes_eq] at hA
  obtain ⟨hn, hb⟩ := namesCB_spec hA
  have hcod : codes N = (N.map (fun n => mangle (nameStr n)) ++
      N.map (fun n => mangle (nameStr n) ++ "._clo")).map code := by
    simp [codes, List.map_map, Function.comp_def]
  have hne : ∀ s ∈ N.map (fun n => mangle (nameStr n)) ++ N.map (fun n => mangle (nameStr n) ++ "._clo"),
      ∀ t ∈ badSyms, s ≠ t := by
    intro s hs t ht e
    exact hb (code s) (by rw [hcod]; exact List.mem_map_of_mem hs) (code t) (List.mem_map_of_mem ht)
      (congrArg code e)
  have h1 : ∀ n ∈ N, ∀ t ∈ badSyms, mangle (nameStr n) ≠ t := fun n hn' =>
    hne _ (List.mem_append_left _ (List.mem_map_of_mem hn'))
  have h2 : ∀ n ∈ N, ∀ t ∈ badSyms, mangle (nameStr n) ++ "._clo" ≠ t := fun n hn' =>
    hne _ (List.mem_append_right _ (List.mem_map_of_mem hn'))
  have hnd := List.Nodup.of_map _ (hcod ▸ hn)
  have b1 : "pg_unsupported" ∈ badSyms := by simp [badSyms]
  have b2 : "pg_alloc" ∈ badSyms := by simp [badSyms]
  have b3 : "pg_apply_1" ∈ badSyms := by simp [badSyms]
  have b4 : ∀ s ∈ rtNames, s ∈ badSyms := fun s hs => by simp [badSyms, hs]
  have b5 : ∀ s ∈ Middle.M4.NamesSplit.specSyms, s ∈ badSyms := fun s hs => by
    simp only [badSyms, badSyms.NamesSplitSyms, List.mem_append]
    exact .inl (.inr hs)
  have b6 : ∀ s ∈ Middle.M4.NamesSplit.specSyms, s ++ "._clo" ∈ badSyms := fun s hs => by
    simp only [badSyms, badSyms.NamesSplitSyms, List.mem_append]
    exact .inr (List.mem_map_of_mem (f := (· ++ "._clo")) hs)
  rw [Middle.M4.NamesSplit.namesP2_eq_D, Middle.M4.NamesSplit.namesP2D_eq_E]
  have hname : ∀ n, (Middle.Known.Wf.nmDecl n).name = n := fun _ => rfl
  simp only [Middle.M4.NamesSplit.namesP2E, namesB2, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.forall_mem_map, List.map_map, Function.comp_def, hname]
  exact ⟨⟨⟨⟨hnd, fun n hn' => ⟨⟨⟨h1 n hn' _ b2, h1 n hn' _ b3⟩, h2 n hn' _ b2⟩, h2 n hn' _ b3⟩⟩,
    fun n hn' => ⟨h1 n hn' _ b1, h2 n hn' _ b1⟩⟩,
    fun n hn' s hs => ⟨⟨⟨h1 n hn' _ (b5 s hs), h2 n hn' _ (b5 s hs)⟩, h1 n hn' _ (b6 s hs)⟩,
      h2 n hn' _ (b6 s hs)⟩⟩,
    fun n hn' => ⟨fun hm => h1 n hn' _ (b4 _ hm) rfl, fun hm => h2 n hn' _ (b4 _ hm) rfl⟩⟩

end Middle.Feat.TypOnce
