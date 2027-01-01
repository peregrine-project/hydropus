import Middle.Inline.Accept.Front
import Middle.ComposeK.PassBNoTag

/-!
# The names of the front's program

A user cannot choose the first component of a symbol: pass B names every function `passB.…` (or `anonymous` for an index that is missing), P2 and P3 add the
functions `g._spec`, P1, P4 and P5 add none. So no function of the program that the front returns has a symbol of the emitter or of the run-time system
(**`names_m4Ds`**, **`rootOK_free`**). The function `pg_inc` of `emits_of_wf_false` is a program of the grammar that the front never returns.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcMain.Gate
open Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.LBEnv LcnfProof.PassB.N.WfB
open Middle.Inline.Hyd Middle.Inline.Big

namespace Middle.Inline.Accept

/-- The first component of the name is one that the front writes. -/
def rootOK : Name → Bool
  | .anonymous => true
  | .str .anonymous s => s == "passB" || s == "_spec"
  | .str p _ => rootOK p
  | .num .anonymous _ => false
  | .num p _ => rootOK p

theorem rootOK_str {p : Name} (s : String) (hp : p ≠ .anonymous) : rootOK (.str p s) = rootOK p := by
  cases p with
  | anonymous => exact absurd rfl hp
  | str => rfl
  | num => rfl

theorem rootOK_num {p : Name} (k : Nat) (hp : p ≠ .anonymous) : rootOK (.num p k) = rootOK p := by
  cases p with
  | anonymous => exact absurd rfl hp
  | str => rfl
  | num => rfl

/-- The first five characters of a symbol of the front. -/
def pre5 : List (List Char) := List.cons "passB".toList (List.cons "_spec".toList (List.cons "$5b$a".toList List.nil))

/-- The two ways in which `nameL` writes a component. -/
def IsCmp (cmp : List Char → List Char) : Prop := cmp = compEscL ∨ cmp = id

theorem take5_append {a : List Char} (b : List Char) (h : 5 ≤ a.length) : (a ++ b).take 5 = a.take 5 := List.take_append_of_le_length h

theorem root_nameWith {cmp : List Char → List Char} (hc : IsCmp cmp) : ∀ n : Name, n ≠ .anonymous → rootOK n = true →
    5 ≤ (mangleL (nameWith cmp n)).length ∧ (mangleL (nameWith cmp n)).take 5 ∈ pre5
  | .anonymous, h, _ => absurd rfl h
  | .str p s, _, h => by
    by_cases hp : p = .anonymous
    · subst hp
      have hs : s = "passB" ∨ s = "_spec" := by simpa [rootOK] using h
      rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel
    · rw [rootOK_str s hp] at h
      obtain ⟨h1, h2⟩ := root_nameWith hc p hp h
      rw [nameWith_str cmp p s hp, take5_append _ h1]
      exact ⟨by rw [List.length_append]; omega, h2⟩
  | .num p k, _, h => by
    by_cases hp : p = .anonymous
    · subst hp; cases h
    · rw [rootOK_num k hp] at h
      obtain ⟨h1, h2⟩ := root_nameWith hc p hp h
      rw [nameWith_num cmp p k hp, take5_append _ h1]
      exact ⟨by rw [List.length_append]; omega, h2⟩

theorem root_take5 {n : Name} (h : rootOK n = true) : (S n).take 5 ∈ pre5 := by
  by_cases hn : n = .anonymous
  · subst hn; rw [S_anon]; decide +kernel
  · unfold S nameL
    split
    · exact (root_nameWith (.inl rfl) n hn h).2
    · exact (root_nameWith (.inr rfl) n hn h).2

theorem sy_toList (n : Name) : (sy n).toList = S n := by
  show (mangle (nameStr n)).toList = _
  rw [mangle_nameStr, String.toList_ofList]

/-- **A function of the front has no symbol of the emitter, of the run-time system or of `Nat.pred`.** -/
theorem rootOK_free {n : Name} (h : rootOK n = true) : rtSym (sy n) = false ∧ fixSyms.contains (sy n) = false ∧ sy ``Nat.pred ≠ sy n := by
  have h5 := root_take5 h
  rw [← sy_toList] at h5
  have hfix : (fixSyms.all fun s => !pre5.contains (s.toList.take 5)) = true := by decide +kernel
  refine ⟨?_, ?_, fun e => ?_⟩
  · rw [Bool.eq_false_iff]
    intro hr
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 (show "_rcb_re".toList.isPrefixOf (sy n).toList = true from hr)
    rw [← ht, take5_append _ (by decide +kernel)] at h5
    exact absurd h5 (by decide +kernel)
  · rw [Bool.eq_false_iff]
    intro hc
    have h1 := List.all_eq_true.1 hfix _ (List.contains_iff_mem.1 hc)
    rw [List.contains_iff_mem.2 h5] at h1
    cases h1
  · rw [← e] at h5
    revert h5
    decide +kernel

/-! ## Pass B and P1–P5 -/

theorem rootOK_shapeN {lenv : GlobalDeclarations} {n : Name} (h : ShapeN lenv n) : rootOK n = true := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨kn, -, rfl⟩ | rfl | rfl | ⟨i, j, c, rfl⟩ | rfl | ⟨g, hg, rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · revert g; decide +kernel

theorem rootOK_specName {g : Name} (h : rootOK g = true) : rootOK (Middle.Uncurry.specName g) = true := by
  by_cases hg : g = .anonymous
  · subst hg; rfl
  · rw [Middle.Uncurry.specName, rootOK_str _ hg]; exact h

/-- Every function has a name of the front. -/
def RootDs (ds : Array (Decl .impure)) : Prop := ∀ d ∈ ds.toList, rootOK d.name = true

theorem root_map {ds : Array (Decl .impure)} {g : Decl .impure → Decl .impure} (hg : ∀ d, (g d).name = d.name) (h : RootDs ds) : RootDs (ds.map g) := by
  intro d' hd'
  obtain ⟨d, hd, rfl⟩ := ComposeK.mem_map_toList hd'
  rw [hg]
  exact h d hd

theorem trDecl_name (P : LcnfProof.Impure.IProg) (T : Middle.Uncurry.STab) (d : Decl .impure) : (Middle.Uncurry.trDecl P T d).name = d.name := rfl

theorem root_uncurry (spec : Bool) {ds : Array (Decl .impure)} (h : RootDs ds) : RootDs (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB spec ds) := by
  unfold Middle.M4.Uncurry.uncurryDsP
  intro d' hd'
  dsimp only at hd'
  rw [Array.toList_append] at hd'
  rcases List.mem_append.1 hd' with hd' | hd'
  · exact root_map (fun d => trDecl_name _ _ d) h d' hd'
  · simp only [List.mem_map] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    simp only [Middle.Uncurry.specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hd
    obtain ⟨⟨g₂, i, hh⟩, -, d0, hd0, rfl⟩ := hd
    obtain ⟨hm, -⟩ := ComposeK.find?_name hd0
    exact rootOK_specName (h d0 hm)

theorem root_glob {ds : Array (Decl .impure)} (h : RootDs ds) : RootDs (Middle.M4.Glob.globDsP Middle.M4.PB ds) := by
  unfold Middle.M4.Glob.globDsP
  split
  · refine root_map (fun d => ?_) h
    unfold Middle.Glob.gDecl
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · exact h

theorem root_m4Ds {ds : Array (Decl .impure)} (h : RootDs ds) : RootDs (Middle.M4.m4Ds ds) := by
  have h1 : RootDs (Middle.Known.knownDs ds) := root_map (fun d => rfl) h
  have h4 : RootDs (Middle.Dead.deadDs (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB false (Middle.Known.knownDs ds)))) :=
    root_map (fun d => rfl) (root_uncurry true (root_uncurry false h1))
  exact root_glob h4

theorem root_wrapDs {ds : Array (Decl .impure)} (h : RootDs ds) : ∀ d ∈ wrapDs ds, rootOK d.name = true := by
  intro d hd
  simp only [wrapDs, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨d0, hd0, rfl⟩ | ⟨g, hg, rfl⟩
  · exact h d0 hd0
  · exact rootOK_shapeN (lenv := List.nil) (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨g, hg, rfl⟩)))))))

/-- **Every function of the program that the front returns has a name of the front**, without hypotheses on the program of the user. -/
theorem names_m4Ds {lenv : GlobalDeclarations} {t : LBTerm} {out : LcnfProof.PassB.PassBOut} (hout : LcnfProof.PassB.N.passBOut lenv t = .ok out) :
    ∀ d ∈ srcA (Middle.M4.m4Ds out.decls), rootOK d.name = true := by
  have h0 : RootDs out.decls := fun d hd => by
    have := ComposeK.shapeN_wrapDs_passBOut hout (wrapDecl d) (by simp only [wrapDs, List.mem_append, List.mem_map]; exact .inl ⟨d, hd, rfl⟩)
    exact rootOK_shapeN this
  intro d hd
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
  rw [apD_name]
  exact root_wrapDs (root_m4Ds h0) d' hd'

end Middle.Inline.Accept
