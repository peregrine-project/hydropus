import Middle.FrontProg.EnvLit.Basic
import Middle.FrontProg.EnvLit.Split

/-!
# Checkpoints of `buildEnv`: a run from a literal of the previous run's result

A kernel run of `buildEnv` on all of `divS` (178 declarations) exceeds the memory
limit; `buildEnv_itemsOn` (`Split.lean`) factors `buildEnv` through an
older part. Here the pieces that let a run start from a *printed* checkpoint:

* `progEnv_B_none`: the name table of a `ProgEnv P` is `none` outside the names of `P`
  (`findDecl P n = none`), so it is determined by its values on those names;
* `CLit`, `CLit.B`: a checkpoint literal (signature, environment, and the name table as an
  association list on the names of the program);
* `cMatch g L`: the Boolean comparison of a computed `g : GEnv P` with a literal (signature by
  `DecidableEq`, environment by `envEqB`, table on the names of `P` by `DecidableEq`, and every key
  of the table a name of `P`); `cMatch_sound`: equal data;
* `CLit.genv`: the `GEnv P` with the literal's data, its proofs `henv`, `hwf` transported from a
  run that matched (`GEnv.eq_cLit`: it is that run's result, by `genv_ext`);
* `buildOnItems_of_cLit`: a run over the items `L` from the literal checkpoint computes what the
  run from the previous result computes; `buildEnv_of_checkpoint`: the run on the older part, its
  match against `L₀`, and the run over the items from `L₀`'s `GEnv` give `buildEnv` on the whole.

Counterpart: none.
-/

namespace Middle.FrontProg.EnvLit

open Lean Metalean EraseProof EraseProof.ProgModel.Gen

/-! ## The name table of a `ProgEnv` is supported on the program's names -/

theorem findDecl_cons_none {ci : ConstantInfo} {P : List ConstantInfo} {n : Name}
    (h : findDecl (ci :: P) n = none) : ci.name ≠ n ∧ findDecl P n = none := by
  unfold findDecl at h ⊢
  simp only [List.find?_cons] at h
  split at h
  · cases h
  · rename_i hc
    exact ⟨fun e => by simp [e] at hc, h⟩

theorem findDecl_append_none {Q P : List ConstantInfo} {n : Name}
    (h : findDecl (Q ++ P) n = none) : (∀ ci ∈ Q, ci.name ≠ n) ∧ findDecl P n = none := by
  unfold findDecl at h ⊢
  rw [List.find?_append] at h
  cases hQ : Q.find? (·.name == n) with
  | some c => rw [hQ] at h; cases h
  | none =>
    rw [hQ] at h
    refine ⟨fun ci hci e => ?_, by simpa using h⟩
    have := List.find?_eq_none.mp hQ ci hci
    simp [e] at this

/-- **The name table of `ProgEnv P` is `none` outside the names of `P`.** -/
theorem progEnv_B_none {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ}
    (h : ProgEnv P ζ E B) : ∀ n, findDecl P n = none → B n = none := by
  induction h with
  | nil => intro _ _; rfl
  | «axiom» _ _ _ _ _ ih | defn _ _ _ _ _ _ _ ih | thm _ _ _ _ _ _ _ ih
  | «opaque» _ _ _ _ _ _ _ _ ih =>
    intro n hn
    obtain ⟨hne, hP⟩ := findDecl_cons_none hn
    simp only [Binds.set, Binds.wk]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hne (by rw [e]; rfl))), ih n hP]
    rfl
  | induct _ _ _ _ hext _ _ ih =>
    intro n hn
    obtain ⟨hne, hP⟩ := findDecl_append_none hn
    rw [hext n (by
      intro hm
      obtain ⟨ci, hci, e⟩ := List.mem_map.mp hm
      exact hne ci hci e)]
    simp only [Binds.wk]
    rw [ih n hP]
    rfl
  | quot _ _ _ _ _ hext _ ih =>
    intro n hn
    obtain ⟨hne, hP⟩ := findDecl_append_none hn
    rw [hext n (by
      intro hm
      obtain ⟨q, hq, e⟩ := List.mem_map.mp hm
      exact hne (.quotInfo q) (List.mem_map.mpr ⟨q, List.mem_reverse.mpr hq, rfl⟩)
        (by rw [← e]; rfl))]
    simp only [Binds.wk]
    rw [ih n hP]
    rfl

/-! ## Checkpoint literals -/

/-- **A checkpoint literal**: the data of a `GEnv`, with the name table as an association list
on the names of the program. -/
structure CLit where
  ζ : Sigs
  E : Env ζ
  tab : List (Name × MBinding ζ)

/-- The name table of a literal. -/
def CLit.B (L : CLit) : Binds L.ζ := fun n => L.tab.lookup n

/-- The names of a program. -/
def namesOf (P : List ConstantInfo) : List Name := P.map (·.name)

theorem findDecl_none_of_not_mem {P : List ConstantInfo} {n : Name} (h : n ∉ namesOf P) :
    findDecl P n = none := by
  unfold findDecl
  apply List.find?_eq_none.mpr
  intro ci hci
  simp only [beq_iff_eq]
  intro e
  exact h (List.mem_map.mpr ⟨ci, hci, e⟩)

/-- **The comparison of a computed `GEnv` with a checkpoint literal**: the signatures by
`DecidableEq`, the environments by `envEqB`, the name tables on the names of the program by
`DecidableEq`, and every key of the literal's table a name of the program. -/
def cMatch {P : List ConstantInfo} (g : GEnv P) (L : CLit) : Bool :=
  if h : L.ζ = g.ζ then
    envEqB g.E (h ▸ L.E) &&
      ((namesOf P).all fun n => decide (g.B n = (h ▸ L.B) n)) &&
      L.tab.all fun p => (namesOf P).contains p.1
  else false

theorem lookup_none_of_keys {ζ : Sigs} {tab : List (Name × MBinding ζ)} {N : List Name} {n : Name}
    (hk : (tab.all fun p => N.contains p.1) = true) (hn : n ∉ N) : tab.lookup n = none := by
  induction tab with
  | nil => rfl
  | cons p tab ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hk
    grind

/-- **Soundness of `cMatch`**: the computed `GEnv` has the literal's data. -/
theorem cMatch_sound {P : List ConstantInfo} {g : GEnv P} {L : CLit} (hm : cMatch g L = true) :
    ∃ h : L.ζ = g.ζ, g.E = h ▸ L.E ∧ g.B = h ▸ L.B := by
  obtain ⟨ζg, Eg, Bg, henv, hwf⟩ := g
  obtain ⟨ζL, EL, tabL⟩ := L
  unfold cMatch at hm
  simp only at hm
  split at hm
  · rename_i hz
    subst hz
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨hE, hB⟩, hk⟩ := hm
    refine ⟨rfl, envEqB_sound _ _ hE, ?_⟩
    funext n
    by_cases hn : n ∈ namesOf P
    · exact hB n hn
    · show Bg n = tabL.lookup n
      rw [progEnv_B_none henv n (findDecl_none_of_not_mem hn)]
      exact (lookup_none_of_keys (by simpa [List.all_eq_true] using hk) hn).symm
  · cases hm

/-- The proofs of a `GEnv` with the literal's data, from a run that matched it. -/
theorem cLit_props {P : List ConstantInfo} {g : GEnv P} {L : CLit} (hm : cMatch g L = true) :
    ProgEnv P L.ζ L.E L.B ∧ EnvWF L.E := by
  obtain ⟨h, hE, hB⟩ := cMatch_sound hm
  obtain ⟨ζg, Eg, Bg, henv, hwf⟩ := g
  obtain ⟨ζL, EL, tabL⟩ := L
  simp only at h hE hB
  subst h
  subst hE
  simp only at hB
  rw [← hB]
  exact ⟨henv, hwf⟩

/-- **The `GEnv` of a checkpoint literal**, its proofs given (from `cLit_props`). -/
def CLit.genv {P : List ConstantInfo} (L : CLit) (h : ProgEnv P L.ζ L.E L.B ∧ EnvWF L.E) :
    GEnv P :=
  ⟨L.ζ, L.E, L.B, h.1, h.2⟩

/-- A run that matched a literal computed the literal's `GEnv`. -/
theorem GEnv.eq_cLit {P : List ConstantInfo} {g : GEnv P} {L : CLit} (hm : cMatch g L = true)
    (h : ProgEnv P L.ζ L.E L.B ∧ EnvWF L.E) : g = L.genv h := by
  obtain ⟨hz, hE, hB⟩ := cMatch_sound hm
  refine genv_ext hz.symm ?_ ?_
  · rw [hE]; show HEq (hz ▸ L.E) L.E; exact (eqRec_heq hz L.E)
  · rw [hB]; show HEq (hz ▸ L.B) L.B; exact (eqRec_heq hz L.B)

/-! ## Runs from a checkpoint -/

theorem except_map_ok {α β ε : Type} {f : α → β} {x : Except ε α} {b : β}
    (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  rcases x with e | a
  · cases h
  · exact ⟨a, rfl, by simpa [Except.map] using h⟩

/-- **A run over the items from a checkpoint literal** computes what the run from the matched
result computes. -/
theorem buildOnItems_of_cLit {k tk : Nat} {P' : List ConstantInfo} {g : GEnv P'} {L₀ : CLit}
    (hm : cMatch g L₀ = true) (h : ProgEnv P' L₀.ζ L₀.E L₀.B ∧ EnvWF L₀.E) (L : List Item) :
    buildOnItems k tk g L = buildOnItems k tk (L₀.genv h) L := by
  rw [GEnv.eq_cLit hm h]

/-- **`buildEnv` through a checkpoint**: the run on the older part `P'` matched the literal `L₀`,
and the run over the items `L` from `L₀`'s `GEnv` succeeded; then `buildEnv` on the whole
succeeds with that result. -/
theorem buildEnv_of_checkpoint {k tk f : Nat} {P' : List ConstantInfo} {L : List Item}
    {L₀ : CLit} {g : GEnv P'} (hA : buildEnv k tk f P' = .ok g) (hm : cMatch g L₀ = true)
    (h : ProgEnv P' L₀.ζ L₀.E L₀.B ∧ EnvWF L₀.E) {g' : GEnv (itemsOn P' L)}
    (hB : buildOnItems k tk (L₀.genv h) L = .ok g') :
    buildEnv k tk (L.length + f) (itemsOn P' L) = .ok g' := by
  rw [buildEnv_itemsOn k tk f L, hA]
  simp only
  rw [buildOnItems_of_cLit hm h L]
  exact hB

/-- **One checkpoint step in the form of the kernel runs**: from `buildEnv` on `P'` with result
matching `L₀` and a run over `L` from `L₀`'s `GEnv` whose result matches `L₁`, `buildEnv` on the
whole succeeds with a result matching `L₁`. -/
theorem checkpoint_step {k tk f : Nat} {P' : List ConstantInfo} {L : List Item}
    {L₀ L₁ : CLit} {g : GEnv P'} (hA : buildEnv k tk f P' = .ok g) (hm : cMatch g L₀ = true)
    (h : ProgEnv P' L₀.ζ L₀.E L₀.B ∧ EnvWF L₀.E)
    (hrun : (buildOnItems k tk (L₀.genv h) L).map (cMatch · L₁) = .ok true) :
    ∃ g' : GEnv (itemsOn P' L), buildEnv k tk (L.length + f) (itemsOn P' L) = .ok g' ∧
      cMatch g' L₁ = true := by
  obtain ⟨g', hB, hm'⟩ := except_map_ok hrun
  exact ⟨g', buildEnv_of_checkpoint hA hm h hB, hm'⟩

end Middle.FrontProg.EnvLit
