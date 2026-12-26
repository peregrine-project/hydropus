import LcnfProof.Nest.Sim

/-!
# Value correspondence of the nested-to-mutual pass

σ maps first-order values of `P` to first-order values of `P'` (`firstOrder_sigma`), and their
structural erasures agree up to the renaming `renameLB ρ.lb` of λ□ inductives
(`foErase_sigma`): an auxiliary λ□ inductive of `P'` is renamed to its container, a member of a
translated block to the member of the source block, constructor indices unchanged, and the `np'`
parameter arguments of `P'` (`Aux.cons h t` has the block's parameters) are replaced by the `np`
boxes of `P` (`List.cons □ h t`).

Direction. The renaming acts on the erasure of the translated value. The opposite direction
(container to auxiliary inductive) is not a function of λ□ terms: `List.cons □ h t` is the erasure
of `List.cons` at a type of trees and at `Nat` alike, and only the former is translated.

The environment facts the proofs use are the fields of `ValueCorr`: σ of a saturated constructor
spine of `P` is a saturated constructor spine of `P'` with the same index and number of fields,
whose parameters are type atoms; propositional and never-zero sorts are preserved; the λ□
inductives correspond under `ρ.lb`; σ maps atom spines to atom spines.
-/

open Lean Erasure
open LeanToLambdaBox.Nested

namespace EraseProof.Nest

/-- The renaming of λ□ inductives on structural erasures of values, with the renamed arguments
`acc` already peeled off the spine. -/
def renameLB (lb : InductiveId → Option (InductiveId × Nat × Nat)) : LBTerm → List LBTerm → LBTerm
  | .app f a, acc => renameLB lb f (renameLB lb a [] :: acc)
  | .construct iid c [], acc =>
    match lb iid with
    | some (iid0, np', np) => mkApps (.construct iid0 c []) (List.replicate np .box ++ acc.drop np')
    | none => mkApps (.construct iid c []) acc
  | e, acc => mkApps e acc

theorem renameLB_mkApps (lb : InductiveId → Option (InductiveId × Nat × Nat)) :
    ∀ (as : List LBTerm) (f : LBTerm) (acc : List LBTerm),
      renameLB lb (mkApps f as) acc = renameLB lb f (as.map (renameLB lb · []) ++ acc)
  | [], _, _ => rfl
  | a :: as, f, acc => by
    rw [mkApps, renameLB_mkApps lb as (.app f a) acc, List.map_cons, renameLB]
    rfl

/-- The environment facts of the value correspondence, on the values satisfying a guard `G`
(closed under the fields of guarded constructor values). -/
structure ValueCorr (ρ : Rho) (σ σ' : EvalEnv) (G : Expr → Prop) : Prop where
  /-- σ of a saturated constructor spine of `P` is a saturated constructor spine of `P'`: its
  parameters `As` are type atoms, its fields are σ of the fields, the index and the number of
  fields are those of the source constructor, the sorts correspond and the λ□ inductives
  correspond under `ρ.lb`. -/
  ctor : ∀ {c us cv} {as : List Expr}, G (mkAppN (.const c us) as.toArray) →
    findDecl σ.decls c = some (.ctorInfo cv) → as.length = cv.numParams + cv.numFields →
    ∃ c' us' cv' As, ρ.sigma (mkAppN (.const c us) as.toArray) =
        mkAppN (.const c' us') (As ++ (as.drop cv.numParams).map ρ.sigma).toArray ∧
      findDecl σ'.decls c' = some (.ctorInfo cv') ∧ cv'.numParams = As.length ∧
      cv'.numFields = cv.numFields ∧ cv'.cidx = cv.cidx ∧ (∀ A ∈ As, AtomSpine σ' A) ∧
      σ'.propInd cv'.induct = σ.propInd cv.induct ∧
      (∀ iv n u, findDecl σ.decls cv.induct = some (.inductInfo iv) →
        arityShape iv.type = some (n, u) → u.isNeverZero = true →
        ∃ iv' n' u', findDecl σ'.decls cv'.induct = some (.inductInfo iv') ∧
          arityShape iv'.type = some (n', u') ∧ u'.isNeverZero = true) ∧
      (∀ iid, IndIdOf σ cv.induct = some iid →
        ∃ iid', IndIdOf σ' cv'.induct = some iid' ∧
          (ρ.lb iid' = some (iid, cv'.numParams, cv.numParams) ∨
            (ρ.lb iid' = none ∧ iid' = iid ∧ cv'.numParams = cv.numParams))) ∧
      (IndIdOf σ cv.induct = none → IndIdOf σ' cv'.induct = none) ∧
      (∀ a ∈ as.drop cv.numParams, G a)
  /-- The parameters of a first-order constructor value of `P` erase to `□` (they are types). -/
  params : ∀ {c us cv} {as : List Expr}, G (mkAppN (.const c us) as.toArray) →
    findDecl σ.decls c = some (.ctorInfo cv) →
    as.length = cv.numParams + cv.numFields → (∀ a ∈ as, FirstOrderValue σ a) →
    ∀ a ∈ as.take cv.numParams, foErase σ a [] = .box
  /-- σ maps atom spines to atom spines. -/
  atom : ∀ {e}, G e → AtomSpine σ e → AtomSpine σ' (ρ.sigma e)

section

variable {ρ : Rho} {σ σ' : EvalEnv} {G : Expr → Prop}

theorem firstOrder_sigma (H : ValueCorr ρ σ σ' G) {v : Expr} (h : FirstOrderValue σ v)
    (hG : G v) : FirstOrderValue σ' (ρ.sigma v) := by
  induction h with
  | @ctor c us as cv iv n u hc hiv har hnz hlen _ ih =>
    obtain ⟨c', us', cv', As, he, hc', hnp, hnf, -, hA, -, hsort, -, -, hGs⟩ :=
      H.ctor (us := us) hG hc hlen
    obtain ⟨iv', n', u', hiv', har', hnz'⟩ := hsort iv n u hiv har hnz
    rw [he]
    refine .ctor hc' hiv' har' hnz' ?_ ?_
    · simp only [List.length_append, List.length_map, List.length_drop, hnp, hnf, hlen]; omega
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact .atom (hA a ha)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact ih b (List.mem_of_mem_drop hb) (hGs b hb)
  | @proof c us as cv hc hp hlen =>
    obtain ⟨c', us', cv', As, he, hc', hnp, hnf, -, -, hprop, -⟩ := H.ctor (us := us) hG hc hlen
    rw [he]
    refine .proof hc' (by rw [hprop, hp]) ?_
    simp only [List.length_append, List.length_map, List.length_drop, hnp, hnf, hlen]; omega
  | atom h => exact .atom (H.atom hG h)

theorem foErase_sigma (H : ValueCorr ρ σ σ' G) {v : Expr} (h : FirstOrderValue σ v) (hG : G v) :
    renameLB ρ.lb (foErase σ' (ρ.sigma v) []) [] = foErase σ v [] := by
  induction h with
  | @ctor c us as cv iv n u hc hiv har hnz hlen hall ih =>
    obtain ⟨c', us', cv', As, he, hc', hnp, hnf, hcidx, hA, hprop, -, hid, hidn, hGs⟩ :=
      H.ctor (us := us) hG hc hlen
    rw [he, mkAppN_toArray, foErase_foldl, List.append_nil, foErase, hc',
      mkAppN_toArray, foErase_foldl, List.append_nil, foErase, hc]
    simp only [hprop]
    cases hpi : σ.propInd cv.induct
    · simp only [Bool.false_eq_true, ite_false]
      cases hI : IndIdOf σ cv.induct with
      | none =>
        rw [hidn hI]
        rfl
      | some iid =>
        obtain ⟨iid', hI', hlb⟩ := hid iid hI
        simp only [hI']
        have hp := H.params hG hc hlen hall
        have hpar : (as.take cv.numParams).map (foErase σ · []) =
            List.replicate cv.numParams .box := by
          apply List.ext_getElem
          · simp [List.length_take, hlen]
          · intro i h1 h2
            simp only [List.getElem_replicate, List.getElem_map]
            exact hp _ (List.getElem_mem _)
        have hAs : As.map (fun x => renameLB ρ.lb (foErase σ' x []) []) =
            List.replicate As.length .box := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_replicate, List.getElem_map]
            rw [foErase_atomSpine (hA _ (List.getElem_mem _))]
            rfl
        have hfs : (as.drop cv.numParams).map
            (fun x => renameLB ρ.lb (foErase σ' (ρ.sigma x) []) []) =
            (as.drop cv.numParams).map (foErase σ · []) := by
          apply List.map_congr_left
          intro a ha
          exact ih a (List.mem_of_mem_drop ha) (hGs a ha)
        have hsrc : as.map (foErase σ · []) =
            List.replicate cv.numParams .box ++ (as.drop cv.numParams).map (foErase σ · []) := by
          conv => lhs; rw [← List.take_append_drop cv.numParams as]
          rw [List.map_append, hpar]
        rw [renameLB_mkApps, renameLB]
        rw [hsrc, hcidx]
        rcases hlb with hlb | ⟨hlb, rfl, hnp'⟩
        · rw [hlb]
          simp only [List.append_nil, List.map_append, List.map_map]
          rw [List.drop_append_of_le_length (by simp [hnp]),
            List.drop_eq_nil_of_le (by simp [hnp]), List.nil_append]
          congr 2
        · rw [hlb]
          simp only [List.append_nil, List.map_append, List.map_map]
          have h1 : List.map ((fun x => renameLB ρ.lb x []) ∘ fun x => foErase σ' x []) As =
              List.replicate cv.numParams .box := by
            rw [← hnp', hnp]; simpa [Function.comp_def] using hAs
          rw [h1]
          congr 2
    · simp only [ite_true]
      rfl
  | @proof c us as cv hc hp hlen =>
    obtain ⟨c', us', cv', As, he, hc', -, -, -, -, hprop, -⟩ := H.ctor (us := us) hG hc hlen
    rw [he, mkAppN_toArray, foErase_foldl, List.append_nil, foErase, hc',
      mkAppN_toArray, foErase_foldl, List.append_nil, foErase, hc]
    simp only [hprop, hp, ite_true]
    rfl
  | atom h =>
    rw [foErase_atomSpine (H.atom hG h), foErase_atomSpine h]
    rfl

end

/-! ## The renaming of a run -/

/-- The inductives of `P'` that σ renames, with their source inductives: each member `T` of a
translated block (to itself) and each auxiliary type `a` of a key `J.{us} Ds` (to the container
`J`). -/
def lbPairs (S : Spec) : List (Name × Name) :=
  S.blocks.flatMap fun b =>
    b.typeNames.map (fun T => (T, T)) ++
      b.out.rho.aux.filterMap fun p => (BlockInfo.keyParts p.1).map fun q => (p.2, q.1)

/-- The renaming of λ□ inductives of a run: the λ□ inductive of `a` in `P'` to that of its source
inductive in `P`, with the numbers of parameters. -/
def lbOf (S : Spec) (σ σ' : EvalEnv) (iid : InductiveId) : Option (InductiveId × Nat × Nat) :=
  (lbPairs S).findSome? fun (a, J) =>
    match IndIdOf σ' a, IndIdOf σ J, findDecl σ'.decls a, findDecl σ.decls J with
    | some i', some i, some (.inductInfo v'), some (.inductInfo v) =>
      if i'.mutualBlockName == iid.mutualBlockName && i'.idx == iid.idx then
        some (i, v'.numParams, v.numParams)
      else none
    | _, _, _, _ => none

/-- The run's `Rho`. -/
def Rho.ofSpec (S : Spec) (σ σ' : EvalEnv) : Rho := ⟨S, lbOf S σ σ'⟩

/-- The conversion premise of `P`: the pull-back of that of `P'`. -/
abbrev Rho.pull (ρ : Rho) (C' : Expr → Expr → Prop) : Expr → Expr → Prop := pullConv ρ C'

end EraseProof.Nest
