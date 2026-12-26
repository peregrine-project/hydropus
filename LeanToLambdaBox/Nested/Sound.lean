import LeanToLambdaBox.Nested.RestoreSigma
import LeanToLambdaBox.Nested.Corr

/-!
# Soundness of the block translation

* `NestMap.WF` and `NestMap.NoAux` are decidable, so they are checked by `decide` on a concrete
  block.
* `corrRec_of_transRec`: the recursor part of `BlockCorr` holds for any translation of the stored
  recursors by `transRec` (σ on types and rules, renaming of the auxiliary recursors and of their
  rules' constructors), as a consequence of `restore_sigma`.
* `corrCtor_of_sigma`: the constructor part of `BlockCorr` follows from the translated constructor
  types being σ of the stored ones (`CorrCtorSigma`), again by `restore_sigma`.
* `elimBlock_sound`: `BlockCorr` for a successful `elimBlock`, from the named hypotheses of
  `ElimSpec` (the properties of the algorithm not proved here, each decidable on a concrete block).
-/

namespace LeanToLambdaBox.Nested

open Lean (Name)

namespace NestMap

variable (ρ : NestMap)

instance (e : X) : Decidable (ρ.NoAux e) := by unfold NoAux; infer_instance

end NestMap

/-! ## Recursors -/

theorem eq_of_mem_zip_self {α : Type} {a b : α} : ∀ {l : List α}, (a, b) ∈ l.zip l → a = b
  | [], h => by simp at h
  | x :: l, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rfl
    · exact eq_of_mem_zip_self h

variable {ρ : NestMap}

theorem restoreRecName_of_mem (hwf : ρ.WF) {p : Name × Name} (hp : p ∈ ρ.recMap) :
    ρ.restoreRecName p.1 = p.2 := by
  simp [NestMap.restoreRecName, find_fst hwf.recNodup hp]

theorem restoreRecName_of_not_mem {n : Name} (h : n ∉ ρ.recMap.map (·.1)) :
    ρ.restoreRecName n = n := by
  simp [NestMap.restoreRecName, find_fst_none h]

theorem restoreCtorName_sigmaCtorName {c a : Name} (h : ρ.sigmaCtorName c = some a) :
    ρ.restoreCtorName a = some c := by
  unfold NestMap.sigmaCtorName at h
  obtain ⟨p, _, hp⟩ := List.exists_of_findSome?_eq_some h
  split at hp
  · rename_i c' hc'
    split at hp
    · cases hp; rename_i he; rw [hc', he]
    · cases hp
  · cases hp

/-- The hypotheses on a stored recursor under which its translation restores to it: its type and
rule right-hand sides mention no auxiliary name, its name is not an auxiliary recursor name, and
for an auxiliary recursor (a name in `recMap`) the constructors of its rules have auxiliary
constructors. -/
structure RecOK (ρ : NestMap) (r : XRec) : Prop where
  type : ρ.NoAux r.type
  rhs : ∀ rl ∈ r.rules, ρ.NoAux rl.rhs
  name : r.name ∉ ρ.recMap.map (·.1)
  ctors : r.name ∈ ρ.recMap.map (·.2) → ∀ rl ∈ r.rules, (ρ.sigmaCtorName rl.ctor).isSome

instance (r : XRec) : Decidable (RecOK ρ r) :=
  decidable_of_iff (ρ.NoAux r.type ∧ (∀ rl ∈ r.rules, ρ.NoAux rl.rhs) ∧
      r.name ∉ ρ.recMap.map (·.1) ∧
      (r.name ∈ ρ.recMap.map (·.2) → ∀ rl ∈ r.rules, (ρ.sigmaCtorName rl.ctor).isSome))
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem transRec_corr (hwf : ρ.WF) (all : List Name) {r : XRec} (hr : RecOK ρ r) :
    let r' := transRec ρ all r
    ρ.restoreRecName r'.name = r.name ∧ ρ.restore r'.type = r.type ∧
      r'.rules.length = r.rules.length ∧
      ∀ p ∈ r'.rules.zip r.rules, ρ.restore p.1.rhs = p.2.rhs ∧
        (if r'.name = r.name then p.1.ctor = p.2.ctor
         else ρ.restoreCtorName p.1.ctor = some p.2.ctor) := by
  intro r'
  have hname : ρ.restoreRecName r'.name = r.name := by
    simp only [r', transRec]
    split
    · rename_i a b hf
      have hm := List.mem_of_find?_eq_some hf
      have := List.find?_some hf
      simp only [beq_iff_eq] at this
      rw [restoreRecName_of_mem hwf hm, this]
    · exact restoreRecName_of_not_mem hr.name
  refine ⟨hname, NestMap.restore_sigma hwf hr.type, by simp [r', transRec], ?_⟩
  intro p hp
  simp only [r', transRec, List.zip_map_left, List.mem_map] at hp
  obtain ⟨⟨rl, rl0⟩, hz, rfl⟩ := hp
  have heq : rl = rl0 := eq_of_mem_zip_self hz
  subst heq
  have hmem : rl ∈ r.rules := (List.of_mem_zip hz).1
  refine ⟨NestMap.restore_sigma hwf (hr.rhs rl hmem), ?_⟩
  simp only [r', transRec]
  split
  · rename_i a b hf
    have hsnd : (a, b).2 = r.name := by
      have := List.find?_some hf; simpa using this
    have hin : r.name ∈ ρ.recMap.map (·.2) :=
      List.mem_map.mpr ⟨(a, b), List.mem_of_find?_eq_some hf, hsnd⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (hr.ctors hin rl hmem)
    by_cases hn : a = r.name
    · exact absurd (List.mem_map.mpr ⟨(a, b), List.mem_of_find?_eq_some hf, hn⟩) hr.name
    · simp only [Prod.map, id, hn, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true, hc',
        Option.getD_some]
      exact restoreCtorName_sigmaCtorName hc'
  · simp

section
variable (env : XEnv) (main : Name) (out : NestOut)

theorem corrRec_of_transRec (hwf : out.rho.WF)
    (hrecs : out.recs = env.recs.map (transRec out.rho (out.types.map (·.name))))
    (hok : ∀ r ∈ env.recs, RecOK out.rho r) : CorrRec env out := by
  refine ⟨by simp [hrecs], fun r hr => ⟨_, hrecs ▸ List.mem_map_of_mem hr, ?_⟩⟩
  exact transRec_corr hwf _ (hok r hr)

theorem corrCtor_of_sigma (hwf : out.rho.WF) (hs : CorrCtorSigma env main out)
    (hna : ∀ c ∈ env.ctors, c.induct ∈ origNames env main → out.rho.NoAux c.type) :
    CorrCtor env main out := by
  intro c hc hi
  obtain ⟨c', hc', hn, ht⟩ := hs c hc hi
  exact ⟨c', hc', hn, by rw [ht, NestMap.restore_sigma hwf (hna c hc hi)]⟩

/-- Conditions on the input: the stored constructor types of the block and the stored recursors
mention no auxiliary name of the computed map, and the stored auxiliary recursors' rules name
constructors of nested occurrences. -/
structure InputOK : Prop where
  ctorNoAux : ∀ c ∈ env.ctors, c.induct ∈ origNames env main → out.rho.NoAux c.type
  recOK : ∀ r ∈ env.recs, RecOK out.rho r

/-- The properties of the algorithm `elimBlock` that `BlockCorr` needs and that are not proved
here for all inputs: they are the open steps of `elimBlock_sound`, each decidable, and checked by
`decide` on the test blocks (`LeanToLambdaBox/Nested/Test.lean`). -/
structure ElimSpec : Prop where
  /-- The output is a mutual block without nesting. -/
  ind : CorrInd env main out
  /-- The original types come first, unchanged. -/
  orig : CorrOrig env main out
  /-- The queue computes σ with the final map on the original constructors. -/
  ctorSigma : CorrCtorSigma env main out
  /-- The auxiliary constructors are the copied ones. -/
  auxCtor : CorrAuxCtor env out
  /-- The map is well formed. -/
  wf : out.rho.WF
  /-- The recursors are the stored ones translated by `transRec`. -/
  recs : out.recs = env.recs.map (transRec out.rho (out.types.map (·.name)))

instance : Decidable (InputOK env main out) :=
  decidable_of_iff ((∀ c ∈ env.ctors, c.induct ∈ origNames env main → out.rho.NoAux c.type) ∧
      ∀ r ∈ env.recs, RecOK out.rho r)
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

instance : Decidable (ElimSpec env main out) :=
  decidable_of_iff (CorrInd env main out ∧ CorrOrig env main out ∧ CorrCtorSigma env main out ∧
      CorrAuxCtor env out ∧ out.rho.WF ∧
      out.recs = env.recs.map (transRec out.rho (out.types.map (·.name))))
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- `BlockCorr` from the open steps and the input conditions; the constructor and recursor
components are derived from `restore_sigma`. -/
theorem blockCorr_of_spec (hspec : ElimSpec env main out) (hin : InputOK env main out) :
    BlockCorr env main out where
  ind := hspec.ind
  orig := hspec.orig
  ctor := corrCtor_of_sigma env main out hspec.wf hspec.ctorSigma hin.ctorNoAux
  ctorSigma := hspec.ctorSigma
  auxCtor := hspec.auxCtor
  recs := corrRec_of_transRec env out hspec.wf hspec.recs hin.recOK

/-- **Soundness of σ on blocks** (`nestElim_sound` restricted to blocks): a successful elimination
satisfies the block correspondence, given the open steps `ElimSpec` and the input conditions
`InputOK`. The hypothesis `_h` is not used by the proof: every property of the algorithm it needs
is a field of `ElimSpec`; discharging those fields from `_h` is the remaining step. -/
theorem elimBlock_sound (_h : elimBlock env main = .ok out) (hspec : ElimSpec env main out)
    (hin : InputOK env main out) : BlockCorr env main out :=
  blockCorr_of_spec env main out hspec hin

end

end LeanToLambdaBox.Nested
