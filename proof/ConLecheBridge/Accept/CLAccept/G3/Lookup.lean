import EraseProof.Bridge.WkEnv


/-!
# A definition's stored type in a model of the program

`ProgEnv.lookup_defType`: in a model of a program (`EraseProof.ProgEnv`), a definition of the
program is bound to a Metalean `def` whose stored type is the translation of its type (the
companion of lean-to-lambdabox's `ProgEnv.lookup_def`, which gives the value). A step toward
deriving the composites' `he`/`hty` from the program.
-/

namespace EraseProof

open Lean
open Metalean (Sigs Sig Env Entry Head)

section OneEntry
variable {ζ : Sigs} {sig : Sig} {E : Env ζ} {ent : Entry ζ sig}

/-- A constant's stored type after one new entry. -/
theorem get_there_constType {k : Metalean.ConstKind} {nl : Nat} (η : Head ζ (.const k nl)) :
    ((E.snoc ent).get (η.map wkS)).constType = (E.get η).constType.map wkS := by
  show ((E.get η).map wkS).constType = _
  generalize E.get η = x
  cases x <;> rfl

end OneEntry

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- **A definition's stored type is the translation of its type.** -/
theorem ProgEnv.lookup_defType {c : Name} {v : DefinitionVal} (h : ProgEnv P ζ E B)
    (hc : findDecl P c = some (.defnInfo v)) :
    ∃ η : Head ζ (.const .def v.levelParams.length), B c = some (.const η) ∧
      TrM E B v.levelParams .nil List.nil v.type (E.get η).constType := by
  induction h with
  | nil => simp [findDecl] at hc
  | @«axiom» _ _ _ _ v' _ hP hfr _ _ _ ih | @thm _ _ _ _ v' _ hP hfr _ _ _ _ _ ih
  | @«opaque» _ _ _ _ v' _ _ hP hfr _ _ _ _ _ _ ih =>
    rw [findDecl_cons] at hc
    split at hc
    · cases hc
    · obtain ⟨η, hB, htr⟩ := ih hc
      refine ⟨η.map wkS, by rw [set_wk_ne (Ne.symm ‹_›), hB]; rfl, ?_⟩
      rw [get_there_constType]
      exact TrM.wkEnv (hP.set_ext hfr _) htr
  | @defn _ _ _ _ v' _ e hP hfr _ _ _ hv _ ih =>
    rw [findDecl_cons] at hc
    split at hc
    · rename_i hn
      cases hc
      refine ⟨.here, ?_, TrM.wkEnv (hP.set_ext hfr _) hv⟩
      have hc' : c = v.name := hn.symm
      simp [Binds.set, hc']
    · obtain ⟨η, hB, htr⟩ := ih hc
      refine ⟨η.map wkS, by rw [set_wk_ne (Ne.symm ‹_›), hB]; rfl, ?_⟩
      rw [get_there_constType]
      exact TrM.wkEnv (hP.set_ext hfr _) htr
  | @induct _ _ _ _ ι _ _ _ Is Cs Rs _ hP _ hfr _ hext _ _ ih =>
    rw [findDecl_append] at hc
    cases hd : findDecl (IndBlock.decls Is Cs Rs) c with
    | some ci =>
      rw [hd] at hc
      cases hc
      obtain ⟨hm, -⟩ := findDecl_eq_some hd
      rcases IndBlock.mem_decls hm with ⟨s, hs⟩ | ⟨s, k, hs⟩ | ⟨s, hs⟩ <;> cases hs
    | none =>
      rw [hd] at hc
      simp only [Option.none_or] at hc
      obtain ⟨η, hB, htr⟩ := ih hc
      have hnot : c ∉ (IndBlock.decls Is Cs Rs).map (·.name) := not_mem_of_findDecl_none hd
      refine ⟨η.map wkS, by rw [hext c hnot, Binds.wk, hB]; rfl, ?_⟩
      rw [get_there_constType]
      exact TrM.wkEnv (hP.ext_ext hfr hext) htr
  | @quot _ _ _ _ _ qs _ hP _ _ hfr _ hext _ ih =>
    rw [findDecl_append] at hc
    cases hd : findDecl (qs.reverse.map ConstantInfo.quotInfo) c with
    | some ci =>
      obtain ⟨hm, -⟩ := findDecl_eq_some hd
      rw [hd] at hc
      cases hc
      simp at hm
    | none =>
      rw [hd] at hc
      simp only [Option.none_or] at hc
      obtain ⟨η, hB, htr⟩ := ih hc
      have hnot := not_mem_of_findDecl_none hd
      rw [quot_names_reverse, List.mem_reverse] at hnot
      refine ⟨η.map wkS, by rw [hext c hnot, Binds.wk, hB]; rfl, ?_⟩
      rw [get_there_constType]
      exact TrM.wkEnv (hP.ext_ext (decls := qs.map .quotInfo)
        (fun ci hci => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hci; exact hfr q hq)
        (by rw [List.map_map]; exact hext)) htr

end EraseProof
