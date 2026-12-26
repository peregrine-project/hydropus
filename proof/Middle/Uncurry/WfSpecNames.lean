import Middle.Uncurry.Wf

/-!
# The name check after specialization (P3)

`namesP2_spec`: the code generator's name check `namesP2` of `uncurryDsP PB true ds` is the name check of
the source's declarations together with the names `specName g₂` of the table's entries
(`specNameDs`). The check reads the names only (`Known.Wf.namesP2_nm`), and it does not depend on
their order (`namesP2_perm`); the table's entries name declarations of the program
(`validEntry`), so `specDecls` names exactly `specName g₂` for each entry. Hence
`specNamesB ds := namesP2 (wrapDs ds ++ specNameDs ds)` is a decidable condition on the names of
the source that is equivalent to the name conjunct of `WfPure` for the output
(`namesP2_spec_iff`).

Counterpart: CompCert's global environments allocate a fresh identifier for every symbol
(CompCert's `Genv.add_globals`), so no name condition arises there.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (nmDecl namesP2_nm)

namespace Middle.Uncurry.WfS

open Middle.Uncurry Middle.M4.Uncurry

/-- `namesP2` does not depend on the order of the declarations. -/
theorem namesP2_perm {l₁ l₂ : List (Decl .impure)} (h : l₁.Perm l₂) :
    namesP2 l₁ = namesP2 l₂ := by
  have hn : ∀ (f g : Decl .impure → String),
      ((l₁.map f ++ l₁.map g).Nodup ↔ (l₂.map f ++ l₂.map g).Nodup) :=
    fun f g => ((h.map f).append (h.map g)).nodup_iff
  have ha : ∀ (p : Decl .impure → Bool), l₁.all p = l₂.all p := fun p => by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun H x hx => H x (h.mem_iff.mpr hx), fun H x hx => H x (h.mem_iff.mp hx)⟩
  simp only [namesP2, namesB2, ha, hn]

/-- The declarations named as the specialized globals of the table. -/
def specNameDs (ds : Array (Decl .impure)) : List (Decl .impure) :=
  (stabOfP Middle.M4.PB true ds).map fun e => nmDecl (specName e.1)

/-- **The name condition of P3**: the names of the source and of the specialized globals pass
the code generator's name check. -/
def specNamesB (ds : Array (Decl .impure)) : Bool := namesP2 (wrapDs ds ++ specNameDs ds)

theorem name_wrapDecl_trDecl (P : LcnfProof.Impure.IProg) (S : STab) (d : Decl .impure) :
    (wrapDecl (trDecl P S d)).name = d.name := by
  cases hv : d.value <;> simp [wrapDecl, trDecl, hv]

theorem name_specDecl0 (d : Decl .impure) (i : Nat) (h : Name) :
    (specDecl0 d i h).name = specName d.name := by
  cases hv : d.value <;> simp [specDecl0, hv]

/-- The entries of the table name declarations of the program. -/
theorem stab_decl {ds : Array (Decl .impure)} {e : Name × Nat × Name}
    (he : e ∈ stabOfP Middle.M4.PB true ds) :
    ∃ d, (Middle.M4.progP Middle.M4.PB ds).decl? e.1 = some d ∧ d.name = e.1 := by
  simp only [stabOfP, ↓reduceIte, List.mem_filter] at he
  obtain ⟨g₂, i, h⟩ := e
  have hv := he.2
  simp only [validEntry] at hv
  split at hv
  · rename_i d hd
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    exact ⟨d, hd, hv.2⟩
  · cases hv

theorem specDecls_names (ds : Array (Decl .impure)) :
    ((specDecls (Middle.M4.progP Middle.M4.PB ds) (stabOfP Middle.M4.PB true ds)).map
        (fun d => nmDecl (wrapDecl (trDecl (Middle.M4.progP Middle.M4.PB ds)
          (stabOfP Middle.M4.PB true ds) d)).name)) = specNameDs ds := by
  unfold specDecls specNameDs
  generalize hS : stabOfP Middle.M4.PB true ds = S
  have hmem : ∀ e ∈ S, ∃ d, (Middle.M4.progP Middle.M4.PB ds).decl? e.1 = some d ∧ d.name = e.1 :=
    fun e he => stab_decl (hS ▸ he)
  clear hS
  induction S with
  | nil => rfl
  | cons e S ih =>
    obtain ⟨d, hd, hn⟩ := hmem e (List.mem_cons_self ..)
    obtain ⟨g₂, i, h⟩ := e
    simp only [List.filterMap_cons, hd, Option.map_some, List.map_cons, name_wrapDecl_trDecl,
      name_specDecl0, hn]
    congr 1
    have := ih (fun e he => hmem e (List.mem_cons_of_mem _ he))
    simpa [name_wrapDecl_trDecl] using this

/-- **The name conjunct of `WfPure` after specialization.** -/
theorem namesP2_spec (ds : Array (Decl .impure)) :
    namesP2 (wrapDs (uncurryDsP Middle.M4.PB true ds)) = specNamesB ds := by
  unfold specNamesB
  rw [namesP2_nm, namesP2_nm (wrapDs ds ++ specNameDs ds)]
  apply namesP2_perm
  have e1 : (wrapDs (uncurryDsP Middle.M4.PB true ds)).map (fun d => nmDecl d.name) =
      (ds.toList.map fun d => nmDecl d.name) ++ specNameDs ds ++
        (goodW.map wrapper).map (fun d => nmDecl d.name) := by
    rw [← specDecls_names]
    simp [uncurryDsP, wrapDs, List.map_map, Function.comp_def, name_wrapDecl_trDecl]
  have e2 : (wrapDs ds ++ specNameDs ds).map (fun d => nmDecl d.name) =
      (ds.toList.map fun d => nmDecl d.name) ++
        (goodW.map wrapper).map (fun d => nmDecl d.name) ++ specNameDs ds := by
    have : (specNameDs ds).map (fun d => nmDecl d.name) = specNameDs ds := by
      simp [specNameDs, nmDecl, LcnfProof.PassB.mkDecl, List.map_map, Function.comp_def]
    have hw : ∀ a : Decl .impure, (wrapDecl a).name = a.name := fun a => by
      cases hv : a.value <;> simp [wrapDecl, hv]
    simp [wrapDs, List.map_map, Function.comp_def, this, hw]
  rw [e1, e2, List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem namesP2_spec_iff (ds : Array (Decl .impure)) :
    namesP2 (wrapDs (uncurryDsP Middle.M4.PB true ds)) = true ↔ specNamesB ds = true := by
  rw [namesP2_spec]

end Middle.Uncurry.WfS
