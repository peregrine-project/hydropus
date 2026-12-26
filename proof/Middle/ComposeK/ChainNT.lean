import Middle.ComposeK.CallsP
import Middle.M4.GlobP
import Middle.M4.UncurryP
import Middle.M4.WfChain

/-!
# No call of `getObjTagNat` through P1–P5

`getObjTagNat` is the only builtin of `specPrims` that is neither in `goodW` nor refused by
`wcheck` (`specPrims_gap`). `NoTagDs ds`: no `fap`/`pap` in the bodies of `ds` has the
target `getObjTagNat`, and the bodies have only the code forms `callsB` admits; `NamesNT ds`: no
declaration is named `getObjTagNat`.

`noTag_m4Ds`: P1–P5 (`m4Ds`) keep both. Each pass creates calls only of names with an arity in
its source program (a declaration, or a builtin of `natOps`), of specialized names
`specName g`, and, in P3's specialized globals, a `pap h []` of a table entry whose `h` has an
arity (`validEntry`).

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.EmitWf

namespace Middle.ComposeK

/-- The target is not `getObjTagNat`. -/
def noTag (f : Name) : Bool := f != `getObjTagNat

/-- No call of `getObjTagNat` in the bodies (and only the code forms of `callsB`). -/
def NoTagDs (ds : Array (Decl .impure)) : Prop :=
  ∀ d ∈ ds.toList, ∀ b, d.value = .code b → callsB noTag b = true

/-- No declaration named `getObjTagNat`. -/
def NamesNT (ds : Array (Decl .impure)) : Prop := ∀ d ∈ ds.toList, noTag d.name = true

theorem noTag_specName (f : Name) : noTag (Middle.Uncurry.specName f) = true := by
  simp only [noTag, Middle.Uncurry.specName, bne_iff_ne, ne_eq]
  intro h
  cases f with
  | anonymous => simp at h
  | str p s => simp at h
  | num p n => simp at h

theorem natOps_noTag : ∀ op ∈ AsmNat.natOps, noTag op.name = true := by
  decide

theorem find?_name {ds : Array (Decl .impure)} {f : Name} {d : Decl .impure}
    (h : ds.find? (·.name == f) = some d) : d ∈ ds.toList ∧ d.name = f := by
  refine ⟨Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some h), ?_⟩
  simpa using Array.find?_some h

/-- A name with an arity in `progP natPrimsB ds` is a declaration of `ds` or a builtin of
`natOps`. -/
theorem noTag_of_arity {ds : Array (Decl .impure)} (hn : NamesNT ds) {f : Name} {n : Nat}
    (h : (Middle.M4.progP Middle.M4.PB ds).arity? f = some n) : noTag f = true := by
  unfold LcnfProof.Impure.IProg.arity? at h
  split at h
  · rename_i d hd
    obtain ⟨hm, rfl⟩ := find?_name hd
    exact hn d hm
  · simp only [Middle.M4.progP, Middle.M4.PB, LcnfProof.PassB.N.natPrimsB, Option.map_map,
      Option.map_eq_some_iff] at h
    obtain ⟨op, hop, -⟩ := h
    have := List.find?_some hop
    simp only [beq_iff_eq] at this
    rw [← this]
    exact natOps_noTag op (List.mem_of_find?_eq_some hop)

/-- A name with an arity in `progOfDecls ds` (no builtins) is a declaration of `ds`. -/
theorem noTag_of_arOf {ds : Array (Decl .impure)} (hn : NamesNT ds) {f : Name} {n : Nat}
    (h : Middle.Known.arOf ds f = some n) : noTag f = true := by
  unfold Middle.Known.arOf LcnfProof.Impure.IProg.arity? at h
  split at h
  · rename_i d hd
    obtain ⟨hm, rfl⟩ := find?_name hd
    exact hn d hm
  · simp [LcnfProof.PassB.progOfDecls] at h

/-! ## The declarations of a map -/

theorem mem_map_toList {ds : Array (Decl .impure)} {g : Decl .impure → Decl .impure}
    {d' : Decl .impure} (h : d' ∈ (ds.map g).toList) : ∃ d ∈ ds.toList, g d = d' := by
  simpa using h

/-- A map that translates the bodies keeps `NoTagDs` and the names. -/
theorem noTag_map {ds : Array (Decl .impure)} (T : Code .impure → Code .impure)
    (hT : ∀ b, callsB noTag b = true → callsB noTag (T b) = true) (h : NoTagDs ds)
    (hn : NamesNT ds) :
    NoTagDs (ds.map fun d => { d with value := match d.value with
      | .code b => .code (T b)
      | e => e }) ∧
    NamesNT (ds.map fun d => { d with value := match d.value with
      | .code b => .code (T b)
      | e => e }) := by
  refine ⟨fun d' hd' b' hb' => ?_, fun d' hd' => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := mem_map_toList hd'
    cases hv : d.value with
    | code b =>
      simp only [hv, DeclValue.code.injEq] at hb'
      subst hb'
      exact hT b (h d hd b hv)
    | extern e => simp [hv] at hb'
  · obtain ⟨d, hd, rfl⟩ := mem_map_toList hd'
    exact hn d hd

/-! ## P1 -/

theorem noTag_knownDs {ds : Array (Decl .impure)} (h : NoTagDs ds) (hn : NamesNT ds) :
    NoTagDs (Middle.Known.knownDs ds) ∧ NamesNT (Middle.Known.knownDs ds) :=
  noTag_map _ (fun b hb => callsB_knownC noTag (Middle.Known.arOf ds)
    (fun _ _ hf => noTag_of_arOf hn hf) _ b (Nat.lt_succ_self _) List.nil hb) h hn

/-! ## P2, P3 -/

theorem stabOfP_valid {spec : Bool} {ds : Array (Decl .impure)} {e : Name × Nat × Name}
    (he : e ∈ Middle.M4.Uncurry.stabOfP Middle.M4.PB spec ds) :
    Middle.Uncurry.validEntry (Middle.M4.progP Middle.M4.PB ds) e = true := by
  unfold Middle.M4.Uncurry.stabOfP at he
  split at he
  · exact (List.mem_filter.mp he).2
  · simp at he

theorem noTag_uncurryDsP (spec : Bool) {ds : Array (Decl .impure)} (h : NoTagDs ds)
    (hn : NamesNT ds) :
    NoTagDs (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB spec ds) ∧
      NamesNT (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB spec ds) := by
  have hT : ∀ b, callsB noTag b = true → callsB noTag (Middle.Uncurry.trC
      (Middle.M4.progP Middle.M4.PB ds) (Middle.M4.Uncurry.stabOfP Middle.M4.PB spec ds) List.nil b) =
      true := fun b hb =>
    callsB_trC noTag _ _ (fun _ _ hf => ⟨noTag_of_arity hn hf, noTag_specName _⟩) _ b
      (Nat.lt_succ_self _) List.nil hb
  -- the specialized globals before the translation
  have hsp : ∀ sd ∈ Middle.Uncurry.specDecls (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB spec ds),
      (∀ b, sd.value = .code b → callsB noTag b = true) ∧ noTag sd.name = true := by
    intro sd hsd
    simp only [Middle.Uncurry.specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hsd
    obtain ⟨⟨g₂, i, hh⟩, he, d, hd, rfl⟩ := hsd
    have hv := stabOfP_valid he
    obtain ⟨hdm, -⟩ := find?_name hd
    refine ⟨fun b hb => ?_, noTag_specName _⟩
    simp only [Middle.Uncurry.specDecl0] at hb
    cases hdv : d.value with
    | code b0 =>
      simp only [hdv, DeclValue.code.injEq] at hb
      subst hb
      simp only [Middle.Uncurry.specBody, callsB_let', lvB, Bool.and_eq_true]
      refine ⟨?_, h d hdm b0 hdv⟩
      simp only [Middle.Uncurry.validEntry] at hv
      split at hv
      · rename_i dd _
        simp only [Bool.and_eq_true] at hv
        have ha := hv.1.2
        split at ha
        · rename_i a hha
          exact noTag_of_arity hn hha
        · cases ha
      · cases hv
    | extern e => simp [hdv] at hb
  unfold Middle.M4.Uncurry.uncurryDsP
  simp only
  refine ⟨fun d' hd' b' hb' => ?_, fun d' hd' => ?_⟩
  · rw [Array.toList_append] at hd'
    rcases List.mem_append.mp hd' with hd' | hd'
    · obtain ⟨d, hd, rfl⟩ := mem_map_toList hd'
      simp only [Middle.Uncurry.trDecl] at hb'
      cases hv : d.value with
      | code b =>
        simp only [hv, DeclValue.code.injEq] at hb'
        subst hb'
        exact hT b (h d hd b hv)
      | extern e => simp [hv] at hb'
    · simp only [List.mem_map] at hd'
      obtain ⟨d, hd, rfl⟩ := hd'
      simp only [Middle.Uncurry.trDecl] at hb'
      cases hv : d.value with
      | code b =>
        simp only [hv, DeclValue.code.injEq] at hb'
        subst hb'
        exact hT b ((hsp d hd).1 b hv)
      | extern e => simp [hv] at hb'
  · rw [Array.toList_append] at hd'
    rcases List.mem_append.mp hd' with hd' | hd'
    · obtain ⟨d, hd, rfl⟩ := mem_map_toList hd'
      exact hn d hd
    · simp only [List.mem_map] at hd'
      obtain ⟨d, hd, rfl⟩ := hd'
      exact (hsp d hd).2

/-! ## P4 -/

theorem noTag_deadDs {ds : Array (Decl .impure)} (h : NoTagDs ds) (hn : NamesNT ds) :
    NoTagDs (Middle.Dead.deadDs ds) ∧ NamesNT (Middle.Dead.deadDs ds) :=
  noTag_map _ (fun b hb => callsB_deadC noTag _ _ b (Nat.lt_succ_self _) hb) h hn

/-! ## P5 -/

theorem mem_selK_foldl (P : LcnfProof.Impure.IProg) : ∀ (names K0 : List Name) (c : Name),
    c ∈ names.foldl (fun K c => if K.length < Middle.Glob.maxK && Middle.Glob.constOK P K c then
      K ++ [c] else K) K0 → c ∈ K0 ∨ c ∈ names
  | [], K0, c, h => .inl h
  | n :: names, K0, c, h => by
    simp only [List.foldl_cons] at h
    rcases mem_selK_foldl P names _ c h with h | h
    · split at h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h; subst h; exact .inr (List.mem_cons_self ..)
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_kOfP {ds : Array (Decl .impure)} {c : Name} (h : c ∈ Middle.M4.Glob.kOfP Middle.M4.PB ds) :
    ∃ d ∈ ds.toList, d.name = c := by
  unfold Middle.M4.Glob.kOfP Middle.Glob.selK at h
  rcases mem_selK_foldl _ _ List.nil c h with h | h
  · cases h
  · simpa using h

theorem noTag_globDsP {ds : Array (Decl .impure)} (h : NoTagDs ds) (hn : NamesNT ds) :
    NoTagDs (Middle.M4.Glob.globDsP Middle.M4.PB ds) ∧ NamesNT (Middle.M4.Glob.globDsP Middle.M4.PB ds) := by
  unfold Middle.M4.Glob.globDsP
  split
  · refine ⟨fun d' hd' b' hb' => ?_, fun d' hd' => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := mem_map_toList hd'
      have hK : ∀ a ∈ Middle.M4.Glob.kOfP Middle.M4.PB ds, noTag a = true := by
        intro a ha
        obtain ⟨d0, hd0, rfl⟩ := mem_kOfP ha
        exact hn d0 hd0
      have hb := h d hd
      unfold Middle.Glob.gDecl at hb'
      split at hb'
      · exact hb b' hb'
      · split at hb'
        · cases hv : d.value with
          | code b =>
            simp only [hv, DeclValue.code.injEq] at hb'
            subst hb'
            rw [callsB_initCode noTag _ hK]
            exact callsB_gC noTag _ _ _ b (Nat.lt_succ_self _) (hb b hv)
          | extern e => simp [hv] at hb'
        · split at hb'
          · cases hv : d.value with
            | code b =>
              simp only [hv, DeclValue.code.injEq] at hb'
              subst hb'
              exact callsB_gC noTag _ _ _ b (Nat.lt_succ_self _) (hb b hv)
            | extern e => simp [hv] at hb'
          · cases hv : d.value with
            | code b =>
              simp only [hv, DeclValue.code.injEq] at hb'
              subst hb'
              exact callsB_gC noTag _ _ _ b (Nat.lt_succ_self _) (hb b hv)
            | extern e => simp [hv] at hb'
    · obtain ⟨d, hd, rfl⟩ := mem_map_toList hd'
      unfold Middle.Glob.gDecl
      split
      · exact hn d hd
      · split
        · exact hn d hd
        · split <;> exact hn d hd
  · exact ⟨h, hn⟩

/-! ## P1–P5 -/

/-- **P1–P5 keep `NoTagDs` and `NamesNT`.** -/
theorem noTag_m4Ds {ds : Array (Decl .impure)} (h : NoTagDs ds) (hn : NamesNT ds) :
    NoTagDs (Middle.M4.m4Ds ds) ∧ NamesNT (Middle.M4.m4Ds ds) := by
  obtain ⟨h1, n1⟩ := noTag_knownDs h hn
  obtain ⟨h2, n2⟩ := noTag_uncurryDsP false h1 n1
  obtain ⟨h3, n3⟩ := noTag_uncurryDsP true h2 n2
  obtain ⟨h4, n4⟩ := noTag_deadDs h3 n3
  exact noTag_globDsP h4 n4

end Middle.ComposeK
