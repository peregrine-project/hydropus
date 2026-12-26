import Middle.Uncurry.WfSpecCall
import Middle.Uncurry.WfSpecNames

/-!
# The program after specialization has the signatures of the source (P3)

`pgSub_spec`: under the name condition `specNamesB`, the program of `uncurryDsP PB true ds`
(after `wrapDs`) has the calls and signatures of the source's (`PgSub`), the relation that
`chk_trC` takes. The declarations of the source keep their parameters, types and kind
(`trDecl`); the specialized globals are new names: `specNamesB` makes their symbols distinct from
the source's declarations and wrappers, hence the names are distinct (`specName_fresh`); no
builtin has the name of a specialized global. So no lookup of a source name or a builtin reaches them.
`pgSub_of` builds `PgSub` from these declaration-wise facts.

Counterpart: CompCert's `Genv` extension lemmas (CompCert's `Genv.find_def` is preserved when globals are
added with fresh identifiers).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (find?_wrap decl?_wrapDs nmDecl objSigB_some)

namespace Middle.Uncurry.WfC

open Middle.Uncurry Middle.M4.Uncurry

/-! ## `PgSub` from declaration-wise facts -/

section
variable {Pg Pg' : IProg}
  (hd : ∀ f d, Pg.decl? f = some d → ∃ d', Pg'.decl? f = some d' ∧ d'.params = d.params ∧
    d'.type = d.type ∧ ((∃ b, d.value = .code b) ↔ (∃ b, d'.value = .code b)))
include hd

theorem sigB_sub {f : Name} {dd : Decl .impure} {ps : List RTy} {rt : RTy}
    (h : sigB Pg f = some (dd, ps, rt)) :
    ∃ dd', sigB Pg' f = some (dd', ps, rt) ∧ dd'.params.size = dd.params.size := by
  unfold sigB at h ⊢
  cases e : Pg.decl? f with
  | none => rw [e] at h; cases h
  | some d =>
    rw [e] at h
    obtain ⟨d', e', hp, ht, hv⟩ := hd f d e
    rw [e']
    dsimp only at h ⊢
    cases hdv : d.value with
    | extern x => rw [hdv] at h; cases h
    | code b =>
      rw [hdv] at h
      obtain ⟨b', hb'⟩ := hv.mp ⟨b, hdv⟩
      rw [hb']
      dsimp only at h ⊢
      rw [hp, ht]
      split at h
      · rename_i ps0 rt0 hm hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨d', rfl, by rw [hp]⟩
      · cases h

theorem objSigB_sub {f : Name} {dd : Decl .impure} (h : objSigB Pg f = some dd) :
    ∃ dd', objSigB Pg' f = some dd' ∧ dd'.params.size = dd.params.size := by
  unfold objSigB at h ⊢
  cases hs : sigB Pg f with
  | none => rw [hs] at h; cases h
  | some x =>
    obtain ⟨dd0, ps, rt⟩ := x
    rw [hs] at h
    obtain ⟨dd', hs', hsz⟩ := sigB_sub hd hs
    rw [hs']
    simp only at h ⊢
    split at h
    · rename_i hc
      cases h
      simp only [hc, ↓reduceIte, Option.some.injEq, exists_eq_left']
      exact hsz
    · cases h

theorem pgSub_of
    (hp : ∀ f, Pg.decl? f = none → specPrims.contains f = true → Pg'.decl? f = none) :
    PgSub Pg Pg' where
  fap Γ d f args h := by
    unfold fapB fsigB at h ⊢
    cases hs : sigB Pg f with
    | some x =>
      obtain ⟨dd, ps, rt⟩ := x
      obtain ⟨dd', hs', -⟩ := sigB_sub hd hs
      rw [hs] at h
      rw [hs']
      exact h
    | none =>
      rw [hs] at h
      dsimp only at h
      cases hcd : ((Pg.decl? f).isNone && specPrims.contains f) with
      | false => rw [hcd] at h; simp at h
      | true =>
        rw [hcd] at h
        have hc := hcd
        simp only [Bool.and_eq_true] at hc
        have hn : Pg.decl? f = none := Option.isNone_iff_eq_none.mp hc.1
        have hn' := hp f hn hc.2
        have hs' : sigB Pg' f = none := by unfold sigB; rw [hn']
        rw [hs']
        dsimp only
        have hcd2 : ((Pg'.decl? f).isNone && specPrims.contains f) = true := by
          rw [hn', Option.isNone_none, Bool.true_and]
          exact hc.2
        rw [hcd2]
        simp only [↓reduceIte] at h ⊢
        exact h
  obj _ _ h := objSigB_sub hd h

end

/-! ## The program of `uncurryDsP PB true ds` -/

theorem decl?_wrapDs_spec (ds : Array (Decl .impure)) (n : Name) :
    (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB true ds))).decl? n =
      ((ds.toList.find? (fun d => d.name == n)).map (fun d => wrapDecl (trDecl
          (Middle.M4.progP Middle.M4.PB ds) (stabOfP Middle.M4.PB true ds) d))).or
        ((((specDecls (Middle.M4.progP Middle.M4.PB ds) (stabOfP Middle.M4.PB true ds)).find?
            (fun d => d.name == n)).map (fun d => wrapDecl (trDecl
              (Middle.M4.progP Middle.M4.PB ds) (stabOfP Middle.M4.PB true ds) d))).or
          ((goodW.map wrapper).find? (fun d => d.name == n))) := by
  show (wrapDs (uncurryDsP Middle.M4.PB true ds)).find? _ = _
  have hg : ∀ d : Decl .impure, (wrapDecl (trDecl (Middle.M4.progP Middle.M4.PB ds)
      (stabOfP Middle.M4.PB true ds) d)).name = d.name := WfS.name_wrapDecl_trDecl _ _
  simp only [wrapDs, uncurryDsP, Array.toList_append, List.map_append, Array.toList_map,
    List.toList_toArray, List.find?_append, List.map_map, Function.comp_def]
  rw [find?_wrap _ (fun d => wrapDecl (trDecl _ _ d)) hg,
    find?_wrap _ (fun d => wrapDecl (trDecl _ _ d)) hg]
  simp [Option.or_assoc]

/-- The names of the specialized globals. -/
theorem specDecls_name {ds : Array (Decl .impure)} {x : Decl .impure}
    (hx : x ∈ specDecls (Middle.M4.progP Middle.M4.PB ds) (stabOfP Middle.M4.PB true ds)) :
    ∃ e ∈ stabOfP Middle.M4.PB true ds, x.name = specName e.1 := by
  simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hx
  obtain ⟨e, he, d, hd, rfl⟩ := hx
  obtain ⟨d', hd', hn⟩ := WfS.stab_decl he
  rw [hd] at hd'
  cases hd'
  exact ⟨e, he, by rw [WfS.name_specDecl0, hn]⟩

/-- Under `specNamesB`, a specialized name is not the name of a declaration of `wrapDs ds` and
not a builtin of `specPrims`. -/
theorem specName_fresh {ds : Array (Decl .impure)} (hn : WfS.specNamesB ds = true)
    {e : Name × Nat × Name} (he : e ∈ stabOfP Middle.M4.PB true ds) :
    (∀ d ∈ wrapDs ds, d.name ≠ specName e.1) ∧ specPrims.contains (specName e.1) = false := by
  have hm : nmDecl (specName e.1) ∈ WfS.specNameDs ds := List.mem_map_of_mem he
  unfold WfS.specNamesB namesP2 namesB2 at hn
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn
  obtain ⟨⟨⟨⟨⟨⟨hnd, -⟩, -⟩, -⟩, hsp⟩, -⟩, -⟩ := hn
  constructor
  · intro d hd heq
    have hnd' := (List.nodup_append.mp hnd).1
    rw [List.map_append, List.nodup_append] at hnd'
    have := hnd'.2.2 _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem hm)
    exact this (by rw [heq]; rfl)
  · cases hc : specPrims.contains (specName e.1) with
    | false => rfl
    | true =>
      have hg : specName e.1 ∈ specPrims := List.contains_iff_mem.mp hc
      have := (hsp _ hg).2 (nmDecl (specName e.1)) (List.mem_append_right _ hm)
      exact absurd rfl this.1.1.1

theorem specFind_none {ds : Array (Decl .impure)} {f : Name}
    (h : ∀ e ∈ stabOfP Middle.M4.PB true ds, specName e.1 ≠ f) :
    (specDecls (Middle.M4.progP Middle.M4.PB ds) (stabOfP Middle.M4.PB true ds)).find?
      (fun d => d.name == f) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨e, he, hxn⟩ := specDecls_name hx
  simp only [beq_iff_eq, hxn]
  exact h e he

/-- **Step 5 of A4**: under the name condition, the program after specialization has the calls
and signatures of the source program (`PgSub`, the relation of `chk_trC`). -/
theorem pgSub_spec {ds : Array (Decl .impure)} (hn : WfS.specNamesB ds = true) :
    PgSub (IProg.ofDeclsP (wrapDs ds))
      (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB true ds))) := by
  apply pgSub_of
  · intro f d h
    rw [decl?_wrapDs] at h
    rw [decl?_wrapDs_spec]
    cases e : ds.toList.find? (fun d => d.name == f) with
    | some d0 =>
      rw [e] at h
      simp only [Option.map_some, Option.some_or, Option.some.injEq] at h
      subst h
      refine ⟨_, rfl, rfl, rfl, ?_⟩
      cases hv : d0.value <;> simp [wrapDecl, trDecl, hv]
    | none =>
      rw [e] at h
      simp only [Option.map_none, Option.none_or] at h
      have hd : d ∈ wrapDs ds := List.mem_append_right _ (List.mem_of_find?_eq_some h)
      have hdn : d.name = f := by simpa using List.find?_some h
      rw [specFind_none (fun e he heq => (specName_fresh hn he).1 d hd (hdn.trans heq.symm))]
      exact ⟨d, by simp [h], rfl, rfl, Iff.rfl⟩
  · intro f h hc
    rw [decl?_wrapDs] at h
    rw [decl?_wrapDs_spec]
    cases e : ds.toList.find? (fun d => d.name == f) with
    | some d0 => rw [e] at h; simp at h
    | none =>
      rw [e] at h
      simp only [Option.map_none, Option.none_or] at h ⊢
      rw [specFind_none (fun e he heq => by
        have := (specName_fresh hn he).2
        rw [heq, hc] at this
        cases this)]
      simpa using h

/-! ## The signatures of the specialized globals -/

theorem objSigB_transfer {Pg Pg' : IProg} {f f' : Name} {d d' dd : Decl .impure}
    (e : Pg.decl? f = some d) (e' : Pg'.decl? f' = some d') (hp : d'.params = d.params)
    (ht : d'.type = d.type) (hv : (∃ b, d.value = .code b) ↔ (∃ b, d'.value = .code b))
    (h : objSigB Pg f = some dd) :
    ∃ dd', objSigB Pg' f' = some dd' ∧ dd'.params.size = dd.params.size := by
  let Q : IProg := { decl? := fun n => if n = f then some d' else none, prim? := Pg'.prim? }
  have hQ : ∀ g x, Pg.decl? g = some x → g = f → ∃ x', Q.decl? g = some x' ∧ x'.params = x.params ∧
      x'.type = x.type ∧ ((∃ b, x.value = .code b) ↔ (∃ b, x'.value = .code b)) := by
    intro g x hx hg
    subst hg
    rw [e] at hx
    cases hx
    exact ⟨d', by simp [Q], hp, ht, hv⟩
  have hsQ : objSigB Q f = objSigB Pg' f' := by
    unfold objSigB sigB
    simp only [Q, ↓reduceIte, e']
  rw [← hsQ]
  unfold objSigB at h ⊢
  cases hs : sigB Pg f with
  | none => rw [hs] at h; cases h
  | some x =>
    obtain ⟨dd0, ps, rt⟩ := x
    rw [hs] at h
    have hs' : ∃ dd', sigB Q f = some (dd', ps, rt) ∧ dd'.params.size = dd0.params.size := by
      unfold sigB at hs ⊢
      rw [e] at hs
      simp only [Q, ↓reduceIte]
      dsimp only at hs ⊢
      cases hdv : d.value with
      | extern x => rw [hdv] at hs; cases hs
      | code b =>
        rw [hdv] at hs
        obtain ⟨b', hb'⟩ := hv.mp ⟨b, hdv⟩
        rw [hb']
        dsimp only at hs ⊢
        rw [hp, ht]
        split at hs
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          exact ⟨d', rfl, by rw [hp]⟩
        · cases hs
    obtain ⟨dd', hs2, hsz⟩ := hs'
    rw [hs2]
    simp only at h ⊢
    split at h
    · rename_i hc
      cases h
      simp only [hc, ↓reduceIte, Option.some.injEq, exists_eq_left']
      exact hsz
    · cases h

theorem code_iff_specDecl0 (d : Decl .impure) (i : Nat) (h : Name) :
    (∃ b, d.value = .code b) ↔ (∃ b, (specDecl0 d i h).value = .code b) := by
  cases hv : d.value <;> simp [specDecl0, hv]

theorem objSigB_decl {Pg : IProg} {f : Name} {dd : Decl .impure} (h : objSigB Pg f = some dd) :
    Pg.decl? f = some dd := by
  unfold objSigB at h
  cases hs : sigB Pg f with
  | none => rw [hs] at h; cases h
  | some x =>
    obtain ⟨d0, ps, rt⟩ := x
    rw [hs] at h
    simp only at h
    split at h
    · cases h
      unfold sigB at hs
      split at hs
      · rename_i d1 hd1
        split at hs
        · split at hs
          · simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, -, -⟩ := hs
            exact hd1
          · cases hs
        · cases hs
      · cases hs
    · cases h

/-- **The hypothesis of `chk_trC` on signatures, from the source**: when the source program has
an object signature of each `g₂` of the table, the program after specialization has one of
`specName g₂` with the arity of `g₂`. -/
theorem hS_spec {ds : Array (Decl .impure)} (hn : WfS.specNamesB ds = true)
    (hsrc : ∀ e ∈ stabOfP Middle.M4.PB true ds,
      ∃ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) e.1 = some dd) :
    ∀ e ∈ stabOfP Middle.M4.PB true ds, ∃ dd,
      objSigB (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB true ds))) (specName e.1) = some dd ∧
      ∀ n, (Middle.M4.progP Middle.M4.PB ds).arity? e.1 = some n → dd.params.size = n := by
  intro e he
  obtain ⟨d, hd, hdn⟩ := WfS.stab_decl he
  have hfd : ds.toList.find? (fun x => x.name == e.1) = some d :=
    (Middle.Uncurry.Wf.decl?_PU ds e.1).symm.trans hd
  have hPg : (IProg.ofDeclsP (wrapDs ds)).decl? e.1 = some (wrapDecl d) := by
    rw [decl?_wrapDs, hfd]; rfl
  -- the declaration found for `specName e.1`
  have hfresh := specName_fresh hn he
  have hnone : ds.toList.find? (fun x => x.name == specName e.1) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have hw : wrapDecl x ∈ wrapDs ds := List.mem_append_left _ (List.mem_map_of_mem hx)
    have := hfresh.1 _ hw
    have hxn : (wrapDecl x).name = x.name := by cases hv : x.value <;> simp [wrapDecl, hv]
    simpa [hxn] using this
  have hmem : specDecl0 d e.2.1 e.2.2 ∈
      specDecls (Middle.M4.progP Middle.M4.PB ds) (stabOfP Middle.M4.PB true ds) := by
    simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff]
    exact ⟨e, he, d, hd, rfl⟩
  have hname : (specDecl0 d e.2.1 e.2.2).name = specName e.1 := by
    rw [WfS.name_specDecl0, hdn]
  obtain ⟨x, hx⟩ : ∃ x, (specDecls (Middle.M4.progP Middle.M4.PB ds)
      (stabOfP Middle.M4.PB true ds)).find? (fun y => y.name == specName e.1) = some x := by
    cases h : (specDecls (Middle.M4.progP Middle.M4.PB ds)
        (stabOfP Middle.M4.PB true ds)).find? (fun y => y.name == specName e.1) with
    | some x => exact ⟨x, rfl⟩
    | none =>
      rw [List.find?_eq_none] at h
      exact absurd (by simp [hname]) (h _ hmem)
  have hxm := List.mem_of_find?_eq_some hx
  have hxn : x.name = specName e.1 := by simpa using List.find?_some hx
  -- `x` is the specialized global of an entry with the same `g₂`, hence of `d`
  have hxd : x.params = d.params ∧ x.type = d.type ∧
      ((∃ b, d.value = .code b) ↔ (∃ b, x.value = .code b)) := by
    simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hxm
    obtain ⟨e', he', d', hd', rfl⟩ := hxm
    obtain ⟨d'', hd'', hdn'⟩ := WfS.stab_decl he'
    rw [hd'] at hd''
    cases hd''
    rw [WfS.name_specDecl0, hdn'] at hxn
    have he1 : e'.1 = e.1 := by
      unfold specName at hxn
      exact (Name.str.inj hxn).1
    rw [he1, hd] at hd'
    cases hd'
    exact ⟨rfl, rfl, code_iff_specDecl0 _ _ _⟩
  have hPg' : (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB true ds))).decl? (specName e.1) =
      some (wrapDecl (trDecl (Middle.M4.progP Middle.M4.PB ds) (stabOfP Middle.M4.PB true ds) x)) := by
    rw [decl?_wrapDs_spec, hnone, hx]
    rfl
  obtain ⟨dd, hdd⟩ := hsrc e he
  obtain ⟨dd', hdd', hsz⟩ := objSigB_transfer hPg hPg' (by
      cases hv : x.value <;> simp [wrapDecl, trDecl, hv, hxd.1]
      all_goals cases hv' : d.value <;> simp [wrapDecl, hv', hxd.1])
    (by
      cases hv : x.value <;> simp [wrapDecl, trDecl, hv, hxd.2.1]
      all_goals cases hv' : d.value <;> simp [wrapDecl, hv', hxd.2.1])
    (by
      cases hv : x.value <;> cases hv' : d.value <;> simp_all [wrapDecl, trDecl]) hdd
  refine ⟨dd', hdd', fun n hn' => ?_⟩
  unfold LcnfProof.Impure.IProg.arity? at hn'
  rw [hd] at hn'
  cases hn'
  have h1 := objSigB_decl hdd
  rw [hPg] at h1
  cases h1
  rw [hsz]
  cases hv : d.value <;> simp [wrapDecl, hv]

end Middle.Uncurry.WfC
