import Middle.Uncurry.Rel
import Middle.M4.KnownSim
import Middle.M4.UncurryP

/-!
# Uncurrying with builtins: the translated program

the lemmas on the translated program (`Middle/Uncurry/Prog.lean`) for the programs with
builtins `progP pr ds` and the pass `uncurryDsP pr spec ds`. A name without declaration whose
builtin exists has no declaration in the translated program (`decl?_T_none`, under
`NoSpecPrims`), so its builtin call is the same in both programs.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Uncurry

open Middle.Uncurry Middle.M4

open LcnfProof.Impure
open Middle.Known (argsMention find?_cons_eq find?_cons_ne argVals_cons_ne argVals_length
  argVals_append)
open Middle.M4.Known (evalLet_pap)

abbrev PS (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr ds
abbrev PT (pr : Prims) (spec : Bool) (ds : Array (Decl .impure)) : IProg :=
  progP pr (uncurryDsP pr spec ds)

variable {pr : Prims} {spec : Bool} {ds : Array (Decl .impure)}

theorem trDecl_name (P : IProg) (S : STab) (d : Decl .impure) : (trDecl P S d).name = d.name := rfl
theorem trDecl_params (P : IProg) (S : STab) (d : Decl .impure) :
    (trDecl P S d).params = d.params := rfl

theorem find?_ds {f : Name} {d : Decl .impure} (h : (PS pr ds).decl? f = some d) :
    d.name = f := by
  simp only [progP] at h
  have := Array.find?_some h
  simpa using this

theorem decl?_T {f : Name} {d : Decl .impure} (h : (PS pr ds).decl? f = some d) :
    (PT pr spec ds).decl? f = some (trDecl (PS pr ds) (stabOfP pr spec ds) d) := by
  have h' : ds.find? (fun x => x.name == f) = some d := h
  show ((ds.map (trDecl (PS pr ds) (stabOfP pr spec ds))) ++ _).find? (fun x => x.name == f) = _
  rw [Array.find?_append, Array.find?_map]
  simp only [Function.comp_def, trDecl_name, h', Option.map_some, Option.some_or]

theorem find?_decls_none {f : Name} (h : (PS pr ds).decl? f = none) :
    (ds.map (trDecl (PS pr ds) (stabOfP pr spec ds))).find? (·.name == f) = none := by
  have h' : ds.find? (fun x => x.name == f) = none := h
  rw [Array.find?_map]
  simp only [Function.comp_def, trDecl_name, h', Option.map_none]

theorem find?_specDecls_none {P : IProg} {S S' : STab} {f : Name} (hf : ∀ g, f ≠ specName g) :
    ((specDecls P S).map (trDecl P S')).find? (·.name == f) = none := by
  apply List.find?_eq_none.mpr
  intro d hd
  simp only [List.mem_map, specDecls, List.mem_filterMap] at hd
  obtain ⟨d0, ⟨⟨g₂, i, h⟩, -, hd0⟩, rfl⟩ := hd
  obtain ⟨d1, -, rfl⟩ := Option.map_eq_some_iff.mp hd0
  simp only [trDecl, specDecl0, beq_iff_eq]
  exact fun e => hf _ e.symm

/-- A name without declaration whose builtin exists has no declaration in the translated
program. -/
theorem decl?_T_none (hns : NoSpecPrims pr) {f : Name} (hd : (PS pr ds).decl? f = none)
    {ag : Nat × (List IVal → Option IVal)} (hp : pr f = some ag) :
    (PT pr spec ds).decl? f = none := by
  have h0 := find?_decls_none (pr := pr) (spec := spec) (ds := ds) hd
  show ((ds.map (trDecl (PS pr ds) (stabOfP pr spec ds))) ++ _).find? (fun x => x.name == f) = _
  rw [Array.find?_append, h0, Option.none_or, List.find?_toArray]
  exact find?_specDecls_none (fun g e => by rw [e, hns g] at hp; cases hp)

theorem arity?_T (hns : NoSpecPrims pr) {f : Name} {a : Nat} (h : (PS pr ds).arity? f = some a) :
    (PT pr spec ds).arity? f = some a := by
  unfold IProg.arity? at h ⊢
  cases hd : (PS pr ds).decl? f with
  | none =>
    rw [hd] at h
    cases hp : pr f with
    | none => simp [progP, hp] at h
    | some ag =>
      rw [decl?_T_none hns hd hp]
      simpa [progP, hp] using h
  | some d => rw [hd] at h; rw [decl?_T hd]; exact h

theorem specName_inj {a b : Name} (h : specName a = specName b) : a = b := by
  simp only [specName] at h
  injection h

theorem validEntry_spec {P : IProg} {e : Name × Nat × Name} (h : validEntry P e = true) :
    ∃ d, P.decl? e.1 = some d ∧ d.name = e.1 ∧ e.2.1 < d.params.size ∧
      ((declParams d).drop (e.2.1 + 1)).contains ((declParams d)[e.2.1]?.getD ⟨.anonymous⟩) = false ∧
      P.decl? (specName e.1) = none ∧ (∃ a, P.arity? e.2.2 = some a ∧ 0 < a) ∧
      (∃ b, d.value = .code b) := by
  obtain ⟨g, i, h'⟩ := e
  simp only [validEntry] at h
  cases hd : P.decl? g with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
      beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine ⟨d, rfl, h6, h2, h3, h4, ?_, ?_⟩
    · revert h5; cases P.arity? h' with
      | none => intro h5; cases h5
      | some a => intro h5; exact ⟨a, rfl, by simpa using h5⟩
    · revert h1; cases d.value with
      | code b => intro _; exact ⟨b, rfl⟩
      | extern _ => intro h1; cases h1

theorem mem_stabOf {e : Name × Nat × Name} (h : e ∈ stabOfP pr spec ds) :
    validEntry (PS pr ds) e = true := by
  unfold stabOfP at h
  split at h
  · exact (List.mem_filter.mp h).2
  · cases h

theorem find?_specDecls {P : IProg} {S' : STab} (hP : ∀ f d, P.decl? f = some d → d.name = f) :
    ∀ {S : STab} {f : Name} {i : Nat} {h : Name} {d : Decl .impure},
    (∀ e ∈ S, (P.decl? e.1).isSome) →
    S.find? (·.1 == f) = some (f, i, h) → P.decl? f = some d →
    ((specDecls P S).map (trDecl P S')).find? (·.name == specName f) =
      some (trDecl P S' (specDecl0 d i h))
  | [], _, _, _, _, _, hf, _ => by simp at hf
  | (g, i', h') :: S, f, i, h, d, hS, hf, hd => by
    simp only [List.find?_cons] at hf
    have hg := hS (g, i', h') List.mem_cons_self
    obtain ⟨dg, edg⟩ := Option.isSome_iff_exists.mp hg
    simp only [specDecls, List.filterMap_cons, edg, Option.map_some, List.map_cons,
      List.find?_cons]
    by_cases e : g = f
    · subst e
      simp only [beq_self_eq_true] at hf
      cases hf
      rw [hd] at edg; cases edg
      have : (trDecl P S' (specDecl0 d i' h')).name == specName g := by
        simp [trDecl, specDecl0, hP _ _ hd]
      rw [this]
    · have hne : (g == f) = false := by simpa using e
      rw [hne] at hf
      have : ((trDecl P S' (specDecl0 dg i' h')).name == specName f) = false := by
        simp only [trDecl, specDecl0, hP _ _ edg, beq_eq_false_iff_ne, ne_eq]
        exact fun h2 => e (specName_inj h2)
      rw [this]
      exact find?_specDecls hP (fun e he => hS e (List.mem_cons_of_mem _ he)) hf hd

/-- The specialized global in the translated program. -/
theorem decl?_spec {f : Name} {i : Nat} {h : Name}
    (hf : (stabOfP pr spec ds).find? (·.1 == f) = some (f, i, h)) :
    ∃ d b, (PS pr ds).decl? f = some d ∧ d.value = .code b ∧ i < d.params.size ∧
      ((declParams d).drop (i + 1)).contains ((declParams d)[i]?.getD ⟨.anonymous⟩) = false ∧
      (PT pr spec ds).decl? (specName f) =
        some (trDecl (PS pr ds) (stabOfP pr spec ds) (specDecl0 d i h)) := by
  have hm := List.mem_of_find?_eq_some hf
  obtain ⟨d, hd, -, hi, hlast, hfresh, -, b, hb⟩ := validEntry_spec (mem_stabOf hm)
  refine ⟨d, b, hd, hb, hi, hlast, ?_⟩
  simp only [progP, uncurryDsP] at hfresh ⊢
  rw [Array.find?_append]
  have h0 := find?_decls_none (pr := pr) (spec := spec) (ds := ds) hfresh
  simp only [progP] at h0
  rw [h0, Option.none_or]
  rw [List.find?_toArray]
  exact find?_specDecls (fun f d h => find?_ds h)
    (fun e he => by
      obtain ⟨d, hd, _⟩ := validEntry_spec (mem_stabOf he)
      rw [hd]; rfl) hf hd

/-! ## Wrappers -/

theorem evalCode_ret {P : IProg} {m : Nat} {ρ : IEnv} {r : FVarId} {w : IVal}
    (h : evalCode P m ρ (.return r) = .ok w) : ρ.find? r = some w := by
  cases m with
  | zero => simp [evalCode] at h
  | succ m =>
    simp only [evalCode] at h
    cases e : ρ.find? r with
    | none => rw [e] at h; cases h
    | some v => rw [e] at h; cases h; rfl

theorem argVals_set_erased {F : FVarId} {Fv : IVal} {ρ : IEnv} :
    ∀ {l : List (Arg .impure)} {i : Nat} {us : List IVal},
    l[i]? = some (.fvar F) → argsMention F ⟨l.set i .erased⟩ = false →
    l.mapM (argVal ((F, Fv) :: ρ)) = .ok us →
    ∃ us', (l.set i .erased).mapM (argVal ρ) = .ok us' ∧ us = us'.set i Fv ∧ i < us'.length
  | [], _, _, h, _, _ => by simp at h
  | a :: l, 0, us, h, hm, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.set_cons_zero] at hm ⊢
    rw [List.mapM_cons] at hv
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp hv
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    simp only [argVal, find?_cons_eq] at h1
    cases h1
    have hm' : argsMention F ⟨l⟩ = false := by
      simp only [argsMention, List.any_cons, Bool.or_eq_false_iff] at hm ⊢; exact hm.2
    have e3 : l.mapM (argVal ρ) = .ok ws := by
      have := argVals_cons_ne (x := F) (w := Fv) (ρ := ρ) (zs := ⟨l⟩) hm'
      unfold argVals at this
      simp only at this
      rw [← this]; exact h3
    refine ⟨.erased :: ws, ?_, by simp, by simp⟩
    rw [List.mapM_cons, e3]; rfl
  | a :: l, i + 1, us, h, hm, hv => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ] at hm ⊢
    rw [List.mapM_cons] at hv
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp hv
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    have hm1 : argsMention F ⟨[a]⟩ = false := by
      simp only [argsMention, List.any_cons, Bool.or_eq_false_iff] at hm ⊢
      exact ⟨hm.1, rfl⟩
    have hm' : argsMention F ⟨l.set i .erased⟩ = false := by
      simp only [argsMention, List.any_cons, Bool.or_eq_false_iff] at hm ⊢; exact hm.2
    obtain ⟨us', e3, rfl, hi⟩ := argVals_set_erased h hm' h3
    have e1 : argVal ρ a = .ok v := by
      have := argVals_cons_ne (x := F) (w := Fv) (ρ := ρ) (zs := ⟨[a]⟩) hm1
      unfold argVals at this
      simp only [List.mapM_cons, List.mapM_nil] at this
      rw [h1] at this
      cases ea : argVal ρ a with
      | «ok» u => rw [ea] at this; cases this; rfl
      | _ => rw [ea] at this; cases this
    refine ⟨v :: us', ?_, by simp, by simp [hi]⟩
    rw [List.mapM_cons, e1, e3]; rfl

theorem evalLet_pap_ar {P : IProg} {n : Nat} {ρ : IEnv} {f : Name} {zs : Array (Arg .impure)}
    {hp : (.impure : Purity) = .impure} {a : IVal} (h : evalLet P n ρ (.pap f zs hp) = .ok a) :
    ∃ ar us, P.arity? f = some ar ∧ argVals ρ zs = .ok us ∧ us.length < ar ∧ a = .pap f us := by
  cases n with
  | zero => simp [evalLet] at h
  | succ m =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    revert h2
    cases e : P.arity? f with
    | none => intro h2; cases h2
    | some ar =>
      intro h2
      simp only at h2
      split at h2
      · cases h2; exact ⟨ar, vs, rfl, h1, by assumption, rfl⟩
      · cases h2

/-- A call of a wrapper returns the partial application of its body. -/
theorem wrap_body {P : IProg} {S : STab} {ps : List FVarId} {b : Code .impure} {W : Wrap}
    (hW : wrapOfBody S ps b = some W) {m : Nat} {ρ : IEnv} {w : IVal}
    (h : evalCode P m ρ b = .ok w) :
    W.ps = ps ∧ ∃ us, w = .pap W.g₂ (spv W.sp us) ∧ argVals ρ W.zs = .ok us ∧ SpOK P S W.g₂ W.sp us := by
  cases b with
  | «let» d k =>
    cases k with
    | «return» r =>
      simp only [wrapOfBody] at hW
      cases hv : d.value with
      | pap g₂ zs hp =>
        rw [hv] at hW
        simp only at hW
        split at hW
        · rename_i hr
          cases hW
          refine ⟨rfl, ?_⟩
          cases m with
          | zero => simp [evalCode] at h
          | succ m =>
            simp only [evalCode] at h
            obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
            have hr' := evalCode_ret h2
            simp only [beq_iff_eq] at hr
            subst hr
            rw [find?_cons_eq] at hr'
            cases hr'
            rw [hv] at h1
            obtain ⟨us, rfl, hus⟩ := evalLet_pap h1
            exact ⟨us, rfl, hus, trivial⟩
        · cases hW
      | _ => rw [hv] at hW; cases hW
    | «let» d' k' =>
      cases k' with
      | «return» r =>
        simp only [wrapOfBody] at hW
        cases hv₁ : d.value with
        | pap h₀ hs hp =>
          cases hv : d'.value with
          | pap g₂ zs hp' =>
            rw [hv₁, hv] at hW
            simp only at hW
            split at hW
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨hhs, hr⟩ := hc
              cases hfi : S.find? (·.1 == g₂) with
              | none => rw [hfi] at hW; cases hW
              | some e =>
                obtain ⟨x, i, h'⟩ := e
                rw [hfi] at hW
                simp only at hW
                split at hW
                · rename_i hc2
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc2
                  obtain ⟨⟨hh, hF⟩, hnm⟩ := hc2
                  subst hh
                  cases hW
                  refine ⟨rfl, ?_⟩
                  cases m with
                  | zero => simp [evalCode] at h
                  | succ m =>
                    simp only [evalCode] at h
                    obtain ⟨Fv, h1, h2⟩ := bind_eq_ok.mp h
                    rw [hv₁] at h1
                    have hs0 : hs = #[] := Array.eq_empty_of_size_eq_zero hhs
                    subst hs0
                    obtain ⟨a0, us0, har0', hus0, hlt0, rfl⟩ := evalLet_pap_ar h1
                    cases hus0
                    cases m with
                    | zero => simp [evalCode] at h2
                    | succ m =>
                      simp only [evalCode] at h2
                      obtain ⟨a, h3, h4⟩ := bind_eq_ok.mp h2
                      have hr' := evalCode_ret h4
                      subst hr
                      rw [find?_cons_eq] at hr'
                      cases hr'
                      rw [hv] at h3
                      obtain ⟨us, rfl, hus⟩ := evalLet_pap h3
                      have hzi : zs.toList[i]? = some (.fvar d.fvarId) := by
                        revert hF
                        unfold isFAt
                        rw [Array.getElem?_toList]
                        cases zs[i]? with
                        | none => intro hF; cases hF
                        | some a =>
                          cases a with
                          | fvar F => intro hF; simp only [beq_iff_eq] at hF; subst hF; rfl
                          | _ => intro hF; cases hF
                      have hset : (zs.set! i .erased).toList = zs.toList.set i .erased := by
                        simp [Array.set!, Array.toList_setIfInBounds]
                      have hnm' : argsMention d.fvarId ⟨zs.toList.set i .erased⟩ = false := by
                        rw [← hset]; exact hnm
                      obtain ⟨us', e', rfl, hi⟩ := argVals_set_erased hzi hnm' hus
                      have hx : x = g₂ := by
                        have := List.find?_some hfi
                        simpa using this
                      subst hx
                      exact ⟨us', rfl, (by unfold argVals; rw [hset]; exact e'), hi, hfi, a0,
                        har0', hlt0⟩
                · cases hW
            · cases hW
          | _ => rw [hv₁, hv] at hW; cases hW
        | _ => rw [hv₁] at hW; cases hW
      | _ => simp [wrapOfBody] at hW
    | _ => simp [wrapOfBody] at hW
  | _ => simp [wrapOfBody] at hW

/-! ## Substitution of the call arguments -/

theorem find?_snoc {α : Type} (l : List (FVarId × α)) (q : FVarId) (a : α) (p : FVarId) :
    (l ++ [(q, a)]).find? (·.1 == p) = (l.find? (·.1 == p)).or (if q == p then some (q, a) else none) := by
  rw [List.find?_append]
  simp only [List.find?_cons, List.find?_nil]
  cases l.find? (·.1 == p) <;> cases (q == p) <;> rfl

theorem symFind_rev {ρ : IEnv} : ∀ {ps : List FVarId} {act : List (Arg .impure)} {vs : List IVal},
    act.mapM (argVal ρ) = .ok vs → ∀ p,
    (IEnv.find? (ps.zip vs).reverse p = none ∧ symFind (ps.zip act).reverse p = none) ∨
    ∃ u a, IEnv.find? (ps.zip vs).reverse p = some u ∧ symFind (ps.zip act).reverse p = some a ∧
      argVal ρ a = .ok u
  | [], _, _, _, p => by left; simp [IEnv.find?, symFind]
  | _ :: _, [], vs, h, p => by
    cases h; left; simp [IEnv.find?, symFind]
  | q :: ps, a :: act, vs, h, p => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    have ih := symFind_rev (ps := ps) h3 p
    simp only [List.zip_cons_cons, List.reverse_cons, IEnv.find?, symFind, find?_snoc] at ih ⊢
    rcases ih with ⟨e1, e2⟩ | ⟨u, b, e1, e2, e3⟩
    · rw [Option.map_eq_none_iff] at e1 e2
      rw [e1, e2]
      by_cases hq : q = p
      · subst hq; right; exact ⟨v, a, by simp, by simp, h1⟩
      · left; simp [hq]
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp e1
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp e2
      rw [hx, hy]
      right; exact ⟨_, _, rfl, rfl, e3⟩

theorem argVal_subst {ρ : IEnv} {ps : List FVarId} {act : List (Arg .impure)} {vs : List IVal}
    (hact : act.mapM (argVal ρ) = .ok vs) {a : Arg .impure} {u : IVal}
    (h : argVal (LcnfProof.Impure.bindParams [] ps vs) a = .ok u) :
    argVal ρ (substArg ps act a) = .ok u := by
  cases a with
  | fvar p =>
    simp only [argVal, LcnfProof.Impure.bindParams, List.append_nil] at h
    simp only [substArg]
    rcases symFind_rev (ps := ps) hact p with ⟨e1, _⟩ | ⟨u', b, e1, e2, e3⟩
    · rw [e1] at h; cases h
    · rw [e1] at h; cases h; rw [e2]; exact e3
  | _ => simp only [argVal, substArg] at h ⊢; exact h

theorem argVals_subst {ρ : IEnv} {ps : List FVarId} {act : List (Arg .impure)} {vs : List IVal}
    (hact : act.mapM (argVal ρ) = .ok vs) {zs : Array (Arg .impure)} {us : List IVal}
    (h : argVals (LcnfProof.Impure.bindParams [] ps vs) zs = .ok us) :
    argVals ρ (zs.map (substArg ps act)) = .ok us := by
  unfold argVals at h ⊢
  rw [Array.toList_map]
  generalize zs.toList = l at h
  induction l generalizing us with
  | nil => exact h
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    rw [List.map_cons, List.mapM_cons, argVal_subst hact h1, ih h3]
    rfl

/-- A call of a wrapper returns the partial application of its body, in the parameters. -/
theorem wrap_call0 {P : IProg} {S : STab} {g : Name} {W : Wrap} (hW : wrapOf P S g = some W)
    {m : Nat} {vs : List IVal} {a : IVal} (h : callDecl P m g vs = .ok a) :
    ∃ d u, P.decl? g = some d ∧ W.ps = declParams d ∧ a = .pap W.g₂ (spv W.sp u) ∧
      argVals (LcnfProof.Impure.bindParams [] W.ps vs) W.zs = .ok u ∧ SpOK P S W.g₂ W.sp u := by
  unfold wrapOf at hW
  cases m with
  | zero => simp [callDecl] at h
  | succ k =>
    simp only [callDecl] at h
    cases hd : P.decl? g with
    | none => rw [hd] at hW; cases hW
    | some d =>
      rw [hd] at hW h
      simp only at hW h
      cases hv : d.value with
      | extern _ => rw [hv] at hW; cases hW
      | code b =>
        rw [hv] at hW h
        simp only at hW h
        split at h
        · obtain ⟨hps, us, e1, e2, e3⟩ := wrap_body hW h
          exact ⟨d, us, rfl, hps, e1, by rw [hps]; exact e2, e3⟩
        · cases h

theorem argVals_set_at {env : IEnv} {p : FVarId} {Fv : IVal} (hp : env.find? p = some Fv) :
    ∀ {l : List (Arg .impure)} {i : Nat} {us : List IVal},
    l[i]? = some (.fvar p) → l.mapM (argVal env) = .ok us →
    ∃ us', (l.set i .erased).mapM (argVal env) = .ok us' ∧ us = us'.set i Fv ∧ i < us'.length
  | [], _, _, h, _ => by simp at h
  | a :: l, 0, us, h, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.set_cons_zero]
    rw [List.mapM_cons] at hv
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp hv
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    simp only [argVal, hp] at h1
    cases h1
    refine ⟨.erased :: ws, ?_, by simp, by simp⟩
    rw [List.mapM_cons, h3]; rfl
  | a :: l, i + 1, us, h, hv => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ]
    rw [List.mapM_cons] at hv
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp hv
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    obtain ⟨us', e3, rfl, hi⟩ := argVals_set_at hp h h3
    refine ⟨v :: us', ?_, by simp, by simp [hi]⟩
    rw [List.mapM_cons, h1, e3]; rfl

theorem argVals_congr {env env' : IEnv} {zs : Array (Arg .impure)}
    (h : ∀ x, argsMention x zs = true → env.find? x = env'.find? x) :
    argVals env zs = argVals env' zs := by
  unfold argVals
  unfold argsMention at h
  generalize zs.toList = l at h ⊢
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    have e1 : argVal env a = argVal env' a := by
      cases a with
      | fvar x => simp only [argVal]; rw [h x (by simp)]
      | _ => rfl
    rw [e1, ih (fun x hx => h x (by simp only [List.any_cons] at hx ⊢; simp [hx]))]

theorem propIdx_spec {ps : List FVarId} {i : Nat} {zs : Array (Arg .impure)} {i' : Nat}
    (h : propIdx ps i zs = some i') :
    ∃ p, ps[i]? = some p ∧ zs.toList[i']? = some (.fvar p) := by
  unfold propIdx at h
  cases hp : ps[i]? with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only at h
    refine ⟨p, rfl, ?_⟩
    have := List.of_findIdx?_eq_some h
    revert this
    cases zs.toList[i']? with
    | none => intro this; cases this
    | some a =>
      cases a with
      | fvar q => intro this; simp only [beq_iff_eq] at this; subst this; rfl
      | _ => intro this; cases this

/-- **A call of a wrapper** returns the partial application of its body, with the arguments of
the call substituted. -/
theorem wrap_call {P : IProg} {S : STab} {g : Name} {W : Wrap} (hW : wrapOf P S g = some W)
    {m : Nat} {vs : List IVal} {a : IVal} (h : callDecl P m g vs = .ok a) {ρ : IEnv}
    {act : Array (Arg .impure)} (hact : argVals ρ act = .ok vs) :
    ∃ us, a = .pap W.g₂ (spv W.sp us) ∧ argVals ρ (W.zs.map (substArg W.ps act.toList)) = .ok us ∧
      SpOK P S W.g₂ W.sp us := by
  unfold wrapOf at hW
  cases m with
  | zero => simp [callDecl] at h
  | succ k =>
    simp only [callDecl] at h
    cases hd : P.decl? g with
    | none => rw [hd] at hW; cases hW
    | some d =>
      rw [hd] at hW h
      simp only at hW h
      cases hv : d.value with
      | extern _ => rw [hv] at hW; cases hW
      | code b =>
        rw [hv] at hW h
        simp only at hW h
        split at h
        · obtain ⟨hps, us, e1, e2, e3⟩ := wrap_body hW h
          refine ⟨us, e1, ?_, e3⟩
          rw [hps]
          exact argVals_subst hact e2
        · cases h

/-! ## Parameters of a specialized global -/

theorem find?_zip_rev_set_raw {x : FVarId} {a : IVal} : ∀ {ps : List FVarId} {L : List IVal}
    {i : Nat} {p : FVarId}, ps[i]? = some p → p ≠ x →
    (ps.zip (L.set i a)).reverse.find? (·.1 == x) = (ps.zip L).reverse.find? (·.1 == x)
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _ => by simp
  | q :: ps, v :: L, 0, p, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.set_cons_zero, List.zip_cons_cons, List.reverse_cons, find?_snoc]
    have : (q == x) = false := by simpa using hp
    simp [this]
  | q :: ps, v :: L, i + 1, p, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    have ih := find?_zip_rev_set_raw (L := L) (a := a) h hp
    simp only [List.set_cons_succ, List.zip_cons_cons, List.reverse_cons, find?_snoc]
    rw [ih]

theorem find?_zip_rev_set {x : FVarId} {a : IVal} {ps : List FVarId} {L : List IVal}
    {i : Nat} {p : FVarId} (h : ps[i]? = some p) (hp : p ≠ x) :
    IEnv.find? (ps.zip (L.set i a)).reverse x = IEnv.find? (ps.zip L).reverse x := by
  unfold IEnv.find?; rw [find?_zip_rev_set_raw h hp]

theorem find?_zip_rev_notin_raw {p : FVarId} : ∀ {ps : List FVarId} {L : List IVal},
    ps.contains p = false → (ps.zip L).reverse.find? (·.1 == p) = none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | q :: ps, v :: L, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff] at h
    have ih := find?_zip_rev_notin_raw (L := L) h.2
    simp only [List.zip_cons_cons, List.reverse_cons, find?_snoc]
    rw [ih]
    have : (q == p) = false := by
      cases e : (q == p)
      · rfl
      · simp only [beq_iff_eq] at e; subst e; simp at h
    simp [this]

theorem find?_zip_rev_last_raw {a : IVal} : ∀ {ps : List FVarId} {L : List IVal} {i : Nat}
    {p : FVarId}, ps[i]? = some p → (ps.drop (i + 1)).contains p = false → i < L.length →
    (ps.zip (L.set i a)).reverse.find? (·.1 == p) = some (p, a)
  | [], _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, hi => by simp at hi
  | q :: ps, v :: L, 0, p, h, hd, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.drop_succ_cons, List.drop_zero] at hd
    have h0 := find?_zip_rev_notin_raw (L := L) hd
    simp only [List.set_cons_zero, List.zip_cons_cons, List.reverse_cons, find?_snoc]
    rw [h0]; simp
  | q :: ps, v :: L, i + 1, p, h, hd, hi => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.drop_succ_cons] at hd
    simp only [List.length_cons] at hi
    have ih := find?_zip_rev_last_raw (L := L) (a := a) h hd (by omega)
    simp only [List.set_cons_succ, List.zip_cons_cons, List.reverse_cons, find?_snoc]
    rw [ih]; rfl

theorem find?_zip_rev_last {a : IVal} {ps : List FVarId} {L : List IVal} {i : Nat}
    {p : FVarId} (h : ps[i]? = some p) (hd : (ps.drop (i + 1)).contains p = false)
    (hi : i < L.length) : IEnv.find? (ps.zip (L.set i a)).reverse p = some a := by
  unfold IEnv.find?; rw [find?_zip_rev_last_raw h hd hi]; rfl

end Middle.M4.Uncurry
