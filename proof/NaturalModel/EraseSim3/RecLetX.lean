import NaturalModel.EraseSim3.RecHeadEnc
import EraseProof.Bridge.CasesWhred

/-!
# Recursor spines with extra arguments

`trM_recr_inv_rest`: a recursor spine with at least its arity translates to the Metalean `recr`
node applied to the translations of the extra arguments (`TrM.special`, `SatTr.recrSat`).
`orelD_recLetHX`: a recursor spine with let-bound minors and extra arguments under `recHeadEnc` (a functional motive,
e.g. a recursion that returns a function), from `orelD_recLetH` on the saturated spine and
`or_mkApps` for the extra arguments.
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

theorem trM_recr_inv_rest {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {R : Name} {us : List Level} {args : List Expr} {t : Metalean.Expr ζ lps.length n}
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))}
    (hB : B R = some (.recr η s orders)) (hlen : ι.recrEnd s ≤ args.length)
    (h : TrM E B lps Γ Δ (mkAppN (.const R us) args.toArray) t) :
    ∃ (ls : Fin ι.nlevels → Metalean.Level lps.length)
      (l : Metalean.Level lps.length) (mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat)
      (A : Fin (ι.recrEnd s) → Metalean.Expr ζ lps.length n)
      (mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Metalean.Expr ζ lps.length n)
      (rest : List (Metalean.Expr ζ lps.length n)),
      (∀ i : Fin (ι.recrEnd s), ∃ a, args[i.val]? = some a ∧ TrM E B lps Γ Δ a (A i)) ∧
      rest.length + ι.recrEnd s = args.length ∧
      (∀ (i : Nat) a a', args[ι.recrEnd s + i]? = some a → rest[i]? = some a' → TrM E B lps Γ Δ a a') ∧
      (∀ t c, (orders[t.val]?.bind (·[c.val]?)) = some (mo t c)) ∧
      (∀ t c, Metalean.Frontend.wrapCase (E.get η).block η ls
        (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
        (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) t c (mo t c)
        (A (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve) = .ok (mins t c)) ∧
      t = (Metalean.Expr.recr η s ls l
          (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
          (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) mins
          (fun i => A (Metalean.IndSig.RecrBinder.index i).resolve)
          (A (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve)).appList rest ∧
      ∃ us', RecrLevels (E.get η).block lps us l us' ∧ TrLevels lps us' ι.nlevels = some ls := by
  obtain ⟨init, last, rfl⟩ : ∃ init last, args = init ++ [last] := by
    rcases List.eq_nil_or_concat args with h0 | ⟨L, b, h1⟩
    · subst h0; simp at hlen
    · exact ⟨L, b, by rw [h1, List.concat_eq_append]⟩
  have hsp : SpecialHead B (mkAppN (.const R us) init.toArray) :=
    ⟨R, us, _, by rw [mkAppN_eq_foldl, foldl_app_getAppFn]; rfl, hB, rfl⟩
  have happ : mkAppN (.const R us) (init ++ [last]).toArray =
      .app (mkAppN (.const R us) init.toArray) last := by
    simp only [mkAppN_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [happ] at h
  generalize hx : Expr.app (mkAppN (.const R us) init.toArray) last = e at h
  cases h with
  | app hns => cases hx; exact absurd hsp hns
  | @special c us₂ _ _ _ as as' b _ hb _ hl hargs hsat =>
    rw [← happ, mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    obtain ⟨rfl, rfl, rfl⟩ := foldl_app_const_inj hx
    rw [hB] at hb
    cases hb
    cases hsat with
    | recrEta _ _ _ hlt => omega
    | recrSat mo A rest mins hrl htl hmo hw =>
      have hl2 : (init ++ [last]).length = ι.recrEnd s + rest.length := by
        rw [hl, List.length_append, List.length_ofFn]
      refine ⟨_, _, mo, A, mins, rest, fun i => ?_, ?_, ?_, hmo, hw, rfl, _, hrl, htl⟩
      · have hi : i.val < (init ++ [last]).length := by
          rw [hl2]; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
        refine ⟨_, List.getElem?_eq_getElem hi,
          hargs i.val _ (A i) (List.getElem?_eq_getElem hi) ?_⟩
        rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact i.isLt), List.getElem?_ofFn]
        split
        · rfl
        · exact absurd i.isLt ‹_›
      · rw [hl2, Nat.add_comm]
      · intro i a a' ha ha'
        refine hargs _ a a' ha ?_
        rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
        exact ha'
  | _ => cases hx

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **A recursor spine with let-bound minors and extra arguments** under the closed-head encoding. -/
theorem orelD_recLetHX (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {ps ms mins extra : List Expr} {maj : Expr} {extra' : List LBTerm}
    {mins' : List LBTerm} {maj' F : LBTerm} {minors : List Erasure.RecMinor} {P : LBTerm → Prop}
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B c = some (.recr η s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = 0)
    (hps : ps.length = ι.nparams) (hms : ms.length = 1) (hmins : mins.length = Fin.sum ι.nctors)
    (hlen' : mins.length = mins'.length) (hlenm : minors.length = mins'.length)
    (ihm : ∀ (i : Nat) a a', mins[i]? = some a → mins'[i]? = some a' →
      ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ a' ta)
    (ihM : ∀ Γ'' ta, TrM E B lps Γ'' Δ maj ta → ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ maj' ta)
    (hP : ∀ k σl σr, SD fl lenv (recHeadEnc Ep₀ Fr) Δ k σl σr → ∀ v,
      LBEval fl lenv (substl σl maj') v → P v)
    (hFr : Fr η s.val = F) (hF : closedn mins'.length F = true)
    (hfix : FixRel fl lenv mins'.length P F F) {defs : List (@FixDef LBTerm)} {idx : Nat}
    (hFfix : F = .fix defs idx) (hlx : extra.length = extra'.length)
    (ihx : ∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' →
      ∀ Γ'' ta, TrM E B lps Γ'' Δ x ta → ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ x' ta)
    {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ extra).toArray) t) :
    ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ
      (mkApps (recLets 0 (mins'.zip minors)
        (mkApps F ((List.nil ++ [maj']).map (lbLift mins'.length 0)))) extra') t := by
  have hc := recHeadEnc_closed hc₀ Fr
  have hsat : (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).length = ι.recrEnd s := by
    simp only [List.length_append, List.length_nil, List.length_singleton, hps, hms, hmins,
      Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd, Metalean.IndSig.motivesEnd, hni, hns]
  have hfull : (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ extra) =
      (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil) ++ extra := by simp
  obtain ⟨ls, l, mo, A, minsT, rest, hA, hrl, hrest, hmo, hw, rfl, us', hRL, hTL⟩ :=
    trM_recr_inv_rest (args := ps ++ ms ++ mins ++ List.nil ++ [maj] ++ extra) hB
      (by rw [hfull, List.length_append, hsat]; exact Nat.le_add_right _ _) ht
  have ht0 : TrM E B lps Γ' Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).toArray)
      ((Metalean.Expr.recr η s ls l
          (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
          (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) minsT
          (fun i => A (Metalean.IndSig.RecrBinder.index i).resolve)
          (A (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve)).appList List.nil) := by
    refine TrM.special hB rfl (as' := List.ofFn A ++ List.nil) (by rw [hsat, List.append_nil, List.length_ofFn]) ?_
      (SatTr.recrSat mo A List.nil minsT hRL hTL hmo hw)
    intro i a a' ha ha'
    have hi : i < ι.recrEnd s := by
      have := (List.getElem?_eq_some_iff.mp ha').1; simpa using this
    obtain ⟨a₀, ha₀, htr⟩ := hA ⟨i, hi⟩
    rw [hfull, List.getElem?_append_left (by rw [hsat]; exact hi), ha] at ha₀
    cases ha₀
    rw [List.append_nil, List.getElem?_ofFn] at ha'
    simp only [hi, dite_true, Option.some.injEq] at ha'
    rw [← ha']; exact htr
  have hhead := orelD_recLetH (Ep₀ := Ep₀) (Fr := Fr) (P := P) hcl hfl hc₀ hB hord hns hni hps hms hmins
    hlen' hlenm ihm ihM hP hFr hF hfix hFfix ht0
  simp only [mkApps, Metalean.Expr.appList_nil] at hhead
  have hrl' : rest.length = extra'.length := by
    rw [← hlx]
    have := hrl; rw [hfull, List.length_append, hsat] at this; omega
  have hF2 : List.Forall₂ (fun a b => closedn Δ.length a = true ∧ closedn n b = true ∧
      OR fl lenv (SD fl lenv (recHeadEnc Ep₀ Fr) Δ) a b) extra' (rest.map (erG (recHeadEnc Ep₀ Fr))) := by
    refine forall₂_of_getElem? (by simp [hrl']) fun i a b ha hb => ?_
    rw [List.getElem?_map] at hb
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨x, hx⟩ : ∃ x, extra[i]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlx]; exact (List.getElem?_eq_some_iff.mp ha).1)⟩
    have hx' : (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ extra)[ι.recrEnd s + i]? = some x := by
      rw [hfull, List.getElem?_append_right (by rw [hsat]; omega), hsat, Nat.add_sub_cancel_left]
      exact hx
    have hor := ihx i x a hx ha _ _ (hrest i x b₀ hx' hb₀)
    exact ⟨hor.1, erG_closed hc _, hor.2⟩
  refine ⟨?_, ?_⟩
  · refine cl_mkApps.mpr ⟨hhead.1, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := forall₂_mem_left hF2 x hx
    exact hy.1
  · rw [erG_appList]
    exact or_mkApps hcl hfl (SD.ok Δ) hF2 hhead.1 (erG_closed hc _) hhead.2

end NaturalModel.EraseSim3
