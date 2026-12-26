import NaturalModel.EraseSim4.TermsTS
import NaturalModel.EraseSim3.RecLetX
import NaturalModel.EraseSim3.CasesOnExtra
import EraseProof.Bridge.Apps

/-!
# Recursor spines with extra arguments, over a substitution relation

`ots_mkApps`: application spines in `OTS` at `piN`. `ortSM_recLetX`: the erasure rule for a recursor
spine as `let`s with extra arguments (a recursor whose motive is a function type `piN Es Bres`), from `ortSM_recLet` on the
saturated spine (`trM_recr_inv_rest`, as in `orelD_recLetHX`) and `ots_mkApps`.
-/

namespace NaturalModel.EraseSim4

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real NaturalModel.Asm

variable {ζ : Metalean.Sigs} {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}
variable {S : Nat → List LBTerm → List LBTerm → Prop}

theorem ots_mkApps (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr) :
    ∀ {As : List TyC} {B : TyC} {as as' : List LBTerm} {f f' : LBTerm},
      as.length = As.length → as'.length = As.length →
      (∀ (i : Nat) (A : TyC) (a a' : LBTerm), As[i]? = some A → as[i]? = some a → as'[i]? = some a' →
        OTS fl lenv T S nl nr A a a') →
      OTS fl lenv T S nl nr (piN As B) f f' → OTS fl lenv T S nl nr B (mkApps f as) (mkApps f' as')
  | [], _, [], [], _, _, _, _, _, hf => hf
  | [], _, _ :: _, _, _, _, h, _, _, _ => by simp at h
  | [], _, [], _ :: _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _, [], _, _, _, h, _, _, _ => by simp at h
  | _ :: _, _, _ :: _, [], _, _, _, h, _, _ => by simp at h
  | A :: As, B, a :: as, a' :: as', f, f', h₁, h₂, H, hf =>
    ots_mkApps hcl hfl hS (As := As) (as := as) (as' := as') (f := .app f a) (f' := .app f' a')
      (by simpa using h₁) (by simpa using h₂)
      (fun i A a a' hA ha ha' => H (i + 1) A a a' (by simpa using hA) (by simpa using ha)
        (by simpa using ha'))
      (ots_app hcl hfl hS hf (H 0 A a a' rfl rfl rfl))

/-- **The erasure rule for a recursor spine as `let`s, with extra arguments**, typed, over `Sb`. -/
theorem ortSM_recLetX (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ}
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    {c : Name} {us : List Level} {ps ms mins extra : List Expr} {maj : Expr}
    {mins' extra' : List LBTerm} {maj' F : LBTerm} {minors : List Erasure.RecMinor}
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B c = some (.recr η s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = 0)
    (hps : ps.length = ι.nparams) (hms : ms.length = 1) (hmins : mins.length = Fin.sum ι.nctors)
    (hlen' : mins.length = mins'.length) (hlenm : minors.length = mins'.length)
    {I : InductiveId} {pks : List TyC} {Es : List TyC} {Bres : TyC} {As : List TyC}
    (hAs : As.length = mins'.length)
    (ihm : ∀ (i : Nat) a a' (A : TyC), mins[i]? = some a → mins'[i]? = some a' → As[i]? = some A →
      ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → OTS fl lenv T Sb nl n A a' (erG (recEnc Ep₀ Fr) ta))
    (ihM : ∀ Γ'' ta, TrM E B lps Γ'' Δ maj ta → OTS fl lenv T Sb nl n (.ind I pks) maj' (erG (recEnc Ep₀ Fr) ta))
    (hFr : Fr η s.val = F) (hF : closedn mins'.length F = true)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) (piN Es Bres)) F F)
    (hlx : extra.length = extra'.length) (hEs : Es.length = extra.length)
    (ihx : ∀ (i : Nat) x x' (A : TyC), extra[i]? = some x → extra'[i]? = some x' → Es[i]? = some A →
      ∀ Γ'' ta, TrM E B lps Γ'' Δ x ta → OTS fl lenv T Sb nl n A x' (erG (recEnc Ep₀ Fr) ta))
    {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ extra).toArray) t) :
    OTS fl lenv T Sb nl n Bres
      (mkApps (recLets 0 (mins'.zip minors)
        (mkApps F ((List.nil ++ [maj']).map (lbLift mins'.length 0)))) extra')
      (erG (recEnc Ep₀ Fr) t) := by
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
  have hhead := ortSM_recLet hcl hfl hS (Ep₀ := Ep₀) (Fr := Fr) hB hord hns hni hps hms hmins
    hlen' hlenm hAs ihm ihM hFr hF hfix ht0
  have hrl' : rest.length = extra'.length := by
    rw [← hlx]
    have := hrl; rw [hfull, List.length_append, hsat] at this; omega
  rw [erG_appList]
  refine ots_mkApps hcl hfl hS (As := Es) (by omega) (by simp [hrl']; omega) ?_ hhead
  intro i Ai a b hAi ha hb
  rw [List.getElem?_map] at hb
  obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨x, hx⟩ : ∃ x, extra[i]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlx]; exact (List.getElem?_eq_some_iff.mp ha).1)⟩
  have hx' : (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ extra)[ι.recrEnd s + i]? = some x := by
    rw [hfull, List.getElem?_append_right (by rw [hsat]; omega), hsat, Nat.add_sub_cancel_left]
    exact hx
  exact ihx i x a Ai hx ha hAi _ _ (hrest i x b₀ hx' hb₀)

/-- **Extra arguments of a spine with a non-special head**: a relation at `piN Es Bres` of the
spine `mkAppN h pre` (at every translation) extends to `mkAppN h (pre ++ extra)`. -/
theorem ortSM_spineX (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    {Ep : ErParams ζ} {h : Expr} (hns : ¬ SpecialHead B h) {pre extra : List Expr}
    {extra' : List LBTerm} {f : LBTerm} {Es : List TyC} {Bres : TyC}
    (hhead : ∀ t0, TrM E B lps Γ' Δ (mkAppN h pre.toArray) t0 →
      OTS fl lenv T Sb nl n (piN Es Bres) f (erG Ep t0))
    (hlx : extra.length = extra'.length) (hEs : Es.length = extra.length)
    (ihx : ∀ (i : Nat) x x' (A : TyC), extra[i]? = some x → extra'[i]? = some x' → Es[i]? = some A →
      ∀ Γ'' ta, TrM E B lps Γ'' Δ x ta → OTS fl lenv T Sb nl n A x' (erG Ep ta))
    {t : Metalean.Expr ζ lps.length n} (ht : TrM E B lps Γ' Δ (mkAppN h (pre ++ extra).toArray) t) :
    OTS fl lenv T Sb nl n Bres (mkApps f extra') (erG Ep t) := by
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns _ ht
  have h1 := List.forall₂_take pre.length has
  have h2 := List.forall₂_drop pre.length has
  rw [List.take_left' rfl] at h1
  rw [List.drop_left' rfl] at h2
  have hhd := hhead _ (trM_spine_build hns hh h1)
  have hl2 := h2.length_eq
  rw [← List.take_append_drop pre.length as', EraseProof.TrApps.appList_append, erG_appList]
  refine ots_mkApps hcl hfl hS (As := Es) (by omega) (by simp only [List.length_map]; omega) ?_ hhd
  intro i A a b hA ha hb
  rw [List.getElem?_map] at hb
  obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨x, hx⟩ : ∃ x, extra[i]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlx]; exact (List.getElem?_eq_some_iff.mp ha).1)⟩
  obtain ⟨y, hy, hty⟩ := f2_get h2 hx
  rw [hy] at hb₀
  cases hb₀
  exact ihx i x a A hx ha hA _ _ hty

/-- **Extra arguments of a recursor spine**: a relation at `piN Es Bres` of the saturated spine
(at every translation) extends to the spine with extra arguments. -/
theorem ortSM_recrX (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    {Ep : ErParams ζ} {c : Name} {us : List Level} {sat extra : List Expr} {extra' : List LBTerm}
    {f : LBTerm} {Es : List TyC} {Bres : TyC}
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B c = some (.recr η s orders))
    (hsat : sat.length = ι.recrEnd s)
    (hhead : ∀ t0, TrM E B lps Γ' Δ (mkAppN (.const c us) sat.toArray) t0 →
      OTS fl lenv T Sb nl n (piN Es Bres) f (erG Ep t0))
    (hlx : extra.length = extra'.length) (hEs : Es.length = extra.length)
    (ihx : ∀ (i : Nat) x x' (A : TyC), extra[i]? = some x → extra'[i]? = some x' → Es[i]? = some A →
      ∀ Γ'' ta, TrM E B lps Γ'' Δ x ta → OTS fl lenv T Sb nl n A x' (erG Ep ta))
    {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (sat ++ extra).toArray) t) :
    OTS fl lenv T Sb nl n Bres (mkApps f extra') (erG Ep t) := by
  obtain ⟨ls, l, mo, A, minsT, rest, hA, hrl, hrest, hmo, hw, rfl, us', hRL, hTL⟩ :=
    trM_recr_inv_rest (args := sat ++ extra) hB
      (by rw [List.length_append, hsat]; exact Nat.le_add_right _ _) ht
  have ht0 : TrM E B lps Γ' Δ (mkAppN (.const c us) sat.toArray)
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
    rw [List.getElem?_append_left (by rw [hsat]; exact hi), ha] at ha₀
    cases ha₀
    rw [List.append_nil, List.getElem?_ofFn] at ha'
    simp only [hi, dite_true, Option.some.injEq] at ha'
    rw [← ha']; exact htr
  have hhd := hhead _ ht0
  have hrl' : rest.length = extra'.length := by
    rw [← hlx]
    have := hrl; rw [List.length_append, hsat] at this; omega
  rw [erG_appList]
  refine ots_mkApps hcl hfl hS (As := Es) (by omega) (by simp [hrl']; omega) ?_ hhd
  intro i Ai a b hAi ha hb
  rw [List.getElem?_map] at hb
  obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨x, hx⟩ : ∃ x, extra[i]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlx]; exact (List.getElem?_eq_some_iff.mp ha).1)⟩
  have hx' : (sat ++ extra)[ι.recrEnd s + i]? = some x := by
    rw [List.getElem?_append_right (by rw [hsat]; omega), hsat, Nat.add_sub_cancel_left]
    exact hx
  exact ihx i x a Ai hx ha hAi _ _ (hrest i x b₀ hx' hb₀)

section CtorP
variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- **The erasure rule for a constructor spine at any Metalean field order** (a permutation: every Lean field position is the
image of a Metalean one, `hsurj`), typed, at any depth: a saturated constructor spine (no extra arguments)
with the pipeline's parameters `□`, the Metalean field order the Lean order, under an encoding
that puts `□` for the parameters (`CtorEncP`). -/
theorem ortSM_ctorP (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep : ErParams ζ} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    (hEpP : CtorEncP B σ Ep) {c : Name} {us : List Level} {cv : ConstructorVal} {iid : InductiveId}
    (hfind : findDecl σ.decls c = some (.ctorInfo cv)) (hiid : IndIdOf σ cv.induct = some iid)
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {k : Fin (ι.nctors s)} {order : List Nat} (hB : B c = some (.ctor η s k order))
    (hnp : cv.numParams = ι.nparams)
    (hnf : cv.numFields = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields)
    (hsurj : ∀ j, j < cv.numFields → ∃ o, o < cv.numFields ∧ order[o]? = some j)
    {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv iid cv.cidx = some (mdecl, idecl, cdecl))
    (hmnp : mdecl.npars = cv.numParams) (hmna : cdecl.nargs = cv.numFields)
    {ps fts : List TyC} (hsig : T.sig iid ps cv.cidx = some fts) (hfts : fts.length = cv.numFields)
    {as : List Expr} {as' : List LBTerm} (hlen : as.length = cv.numParams + cv.numFields)
    (hlen' : as.length = as'.length) (hpar : ∀ i, i < cv.numParams → as'[i]? = some .box)
    (ih : ∀ (i : Nat) a a' (A : TyC), cv.numParams ≤ i → as[i]? = some a → as'[i]? = some a' →
      fts[i - cv.numParams]? = some A → ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → OTS fl lenv T Sb nl n A a' (erG Ep ta))
    {t : Metalean.Expr ζ lps.length n}
    (hrz : RzS fl lenv T Sb (.ind iid ps) (erG Ep t))
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) as.toArray) t) :
    OTS fl lenv T Sb nl n (.ind iid ps) (mkApps (.construct iid cv.cidx List.nil) as') (erG Ep t) := by
  obtain ⟨ls, ps', fds, recFds, fs, rest, rfl, hfs, hl, hargs, hperm⟩ :=
    trM_ctor_inv' hB (by omega) ht
  set np := cv.numParams with hnpd
  set m := (ι.ctors s k).nfields + (ι.ctors s k).nrecFields with hm
  have hps : (List.ofFn ps').length = np := by simp [hnp]
  have hrest : rest = List.nil := by
    apply List.eq_nil_of_length_eq_zero
    have := hl; simp only [List.length_append, List.length_ofFn] at this; omega
  subst hrest
  have hws : (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
      List.ofFn (fun f => erCoreG Ep (znG (recFds f)))) =
      List.ofFn (fun o => erG Ep (Fin.append fds recFds o)) := by
    rw [← List.ofFn_fin_append]
    congr 1
    funext o
    refine Fin.addCases (fun i => ?_) (fun i => ?_) o <;> simp [erG]
  set ws := List.ofFn (fun o => erG Ep (Fin.append fds recFds o)) with hwsdef
  obtain ⟨L, hEpL, hLlen, hLperm⟩ := hEpP c cv η s k order iid hfind hB hiid ws (by simp [hwsdef])
  have hLm : L.length = m := by rw [hLlen, hwsdef, List.length_ofFn]
  have hr : erG Ep ((Metalean.Expr.ctor η s k ls ps' fds recFds).appList List.nil) =
      mkApps (.construct iid cv.cidx List.nil) (List.replicate np .box ++ L) := by
    rw [erG_appList]
    show mkApps (Ep.ctor η s.val k.val (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
        List.ofFn (fun f => erCoreG Ep (znG (recFds f))))) _ = _
    rw [hws, hEpL]; rfl
  rw [hr] at hrz ⊢
  refine ots_ctorSpine hcl hfl hS hlk hsig (by omega) as' (List.replicate np .box ++ L) (by omega)
    (by simp [hLm]; omega) (fun q hq => ⟨hpar q (by omega), ?_⟩) ?_ hrz
  · have hq2 : q < np := by omega
    rw [List.getElem?_append_left (by simpa using hq2)]
    simp [hq2]
  · intro q a b A hq ha hb hA
    have hq' : q - np < m := by
      have := (List.getElem?_eq_some_iff.mp ha).1; omega
    obtain ⟨x, hx⟩ : ∃ x, as[q]? = some x := es_exists_getElem? (by have := (List.getElem?_eq_some_iff.mp ha).1; omega)
    obtain ⟨o, ho, hoj⟩ := hsurj (q - np) (by omega)
    have hLo := hLperm o (q - np) (by rw [hwsdef, List.length_ofFn]; omega) hoj
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate, hLo, hwsdef,
      List.getElem?_ofFn] at hb
    rw [dite_eq_left (show o < m by omega)] at hb
    simp only [Option.some.injEq] at hb
    obtain ⟨j, a₀, hj, hfa, hap⟩ := hperm ⟨o, by omega⟩
    rw [hoj] at hj
    cases hj
    have ha₀ : (List.ofFn ps' ++ fs ++ List.nil)[q]? = some a₀ := by
      rw [List.append_nil, List.getElem?_append_right (by simp; omega)]
      simpa [hnp] using hfa
    have hta := hargs q x a₀ hx ha₀
    rw [← hb, hap]
    exact ih q x a A (by omega) hx ha (by rw [← hmnp]; exact hA) _ _ hta

end CtorP

end NaturalModel.EraseSim4
