import NaturalModel.EraseSim2.TermsD
import NaturalModel.EraseSim.Ctor

/-!
# The constructor case of the term lemma

`ctor2_field` proves the constructor case of `ErasesSim2Open` for the `construct` encoding of
constructors (`Ep.ctor η s c ws = mkApps (construct iid c []) (□^npars ++ ws)`, the hypothesis of
`ctorEnc_id`) when the Metalean field order is the Lean order (`hord`), from the
induction hypotheses of the arguments, with the pipeline's parameters `□` (`PBL`).
`or_mkApps`: application spines of related heads and arguments are related.
-/

namespace NaturalModel.EraseSim2

open Lean EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real NaturalModel.Asm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo} {σ : EvalEnv} {Ep : ErParams ζ}

/-- The constructor encoding puts `□` for the parameters and the fields in Lean's order: the
Metalean field `o` (`order[o] = j`) at Lean position `j`. -/
def CtorEncP (B : Binds ζ) (σ : EvalEnv) (Ep : ErParams ζ) : Prop :=
  ∀ (C : Name) (cv : ConstructorVal) {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (k : Fin (ι.nctors s))
    (order : List Nat) (iid : InductiveId), findDecl σ.decls C = some (.ctorInfo cv) →
    B C = some (.ctor η s k order) → IndIdOf σ cv.induct = some iid → ∀ ws : List LBTerm,
    ws.length = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields →
    ∃ L : List LBTerm, Ep.ctor η s.val k.val ws =
        mkApps (.construct iid cv.cidx List.nil) (List.replicate cv.numParams .box ++ L) ∧
      L.length = ws.length ∧ ∀ o j, o < ws.length → order[o]? = some j → L[j]? = ws[o]?

/-- `CtorEncP` for the encoding when the Metalean order is the Lean order. -/
theorem ctorEncP_id
    (hord : ∀ (C : Name) {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (order : List Nat), B C = some (.ctor η s k order) →
      ∀ o, o < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields → order[o]? = some o)
    (hEp : ∀ (C : Name) (cv : ConstructorVal) {ι : Metalean.IndSig}
      (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (k : Fin (ι.nctors s))
      (order : List Nat) (iid : InductiveId), findDecl σ.decls C = some (.ctorInfo cv) →
      B C = some (.ctor η s k order) → IndIdOf σ cv.induct = some iid → ∀ ws,
      Ep.ctor η s.val k.val ws =
        mkApps (.construct iid cv.cidx List.nil) (List.replicate cv.numParams .box ++ ws)) :
    CtorEncP B σ Ep := by
  intro C cv ι η s k order iid h₁ hB h₃ ws hws
  refine ⟨ws, hEp C cv η s k order iid h₁ hB h₃ ws, rfl, fun o j ho hj => ?_⟩
  rw [hord C η s k order hB o (by omega)] at hj
  cases hj
  rfl

theorem ctor2_field (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hc : Ep.Closed) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hnpI : ∀ C cv iid, findDecl σ.decls C = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid →
      npOf lenv iid = cv.numParams)
    (hEpP : CtorEncP B σ Ep) :
    ∀ {n : Nat} {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {as : List Expr} {as' : List LBTerm} {cv : ConstructorVal}
    {iid : InductiveId} {t : Metalean.Expr ζ lps.length n},
    findDecl σ.decls c = some (.ctorInfo cv) → ¬ PropInductive E B cv.induct →
    IndIdOf σ cv.induct = some iid → cv.numParams + cv.numFields ≤ as.length →
    as.length = as'.length → LetCtx Δ →
    (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesDeps E B σ lenv a' →
      PBL lenv false a' → coreL a' = true → ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta →
        ORelD fl lenv Ep Δ a' ta) →
    ErasesDeps E B σ lenv (mkApps (.construct iid cv.cidx List.nil) as') →
    ∀ {top : Bool}, PBL lenv top (mkApps (.construct iid cv.cidx List.nil) as') →
    coreL (mkApps (.construct iid cv.cidx List.nil) as') = true →
    TrM E B lps Γ' Δ (mkAppN (.const c us) as.toArray) t →
    ORelD fl lenv Ep Δ (mkApps (.construct iid cv.cidx List.nil) as') t := by
  intro n Γ' Δ c us as as' cv iid t h₁ _ h₃ h₄ h₅ _ ih hdd top hpb hcore ht
  obtain ⟨ι, η, s, k, order, hB, hcidx, hnpar, hnf, hmo, -⟩ :=
    henv.lookup_ctor (Extend.findDecl_sub hsub h₁)
  obtain ⟨ls, ps, fds, recFds, fs, rest, rfl, hfs, hl, hargs, hperm⟩ :=
    trM_ctor_inv' hB (by omega) ht
  obtain ⟨hpar, hpargs⟩ := hpb.spine_inv
  rw [hnpI c cv iid h₁ h₃] at hpar
  have hps : (List.ofFn ps).length = cv.numParams := by simp [hnpar]
  set np := cv.numParams with hnp
  set m := (ι.ctors s k).nfields + (ι.ctors s k).nrecFields with hm
  have hlen : as'.length = np + m + rest.length := by
    rw [← h₅, hl, List.length_append, List.length_append, hfs, hps]
  -- the right side as one spine
  have hws : (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
      List.ofFn (fun f => erCoreG Ep (znG (recFds f)))) =
      List.ofFn (fun o => erG Ep (Fin.append fds recFds o)) := by
    rw [← List.ofFn_fin_append]
    congr 1
    funext o
    refine Fin.addCases (fun i => ?_) (fun i => ?_) o <;> simp [erG]
  set ws := List.ofFn (fun o => erG Ep (Fin.append fds recFds o)) with hwsdef
  obtain ⟨L, hEpL, hLlen, hLperm⟩ := hEpP c cv η s k order iid h₁ hB h₃ ws (by simp [hwsdef, hm])
  have hperm' : order.Perm (List.range m) := by
    obtain ⟨_, _, _, _, _, _, _, hp⟩ := hmo
    exact hp
  have hsurj : ∀ j, j < m → ∃ o, o < m ∧ order[o]? = some j := by
    intro j hj
    have : j ∈ order := hperm'.mem_iff.mpr (List.mem_range.mpr hj)
    obtain ⟨o, ho, he⟩ := List.getElem_of_mem this
    exact ⟨o, by rw [hperm'.length_eq, List.length_range] at ho; exact ho,
      List.getElem?_eq_some_iff.mpr ⟨ho, he⟩⟩
  have hr : erG Ep ((Metalean.Expr.ctor η s k ls ps fds recFds).appList rest) =
      mkApps (.construct iid cv.cidx List.nil) (List.replicate np .box ++ L ++ rest.map (erG Ep)) := by
    rw [erG_appList]
    show mkApps (Ep.ctor η s.val k.val (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
        List.ofFn (fun f => erCoreG Ep (znG (recFds f))))) _ = _
    rw [hws, hEpL, ← es_mkApps_append, List.append_assoc]
  -- pointwise relation of the arguments
  set rhs := List.replicate np LBTerm.box ++ L ++ rest.map (erG Ep) with hrhs
  have hLm : L.length = m := by rw [hLlen, hwsdef, List.length_ofFn]
  have hrlen : rhs.length = np + m + rest.length := by simp [hrhs, hLm]; omega
  have hLws : ∀ j, j < m → ∃ o, ∃ ho : o < m, L[j]? = some (erG Ep (Fin.append fds recFds ⟨o, ho⟩)) ∧
      order[o]? = some j := by
    intro j hj
    obtain ⟨o, ho, hoj⟩ := hsurj j hj
    refine ⟨o, ho, ?_, hoj⟩
    rw [hLperm o j (by rw [hwsdef, List.length_ofFn]; exact ho) hoj, hwsdef, List.getElem?_ofFn]
    simp [ho]
    exact ho
  have hrc : ∀ b ∈ rhs, closedn n b = true := by
    intro b hb
    simp only [hrhs, List.mem_append, List.mem_replicate, List.mem_map] at hb
    rcases hb with (⟨-, rfl⟩ | hb) | ⟨r, -, rfl⟩
    · rfl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨o, ho, he, -⟩ := hLws j (by rw [← hLm]; exact hj)
      rw [List.getElem?_eq_getElem hj] at he
      rw [Option.some.inj he]
      exact erG_closed hc _
    · exact erG_closed hc _
  have harg : ∀ (i : Nat) (x a : Expr) (a₀ : Metalean.Expr ζ lps.length n) (y : LBTerm),
      as[i]? = some x → as'[i]? = some y → (List.ofFn ps ++ fs ++ rest)[i]? = some a₀ →
      ORelD fl lenv Ep Δ y a₀ := by
    intro i x a a₀ y hx hy ha₀
    have hmy := List.mem_of_getElem? hy
    exact ih i x y hx hy (deps_mkApps_args hdd y hmy) (hpargs y hmy) (coreL_mkApps_args hcore y hmy)
      _ _ (hargs i x a₀ hx ha₀)
  have hF : ∀ (i : Nat) a b, as'[i]? = some a → rhs[i]? = some b → closedn Δ.length a = true ∧
      closedn n b = true ∧ ((i < npOf lenv iid ∧ b = .box ∧ LValL lenv a) ∨
        OR fl lenv (SD fl lenv Ep Δ) a b) := by
    intro i a b ha hb
    have hib : i < np + m + rest.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨x, hx⟩ : ∃ x, as[i]? = some x := es_exists_getElem? (by rw [h₅]; omega)
    by_cases hi : i < np
    · have hb' : b = .box := by
        rw [hrhs, List.append_assoc, List.getElem?_append_left (by simpa using hi)] at hb
        simp only [List.getElem?_replicate, hi, ite_true, Option.some.injEq] at hb
        exact hb.symm
      have ha' : LValL lenv a :=
        hpar a (List.mem_of_getElem? (by rw [List.getElem?_take, if_pos hi]; exact ha))
      have hip : i < ι.nparams := by rw [← hnpar]; exact hi
      have ha₀ : (List.ofFn ps ++ fs ++ rest)[i]? = some (ps ⟨i, hip⟩) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
        simp [hip]
      subst hb'
      exact ⟨(harg i x x _ a hx ha ha₀).1, rfl, .inl ⟨by rw [hnpI c cv iid h₁ h₃]; exact hi, rfl, ha'⟩⟩
    · refine ⟨?_, hrc b (List.mem_of_getElem? hb), .inr ?_⟩ <;>
      (by_cases hi' : i < np + m
       · have hj : i - np < m := by omega
         obtain ⟨o, ho, hLo, hoj⟩ := hLws (i - np) hj
         obtain ⟨j', a₀, hj', hfa, hap⟩ := hperm ⟨o, ho⟩
         rw [hoj] at hj'
         cases hj'
         have hb' : b = erG Ep a₀ := by
           rw [hrhs, List.append_assoc, List.getElem?_append_right (by simp; omega),
             List.getElem?_append_left (by simp; omega)] at hb
           simp only [List.length_replicate] at hb
           rw [hLo, Option.some.injEq] at hb
           rw [← hb, hap]
         have ha₀ : (List.ofFn ps ++ fs ++ rest)[i]? = some a₀ := by
           rw [List.append_assoc, List.getElem?_append_right (by omega),
             List.getElem?_append_left (by omega)]
           simpa [hps] using hfa
         subst hb'
         first | exact (harg i x x a₀ a hx ha ha₀).1 | exact (harg i x x a₀ a hx ha ha₀).2
       · obtain ⟨r, hr'⟩ : ∃ r, rest[i - np - m]? = some r := es_exists_getElem? (by omega)
         have hb' : b = erG Ep r := by
           rw [hrhs, List.getElem?_append_right (by simp; omega)] at hb
           simp only [List.length_append, List.length_replicate, hLm,
             List.getElem?_map] at hb
           rw [show i - (np + m) = i - np - m by omega, hr'] at hb
           simp only [Option.map_some, Option.some.injEq] at hb
           exact hb.symm
         have ha₀ : (List.ofFn ps ++ fs ++ rest)[i]? = some r := by
           rw [List.getElem?_append_right (by simp [hps, hfs]; omega)]
           simp only [List.length_append, hps, hfs]
           rw [show i - (np + m) = i - np - m by omega]
           exact hr'
         subst hb'
         first | exact (harg i x x r a hx ha ha₀).1 | exact (harg i x x r a hx ha ha₀).2)
  refine ⟨?_, ?_⟩
  · rw [cl_mkApps]
    exact ⟨rfl, fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨b, hb⟩ : ∃ b, rhs[i]? = some b := es_exists_getElem? (by rw [hrlen, ← hlen]; exact hi)
      exact (hF i _ b (List.getElem?_eq_getElem hi) hb).1⟩
  · rw [hr]
    exact or_spine_ctor hcl hfl (SD.ok Δ) as' rhs (by rw [hlen, hrlen]) hF

end NaturalModel.EraseSim2
