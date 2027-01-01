import EraseProof.Machine.Iface10.RecStep
import EraseProof.Core.MinorTyped
import LeanToLambdaBox.Erasure.Route6Test

/-!
# Recursors with induction hypotheses at any field position

* `RecSimpleT1`: a recursor `T.rec`, `T ≠ Nat`, of a single inductive whose induction hypotheses take
  no arguments (`binders = []`), at any field position, which eliminates into every sort and which
  `visitRec` does not keep as a constant. `recSimpleT1B` is a sound Boolean check of it
  (`recSimpleT1B_sound`).
* `rec_args_typedTM`: the arguments of a typed recursor spine are translated and typed, if its minor
  premises are typed (`MinorCheck.MinorsTyped`). No condition is put on the field positions of the
  induction hypotheses.

Counterpart: none in MetaRocq (PCUIC keeps constructor arguments in declaration order).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface11

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame EraseProof.Machine.Iface10

/-- **A recursor of a single inductive whose induction hypotheses take no arguments**, at any field
position (`Iface10.RecSimple1` without the condition that they are about the last fields).
Counterpart: none in MetaRocq. -/
def RecSimpleT1 (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Prop :=
  ∃ (T : Name) (iv : InductiveVal) (cvs : List ConstructorVal) (motives : List (List Name))
    (minors : List RecMinor), rv.all = [T] ∧ c = mkRecName T ∧ T ≠ ``Nat ∧
    (evalEnvOf view cfg decls).recBlock? rv = some ([iv], cvs) ∧
    recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) ∧
    (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) ∧
    recStaysConstant cfg.nat rv ([iv]) cvs = false ∧ rv.levelParams.length ≠ iv.levelParams.length

/-- **The check of `RecSimpleT1`.** Counterpart: none. -/
def recSimpleT1B (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Bool :=
  match rv.all with
  | [T] =>
    match (evalEnvOf view cfg decls).recBlock? rv with
    | some ([iv], cvs) =>
      match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
      | some (_, minors) =>
        decide (c = mkRecName T) && decide (T ≠ ``Nat) &&
          decide (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) &&
          !recStaysConstant cfg.nat rv ([iv]) cvs &&
          decide (rv.levelParams.length ≠ iv.levelParams.length)
      | none => false
    | _ => false
  | _ => false

/-- **The conditions of route 6 at a recursor, on the declarations**: the shape of the block, a
constructor without recursive fields, and the field types, which are read on the closure with the
recursors of its inductive types (`viewRecsE`). Counterpart: none. -/
def route6SB (view : EnvView) (decls : List ConstantInfo) (rv : RecursorVal) : Bool :=
  match recBlockE decls rv with
  | some (ivs, cvs) => recShapeGenE rv ivs cvs && noRecCtorE rv ivs cvs &&
      ctorSortFieldsE (decls ++ viewRecsE view decls) rv ivs cvs
  | none => false

/-- **`recSimpleT1B` is sound.** Counterpart: none. -/
theorem recSimpleT1B_sound {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {c : Name} {rv : RecursorVal} (h : recSimpleT1B view cfg decls c rv = true) :
    RecSimpleT1 view cfg decls c rv := by
  unfold recSimpleT1B at h
  split at h
  · rename_i T hall
    split at h
    · rename_i iv cvs hblk
      split at h
      · rename_i motives minors hsh
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨hcT, hTN⟩, hb⟩, hnsc⟩, hlp⟩ := h
        exact ⟨T, iv, cvs, motives, minors, hall, hcT, hTN, hblk, hsh, hb, hnsc, hlp⟩
      · cases h
    · cases h
  · cases h

/-- The shape is an instance (induction hypotheses about the last fields take no
arguments). Counterpart: none. -/
theorem _root_.EraseProof.Machine.Iface10.RecSimple1.toT {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {c : Name} {rv : RecursorVal} (h : RecSimple1 view cfg decls c rv) :
    RecSimpleT1 view cfg decls c rv := by
  obtain ⟨T, iv, cvs, motives, minors, hall, hcT, hTN, hblk, hsh, hihs, hnsc, hlp⟩ := h
  refine ⟨T, iv, cvs, motives, minors, hall, hcT, hTN, hblk, hsh, fun mi hmi h hh => ?_, hnsc, hlp⟩
  have hm : (h.field, h.binders) ∈ mi.ihs.map (fun h => (h.field, h.binders)) :=
    List.mem_map.2 ⟨h, hh, rfl⟩
  rw [hihs mi hmi] at hm
  obtain ⟨f, -, hf⟩ := List.mem_map.1 hm
  exact (Prod.mk.inj hf).2.symm

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The arguments of a recursor spine are typed from the typing of its minors**.
Counterpart: none. -/
theorem rec_args_typedTM (hG : CoreEnvM E B P decls view cfg) {c : Name}
    {us : List Level} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t U : Metalean.Expr ζ lps.length n} (_hΓ : E[Γ] ⊢ ok)
    (hfn : e.getAppFn = .const c us) (he : TrM E B lps Γ Δ e t) (ht : E[Γ] ⊢ t : U)
    (hchk : MinorCheck.MinorsTyped E Γ B Δ rv e) :
    ∀ a ∈ Steps.spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, -⟩ := hIB.recr s
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact Steps.mkAppN_spine e
  have he' := he
  rw [← hsp] at he'
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hBc rfl he'
  have htyped : ∀ a' ∈ as', ∃ A, E[Γ] ⊢ a' : A := by
    cases hsat with
    | recrEta => exact (InstPre.appList_inv ht).2
    | recrSat mo A rest mins hRL hls hmo hw =>
      obtain ⟨⟨F, hF⟩, hrest⟩ := InstPre.appList_inv ht
      obtain ⟨-, hps, hms, -, his, hmaj⟩ := Metalean.Defeq.recr_typed hG.wf hF
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        obtain ⟨b, rfl⟩ := Metalean.IndSig.RecrBinder.resolve_surjective i
        cases b with
        | param p => exact ⟨_, hps p⟩
        | motive t => exact ⟨_, hms t⟩
        | case t c =>
          have hjl : ((Metalean.IndSig.RecrBinder.case (s := s) t c).resolve).val <
              (List.ofFn A).length := by rw [List.length_ofFn]; exact Fin.isLt _
          have hj : (List.ofFn A ++ rest)[((Metalean.IndSig.RecrBinder.case (s := s) t c).resolve).val]? =
              some (A (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve) := by
            rw [List.getElem?_append_left hjl, List.getElem?_ofFn]
            simp only [Fin.is_lt, ↓reduceDIte]
          obtain ⟨a₀, ha₀⟩ : ∃ a₀, (Steps.spineArgs e)[((Metalean.IndSig.RecrBinder.case
              (s := s) t c).resolve).val]? = some a₀ :=
            ⟨_, List.getElem?_eq_getElem (by rw [hlen]; simp at hjl ⊢; omega)⟩
          have hval : ((Metalean.IndSig.RecrBinder.case (s := s) t c).resolve).val =
              ι.nparams + ι.nsorts + (Fin.encodeSigma ι.nctors ⟨t, c⟩).val := by
            simp [Metalean.IndSig.motivesEnd]
          have hlt := (Fin.encodeSigma ι.nctors ⟨t, c⟩).isLt
          have hmin : (Rs s).numMinors = Fin.sum ι.nctors := by
            rw [hRmin, CasesWhred.fin_sum_eq]
          exact hchk _ a₀ ha₀ (by rw [hval, hRnp, hRnm]; omega)
            (by rw [hval, hRnp, hRnm, hmin]; omega) _ (hargs _ a₀ _ ha₀ hj)
        | index i => exact ⟨_, his i⟩
        | major => exact ⟨_, hmaj⟩
      · exact hrest a ha
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  exact ⟨a', hargs i a a' hi ha', htyped a' (List.mem_of_getElem? ha')⟩

/-- **The recursor step at `RecSimpleT1` under the core's hook `TravMinorsTyped`**
(`exprSpecNR_recS1` with the arguments typed by `rec_args_typedTM`, at any position of the induction
hypotheses). Counterpart: `StepsG.visitApp_recT` (`Core/MinorTyped.lean`); the core's indexed step
`StepsIdx.visitRec_spec_idxS`. -/
theorem exprSpecNR_recT1 (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) (hS : RecSimpleT1 view cfg decls c rv)
    (htm : MinorCheck.TravMinorsTyped E B decls) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  obtain ⟨T, iv, cvs, motives, minors, hall, hcT, hTN, hblk, hsh, hbnd0, hnsc, hlp⟩ := hS
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hor2 : (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true ∧ r = .box ∧ st' = st ∧
      ps' = ps) ∨ (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false ∧
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) := by
    cases e with
    | app f a => rw [visitExpr] at hrun; exact oracle_run hrun
    | const c' us' => rw [visitExpr] at hrun; exact oracle_run hrun
    | _ => simp [Lean.Expr.getAppFn] at hfn
  rcases hor2 with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ Steps.spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  obtain ⟨-, hfA⟩ := hQ (Q := FixUs tc lps) (fun _ _ h => FixUs.app h) hfu
  obtain ⟨U, hU⟩ := ht
  have htyped := rec_args_typedTM hG hrv (by rw [hall]; exact List.mem_singleton_self T) hcT hblk
    hctx.wf hfn he hU (htm hctx.wf hfn hrv he ⟨U, hU⟩)
  have hargs : ∀ a ∈ Steps.spineArgs e, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hqA a ha, htyped a ha⟩
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ f1 =>
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  cases f1 with
  | zero => rw [visitConstApp] at hrun; cases hrun
  | succ f2 =>
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  rename_i c' us' hc'
  rw [hfn] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) c) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls c, st), ps) = _; rw [hci], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) c) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls c, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) c) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.recInfo rv), st), ps) by
    show Except.ok ((findConst decls c, st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hrv], ok_bind'] at hrun
  dsimp only at hrun
  have hbnd : ∀ motives' minors', recShape rv.numParams rv.numMotives rv.type
      (cvs.map (·.numFields)) = some (motives', minors') → ∀ mi ∈ minors', ∀ h ∈ mi.ihs,
        h.binders = [] := by
    intro m' mi' hs mi hmi h hh
    rw [hsh] at hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact hbnd0 mi hmi h hh
  exact visitRecNR_spec_idxS hG hRk hQfv (fun m hm x => ih.expr m (by omega) x) hrv
    (by rw [hall]; exact List.mem_singleton_self T) hcT hblk hall hTN rfl
    (RecWhred.recBlock?_single hall hblk).1 hbnd hnsc hlp hfn he ⟨U, hU⟩ hctx hargs hfA hok hR hrun

end

end EraseProof.Machine.Iface11
