import EraseProof.Machine.CasesSpine
import MetaleanExt.Compat.Typing.Inversion

/-!
# Evaluation of a λ□ constructor application in the setting `nat := .machine`

`LBEvalS` is the λ□ evaluation with a realizer for axioms, here the realizer `RNatS` of the `Nat`
operations. `evalS_construct`: a constructor applied to at most its arity of arguments evaluates to
the constructor applied to the values of the arguments. Reference: MetaRocq's rule
`eval_construct`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **An erasure of a saturated constructor spine** of an inductive other than `Nat` is `□` or
the λ□ constructor applied to erasures of the arguments (`Erases.ctor_inv`). -/
theorem ErasesM.ctor_inv (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {c : Name} {cv : ConstructorVal}
    {us : List Level} {as : List Lean.Expr} {tb : LBTerm}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hnN : cv.induct ≠ ``Nat)
    (hle : cv.numParams + cv.numFields ≤ as.length) (hΔ : ∀ y, Δ.findFix y = none)
    (h : ErasesM E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
      ∃ iid as', ¬ PropInductive E B cv.induct ∧ IndIdOf σ cv.induct = some iid ∧
        tb = mkApps (.construct iid cv.cidx List.nil) as' ∧ as.length = as'.length ∧
        ∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesM E B lps σ Γ Δ a a' := by
  have inj : ∀ {c' : Name} {us' : List Level} {as' : List Lean.Expr},
      mkAppN (.const c' us') as'.toArray = mkAppN (.const c us) as.toArray →
        c' = c ∧ us' = us ∧ as' = as := fun hx => by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact foldl_app_const_inj hx
  have hfn0 := SrcDefeq.getAppFn_mkAppN_const c us as
  have hsa : specialArity σ c = some (cv.numParams + cv.numFields) := by
    simp [specialArity, hc]
  generalize hx : mkAppN (Lean.Expr.const c us) as.toArray = x at h
  have hfn : x.getAppFn = .const c us := hx ▸ hfn0
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | quotMk hq | quotLift hq | recLet hq | recFix hq | natRec hq =>
    obtain ⟨rfl, -, -⟩ := inj hx.symm
    rw [hc] at hq; cases hq
  | ctor hc' _ hnp hid _ hlen hall =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx.symm
    rw [hc] at hc'
    cases hc'
    exact .inr ⟨_, _, hnp, hid, rfl, hlen, hall⟩
  | app hns => exact absurd ⟨c, us, hfn, .inl ⟨cv, hc⟩⟩ hns
  | const _ hsa' =>
    cases hfn
    rw [hsa] at hsa'
    cases hsa'
  | fixVar _ _ hF => rw [hΔ] at hF; cases hF
  | constFix hci hdef =>
    cases hfn
    rw [hc] at hci
    cases hci
    cases hdef
  | cases hco | casesReduced hco | casesNat hco =>
    obtain ⟨rfl, -, -⟩ := inj hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    rw [hc] at hd
    cases hd
  | eta heta =>
    obtain ⟨rfl, -, rfl⟩ := inj hx.symm
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt heta
    rw [hsa] at har
    cases har
    omega
  | natZero =>
    cases hfn
    obtain ⟨⟨cv', hcv', -, hind, -, -⟩, -⟩ := H.natDecl
    rw [hc] at hcv'; cases hcv'
    exact absurd hind hnN
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    obtain ⟨-, ⟨cv', hcv', -, hind, -, -⟩⟩ := H.natDecl
    rw [hc] at hcv'; cases hcv'
    exact absurd hind hnN
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn

/-- λ□ (`LBEvalS`) evaluates a constructor applied to arguments that evaluate, one by one, up to
the constructor's arity. -/
theorem evalS_construct {iid : InductiveId} {c : Nat}
    {mib : MutualInductiveBody} {ob : OneInductiveBody} {cb : ConstructorBody}
    (hlk : lookupCtor lenv iid c = some (mib, ob, cb)) :
    ∀ (as vs : List LBTerm), as.length = vs.length → as.length ≤ mib.npars + cb.nargs →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v →
        LBEvalS RNatS defaultFlags lenv a v) →
      LBEvalS RNatS defaultFlags lenv (mkApps (.construct iid c List.nil) as)
        (mkApps (.construct iid c List.nil) vs) := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro vs hl _ _
    obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero hl.symm
    exact .atom (by simp [mkApps, lbAtom, defaultFlags, hlk])
  | append_singleton as a ih =>
    intro vs hl hle hall
    obtain ⟨vs, v, rfl⟩ : ∃ vs' v, vs = vs' ++ [v] := by
      rcases SimCases.eq_nil_or_snoc vs with rfl | h
      · simp at hl
      · exact h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
    obtain ⟨hall', hav⟩ := SimCases.forall_snoc hl hall
    rw [SimCases.mkApps_snoc, SimCases.mkApps_snoc]
    simp only [List.length_append, List.length_singleton] at hle
    exact .construct rfl hlk (ih vs hl (by omega) hall') (by omega) hav

/-- The erased block of a constructor that λ□ reaches through its erased dependencies. -/
theorem depsM_construct (hbinj : BlockNamesInj σ.decls) {T : Name}
    {iid : InductiveId} {c : Nat} {args : List LBTerm} (hid : IndIdOf σ T = some iid)
    (h : ErasesDepsM E B σ lenv (.construct iid c args)) : ErasesInd E B σ lenv T := by
  cases h with
  | construct hid' hind => rw [SimInd.indIdOf_inj hbinj hid' hid] at hind; exact hind

/-- **A constructor value** (`SrcEvalM.ctor`). -/
theorem simM_ctor (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) {c : Name} {us : List Level} {cv : ConstructorVal}
    {as vs : List Lean.Expr} (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hnN : cv.induct ≠ ``Nat)
    (hlen : as.length = cv.numParams + cv.numFields) (hlen' : as.length = vs.length)
    (hev : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v →
      SrcEvalM σ (SrcConv E B lps) a v)
    (ih : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SimM E B lps σ lenv a v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray) := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray)
      (mkAppN (.const c us) vs.toArray) := .ctor hc hnN hlen hlen' hev
  have hnl : ∀ x, mkAppN (Lean.Expr.const c us) vs.toArray ≠ .lit (.natVal x) := fun x h =>
    CasesWhred.ne_mkAppN_const (fun _ _ h => by cases h) h.symm
  rcases ErasesM.ctor_inv H hc hnN (by omega) (fun _ => rfl) her with ⟨rfl, hbx⟩ |
    ⟨iid, as', hnp, hid, rfl, hlen'', hall⟩
  · exact simM_box H sr hsrc hbx
  obtain ⟨ι, η, s, k, o, hB, -, -, -, hmo, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
  obtain ⟨bs', hlb, hargs, hsat⟩ := TrM.special_inv hB rfl he
  have htyped := SrcDefeq.satTr_ctor_typed hmo hsat ht
  obtain ⟨hd0, hdargs⟩ := ErasesDepsM.mkApps_iff.1 hdeps
  have hind := depsM_construct hbinj hid hd0
  obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, -⟩ := SimInd.lookupCtor_of henv hsub hc hid hind
  have hstep : ∀ i, i < as.length → ∃ y, ∀ a v a', as[i]? = some a → vs[i]? = some v →
      as'[i]? = some a' → ErasesM E B lps σ .nil List.nil v y ∧
        LBEvalS RNatS defaultFlags lenv a' y := by
    intro i hi
    have ha : as[i]? = some as[i] := List.getElem?_eq_getElem hi
    have hv : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
    have ha' : as'[i]? = some as'[i] := List.getElem?_eq_getElem (by omega)
    have hb' : bs'[i]? = some bs'[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨A, hA⟩ := htyped _ (List.getElem_mem _)
    obtain ⟨y, hy, hey, -⟩ := ih i _ _ ha hv (hargs i _ _ ha hb') ⟨A, hA⟩ (hall i _ _ ha ha')
      (hdargs _ (List.getElem_mem _))
    refine ⟨y, fun a v a' h1 h2 h3 => ?_⟩
    rw [ha] at h1; rw [hv] at h2; rw [ha'] at h3
    cases h1; cases h2; cases h3
    exact ⟨hy, hey⟩
  obtain ⟨ys, hys, hysR⟩ := SimInd.choose_list hstep
  have hget : ∀ (i : Nat) y, ys[i]? = some y → ∃ v a', vs[i]? = some v ∧ as'[i]? = some a' ∧
      ErasesM E B lps σ .nil List.nil v y ∧ LBEvalS RNatS defaultFlags lenv a' y := by
    intro i y hy
    have hi : i < as.length := by rw [← hys]; exact (List.getElem?_eq_some_iff.mp hy).1
    exact ⟨vs[i], as'[i], List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      hysR i y hy _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem (by omega))⟩
  refine ⟨mkApps (.construct iid cv.cidx List.nil) ys, .ctor hc hnN hnp hid (by omega) (by omega) ?_,
    evalS_construct hlk as' ys (by omega) (by omega) ?_, fun x hx => absurd hx (hnl x)⟩
  · intro i v y hv hy
    obtain ⟨v', a', hv', -, hvy, -⟩ := hget i y hy
    rw [hv] at hv'; cases hv'
    exact hvy
  · intro i a' y ha' hy
    obtain ⟨v', a'', -, ha'', -, hey⟩ := hget i y hy
    rw [ha'] at ha''; cases ha''
    exact hey

end EraseProof.Machine
