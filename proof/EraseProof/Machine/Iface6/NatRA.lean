import EraseProof.Machine.Iface6.NatRecR

/-!
# The literal step

Under `nat := .machine` a `Nat` literal above `machineMaxLiteral` is erased as its limb split, a
term built from smaller literals with `Nat.add` and `Nat.shiftLeft`. The condition `FixUs` on the
occurrences of fix variables holds of the limb split when these two constants are no fix variables
(`fixUs_natLimbSplit`). At a context that binds `Nat.add` as a fix variable it can fail.

* `exprSpecNR_litR`, `stepsNR_litR`: the literal step for a state predicate `R` under which
  `Nat.add` and `Nat.shiftLeft` are no fix variables (`hRops`).
* `NatRA`: the state predicate `NatRR` together with this condition. The theorems `natRA_keep`,
  `natRA_congr`, `natRA_none`, `natRA_fix`, `natRA_declare` and `natRA_ops` show that it satisfies
  the conditions that the induction asks of `R`.

Counterpart: none (the machine literals).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas

/-- **The limb split's fix-variable occurrences**: it mentions `Nat.add` and `Nat.shiftLeft` only,
so a context in which they are no fix variables has its `FixUs`. Counterpart: none. -/
theorem fixUs_natLimbSplit {tc : TravCtx} {lps : List Name} (k : Nat)
    (ha : (tc.fixvars.bind fun m => m[``Nat.add]?) = none)
    (hs : (tc.fixvars.bind fun m => m[``Nat.shiftLeft]?) = none) :
    FixUs tc lps (natLimbSplit k) := by
  intro d us y ho hy
  simp only [natLimbSplit, Lean.mkApp2, OccursAt, or_false] at ho
  rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [ha] at hy; cases hy
  · rw [hs] at hy; cases hy

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The premise `hsplit` of `erasePureD_travMR_natRR` fails at a context binding `Nat.add`**:
the limb split mentions `Nat.add` at no universe level, so at a context whose fix variables bind
`Nat.add` and whose definition has a level parameter its `FixUs` fails. Counterpart: none. -/
theorem not_fixUs_natLimbSplit (k : Nat) (cfg : ErasureConfig) (y : FVarId) :
    ¬ FixUs { «config» := cfg, fixvars := some (Erasure.AssocMap.ofList [(``Nat.add, y)]) }
      (List.cons `u List.nil) (natLimbSplit k) := by
  intro h
  have ho : OccursAt ``Nat.add List.nil (natLimbSplit k) := by
    simp [natLimbSplit, Lean.mkApp2, OccursAt]
  have hy : ((some (Erasure.AssocMap.ofList [(``Nat.add, y)]) :
      Option (Erasure.AssocMap Name FVarId)).bind fun m => m[``Nat.add]?) = some y := by
    simp
  have := h ``Nat.add List.nil y ho hy
  simp at this

/-- **The literal step with the limb split's `FixUs` from the state predicate** (`hRops`:
`Nat.add` and `Nat.shiftLeft` are no fix variables). Counterpart: none. -/
theorem exprSpecNR_litR {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine)
    (hRops : ∀ st fv, R st fv → (fv.bind fun m => m[``Nat.add]?) = none ∧
      (fv.bind fun m => m[``Nat.shiftLeft]?) = none)
    {fuel : Nat}
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ m ≤ fuel, ExprSpecNR E B view cfg decls R Q m (natLimbSplit k)) ∧
        Q (natLimbSplit k) ∧ ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    {l : Literal} :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) (.lit l) := by
  intro lps n Γ Δ tc t hq _ he ht st ps r st' ps' hctx hok hR hrun
  obtain ⟨ha, hs⟩ := hRops _ _ hR
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  obtain ⟨k, rfl⟩ : ∃ k, l = .natVal k := by
    cases l with
    | natVal k => exact ⟨k, rfl⟩
    | strVal s =>
      exfalso
      generalize hx : Lean.Expr.lit (.strVal s) = x at he
      cases he with
      | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
      | _ => cases hx
  have hm' : tc.config.nat = .machine := by rw [hctx.config]; exact hm
  cases fuel with
  | zero => rw [visitLiteral] at hrun; cases hrun
  | succ f =>
  by_cases hk : k ≤ machineMaxLiteral
  · obtain ⟨rfl, rfl, rfl⟩ := visitLiteral_small_run hm' hk hrun
    exact ⟨.litSmall hk, .prim, hok, LenvExt.refl, Nat.le_refl _⟩
  · have hk' : machineMaxLiteral < k := by omega
    have hb := visitLiteral_big_run hm' hk' hrun
    obtain ⟨ihs, hqs, t', he', ht'⟩ := hsplit hk' hq he ht
    have hfs := fixUs_natLimbSplit (tc := tc) (lps := lps) k ha hs
    obtain ⟨her, hdeps, hok', hx, hn⟩ := ihs f (Nat.le_succ _) hqs hfs he' ht' hctx hok hR hb
    exact ⟨.litBig hk' her, hdeps, hok', hx, hn⟩

/-- **The literal step in the shape of `StepsNR.lit`**, with the limb split's `FixUs` from the
state predicate. Counterpart: none. -/
theorem stepsNR_litR {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine)
    (hRops : ∀ st fv, R st fv → (fv.bind fun m => m[``Nat.add]?) = none ∧
      (fv.bind fun m => m[``Nat.shiftLeft]?) = none)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        Q (natLimbSplit k) ∧ ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    {fuel : Nat} {l : Literal} (ih : StepIHNR E B view cfg decls R Q fuel) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) (.lit l) :=
  exprSpecNR_litR hG hm hRops (fun hk hq he ht => ⟨fun m hm => ih.expr m hm _, hsplit hk hq he ht⟩)

/-- **`NatRR` with `Nat.add` and `Nat.shiftLeft` no fix variables.** Counterpart: none. -/
def NatRA (st : ErasureState) (fv : Option (Erasure.AssocMap Name FVarId)) : Prop :=
  NatRR st fv ∧ (fv.bind fun m => m[``Nat.add]?) = none ∧
    (fv.bind fun m => m[``Nat.shiftLeft]?) = none

/-- `NatRA` is kept between states with `StateOKMX` whose environments extend. Counterpart: none. -/
theorem natRA_keep (hinj : KernameInj decls) :
    ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → NatRA st fv →
      NatRA st' fv :=
  fun st st' fv hok hok' hx h => ⟨natRR_keep hinj st st' fv hok hok' hx h.1, h.2⟩

/-- `NatRA` reads the registered constants only. Counterpart: none. -/
theorem natRA_congr : ∀ st st' fv, st'.constants = st.constants → NatRA st fv → NatRA st' fv :=
  fun st st' fv hc h => ⟨natRR_congr st st' fv hc h.1, h.2⟩

/-- `NatRA` without fix variables. Counterpart: none. -/
theorem natRA_none : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
    st'.gdecls = st.gdecls → NatRA st fv → NatRA st' none :=
  fun st st' fv hc hi hg h => ⟨natRR_none st st' fv hc hi hg h.1, rfl, rfl⟩

/-- `NatRA` with the fix variable of one constant outside `NatIntX ∪ {Nat.rec}`. Counterpart:
none. -/
theorem natRA_fix : ∀ (c : Name) st st' fv (y : FVarId), ¬ NatIntX c → c ≠ ``Nat.rec →
    st'.constants = st.constants → st'.inductives = st.inductives → st'.gdecls = st.gdecls →
    NatRA st fv → NatRA st' (some (Erasure.AssocMap.ofList [(c, y)])) := by
  intro c st st' fv y hcX hcr hc hi hg h
  refine ⟨natRR_fix c st st' fv y hcX hcr hc hi hg h.1, ?_, ?_⟩
  · show (Erasure.AssocMap.ofList [(c, y)])[``Nat.add]? = none
    cases h' : (Erasure.AssocMap.ofList [(c, y)])[``Nat.add]? with
    | none => rfl
    | some z =>
      obtain ⟨rfl, -⟩ := ofList_one h'
      exact absurd (.inl rfl) hcX
  · show (Erasure.AssocMap.ofList [(c, y)])[``Nat.shiftLeft]? = none
    cases h' : (Erasure.AssocMap.ofList [(c, y)])[``Nat.shiftLeft]? with
    | none => rfl
    | some z =>
      obtain ⟨rfl, -⟩ := ofList_one h'
      exact absurd (.inr (.inl rfl)) hcX

/-- `NatRA` with fix variables for constants outside `NatIntX ∪ {Nat.rec}` (the members of a block). Counterpart: none. -/
theorem natRA_fixM : ∀ (m : Erasure.AssocMap Name FVarId) st st' fv,
    (∀ c, (m[c]?).isSome = true → ¬ NatIntX c ∧ c ≠ ``Nat.rec) →
    st'.constants = st.constants → st'.inductives = st.inductives → st'.gdecls = st.gdecls →
    NatRA st fv → NatRA st' (some m) := by
  intro m st st' fv hm hc _ _ h
  obtain ⟨⟨⟨hI, -, -⟩, -⟩, -, -⟩ := h
  have key : ∀ c, NatIntX c ∨ c = ``Nat.rec → m[c]? = none := by
    intro c hX
    cases h' : m[c]? with
    | none => rfl
    | some z =>
      obtain ⟨h1, h2⟩ := hm c (by rw [h']; rfl)
      exact hX.elim (fun h => absurd h h1) (fun h => absurd h h2)
  exact ⟨⟨⟨fun n hn => by rw [hc]; exact hI n hn, key _ (.inl (.inr (.inr (.inr (.inl rfl))))),
    key _ (.inl (.inr (.inr (.inl rfl))))⟩, key _ (.inr rfl)⟩, key _ (.inl (.inl rfl)), key _ (.inl (.inr (.inl rfl)))⟩

/-- `declareNatMachineDeps` gives `NatRA`. Counterpart: none. -/
theorem natRA_declare (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false) :
    ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → NatRA s none :=
  fun u s ps' hd => ⟨natRR_declare hG hinj hax hm hpa hirr u s ps' hd, rfl, rfl⟩

/-- `Nat.add` and `Nat.shiftLeft` are no fix variables under `NatRA`. Counterpart: none. -/
theorem natRA_ops : ∀ st fv, NatRA st fv → (fv.bind fun m => m[``Nat.add]?) = none ∧
    (fv.bind fun m => m[``Nat.shiftLeft]?) = none :=
  fun _ _ h => h.2

/-- **The open step's conclusion at `R := NatRA`** (`erasePureD_travMR_natRR` with the premise
`hsplit` without the limb split's `FixUs`, which `NatRA` gives, `stepsNR_litR`). Counterpart:
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem erasePureD_travMR_natRA (hG : CoreEnvM E B P decls view cfg)
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hnx : ∀ c, (c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
      c = ``Nat.rec) → ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true))
    (hQm : ∀ {d e}, Q (.mdata d e) → Q e)
    (hQl : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y)))
    (hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v)
    (hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y)))
    (hQp : ∀ {s i b}, Q (.proj s i b) → Q b)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        Q (natLimbSplit k) ∧ ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    (hQctor : ∀ e c us, Q e → e.getAppFn = .const c us → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    (hcl : ClosedDecls decls) (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true)
    (hrecQ : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      c = ``Nat.rec ∧
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ (Steps.spineArgs e).length ∧
      ∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → motiveErasableB decls m = true)
    (htypR : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
        {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A)
    (hF : FragLAM Q) (hC : FragCasesNM cfg Q)
    (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B) (hO : CasesNatOracleM decls Q)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdd : Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0} (hq : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec)
    {p : Program} {inl : List Kername} (hrun : erasePureD view cfg decls e = .ok (p, inl))
    (hns : ∀ lenv tb, p = .untyped lenv tb → NoShadow lenv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧
      EntriesMR E B (evalEnvOf view cfg decls) lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv :=
  erasePureD_travMR_of_stepsNR hG
    { mdataQ := hQm
      lamQ := hQl
      letE := fun ih => stepsNR_letE hG hD hQv hQb (natRA_keep hinj) ih
      lit := fun ih => stepsNR_litR hG hm natRA_ops hsplit ih
      proj := fun ih => stepsNR_proj hG hQp natRA_congr ih
      plain := fun ih hae hpl => exprSpecNR_plain hG (natRA_keep hinj) hQapp hhead ih hae hpl
      ctor := fun ih hfn hci hca =>
        exprSpecNR_ctor hG (natRA_keep hinj) hQfv hQapp hQctor hnatC ih hfn hci hca
      cases := fun ih hc hci => stepsNR_cases_of_satR hG hQfvapp
        (fun ih hci j hj => hsat_of_ofN hG (natRA_keep hinj) (fun _ _ h => h.1.1) hF hQfvapp hC hNE
          hNv hO hinj hm hD hbd ih hci j hj) ih hc hci
      quot := fun ih hfn hci hca hqv hqs =>
        exprSpecNR_quot hG (natRA_keep hinj) hQfv hQapp ih hfn hci hca hqv hqs
      recr := fun ih hfn hci hca hrv => stepsNR_recr_natRec hG (natRA_keep hinj)
        (fun _ _ h => h.1.2) hinj hax hcl hm hQapp hnb hNR hrecQ htypR ih hfn hci hca hrv
      mutDeclStep := fun ih => mutDeclStepNR_ax hG hM hD natRA_none natRA_fix hinj
        (fun st fv c h hc => natR_reg st fv c h.1.1 hc)
        (natR_ax hnx) hm hirr hrax hall hint hdum0 ih }
    hinj hax hm hpa hirr hbd hnpB hdd hq (natRA_declare hG hinj hax hm hpa hirr) he hty hkd hrun
    hns

end

end EraseProof.Machine.Iface6
