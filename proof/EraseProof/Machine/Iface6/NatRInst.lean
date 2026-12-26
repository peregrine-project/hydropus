import EraseProof.Machine.Iface6.CasesSatNR

/-!
# The state predicate `NatR`

`NatR st fv` says that the four operations of `natAxNames` are registered in the state `st` and that
`Nat.beq` and `Nat.sub` are not among the fix variables `fv`. The induction over the traversal asks
some conditions of its state predicate. This file proves them for `NatR`:

* `natR_keep`: it is kept between states with `StateOKMX` when the λ□ environment extends;
* `natR_congr`: it depends on the registered constants only, not on the rest of the state;
* `natR_none`, `natR_fix`: it holds without fix variables, and with one fix variable for a constant
  outside `NatIntX`;
* `natR_declare`: it holds after `declareNatMachineDeps`.

Counterpart: none (the machine operations).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- `NatR` is kept between states with `StateOKMX` whose environments extend (`NatDepsReg.keepX`).
Counterpart: none. -/
theorem natR_keep (hinj : KernameInj decls) :
    ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → NatR st fv →
      NatR st' fv :=
  fun _ _ _ hok hok' hx ⟨hI, hb, hs⟩ => ⟨NatDepsReg.keepX hok hok' hx hinj hI, hb, hs⟩

/-- `NatR` reads the registered constants only. Counterpart: none. -/
theorem natR_congr : ∀ st st' fv, st'.constants = st.constants → NatR st fv → NatR st' fv :=
  fun _ _ _ hc ⟨hI, hb, hs⟩ => ⟨fun n hn => by rw [hc]; exact hI n hn, hb, hs⟩

/-- `NatR` without fix variables, from a state with the same registered constants. Counterpart:
none. -/
theorem natR_none : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
    st'.gdecls = st.gdecls → NatR st fv → NatR st' none :=
  fun _ _ _ hc _ _ ⟨hI, _, _⟩ => ⟨fun n hn => by rw [hc]; exact hI n hn, rfl, rfl⟩

/-- `NatR` with the fix variable of one constant outside `NatIntX`: `Nat.beq` and `Nat.sub` are
in `NatIntX`, so they are no fix variable. Counterpart: none. -/
theorem natR_fix : ∀ (c : Name) st st' fv (y : FVarId), ¬ NatIntX c →
    st'.constants = st.constants → st'.inductives = st.inductives → st'.gdecls = st.gdecls →
    NatR st fv → NatR st' (some (Erasure.AssocMap.ofList [(c, y)])) := by
  intro c _ _ _ y hcX hc _ _ ⟨hI, _, _⟩
  refine ⟨fun n hn => by rw [hc]; exact hI n hn, ?_, ?_⟩
  · show (Erasure.AssocMap.ofList [(c, y)])[``Nat.beq]? = none
    cases h : (Erasure.AssocMap.ofList [(c, y)])[``Nat.beq]? with
    | none => rfl
    | some z =>
      obtain ⟨rfl, -⟩ := ofList_one h
      exact absurd (.inr (.inr (.inr (.inl rfl)))) hcX
  · show (Erasure.AssocMap.ofList [(c, y)])[``Nat.sub]? = none
    cases h : (Erasure.AssocMap.ofList [(c, y)])[``Nat.sub]? with
    | none => rfl
    | some z =>
      obtain ⟨rfl, -⟩ := ofList_one h
      exact absurd (.inr (.inr (.inl rfl))) hcX

/-- **`declareNatMachineDeps` gives `NatR`**: it registers the four operations as axioms (with
`StateOKMX`, a constant whose kername the environment holds is registered). Counterpart: none. -/
theorem natR_declare (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false) :
    ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → NatR s none := by
  intro u s ps' hd
  have hok₁ := (declare_okX (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKMX.empty ⟨_, _, hd⟩).1
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv hc =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub hc)).1
  obtain ⟨bs, hbs, hg⟩ := Machine.declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩)
    hm hpa hirr hext hnd ⟨_, _, hd⟩
  refine ⟨fun n hn => ?_, rfl, rfl⟩
  obtain ⟨ci, hci, -, hnb⟩ := hax n hn
  cases hc : s.constants[n]? with
  | none =>
    have hf := Trav.M.StateOKMX.fresh hok₁ hinj hci hnb hc
    have h : lookupConst s.gdecls (toKername n) = some ⟨none⟩ := by
      rw [hg]; exact lookup_natAx hbs hn
    unfold lookupConst at h
    rw [hf] at h
    cases h
  | some kn =>
    obtain ⟨rfl, -⟩ := hok₁.registered n kn hc
    rfl

/-- **`NatR` registers the constants of `NatIntX ∪ {Nat.rec}` that emit a declaration**, when the
constants outside `natAxNames` have no such declaration (`hnx`). Counterpart: none. -/
theorem natR_X
    (hnx : ∀ c, (c = ``Int.neg ∨ c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
      c = ``Nat.rec) → ∀ ci, findDecl decls c = some ci →
      EmitsConst ci = false ∧ ∀ q, ci ≠ .quotInfo q) :
    ∀ st fv c, NatR st fv → NatIntX c ∨ c = ``Nat.rec →
      (∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)) →
      st.constants[c]? ≠ none := by
  intro st fv c ⟨hI, _, _⟩ hc ⟨ci, hci, hem⟩
  have hreg : c ∈ natAxNames → st.constants[c]? ≠ none := fun h => by
    rw [hI c h]; exact Option.some_ne_none _
  have hno : (c = ``Int.neg ∨ c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
      c = ``Nat.rec) → False := fun h => by
    obtain ⟨he, hq⟩ := hnx c h ci hci
    rcases hem with hem | ⟨q, rfl, -⟩
    · rw [he] at hem; cases hem
    · exact hq q rfl
  rcases hc with h | h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg (by simp [natAxNames])
    · exact hreg (by simp [natAxNames])
    · exact hreg (by simp [natAxNames])
    · exact hreg (by simp [natAxNames])
    · exact (hno (.inl rfl)).elim
    · exact (hno (.inr (.inl rfl))).elim
    · exact (hno (.inr (.inr (.inl rfl)))).elim
    · exact (hno (.inr (.inr (.inr (.inl rfl))))).elim
  · exact (hno (.inr (.inr (.inr (.inr h))))).elim


/-- **The open step's conclusion at `R := NatR`** (`erasePureD_travMR_of_partsN` with
`natR_keep`, `natR_congr`, `natR_none`, `natR_fix`, `natR_X`, `natR_declare`): the premises about
the state predicate are proved, but for the constants of `NatIntX ∪ {Nat.rec}` outside
`natAxNames`, which are asked to have no declaration that emits one (`hnx`). Counterpart:
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem erasePureD_travMR_natR (hG : CoreEnvM E B P decls view cfg)
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hnx : ∀ c, (c = ``Int.neg ∨ c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
      c = ``Nat.rec) → ∀ ci, findDecl decls c = some ci →
      EmitsConst ci = false ∧ ∀ q, ci ≠ .quotInfo q)
    (hQm : ∀ {d e}, Q (.mdata d e) → Q e)
    (hQl : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y)))
    (hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v)
    (hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y)))
    (hQp : ∀ {s i b}, Q (.proj s i b) → Q b)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        Q (natLimbSplit k) ∧ FixUs tc lps (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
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
    (hnoRec : ∀ e c us rv, Q e → e.getAppFn = .const c us → findDecl decls c ≠ some (.recInfo rv))
    (hF : FragLAM Q) (hC : FragCasesNM cfg Q)
    (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B) (hO : CasesNatOracleM decls Q)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg)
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
  erasePureD_travMR_of_partsN (R := NatR) hG hM hD (natR_keep hinj) natR_congr natR_none
    (fun c st st' fv y hcX _ => natR_fix c st st' fv y hcX)
    (natR_X hnx) hQm hQl hQv hQb hQp hsplit hQfv hQapp hQfvapp hhead hQctor hnatC hnoRec
    (fun _ _ h => h) hF hC hNE hNv hO hirr hrax hall hint hdum0 hinj hax hm hpa hbd hnpB hdd
    hq (natR_declare hG hinj hax hm hpa hirr) he hty hkd hrun hns

end

end EraseProof.Machine.Iface6
