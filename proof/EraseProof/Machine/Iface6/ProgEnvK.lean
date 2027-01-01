import EraseProof.Bridge.WkEnv
import EraseProof.Machine.Iface6.EnvFacts
import EraseProof.Machine.Iface6.Reach

/-!
# The table entry of an emitted constant

`ProgEnv.lookup_emits`: a declaration of the program that emits a λ□ constant (`EmitsConst`: a
definition, theorem, opaque or axiom) is bound to a Metalean constant head (`.const`). So a name
bound to a constructor (`Nat.succ`, by `NatEnvM`) has no such declaration (`hnx_succ`).

The other lemmas weaken conditions on the closure that the erasure theorem asks for:

* `hnx_of`: a condition on five constants reduces to four, without `Nat.succ`;
* `hall_of`: the blocks of the constants of `NatIntX` have one member if this holds for the
  inductive types among them (`ProgEnv.all_single`);
* `hNR_of`: the condition on the declaration of `Nat.rec` without its part on the name;
* `hhead_of`, `hhead2_of`: the condition on constant heads of the fragment without its part on
  kernames, and without its part `¬ SpecialHead`.

Counterpart: MetaRocq's `declared_constant` (`MR common/theories/Environment.v`).
-/

open Lean Erasure EraseProof AsmNat
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav.M
open LcnfProof.PassB.N (natOpOf)

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- **An emitted declaration is bound to a constant head.** Counterpart: `declared_constant`
(MetaRocq, `MR common/theories/Environment.v`). -/
theorem ProgEnv.lookup_emits {c : Name} {ci : ConstantInfo} (h : ProgEnv P ζ E B)
    (hem : EmitsConst ci = true) (hc : findDecl P c = some ci) :
    ∃ (k : Metalean.ConstKind) (n : Nat) (η : Metalean.Head ζ (.const k n)),
      B c = some (.const η) := by
  induction h with
  | nil => simp [findDecl] at hc
  | @«axiom» _ _ _ _ v _ _ _ _ _ _ ih | @defn _ _ _ _ v _ _ _ _ _ _ _ _ _ ih
  | @thm _ _ _ _ v _ _ _ _ _ _ _ _ ih | @«opaque» _ _ _ _ v _ _ _ _ _ _ _ _ _ _ ih =>
    rw [findDecl_cons] at hc
    split at hc
    · rename_i hn
      have hc' : c = v.name := hn.symm
      exact ⟨_, _, .here, by simp [Binds.set, hc']⟩
    · obtain ⟨k, n, η, hB⟩ := ih hc
      exact ⟨k, n, η.there, by rw [set_wk_ne (Ne.symm ‹_›), hB]; rfl⟩
  | @induct _ _ _ _ ι _ _ _ Is Cs Rs _ hP _ hfr _ hext hblk _ ih =>
    rw [findDecl_append] at hc
    cases hd : findDecl (IndBlock.decls Is Cs Rs) c with
    | some ci' =>
      rw [hd] at hc
      cases hc
      obtain ⟨hm, -⟩ := findDecl_eq_some hd
      rcases IndBlock.mem_decls hm with ⟨s, hs⟩ | ⟨s, k, hs⟩ | ⟨s, hs⟩ <;> rw [hs] at hem <;>
        cases hem
    | none =>
      rw [hd] at hc
      simp only [Option.none_or] at hc
      obtain ⟨k, n, η, hB⟩ := ih hc
      have hnot : c ∉ (IndBlock.decls Is Cs Rs).map (·.name) := not_mem_of_findDecl_none hd
      exact ⟨k, n, η.there, by rw [hext c hnot, Binds.wk, hB]; rfl⟩
  | @quot _ _ _ _ _ qs _ hP _ _ hfr _ hext _ ih =>
    rw [findDecl_append] at hc
    cases hd : findDecl (qs.reverse.map ConstantInfo.quotInfo) c with
    | some ci' =>
      obtain ⟨hm, -⟩ := findDecl_eq_some hd
      rw [hd] at hc
      cases hc
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm
      cases hem
    | none =>
      rw [hd] at hc
      simp only [Option.none_or] at hc
      obtain ⟨k, n, η, hB⟩ := ih hc
      have hnot := not_mem_of_findDecl_none hd
      rw [quot_names_reverse, List.mem_reverse] at hnot
      exact ⟨k, n, η.there, by rw [hext c hnot, Binds.wk, hB]; rfl⟩

/-- **The premise `hnx` holds at `Nat.succ`**: `NatEnvM` binds it to a constructor, while an
emitted declaration is bound to a constant head (`ProgEnv.lookup_emits`) and a quotient constant
to a quotient head (`ProgEnv.lookup_quot`). Counterpart: none. -/
theorem hnx_succ {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (hG : CoreEnvM E B P decls view cfg) (hNv : NatEnvM E B) :
    ∀ ci, findDecl decls ``Nat.succ = some ci →
      ¬ (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) := by
  intro ci hc h
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hc
  obtain ⟨ηNat, o₀, o₁, -, -, hBs⟩ := hNv.binds
  rcases h with hem | ⟨q, rfl, -⟩
  · obtain ⟨k, n, η, hB⟩ := ProgEnv.lookup_emits hG.prog hem hcP
    rw [hBs] at hB
    cases hB
  · obtain ⟨η, hB⟩ := hG.prog.lookup_quot hcP
    rw [hBs] at hB
    cases hB

/-- **The premise `hnx` from its cases other than `Nat.succ`** (`hnx_succ`). Counterpart:
none. -/
theorem hnx_of {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (hG : CoreEnvM E B P decls view cfg) (hNv : NatEnvM E B)
    (hnx : ∀ c, (c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨ c = ``Nat.rec) →
      ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true)) :
    ∀ c, (c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
      c = ``Nat.rec) → ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true) := by
  intro c hc ci hci hem
  rcases hc with rfl | rfl | rfl | rfl
  · exact absurd hem (hnx_succ hG hNv ci hci)
  · exact hnx _ (.inl rfl) ci hci hem
  · exact hnx _ (.inr (.inl rfl)) ci hci hem
  · exact hnx _ (.inr (.inr rfl)) ci hci hem

/-- **The premise `hall` from its inductive case**: a declaration without a value is its own block, and a
realised operation with a value is axiomatized (`RealisedAxV`), which only a block of one member is.
Counterpart: none. -/
theorem hall_of {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ iv, findConst decls d = some (.inductInfo iv) → iv.all.length = 1) :
    ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1 := by
  intro d hd h1 h2 ci hc
  by_cases hk : ∃ iv, ci = .inductInfo iv
  · obtain ⟨iv, rfl⟩ := hk
    exact hall d hd h1 h2 iv hc
  · obtain ⟨hcm, hcn⟩ := findDecl_eq_some (l := decls) hc
    cases hv : ci.value? (allowOpaque := true) with
    | none =>
      cases ci with
      | defnInfo _ | thmInfo _ | opaqueInfo _ => cases hv
      | inductInfo iv => exact absurd ⟨iv, rfl⟩ hk
      | axiomInfo _ | quotInfo _ | ctorInfo _ | recInfo _ => rfl
    | some v =>
      have hop := natOpOf_natIntX
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hop
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hop
      have ho : (natOpOf (toKername ci.name)).isSome = true := by
        rw [hcn]
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact o1
        · exact o2
        · exact o3
        · exact o4
        · exact o5
        · exact o6
        · exact absurd rfl h2
      have hax := hrax ci hcm ho (by rw [hv]; rfl)
      simp only [axiomatized, Bool.and_eq_true, beq_iff_eq] at hax
      exact hax.1.1

/-- **The premise `hNR` without its name conjunct**, which the lookup gives (`findDecl_eq_some`).
Counterpart: none. -/
theorem hNR_of {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.all = [``Nat] ∧
      ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true) :
    ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true :=
  fun rv h => ⟨(findDecl_eq_some h).2, hNR rv h⟩

/-- **The premise `hsucc` from its fragment part**: at a well-formed context the literal `1`
translates (`TrM.lit`, from `NatEnvM`), is typed (`natLitM_typed`) and is not erasable
(`lit_not_erasable`, from `NatEnvM.lev`). Counterpart: none. -/
theorem hsucc_of {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    {Q : Lean.Expr → Prop} (hG : CoreEnvM E B P decls view cfg) (hNv : NatEnvM E B)
    (hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us →
      (Steps.spineArgs e).length = 1 ∧ Q (.lit (.natVal 1))) :
    ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us →
      (Steps.spineArgs e).length = 1 ∧ ∀ {lps : List Name} {n : Nat}
        {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok →
        (Q (.lit (.natVal 1)) ∧
          ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A) ∧
        ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1)) := by
  intro e us hq hfn
  obtain ⟨h1, hQ1⟩ := hsucc e us hq hfn
  obtain ⟨ηNat, o₀, o₁, hBN, hBz, hBs⟩ := hNv.binds
  exact ⟨h1, fun hΓ => ⟨⟨hQ1, _, .lit hBN hBz hBs, _, OracleInfer.natLitM_typed ηNat 1⟩,
    EraseProof.Partial.lit_not_erasable hG.wf hΓ hNv.lev 1⟩⟩

/-- **The premise `hhead` without its kername conjunct**, which `hkd` gives at the head's
declaration. Counterpart: none. -/
theorem hhead_of {decls : List ConstantInfo} {Q : Lean.Expr → Prop}
    (hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec)
    (hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ¬ SpecialHead B (.const c us) ∧ (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)) :
    ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) := by
  intro e c us ls hq hfn h1 h2 h3 h4 h5
  obtain ⟨hs, ht, ci, hci, hem⟩ := hhead e c us ls hq hfn h1 h2 h3 h4 h5
  exact ⟨fun hne => hkd c ci hci hne, hs, ht, ci, hci, hem⟩

/-- **The premise `hhead` from an emitting declaration at the head**: such a head is bound to a
constant head (`ProgEnv.lookup_emits`), so it is no special head. (`hhead`'s other disjunct, a
quotient constant, is bound to a special head, `ProgEnv.lookup_quot`, so it never applies
alongside `¬ SpecialHead`.) Counterpart: none. -/
theorem hhead2_of {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    {Q : Lean.Expr → Prop} (hG : CoreEnvM E B P decls view cfg)
    (hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true) :
    ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ¬ SpecialHead B (.const c us) ∧ (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) := by
  intro e c us ls hq hfn h1 h2 h3 h4 h5
  obtain ⟨ht, ci, hci, hem⟩ := hhead e c us ls hq hfn h1 h2 h3 h4 h5
  refine ⟨?_, ht, ci, hci, .inl hem⟩
  rintro ⟨c', us', b, hf, hb, hs⟩
  cases hf
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci
  obtain ⟨k, n, η, hB⟩ := ProgEnv.lookup_emits hG.prog hem hcP
  rw [hB] at hb
  cases hb
  cases hs

end

end EraseProof.Machine.Iface6
