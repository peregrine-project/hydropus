import EraseProof.Machine.Trav.M.Reg
import EraseProof.Machine.Trav.M.FragZ

/-!
# The registration of the `Nat` operations

`NatDepsReg st`: the four operations that `declareNatMachineDeps` declares as λ□ axioms
(`natAxNames`) are registered in the erasure state `st` with their kernames. The erasures of
`Nat.succ` and of `Nat.casesOn` at `.machine` refer to these axioms.
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame Machine

/-- The operations of `declareNatMachineDeps` are registered with their kernames. -/
def NatDepsReg (st : ErasureState) : Prop :=
  ∀ n ∈ natAxNames, st.constants[n]? = some (toKername n)

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- **Every run keeps the invariant.** -/
theorem NatDepsReg.keep {S : Name → Prop} {st st' : ErasureState} {ps ps' : PureState}
    (hok : StateOKM E B σ st) (h : GrowsM E B σ S st st' ps ps') (hinj : KernameInj σ.decls)
    (hr : NatDepsReg st) : NatDepsReg st' :=
  fun n hn => h.keepReg hok hinj (hr n hn)

/-- **A state that finds the four axioms registers them.** -/
theorem natDepsReg_of_lookup {st : ErasureState} (hok : StateOKM E B σ st)
    (hinj : KernameInj σ.decls) (hax : AxDeclOKM E B σ)
    (hl : ∀ n ∈ natAxNames, lookupConst st.gdecls (toKername n) = some ⟨none⟩) :
    NatDepsReg st := by
  intro n hn
  obtain ⟨ci, hci, -, hnb⟩ := hax n hn
  cases hc : st.constants[n]? with
  | none =>
    have hf := StateOKM.fresh hok hinj hci hnb hc
    have h := hl n hn
    unfold lookupConst at h
    rw [hf] at h
    cases h
  | some kn =>
    obtain ⟨rfl, -⟩ := hok.registered n kn hc
    rfl

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The invariant after `declareNatMachineDeps`** at `.machine` under
`extern := .preferAxiom`, for a closure that declares the operations as λ□ axioms. -/
theorem natDepsReg_declare (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    (hm : cfg.nat = .machine) (hpa : cfg.extern = .preferAxiom)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) {u : Unit} {s : ErasureState}
    {ps' : PureState}
    (hd : (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg } ⟨decls, view⟩ {} =
      .ok ((u, s), ps')) :
    NatDepsReg s := by
  have hok := (declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKM.empty ⟨_, _, hd⟩).1
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv h =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub h)).1
  obtain ⟨bs, hbs, hg⟩ := declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hm hpa hirr
    hext hnd ⟨_, _, hd⟩
  exact natDepsReg_of_lookup hok hinj hax fun n hn => by rw [hg]; exact lookup_natAx hbs hn

end

/-- **The limb-split premise of the literal step is vacuous** on a fragment whose literals are at
most `machineMaxLiteral` (a decidable condition on the term). -/
theorem hsplit_of_small {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {Q : Lean.Expr → Prop} (hQ : ∀ k, Q (.lit (.natVal k)) → k ≤ machineMaxLiteral) :
    ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T :=
  fun hk _ _ _ hq => absurd (hQ _ hq) (by omega)

end EraseProof.Machine.Trav.M
