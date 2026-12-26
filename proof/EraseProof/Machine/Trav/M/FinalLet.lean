import EraseProof.Machine.Trav.M.Final
import EraseProof.Machine.Trav.M.Let

/-!
# The `.machine` induction with the `letE` step

`StepsM` from the steps proved in `Trav/M/`, the `letE` step (`visitExprM_letE_step`) and one open
step (`StepsOpenMutM`: `visitMutual`), for a fragment test `Q` with the closure conditions
`FragM`, `FragCasesM` and `FragLetM` (the `let`'s value and opened body pass the test, values do
not mention `Int.casesOn`, no spine is headed by a recursor), under the frame lemma's premises on
the closure (`FrameM.DeclsOK`). `erasePureD_erasesM_of_mut`: the conjuncts `ErasesM`,
`ErasesDepsM`, `LenvClosed` of `erasePureD_erasesM_statement'` from them.

Not in this fragment (open): the recursor spines, the spines headed
by `Nat.zero`, `Nat.succ`, `Nat.casesOn`, `Int.casesOn`.

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

/-- **The step of the `.machine` induction that is open after the `letE` step**: `visitMutual`. -/
structure StepsOpenMutM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) :
    Prop where
  mutDeclStep : ∀ {fuel c}, StepIHM E B view cfg decls Q fuel →
    MutualSpecM E B view cfg decls (fuel + 1) c

/-- The fragment test's conditions used by the `letE` step, and the exclusion of recursor spines. -/
structure FragLetM (decls : List ConstantInfo) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) :
    Prop where
  letV : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
    Q v ∧ FrameM.MachineFreeM cfg v
  letB : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
    Q (b.instantiate1' (.fvar y))
  noRec : ∀ {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}, Q e →
    e.getAppFn = .const c us → findDecl decls c ≠ some (.recInfo rv)

/-- **`StepsOpen3M` from the `letE` step**: `letE` by `visitExprM_letE_step`, the recursor spines
are outside the fragment (`FragLetM.noRec`). -/
theorem stepsOpen3M_of_mut {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hL : FragLetM decls cfg Q) (hO : StepsOpenMutM E B decls view cfg Q) :
    StepsOpen3M E B decls view cfg Q where
  letE ih := visitExprM_letE_step hG hD hL.letV hL.letB ih
  recr _ happ _ _ hrec := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => absurd hrec (hL.noRec hq happ)
  mutDeclStep ih := hO.mutDeclStep ih

/-- **`erasePureD` at `.machine` from the `visitMutual` step**: the conjuncts `ErasesM`,
`ErasesDepsM`, `LenvClosed` of `erasePureD_erasesM_statement'`, on the fragment `Q`. -/
theorem erasePureD_erasesM_of_mut {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine) (hF : FragM decls Q)
    (hC : FragCasesM Q) (hL : FragLetM decls cfg Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hO : StepsOpenMutM E B decls view cfg Q) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) {lps : List Name} {e : Lean.Expr}
    {p : Program} {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv :=
  erasePureD_erasesM_of_open3 hG hm hF hC hsplit (stepsOpen3M_of_mut hG hD hL hO) hinj hax hsc hcE
    hQ he hty hrun

/-! ## Non-vacuity -/

theorem casesInfo?_nil (n : Name) : casesInfo? List.nil n = none := by
  unfold casesInfo?
  split
  · simp [findConst]
  · rfl

/-- `FrameM.DeclsOK` holds on the empty closure. -/
theorem declsOKM_nil {view : EnvView} {cfg : ErasureConfig} :
    FrameM.DeclsOK ⟨List.nil, view⟩ cfg where
  closed := fun _ h => nomatch h
  mf := fun _ h => nomatch h
  blk := fun _ h => nomatch h
  idx := fun n _ _ h => by rw [casesInfo?_nil] at h; cases h
  pre := fun _ h => nomatch h
  natAdd := fun _ => ⟨fun _ h => (by cases h), casesInfo?_nil _⟩

/-- `StepsOpenMutM` and `FragLetM` hold on the empty closure (no constant is declared) with the
empty fragment. -/
theorem stepsOpenMutM_nil {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} : StepsOpenMutM E B List.nil view cfg (fun _ => False) where
  mutDeclStep _ := fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, h, _⟩ => by cases h

theorem fragLetM_nil {cfg : ErasureConfig} : FragLetM List.nil cfg (fun _ => False) where
  letV h := h.elim
  letB h := h.elim
  noRec h := h.elim

end EraseProof.Machine.Trav.M
