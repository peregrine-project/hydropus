import EraseProof.Machine.Trav.M.SuccSpine
import EraseProof.Machine.Trav.M.NatReg
import EraseProof.Partial.LitNE6

/-!
# The facts on `Nat` that the traversal at `.machine` uses

`NatEnvM`: the Metalean environment binds `Nat`, `Nat.zero` and `Nat.succ` as the translation of
literals needs, and the level of `Nat` is not zero. `NatEnvM.lit_typed`: under these facts every
`Nat` literal has a typed translation.

Counterpart: the `tConstruct` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`);
MetaRocq has no machine-integer constructors.
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame Machine

/-- The operations of `natMachineDeps` (`natAxNames`), as the excluded names of `FixFree` and
`MutEnvMR`. -/
def NatAx (n : Name) : Prop := n ∈ natAxNames

theorem natAx_add : NatAx ``Nat.add := by simp [NatAx, natAxNames]

theorem natAx_beq : NatAx ``Nat.beq := by simp [NatAx, natAxNames]

theorem natAx_sub : NatAx ``Nat.sub := by simp [NatAx, natAxNames]

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`NatDepsReg` is kept by the runs** (`KeepI`). -/
theorem keepI_natDepsReg (hinj : KernameInj decls) :
    KeepI E B (evalEnvOf view cfg decls) NatDepsReg where
  congr h hr := fun n hn => by rw [h]; exact hr n hn
  grows hok h hr := NatDepsReg.keep hok h hinj hr

end

/-- An unregistered constant of a state with the operations registered is not an operation. -/
theorem natDepsReg_fresh {st : ErasureState} {c : Name} (hr : NatDepsReg st)
    (hc : st.constants[c]? = none) : ¬ NatAx c := fun hn => by
  rw [hr c hn] at hc
  cases hc

/-- A context whose fix variables avoid `X` has no fix variable of a name in `X`. -/
theorem fixFree_none {X : Name → Prop} {tc : TravCtx} {c : Name} (h : FixFree X tc) (hc : X c) :
    (tc.fixvars.bind fun m => m[c]?) = none := by
  cases hb : (tc.fixvars.bind fun m => m[c]?) with
  | none => rfl
  | some y => exact absurd hc (h c y hb)

theorem fixFree_natAx_add {tc : TravCtx} (h : FixFree NatAx tc) :
    (tc.fixvars.bind fun m => m[``Nat.add]?) = none :=
  fixFree_none h natAx_add

/-- **The environment facts on `Nat` of the `Nat.succ` step**: `Nat`, `Nat.zero`, `Nat.succ` are
bound as the kernel's literal extension reads them (the premises of `TrM.lit`), and `Nat`'s level is
not zero (the premise of `lit_not_erasable`). -/
structure NatEnvM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) : Prop where
  binds : ∃ (ηNat : Metalean.Head ζ (.inductive natSig)) (o₀ o₁ : List Nat),
    B ``Nat = some (.ind ηNat 0) ∧ B ``Nat.zero = some (.ctor ηNat 0 0 o₀) ∧
      B ``Nat.succ = some (.ctor ηNat 0 1 o₁)
  lev : ∀ {lps : List Name} (ηNat : Metalean.Head ζ (.inductive natSig)),
    B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- Every `Nat` literal `k` has a typed translation. -/
theorem NatEnvM.lit_typed (h : NatEnvM E B) {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (k : Nat) :
    ∃ l', TrM E B lps Γ Δ (.lit (.natVal k)) l' ∧ ∃ A, E[Γ] ⊢ l' : A := by
  obtain ⟨ηNat, o₀, o₁, hB, h0, h1⟩ := h.binds
  exact ⟨_, .lit hB h0 h1, _, OracleInfer.natLitM_typed ηNat k⟩

end

/-- The fragment conditions with `Nat.zero` and `Nat.succ` spines: those of `FragZM` with
`Nat.succ` heads allowed, `Nat.succ`'s arity `1`, and the literal `1` (which the `Nat.succ` branch
erases) in the fragment. -/
structure FragSM (decls : List ConstantInfo) (Q : Lean.Expr → Prop) : Prop where
  mdataQ : ∀ {d e}, Q (.mdata d e) → Q e
  lamQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y))
  projQ : ∀ {s i b}, Q (.proj s i b) → Q b
  appQ : ∀ f a, Q (.app f a) → Q f ∧ Q a
  fvarQ : ∀ x, Q (.fvar x)
  lit1 : Q (.lit (.natVal 1))
  natCtors : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
    c = ``Nat.zero ∨ c = ``Nat.succ
  zeroAr : ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0
  succAr : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- **`visitApp` on a `Nat.succ` spine at `.machine`, of every length**: `visitConstApp`'s
constructor branch η-expands a short spine (`withAppEtaM_specX`) and runs `visitConstructor` on the
saturated one, which a typed spine has with exactly one argument (`ctor_spine_len`); the
constructor run erases `Nat.succ a` to `Nat.add a' 1` (`visitConstructorM_succI`) from the
invariant (`Nat.add` registered) and the fix-variable premise. -/
theorem visitAppM_natSuccE (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hm : cfg.nat = .machine)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    (hN : NatEnvM E B) (hQ1 : Q (.lit (.natVal 1))) (hK : KeepI E B (evalEnvOf view cfg decls) I)
    (hIr : ∀ {st : ErasureState}, I st → NatDepsReg st) (hXa : X ``Nat.add)
    {fuel : Nat} (ih : StepIHMI E B view cfg decls I X Q fuel) {e : Lean.Expr} {c : Name}
    {us : List Level} {k : Nat}
    (hcz : c = ``Nat.succ) (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hq : Q e)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (_hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  obtain ⟨cv, hc, rfl⟩ : ∃ cv, findDecl decls c = some (.ctorInfo cv) ∧
      k = cv.numParams + cv.numFields := by
    unfold ctorArity? at hca
    split at hca
    · rename_i cv hcv
      cases hca
      exact ⟨cv, hcv, rfl⟩
    · cases hca
  -- the spine
  have hA : (e.withApp fun _ as => as) = (spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN (.const c us) (spineArgs e).toArray = e := by rw [← hfn]; exact mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hoccA⟩ := hQ (Q := fun x => ∀ d ls, OccursAt d ls x → InScope tc lps S d ls)
    (fun f a h => ⟨fun d ls hd => h d ls (.inl hd), fun d ls hd => h d ls (.inr hd)⟩) hocc
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  -- the constructor's block
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hc
  obtain ⟨ι, η, s, k', o, hB, -, -, -, hord, -⟩ := hG.prog.lookup_ctor hcP
  have he' := he
  rw [← hsp] at he'
  obtain ⟨bs', hlenb, htr, hsat⟩ := TrM.special_inv hB rfl he'
  have htyped := ctor_args_typed hord hsat ht
  have hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
    intro a ha
    refine ⟨hoccA a ha, hqA a ha, ?_⟩
    obtain ⟨i, hai⟩ := List.mem_iff_getElem?.1 ha
    have hi : i < bs'.length := by rw [← hlenb]; exact (List.getElem?_eq_some_iff.1 hai).1
    have hbi : bs'[i]? = some bs'[i] := List.getElem?_eq_getElem hi
    exact ⟨_, htr i a _ hai hbi, htyped _ (List.mem_of_getElem? hbi)⟩
  have hca' : ctorArity? decls c = some (cv.numParams + cv.numFields) := by
    unfold ctorArity?
    rw [show findConst decls c = findDecl decls c from rfl, hc]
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
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (cv.numParams + cv.numFields), st), ps) by
    show Except.ok ((ctorArity? decls c, st), ps) = _; rw [hca'], ok_bind'] at hrun
  dsimp only at hrun
  -- the declared type of the constructor has its arity of leading `Π`s
  obtain ⟨ι₀, ζ₀, E₀, B₀, η₀, lps₀, Is, Cs, Rs, orders, s₀, k₀, hblk, hcv, -⟩ :=
    SrcProof.ctor_mem_block hG.prog (findDecl_eq_some hcP).1
  subst hcv
  obtain ⟨body, -, hpk, -⟩ := hblk.ctorType s₀ k₀
  obtain ⟨-, -, -, -, hnpar, -⟩ := hblk.ctor s₀ k₀
  rw [← hnpar] at hpk
  refine withAppEtaM_specX (I := I) (X := X) hG hQfv hc (by simp [specialArity, evalEnvOf, hc]) hpk ?_
    hfn hctx hsc hargs hok hI hfX he ht hrun
  intro lps' n' Γ' Δ' S' st₁ st₁' tc' ps₁ ps₁' r' as' hctx' hsc' hargs' hlen' hok' hI' hfX' htyp hrun'

  beta_reduce at hrun'
  obtain ⟨t', U', htr', ht'⟩ := htyp
  have hle := ctor_spine_len (σ := evalEnvOf view cfg decls) hG.prog hG.wf hG.sub hc hctx'.wf htr' ht'
  subst hcz
  have h1 := hs1 _ hc
  obtain ⟨a, rfl⟩ : ∃ a, as' = [a] := by
    match as', hlen', hle with
    | [a], _, _ => exact ⟨a, rfl⟩
    | [], hl, _ => simp at hl; omega
    | _ :: _ :: _, _, hl => simp at hl; omega
  cases f2 with
  | zero => rw [visitConstructor] at hrun'; cases hrun'
  | succ g =>
  exact visitConstructorM_succI (us := us) hG hK
    ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩ hctx' hsc' hm hc
    (hargs' a (List.mem_singleton_self a)) ⟨hQ1, hN.lit_typed 1⟩
    (EraseProof.Partial.lit_not_erasable hG.wf hctx'.wf hN.lev 1)
    (hIr hI' _ (by simp [natAxNames])) (fixFree_none hfX' hXa) hok' hI' hfX' hrun'

/-- **The constructor step at `.machine` with `Nat.zero` and `Nat.succ` spines**, for a
state invariant that implies `NatDepsReg` and fix variables that avoid `Nat.add`. -/
theorem visitExprM_ctor_stepS {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine) (hF : FragSM decls Q)
    (hN : NatEnvM E B) (hK : KeepI E B (evalEnvOf view cfg decls) I)
    (hIr : ∀ {st : ErasureState}, I st → NatDepsReg st) (hXa : X ``Nat.add)
    (ih : StepIHMI E B view cfg decls I X Q fuel)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k) :
    ExprSpecMI E B view cfg decls I X Q (fuel + 1) e := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hrun
  have hstep : ∀ (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps'))
      (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false),
      ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
        ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
        GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
    intro hrun hor
    by_cases hcz : c = ``Nat.zero
    · exact visitAppM_natZeroG hG hF.fvarQ hF.appQ hm hF.zeroAr hcz hfn hci hca hctx hsc hocc hq
        hok hfX he ht hor hrun
    by_cases hcs : c = ``Nat.succ
    · exact visitAppM_natSuccE hG hF.fvarQ hF.appQ hm hF.succAr hN hF.lit1 hK hIr hXa ih hcs hfn
        hci hca hctx hsc hocc hq hok hI hfX he ht hor hrun
    · exact visitAppM_ctorI hG hF.fvarQ hF.appQ hF.natCtors hK ih ⟨hcz, hcs⟩ hfn hci hca hctx hsc
        hocc hq hok hI hfX he ht hor hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact visitExprM_box hG hctx hok he ht hor
    exact hstep hrun hor
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact visitExprM_box hG hctx hok he ht hor
    exact hstep hrun hor
  | _ => simp [Lean.Expr.getAppFn] at hfn

end

end EraseProof.Machine.Trav.M
