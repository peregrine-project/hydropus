import EraseProof.Machine.Iota.MR.Base

/-!
# Inversions of `ErasesMR` at a saturated `Nat.casesOn` spine and at a λ

`not_letIn_casesNat`: an erasure (`ErasesMR`) of a saturated `Nat.casesOn` spine with exactly its
four arguments that is a λ□ `let` is the `casesNat` form `casesNatT` (whose successor branch is
`s' (Nat.sub n 1)`), in an environment where the head `Nat.casesOn` is no constructor, quotient or
recursor, the spine has no η-expansion, and the recognized `casesOn` of `Nat.casesOn` has an
inductive with other than one constructor (three decidable facts of the environment). The rules
whose source is a constant spine are excluded by the head (`foldl_app_const_inj`), the others by
the source's or the target's shape.

`lam_inv`: an erasure of a λ that is a λ□ λ is the rule `lam`: the body erases under the binder.

These are the steps of the refutation of the erasure statement at a successor alternative that is
no λ (`T9Cex.lean`).

Counterpart: inversion of `erases` (`MR E/Extract.v:86`), which MetaRocq proves by the Rocq tactic `depelim`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface3

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}

/-- The declaration of a constant is no constructor, quotient or recursor (or is absent). -/
def notCtorQuotRec : Option ConstantInfo → Bool
  | some (.ctorInfo _) => false
  | some (.quotInfo _) => false
  | some (.recInfo _) => false
  | some (.axiomInfo _) => true
  | some (.defnInfo _) => true
  | some (.thmInfo _) => true
  | some (.opaqueInfo _) => true
  | some (.inductInfo _) => true
  | none => true

/-- A `mkApps` that is a `let` is a `let` without arguments. -/
theorem mkApps_eq_letIn : ∀ {h : LBTerm} {l : List LBTerm} {nn : BinderName} {v b : LBTerm},
    mkApps h l = .letIn nn v b → l = List.nil ∧ h = .letIn nn v b
  | _, List.nil, _, _, _, hx => ⟨rfl, hx⟩
  | h, a :: as, nn, v, b, hx => by
    have := (mkApps_eq_letIn (h := .app h a) (l := as) hx).2
    cases this

theorem mkAppN_const_inj {c c' : Name} {us us' : List Level} {as as' : List Lean.Expr}
    (hx : mkAppN (.const c us) as.toArray = mkAppN (.const c' us') as'.toArray) :
    c = c' ∧ us = us' ∧ as = as' := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
  exact foldl_app_const_inj hx

/-- **No `let` but `casesNatT` at a saturated `Nat.casesOn` spine.** -/
theorem not_letIn_casesNat {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {us : List Level} {mot d z s : Lean.Expr} {nn : BinderName}
    {v r : LBTerm}
    (hF1 : notCtorQuotRec (findDecl σ.decls ``Nat.casesOn) = true)
    (hF2 : σ.etaSpine? ``Nat.casesOn us ([mot, d, z, s] : List Lean.Expr) = none)
    (hF3 : ∀ iv, σ.casesOn? ``Nat.casesOn = some iv → iv.ctors.length ≠ 1)
    (hbad : ∀ nn' d' z' s', LBTerm.letIn nn v r ≠ casesNatT nn' d' z' s')
    (h : ErasesMR E B lps σ Γ Δ (mkAppN (.const ``Nat.casesOn us) (List.toArray [mot, d, z, s]))
      (.letIn nn v r)) : False := by
  generalize hx : mkAppN (Lean.Expr.const ``Nat.casesOn us) (List.toArray [mot, d, z, s]) = x at h
  generalize ht : LBTerm.letIn nn v r = y at h
  cases h with
  | box => cases ht
  | eta heta =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj hx
    rw [hF2] at heta; cases heta
  | ctor hc =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj hx
    rw [hc] at hF1; cases hF1
  | quotMk hc =>
    obtain ⟨rfl, rfl, -⟩ := mkAppN_const_inj hx
    rw [hc] at hF1; cases hF1
  | quotLift hc =>
    obtain ⟨rfl, rfl, -⟩ := mkAppN_const_inj hx
    rw [hc] at hF1; cases hF1
  | natRec hc =>
    obtain ⟨rfl, rfl, -⟩ := mkAppN_const_inj hx
    rw [hc] at hF1; cases hF1
  | recLet hc =>
    obtain ⟨rfl, rfl, -⟩ := mkAppN_const_inj hx
    rw [hc] at hF1; cases hF1
  | recFix hc =>
    obtain ⟨rfl, rfl, -⟩ := mkAppN_const_inj hx
    rw [hc] at hF1; cases hF1
  | cases =>
    obtain ⟨-, l, -⟩ := mkApps_eq_letIn ht.symm
  | casesReduced hco _ hcs =>
    obtain ⟨rfl, rfl, -⟩ := mkAppN_const_inj hx
    exact hF3 _ hco (by rw [hcs]; rfl)
  | casesNat hco hnat _ _ _ hlen =>
    obtain ⟨rfl, rfl, has⟩ := mkAppN_const_inj hx
    simp only [List.cons_append, List.cons.injEq, List.nil_append] at has
    obtain ⟨rfl, rfl, rfl, rfl, hex⟩ := has
    subst hex
    have hex' := List.eq_nil_of_length_eq_zero hlen.symm
    subst hex'
    exact hbad _ _ _ _ ht
  | app => cases ht
  | _ => first | (cases ht; done) | (simp [mkAppN, mkApp] at hx)

/-- A constant spine is no λ. -/
theorem mkAppN_const_ne_lam {c : Name} {us : List Level} {as : List Lean.Expr} {x : Name}
    {A b : Lean.Expr} {bi : BinderInfo} : mkAppN (.const c us) as.toArray ≠ .lam x A b bi := by
  intro hx
  have h := congrArg Lean.Expr.getAppFn hx
  rw [Pipeline.Spec.getAppFn_mkAppN_const'] at h
  cases h

/-- **An erasure of a λ that is a λ□ λ is the rule `lam`.** -/
theorem lam_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {nb : BinderName} {b' : LBTerm}
    (h : ErasesMR E B lps σ Γ Δ (.lam x A b bi) (.lambda nb b')) :
    ∃ A', TrM E B lps Γ Δ A A' ∧ E[Γ] ⊢ A' typ ∧
      ErasesMR E B lps σ (Γ.snoc A') (Δ.pushLam none) b b' := by
  generalize hx : Lean.Expr.lam x A b bi = e at h
  generalize ht : LBTerm.lambda nb b' = y at h
  cases h with
  | lam hA hty hb =>
    cases hx; cases ht
    exact ⟨_, hA, hty, hb⟩
  | box => cases ht
  | _ =>
    first
    | exact absurd hx.symm mkAppN_const_ne_lam
    | cases hx

/-! ## A decidable check on the erasure's output -/

/-- A λ□ λ over a `let` whose body is a `case` with a first branch applied to a primitive: the
successor branch `Nat.add (Nat.sub n 1) 1` of a `Nat.casesOn` erased at a successor alternative
`Nat.succ`. -/
def bodyBadB : LBTerm → Bool
  | .lambda _ (.letIn _ _ (.case _ _ ((_, .app _ (.prim _)) :: _))) => true
  | _ => false

/-- The facts of the environment that `not_letIn_casesNat` reads, at a saturated `Nat.casesOn`
spine with exactly four arguments. -/
def spineB (σ : EvalEnv) : Lean.Expr → Bool
  | .app (.app (.app (.app (.const c us) mot) d) z) s =>
    decide (c = ``Nat.casesOn) && notCtorQuotRec (findDecl σ.decls ``Nat.casesOn) &&
      (σ.etaSpine? ``Nat.casesOn us ([mot, d, z, s] : List Lean.Expr)).isNone &&
      (match σ.casesOn? ``Nat.casesOn with
        | some iv => iv.ctors.length != 1
        | none => true)
  | _ => false

/-- The source value of a declaration is a λ over a saturated `Nat.casesOn` spine (`spineB`). -/
def declBadB (σ : EvalEnv) (ci : ConstantInfo) : Bool :=
  match ci.value? (allowOpaque := true) with
  | some (.lam _ _ body _) => spineB σ body
  | _ => false

/-- **The check on an erased main term `k a`**: the stored body of `k` passes `bodyBadB`, and every
declaration of `σ` with the kername `k` passes `declBadB`. -/
def depsBadB (σ : EvalEnv) (lenv : GlobalDeclarations) : LBTerm → Bool
  | .app (.const kt) _ =>
    (match lookupConst lenv kt with
      | some cb => (match cb.cst_body with
        | some b => bodyBadB b
        | none => false)
      | none => false) &&
    σ.decls.all (fun ci => !(toKername ci.name == kt) || declBadB σ ci)
  | _ => false

theorem bodyBadB_spec {b : LBTerm} (h : bodyBadB b = true) :
    ∃ nb nn v cs scr ns f p rest,
      b = .lambda nb (.letIn nn v (.case cs scr ((ns, .app f (.prim p)) :: rest))) := by
  unfold bodyBadB at h
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · cases h

/-- A `let` whose `case` has a first branch applied to a primitive is no `casesNatT`. -/
theorem letIn_ne_casesNatT {nn : BinderName} {v : LBTerm} {cs : InductiveId × Nat} {scr : LBTerm}
    {ns : List BinderName} {f : LBTerm} {p : PrimVal} {rest : List (List BinderName × LBTerm)} :
    ∀ nn' d' z' s', LBTerm.letIn nn v (.case cs scr ((ns, .app f (.prim p)) :: rest)) ≠
      casesNatT nn' d' z' s' := by
  intro nn' d' z' s' h
  simp only [casesNatT, app2K, LBTerm.letIn.injEq, LBTerm.case.injEq, List.cons.injEq,
    Prod.mk.injEq, LBTerm.app.injEq] at h
  obtain ⟨-, -, -, -, ⟨⟨-, -, h⟩, -⟩⟩ := h
  cases h

/-- **Soundness of `depsBadB`**: no erased dependencies (`ErasesDepsMR`) of a main term `k a` that
passes `depsBadB`. Reference: none. -/
theorem not_erasesDepsMR_of_depsBadB {lenv : GlobalDeclarations} {tb : LBTerm}
    (hc : depsBadB σ lenv tb = true) (hdeps : ErasesDepsMR E B σ lenv tb) : False := by
  unfold depsBadB at hc
  split at hc
  case h_2 => cases hc
  rename_i kt a
  rw [Bool.and_eq_true] at hc
  obtain ⟨hb, hall⟩ := hc
  rw [List.all_eq_true] at hall
  generalize hl : lookupConst lenv kt = L at hb
  rcases L with _ | cb
  · cases hb
  simp only at hb
  generalize hcb : cb.cst_body = CB at hb
  rcases CB with _ | b
  · cases hb
  simp only at hb
  obtain ⟨nb, nn, v, cs, scr, ns, f, p, rest, rfl⟩ := bodyBadB_spec hb
  cases hdeps with
  | app hf _ =>
    cases hf with
    | const hfd hlk hdecl hbd hne =>
      rename_i c ci cb'
      rw [hlk] at hl
      cases hl
      have hci : ci ∈ σ.decls := List.mem_of_find?_eq_some (by unfold findDecl at hfd; exact hfd)
      have hname : ci.name = c := by
        unfold findDecl at hfd
        have := List.find?_some hfd
        simpa using this
      have hd := hall ci hci
      rw [hname, EraseProof.StateLemmas.kername_beq_self] at hd
      simp only [Bool.not_true, Bool.false_or] at hd
      unfold declBadB at hd
      split at hd
      case h_2 => cases hd
      rename_i x A body bi hv
      unfold ErasesDeclMR at hdecl
      rw [hv] at hdecl
      rcases hdecl with ⟨-, hnone⟩ | ⟨-, -, b', hb', her⟩ | ⟨-, pre, y, b'', t, -, hfix, -⟩
      · rw [hcb] at hnone; cases hnone
      · rw [hcb] at hb'
        cases hb'
        obtain ⟨A', -, -, hbody⟩ := lam_inv her
        unfold spineB at hd
        split at hd
        case h_2 => cases hd
        rename_i c' us mot d z s
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hd
        obtain ⟨⟨⟨rfl, hF1⟩, hF2⟩, hF3⟩ := hd
        refine not_letIn_casesNat (us := us) (mot := mot) (d := d) (z := z) (s := s) hF1 hF2
          (fun iv hiv => ?_) letIn_ne_casesNatT hbody
        rw [hiv] at hF3
        simpa using hF3
      · rw [hcb] at hfix; cases hfix
    | natRec hlk =>
      rw [hlk] at hl
      cases hl
      simp only at hcb
      cases hcb

end EraseProof.Machine.Iface3
