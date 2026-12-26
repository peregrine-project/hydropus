import CaseTrees.Correct
import MetaleanExt.Compat.Syntax.SubstN

open Metalean.OldSet

/-!
# Bridge to Lean's `casesOn`

Lean defines `T.casesOn` by the recursor: its minor premise for constructor `c` is
`fun fields ihs => minor_c fields`. Metalean's frontend translates the saturated recursor into
`.recr`, wrapping each minor with `Frontend.wrapCase`, which is the identity when the constructor's
fields are already in Metalean's order (ordinary before recursive; `isIdentityOrder`), as for
enumerations and for constructors whose recursive fields come last. The translated minor is then
a λ over the case telescope (fields, recursive fields, induction hypotheses) applying the Lean
minor to the field variables: `casesOnMinor`. `casesOnApp` is the resulting `.recr` term.

* `casesOn_iota`: on a constructor, `casesOnApp` reduces by ι and β to the Lean minor applied to
  the fields: the computation rule of `casesOn`.
* `apps_whred`, `delta_apps_whred`: reduction under an application spine and δ-unfolding of a
  constant applied to arguments, used to unfold the `casesOn` constants of the tests
  (`CaseTrees/Test.lean`), where the bridge is checked on two concrete inductives.
-/

namespace CaseTrees

open Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-- The field variables of a constructor in its case telescope. -/
def caseFieldVars {n : Nat} {ι : IndSig} (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) →
      Expr ζ ℓ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
  Fin.append (ι.ctors s c).caseOrdinary (ι.ctors s c).caseRecursive

/-- The translation of `casesOn`'s minor premise for constructor `c`: a λ over the binder
telescope `Δ` of the fields, recursive fields and induction hypotheses, applying the Lean minor
`minor` (a function of the fields) to the field variables. -/
def casesOnMinor {n : Nat} {ι : IndSig} (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (Δ : Ctx ζ ℓ n (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields +
      (ι.ctors s c).nrecFields))
    (minor : Expr ζ ℓ n) : Expr ζ ℓ n :=
  Ctx.lam ((((minor.wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN
    (ι.ctors s c).nrecFields).apps (caseFieldVars s c)) Δ

/-- `T.casesOn params motive indices major minors`, after δ and β, in Metalean. -/
def casesOnApp {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (M : Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n)
    (Δs : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      Ctx ζ ℓ n (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields +
        (ι.ctors s' c).nrecFields))
    (minors : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Expr ζ ℓ n) : Expr ζ ℓ n :=
  .recr η s ls l ps (fun _ => M) (fun s' c => casesOnMinor s' c (Δs s' c) (minors s' c)) is maj

/-- Reduction of the head of an application spine. -/
theorem apps_whred {E : Env ζ} {n k : Nat} {f f' : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (h : E ⊢ f ⤳* f') : E ⊢ f.apps xs ⤳* f'.apps xs := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Expr.apps_last, Expr.apps_last]
    exact WHRedS.frame (.app (xs (Fin.last k))) (ih fun i => xs i.castSucc)

/-- δ-unfolding of a constant applied to arguments. -/
theorem delta_apps_whred {E : Env ζ} {n k nlevels : Nat} {ηc : Head ζ (.const .def nlevels)}
    {ls : Fin nlevels → Level ℓ} (xs : Fin k → Expr ζ ℓ n) :
    E ⊢ (Expr.const ηc ls).apps xs ⤳* ((E.get ηc).defValue{ls}.wkClosed).apps xs :=
  apps_whred xs (Relation.ReflTransGen.single WHRed.delta)

/-- The substitution left by β on `casesOnMinor` applied to fields `fds`, `recFds` and induction
hypotheses `ihs`. -/
theorem casesOnMinor_body_subst {n nf nr : Nat} (m : Expr ζ ℓ n)
    (fds : Fin nf → Expr ζ ℓ n) (recFds : Fin nr → Expr ζ ℓ n) (ihs : Fin nr → Expr ζ ℓ n) :
    ((((m.wkN nf).wkN nr).wkN nr).apps
        (Fin.append (fun f : Fin nf => ((Expr.var (f.natAdd n)).wkN nr).wkN nr)
          (fun f : Fin nr => ((Expr.var (f.natAdd (n + nf))) : Expr ζ ℓ (n + nf + nr)).wkN nr))).subst
      (fun v => if h : v.val < n then .var ⟨v.val, h⟩ else
        Fin.append (Fin.append fds recFds) ihs ⟨v.val - n, by omega⟩) =
      m.apps (Fin.append fds recFds) := by
  rw [Expr.subst_apps]
  congr 1
  · rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename,
      Expr.rename_rename, Expr.rename_subst]
    conv_rhs => rw [← Expr.subst_id m]
    congr 1
    funext v
    simp [Subst.precomp, Ren.comp, Ren.wkN, Subst.id]
  · funext j
    cases j using Fin.addCases with
    | left f =>
      simp only [Fin.append_left, Expr.var_wkN]
      show (if h : _ < n then _ else _) = _
      rw [dite_eq_right (by simp), append3_left _ _ _ _ (by simp)]
      simp
    | right f =>
      simp only [Fin.append_right, Expr.var_wkN]
      show (if h : _ < n then _ else _) = _
      rw [dite_eq_right (by simp; omega), append3_mid _ _ _ _ (by simp; omega) (by simp; omega)]
      congr 1; ext; simp; omega

/-- **The computation rule of `casesOn`.** On a constructor, the translated `casesOn` reduces by ι
and β to the Lean minor applied to the constructor's fields. -/
theorem casesOn_iota (E : Env ζ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls ls' : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps ps' : Fin ι.nparams → Expr ζ ℓ n) (M : Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (Δs : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      Ctx ζ ℓ n (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields +
        (ι.ctors s' c).nrecFields))
    (minors : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
    E ⊢ casesOnApp η s ls l ps M is (.ctor η s c ls' ps' fds recFds) Δs minors ⤳*
      (minors s c).apps (Fin.append fds recFds) := by
  refine Relation.ReflTransGen.head WHRed.iota ?_
  unfold Inductive.iotaRhs casesOnMinor
  rw [← Expr.apps_append _ fds recFds, ← Expr.apps_append]
  refine lam_apps_whred'' (E := E)
    (m := n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields)
    (k := (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields)
    _ (by omega) _ _ ?_
  exact casesOnMinor_body_subst _ _ _ _


theorem casesOnMinor_subst {n p : Nat} {ι : IndSig} (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (Δ : Ctx ζ ℓ n (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields +
      (ι.ctors s c).nrecFields))
    (m : Expr ζ ℓ n) (σ : Subst ζ ℓ n p) :
    (casesOnMinor s c Δ m).subst σ =
      casesOnMinor s c (Ctx.substN₃ σ _ _ _ Δ) (m.subst σ) := by
  unfold casesOnMinor
  rw [Ctx.lam_subst₃, Expr.subst_apps, Expr.wkN_subst, Expr.wkN_subst, Expr.wkN_subst]
  congr 2
  funext j
  cases j using Fin.addCases with
  | left f =>
    simp only [caseFieldVars, Fin.append_left, CtorSig.caseOrdinary, CtorSig.fieldOrdinary,
      Expr.wkN_subst, Expr.subst, Subst.liftN_var]
  | right f =>
    simp only [caseFieldVars, Fin.append_right, CtorSig.caseRecursive, CtorSig.fieldRecursive,
      Expr.wkN_subst, Expr.subst, Subst.liftN_var]

/-- **Bridge, reduction form.** A `casesOn` term on the split variable whose Lean minor for
constructor `c`, instantiated by the branch's pattern substitution and applied to the field
variables, reduces to the elaborated branch, reduces under that pattern substitution to the
elaborated branch, as the elaborated split does (`split_whred`). -/
theorem casesOn_split_whred (E : Env ζ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ps' : Fin ι.nparams → Expr ζ ℓ (n + 1)) (M' : Expr ζ ℓ (n + 1))
    (is' : Fin (ι.nindices s) → Expr ζ ℓ (n + 1))
    (Δs : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      Ctx ζ ℓ (n + 1) (n + 1 + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields +
        (ι.ctors s' c).nrecFields))
    (minors : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Expr ζ ℓ (n + 1))
    {b : Expr ζ ℓ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)}
    (hmin : E ⊢ ((minors s c).subst (ctorSubst η s c ls ps)).apps
      (Fin.append (ι.ctors s c).fieldOrdinary (ι.ctors s c).fieldRecursive) ⤳* b) :
    E ⊢ (casesOnApp η s ls l ps' M' is' (.var (Fin.last n)) Δs minors).subst
      (ctorSubst η s c ls ps) ⤳* b := by
  have h : (casesOnApp η s ls l ps' M' is' (.var (Fin.last n)) Δs minors).subst
      (ctorSubst η s c ls ps) =
      casesOnApp η s ls l (fun i => (ps' i).subst (ctorSubst η s c ls ps))
        ((M').subst (ctorSubst η s c ls ps)) (fun i => (is' i).subst (ctorSubst η s c ls ps))
        (ctorTerm η s c ls ps) (fun s' c' => Ctx.substN₃ (ctorSubst η s c ls ps) _ _ _ (Δs s' c'))
        (fun s' c' => (minors s' c').subst (ctorSubst η s c ls ps)) := by
    simp only [casesOnApp, Expr.subst, casesOnMinor_subst]
    simp [ctorSubst]
  rw [h]
  exact (casesOn_iota E η s c ls ls l _ _ _ _ _ _ _ _).trans hmin


variable {E : Env ζ}

/-- **Bridge, clause form.** A term `g` of the result type that reduces, under the pattern
substitution of every constructor, to the elaborated branch (as `casesOn` terms do,
`casesOn_split_whred`) satisfies every clause of the split. -/
theorem split_clauses_of_whred (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {T : Expr ζ ℓ (n + 1)}
    {br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      CaseTree ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields)}
    (hsort : ∀ s', s' = s) (hidx : ι.nindices s = 0)
    (hrec : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hT : E[Γ.snoc (.ind η s ls ps is)] ⊢ T : .sort l)
    (hbr : ∀ s' c, Typed E (Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps) (br s' c)
      (T.subst (ctorSubst η s' c ls ps)))
    {g : Expr ζ ℓ (n + 1)} (hg : E[Γ.snoc (.ind η s ls ps is)] ⊢ g : T)
    (hred : ∀ c, E ⊢ g.subst (ctorSubst η s c ls ps) ⤳* «elab» E (br s c)) :
    ∀ q ∈ clauses E (Γ.snoc (.ind η s ls ps is)) (.split η s ls l ps is T br),
      E[q.Δ] ⊢ g.subst q.σ ≡ q.rhs : T.subst q.σ := by
  have ht := Typed.split' hE hΓ hsort hidx hrec hps hT hbr
  have hA : E[Γ] ⊢ (Expr.ind η s ls ps is) typ :=
    ⟨_, Defeq.indDF hps fun i => absurd i.isLt (by omega)⟩
  have hΓ' : E[Γ.snoc (.ind η s ls ps is)] ⊢ ok := hΓ.snoc hA
  have hB := (hE.entryWF η).block
  intro q hq
  have hcl := (elab_clause hE ht hΓ' q hq).2
  simp only [clauses, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hq
  obtain ⟨c, q', hq', rfl⟩ := hq
  have hctx := ((hB.ctors s c).fieldTele rfl hΓ hps).appendCtxWF hΓ
  have hσ' := (elab_clause hE (hbr s c) hctx q' hq').1
  have hσc := ctorSubst_typed (is := is) hE hΓ c hidx hps
  have h1 := WHRedS.defeq hE hctx (hred c) (hg.substitution hσc)
  have h2 := WHRedS.defeq hE hctx (split_whred E η s ls l ps is T br c)
    ((elab_typed hE ht hΓ').substitution hσc)
  have h3 := (h1.trans h2.symm).substitution hσ'
  simp only [Expr.subst_subst] at h3 hcl ⊢
  exact h3.trans hcl

/-- **Bridge, set model.** Under the hypotheses of `split_clauses_of_whred`, the `casesOn` term `g`
and the elaborated split have the same denotation at every valuation of the context, provided the
clauses are exhaustive in the interpretation (`SemCover`). -/
theorem split_unique_sem_of_whred {ε : Atom ζ ℓ → ZFSet} {ν : Param ℓ → Nat}
    (hdecl : SemDecls E ε ν) (hrule : SemDeclRules E ε ν)
    (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {T : Expr ζ ℓ (n + 1)}
    {br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      CaseTree ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields)}
    (hsort : ∀ s', s' = s) (hidx : ι.nindices s = 0)
    (hrec : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hT : E[Γ.snoc (.ind η s ls ps is)] ⊢ T : .sort l)
    (hbr : ∀ s' c, Typed E (Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps) (br s' c)
      (T.subst (ctorSubst η s' c ls ps)))
    {g : Expr ζ ℓ (n + 1)} (hg : E[Γ.snoc (.ind η s ls ps is)] ⊢ g : T)
    (hred : ∀ c, E ⊢ g.subst (ctorSubst η s c ls ps) ⤳* «elab» E (br s c))
    (hcover : SemCover ε ν (Γ.snoc (.ind η s ls ps is))
      (clauses E (Γ.snoc (.ind η s ls ps is)) (.split η s ls l ps is T br))) :
    ∀ γ : Fin (n + 1) → ZFSet, ε[ν] ⊨ γ : Γ.snoc (.ind η s ls ps is) →
      ε[ν; γ]⟦g⟧ = ε[ν; γ]⟦«elab» E (.split η s ls l ps is T br)⟧ := by
  have hA : E[Γ] ⊢ (Expr.ind η s ls ps is) typ :=
    ⟨_, Defeq.indDF hps fun i => absurd i.isLt (by omega)⟩
  exact elab_unique_sem hdecl hrule hE (Typed.split' hE hΓ hsort hidx hrec hps hT hbr)
    (hΓ.snoc hA)
    (split_clauses_of_whred hE hΓ hsort hidx hrec hps hT hbr hg hred) hcover

end CaseTrees
