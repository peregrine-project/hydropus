import EraseProof.Core.MutualBlock
import EraseProof.Core.CollectSpec
import EraseProof.Statements

/-!
# A function applied to a new variable

`app_var_typed`: if `t` has type `Π (x : A), B x` in the context `Γ`, then `t`, weakened and applied
to the variable `x`, has type `B x` in the context `Γ, x : A`. The term `t x` is the body of the
η-expansion `λ (x : A), t x` of `t`.
-/

open Lean Erasure
open Metalean (EnvWF Defeq)

namespace EraseProof

/-- A term of a `Π` type, weakened and applied to the new variable, is typed at the codomain. -/
theorem app_var_typed {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {t A : Metalean.Expr ζ ℓ n} {Bc : Metalean.Expr ζ ℓ (n + 1)}
    (ht : E[Γ] ⊢ t : .forallE A Bc) (hok : E[Γ.snoc A] ⊢ ok) :
    E[Γ.snoc A] ⊢ .app t.wk (.var (Fin.last n)) : Bc := by
  have hw := Metalean.Defeq.wk A ht
  rw [show (Metalean.Expr.forallE A Bc).wk = .forallE A.wk (Bc.wkFrom n) by
    simp [Metalean.Expr.wk]] at hw
  obtain ⟨_, hr⟩ := hw.regular
  obtain ⟨l₁, l₂, hA, hB, -⟩ := hr.forallE_ty_inv
  have hv := hok.varLast
  have := Metalean.Defeq.appDF hA hB hw hv (hB.inst_congr hv)
  rwa [Metalean.Expr.inst_wkFrom_last] at this

namespace Steps

/-- The steps of the cases of `visitExpr` that call special code, each in the shape of the steps
of `Core/Steps.lean`: from the closure facts (`CoreEnv`) and the induction hypothesis at `fuel`
(`StepIH`), `ExprSpec` at `fuel + 1` on
* `ctor`: an application or a constant whose head is a constructor (`ctorArity?`) and not a
  recognized `casesOn` constant: `visitConstApp`'s constructor branch, η-expanded to the
  constructor's arity (`withAppEtaToMinArity`) and erased by `visitConstructor`;
* `cases`: an application or a constant whose head is a recognized `casesOn` constant
  (`casesInfo?`): `visitConstApp`'s `casesOn` branch, η-expanded to the `casesOn`'s arity and
  erased by `visitCases`, `visitCasesOn` and `visitAlt`;
* `quot`: an application or a constant whose head is `Quot.mk` or `Quot.lift` (a quotient constant
  with `quotEvalArity`): `visitConstApp`'s quotient branches, η-expanded to the arity and erased as
  the element, resp. the function applied to the quotient;
* `proj`: a projection (`visitProj`);
* `lit`: a literal (`visitLiteral`).
Reference: the `tConstruct`, `tCase`, `tProj` cases of `erases_erase`
(`MR E/ErasureFunction.v:1228`), rules `erases_tConstruct`, `erases_tCase`, `erases_tProj`
(`MR E/Extract.v:106,111,118`). -/
structure StepsB : Prop where
  ctor : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {fuel : Nat} {e : Expr} {c : Name} {us : List Level}
    {k : Nat},
    CoreEnv E B P decls view cfg → StepIH E B view cfg decls fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = some k →
    ExprSpec E B view cfg decls (fuel + 1) e
  cases : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {fuel : Nat} {e : Expr} {c : Name} {us : List Level}
    {ci : CasesInfo},
    CoreEnv E B P decls view cfg → StepIH E B view cfg decls fuel →
    e.getAppFn = .const c us → casesInfo? decls c = some ci →
    ExprSpec E B view cfg decls (fuel + 1) e
  quot : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {fuel : Nat} {e : Expr} {c : Name} {us : List Level}
    {qv : QuotVal},
    CoreEnv E B P decls view cfg → StepIH E B view cfg decls fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.quotInfo qv) → (quotEvalArity qv.kind).isSome →
    ExprSpec E B view cfg decls (fuel + 1) e
  recr : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {fuel : Nat} {e : Expr} {c : Name} {us : List Level}
    {rv : RecursorVal},
    CoreEnv E B P decls view cfg → StepIH E B view cfg decls fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.recInfo rv) →
    ExprSpec E B view cfg decls (fuel + 1) e
  proj : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {fuel : Nat} {s : Name} {i : Nat} {b : Expr},
    CoreEnv E B P decls view cfg → StepIH E B view cfg decls fuel →
    ExprSpec E B view cfg decls (fuel + 1) (.proj s i b)
  lit : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {fuel : Nat} {l : Literal},
    CoreEnv E B P decls view cfg → StepIH E B view cfg decls fuel →
    ExprSpec E B view cfg decls (fuel + 1) (.lit l)

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- An application or a constant, by its head: a recognized `casesOn` constant (`StepsB.cases`), a
constructor (`StepsB.ctor`), `Quot.mk` or `Quot.lift` (`StepsB.quot`), a recursor (`StepsB.recr`),
or another head (`visitExpr_app_step`, `visitExpr_const_step`). -/
theorem exprSpec_appLike (h : StepsB) (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Expr}
    (hplain : (∀ c us, e.getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      ExprSpec E B view cfg decls (fuel + 1) e) :
    ExprSpec E B view cfg decls (fuel + 1) e := by
  by_cases hc : ∃ c us, e.getAppFn = .const c us
  · obtain ⟨c, us, hc⟩ := hc
    cases hci : casesInfo? decls c with
    | some ci => exact h.cases hG ih hc hci
    | none =>
      cases hca : ctorArity? decls c with
      | some k => exact h.ctor hG ih hc hci hca
      | none =>
        by_cases hq : ∃ qv, findDecl decls c = some (.quotInfo qv) ∧ (quotEvalArity qv.kind).isSome
        · obtain ⟨qv, hqv, hs⟩ := hq
          exact h.quot hG ih hc hci hca hqv hs
        by_cases hr : ∃ rv, findDecl decls c = some (.recInfo rv)
        · obtain ⟨rv, hrv⟩ := hr
          exact h.recr hG ih hc hci hca hrv
        refine hplain fun c' us' h' => ?_
        rw [hc] at h'
        cases h'
        refine ⟨hci, hca, fun qv hqv => ?_, fun rv hrv => hr ⟨rv, hrv⟩⟩
        cases hk : quotEvalArity qv.kind with
        | none => rfl
        | some _ => exact absurd ⟨qv, hqv, by rw [hk]; rfl⟩ hq
  · exact hplain fun c us h' => absurd ⟨c, us, h'⟩ hc

/-- `ExprSpec` at `fuel + 1`, case by case over `visitExpr`. -/
theorem exprSpec_succ (h : StepsB) (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) : ∀ e, ExprSpec E B view cfg decls (fuel + 1) e
  | .bvar _ => visitExpr_fail_step hG rfl
  | .sort _ => visitExpr_fail_step hG rfl
  | .forallE .. => visitExpr_fail_step hG rfl
  | .mvar _ => visitExpr_fail_step hG rfl
  | .fvar _ => visitExpr_fvar_step hG
  | .mdata .. => visitExpr_mdata_step hG ih
  | .lam .. => visitExpr_lam_step hG ih
  | .letE .. => visitExpr_letE_step hG ih
  | .lit _ => h.lit hG ih
  | .proj .. => h.proj hG ih
  | .app .. => exprSpec_appLike h hG ih fun hp => visitExpr_app_step hG ih hp
  | .const c us => exprSpec_appLike h hG ih fun hp => visitExpr_const_step hG ih (hp c us rfl)

/-- The induction hypothesis of the steps holds at every fuel: at `0` every run fails, and at
`fuel + 1` it follows from the steps (`exprSpec_succ`, `visitMutual_step`). Reference: the
induction of `erases_erase` (`MR E/ErasureFunction.v:1228`), on the fuel of the shipping
traversal. -/
theorem stepIH_of_stepsB (h : StepsB) (hG : CoreEnv E B P decls view cfg) :
    ∀ fuel, StepIH E B view cfg decls fuel
  | 0 => by
    refine ⟨fun m hm e => ?_, fun m hm c => ?_⟩
    · obtain rfl := Nat.le_zero.1 hm
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
      rw [visitExpr] at hrun; cases hrun
    · obtain rfl := Nat.le_zero.1 hm
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
      rw [visitMutual] at hrun; cases hrun
  | fuel + 1 =>
    have ih := stepIH_of_stepsB h hG fuel
    ⟨fun m hm e => (Nat.lt_or_eq_of_le hm).elim (fun hm => ih.expr m (by omega) e)
        (fun hm => hm ▸ exprSpec_succ h hG ih e),
      fun m hm c => (Nat.lt_or_eq_of_le hm).elim (fun hm => ih.mutDecl m (by omega) c)
        (fun hm => hm ▸ visitMutual_step hG ih)⟩

end

/-! ## The closure facts from the fragment test -/

section
open CollectSub CollectSpec
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}

/-- A successful `exprConsts` under `nat := .machine` leaves no Nat literal, `Nat.zero` or
`Nat.casesOn` in the term. -/
theorem exprConsts_natPlain {cfg : ErasureConfig} : ∀ {e : Expr} {cs : List Name},
    exprConsts cfg e = .ok cs → NatPlain cfg e
  | .bvar _, _, _ | .sort _, _, _ | .lit (.strVal _), _, _ | .fvar _, _, _ | .mvar _, _, _ => trivial
  | .lit (.natVal _), _, h => by
    cases hn : cfg.nat with
    | peano => exact hn
    | peanoLit => rw [exprConsts, hn] at h; cases h
    | machine => rw [exprConsts, hn] at h; cases h
  | .const c _, cs, h => by
    rw [exprConsts] at h
    intro hm
    split at h
    · cases h
    · rw [hm] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hnc
        refine ⟨fun h' => hnc ?_, fun h' => hnc ?_⟩ <;> simp [h']
  | .app f a, cs, h => by
    rw [exprConsts] at h
    obtain ⟨xs, hf, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨ys, ha, -⟩ := OracleWhnf.ok_of_bind h
    exact ⟨exprConsts_natPlain hf, exprConsts_natPlain ha⟩
  | .lam _ t b _, cs, h | .forallE _ t b _, cs, h => by
    rw [exprConsts] at h
    obtain ⟨xs, ht, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨ys, hb, -⟩ := OracleWhnf.ok_of_bind h
    exact ⟨exprConsts_natPlain ht, exprConsts_natPlain hb⟩
  | .letE _ t v b _, cs, h => by
    rw [exprConsts] at h
    obtain ⟨xs, ht, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨ys, hv, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨zs, hb, -⟩ := OracleWhnf.ok_of_bind h
    exact ⟨exprConsts_natPlain ht, exprConsts_natPlain hv, exprConsts_natPlain hb⟩
  | .mdata _ e, cs, h => by
    rw [exprConsts] at h
    exact exprConsts_natPlain (e := e) h
  | .proj _ _ e, cs, h => by
    rw [exprConsts] at h
    obtain ⟨xs, he, -⟩ := OracleWhnf.ok_of_bind h
    exact exprConsts_natPlain (e := e) he

/-- The term, every expression the traversal reads from the fragment test's closure and the
compiled pre-definitions of the closure's declarations that are not recognized `casesOn` are
`NatPlain`: `Erasure.exprConsts` excludes Nat literals, `Nat.zero` and `Nat.casesOn` under
`nat := .machine` and scans each of them. Reference: none. -/
theorem collectDeps_natPlain {lps : List Name} {e : Expr} {t : Metalean.Expr ζ lps.length 0}
    {view : EnvView} {cfg : ErasureConfig} (henv : ProgEnv P ζ E B)
    (hview : ViewAgrees view P) (hpre : PreDefsB E B view cfg P) (he : TrM E B lps .nil [] e t)
    (h : collectDeps view cfg e = .ok decls) :
    NatPlain cfg e ∧ (∀ ci ∈ decls, ∀ x, ReadExpr decls ci x →
        (compiledLeaf view cfg ci = false ∨ x = ci.type) → NatPlain cfg x) ∧
      ∀ ci ∈ decls, ∀ p, preDef? view cfg ci = some p →
        (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
        NatPlain cfg p := by
  obtain ⟨cs, cases, skip, hcs, hcl, -, -, -⟩ := CollectSpec.collectDeps_ok h
  obtain ⟨hsub, -, -, -, -, hscan⟩ := closure_ok henv hview
    (hpre.names henv) hcl nofun
    ((TrM.namesIn henv he).exprConsts hcs) List.nodup_nil nofun
  have hr : Run P view cfg decls cases := ⟨ProgEnv.names_closed henv, hview, hsub, hscan⟩
  refine ⟨exprConsts_natPlain hcs, fun ci hci x hx hl => ?_, fun ci hci p hp hcas => ?_⟩
  · obtain ⟨xs, hxs, -⟩ := hr.read hci hx hl
    exact exprConsts_natPlain hxs
  · obtain ⟨ps, hps, -⟩ := hr.readPre hci hp hcas
    exact exprConsts_natPlain hps

/-- The fragment test's check of route 6's field condition on its closure with the view's
recursors. -/
theorem collectDeps_route6 {e : Expr} {view : EnvView} {cfg : ErasureConfig}
    (h : collectDeps view cfg e = .ok decls) : route6ReadE oldShapesE view cfg e decls = true := by
  obtain ⟨skip, h⟩ := CollectSub.collectDeps_with h
  unfold collectDepsWith at h
  obtain ⟨cs, hcs, h⟩ := OracleWhnf.ok_of_bind h
  obtain ⟨⟨ds, cases⟩, hcl, h⟩ := OracleWhnf.ok_of_bind h
  dsimp only at h
  repeat' (first | (cases h; done) | split at h)
  all_goals (cases h; assumption)

/-- The check gives route 6's condition (`Route6Ok`) at every constant that occurs in the program or in a term that the traversal
erases for a declaration of the closure (`readValue?`). -/
theorem collectDeps_r6 {e : Expr} {view : EnvView} {cfg : ErasureConfig} (h : collectDeps view cfg e = .ok decls) :
    (∀ d, nameOccurs d e = true → Route6Ok view decls d) ∧
      ∀ ci ∈ decls, ∀ v, readValue? (evalEnvOf view cfg decls) ci = some v → IsThm ci = false →
        casesInfo? decls ci.name = none → ∀ d, nameOccurs d v = true → Route6Ok view decls d := by
  have h6 := collectDeps_route6 h
  unfold route6ReadE at h6
  rw [List.all_eq_true] at h6
  have key : ∀ d, (nameOccurs d e || decls.any fun ci => (erasedBody? view cfg decls ci).any (nameOccurs d)) = true →
      Route6Ok view decls d := by
    intro d hd rv hrv
    obtain ⟨hm, hn⟩ := findDecl_eq_some hrv
    have h1 := h6 _ hm
    have hn' : rv.name = d := hn
    dsimp only at h1
    rwa [hn', hd, Bool.not_true, Bool.or_false] at h1
  refine ⟨fun d hd => key d (by rw [hd, Bool.true_or]), fun ci hci v hv ht hcs d hd => key d ?_⟩
  rw [Bool.or_eq_true]
  refine .inr (List.any_eq_true.2 ⟨ci, hci, ?_⟩)
  have hb : erasedBody? view cfg decls ci = some v := by
    unfold erasedBody?
    rw [ite_eq_right (by cases ci <;> simp_all [IsThm]), ite_eq_right (by simp [hcs])]
    exact hv
  rw [hb]
  exact hd

/-- Under `remove_irrel_constr_args` the fragment test's closure has no inductive type. -/
theorem collectDeps_irr {e : Expr} {view : EnvView} {cfg : ErasureConfig}
    (h : collectDeps view cfg e = .ok decls) :
    ∀ iv, (∃ ci ∈ decls, ci = .inductInfo iv) → cfg.remove_irrel_constr_args = false := by
  rintro iv ⟨ci, hci, rfl⟩
  obtain ⟨skip, h⟩ := CollectSub.collectDeps_with h
  unfold collectDepsWith at h
  obtain ⟨cs, hcs, h⟩ := OracleWhnf.ok_of_bind h
  obtain ⟨⟨ds, cases⟩, hcl, h⟩ := OracleWhnf.ok_of_bind h
  dsimp only at h
  cases hirr : cfg.remove_irrel_constr_args
  · rfl
  exfalso
  simp only [hirr, ite_true] at h
  repeat' (first | (cases h; done) | split at h)
  rename_i _ _ _ hf _ _ _ _ _
  cases h
  have key : ∀ {p : ConstantInfo → Bool} {l : List ConstantInfo},
      (∀ iv, l.find? p = some (.inductInfo iv) → False) →
      (∀ y, p y = true → ∃ iv, y = .inductInfo iv) → ∀ x ∈ l, p x = false := by
    intro p l hf hp x hx
    cases hy : l.find? p with
    | none => simpa using List.find?_eq_none.1 hy x hx
    | some y =>
      obtain ⟨iv, rfl⟩ := hp _ (List.find?_some hy)
      exact (hf iv hy).elim
  have := key hf (fun y hy => by cases y <;> first | exact ⟨_, rfl⟩ | cases hy) _ hci
  cases this

/-- The block members of a declaration of a program, alone in its block if it is a definition, are the
declaration itself or inductive types of the program: such definitions, theorems, opaques, axioms,
constructors and quotients are alone in their blocks, and the block of an inductive type or a recursor lists the block's inductive types.
-/
theorem ProgEnv.ownBlock (h : ProgEnv P ζ E B) : ∀ ci ∈ P,
    (∀ d, ci = .defnInfo d → d.all = [d.name]) → ∀ n ∈ ci.all,
    n = ci.name ∨ ∃ iv, ConstantInfo.inductInfo iv ∈ P ∧ iv.name = n := by
  induction h with
  | nil => intro ci hci; cases hci
  | «axiom» _ _ _ _ _ ih =>
    intro ci hci h1 n hn
    rcases List.mem_cons.1 hci with rfl | hci
    · simp only [ConstantInfo.all, List.mem_singleton] at hn; exact .inl hn
    · exact (ih ci hci h1 n hn).imp_right fun ⟨iv, hm, hn⟩ => ⟨iv, List.mem_cons_of_mem _ hm, hn⟩
  | defn _ _ _ _ _ _ _ ih =>
    intro ci hci h1 n hn
    rcases List.mem_cons.1 hci with rfl | hci
    · simp only [ConstantInfo.all, h1 _ rfl, List.mem_singleton] at hn; exact .inl hn
    · exact (ih ci hci h1 n hn).imp_right fun ⟨iv, hm, hn⟩ => ⟨iv, List.mem_cons_of_mem _ hm, hn⟩
  | thm _ _ _ hall _ _ _ ih =>
    intro ci hci h1 n hn
    rcases List.mem_cons.1 hci with rfl | hci
    · simp only [ConstantInfo.all, hall, List.mem_singleton] at hn; exact .inl hn
    · exact (ih ci hci h1 n hn).imp_right fun ⟨iv, hm, hn⟩ => ⟨iv, List.mem_cons_of_mem _ hm, hn⟩
  | «opaque» _ _ _ _ hall _ _ _ ih =>
    intro ci hci h1 n hn
    rcases List.mem_cons.1 hci with rfl | hci
    · simp only [ConstantInfo.all, hall, List.mem_singleton] at hn; exact .inl hn
    · exact (ih ci hci h1 n hn).imp_right fun ⟨iv, hm, hn⟩ => ⟨iv, List.mem_cons_of_mem _ hm, hn⟩
  | @induct _ P _ _ _ _ _ _ Is Cs Rs _ _ _ _ _ _ hblk _ ih =>
    intro ci hci h1 n hn
    rcases List.mem_append.1 hci with hm | hci
    · rcases IndBlock.mem_decls hm with ⟨s, rfl⟩ | ⟨s, k, rfl⟩ | ⟨s, rfl⟩
      · simp only [ConstantInfo.all, List.mem_singleton] at hn; exact .inl hn
      · simp only [ConstantInfo.all, List.mem_singleton] at hn; exact .inl hn
      · simp only [ConstantInfo.all, (hblk.ind s).2.2.1, List.mem_ofFn] at hn
        obtain ⟨u, rfl⟩ := hn
        exact .inr ⟨Is u, List.mem_append_left _ (block_mem.2.2 u), rfl⟩
    · exact (ih ci hci h1 n hn).imp_right fun ⟨iv, hm, hn⟩ => ⟨iv, List.mem_append_right _ hm, hn⟩
  | quot _ _ _ _ _ _ _ ih =>
    intro ci hci h1 n hn
    rcases List.mem_append.1 hci with hm | hci
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm
      simp only [ConstantInfo.all, List.mem_singleton] at hn; exact .inl hn
    · exact (ih ci hci h1 n hn).imp_right fun ⟨iv, hm, hn⟩ => ⟨iv, List.mem_append_right _ hm, hn⟩

/-- The closure of a program has `MemberValues`: a member of a block of inductive types has no value (`ProgEnv.ownBlock`), a member of
a block of several functions is a definition that is no recognized `casesOn` (`PreDefsB`). -/
theorem memberValues {view : EnvView} {cfg : ErasureConfig} (henv : ProgEnv P ζ E B) (hpre : PreDefsB E B view cfg P)
    (hsub : SubEnv decls P) {ax : ConstantInfo → Bool} (hdeps : Machine.DepClosedA decls ax) : TravFrame.MemberValues decls := by
  intro ci hci n hn
  have hciP := (findDecl_eq_some (hsub ci hci)).1
  by_cases hs : ∀ d, ci = .defnInfo d → d.all = [d.name]
  · rcases ProgEnv.ownBlock henv ci hciP hs n hn with h | ⟨iv, hm, hiv⟩
    · exact .inl h
    · refine .inr (.inl fun ci' hci' => ?_)
      obtain ⟨hm', hn'⟩ := findDecl_eq_some (c := n) (show findDecl decls n = some ci' from hci')
      have hP := (findDecl_eq_some (hsub ci' hm')).1
      have := List.inj_on_of_nodup_map (ProgEnv.fresh henv) hP hm (hn'.trans hiv.symm)
      subst this
      rfl
  · simp only [not_forall] at hs
    obtain ⟨d, rfl, hs⟩ := hs
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((hpre.single d hciP).resolve_left hs)
    obtain ⟨hself, -, P₁, P₀, hP, hmem, -⟩ := hpre.pre _ hciP p hp
    have hlen : d.all.length ≠ 1 := fun h => hs (by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h
      have hself' : d.name ∈ d.all := hself
      rw [hx, List.mem_singleton] at hself'
      rw [hx, hself'])
    obtain ⟨dn, hdn, hall, -⟩ := hmem n hn
    obtain ⟨cn, hcn⟩ := Option.isSome_iff_exists.1 ((hdeps _ hci).2.1 n hn)
    have hPn : findDecl P n = some (.defnInfo dn) := by
      unfold findDecl at hdn ⊢
      rw [hP, List.find?_append, hdn]
      rfl
    have := Extend.findDecl_sub hsub hcn
    rw [hPn] at this
    cases this
    refine .inr (.inr ⟨fun v h => ?_, ?_⟩)
    · rw [show findConst decls n = findDecl decls n from rfl, hcn] at h
      cases h
    · obtain ⟨hmn, hnn⟩ := findDecl_eq_some hPn
      have hall' : dn.all = d.all := hall
      have h := ((hpre.cases dn hmn).resolve_left (by rw [hall']; exact hlen)).1
      rw [show dn.name = n from hnn, show (evalEnvOf view cfg P).casesOn? n = (evalEnvOf view cfg decls).casesOn? n from
        (Machine.ExtA.casesOn?_agreeA hsub hdeps (by rw [hcn]; rfl) _ _).symm] at h
      cases h1 : casesInfo? decls n with
      | none => rfl
      | some c =>
        obtain ⟨T, d', I, R, -, hc, -, hI, -⟩ := Extend.casesInfo?_reads h1
        unfold EvalEnv.casesOn? at h
        dsimp only [evalEnvOf] at h
        rw [h1] at h
        dsimp only at h
        rw [hc, hI] at h
        cases h

/-- The closure of a program has `NoIndexFields`: `PhaseIDecl` excludes index fields in the
constructors of an inductive whose `casesOn` is recognized, and a constructor has its
inductive's parameter count (`ProgEnv.lookup_ind_ctor`). -/
theorem noIndexFields {view : EnvView} {cfg : ErasureConfig} (henv : ProgEnv P ζ E B)
    (hsub : SubEnv decls P) (hph : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci) :
    NoIndexFields decls := by
  intro n ci iv hci hT cn hcn cv hcv
  obtain ⟨T, I, rfl, hind, -, -, -⟩ := casesInfo?_name hci
  rw [hind] at hT
  have hT' : findDecl decls T = some (.inductInfo iv) := hT
  obtain ⟨hm, hTn⟩ := findDecl_eq_some hT'
  have hcas : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ (.str iv.name "casesOn")).isSome := by
    have hTn' : iv.name = T := hTn
    simp only [EvalEnv.casesOn?, hTn', hci, hind, hT']
    rfl
  have hcv' : findDecl decls cn = some (.ctorInfo cv) := hcv
  have hidx := (hph _ hm).2.2.2 hcas cn hcn cv hcv'
  have hTP : findDecl P iv.name = some (.inductInfo iv) := hsub _ hm
  obtain ⟨hcm, hcn'⟩ := findDecl_eq_some hcv'
  have hcP : findDecl P cn = some (.ctorInfo cv) := hcn' ▸ hsub _ hcm
  obtain ⟨ι, η, s, k, o, hBT, hBc⟩ := ProgEnv.lookup_ind_ctor henv hTP hcn
  obtain ⟨ι', η', s', hBT', hnp, -⟩ := ProgEnv.lookup_ind henv hTP
  obtain ⟨ι'', η'', s'', k'', o'', hBc', -, hnp', -⟩ := ProgEnv.lookup_ctor henv hcP
  have e1 := hBT.symm.trans hBT'
  have e2 := hBc.symm.trans hBc'
  cases e1
  cases e2
  rw [hnp, ← hnp']
  exact hidx

/-- The closure facts of the fragment test's closure (`collectDeps_spec`, `collectDeps_sub`,
`collectDeps_machineFree`, `collectDeps_natPlain`, `memberValues`, `noIndexFields`,
`collectDeps_irr`), with the program's well-formed compiled pre-definitions. Reference: the
hypotheses of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem coreEnv_of_collectDeps {lps : List Name} {e : Expr} {t : Metalean.Expr ζ lps.length 0}
    {view : EnvView} {cfg : ErasureConfig} (henv : ProgEnv P ζ E B) (hwf : EnvWF E)
    (hview : ViewAgrees view P) (hpre : PreDefsB E B view cfg P) (he : TrM E B lps .nil [] e t)
    (h : collectDeps view cfg e = .ok decls) : CoreEnv E B P decls view cfg := by
  obtain ⟨hinj, -, -, hdeps, hcl, -, hph, ⟨-, hrf⟩, hbn, har, hprs⟩ :=
    collectDeps_spec henv hview hpre he h
  have hsub := collectDeps_sub henv hview hpre he h
  obtain ⟨-, hmf, hpmf⟩ := collectDeps_machineFree henv hview hpre he h
  obtain ⟨-, hnp, hpnp⟩ := collectDeps_natPlain henv hview hpre he h
  exact ⟨henv, hwf, hsub, hinj, hbn, hcl, hdeps, hmf, hnp, memberValues henv hpre hsub hdeps,
    noIndexFields henv hsub hph, hph, hrf, har, collectDeps_irr h, hpre, fun ci hci q hq hcas =>
      have h1 := hprs ci hci q hq hcas
      ⟨h1.1, h1.2.2.1, hpmf ci hci q hq hcas, hpnp ci hci q hq hcas, h1.2.2.2⟩,
    (collectDeps_r6 h).2, hview⟩

end

end Steps

open Steps in
/-- `erasePure_erases`, given the steps of the special cases of the traversal (`StepsB`): the
induction hypothesis at the traversal's fuel (`stepIH_of_stepsB`) on the closure facts of the
fragment test (`coreEnv_of_collectDeps`), applied in the empty context, from the empty state, with
the closure's names as the scope. Reference: `erase_correct`, its erasure part
(`MR E/ErasureFunctionProperties.v:172`, `MR E/ErasureFunction.v:1309`). -/
theorem erasePure_erases_of_stepsB (h : StepsB) : erasePure_erases_statement := by
  intro ζ E B P decls lps e view cfg p inl henv hwf hview hpre t he hty hcol hrun
  have hG := coreEnv_of_collectDeps henv hwf hview hpre he hcol
  obtain ⟨-, -, -, -, -, hcE, -, ⟨hrfE, -⟩, -, -, -⟩ := collectDeps_spec henv hview hpre he hcol
  unfold erasePure at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) [] cfg { «config» := cfg } {} :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hsc := hG.declScope.scopeOK fun _ h => h.2
  obtain ⟨her, hdeps, hgr⟩ := (stepIH_of_stepsB h hG travFuel).expr travFuel (Nat.le_refl _) e hctx
    hsc (fun d _ hd => ⟨fun _ => ⟨ConstsIn.nameOccurs hcE hd.nameOccurs, (collectDeps_r6 hcol).1 d hd.nameOccurs⟩,
      fun h => (nomatch h)⟩)
    (collectDeps_machineFree henv hview hpre he hcol).1
    (collectDeps_natPlain henv hview hpre he hcol).1 hrfE StateOK.empty he hty hvis
  exact ⟨_, _, rfl, her, hdeps, hgr.inv.closed⟩

end EraseProof
