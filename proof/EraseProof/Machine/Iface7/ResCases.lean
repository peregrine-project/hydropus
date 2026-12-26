import EraseProof.Machine.Iface7.ResAll2

/-!
# The `casesOn` sub-arm in the result frame for `noLimbs`

`visitCases` builds λ□ `case`s whose alternatives come from `visitAlt` (`mkAlt`: binder names by
`fvar_to_name`, hence `binderNameOf`, never `limbs`; the body abstracted by `toBvar`), the
single-constructor branch's `names.foldr .lambda`, applications to `□`, and `let`s by `mkLetIn`.

* `AltNL`, `ResIn.fvar_to_nameNL`, `ResIn.mkAltNL`, `ResIn.lambdaMonocularOrIntro`,
  `ResIn.lambdaOrIntroToArity`, `ResIn.visitAltNL`: the alternatives;
* `ResIn.visitCasesOnNL`, `ResIn.visitCasesOnNL'`: the `case` (the `Nat` and `Int` branches with
  machine numbers, and the general branch);
* `ResIn.visitCasesNL`, `ResIn.visitCasesAll`: the sub-arm, the last one at every fuel;
* `noLimbsProg_of_erase`: `noLimbsProg` of the eraser's output, without a bound on the literals.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

/-- An alternative without the binder `limbs`: its names are not `limbs` and its body has no λ
named `limbs`. -/
def AltNL (a : List BinderName × LBTerm) : Prop :=
  (∀ n ∈ a.1, isLimbs n = false) ∧ noLimbs a.2 = true

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

theorem ResIn.fvar_to_nameNL {x : FVarId} :
    ResIn pc C I (fun nm => isLimbs nm = false) (Erasure.fvar_to_name (m := PureM) x) := by
  intro st tc ps r st' ps' _ hs hr
  obtain ⟨n, rfl, rfl, -⟩ := fvar_to_name_ok hr
  exact ⟨Iface6.isLimbs_binderNameOf n, hs⟩

/-- **`mkAlt` builds an alternative without the binder `limbs`** from a body without one. -/
theorem ResIn.mkAltNL {xs : List FVarId} {body : LBTerm} (hb : noLimbs body = true) :
    ResIn pc C I AltNL (Erasure.mkAlt (m := PureM) xs body) := by
  unfold Erasure.mkAlt
  dsimp only
  refine ResIn.bind (Pa := fun names => ∀ n ∈ names, isLimbs n = false)
    (ResIn.mapM_all fun _ _ => ResIn.fvar_to_nameNL) fun names hn => ?_
  refine ResIn.bind (Pa := fun r : LBTerm => noLimbs r = true)
    (ResIn.forIn_listP (P := fun r : LBTerm => noLimbs r = true) (fun p r hr => ?_) _ body hb)
    fun r hr => ResIn.pure ⟨hn, hr⟩
  obtain ⟨x, i⟩ := p
  exact ResIn.pure (by show noLimbs (toBvar _ _ r) = true; rw [noLimbs_toBvar]; exact hr)

theorem ResIn.lambdaMonocularOrIntro {cfg : ErasureConfig} {α : Type} [Inhabited α] {P : α → Prop}
    {e t : Lean.Expr} {k : Lean.Expr → Lean.Expr → FVarId → EraseT PureM α}
    (hk : ∀ b bt y, ResIn pc (fun tc => tc.config = cfg) I P (k b bt y)) :
    ResIn pc (fun tc => tc.config = cfg) I P (Erasure.lambdaMonocularOrIntro (m := PureM) e t k) := by
  unfold Erasure.lambdaMonocularOrIntro
  refine ResIn.forallMonocular fun y b => ?_
  split <;> exact hk _ _ _

theorem ResIn.lambdaOrIntroToArity {cfg : ErasureConfig} {α : Type} [Inhabited α] {P : α → Prop} :
    ∀ (n : Nat) (e t : Lean.Expr) (k : Lean.Expr → List FVarId → EraseT PureM α),
      (∀ b ys, ResIn pc (fun tc => tc.config = cfg) I P (k b ys)) →
      ResIn pc (fun tc => tc.config = cfg) I P (Erasure.lambdaOrIntroToArity (m := PureM) e t n k)
  | 0, e, t, k, hk => by rw [Erasure.lambdaOrIntroToArity]; exact hk _ _
  | n + 1, e, t, k, hk => by
    rw [Erasure.lambdaOrIntroToArity]
    exact ResIn.lambdaMonocularOrIntro fun b bt y =>
      ResIn.lambdaOrIntroToArity n b bt _ fun _ _ => hk _ _

/-- **`visitAlt` returns an alternative without the binder `limbs`** when the runs of `visitExpr`
at the fuel below return terms without a λ named `limbs`. Counterpart: none. -/
theorem ResIn.visitAltNL {cfg : ErasureConfig} {fuel nf : Nat} {am : ConstructorArgMask}
    {vals : List (Option Lean.Expr)} {e : Lean.Expr}
    (hV : ∀ j < fuel, ∀ x, ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (visitExpr (m := PureM) j x)) :
    ResIn pc (fun tc => tc.config = cfg) I AltNL (Erasure.visitAlt (m := PureM) fuel nf am vals e) := by
  cases fuel with
  | zero => rw [Erasure.visitAlt]; exact ResIn.throwM _
  | succ f =>
    rw [Erasure.visitAlt]
    refine ResIn.read_bind fun _ _ => ?_
    refine ResIn.read_bind fun _ _ => ?_
    refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun _ _ => ?_
    refine ResIn.lambdaOrIntroToArity _ _ _ _ fun b ys => ?_
    exact ResIn.bind (hV f (by omega) _) fun t ht => ResIn.mkAltNL ht

theorem noLimbsB_of : ∀ {l : List (List BinderName × LBTerm)}, (∀ a ∈ l, AltNL a) →
    noLimbsB l = true
  | [], _ => rfl
  | (_, b) :: l, h => by
    simp only [noLimbsB, Bool.and_eq_true]
    exact ⟨(h _ List.mem_cons_self).2, noLimbsB_of fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem noLimbs_boxes (n : Nat) {t : LBTerm} (ht : noLimbs t = true) :
    noLimbs ((List.replicate n LBTerm.box).foldl .app t) = true :=
  noLimbs_foldl_app _ _ ht fun a ha => by rw [List.eq_of_mem_replicate ha]; rfl

theorem altNL_anon (n : Nat) {t : LBTerm} (ht : noLimbs t = true) :
    AltNL (List.replicate n BinderName.anon, t) :=
  ⟨fun a ha => by rw [List.eq_of_mem_replicate ha]; rfl, ht⟩

theorem noLimbsB_cons' (a : List BinderName × LBTerm) (l : List (List BinderName × LBTerm)) :
    noLimbsB (a :: l) = (noLimbs a.2 && noLimbsB l) := by
  obtain ⟨_, _⟩ := a; rfl

theorem noLimbs_caseA {k : InductiveId × Nat} {d : LBTerm} {arr : Array (List BinderName × LBTerm)}
    (hd : noLimbs d = true) (h : ∀ a ∈ arr, AltNL a) :
    noLimbs (.case k d arr.toList) = true := by
  simp only [noLimbs, hd, Bool.true_and]
  exact noLimbsB_of fun a ha => h a (Array.mem_toList_iff.mp ha)

theorem noLimbs_case2 {k : InductiveId × Nat} {d : LBTerm} {a b : List BinderName × LBTerm}
    (hd : noLimbs d = true) (ha : AltNL a) (hb : AltNL b) :
    noLimbs (LBTerm.case k d ([a, b])) = true := by
  simp [noLimbs, noLimbsB, hd, ha.2, hb.2]

theorem altStep_yield {C : TravCtx → Prop} {I : ErasureState → Prop}
    {arr : Array (List BinderName × LBTerm)} {x : List BinderName × LBTerm}
    {s' : List ConstructorArgMask} (h : ∀ a ∈ arr, AltNL a) (hx : AltNL x) :
    ResIn pc C I (fun s : ForInStep (Array (List BinderName × LBTerm) × List ConstructorArgMask) =>
      ∀ a ∈ s.value.1, AltNL a) (Pure.pure (ForInStep.yield (arr.push x, s'))) :=
  ResIn.pure fun a ha => by
    rcases Array.mem_push.mp ha with ha | ha
    · exact h a ha
    · exact ha ▸ hx

theorem altStep_done {C : TravCtx → Prop} {I : ErasureState → Prop}
    {s : Array (List BinderName × LBTerm) × List ConstructorArgMask} (h : ∀ a ∈ s.1, AltNL a) :
    ResIn pc C I (fun s : ForInStep (Array (List BinderName × LBTerm) × List ConstructorArgMask) =>
      ∀ a ∈ s.value.1, AltNL a) (Pure.pure (ForInStep.done (s.1, s.2))) :=
  ResIn.pure h

theorem ResIn.withLocalDeclT {cfg : ErasureConfig} {α : Type} {P : α → Prop} {n : Name}
    {t : Lean.Expr} {bi : BinderInfo} {k : FVarId → EraseT PureM α}
    (hk : ∀ y, ResIn pc (fun tc => tc.config = cfg) I P (k y)) :
    ResIn pc (fun tc => tc.config = cfg) I P (Erasure.withLocalDecl (m := PureM) n t bi k) := by
  unfold Erasure.withLocalDecl
  refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun _ _ => ?_
  exact ResIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) (hk _)

theorem ResIn.withLocalDefT {cfg : ErasureConfig} {α : Type} {P : α → Prop} {n : Name}
    {t v : Lean.Expr} {nd : Bool} {k : FVarId → EraseT PureM α}
    (hk : ∀ y, ResIn pc (fun tc => tc.config = cfg) I P (k y)) :
    ResIn pc (fun tc => tc.config = cfg) I P (Erasure.withLocalDef (m := PureM) n t v nd k) := by
  unfold Erasure.withLocalDef
  refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun _ _ => ?_
  exact ResIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) (hk _)

end

section
variable {pc : PureCtx}

-- `visitCasesOn`'s body: the catch-all, the `Nat`, `Int` and general branches, each duplicated by
-- the `match`es on the alternatives, walked step by step.
set_option maxHeartbeats 2000000 in
/-- **`visitCasesOn` returns a term without a λ named `limbs`** from such a discriminant, when the
runs of `visitExpr` at the fuels up to its own do. Counterpart: none. -/
theorem ResIn.visitCasesOnNL {cfg : ErasureConfig} {fuel : Nat}
    {iv : InductiveVal} {ctorAlts : AssocMap Name (Nat × Lean.Expr)}
    {idxVals : AssocMap Name (List (Option Lean.Expr))} {catchAll : Option (Nat × Lean.Expr)}
    {d : LBTerm} (hd : noLimbs d = true)
    (hV : ∀ j ≤ fuel, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
      (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitCasesOn (m := PureM) (fuel + 1) iv ctorAlts idxVals catchAll d) := by
  rw [Erasure.visitCasesOn.eq_def]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact hV fuel le_rfl _
    | exact ResIn.visitAltNL fun j hj => hV j (by omega)
    | exact ResIn.mkAltNL ‹_›
    | exact ResIn.register_inductiveT
    | exact ResIn.getConstT
    | exact ResIn.readT
    | exact ResIn.mkLetIn hd (noLimbs_case2 ‹_› ‹_› ‹_›)
    | exact ResIn.pure (noLimbs_caseA hd ‹_›)
    | exact ResIn.pure (noLimbs_boxes _ ‹_›)
    | exact ResIn.pure (altNL_anon _ ‹_›)
    | exact altStep_yield ‹_› ‹_›
    | exact altStep_done ‹_›
    | exact ResIn.pure rfl
    | exact ResIn.pure ‹_›
    | exact ResIn.pure (by simp only [noLimbs, Bool.and_true, Bool.and_eq_true]; simp_all)
    | refine ResIn.withLocalDeclT fun _ => ?_
    | refine ResIn.bind (Pa := fun r : LBTerm => noLimbs r = true) ?_ fun _ _ => ?_
    | refine ResIn.bind (Pa := AltNL) ?_ fun _ _ => ?_
    | refine ResIn.bind (Pa := fun s : Array (List BinderName × LBTerm) ×
          List ConstructorArgMask => ∀ a ∈ s.1, AltNL a)
        (ResIn.forIn_listP (fun _ _ _ => ?_) _ _ (fun a ha => by simp at ha)) fun _ _ => ?_
    | refine ResIn.bind (Pa := fun _ => True) ?_ fun _ _ => ?_
    | refine ResIn.ite (fun _ => ?_) (fun _ => ?_)
    | split


/-- `visitCasesOn` at every fuel. -/
theorem ResIn.visitCasesOnNL' {cfg : ErasureConfig} {fuel : Nat}
    {iv : InductiveVal} {ctorAlts : AssocMap Name (Nat × Lean.Expr)}
    {idxVals : AssocMap Name (List (Option Lean.Expr))} {catchAll : Option (Nat × Lean.Expr)}
    {d : LBTerm} (hd : noLimbs d = true)
    (hV : ∀ j < fuel, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
      (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitCasesOn (m := PureM) fuel iv ctorAlts idxVals catchAll d) := by
  cases fuel with
  | zero => rw [Erasure.visitCasesOn.eq_def]; exact ResIn.throwM _
  | succ f => exact ResIn.visitCasesOnNL hd fun j hj => hV j (by omega)

theorem ResIn.forIn_arrayP {α β : Type} {C : TravCtx → Prop} {I : ErasureState → Prop}
    {P : β → Prop} {f : α → β → EraseT PureM (ForInStep β)}
    (hf : ∀ a b, P b → ResIn pc C I (fun s : ForInStep β => P s.value) (f a b))
    (A : Array α) (b : β) (hb : P b) : ResIn pc C I P (forIn A b f) := by
  rw [← Array.forIn_toList]
  exact ResIn.forIn_listP hf _ _ hb

theorem lbStep_yield {C : TravCtx → Prop} {I : ErasureState → Prop} {r t : LBTerm}
    (hr : noLimbs r = true) (ht : noLimbs t = true) :
    ResIn pc C I (fun s : ForInStep LBTerm => noLimbs s.value = true)
      (Pure.pure (ForInStep.yield (LBTerm.app r t))) :=
  ResIn.pure (by simp [ForInStep.value, noLimbs, hr, ht])

theorem ResIn.optionMapMT {α β : Type} {C : TravCtx → Prop} {I : ErasureState → Prop}
    {f : α → EraseT PureM β} (hf : ∀ a, ResIn pc C I (fun _ => True) (f a)) :
    ∀ o : Option α, ResIn pc C I (fun _ => True) (Option.mapM f o)
  | none => by rw [Option.mapM_none]; exact ResIn.pure trivial
  | some a => by
    rw [Option.mapM_some, map_eq_pure_bind]
    exact ResIn.bind (Pa := fun _ => True) (hf a) fun _ _ => ResIn.pure trivial

theorem noLimbs_foldr_alt {names : List BinderName} {body : LBTerm} (h : AltNL (names, body)) :
    noLimbs (names.foldr .lambda body) = true := by
  rw [noLimbs_foldr_lambda _ _ h.1]; exact h.2

-- `visitCases`' body: the alternative loop, the index values, the single-constructor branch, the
-- catch-all with its `let` and the extra arguments, walked step by step.
set_option maxHeartbeats 4000000 in
/-- **The `casesOn` sub-arm returns a term without a λ named `limbs`** when the runs of
`visitExpr` at the fuels up to its own and the arguments' fold do. Counterpart: none. -/
theorem ResIn.visitCasesNL {cfg : ErasureConfig} {fuel : Nat} {ci : CasesInfo}
    {args : Array Lean.Expr}
    (hV : ∀ j ≤ fuel, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
      (fun r => noLimbs r = true) (visitExpr (m := PureM) j x))
    (hA : ∀ t (args : Array Lean.Expr), noLimbs t = true →
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitAppArgs (m := PureM) fuel t args)) :
    ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitCases (m := PureM) (fuel + 1) ci args) := by
  rw [Erasure.visitCases]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact hV fuel le_rfl _
    | exact hA _ _ ‹_›
    | exact ResIn.visitAltNL fun j hj => hV j (by omega)
    | exact ResIn.visitCasesOnNL' ‹_› fun j hj => hV j (by omega)
    | exact ResIn.visitCasesOnNL' rfl fun j hj => hV j (by omega)
    | exact ResIn.mkLetIn ‹_› ‹_›
    | exact ResIn.getConstT
    | exact ResIn.readT
    | exact ResIn.of_invIn (InvIn.getOrFail _ _) fun _ => trivial
    | exact ResIn.liftM fun _ => trivial
    | exact ResIn.throwM _
    | exact lbStep_yield ‹_› ‹_›
    | exact ResIn.pure (noLimbs_foldr_alt ‹_›)
    | exact ResIn.pure (noLimbs_boxes _ ‹_›)
    | exact ResIn.pure rfl
    | exact ResIn.pure ‹_›
    | refine ResIn.withLocalDefT fun _ => ?_
    | refine ResIn.forIn_listT (fun _ _ => ?_) _
    | refine ResIn.bind (Pa := fun r : LBTerm => noLimbs r = true) ?_ fun _ _ => ?_
    | refine ResIn.bind (Pa := AltNL) ?_ fun _ _ => ?_
    | refine ResIn.forIn_arrayP (P := fun r : LBTerm => noLimbs r = true) (fun _ _ _ => ?_) _ _ ‹_›
    | refine (ResIn.mapM_all (Q := fun _ => True) fun _ _ => ?_).mono fun _ _ => trivial
    | refine ResIn.optionMapMT (fun _ => ?_) _
    | refine ResIn.bind (Pa := fun _ => True) ?_ fun _ _ => ?_
    | refine ResIn.ite (fun _ => ?_) (fun _ => ?_)
    | split


/-- **The `casesOn` sub-arm at every fuel** from the runs of `visitExpr` at the fuels up to it: the
premise of `ResIn.visitExpr_allN1` and `noLimbsProg_of_cases`. Counterpart: none. -/
theorem ResIn.visitCasesAll {cfg : ErasureConfig} :
    ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ ci args,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitCases (m := PureM) m ci args) := by
  intro m ih ci args
  cases m with
  | zero => rw [Erasure.visitCases]; exact ResIn.throwM _
  | succ k =>
    refine ResIn.visitCasesNL (fun j hj => ih j (by omega)) fun t args ht => ?_
    cases k with
    | zero => exact ResIn.visitAppArgs_zero
    | succ i => exact ResIn.visitAppArgs ht fun a _ => ih i (by omega) a

/-- **The fuel induction of the result frame for `noLimbs`, every sub-arm discharged.**
Counterpart: none. -/
theorem ResIn.visitExpr_allN0 {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup) :
    ∀ n x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (visitExpr (m := PureM) n x) :=
  ResIn.visitExpr_allN1 hnat hdecls hirr hext hnd ResIn.visitCasesAll

end

/-- **`noLimbsProg` of the eraser's output without a literal bound**: no λ of the main term or
of a stored body is named `limbs`, from the configuration (machine `Nat`s, no
removal of irrelevant constructor arguments), the `@[extern]` side condition and the
duplicate-free blocks. Counterpart: none. -/
theorem noLimbsProg_of_erase {decls : List ConstantInfo} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} (hm : cfg.nat = .machine)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup) :
    ∀ (lenv : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
      erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl) →
      noLimbsProg (lenv, tb) = true :=
  noLimbsProg_of_cases hm hirr hext hnd ResIn.visitCasesAll

end EraseProof.Machine.Iface7
